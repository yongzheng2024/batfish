"""Compose region reports into one router interface; no solver or native copies."""

import ipaddress
from typing import Dict, Sequence

from utils.util_data import (
    RouterLevelAnalysisReport,
    RouterLevelInterface,
    SmtConstraint,
)
from utils.util_smt import build_peer_route_assumption_expression


def _combine(expressions: Sequence[str], operator: str) -> str:
    if not expressions:
        return "true" if operator == "and" else "false"
    if len(expressions) == 1:
        return expressions[0]
    return f"({operator} {' '.join(expressions)})"


def _network(prefix: str) -> ipaddress.IPv4Network:
    network = ipaddress.ip_network(prefix, strict=False)
    if not isinstance(network, ipaddress.IPv4Network):
        raise ValueError(f"Only IPv4 regions are supported: {prefix}")
    return network


def _guard(destination: str, network: ipaddress.IPv4Network) -> str:
    if network.prefixlen == 0:
        return "true"
    return (
        f"(= (bvand {destination} #x{int(network.netmask):08x}) "
        f"#x{int(network.network_address):08x})"
    )


def validate_ipv4_regions(prefixes: Sequence[str]) -> None:
    """Reject empty or overlapping region sets before constructing any output."""
    if not prefixes:
        raise ValueError("At least one target region is required")
    ordered = sorted(
        (_network(prefix) for prefix in prefixes),
        key=lambda network: (int(network.network_address), network.prefixlen),
    )
    for left, right in zip(ordered, ordered[1:]):
        if int(right.network_address) <= int(left.broadcast_address):
            raise ValueError(
                f"Overlapping regions {left} and {right}; partition the RIB first"
            )


def compose_router_level_interfaces(
    reports: Sequence[RouterLevelAnalysisReport],
    *,
    destination_variable: str,
) -> Dict[str, RouterLevelInterface]:
    """Guard supplied disjoint-region reports using the existing BitVec32 dst.

    The caller must supply reports from one RIB/model/variable namespace, with
    uniform RIB behavior within each region. This does not perform LPM partitioning,
    infer a correct RIB, or prove that one shared repair covers the entire domain.
    Overlap (including duplicate or nested regions) is rejected, never overlaid.
    """
    if not reports:
        raise ValueError("At least one region report is required")
    validate_ipv4_regions([report.target_prefix for report in reports])
    ordered = sorted(
        ((_network(report.target_prefix), report) for report in reports),
        key=lambda pair: (int(pair[0].network_address), pair[0].prefixlen),
    )
    routers = set(ordered[0][1].routers)
    if not routers:
        raise ValueError("Region reports must contain routers")
    peer_layout = ordered[0][1].peer_control_variables
    for network, report in ordered:
        if (
            set(report.routers) != routers
            or report.peer_control_variables != peer_layout
        ):
            raise ValueError(
                "Region reports must share router inventory and peer boundary variables"
            )
        if set(report.peer_control_variables) - routers:
            raise ValueError("Peer boundary references an unknown local router")
        for router, analysis in report.routers.items():
            if analysis.router != router or _network(analysis.target_prefix) != network:
                raise ValueError("Router analysis does not belong to its report region")
            missing = set(report.peer_control_variables.get(router, {})) - routers
            if missing:
                raise ValueError(
                    f"Missing peer reports for {router}: {sorted(missing)}"
                )

    regions = tuple(str(network) for network, _ in ordered)
    guards = tuple(_guard(destination_variable, network) for network, _ in ordered)
    domain = SmtConstraint(_combine(guards, "or"))
    interfaces = {}
    for router in sorted(routers):
        assumption_groups, guarantee_groups = {}, {}
        for guard, (_, report) in zip(guards, ordered):
            peer_assumptions = []
            for peer, controls in sorted(
                report.peer_control_variables.get(router, {}).items()
            ):
                analysis = report.routers[peer]
                peer_assumptions.append(
                    build_peer_route_assumption_expression(
                        router,
                        peer,
                        controls,
                        analysis.route_assumption_cases,
                        analysis.normal_control_constraints,
                    )
                )
            own = report.routers[router]
            assumption = _combine(peer_assumptions, "and")
            guarantee = _combine(
                [
                    c.expression
                    for c in (
                        *own.normal_route_constraints,
                        *own.normal_control_constraints,
                    )
                ],
                "and",
            )
            # Group exact textual duplicates only; no solver or input-class guess.
            assumption_groups.setdefault(assumption, []).append(guard)
            guarantee_groups.setdefault(guarantee, []).append(guard)

        def guarded(groups):
            return tuple(
                SmtConstraint(f"(=> {_combine(group_guards, 'or')} {expression})")
                for expression, group_guards in groups.items()
                if expression != "true"
            )

        interfaces[router] = RouterLevelInterface(
            router,
            destination_variable,
            regions,
            domain,
            guarded(assumption_groups),
            guarded(guarantee_groups),
        )
    return interfaces


def render_router_level_interface(
    interface: RouterLevelInterface, *, violation: bool = False
) -> str:
    """Render D & A & G, or D & A & !G, without declarations/check-sat.

    Native variable declarations and record domains belong to the local encoding.
    In particular, violation is the exact negation of G, not the legacy violation
    fragment with additional unguarded prefix bounds.
    """
    guarantee = (
        (
            SmtConstraint(
                f"(not {_combine([c.expression for c in interface.guarantees], 'and')})"
            ),
        )
        if violation
        else interface.guarantees
    )
    sections = (
        ("Covered destination regions", (interface.domain,)),
        ("Assume: peer routes and boundary decisions", interface.assumptions),
        (
            (
                "Violation of guarantee"
                if violation
                else "Guarantee: local route and forwarding"
            ),
            guarantee,
        ),
    )
    return (
        "\n\n".join(
            f"; {title}\n" + "\n".join(c.render() for c in constraints)
            for title, constraints in sections
        )
        + "\n"
    )
