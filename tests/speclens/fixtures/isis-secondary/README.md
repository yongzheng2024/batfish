# Passive loopbacks with multiple IPv4 host addresses

The three-node wide-L2 triangle gives `c:lo0.0` two /32 addresses. The study runner checks
secondary delivery, changing the primary address, reaching the former primary, withdrawing the
secondary, disabling the loopback, and duplicate origination on the nearer router `b`.
All six cases run through parsing, simulation, symbolic verification, and strict per-router
consistency. Java tests additionally fail the nearer origin's node and check the surviving route.
Loopbacks depend on node availability, not an independently failing physical-link variable.

This supports passive loopbacks containing only /32 addresses. General multi-address transit
interfaces and loopbacks containing subnet prefixes remain explicitly rejected in IS-IS domains.
Run `python3 tests/speclens/run_isis_study.py --output /tmp/fresh-isis-study` from the repository root.
