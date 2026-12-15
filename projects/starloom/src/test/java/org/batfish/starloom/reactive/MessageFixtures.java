package org.batfish.starloom.reactive;

import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofBool;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.bestRoute;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.util.Arrays;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.ChannelKind;
import org.batfish.starloom.model.ReactiveMessage.MessageScope;
import org.batfish.starloom.model.ReactiveMessage.OfferPayload;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.RouteProfile;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;

/** Request, offer and edit builders for messaging and merge checks. */
final class MessageFixtures {
  static final String A = "VRF_A";
  static final String B = "VRF_B";
  static final String R1 = "r1";
  static final String R2 = "r2";
  static final String R3 = "r3";
  static final PrefixTarget P = PrefixTarget.of(Prefix.parse("192.0.2.1/32"));
  static final PrefixTarget Q = PrefixTarget.of(Prefix.parse("192.0.2.2/32"));
  static final PrefixTarget R = PrefixTarget.of(Prefix.parse("192.0.2.3/32"));
  static final PrefixTarget MISSING = PrefixTarget.of(Prefix.parse("198.51.100.1/32"));
  static final PrefixTarget BOTH =
      PrefixTarget.bundle(ImmutableList.of(P.getRepresentative(), Q.getRepresentative()));
  static final String BRANCH = "snapshot-7";

  static SymbolicConstraint eq(ObservationPoint lhs, ConstraintValue rhs) {
    return new SymbolicConstraint(lhs, EQ, rhs);
  }

  static ReactiveQuery request(String id, String from, String to, PrefixTarget target, int depth) {
    return ReactiveQuery.request(
        id,
        BRANCH,
        from,
        to,
        MessageScope.ipv4Default(ImmutableList.of(target)),
        ImmutableList.of(eq(bestRoute(to, target, RouteField.PRESENT), ofBool(true))),
        depth);
  }

  static ReactiveQuery offer(String id, String provider, String consumer, int depth) {
    RouteProfile route =
        new RouteProfile(
            true,
            RoutingProtocol.BGP,
            1L,
            100L,
            0L,
            0L,
            20L,
            0L,
            ImmutableSet.of(),
            Ip.parse("10.0.0.1"),
            false,
            "bgp");
    OfferPayload payload =
        new OfferPayload(
            ChannelKind.CANDIDATE_EBGP_PEER,
            ImmutableList.of(),
            ImmutableMap.of(P, route),
            ImmutableList.of());
    return ReactiveQuery.offer(
        id,
        BRANCH,
        provider,
        consumer,
        MessageScope.ipv4Default(ImmutableList.of(P)),
        payload,
        ImmutableList.of(eq(bestRoute(consumer, P, RouteField.PRESENT), ofBool(true))),
        depth);
  }

  static StarLoomEdit editOn(String device, Kind kind, String object, String... pairs) {
    ImmutableMap.Builder<String, String> params = ImmutableMap.builder();
    for (int i = 0; i < pairs.length; i += 2) {
      params.put(pairs[i], pairs[i + 1]);
    }
    return new StarLoomEdit(kind, device, object, params.build(), kind + " " + object);
  }

  static StarLoomEdit edit(Kind kind, String object, String... pairs) {
    return editOn(R1, kind, object, pairs);
  }

  static Option edits(StarLoomEdit... edits) {
    return new Option(
        "candidate",
        ImmutableList.of(),
        ImmutableList.of(),
        Arrays.asList(edits),
        ImmutableSet.of(),
        ImmutableSet.of(),
        ImmutableList.of());
  }

  static StarLoomEdit attachPeer(String vrf, String map) {
    return edit(
        Kind.ATTACH_PEER_POLICY,
        map,
        "peerDevice",
        R2,
        "vrf",
        vrf,
        "direction",
        "in",
        "routeMap",
        map);
  }

  private MessageFixtures() {}
}
