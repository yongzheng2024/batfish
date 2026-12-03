package org.batfish.dataplane.ibdp;

import java.util.ArrayList;
import java.util.Comparator;
import java.util.EnumMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.atomic.LongAdder;
import java.util.stream.Collectors;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.Bgpv4Route;

/**
 * Opt-in, process-scoped observation for isolated Starloom simulations. Does not affect decisions.
 * Counts every instrumented event; retains only a bounded sample. An ACCEPT is not a best-path win.
 * Not suitable for concurrent independent Batfish snapshots in a single JVM.
 */
public final class RouteMessageObserver {
  public enum Stage {
    RECEIVE,
    IMPORT_PROTOCOL_REJECT,
    IMPORT_POLICY_REJECT,
    IMPORT_ACCEPT,
    EXPORT_PROTOCOL_REJECT,
    EXPORT_POLICY_REJECT
  }

  private static volatile RouteMessageObserver _active;
  private final int _limit;
  private final String _prefix;
  private final EnumMap<Stage, LongAdder> _counts = new EnumMap<>(Stage.class);
  private final LongAdder _withdrawals = new LongAdder();
  private final AtomicLong _eligible = new AtomicLong();
  private final List<Map<String, Object>> _samples = new ArrayList<>();

  private RouteMessageObserver(int limit, String prefix) {
    _limit = limit;
    _prefix = prefix;
    for (Stage s : Stage.values()) {
      _counts.put(s, new LongAdder());
    }
  }

  /** Negative limit disables both counting and sampling; zero enables counters only. */
  public static void start(int limit, String prefix) {
    _active = limit < 0 ? null : new RouteMessageObserver(limit, prefix);
  }

  public static void stop() {
    _active = null;
  }

  public static void record(
      Stage stage,
      String source,
      String target,
      String vrf,
      String policy,
      String action,
      AbstractRoute input,
      AbstractRoute output) {
    RouteMessageObserver observer = _active;
    if (observer != null) {
      observer.observe(stage, source, target, vrf, policy, action, input, output);
    }
  }

  private void observe(
      Stage stage,
      String source,
      String target,
      String vrf,
      String policy,
      String action,
      AbstractRoute input,
      AbstractRoute output) {
    _counts.get(stage).increment();
    if (stage == Stage.RECEIVE && !"ADD".equals(action)) {
      _withdrawals.increment();
    }
    if (_prefix != null && !_prefix.equals(input.getNetwork().toString())) {
      return;
    }
    long sequence = _eligible.getAndIncrement();
    if (sequence >= _limit) {
      return;
    }
    Map<String, Object> sample = new LinkedHashMap<>();
    sample.put("sequence", sequence);
    sample.put("stage", stage.name());
    sample.put("source", source);
    sample.put("target", target);
    sample.put("vrf", vrf);
    sample.put("policy", policy);
    sample.put("action", action);
    sample.put("input", project(input));
    sample.put("output", output == null ? null : project(output));
    synchronized (_samples) {
      _samples.add(sample);
    }
  }

  private static Map<String, Object> project(AbstractRoute route) {
    Map<String, Object> row = new LinkedHashMap<>();
    row.put("prefix", route.getNetwork().toString());
    row.put("protocol", route.getProtocol().toString());
    row.put("next_hop", route.getNextHopIp().toString());
    row.put("metric", route.getMetric());
    if (route instanceof Bgpv4Route) {
      Bgpv4Route bgp = (Bgpv4Route) route;
      row.put("as_path", bgp.getAsPath().toString());
      row.put("local_preference", bgp.getLocalPreference());
      row.put(
          "communities",
          bgp.getCommunitiesAsSet().stream()
              .map(Object::toString)
              .sorted()
              .collect(Collectors.toList()));
    }
    return row;
  }

  /** Call only after computeDataPlane has completed (no in-flight simulation workers). */
  public static Map<String, Object> snapshot() {
    Map<String, Object> result = new LinkedHashMap<>();
    RouteMessageObserver observer = _active;
    result.put("enabled", observer != null);
    if (observer == null) {
      return result;
    }
    Map<String, Long> counts = new LinkedHashMap<>();
    observer._counts.forEach((s, count) -> counts.put(s.name(), count.sum()));
    result.put("counts", counts);
    result.put("received_withdrawals", observer._withdrawals.sum());
    result.put("sample_limit", observer._limit);
    result.put("sample_prefix", observer._prefix);
    result.put("eligible_events", observer._eligible.get());
    result.put("omitted_events", Math.max(0, observer._eligible.get() - observer._limit));
    synchronized (observer._samples) {
      List<Map<String, Object>> copy = new ArrayList<>(observer._samples);
      copy.sort(Comparator.comparingLong(row -> (Long) row.get("sequence")));
      result.put("samples", copy);
    }
    result.put(
        "scope",
        "IPv4 delta deliveries and selected import/export outcomes across the whole"
            + " computeDataPlane call; repeated deliveries count separately; sample sequence is"
            + " observer order, not distributed causality; export events have action UNKNOWN"
            + " because transformation has no advertisement reason");
    return result;
  }
}
