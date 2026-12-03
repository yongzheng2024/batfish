# Native execution boundaries

`SimulationProbe` parses each concrete snapshot, calls `Batfish.computeDataPlane`, then reads native main RIB, BGP RIB and established session topology. No solver API is invoked. A solver jar in the inherited runtime closure is not evidence of solver execution.

In `projects/batfish/src/main/java/org/batfish/dataplane/ibdp/BgpRoutingProcess.java`:

- `processBgpV4UnicastMessages` invokes `pullV4UnicastMessages` for incoming edges.
- The latter pulls `RouteAdvertisement` deltas from a neighboring process using `getOutgoingRoutesForEdge`. IPv4 delivery is not an independent packet queue implemented by this lab.
- Import protocol transformations run before import policy. Rejection at either stage is observed separately; accepted routes feed RIB selection. An import acceptance does not assert selection in BGP RIB or main RIB.
- `unstage` merges eBGP/iBGP deltas and prepares main-RIB updates.
- `transformBgpRouteOnExport` and `exportNonBgpRouteToBgp` expose selected protocol/policy rejection points. Export transformation lacks the surrounding advertisement reason, so observer action is UNKNOWN at these points.

`IncrementalBdpEngine` drives scheduling, convergence and topology iterations; `RouteAdvertisement` carries ADD/REPLACE/WITHDRAW and `RibDelta` carries changes. The observer counts RECEIVE at the receiving IPv4 hook, including repeated deliveries over a complete computeDataPlane call. It does not count packets, bytes, unique routes, or every export attempt. External advertisement processing and EVPN are outside the observation coverage.

`RouteMessageObserver` is optional, process-scoped, and intended for one isolated snapshot per JVM. Constant-cardinality counters use LongAdder. Sample reservation is atomic and bounded; retained sequence is observer order, not a causal clock. Prefix selection filters samples only. No sample of an event is not evidence that the event never occurred. After convergence, RECEIVE must equal the sum of the three import outcomes.

Configuration version updates are not implemented. Reading native deltas during one computation does not supply an API to modify a policy and correctly retract its old effects. This remains an explicit research task.

Bootstrap compiles `BgpRoutingProcess`, `RouteMessageObserver`, and the probe against pinned existing jars, putting the resulting classes first on the classpath. It records source and class hashes. This checks the actual edited engine class, but is not a full clean source build of the repository. Bazel targets are provided separately. Any future engine changes must expand the compiled source set or use a fresh Bazel runtime; do not silently execute stale source from a jar.
