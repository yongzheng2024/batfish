package org.batfish.starloom;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertTrue;

import java.util.List;
import java.util.Map;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.TimeUnit;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.StaticRoute;
import org.batfish.dataplane.ibdp.RouteMessageObserver;
import org.junit.After;
import org.junit.Test;

public class RouteMessageObserverTest {
  private static final StaticRoute ROUTE =
      StaticRoute.builder()
          .setNetwork(Prefix.parse("192.0.2.0/24"))
          .setAdministrativeCost(1)
          .setNextHopInterface("Null0")
          .build();

  private static void receive(String action) {
    RouteMessageObserver.record(
        RouteMessageObserver.Stage.RECEIVE, "a", "b", "default", null, action, ROUTE, null);
  }

  @After
  public void stop() {
    RouteMessageObserver.stop();
  }

  @Test
  public void testDisabledAndZeroLimit() {
    RouteMessageObserver.start(-1, null);
    receive("ADD");
    assertEquals(false, RouteMessageObserver.snapshot().get("enabled"));
    RouteMessageObserver.start(0, null);
    receive("WITHDRAW");
    Map<String, Object> snapshot = RouteMessageObserver.snapshot();
    assertEquals(1L, snapshot.get("received_withdrawals"));
    assertEquals(1L, snapshot.get("omitted_events"));
    assertTrue(((List<?>) snapshot.get("samples")).isEmpty());
  }

  @Test
  public void testPrefixFilterDoesNotFilterGlobalCounters() {
    RouteMessageObserver.start(10, "198.51.100.0/24");
    receive("ADD");
    Map<String, Object> snapshot = RouteMessageObserver.snapshot();
    assertEquals(1L, ((Map<?, ?>) snapshot.get("counts")).get("RECEIVE"));
    assertEquals(0L, snapshot.get("eligible_events"));
  }

  @Test
  public void testConcurrentBoundedSamplingAndExactCounting() throws Exception {
    RouteMessageObserver.start(7, null);
    ExecutorService executor = Executors.newFixedThreadPool(4);
    for (int worker = 0; worker < 4; worker++) {
      executor.submit(
          () -> {
            for (int i = 0; i < 1000; i++) {
              receive("ADD");
            }
          });
    }
    executor.shutdown();
    assertTrue(executor.awaitTermination(10, TimeUnit.SECONDS));
    Map<String, Object> snapshot = RouteMessageObserver.snapshot();
    assertEquals(4000L, ((Map<?, ?>) snapshot.get("counts")).get("RECEIVE"));
    assertEquals(3993L, snapshot.get("omitted_events"));
    assertEquals(7, ((List<?>) snapshot.get("samples")).size());
  }
}
