package org.batfish.minesweeper.smt;

import static org.junit.Assert.assertEquals;

import com.google.common.collect.ImmutableSet;
import com.google.common.collect.ImmutableSortedSet;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Status;
import java.util.TreeMap;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.ConfigurationFormat;
import org.batfish.datamodel.FlowDisposition;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpWildcard;
import org.batfish.datamodel.NetworkFactory;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.StaticRoute;
import org.batfish.main.Batfish;
import org.batfish.main.BatfishTestUtils;
import org.batfish.minesweeper.Graph;
import org.batfish.minesweeper.GraphEdge;
import org.batfish.minesweeper.question.HeaderQuestion;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Distinguish local receipt, external delivery and discard within a single destination prefix. */
public class DeliveryEncodingTest {
  @Rule public TemporaryFolder folder = new TemporaryFolder();
  private static final Prefix DEST = Prefix.parse("203.0.113.0/24");

  private Encoder encode(String name, String address, ConfigurationFormat format, StaticRoute... routes)
      throws Exception {
    NetworkFactory nf = new NetworkFactory();
    Configuration c =
        nf.configurationBuilder().setHostname("r").setConfigurationFormat(format).build();
    nf.vrfBuilder().setName(Configuration.DEFAULT_VRF_NAME).setOwner(c).build();
    nf.interfaceBuilder()
        .setOwner(c)
        .setVrf(c.getDefaultVrf())
        .setName(name)
        .setAddress(ConcreteInterfaceAddress.parse(address))
        .build();
    c.getDefaultVrf().setStaticRoutes(ImmutableSortedSet.copyOf(routes));
    TreeMap<String, Configuration> configs = new TreeMap<>();
    configs.put("r", c);
    Batfish bf = BatfishTestUtils.getBatfish(configs, folder);
    HeaderQuestion q = new HeaderQuestion();
    q.setDstIps(ImmutableSet.of(IpWildcard.create(DEST)));
    Encoder e = new Encoder(new Graph(bf, bf.getSnapshot()), q, folder.newFolder().toPath());
    e.computeEncoding();
    return e;
  }

  private static void check(
      Encoder e, String address, FlowDisposition disposition, BoolExpr... expected) {
    e.getSolver().push();
    e.getSolver()
        .add(
            e.getCtx()
                .mkEq(
                    e.getMainSlice().getSymbolicPacket().getDstIp(),
                    e.getCtx().mkBV(Ip.parse(address).asLong(), 32)));
    assertEquals(address, Status.SATISFIABLE, e.getSolver().check());
    if (disposition != null) {
      CounterExample trace = new CounterExample(e.getSolver().getModel());
      assertEquals(disposition, trace.buildFlowTrace(e, "r").getSecond().getDisposition());
    }
    e.getSolver().add(e.getCtx().mkNot(e.getCtx().mkAnd(expected)));
    assertEquals(address, Status.UNSATISFIABLE, e.getSolver().check());
    e.getSolver().pop();
  }

  @Test
  public void localReceiptDoesNotTransmit() throws Exception {
    for (String name : new String[] {"Loopback0", "Ethernet0"}) {
      Encoder e = encode(name, "203.0.113.1/24", ConfigurationFormat.CISCO_IOS);
      try {
        EncoderSlice slice = e.getMainSlice();
        GraphEdge edge = slice.getGraph().getEdgeMap().get("r").get(0);
        BoolExpr reached =
            new PropertyAdder(slice).instrumentReachability(ImmutableSet.of(edge)).get("r");
        BoolExpr control = slice.getSymbolicDecisions().getControlForwarding().get("r", edge);
        BoolExpr data = slice.getSymbolicDecisions().getDataForwarding().get("r", edge);
        check(
            e,
            "203.0.113.1",
            FlowDisposition.ACCEPTED,
            reached,
            e.getCtx().mkNot(control),
            e.getCtx().mkNot(data));
        check(e, "203.0.113.2", null, reached, control, data);
      } finally {
        e.getCtx().close();
      }
    }
  }

  @Test
  public void hostOwnsOnlyItsAddress() throws Exception {
    Encoder e = encode("eth0", "203.0.113.1/24", ConfigurationFormat.HOST);
    try {
      EncoderSlice slice = e.getMainSlice();
      BoolExpr reached =
          new PropertyAdder(slice)
              .instrumentReachability(ImmutableSet.copyOf(slice.getGraph().getEdgeMap().get("r")))
              .get("r");
      check(e, "203.0.113.1", FlowDisposition.ACCEPTED, reached);
      check(e, "203.0.113.2", null, e.getCtx().mkNot(reached));
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void moreSpecificDiscardIsNotAnExit() throws Exception {
    Encoder e =
        encode(
            "exit",
            "172.16.1.201/30",
            ConfigurationFormat.CISCO_IOS,
            StaticRoute.testBuilder()
                .setNetwork(DEST)
                .setNextHopInterface("exit")
                .setAdministrativeCost(1)
                .build(),
            StaticRoute.testBuilder()
                .setNetwork(Prefix.parse("203.0.113.128/25"))
                .setNextHopInterface(Interface.NULL_INTERFACE_NAME)
                .setAdministrativeCost(1)
                .build());
    try {
      EncoderSlice slice = e.getMainSlice();
      ImmutableSet<GraphEdge> edges = ImmutableSet.copyOf(slice.getGraph().getEdgeMap().get("r"));
      BoolExpr reached = new PropertyAdder(slice).instrumentReachability(edges).get("r");
      GraphEdge discard = edges.stream().filter(GraphEdge::isNullEdge).findFirst().get();
      BoolExpr data = slice.getSymbolicDecisions().getDataForwarding().get("r", discard);
      check(e, "203.0.113.127", FlowDisposition.EXITS_NETWORK, reached);
      check(
          e,
          "203.0.113.128",
          FlowDisposition.NULL_ROUTED,
          e.getCtx().mkNot(reached),
          e.getCtx().mkNot(data));
    } finally {
      e.getCtx().close();
    }
  }
}
