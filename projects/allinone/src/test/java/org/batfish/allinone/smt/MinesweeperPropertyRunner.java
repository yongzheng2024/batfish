package org.batfish.allinone.smt;

import com.fasterxml.jackson.databind.JsonNode;
import java.util.LinkedHashSet;
import java.util.Set;
import org.batfish.common.Answerer;
import org.batfish.datamodel.IpWildcard;
import org.batfish.datamodel.answers.AnswerElement;
import org.batfish.datamodel.questions.smt.EnvironmentType;
import org.batfish.main.Batfish;
import org.batfish.minesweeper.answers.SmtOneAnswerElement;
import org.batfish.minesweeper.answers.SmtReachabilityAnswerElement;
import org.batfish.minesweeper.question.HeaderLocationQuestion;
import org.batfish.minesweeper.question.SmtIsolationNewQuestionPlugin.IsolationNewQuestion;
import org.batfish.minesweeper.question.SmtLoadBalancingNewQuestionPlugin.LoadBalancingNewQuestion;
import org.batfish.minesweeper.question.SmtReachabilityNewQuestionPlugin.ReachabilityNewQuestion;
import org.batfish.minesweeper.question.SmtReachabilityQuestionPlugin.ReachabilityQuestion;
import org.batfish.minesweeper.question.SmtWaypointingNewQuestionPlugin.WaypointingNewQuestion;

/** Converts property specifications into Minesweeper questions and verifies their answers. */
final class MinesweeperPropertyRunner {
  private static final String PROPERTIES_FILE = "properties.json";

  private final Batfish _batfish;

  MinesweeperPropertyRunner(Batfish batfish) {
    _batfish = batfish;
  }

  boolean verify(JsonNode property) {
    HeaderLocationQuestion question = createQuestion(property);
    // The configuration-only simulation has no advertisements from unmodeled neighbors.
    // Match that input boundary in the symbolic query; modeled eBGP peers are unaffected.
    if (!_batfish
        .loadExternalBgpAnnouncements(
            _batfish.getSnapshot(), _batfish.loadConfigurations(_batfish.getSnapshot()))
        .isEmpty()) {
      throw new IllegalArgumentException(
          "Concrete external BGP advertisements require matching symbolic input constraints");
    }
    question.setBaseEnvironmentType(EnvironmentType.NONE);
    question.setIngressNodeRegex(requiredText(property, "ingressNodeRegex"));
    // Cornetto specifies a prefix alone. Existing reachability queries require a final node.
    if (question instanceof ReachabilityQuestion || property.has("finalNodeRegex")) {
      question.setFinalNodeRegex(requiredText(property, "finalNodeRegex"));
    }

    JsonNode dstIpsNode = property.get("dstIps");
    if (dstIpsNode == null || !dstIpsNode.isArray() || dstIpsNode.isEmpty()) {
      throw new IllegalArgumentException("dstIps must be a non-empty array in " + PROPERTIES_FILE);
    }
    Set<IpWildcard> dstIps = new LinkedHashSet<>();
    for (JsonNode dstIpNode : dstIpsNode) {
      if (!dstIpNode.isTextual()) {
        throw new IllegalArgumentException("Every dstIps value must be a string");
      }
      dstIps.add(IpWildcard.parse(dstIpNode.textValue()));
    }
    question.setDstIps(dstIps);

    JsonNode negateNode = property.get("negate");
    if (negateNode != null && !negateNode.isBoolean()) {
      throw new IllegalArgumentException("negate must be a boolean in " + PROPERTIES_FILE);
    }
    question.setNegate(negateNode != null && negateNode.booleanValue());

    AnswerElement answer = Answerer.create(question, _batfish).answer(_batfish.getSnapshot());
    if (answer instanceof SmtReachabilityAnswerElement) {
      return ((SmtReachabilityAnswerElement) answer).getResult().isVerified();
    }
    if (answer instanceof SmtOneAnswerElement) {
      return ((SmtOneAnswerElement) answer).getResult().isVerified();
    }
    throw new IllegalStateException("Unexpected SMT answer: " + answer.getClass().getSimpleName());
  }

  private static HeaderLocationQuestion createQuestion(JsonNode property) {
    String type = requiredText(property, "type");
    switch (type) {
      case "reachability":
        return new ReachabilityQuestion();
      case "isolation_new":
        return new IsolationNewQuestion();
      case "reachability_new":
        return new ReachabilityNewQuestion();
      case "load_balancing_new":
        if (property.has("numRoutes") && property.has("num_routes")) {
          throw new IllegalArgumentException("Specify only one of numRoutes and num_routes");
        }
        JsonNode count = property.path(property.has("numRoutes") ? "numRoutes" : "num_routes");
        if (!count.isIntegralNumber() || !count.canConvertToInt() || count.intValue() < 2) {
          throw new IllegalArgumentException("numRoutes must be an integer of at least 2");
        }
        LoadBalancingNewQuestion load = new LoadBalancingNewQuestion();
        load.setNumRoutes(count.intValue());
        return load;
      case "waypointing_new":
        WaypointingNewQuestion waypoint = new WaypointingNewQuestion();
        waypoint.setWaypoint(requiredText(property, "waypoint"));
        return waypoint;
      default:
        throw new IllegalArgumentException("Unsupported SMT property type: " + type);
    }
  }

  private static String requiredText(JsonNode property, String fieldName) {
    JsonNode field = property.get(fieldName);
    if (field == null || !field.isTextual() || field.textValue().isBlank()) {
      throw new IllegalArgumentException(
          fieldName + " must be a non-empty string in " + PROPERTIES_FILE);
    }
    return field.textValue();
  }
}
