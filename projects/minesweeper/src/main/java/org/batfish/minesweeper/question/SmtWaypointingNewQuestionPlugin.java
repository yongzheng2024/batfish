package org.batfish.minesweeper.question;

import com.fasterxml.jackson.annotation.JsonProperty;
import com.google.auto.service.AutoService;
import org.batfish.common.NetworkSnapshot;
import org.batfish.common.plugin.Plugin;
import org.batfish.datamodel.answers.AnswerElement;
import org.batfish.minesweeper.smt.PropertyChecker;

@AutoService(Plugin.class)
public class SmtWaypointingNewQuestionPlugin extends SmtForwardingPropertyPlugin {
  @Override
  protected WaypointingNewQuestion createQuestion() {
    return new WaypointingNewQuestion();
  }

  public static class WaypointingNewQuestion extends ForwardingQuestion {
    private String _waypoint;

    @JsonProperty("waypoint")
    public String getWaypoint() {
      return _waypoint;
    }

    @JsonProperty("waypoint")
    public void setWaypoint(String waypoint) {
      _waypoint = waypoint;
    }

    @Override
    public String getName() {
      return "smt-waypointing-new";
    }

    @Override
    AnswerElement check(PropertyChecker checker, NetworkSnapshot snapshot) {
      return checker.checkWaypointingNew(snapshot, this, _waypoint);
    }
  }
}
