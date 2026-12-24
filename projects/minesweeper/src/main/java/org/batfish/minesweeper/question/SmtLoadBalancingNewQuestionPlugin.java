package org.batfish.minesweeper.question;

import com.fasterxml.jackson.annotation.JsonProperty;
import com.google.auto.service.AutoService;
import org.batfish.common.NetworkSnapshot;
import org.batfish.common.plugin.Plugin;
import org.batfish.datamodel.answers.AnswerElement;
import org.batfish.minesweeper.smt.PropertyChecker;

@AutoService(Plugin.class)
public class SmtLoadBalancingNewQuestionPlugin extends SmtForwardingPropertyPlugin {
  @Override
  protected LoadBalancingNewQuestion createQuestion() {
    return new LoadBalancingNewQuestion();
  }

  public static class LoadBalancingNewQuestion extends ForwardingQuestion {
    private int _numRoutes;

    @JsonProperty("numRoutes")
    public int getNumRoutes() {
      return _numRoutes;
    }

    @JsonProperty("numRoutes")
    public void setNumRoutes(int numRoutes) {
      _numRoutes = numRoutes;
    }

    @Override
    public String getName() {
      return "smt-load-balancing-new";
    }

    @Override
    AnswerElement check(PropertyChecker checker, NetworkSnapshot snapshot) {
      return checker.checkLoadBalancingNew(snapshot, this, _numRoutes);
    }
  }
}
