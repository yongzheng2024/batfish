package org.batfish.minesweeper.question;

import com.google.auto.service.AutoService;
import org.batfish.common.NetworkSnapshot;
import org.batfish.common.plugin.Plugin;
import org.batfish.datamodel.answers.AnswerElement;
import org.batfish.minesweeper.smt.PropertyChecker;

@AutoService(Plugin.class)
public class SmtReachabilityNewQuestionPlugin extends SmtForwardingPropertyPlugin {
  @Override
  protected ReachabilityNewQuestion createQuestion() {
    return new ReachabilityNewQuestion();
  }

  public static class ReachabilityNewQuestion extends ForwardingQuestion {
    @Override
    public String getName() {
      return "smt-reachability-new";
    }

    @Override
    AnswerElement check(PropertyChecker checker, NetworkSnapshot snapshot) {
      return checker.checkReachabilityNew(snapshot, this);
    }
  }
}
