package org.batfish.minesweeper.question;

import com.google.auto.service.AutoService;
import org.batfish.common.NetworkSnapshot;
import org.batfish.common.plugin.Plugin;
import org.batfish.datamodel.answers.AnswerElement;
import org.batfish.minesweeper.smt.PropertyChecker;

@AutoService(Plugin.class)
public class SmtIsolationNewQuestionPlugin extends SmtForwardingPropertyPlugin {
  @Override
  protected IsolationNewQuestion createQuestion() {
    return new IsolationNewQuestion();
  }

  public static class IsolationNewQuestion extends ForwardingQuestion {
    @Override
    public String getName() {
      return "smt-isolation-new";
    }

    @Override
    AnswerElement check(PropertyChecker checker, NetworkSnapshot snapshot) {
      return checker.checkIsolationNew(snapshot, this);
    }
  }
}
