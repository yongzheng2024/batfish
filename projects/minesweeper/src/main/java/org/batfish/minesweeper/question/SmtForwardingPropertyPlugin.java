package org.batfish.minesweeper.question;

import org.batfish.common.Answerer;
import org.batfish.common.NetworkSnapshot;
import org.batfish.common.bdd.BDDPacket;
import org.batfish.common.plugin.IBatfish;
import org.batfish.datamodel.answers.AnswerElement;
import org.batfish.datamodel.questions.Question;
import org.batfish.minesweeper.smt.PropertyChecker;
import org.batfish.question.QuestionPlugin;

/** Common answerer for the single-packet forwarding predicates. */
public abstract class SmtForwardingPropertyPlugin extends QuestionPlugin {
  public abstract static class ForwardingQuestion extends HeaderLocationQuestion {
    @Override
    public final boolean getDataPlane() {
      return false;
    }

    abstract AnswerElement check(PropertyChecker checker, NetworkSnapshot snapshot);
  }

  @Override
  protected abstract ForwardingQuestion createQuestion();

  @Override
  protected final Answerer createAnswerer(Question question, IBatfish batfish) {
    return new Answerer(question, batfish) {
      @Override
      public AnswerElement answer(NetworkSnapshot snapshot) {
        return ((ForwardingQuestion) _question)
            .check(new PropertyChecker(new BDDPacket(), _batfish), snapshot);
      }
    };
  }
}
