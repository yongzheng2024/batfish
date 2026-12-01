package org.batfish.minesweeper.question;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import org.batfish.common.util.BatfishObjectMapper;
import org.batfish.minesweeper.question.SmtReachabilityQuestionPlugin.ReachabilityQuestion;
import org.junit.Test;

/**
 * Transport of the construction-time optimization setting; policies remain native in either mode.
 */
public final class HeaderQuestionTest {
  @Test
  public void testFullEncodingDefaultsOff() {
    assertFalse(new HeaderQuestion().getFullEncoding());
    assertFalse(new HeaderQuestion().getFullRepair());
    assertFalse(new ReachabilityQuestion().getFullEncoding());
  }

  @Test
  public void testFullRepairImpliesFullEncodingAndSurvivesTransport() {
    ReachabilityQuestion q = new ReachabilityQuestion();
    q.setFullRepair(true);
    q.setFullEncoding(false);
    assertTrue(q.getFullEncoding());
    assertTrue(new HeaderQuestion(q).getFullRepair());
    ReachabilityQuestion copy = BatfishObjectMapper.clone(q, ReachabilityQuestion.class);
    assertTrue(copy.getFullRepair());
    assertTrue(copy.getFullEncoding());
    q.setFullRepair(false);
    assertFalse(q.getFullEncoding());
    assertTrue(copy.getFullRepair());
  }

  @Test
  public void testCopyPreservesSetting() {
    HeaderQuestion original = new HeaderQuestion();
    original.setFullEncoding(true);
    HeaderQuestion copy = new HeaderQuestion(original);
    original.setFullEncoding(false);
    assertTrue(copy.getFullEncoding());
    assertFalse(new HeaderQuestion(original).getFullEncoding());
  }

  @Test
  public void testJsonRoundTrip() {
    ReachabilityQuestion q = new ReachabilityQuestion();
    q.setFullEncoding(true);
    assertTrue(BatfishObjectMapper.clone(q, ReachabilityQuestion.class).getFullEncoding());
    q.setFullEncoding(false);
    assertFalse(BatfishObjectMapper.clone(q, ReachabilityQuestion.class).getFullEncoding());
  }
}
