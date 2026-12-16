package org.batfish.specloom.smt.matchers;

import org.batfish.specloom.answers.SmtReachabilityAnswerElement;
import org.batfish.specloom.smt.VerificationResult;
import org.batfish.specloom.smt.matchers.SmtReachabilityAnswerElementMatchersImpl.HasVerificationResult;
import org.hamcrest.Matcher;

public final class SmtReachabilityAnswerElementMatchers {
  private SmtReachabilityAnswerElementMatchers() {}

  public static Matcher<SmtReachabilityAnswerElement> hasVerificationResult(
      Matcher<VerificationResult> matcher) {
    return new HasVerificationResult(matcher);
  }
}
