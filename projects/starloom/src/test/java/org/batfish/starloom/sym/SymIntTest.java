package org.batfish.starloom.sym;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import org.junit.Test;

/** Integer feasibility with shared terms, cancellation and bounded domains. */
public final class SymIntTest {
  @Test
  public void affineCancellationAndTouchingDomains() {
    SymInt x = SymInt.symbolicVar("cost", -2, 4);
    SymInt y = SymInt.symbolicVar("delay", 1, 3);
    SymInt a = x.add(y).addConstant(7);
    SymInt b = SymInt.withSymbolicDelta(7, "delay", 1, 3).add(x);
    assertEquals(6L, a.getMinValue());
    assertEquals(14L, a.getMaxValue());
    assertEquals(SymInt.Order.DEFINITELY_EQUAL, a.compareDomain(b));
    assertFalse(a.canBeGreaterThan(b));
    assertFalse(a.canBeLessThan(b));
    assertFalse(a.canEqual(b.addConstant(1)));
    SymInt z = SymInt.symbolicVar("other", 14, 20);
    assertEquals(SymInt.Order.MAY_BE_LESS_OR_EQUAL, a.compareDomain(z));
    assertTrue(a.canEqual(z));
    assertTrue(a.canBeLessThan(z));
    assertFalse(a.canBeGreaterThan(z));
  }

  @Test
  public void partiallySharedTermsAndIntegerHolesRequireAWitness() {
    SymInt x = SymInt.symbolicVar("x", 0, 3);
    SymInt y = SymInt.symbolicVar("y", 1, 2);
    SymInt sum = x.add(y);
    SymInt fixed = x.clampBounds(2, 2);
    // Every valuation has x+y > x. The only values of 2*x are 0, 2, 4 and 6.
    assertEquals(
        "ordering, strict inequalities, equality, parity, and singleton equality",
        ImmutableList.of(
            SymInt.Order.DEFINITELY_GREATER,
            false,
            true,
            false,
            false,
            SymInt.Order.DEFINITELY_EQUAL),
        ImmutableList.of(
            sum.compareDomain(x),
            sum.canBeLessThan(x),
            sum.canBeGreaterThan(x),
            sum.canEqual(x),
            x.add(x).canEqual(SymInt.concrete(3)),
            fixed.compareDomain(SymInt.concrete(2))));
  }
}
