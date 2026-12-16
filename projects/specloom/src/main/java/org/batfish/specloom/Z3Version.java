package org.batfish.specloom;

import org.batfish.version.Versioned;

public class Z3Version implements Versioned {
  private static final String NAME = "Z3";
  private static final String VERSION = getVersionStatic();

  @Override
  public String getName() {
    return NAME;
  }

  @Override
  public String getVersion() {
    return VERSION;
  }

  private static String getVersionStatic() {
    try {
      return com.microsoft.z3.Version.getString();
    } catch (Throwable e) {
      return UNKNOWN_VERSION;
    }
  }
}
