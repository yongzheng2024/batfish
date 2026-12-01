package org.batfish.minesweeper;

import org.batfish.datamodel.BgpActivePeerConfig;
import org.batfish.datamodel.Interface;

/**
 * An overlay BGP session between real nodes, independent of underlay adjacency.
 *
 * <p>The endpoint interfaces are the actual interfaces owning the session addresses, not invented
 * iBGP interfaces. GraphEdge is retained as an adapter for the common import/export machinery; this
 * edge never carries data-plane forwarding or an independent physical-link failure.
 */
public final class BgpSession extends GraphEdge {
  private final BgpActivePeerConfig _localConfig;

  public BgpSession(
      Interface localInterface,
      Interface remoteInterface,
      String localNode,
      String remoteNode,
      BgpActivePeerConfig localConfig) {
    super(localInterface, remoteInterface, localNode, remoteNode, true, false);
    _localConfig = localConfig;
  }

  public BgpActivePeerConfig getLocalConfig() {
    return _localConfig;
  }

  @Override
  public String getName() {
    return "BGP-SESSION-" + _localConfig.getLocalIp() + "-" + _localConfig.getPeerAddress();
  }
}
