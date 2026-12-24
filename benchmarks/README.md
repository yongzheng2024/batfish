# External prefixes in the BGP snapshots

Each origin router uses one unpeered `GigabitEthernet1/0` for all its external
prefixes. Each BGP `network` has a matching interface static route. For example,
`PeerGeneva_8` in Bics uses the following configuration.

```text
interface GigabitEthernet1/0
 description External network
 ip address 172.17.9.201 255.255.255.252
 no shutdown
!
ip route 128.0.8.0 255.255.255.0 GigabitEthernet1/0
```

The property still targets the origin router and the advertised prefix. A packet
that leaves this interface reaches the external network (`EXITS_NETWORK`).
Packets addressed to a router's own IP terminate locally. A selected discard
route drops the packet, even when its prefix appears in the property.

## Address plan

Number each router's external interface `.201/30` within its device block.
The subnet starts at `.200`, `.202` stays unassigned and `.203` is the broadcast
address. Keep this subnet outside every advertised prefix and every other
interface subnet in that snapshot. Synthetic loopbacks use `.101/32`.

| Snapshot | Device block | Device number |
| --- | --- | --- |
| User study and Lines | `192.18.N.x` | Existing loopback number, AS divided by 100 |
| Bics, Columbus and USCarrier | `172.16.N.x` | Internal AS divided by 10 |
| Their external peers | `172.17.N.x` | (AS − 10000) divided by 10, so AS 10090 uses 9 |
| FatTrees | `172.(16 + N // 256).(N % 256).x` | Edge number N, equal to its AS |
| Internet2 connectors | `172.31.N.x` | 10 × site number + connector number |

Internet2 reuses some ASNs. Site numbers 1 through 10 correspond to ATLA, CHIC,
CLEV, HOUS, KANS, LOSA, NEWY32AOA, SALT, SEAT and WASH. Connector numbers start
at 1 in the original filename order. Keep existing assignments when adding
connectors. For example, `chic-wiscr` uses `172.31.26.201/30`. Production
peering and loopback addresses stay unchanged.
