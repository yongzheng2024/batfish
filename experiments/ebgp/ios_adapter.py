"""Audited IOS lab adapter; unsupported forwarding statements fail closed.

Original text is retained for emission. Peer-group expansion is only an internal
model view, checked against native simulation of the unflattened configuration.
This is not a general IOS parser. Ignored commands are reported, not discarded
from candidate files. Additional-paths knobs do not enable eBGP add-path in the
pinned Batfish version (BgpSessionProperties.computeAdditionalPaths).
"""
import ipaddress
import re

from predicate_flow import require

# Explicit non-routing lab boilerplate, not blanket ignore-prefix rules.
INERT = re.compile(r'(?:version 15\.2|service timestamps (?:debug|log) datetime msec|'
    r'boot-(?:start|end)-marker|no aaa new-model|no ip icmp rate-limit unreachable|'
    r'ip cef|no ipv6 cef|no ip domain lookup|ip domain name \S+|'
    r'multilink bundle-name authenticated|ip tcp synwait-time \d+|'
    r'ip forward-protocol nd|no ip http (?:server|secure-server)|control-plane|'
    r'line (?:con 0|aux 0|vty 0 4)|exec-timeout \d+ \d+|privilege level 15|'
    r'logging synchronous|stopbits 1|login|bgp log-neighbor-changes|'
    r'media-type gbic|speed 1000|duplex (?:auto|full)|negotiation auto)')


def normalize(text):
    output, ignored, groups, members, neighbors = [], [], set(), {}, {}
    interface, interface_lines, section = None, [], None
    multipath, prepend, current = False, {}, None
    def flush_interface():
        nonlocal interface, interface_lines
        if interface is None: return
        if 'shutdown' not in interface_lines:
            require(any(s.startswith('ip address ') for s in interface_lines), 'Unnumbered active interface')
            output.append('interface '+interface)
            output.extend(' '+s for s in interface_lines if s != 'no ip address')
        else:
            ignored.append(dict(statement='interface '+interface, reason='Administratively shutdown; no forwarding interface'))
        interface, interface_lines = None, []
    for raw in text.splitlines():
        line = ' '.join(raw.split())
        if not line or line.startswith('!'): continue
        if not raw.startswith(' '):
            flush_interface()
            section = None
            if line.startswith('interface '):
                interface = line.split()[1]; section = 'interface'; continue
            if line.startswith('router bgp '): section = 'bgp'
            match = re.fullmatch(r'route-map (\S+) (permit|deny) (\d+)', line)
            current = (match[1], int(match[3])) if match else None
        if INERT.fullmatch(line):
            ignored.append(dict(statement=line, reason='No effect on supported IPv4 route/message semantics')); continue
        if interface is not None:
            require(line in ('shutdown', 'no shutdown', 'no ip address') or
                    re.fullmatch(r'ip address \S+ \S+', line), 'Unsupported interface command: '+line)
            interface_lines.append(line); continue
        if section == 'bgp':
            m = re.fullmatch(r'neighbor (\S+) (.+)', line)
            if m:
                key, command = m.groups()
                if command == 'peer-group': groups.add(key)
                elif command.startswith('peer-group '):
                    require(key not in members, 'Repeated peer-group membership')
                    members[key] = command.split()[1]
                else: neighbors.setdefault(key, []).append(command)
                continue
            if line in ('bgp additional-paths select all', 'bgp additional-paths send receive', 'bgp dampening'):
                ignored.append(dict(statement=line, reason='Pinned native eBGP ignores add-path; steady-state native computation does not model dampening')); continue
            m = re.fullmatch(r'maximum-paths(?: (ibgp|eibgp|ebgp))? (\d+)', line)
            if m:
                if m[1] != 'ibgp': multipath = int(m[2]) > 1
                ignored.append(dict(statement=line, reason='Native models maximum-paths > 1 as unlimited multipath, not a count cap')); continue
        m = re.fullmatch(r'\s*set as-path prepend (\d+(?: \d+)*)', line)
        if m:
            require(current is not None and current not in prepend, 'Invalid repeated/unscoped prepend')
            prepend[current] = tuple(map(int, m[1].split()))
            require(all(0 < x <= 0xffffffff for x in prepend[current]), 'Invalid prepend ASN')
            continue
        # IOS numeric community-list names used by the supplied lab.
        line = re.sub(r'^ip community-list (\d+) (permit|deny) ', r'ip community-list standard \1 \2 ', line)
        m = re.fullmatch(r'(ip prefix-list \S+ seq \d+ (?:permit|deny) )\s*(\S+)(.*)', line)
        if m:
            line = m[1]+str(ipaddress.IPv4Network(m[2], strict=False))+m[3]
        output.append((' ' if raw.startswith(' ') else '')+line)
    flush_interface()
    require(groups <= set(neighbors), 'Empty/undefined peer group')
    require(set(members.values()) <= groups, 'Unknown inherited peer group')
    peer_lines = []
    for address in sorted((set(neighbors)-groups) | set(members)):
        ipaddress.IPv4Address(address)
        commands = {}
        for command in neighbors.get(members.get(address), [])+neighbors.get(address, []):
            require(command == 'activate' or command in ('send-community', 'send-community standard', 'send-community both')
                    or re.fullmatch(r'remote-as \d+|route-map \S+ (?:in|out)', command), 'Unsupported peer command: '+command)
            key = 'route-map '+command.split()[-1] if command.startswith('route-map ') else command.split()[0]
            commands[key] = command
        peer_lines.extend(' neighbor '+address+' '+command for command in commands.values())
    # Neighbor declarations are global in this restricted IPv4-only model.
    bgp = next(i for i, line in enumerate(output) if line.startswith('router bgp '))
    output[bgp+1:bgp+1] = peer_lines
    return '\n'.join(output)+'\n', dict(ignored=ignored, multipath=multipath, prepend=prepend)


def parse_ios(text):
    from message_flow import parse_extended
    normalized, metadata = normalize(text)
    router = parse_extended(normalized)
    router.text = text
    router.multipath = metadata['multipath']
    router.adapter_audit = metadata['ignored']
    for (name, sequence), asns in metadata['prepend'].items():
        router.policies[name][sequence]['prepend'] = asns
    require(not router.multipath or router.as_path_relax, 'ECMP requires explicit multipath-relax in this model')
    return router


def connected_origins(configs):
    """User-authorized environment change, separate from synthesized repair."""
    result, edits = {}, []
    for node, text in configs.items():
        networks = {str(ipaddress.IPv4Network(a+'/'+mask)) for a,mask in re.findall(r'^\s+network (\S+)\s+mask (\S+)$', text, re.M)}
        used = {int(x) for x in re.findall(r'^interface Loopback(\d+)$', text, re.M)}
        def change(match):
            network = ipaddress.IPv4Network(match[1]+'/'+match[2])
            require(str(network) in networks, 'Null0 static not backing an advertised origin; no automatic environment conversion')
            number = 1
            while number in used: number += 1
            used.add(number)
            address = network.network_address + (1 if network.prefixlen < 31 else 0)
            replacement = f'interface Loopback{number}\n ip address {address} {network.netmask}\n!'
            edits.append(dict(device=node, before=match[0], after=replacement, prefix=str(network)))
            return replacement
        result[node] = re.sub(r'^ip route[ \t]+(\S+)[ \t]+(\S+)[ \t]+Null0$', change, text, flags=re.M)
    return result, edits
