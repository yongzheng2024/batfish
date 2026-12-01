#!/usr/bin/env python3
"""Create a separate Internet2 snapshot with the original IPv4 core iBGP groups restored.

Only removes the existing comment layer; does not invent neighbors or rewrite policies.
The source snapshot and all other disabled groups are preserved.
"""
import argparse
from pathlib import Path
import re
import shutil


def restore(text):
    lines = []
    depth = 0
    restored = 0
    for line in text.splitlines(keepends=True):
        start = re.match(r'^(\s*)# \[DISABLED iBGP\] group INTERNET2 \{\s*$', line)
        if start:
            if depth:
                raise ValueError('nested disabled group marker')
            line = start[1] + 'group INTERNET2 {\n'
            restored += 1
        elif depth:
            comment = re.match(r'^(\s*)# ?(.*?)(\r?\n)?$', line)
            if not comment:
                raise ValueError('uncommented line in disabled iBGP block')
            line = comment[1] + comment[2] + (comment[3] or '')
        if start or depth:
            # These retained group blocks contain quoted descriptions but no block comments.
            syntax = re.sub(r'"(?:\\.|[^"\\])*"', '', line).split('#', 1)[0]
            if '/*' in syntax or '*/' in syntax:
                raise ValueError('review block comments before restoring this group')
            depth += syntax.count('{') - syntax.count('}')
            if depth < 0:
                raise ValueError('unbalanced disabled iBGP block')
        lines.append(line)
    if depth:
        raise ValueError('unterminated disabled iBGP block')
    return ''.join(lines), restored


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('destination', type=Path)
    args = parser.parse_args()
    if args.destination.exists():
        parser.error('destination must be fresh')
    converted = {}
    for path in sorted((args.source / 'configs').iterdir()):
        if path.is_file():
            converted[path.name] = restore(path.read_text())
    count = sum(n for _, n in converted.values())
    if count != 10:
        parser.error(f'expected ten retained IPv4 core groups, found {count}')
    shutil.copytree(args.source, args.destination)
    for name, (text, _) in converted.items():
        (args.destination / 'configs' / name).write_text(text)
    print(f'Restored {count} original IPv4 core groups in {args.destination}')


if __name__ == '__main__':
    main()
