"""Load numbered SpecLens pipeline modules for contract tests."""
import importlib.util
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'speclens'))


def stage(number, name):
    spec = importlib.util.spec_from_file_location(name, ROOT / 'speclens' / f'{number}_{name}.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


stage1 = stage(1, 'router_level_subspec')
stage2 = stage(2, 'router_local_encoding')
