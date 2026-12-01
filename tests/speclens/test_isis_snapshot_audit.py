"""Checks for the independent concrete SPF oracle used by snapshot diagnostics."""
import unittest

from audit_isis_snapshot import distances, MAX_LINK, MAX_PATH


class SnapshotSpfOracleTest(unittest.TestCase):
    def test_directed_costs_and_overload_endpoint(self):
        graph = {'a': [('b', 5, 'b'), ('c', 30, 'c')],
                 'b': [('c', 5, 'c'), ('d', 4, 'd')],
                 'c': [('d', 1, 'd')]}
        self.assertEqual(distances('a', graph, set()), {'a': 0, 'b': 5, 'c': 10, 'd': 9})
        self.assertEqual(distances('a', graph, {'b'}), {'a': 0, 'b': 5, 'c': 30, 'd': 31})
        # An overloaded source still uses its own paths; reverse reachability is not implied.
        self.assertEqual(distances('b', graph, {'b'}), {'b': 0, 'c': 5, 'd': 4})

    def test_link_and_path_metric_limits_are_distinct(self):
        self.assertEqual(distances('a', {'a': [('b', MAX_LINK, 'b')]}, set()), {'a': 0})
        graph = {str(i): [(str(i + 1), MAX_LINK - 1, str(i + 1))] for i in range(260)}
        result = distances('0', graph, set())
        last = (MAX_PATH - 1) // (MAX_LINK - 1)
        self.assertEqual(result[str(last)], last * (MAX_LINK - 1))
        self.assertNotIn(str(last + 1), result)


if __name__ == '__main__':
    unittest.main()
