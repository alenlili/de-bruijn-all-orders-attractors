"""Arithmetic checks for branches too costly for explicit whole words."""
import unittest
from checks.phases import check, primitive
from rotations import lyndon


class LargeCases(unittest.TestCase):
    def test_primitive(self):
        for q in (2, 3, 4):
            for k in range(1, 8):
                self.assertEqual(primitive(q,k), k*sum(1 for _ in lyndon(q,k)))

    def test_exceptional(self):
        for q, k, flag in [(3,35,'c1'), (5,77,'S1'), (63,95,'S0'), (5,154,'S1'),
                           (48,1615,'last'), (48,1615,'protected')]:
            with self.subTest(q=q, k=k, flag=flag):
                self.assertGreater(check(q,k)[flag], 0)

    def test_trim_both_ends(self):
        # At d=11 the incoming coordinate equals h=1. Starting the Z_m
        # edge at zero requires the interior of the final root edge.
        stats = check(1304, 1771)
        self.assertEqual(stats['last'], 2)
        self.assertGreater(stats['protected'], 0)


if __name__ == '__main__':
    unittest.main()
