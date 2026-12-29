"""Positive cases and regressions that deliberately violate one requirement."""
import io
import unittest
from verify import verify
from construct import write


def encode(q, k, base, marks=None):
    n = len(base)
    t = base + base[:k-1]
    if marks is None:
        marks = range(k-1, n+k-1, k)
    return io.StringIO(f'{q} {k}\n'+' '.join(x + ('*' if j in marks else '')
                                             for j, x in enumerate(t)))


class Verification(unittest.TestCase):
    def test_whittington(self):
        b = '000100201101202102211121222'
        with self.assertRaisesRegex(ValueError, r'missed length-2 factor \[1, 0\]'):
            verify(encode(3, 3, b))
        self.assertEqual(verify(encode(3, 3, b[-2:] + b[:-2]))[3:], (9, [3,9,27]))

    def test_other_marks(self):
        # A non-grid minimum sharp set can also succeed.
        self.assertEqual(verify(encode(2, 3, '00010111', {2, 4, 7}))[3:],
                         (3, [2,4,8]))

    def test_all_cuts_fail_for_one_cycle(self):
        # An independently enumerated example of the SCOPE2026 phenomenon
        # (4d487f87bd40). Nine marks force the grid on this unfolding.
        b = '000222021221012010011121102'
        for i in range(len(b)):
            want = ([0, 1], [2, 1], [2, 0])[i % 3]
            with self.subTest(cut=i), self.assertRaises(ValueError) as bad:
                verify(encode(3, 3, b[i:]+b[:i]))
            self.assertEqual(str(bad.exception), f'missed length-2 factor {want}')

    def test_bad(self):
        for f, reason in [(io.StringIO('2 2\n0 0* 1 1* 1'), 'prefix'),
                          (io.StringIO('2 2\n0 0* 1 1*'), 'length'),
                          (encode(2, 2, '0001'), 'repeated'),
                          (encode(2, 2, '0011', {0,1,3}), 'count'),
                          (encode(2, 2, '0011', {1,4}), 'window'),
                          (encode(2, 2, '0021'), 'alphabet')]:
            with self.assertRaisesRegex(ValueError, reason):
                verify(f)

    def test_generated(self):
        for q, k in [(1,19), (5,1), (7,2), (3,3), (2,6), (2,9), (3,6), (2,12)]:
            f = io.StringIO()
            write(q, k, f)
            f.seek(0)
            self.assertEqual(verify(f)[4], [q**j for j in range(1,k+1)])


if __name__ == '__main__':
    unittest.main()

