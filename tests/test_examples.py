"""Tie independent literal certificates to the constructors and general verifier."""
from io import StringIO
from pathlib import Path
import unittest

from construct import cycle, write
from verify import verify

DATA = Path(__file__).resolve().parents[1] / 'data'


class Examples(unittest.TestCase):
    def test_fixed_binary(self):
        self.assertEqual(''.join(map(str, cycle(2, 4, method='support'))), '0000100110101111')

    def test_files(self):
        for q, k, name in [(2, 6, 'binary-six'), (3, 3, 'ternary-three')]:
            f = StringIO()
            write(q, k, f)
            content = (DATA / (name+'.txt')).read_text(encoding='ascii')
            self.assertEqual(content.split(), f.getvalue().split())
            self.assertEqual(verify(StringIO(content))[4], [q**i for i in range(1, k+1)])

    def test_six_shift(self):
        c = tuple(cycle(3, 6, method='support'))
        self.assertEqual(c[:6], (0,)*6)
        t = c[29:] + c[:29] + c[29:34]
        self.assertEqual([i for i in range(len(c)) if t[i:i+5] == (2, 2, 0, 2, 1)],
                         [162, 282, 726])
        sample = (DATA / 'six-cut29.txt').read_text(encoding='ascii')
        for shift in range(4):
            tokens = [str(x) + ('*' if (i+shift)%6 == 5 else '') for i, x in enumerate(t)]
            f = StringIO('3 6\n'+' '.join(tokens))
            if shift == 0:
                with self.assertRaisesRegex(ValueError, r'missed length-5 factor \[2, 2, 0, 2, 1\]'):
                    verify(f)
            else:
                self.assertEqual(verify(f)[3:], (122, [3, 9, 27, 81, 243, 729]))
            if shift == 1:
                self.assertEqual(sample.split()[2:], tokens)
