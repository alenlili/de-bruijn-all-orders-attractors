"""Historical formats and exact agreement on published certificates."""
import io
import json
from pathlib import Path
import unittest

from construct import cycle, write
from verify import Seen, verify

ARCHIVE = Path(__file__).resolve().parents[1] / 'history' / 'snapshot'


class Published(unittest.TestCase):
    def test_archived_words(self):
        for q in (3, 4, 5):
            for k, file in [(4, f'order-four/q{q}.json'), (6, f'order-six/q{q}.txt')]:
                text = (ARCHIVE / file).read_text(encoding='utf-8-sig')
                fresh = io.StringIO()
                cut = 29 if (q, k) == (5, 4) else 0
                write(q, k, fresh, method='support', cut=cut)
                self.assertEqual(verify(io.StringIO(text)), verify(io.StringIO(fresh.getvalue())))
                if k == 4:
                    old = json.loads(text)
                    self.assertEqual(old['base_cycle'], list(cycle(q, k, method='support')))
                    self.assertEqual(old['cut'], cut)
                    self.assertEqual(old['marks'], list(range(3, q**4+3, 4)))
                else:
                    self.assertEqual(text.split()[2:], fresh.getvalue().split()[2:])

    def test_bad_formats(self):
        old = json.loads((ARCHIVE / 'order-four/q3.json').read_text(encoding='utf8'))
        for altered in [dict(old, cut=True), dict(old, marks=[3]*21),
                        dict(old, base_cycle=old['base_cycle'][:-1]), dict(old, marks=[84])]:
            with self.assertRaises(ValueError):
                verify(io.StringIO(json.dumps(altered)))
        for text in ['sigma 2\n', '2 1\n0* 1**', '2 1\n+0* 1*', '2 1\n0* ١*', '1 2\n0 1*']:
            with self.assertRaises(ValueError):
                verify(io.StringIO(text))

    def test_chunk_boundary(self):
        seen = Seen()
        for i in range(8194):
            if i != 4096:
                self.assertTrue(seen.add(i))
        self.assertFalse(seen.add(8192))
        self.assertEqual(seen.first_missing(), 4096)
        self.assertTrue(seen.add(4096))
        self.assertEqual(seen.first_missing(), 8194)
