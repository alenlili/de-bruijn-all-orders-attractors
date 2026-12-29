"""Reconstruct the six-letter templates from the recipe in §9, without the constructor."""
from itertools import product
from pathlib import Path


def walk(s, seed, root):
    alphabet = '01234'[:s]
    out = {}
    for chars in product(alphabet, repeat=5):
        v = ''.join(chars)
        choices = [c for c in alphabet if len(set(v+c)) == s]
        for j in range(len(choices)-1, 0, -1):
            seed = 16807*seed % 2147483647
            h = (j+1)*seed // 2147483647
            choices[h], choices[j] = choices[j], choices[h]
        out[v] = choices
    stack, rev = [root], []
    while stack:
        v = stack[-1]
        if out[v]:
            stack.append(v[1:] + out[v].pop())
        else:
            rev.append(stack.pop())
    return root + ''.join(v[-1] for v in rev[-2::-1])


def main():
    expected = ['0000011111010111100100101010000101101001110001000110011011101100000',
                walk(3, 31, '00001'), walk(4, 12, '00012'), walk(5, 38, '00123')]
    text = (Path(__file__).resolve().parents[1] / 'data/tours.txt').read_text(encoding='ascii')
    if [''.join(part.split()) for part in text.strip().split('\n\n')] != expected:
        raise ValueError('the reconstructed walks differ from the supplied templates')
    print('Order 6 OK: binary seed and three reconstructed Euler walks')


if __name__ == '__main__':
    main()
