"""Check the ten public trees offline. Optionally extract one to a new directory."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
BASE = '401f949a4b328a4fcaf2b0cd2a6710e4c1a2ce9f'
TIPS = {
    'all-orders': BASE,
    'order-four': '64d71215f3aaa377992d953e51f28a934c0850f7',
    'order-six': '2b32f75733590bbeee8f4413789dad8079d8d654',
}


def require(ok, what):
    if not ok:
        raise ValueError(what)


def object_id(kind, body):
    header = f'{kind} {len(body)}\0'.encode('ascii')
    return hashlib.sha1(header + body).digest()


def tree(files):
    """Git sorts subdirectories as names with a trailing slash."""
    groups, entries = {}, {}
    for path, content in files.items():
        name, slash, tail = path.partition('/')
        if slash:
            groups.setdefault(name, {})[tail] = content
        else:
            entries[name] = b'100644 ' + name.encode() + b'\0' + object_id('blob', content)
    for name, children in groups.items():
        entries[name + '/'] = b'40000 ' + name.encode() + b'\0' + tree(children)
    return object_id('tree', b''.join(entries[k] for k in sorted(entries)))


BUNDLE = ROOT / 'unified-attractors-337c248.bundle'
DIGEST = '766bd9b8cddef8abdb7a8bf2a6d1128ddd4806199f6b0da0fd201530487ceb5d'
TIP = '337c24814a7c3f293f839ae663a5c7818c3bb6b5'


def git(*args, cwd=ROOT):
    return subprocess.check_output(['git', *args], cwd=cwd, encoding='utf-8').strip()


def check_commits(records):
    git('merge-base', '--is-ancestor', BASE, 'HEAD')
    with TemporaryDirectory() as tmp:
        git('clone', '-q', '--bare', '-b', 'unified-attractors', str(BUNDLE), tmp)
        require(git('rev-parse', 'HEAD', cwd=tmp) == TIP, 'integration tip')
        git('fsck', '--strict', cwd=tmp)
        require(git('show', '-s', '--format=%P', 'HEAD~2', cwd=tmp).split()
                == list(TIPS.values()), 'merge parents')
        for sha, expected in records.items():
            actual = git('show', '-s', '--format=%T%n%P%n%aI%n%cI%n%s', sha, cwd=tmp)
            require(actual.splitlines() == expected, sha)
            git('merge-base', '--is-ancestor', sha, 'HEAD', cwd=tmp)


def verify(with_git=False):
    require(hashlib.sha256(BUNDLE.read_bytes()).hexdigest() == DIGEST, 'Git bundle checksum')
    records = {}
    files = {}
    for line in (ROOT / 'SHA256SUMS').read_text(encoding='ascii').splitlines():
        digest, name = line.split('  ')
        require(name not in files and re.fullmatch(
            r'(snapshot|variants)/(?:[a-z-]+/)?[\w-]+[.][\w.-]+', name), name)
        path = ROOT / name
        require(path.resolve().is_relative_to(ROOT) and not path.is_symlink(), name)
        files[name] = path.read_bytes()
        require(hashlib.sha256(files[name]).hexdigest() == digest, name)
    actual = {p.relative_to(ROOT).as_posix() for d in ('snapshot', 'variants')
              for p in (ROOT / d).rglob('*') if not p.is_dir() or p.is_symlink()}
    require(files.keys() == actual, 'archive inventory mismatch')
    revisions = {}
    current, last, used = {}, {}, set()
    for item in json.loads((ROOT / 'revisions.json').read_bytes()):
        src, sha = item['source'], item['sha']
        require(src in TIPS and re.fullmatch('[0-9a-f]{40}', sha) and sha not in revisions, sha)
        old = last.get(src, '')
        if src == 'all-orders':
            require(item['activity']['before'] == (old or '0'*40), 'activity predecessor')
        view = current.setdefault(src, {})
        for name, key in item['changes'].items():
            require(re.fullmatch(r'(?:order-(?:four|six)/)?[\w-]+[.][\w.-]+', name), name)
            view[name] = files[key]
            used.add(key)
        require(tree(view).hex() == item['tree'], f'wrong tree at {sha}')
        revisions[sha] = view.copy()
        records[sha] = [item['tree'], old, item['author_date'],
                        item['committer_date'], item['subject']]
        last[src] = sha
    require(used == files.keys() and last == TIPS and len(revisions) == 10, 'incomplete history')
    snapshot = {n.removeprefix('snapshot/'): v for n, v in files.items() if n.startswith('snapshot/')}
    require(revisions[BASE] == snapshot and len(snapshot) == 35, 'baseline layout')
    if with_git:
        check_commits(records)
    print(f'History OK: {len(revisions)} trees, {len(files)} files, 35 in baseline'
          + (' + main baseline and bundled ancestry' if with_git else ''))
    return revisions


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--git', action='store_true', help='also check full Git history')
    parser.add_argument('--extract', nargs=2, metavar=('REVISION', 'NEW_DIRECTORY'))
    args = parser.parse_args()
    revisions = verify(args.git)
    if args.extract:
        rev, out = args.extract
        hits = [sha for sha in revisions if sha.startswith(rev)]
        if len(hits) != 1 or len(rev) < 7:
            parser.error('use an unambiguous SHA prefix of at least 7 characters')
        dest = Path(out)
        dest.mkdir(exist_ok=False)
        for name, raw in revisions[hits[0]].items():
            path = dest / name
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(raw)
        print('Extracted', hits[0], 'to', dest)


if __name__ == '__main__':
    main()
