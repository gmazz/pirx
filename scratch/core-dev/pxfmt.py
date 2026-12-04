"""Python values printed the way `pirx run` prints them.

Lists are ('list', [...]), options are ('some', v) or None, tuples are Python
tuples, bools are bools, nats are ints, strings are str.
"""


def fmt(v, field=False):
    if v is None:
        return 'None'
    if isinstance(v, bool):
        return 'true' if v else 'false'
    if isinstance(v, int):
        s = str(v)
        return f'({s})' if field and s.startswith('-') else s
    if isinstance(v, str):
        return '"' + v.replace('\\', '\\\\').replace('"', '\\"').replace('\n', '\\n').replace('\t', '\\t') + '"'
    if isinstance(v, tuple) and len(v) == 2 and v[0] == 'some':
        s = 'Some ' + fmt(v[1], True)
        return f'({s})' if field else s
    if isinstance(v, tuple) and len(v) == 2 and v[0] == 'list':
        xs = v[1]
        if not xs:
            return 'Nil'
        # Cons a (Cons b Nil), built without recursion
        parts = []
        for x in xs:
            parts.append('Cons ' + fmt(x, True) + ' ')
        body = ''
        out = []
        for i, p in enumerate(parts):
            out.append(('(' if i > 0 else '') + p)
        s = ''.join(out) + 'Nil' + ')' * (len(xs) - 1)
        return f'({s})' if field else s
    if isinstance(v, tuple):
        return '(' + ', '.join(fmt(x) for x in v) + ')'
    raise ValueError(repr(v))


def L(xs):
    return ('list', list(xs))


def S(x):
    return ('some', x)
