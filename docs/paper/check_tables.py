"""Compare the printed hand-proof witnesses with the inputs to the proof code."""
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent.parent / "research/hand_proof"))
import fixed
import lower
import staged


def read_tables(filename):
    tex = (here / filename).read_text()
    for body in re.findall(r"\\begin{tabular}.*?\\midrule(.*?)\\bottomrule", tex, re.S):
        rows = []
        for line in body.replace(r"\midrule", "").strip().split(r"\\"):
            if line.strip():
                rows.append([s.strip().replace("$", "").replace("_", "") for s in line.split("&")])
        yield rows


def verify():
    witness, actions = read_tables("sections/staged.tex")
    assert len(witness) == len(lower.rows)
    assert {name: tuple(map(int, row)) for name, *row in witness} == lower.rows
    assert len(actions) == 2
    for u, (label, *cells) in enumerate(actions):
        assert label == f"u={u}" and len(cells) == 6
        for group, cell in zip("ABCDEF", cells):
            assert cell.replace(":", " ").replace(",", " ") == lower.rules[group][u]

    bases, steps, rates, potentials, dense, patches = read_tables("appendices/tables.tex")
    assert len(bases) == 12
    for i, row in enumerate(bases):
        assert len(row) == 10
        for j in (0, 5):
            m, mode, y, z, extra = row[j:j + 5]
            assert int(m) == 2 + i + (12 if j else 0)
            assert staged.base[int(m) - 2] == (mode, int(y), int(z))
            assert len(staged.layout(int(m))) == int(m) + int(extra)
    assert len(steps) == 12
    for idx, (width, state, *words) in enumerate(steps):
        d = "4" if idx < 6 else "8"
        assert width == (d if idx % 6 == 0 else "") and int(state) == idx % 6
        for side, group in (("l", words[:4]), ("h", words[4:])):
            assert group == staged.rules(d + side)[0][int(state)]
    assert len(rates) == len(potentials) == 4 and len(dense) == 3
    for i, letter in enumerate("ABCD"):
        assert rates[i][0] == potentials[i][0] == letter
        assert tuple(int(x) if x != "direct count" else 0 for x in rates[i][1:]) == staged.prices[i]
        assert len(potentials[i]) == 5
        path = [(key, list(map(int, values.split(","))))
                for key, values in zip(("8h", "8l", "4h", "4l"), potentials[i][1:])
                if values != r"\textperiodcentered{}"]
        assert path == staged.paths[i]
        if i < 3:
            assert dense[i][0] == letter
            f, g, tail = (list(map(int, x.split(","))) for x in dense[i][1:])
            assert (f, g) == staged.densepot[i]
            for k, value in enumerate(tail):
                a = staged.V[k // 2]
                a, w = (a, 0) if k % 2 else staged.scan(a, 0)
                assert value == staged.prices[i][0] * w + f[lower.shapes.index(a)]
            assert len(tail) == 6

    # Recompute the maximum splice cost for each printed patch.
    seen = set()
    for d, h, col, target, word, maximum in patches:
        d, h, c, target = int(d), int(h), "LRBE".index(col), int(target)
        assert word == staged.patch[d][h, c, target]
        seen.add((d, h, c, target))
        case = 1 if d == 8 else 2
        mu, nu, r8, r4, _ = staged.prices[case]
        high, low = str(d) + "h", str(d) + "l"
        u, v = (dict(staged.paths[case])[x] for x in (high, low))
        costs = []
        for i in range(h, 6, 2):
            for j in range(h, 6, 2):
                _, top, _ = staged.rules(high)[1][i][c]
                s, bottom, _ = staged.rules(low)[1][j][c]
                if target not in range(bottom + 2, top, 2):
                    continue
                profile, waste = staged.V[i // 2], 0
                for b in word + staged.ending[c]:
                    profile, inc = staged.scan(profile, int(b))
                    waste += inc
                delta = max(x - y for x, y in zip(profile, staged.V[s // 2]))
                costs.append(mu * (waste + delta) - nu * target -
                             (r8 if d == 8 else r4) + v[s] - u[i])
        assert max(costs) == int(maximum)
    assert len(patches) == len(seen) == sum(map(len, staged.patch.values()))


def verify_fixed_lists():
    rows, lists, layouts = read_tables("appendices/static.tex")

    def coordinates(vector):
        return ",".join("*" if n == float("inf") else str(n) for n in vector[1:])

    expected = fixed.finish()
    assert len(rows) == len(expected)
    for i, ((pair, triple), constant, successors) in enumerate(expected):
        assert rows[i] == [str(i), str(constant), coordinates(pair),
                           coordinates(triple), *map(str, successors)]

    profiles, groups = fixed.layouts()
    labels = dict(zip(fixed.words, "ABCDEFGHIJKLMNOP"))
    assert len(lists) == len(labels)
    for i, word in enumerate(fixed.words):
        profile = "(" + ",".join(map(str, profiles[word])) + ")"
        assert lists[i] == [labels[word], r"\sm{" + word + "}",
                            fixed.pairweights[i] or r"\textperiodcentered{}", fixed.tripleweights[i] or r"\textperiodcentered{}",
                            profile]

    assert len(layouts) == 8 and all(len(row) == 9 for row in layouts)
    for i, group in enumerate(groups):
        j = 3 * (i // 8)
        assert layouts[i % 8][j:j + 3] == [
            str(i + 1) if i < 22 else "+18", "".join(labels[word] for word in group),
            str(sum(map(len, group)))]
    assert layouts[-1][-3:] == ["", "", ""]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    verify()
    verify_fixed_lists()
    print("Printed survivor, pair planner and fixed-list tables match the proof inputs.")
