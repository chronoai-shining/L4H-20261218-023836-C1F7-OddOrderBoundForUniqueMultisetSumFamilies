from itertools import permutations
from pathlib import Path


POINTS = [(x % 7, x // 7 % 7, x // 49) for x in range(343)]


def encode(point):
    return sum(7**i * (c % 7) for i, c in enumerate(point))


ADDITION = [[encode(tuple(a + b for a, b in zip(x, y))) for y in POINTS] for x in POINTS]
NEGATION = [encode(tuple(-c for c in x)) for x in POINTS]
SCALE = [[encode(tuple(j*c for c in x)) for x in POINTS] for j in range(7)]


def pack(digits):
    return sum(x * 16**i for i, x in enumerate(digits))


def collisions(family):
    n = len(family)
    total = 0
    for x in family:
        total = ADDITION[total][x]
    witnesses = [None] * 343

    def visit(index, remaining, value, digits):
        if index == n:
            multiplier = (remaining - 1) % 7
            if remaining == 1:
                return
            target = ADDITION[total][NEGATION[value]]
            packed = pack(digits + [remaining])
            if multiplier:
                x = SCALE[pow(multiplier, -1, 7)][target]
                if witnesses[x] is None:
                    witnesses[x] = packed
            elif target == 0:
                for x in range(343):
                    if witnesses[x] is None:
                        witnesses[x] = packed
            return
        j = family[index]
        for k in range(remaining + 1):
            visit(index + 1, remaining - k, value, digits+[k])
            value = ADDITION[value][j]

    visit(0, n + 1, 0, [])
    return witnesses


def cross(u, v):
    return tuple(u[(i+1)%3]*v[(i+2)%3] - u[(i+2)%3]*v[(i+1)%3] for i in range(3))


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def transport(family, reps):
    for base, ia, ib, ic in permutations(family, 4):
        diffs = [ADDITION[NEGATION[base]][u] for u in (ia, ib, ic)]
        a, b, c = (POINTS[u] for u in diffs)
        ab = cross(a, b)
        determinant = dot(ab, c) % 7
        if determinant == 0:
            continue
        inv = pow(determinant, -1, 7)
        dual = cross(b, c), cross(c, a), ab
        normalized = [
            encode(tuple(inv*dot(POINTS[ADDITION[NEGATION[base]][x]], d) for d in dual))
            for x in family
        ]
        target = reps.get(tuple(sorted(normalized)))
        if target is not None:
            reorder = sorted(range(len(family)), key=normalized.__getitem__)
            return target, pack(reorder), base, *diffs
    raise ValueError(f"no target representative for {family}")


HEADER = """import OrbitRepresentatives

namespace GenkinRankThree

open GenkinExtension

set_option maxRecDepth 32768
set_option maxHeartbeats 0

"""


def lean_list(items):
    return "[" + ", ".join(map(str, items)) + "]"


def emit_stage(size, current, following):
    mapped = {tuple(rep): i for i, rep in enumerate(following)}
    statements = [HEADER]
    transported = 0
    for row, family in enumerate(current):
        arguments = []
        for x, witness in enumerate(collisions(family)):
            if witness is not None:
                arguments.append(f".collision {witness}")
            else:
                data = transport(family+[x], mapped)
                arguments.append(f".transport {' '.join(map(str,data))}")
                transported += 1
        packed_lines = ",\n  ".join(
            ", ".join(arguments[j:j+6]) for j in range(0, len(arguments), 6)
        )
        statements.append(
            f"private def table{row} : Array OrbitWitness := #[\n  {packed_lines}]\n\n"
            f"private theorem replay{row} : ∀ x : Fin 343,\n"
            f"    validate {size} (reps{size}.getD {row} []) x reps{size+1}\n"
            f"      (table{row}[x.val]?.getD (.collision 0)) = true := by\n"
            "  decide +kernel\n\n"
        )
    statements.append(
        f"theorem stage{size} (j : Fin {len(current)}) (x : Fin 343)\n"
        f"    (k : ℕ) (h : Extendable k {size+1} (extension {size} (reps{size}.getD j.val []) x)) :\n"
        f"    ∃ result ∈ reps{size+1}, Extendable k {size+1} (label {size+1} result) := by\n"
        "  fin_cases j\n"
    )
    for row in range(len(current)):
        statements.append(
            f"  · exact validated_extension _ _ x _ _ (replay{row} x) k h\n"
        )
    statements.append("\nend GenkinRankThree\n")
    statements.append(f"\n#print axioms GenkinRankThree.stage{size}\n")
    Path(f"OrbitStage{size}.lean").write_text("".join(statements))
    print(size, len(current)*343, transported)


def main():
    representatives = {size: [] for size in range(4,9)}
    for line in Path("affine-orbit-representatives.txt").read_text().splitlines():
        size, *family = map(int, line.split())
        representatives[size].append(family)
    assert [len(representatives[n]) for n in range(4,9)] == [1,7,67,41,0]
    definitions = ["import OrbitCertificate\n\nnamespace GenkinRankThree\n"]
    for size, reps in representatives.items():
        formatted = ",\n  ".join(map(lean_list, reps))
        definitions.append(f"\ndef reps{size} : List (List ℕ) := [\n  {formatted}]\n")
    definitions.append("\nend GenkinRankThree\n")
    Path("OrbitRepresentatives.lean").write_text("".join(definitions))
    for n in range(4,8):
        emit_stage(n, representatives[n], representatives[n+1])


if __name__ == "__main__":
    main()
