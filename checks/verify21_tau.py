# Second, independent check: compute the exact covering number tau(F) by branching
# (any transversal must contain an element of the first unhit set), and re-check sizes/intersections.
import sys, re, itertools
F = [frozenset(map(int, s.split(','))) for s in re.findall(r'\{([0-9,]+)\}', open(sys.argv[1]).read())]
def can_hit(sets, k):
    if not sets: return True
    if k == 0: return False
    A = min(sets, key=len)
    return any(can_hit([B for B in sets if x not in B], k - 1) for x in A)
tau = next(k for k in range(0, 10) if can_hit(F, k))
print("n_sets =", len(F), "| sizes:", sorted(set(map(len, F))), "| pairwise intersecting:", all(a & b for a, b in itertools.combinations(F, 2)), "| distinct:", len(set(F)) == len(F), "| tau =", tau)
