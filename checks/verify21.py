# Independent check of an Erdős–Lovász family: all sets have size n, pairwise intersecting,
# and no set of size <= n-1 meets every member (it suffices to check (n-1)-subsets of the union,
# since a transversal can be shrunk to the union and padded/trimmed; any smaller transversal
# extends to an (n-1)-subset of the union when the union has >= n-1 points).
import sys, itertools, re
n = int(sys.argv[1]); F = [frozenset(map(int, s.split(','))) for s in re.findall(r'\{([0-9,]+)\}', sys.argv[2])]
U = sorted(set().union(*F))
assert all(len(A) == n for A in F), "size"
assert all(A & B for A, B in itertools.combinations(F, 2)), "not intersecting"
assert len(U) >= n - 1
bad = [S for S in itertools.combinations(U, n - 1) if all(set(S) & A for A in F)]
print("members:", len(F), "union:", len(U), "transversals of size n-1:", len(bad))
print("RESULT:", "Erdős–Lovász family of order %d with %d sets (verified)" % (n, len(F)) if not bad else "FAIL")
