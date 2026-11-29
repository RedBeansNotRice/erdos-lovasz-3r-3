# The Erdős–Lovász cover number problem: g(r) ≥ 3r − 3

Let g(r) be the minimum number of edges in an r-uniform intersecting hypergraph with cover number r
([Erdős Problem #21](https://www.erdosproblems.com/21)). This repository contains a paper and Lean 4 proofs of:

| Result | Previously | Lean theorem |
|---|---|---|
| **g(r) ≥ 3r − 3 for every r** | 3r − 4 ([Sivashankar 2026](https://arxiv.org/abs/2606.24878)) | `Erdos21.f_ge'` in `lean/Erdos21_three_r.lean` |
| g(6) ≤ 17 | 18 (lines of PG(2,5), Barát 2021) | `Erdos21.f_six_le_seventeen` in `lean/Erdos21_f6_le.lean` |
| g(7) ≤ 23 | none known to us | `Erdos21.f_le_bound` in `lean/Erdos21_f7_le.lean` |

So now 15 ≤ g(6) ≤ 17 and 18 ≤ g(7) ≤ 23.

The main result answers the question at the end of §3 of Sivashankar's paper: his residual estimate
4τ(J) ≤ q + r + 4, for r-uniform intersecting J with q edges and maximum degree at most 3, holds with +3 in place of +4.
That constant is best possible. For large r, Sivashankar's asymptotic bound g(r) ≥ ((41 − √19)/12 − o(1))r ≈ 3.053r is
stronger. 3r − 3 is the best bound proved for every r, and the best known lower bound for each r ≥ 6 (for r ≤ 5 the exact values are known).

As a by-product, the Lean file also proves `erdos_21.variants.lower` (8n/3 − 3 ≤ f(n), Erdős–Lovász 1975) from the
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) repository. That statement is listed there but has no proof yet.

## Contents

- `paper/`: the paper (LaTeX source and PDF).
- `lean/`: Lean 4 proofs, written against `FormalConjectures/ErdosProblems/21.lean`.
  - `Erdos21_three_r.lean`: `f_ge' (r) : 3 * r - 3 ≤ f r`, plus `erdos_21_variants_lower` and `three_n_lower`.
  - `Erdos21_f6_le.lean`, `Erdos21_f7_le.lean`: the constructions. The covering condition is reduced to a branching
    search. Its completeness is proved in Lean, and it is run by the kernel (`decide +kernel`, no `native_decide`).
  - `Erdos21_f6_ge.lean`, `Erdos21_f7_ge.lean`: independent elementary proofs of g(6) ≥ 15 and g(7) ≥ 18. They predate the
    general theorem.
- `proofs/`: human-readable proof notes, in Markdown.
- `families/`: the 17-edge and 23-edge families.
- `checks/`: independent computer checks.
  - `verify21.py n "<family>"`: brute force over all (n−1)-subsets.
  - `verify21_tau.py <file>`: exact cover number by branching.
  - `structcheck.c`: exhaustive check of the structure lemma for u ≤ 7.
  - `colsearch.c`, `colsearch.py`: no admissible colouring exists in the residual cases.
- `search/`: `el21.c`, the simulated-annealing search that found the families, and `gen_lean21.py`, which generates the
  Lean file for a family.

## Verifying

Families (needs Python 3):

```
python3 checks/verify21_tau.py families/f6_17_family.txt   # tau = 6
python3 checks/verify21_tau.py families/f7_23_family.txt   # tau = 7
```

Lean proofs (Lean v4.33.1, Mathlib, via formal-conjectures):

```
git clone https://github.com/google-deepmind/formal-conjectures
cd formal-conjectures && git checkout f606af160664c5a10952e9a957b100a1cd45bbeb
lake exe cache get && lake build FormalConjectures.ErdosProblems.«21»
cd - && ./check_lean.sh /path/to/formal-conjectures
```

Every theorem should depend only on `[propext, Classical.choice, Quot.sound]`. The two construction files take a few
minutes each in the kernel.

C checks: `gcc -O2 -o colsearch checks/colsearch.c && ./colsearch 7 4` (and similarly for `structcheck.c`).

## AI use

The proofs, the Lean formalisation and the searches were produced with substantial help from Anthropic's Claude. The author
directed and checked the work. Every result here is machine-checked in Lean.

## Citation

Claire Klinger, *The Erdős–Lovász cover number problem: g(r) ≥ 3r − 3 for every r*, 2026. Preprint (`paper/`).

## License

Apache-2.0 (see `LICENSE`). The definitions used come from google-deepmind/formal-conjectures (Apache-2.0).
