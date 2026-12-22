# Even-cycle-intersecting families of permutations (Lean 4)

A family `F ⊆ Sₙ` is *even-cycle-intersecting* (ECI) if `a⁻¹b` has a cycle of even length for all
distinct `a, b ∈ F`. Let `M(n)` be the largest size of an ECI family in `Sₙ`. Lindzey
(arXiv:2601.12613) proved `M(n) ≤ 2^(n-1)`, with equality when `n` is a power of 2.

This is the Lean source of version 10 of the paper *Halving the Eventown Bound: Even-cycle-intersecting
families of permutations and exact values*. The paper proves `M(n) ≤ 2^(n-2)` for every `n ≥ 3`
that is not a power of 2 (Theorem 1, formalised here as `ECI.thmA`) and `M(2m) ≥ 2^m M(m)`
(Theorem 2, `ECI.doubling` and `ECI.doubling_pow`). With the other results of the paper, these
raise the number of known exact values among `M(1), …, M(32)` from 9 to 26. Every entry of the
paper's Table 1, lower and upper bound, is a theorem here.

This repository formally proves, in Lean 4 with Mathlib:

- **Theorem 1.** `M(n) ≤ 2^(n-2)` for every `n ≥ 3` that is not a power of 2
  (`ECI.thmA`, `ThmA.lean`).
- **Odd degree.** `M(n) ≤ 2^(n-2)` for every odd `n ≥ 3`.
- **Exact values.** `M(n) = 2^(n-2)` for every odd `n` such that `n + 1 = 2^i + 2^j` (`i, j ≥ 1`),
  for example `n = 11, 15, 19, 23, 31`; `M(n) = 2^(n-1)` for `n` a power of 2; and `M(6) = 16`
  (kernel-checked search, `ECI.M6_eq_16`).
- **Doubling (Theorem 2).** `M(2m) ≥ 2^m M(m)` (`ECI.doubling`); for `n = 2^r d`, an ECI family `F` in
  `S_d` gives one of size `2^(n-d) |F|` in `S_n` (`ECI.doubling_pow`), for every `d`; and if `d ≥ 3`
  is odd and `M(d) = 2^(d-2)` is attained, then `M(n) = 2^(n-2)` (`ECI.exact_of_odd_part`). These give the lower bounds `2^(n-2)` at
  `n = 10, 12, 14, 18, 20, 22, 24, 28, 30` and `M(26) ≥ 3·2^22` (`ECI.M10_ge_256`, …, `ECI.M30_ge`).
- **Properly ECI and reversing families.** `|F| ≤ 2^(n-2)` for every `n ≥ 3` when every quotient has
  an even cycle shorter than `n`; in particular for reversing families.
- **Equality in Lindzey's bound.** `M(n) = 2^(n-1)` is attained only when `n` is a power of 2.
- **Lindzey's bound** `M(n) ≤ 2^(n-1)`, the **parity reduction** `M(n) = 2 M_A(n)` and the
  **product lemma** `M(a+b-1) ≥ ½ M(a) M(b)`.
- **A generalised product lemma**, `M(n) ≥ 12 M(n-5)` (so `M(13) ≥ 1536`, `M(21) ≥ 3·2^17`) and
  `M(n) ≥ 20 M(n-6)`.
- Extremal ECI families in `S₅` (8 members) and `S₆` (16 members) that are not double-translates
  `σQτ` of any subgroup `Q`.
- **Table 1 of the paper.** `ECI.V10.row1`, …, `ECI.V10.row32` (`ECI/TableV10.lean`); each states the
  lower and the upper bound of its row.
- Two even-degree bounds now superseded by Theorem 1 (`M(n) ≤ 2^(n-1) - 2` and `≤ 2^(n-1) - 4`).
  `ECI/Table.lean` (`ECI.row1`, …, `ECI.row32`) records an earlier table, before Theorem 1 and
  doubling; it is not the paper's Table 1.

Earlier versions: the v8 source is at tag v8 of <https://github.com/kbuehler17/eci-lean>; the v7
source is at tag v1.0 of <https://github.com/kbuehler17/eci-odd-lean>. Preprints: v7
<https://doi.org/10.5281/zenodo.25304727>, v8 <https://doi.org/10.5281/zenodo.25330514>, v9
<https://doi.org/10.5281/zenodo.25393292>.

Axiom checks: `lake env lean AxCheck.lean` and the other `Ax*.lean` files; their outputs are in
`AXIOMS-*.txt`. `checks/` holds the explicit families (including the 4096-member family in `S₁₄`,
`n14_4096.txt`) and the scripts, including `cliff.py`, the computation check of Theorem 1.

```lean
def IsECI (F : Finset (Perm ι)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∃ x, Even (minimalPeriod (⇑(a⁻¹ * b)) x)

theorem ECI.eci_odd (n : ℕ) (hodd : Odd n) (h3 : 3 ≤ n) (F : Finset (Perm (Fin n)))
    (hF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∃ x, Even (minimalPeriod (⇑(a⁻¹ * b)) x)) :
    F.card ≤ 2 ^ (n - 2)

theorem ECI.exact_two_pow (i j n : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hn : n + 1 = 2 ^ i + 2 ^ j) :
    (∃ F : Finset (Perm (Fin n)), IsECI F ∧ F.card = 2 ^ (n - 2)) ∧
    ∀ F : Finset (Perm (Fin n)), IsECI F → F.card ≤ 2 ^ (n - 2)
```

`minimalPeriod σ x` is the length of the cycle of `σ` through `x`.

## Build

Requires [elan](https://github.com/leanprover/elan). The toolchain is `leanprover/lean4:v4.37.0-rc2`,
and Mathlib is pinned at commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`.

```
lake exe cache get      # download prebuilt Mathlib
lake build
lake env lean AxCheck.lean
```

Expected axiom output for every result: `[propext, Classical.choice, Quot.sound]`. There is no
`sorry` and no `native_decide`. Small explicit families are checked with `decide +kernel`.

## Main results

| Result | Lean name | File |
|---|---|---|
| `M(n) ≤ 2^(n-2)`, odd `n ≥ 3` | `ECI.eci_odd` | `Main.lean` |
| Properly ECI / reversing, all `n ≥ 3` | `ECI.proper_eci`, `ECI.reversing` | `Main.lean` |
| Lindzey's bound `M(n) ≤ 2^(n-1)` | `ECI.lindzey` | `Lindzey.lean` |
| `M(n) = 2 M_A(n)` | `ECI.double`, `ECI.halve` | `Parity.lean` |
| Equality in Lindzey's bound only at powers of 2; `M(n) ≤ 2^(n-1) - 2` otherwise | `ECI.lindzey_eq_regular`, `ECI.lindzey_lt`, `ECI.le_two_pow_sub_two` | `Equality.lean` |
| `M(10) ≤ 510`, `M(12) ≤ 2046`, `M(14) ≤ 8190` | `ECI.M10_le`, `ECI.M12_le`, `ECI.M14_le` | `Equality.lean` |
| Product lemma | `ECI.product`, `ECI.product_ineq` | `Product.lean`, `Bounds.lean` |
| Exact values | `ECI.exact_two_pow`, `ECI.exact_pow_two`, `ECI.M11`, `ECI.M15` | `Sylow.lean` |
| Generalised product lemma | `ECI.product_gen` | `Gadget.lean` |
| `M(13) ≥ 1536` | `ECI.M13_ge_1536` | `Gadget.lean` |
| `M(n) ≥ 12 M(n-5)`; `n = 21, 29` | `ECI.gadget12`, `ECI.M21_ge`, `ECI.M29_ge` | `Bounds.lean` |
| `S₅` family, not a double-translate | `ECI.S5_eci`, `ECI.S5_not_double_translate` | `S5.lean` |
| `S₆` family, not a double-translate | `ECI.S6_eci`, `ECI.S6_not_double_translate` | `S6.lean` |
| Theorem 1: `M(n) ≤ 2^(n-2)`, `n ≥ 3` not a power of 2 | `ECI.thmA` | `ThmA.lean` |
| Doubling `M(2m) ≥ 2^m M(m)`; lower bounds `n = 10, …, 30` | `ECI.doubling`, `ECI.M10_ge_256`, …, `ECI.M30_ge` | `Doubling.lean` |
| Doubling for `n = 2^r d`; exact value from the odd part | `ECI.doubling_pow`, `ECI.exact_of_odd_part` | `DoublingGeneral.lean` |
| Table 1 of the paper, both bounds in every row | `ECI.V10.row1`, …, `ECI.V10.row32` | `TableV10.lean` |
| `M(6) = 16` (kernel-checked search) | `ECI.M6_eq_16` | `M6Exact.lean` |
| `M(n) ≥ 20 M(n-6)` | `ECI.gadget20` | `Gadget7.lean` |

Supporting files: `CauchyBinet.lean`, `Minors.lean`, `PermMat.lean`, `Cycle.lean`, `Diag.lean`,
`Gram.lean` (the determinant and Gram machinery behind the upper bounds).

## Supporting computations (`checks/`)

These are not part of the formal proofs; the paper reports their results and they can be rerun.

| File | Run | Checks |
|---|---|---|
| `hooks.py` | `python3 checks/hooks.py` | `Ψ(1) = 2^(n-2)` and `Ψ = 0` on every class with an even cycle, odd `n ≤ 15` (exact, Murnaghan–Nakayama) |
| `delsarte.py` | `python3 checks/delsarte.py 7` | Delsarte LP bound and exact rational dual certificate (needs `scipy`) |
| `eci.c` | `cc -O2 -o eci checks/eci.c && ./eci 6` | Exact maximum ECI family for small `n` (branch and bound) |
| `sat_check.py` | `python3 checks/sat_check.py 5 9` | Independent SAT check, `n ≤ 5` (needs `python-sat`) |
| `check_family.py` | `python3 checks/check_family.py checks/n13_1536.txt` | ECI property of a listed family (all ordered pairs) |
| `gclq.c` | `cc -O2 -o gclq checks/gclq.c && ./gclq 7` | Exact `g(n)` of the generalised product lemma: `g(4..7) = 4, 8, 12, 20` |
| `s6_16_lean.py` | `python3 checks/s6_16_lean.py` | The `S₆` family of `S6.lean`: ECI, 16 members, not a double-translate |
| `sylow_identity.py` | `python3 checks/sylow_identity.py 8` | The coset identity for Sylow 2-subgroups of `Sₙ` on every coset, `2 ≤ n ≤ 8`; expected output `sylow_identity.out` |
| `paige_test.py` | `python3 checks/paige_test.py` | The same identity, every coset for `3 ≤ n ≤ 8` and sampled cosets for `9 ≤ n ≤ 15` (seed fixed in the script); expected output `paige_test.out` |
| `stab_w32.py` | `python3 checks/stab_w32.py w32.txt` | Two-sided stabiliser of a family in `S₇` (run on the list of 32 from Wilms's repository) |

Listed families (one-line notation on `{0, …, n-1}`): `s5_family.txt` (8, the `S₅` family above),
`n11_512.txt`, `n13_1536.txt`, `n15_8192.txt`, and `gadget6_12.txt` (the 12 permutations on 6 points
used for `M(n) ≥ 12 M(n-5)`), `gadget7_20.txt` (the 20 on 7 points for `M(n) ≥ 20 M(n-6)`) and
`n14_4096.txt`. For the `S₇` family of 32, take the list from Alexander Wilms's
repository (https://github.com/8xp4jtb47i5h/eventown7-lean) and run `check_family.py` on it.

## Notes on the source

- Two docstrings use older paths: `ext/gad6_12.txt` (`Gadget.lean`) is `checks/gadget6_12.txt`, and
  `g7/g7_20.txt` (`Gadget7.lean`) is `checks/gadget7_20.txt`.
- The header of `Table.lean` says the upper bound `M(6) ≤ 16` is not formal. It is: `ECI.M6_eq_16`.
- Axiom outputs: `AXIOMS-Check.txt` (`AxCheck.lean`), `AXIOMS-M6.txt` (`AxM6.lean`) and one
  `AXIOMS-*.txt` per other `Ax*.lean` file.

## Authors

Kevin Buehler (GitHub: Kbuehler17), with AI assistance. An AI mathematics assistant found the proofs
and wrote this formalisation under the author's direction. The author is responsible for the
content.
