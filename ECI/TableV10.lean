import ECI.DoublingGeneral

/-!
# The table of bounds for `n ≤ 32`, as in Table 1 of the paper (v10)

`ECI.Table` states the table of the earlier note and cannot import `ECI.Doubling` (which imports
it). This file restates all 32 rows with the current values. Rows that did not change are the
rows of `ECI.Table`. The changed rows use Theorem 1 (`thmA_card`) for the upper bound at every
`n ≥ 3` that is not a power of `2`, Theorem 2 (`doubling_pow`) for the lower bounds at
`n = 14, 22, 26, 28, 30`, and `M(n) ≥ M(n-1)` for the lower bound at `n = 29`.
Every entry is formal.
-/

open Equiv Finset

namespace ECI.V10

open ECI

/-- **Theorem 1** as a table entry: `M(n) ≤ 2^(n-2)` for `n ≥ 3` not a power of `2`. -/
lemma UB_A (n : ℕ) (h3 : 3 ≤ n) (hpow : ∀ k : ℕ, n ≠ 2 ^ k) : UB n (2 ^ (n - 2)) :=
  fun F hF => thmA_card n h3 hpow F hF

/-- **Theorem 2** as a table entry: `M(2^r d) ≥ 2^(2^r d - d) M(d)`. -/
lemma LB_dbl (r d n : ℕ) (hn : n = 2 ^ r * d) {L : ℕ} (h : LB d L) : LB n (2 ^ (n - d) * L) := by
  obtain ⟨F, hF, rfl⟩ := h
  exact doubling_pow r d n hn F hF

/-- `M(n+1) ≥ M(n)`: fix the last point. -/
lemma LB_succ {n L : ℕ} (h : LB n L) : LB (n + 1) L := by
  obtain ⟨F, hF, rfl⟩ := h
  exact ⟨embedFam (finLow n (n + 1) (by omega)) F, isECI_embedFam _ hF, card_embedFam _ F⟩

alias row1 := ECI.row1
alias row2 := ECI.row2
alias row3 := ECI.row3
alias row4 := ECI.row4
alias row5 := ECI.row5

/-- Row `n = 6`. -/
theorem row6 : LB 6 (2 ^ 4) ∧ UB 6 (2 ^ 4) :=
  ⟨LB_sylow_val 6 4 (by norm_num), UB_A 6 (by norm_num) (ne_pow_of 6 (by decide))⟩

alias row7 := ECI.row7
alias row8 := ECI.row8
alias row9 := ECI.row9

/-- Row `n = 10`. -/
theorem row10 : LB 10 (2 ^ 8) ∧ UB 10 (2 ^ 8) :=
  ⟨LB_sylow_val 10 8 (by norm_num), UB_A 10 (by norm_num) (ne_pow_of 10 (by decide))⟩

alias row11 := ECI.row11

/-- Row `n = 12`. -/
theorem row12 : LB 12 (2 ^ 10) ∧ UB 12 (2 ^ 10) :=
  ⟨LB_sylow_val 12 10 (by norm_num), UB_A 12 (by norm_num) (ne_pow_of 12 (by decide))⟩

alias row13 := ECI.row13

/-- Row `n = 14`: `M(14) ≥ 2^7 M(7)`. -/
theorem row14 : LB 14 (2 ^ 12) ∧ UB 14 (2 ^ 12) :=
  ⟨by simpa using LB_dbl 1 7 14 (by norm_num) (LB_exact 2 2 7 (by norm_num) (by norm_num) (by norm_num)),
   UB_A 14 (by norm_num) (ne_pow_of 14 (by decide))⟩

alias row15 := ECI.row15
alias row16 := ECI.row16
alias row17 := ECI.row17

/-- Row `n = 18`. -/
theorem row18 : LB 18 (2 ^ 16) ∧ UB 18 (2 ^ 16) :=
  ⟨LB_sylow_val 18 16 (by norm_num), UB_A 18 (by norm_num) (ne_pow_of 18 (by decide))⟩

alias row19 := ECI.row19

/-- Row `n = 20`. -/
theorem row20 : LB 20 (2 ^ 18) ∧ UB 20 (2 ^ 18) :=
  ⟨LB_sylow_val 20 18 (by norm_num), UB_A 20 (by norm_num) (ne_pow_of 20 (by decide))⟩

alias row21 := ECI.row21

/-- Row `n = 22`: `M(22) ≥ 2^11 M(11)`. -/
theorem row22 : LB 22 (2 ^ 20) ∧ UB 22 (2 ^ 20) :=
  ⟨by simpa using LB_dbl 1 11 22 (by norm_num) (LB_exact 2 3 11 (by norm_num) (by norm_num) (by norm_num)),
   UB_A 22 (by norm_num) (ne_pow_of 22 (by decide))⟩

alias row23 := ECI.row23

/-- Row `n = 24`. -/
theorem row24 : LB 24 (2 ^ 22) ∧ UB 24 (2 ^ 22) :=
  ⟨LB_sylow_val 24 22 (by norm_num), UB_A 24 (by norm_num) (ne_pow_of 24 (by decide))⟩

alias row25 := ECI.row25

/-- Row `n = 26`: `M(26) ≥ 2^13 M(13) ≥ 2^13 · 3 · 2^9`. -/
theorem row26 : LB 26 (3 * 2 ^ 22) ∧ UB 26 (2 ^ 24) :=
  ⟨by simpa using LB_dbl 1 13 26 (by norm_num) (LB_of_eq M13_ge_1536),
   UB_A 26 (by norm_num) (ne_pow_of 26 (by decide))⟩

alias row27 := ECI.row27

/-- Row `n = 28`: `M(28) ≥ 2^21 M(7)`. -/
theorem row28 : LB 28 (2 ^ 26) ∧ UB 28 (2 ^ 26) :=
  ⟨by simpa using LB_dbl 2 7 28 (by norm_num) (LB_exact 2 2 7 (by norm_num) (by norm_num) (by norm_num)),
   UB_A 28 (by norm_num) (ne_pow_of 28 (by decide))⟩

/-- Row `n = 29`: `M(29) ≥ M(28)`. -/
theorem row29 : LB 29 (2 ^ 26) ∧ UB 29 (2 ^ 27) :=
  ⟨LB_succ row28.1, by simpa using UB_odd 29 (by decide) (by norm_num)⟩

/-- Row `n = 30`: `M(30) ≥ 2^15 M(15)`. -/
theorem row30 : LB 30 (2 ^ 28) ∧ UB 30 (2 ^ 28) :=
  ⟨by simpa using LB_dbl 1 15 30 (by norm_num) (LB_exact 3 3 15 (by norm_num) (by norm_num) (by norm_num)),
   UB_A 30 (by norm_num) (ne_pow_of 30 (by decide))⟩

alias row31 := ECI.row31
alias row32 := ECI.row32

end ECI.V10
