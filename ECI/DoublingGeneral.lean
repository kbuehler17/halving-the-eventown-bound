import ECI.Doubling
import ECI.ThmA

/-!
# Doubling, general form, and the exact-value corollary

`doubling_pow`: iterating `doubling` `r` times turns an ECI family in `S_d` into one in
`S_{2^r d}` with `2^(2^r d - d)` times as many members. Hence `M(n) ≥ 2^(n-d) M(d)` for
`n = 2^r d` (second sentence of Theorem 2).

`exact_of_odd_part`: if `d ≥ 3` is odd and `S_d` has an ECI family of size `2^(d-2)`, then for
every `r` the maximum in `S_{2^r d}` is exactly `2^(2^r d - 2)` (Corollary 3), using Theorem 1.
-/

open Equiv Finset

namespace ECI

/-- **Theorem 2, general form.** For every `r` and every ECI family `F ⊆ S_d` there is an ECI
family `G ⊆ S_n`, `n = 2^r d`, with `|G| = 2^(n-d) |F|`. -/
theorem doubling_pow (r d n : ℕ) (hn : n = 2 ^ r * d) (F : Finset (Perm (Fin d)))
    (hF : IsECI F) :
    ∃ G : Finset (Perm (Fin n)), IsECI G ∧ G.card = 2 ^ (n - d) * F.card := by
  induction r generalizing n with
  | zero =>
    obtain rfl : n = d := by simpa using hn
    exact ⟨F, hF, by simp⟩
  | succ r ih =>
    set m := 2 ^ r * d with hm
    have h2 : n = 2 * m := by rw [hn, hm, pow_succ]; ring
    obtain ⟨G, hG, hc⟩ := ih m rfl
    obtain ⟨H, hH, hc'⟩ := doubling m n h2 G hG
    refine ⟨H, hH, ?_⟩
    have hle : d ≤ m := Nat.le_mul_of_pos_left d (Nat.two_pow_pos r)
    have he : n - d = m + (m - d) := by omega
    rw [hc', hc, he, pow_add, mul_assoc]

/-- An odd number `d ≥ 3` times a power of `2` is not a power of `2`. -/
lemma not_two_pow_of_odd_part {d : ℕ} (hd : Odd d) (h3 : 3 ≤ d) (r : ℕ) :
    ∀ k, 2 ^ r * d ≠ 2 ^ k := by
  intro k hk
  have hdvd : d ∣ 2 ^ k := ⟨2 ^ r, by rw [← hk, mul_comm]⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  rcases j with _ | j
  · simp at hj; omega
  · rw [hj] at hd
    exact (Nat.not_even_iff_odd.2 hd) (Nat.even_pow.2 ⟨even_two, by omega⟩)

/-- **Corollary 3, general form.** If `d ≥ 3` is odd and `S_d` contains an ECI family with
`2^(d-2)` members, then for every `r`, with `n = 2^r d`, `S_n` contains an ECI family with
`2^(n-2)` members and every ECI family in `S_n` has at most `2^(n-2)` members. -/
theorem exact_of_odd_part (r d n : ℕ) (hn : n = 2 ^ r * d) (hd : Odd d) (h3 : 3 ≤ d)
    (F : Finset (Perm (Fin d))) (hF : IsECI F) (hc : F.card = 2 ^ (d - 2)) :
    (∃ G : Finset (Perm (Fin n)), IsECI G ∧ G.card = 2 ^ (n - 2)) ∧
      ∀ G : Finset (Perm (Fin n)), IsECI G → G.card ≤ 2 ^ (n - 2) := by
  have hle : d ≤ n := hn ▸ Nat.le_mul_of_pos_left d (Nat.two_pow_pos r)
  refine ⟨?_, fun G hG => ?_⟩
  · obtain ⟨G, hG, hGc⟩ := doubling_pow r d n hn F hF
    refine ⟨G, hG, ?_⟩
    rw [hGc, hc, ← pow_add]
    congr 1; omega
  · exact thmA_card n (by omega) (hn ▸ not_two_pow_of_odd_part hd h3 r) G hG

end ECI
