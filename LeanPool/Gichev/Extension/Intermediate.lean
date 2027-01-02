/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.LocalReadout

/-!
# Realization of intermediate indices by polynomial perturbations
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

namespace Prescribe
variable {k l : ℕ} {B : ℝ} {D : ℤ} {s t : ℕ → ℝ}

/-- Use the first `m` signs of `t` and the remaining signs of `s`. -/
def joinSigns (s t : ℕ → ℝ) (m j : ℕ) := if j < m then t j else s j

lemma change_one (hs : Fits k l B s) (ht : Fits k l B t) {m : ℕ} (hm : m < 2 * k) :
    balance k (joinSigns s t (m + 1)) - balance k (joinSigns s t m) ≤ 2 := by
  rw [balance, balance, neg_sub_neg, ←sum_sub_distrib, sum_eq_single_of_mem m (mem_range.mpr hm)]
  · simp only [joinSigns, lt_self_iff_false,↓reduceIte, Nat.lt_succ_self]
    have h : (-1 : ℝ) ^ m = 1 ∨ (-1 : ℝ) ^ m = -1 := by
      rcases Nat.even_or_odd m with e|e
      · exact Or.inl (e.neg_one_pow)
      · exact Or.inr (e.neg_one_pow)
    rcases h with h|h <;> rcases (hs m hm).1 with a|a <;> rcases (ht m hm).1 with b|b <;>
      norm_num [h, a, b]
  intro j hj ne
  simp only [joinSigns, show j < m + 1 ↔ j < m by omega, sub_self]

theorem interpolate (hk : k > 0) (hl : l > 0) (hb : B ≠ 0) (hd : D.natAbs ≤ k.gcd l) :
    ∃ s, Fits k l B s ∧ balance k s = D * 2 := by
  obtain ⟨s, hs, ls⟩ := extreme (D:=-↑(k.gcd l)) hk hl hb (by simp)
  obtain ⟨t, ht, lt⟩ := extreme (D:=↑(k.gcd l)) hk hl hb (by simp)
  have f (m) : Fits k l B (joinSigns s t m) := by
    intro j hj
    unfold joinSigns
    split
    · exact ht j hj
    · exact hs j hj
  have E (m : ℕ) (hm : m ≤ 2 * k) (high : (D : ℝ) * 2 ≤ balance k (joinSigns s t m)) :
      ∃ s, Fits k l B s ∧ balance k s = D * 2 := by
    induction m with
    | zero =>
      have low : (-(k.gcd l : ℤ) : ℝ) ≤ D := by exact_mod_cast (show -↑(k.gcd l) ≤ D by omega)
      have e : joinSigns s t 0 = s := by funext j; simp [joinSigns]
      rw [e, ls] at high
      exact ⟨s, hs, by rw [ls];push_cast at *;linarith⟩
    | succ m ih =>
      by_cases test : (D : ℝ) * 2 ≤ balance k (joinSigns s t m)
      · exact ih (by omega) test
      have jump := change_one hs ht (show m < 2 * k by omega)
      obtain ⟨d, h, _⟩ := reads hk hl (f m)
      have le : (d : ℝ) < D := by linarith
      have hd' : d < D := by exact_mod_cast le
      have h' : (d : ℝ) + 1 ≤ D := by exact_mod_cast (show d + 1 ≤ D by omega)
      exact ⟨_, f (m + 1), by linarith⟩
  apply E (2 * k) le_rfl
  have e : balance k (joinSigns s t (2 * k)) = balance k t := by
    unfold balance
    congr 1
    exact sum_congr rfl fun j hj => by simp [joinSigns, mem_range.mp hj]
  rw [e, lt]
  have hi : (D : ℝ) ≤ (k.gcd l : ℕ) := by exact_mod_cast (show D ≤ ↑(k.gcd l) by omega)
  push_cast
  linarith

/-- All intermediate indices occur after allowing a polynomial remainder.
    Its explicit norm-square factor forces degree at least 2l. -/
theorem all_intermediate (hk : k > 0) (hl : l > 0) (hb : B ≠ 0)
    (hd : D.natAbs ≤ k.gcd l) :
    ∃ P : Bin, (∀ x, Tendsto (fun r : ℝ => corrected l B P (rayPt r x) / r ^ l)
      (𝓝[>] 0) (𝓝 (B * sn l x))) ∧
      LocalDegree (couple (piece k 1) (corrected l B P)) D := by
  obtain ⟨s, hs, he⟩ := interpolate hk hl hb hd
  obtain ⟨d, h, hw⟩ := reads hk hl hs
  have e : (d : ℝ) = D := by linarith
  rw [←show d = D by exact_mod_cast e]
  exact ⟨_, radial_limit hl B _, hw⟩

example : ∃ P : Bin, LocalDegree (couple (piece 12 1) (corrected 18 1 P)) 4 := by
  obtain ⟨P, _, h⟩ := all_intermediate (k:=12) (l:=18) (D:=4) (by decide)
    (by decide) one_ne_zero (by decide)
  exact ⟨P, h⟩
end Prescribe
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
