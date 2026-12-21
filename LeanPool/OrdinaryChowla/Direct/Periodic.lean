/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Transfer

/-! # Periodic factors in the direct estimate

A mask on a residue class contracts the normalized interval Gowers norm.
Take a cyclic model with modulus divisible by the period and reflecting
all additive quadruples in the interval. The support normalization in
the model cancels, even for a very large modulus.
-/

@[expose] public section
open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

/-- A multiplier factoring through a finite quotient is bounded on
Gowers norms of order at least two, with cost at most its ℓ¹ norm. -/
theorem gowersNorm_mul_pullback {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K]
    (s : ℕ) (φ : G →+ K) (w : K → ℂ) (f : G → ℂ) :
    gowersNorm (s + 2) (fun x => f x * w (φ x)) ≤
      (∑ a, ‖w a‖) * gowersNorm (s + 2) f := by
  classical
  let g (a : K) (x : G) := w a * (f x * finiteIndicator {a} (φ x))
  have he : (fun x => f x * w (φ x)) = (fun x => ∑ a, g a x) := by
    funext x
    rw [Finset.sum_eq_single (φ x)]
    · simp [g, finiteIndicator, mul_comm]
    · intro a _ h
      simp [g, finiteIndicator, Ne.symm h]
    · simp
  rw [he, Finset.sum_mul]
  apply (gowersNorm_sum (s + 1) g).trans
  apply Finset.sum_le_sum
  intro a _
  unfold g
  rw [gowersNorm_const_mul]
  exact mul_le_mul_of_nonneg_left (gowersNorm_mul_fiber s φ a f) (norm_nonneg _)

/-- Periodic multiplication on the integers. The embedding has no effect
on the normalized estimate, so the interval can have any length. -/
theorem finiteSupportGowersNorm_mul_periodic (s : ℕ) {q : ℕ} [NeZero q]
    (w : ZMod q → ℂ) (v : ℤ → ℂ) (a b : ℤ) :
    finiteSupportGowersNorm (s + 2) (Finset.Ico a b)
      (fun x => v x * w (x : ZMod q)) ≤
      (∑ j, ‖w j‖) * finiteSupportGowersNorm (s + 2) (Finset.Ico a b) v := by
  let M := 2 * (b - a).toNat + 1
  have hM : 0 < M := Nat.succ_pos _
  let N := M * q
  have hN : M ≤ N := Nat.le_mul_of_pos_right M (NeZero.pos q)
  let : NeZero N := ⟨(hM.trans_le hN).ne'⟩
  let φ := integerCyclicMap N
  let ψ := (ZMod.castHom (dvd_mul_left q M) (ZMod q)).toAddMonoidHom
  let I := Finset.Ico a b
  have hφ : ReflectsPairSums φ (I : Set ℤ) :=
    integerInterval_reflectsPairSums N a b (by unfold M at hN; omega)
  have he : imageExtension φ I (fun x => v x * w (x : ZMod q)) =
      fun y => imageExtension φ I v y * w (ψ y) := by
    funext y
    by_cases hy : y ∈ φ '' (I : Set ℤ)
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [imageExtension_apply hφ.injOn _ hx, imageExtension_apply hφ.injOn _ hx]
      have hcast : ψ (φ x) = (x : ZMod q) := by
        change (ZMod.castHom (dvd_mul_left q M) (ZMod q)) (x : ZMod N) = _
        rw [map_intCast]
      rw [hcast]
    · rw [imageExtension_eq_zero _ hy, imageExtension_eq_zero _ hy, zero_mul]
  rw [finiteSupportGowersNorm_eq_restricted hφ, finiteSupportGowersNorm_eq_restricted hφ,
    restrictedGowersNorm, restrictedGowersNorm, restrictTo_imageExtension,
    restrictTo_imageExtension, he, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (gowersNorm_mul_pullback s ψ w _)
    (gowersNorm_nonneg (s + 1) _)

/-- Interval detection with a periodic weight. A bound by exp(B) on
the sum of the absolute weights costs B in the final exponent.
For a single residue class one can take B = 0. -/
theorem exists_periodic_cut_transfer (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ u : ℤ → ℂ, CyclicWitness d c p u →
      ∀ (q : ℕ) [NeZero q] (w : ZMod q → ℂ) (B : ℝ),
      (∀ j, ‖w j‖ ≤ 1) → (∑ j, ‖w j‖) ≤ Real.exp B →
      ∀ (M : ℕ) [NeZero M] (a b : ℕ), a ≤ b → b ≤ M →
      ∀ v : ℤ → ℂ, (∀ x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x * w (x : ZMod q))‖ →
      Real.exp (-((p + C) ^ C + B)) ≤
        finiteSupportGowersNorm (d + 1) (Finset.Ico 0 (M : ℤ)) v := by
  obtain ⟨C, hC, htr⟩ := exists_cut_transfer d hd c
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  refine ⟨C, hC, ?_⟩
  intro p hp u hu q _ w B hw hB M _ a b hab hb v hv hc
  let g : ℤ → ℂ := fun x => v x * star (w (x : ZMod q))
  have hg (x) (hx : x ∈ Finset.Ico 0 (M : ℤ)) : ‖g x‖ ≤ 1 := by
    dsimp only [g]
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw _)).trans (hv x hx)
  have hcorr : Real.exp (-p) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) g
      (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖ := by
    simpa only [g, finiteCorrelation, star_mul, mul_assoc] using hc
  have hdet := htr p hp u hu M a b hab hb g hg hcorr
  have hnorm := finiteSupportGowersNorm_mul_periodic s (fun j => star (w j)) v 0 M
  simp only [norm_star] at hnorm
  have hn : 0 ≤ finiteSupportGowersNorm (s + 2) (Finset.Ico 0 (M : ℤ)) v := by
    rw [finiteSupportGowersNorm_eq_restricted
      (integerInterval_reflectsPairSums (2 * M) 0 M (by omega))]
    exact restrictedGowersNorm_nonneg (s + 1) _ _
  rw [show -((p + C) ^ C + B) = -(p + C) ^ C - B by ring,
    Real.exp_sub, div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact hdet.trans (hnorm.trans (mul_le_mul_of_nonneg_right hB hn))

end Chowla.Direct
