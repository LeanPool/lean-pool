/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.AllExponents
public import LeanPool.RationalSlopeExponents.NormalizedInputs

/-! The projection theorem with a finite set of inputs, ordinary point masses,
and least exponents over the whole real line. -/

@[expose] public section

noncomputable section
open Finset
namespace Slopes.Projections
open Information Total Strips

open Classical in
theorem projection_theorem {k : ℕ} (S : Finset Dir) (s : ℚ)
    (hinf : none ∈ S) (h₀ : some 0 ∈ S) (h₁ : some 1 ∈ S) (hc : S.card = k + 3) :
    ∃ D σ, LeastComplexity (extra S) s D ∧
      IsLeast {a : ℝ | ∀ A : Points, A.Nonempty →
        ((A.image (π (some s))).card : ℝ) ≤
        ((S.sup' ⟨none, hinf⟩ (fun r ↦ (A.image (π r)).card) : ℕ) : ℝ) ^ a} σ ∧
      IsLeast {a : ℝ | ∀ (Ω : Type) [Fintype Ω] (z : Ω → Pt) (w : Ω → ℝ),
        (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
        projectedEntropy z w (some s) ≤ a * S.sup' ⟨none, hinf⟩ (projectedEntropy z w)} σ ∧
      1 / (360000 * ((k : ℝ) + 1) ^ 2 * ((Nat.log 2 (4 * k + 2) : ℝ) + 3) * D) ≤ 2 - σ ∧
      2 - σ ≤ 6 * (3 * (k : ℝ) + 1) * Real.log 2 / D := by
  obtain ⟨_, hl, _, hd⟩ := directions hinf h₀ h₁ hc
  generalize extra S = R at hl hd ⊢
  subst S
  obtain ⟨D, hm⟩ := least_exists R s
  exact ⟨D, SD R s, hm, (least_real R s).1, least_real_distributions R s,
    (projection_bounds hl hm).2.2⟩

open Classical in
theorem unrestricted_range {k D : ℕ} (hk : 0 < k) (hD : 0 < D) :
    1 / (360000 * ((k : ℝ) + 1) ^ 2 * ((Nat.log 2 (4 * k + 2) : ℝ) + 3) * D) ≤ sInf (deficits k D) ∧
    sInf (deficits k D) ≤ 2 / ((k : ℝ) * D + 1) := by
  refine ⟨le_csInf ?_ ?_, sharp_pos hk hD⟩
  · obtain ⟨z, hz⟩ := power_nonempty hk hD
    exact ⟨z, power_subset k D hz⟩
  · rintro z ⟨R, s, h, rfl⟩
    exact (projection_bounds h.length (least_iff.mpr h.complexity)).2.2.1

open Classical in
/-- A fixed positive lower constant cannot be uniform in the number of slopes. -/
theorem no_uniform_constant {c : ℝ} (hc : 0 < c) {D : ℕ} (hd : 0 < D) :
    ∃ k : ℕ, 0 < k ∧ ∃ R s, Instance k D R s ∧ 2 - SD R s < c / D := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / c)
  have hk' : 0 < k := Nat.cast_pos.mp (lt_trans (by positivity : 0 < 2 / c) hk)
  have hgt : 2 < (k : ℝ) * c := (div_lt_iff₀ hc).mp hk
  have hgap : 2 / ((k : ℝ) * D + 1) < c / D := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [hc, mul_lt_mul_of_pos_right hgt (by positivity : (0 : ℝ) < D)]
  have hb := (sharp_pos hk' hd).trans_lt hgap
  obtain ⟨z, hz⟩ := power_nonempty hk' hd
  have he : (deficits k D).Nonempty := ⟨z, power_subset k D hz⟩
  by_contra! hall
  apply hb.not_ge
  apply le_csInf he
  rintro v ⟨R, s, h, rfl⟩
  exact hall k hk' R s h

end Slopes.Projections
