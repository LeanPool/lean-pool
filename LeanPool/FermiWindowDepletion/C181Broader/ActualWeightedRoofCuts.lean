/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.PhysicalRoofWeakBM
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Actual Weighted Roof Cuts -/

public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace C181Broader

private theorem actual_roof_haar (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure ((Fin d → ℝ) × ℝ)) := by
  change Measure.IsAddHaarMeasure ((volume : Measure (Fin d → ℝ)).prod (volume : Measure ℝ))
  let : Measure.IsAddHaarMeasure (volume : Measure (Fin d → ℝ)) := isAddHaarMeasure_volume_pi
    (Fin d)
  exact Measure.prod.instIsAddHaarMeasure _ _

private theorem scaled_roof_vol {d : ℕ} {a : ℝ} (p : 0 < a) (K : Set ((Fin d → ℝ) × ℝ)) :
    (volume (a • K)).toReal = a^(d + 1) * (volume K).toReal := by
  let := actual_roof_haar d
  rw [Measure.addHaar_smul_of_nonneg volume p.le, ENNReal.toReal_mul,
    Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, Module.finrank_self,
    ENNReal.toReal_ofReal (pow_nonneg p.le _)]

private theorem scaled_roof_root {d : ℕ} {a x : ℝ} (ap : 0 < a) (xp : 0 ≤ x) :
    (a^(d + 1) * x)^((d : ℝ) + 1)⁻¹ = a * x^((d : ℝ) + 1)⁻¹ := by
  rw [Real.mul_rpow (pow_nonneg ap.le _) xp, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one,
    Real.rpow_rpow_inv ap.le (by positivity : (d : ℝ) + 1 ≠ 0)]

/-- Weighted (no a+b=1 condition) weak BM on the actual spatial-frequency roof
coordinate space. This is used on unbalanced sublevel cuts, not as an equality axiom. -/
theorem actual_weighted_roof_volume_BM {d : ℕ} (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (X Y Z : Set ((Fin d → ℝ) × ℝ)) (xc : IsCompact X) (yc : IsCompact Y) (zc : IsCompact Z)
    (xp : 0 < (volume X).toReal) (yp : 0 < (volume Y).toReal)
    (inc : a • X + b • Y ⊆ Z) :
    a * (volume X).toReal^((d : ℝ) + 1)⁻¹ + b * (volume Y).toReal^((d : ℝ) + 1)⁻¹
      ≤ (volume Z).toReal^((d : ℝ) + 1)⁻¹ := by
  classical
  let := actual_roof_haar d
  let K : Fin 3 → Set ((Fin d → ℝ) × ℝ) := ![a • X, b • Y, Z]
  have comp (i : Fin 3) : IsCompact (K i) := by
    fin_cases i <;> first | exact xc.smul a | exact yc.smul b | exact zc
  have vx : 0 < (volume (a • X)).toReal := by
    rw [scaled_roof_vol ha]
    exact mul_pos (pow_pos ha _) xp
  have vy : 0 < (volume (b • Y)).toReal := by
    rw [scaled_roof_vol hb]
    exact mul_pos (pow_pos hb _) yp
  have nonY : (b • Y).Nonempty := by
    by_contra no
    rw [Set.not_nonempty_iff_eq_empty.mp no, measure_empty, ENNReal.toReal_zero] at vy
    exact (lt_irrefl 0 vy)
  obtain ⟨u, hu⟩ := nonY
  have incl : (fun z => z + u) '' (a • X) ⊆ Z := by
    rintro _ ⟨x, hx, rfl⟩; exact inc (add_mem_add hx hu)
  have translated : volume ((fun z => z + u) '' (a • X)) = volume (a • X) :=
    by rw [image_add_right];exact measure_preimage_add_right volume (-u) _
  have vz : 0 < (volume Z).toReal := vx.trans_le (by
    rw [← translated];exact ENNReal.toReal_mono zc.measure_ne_top (measure_mono incl))
  have vp i : 0 < (volume (K i)).toReal := by fin_cases i <;> first | exact vx | exact vy | exact
    vz
  have ne i : (K i).Nonempty := by
    by_contra no
    have h := vp i
    rw [Set.not_nonempty_iff_eq_empty.mp no, measure_empty, ENNReal.toReal_zero] at h
    exact (lt_irrefl 0 h)
  let r := ((d : ℝ) + 1)⁻¹
  let J (i : Fin 3) := 2 * (volume (K i)).toReal
  have mass (i) : (volume (K i)).toReal = J i / 2 := by dsimp only [J];ring
  have weak := physical_roof_weak_BM K comp ne inc J (fun i => mul_pos (by norm_num) (vp i)) mass
  have factor i : (J i)^r = (2 : ℝ)^r * (volume (K i)).toReal^r :=
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ENNReal.toReal_nonneg
  change (J 0)^r + (J 1)^r ≤ (J 2)^r at weak
  rw [factor 0, factor 1, factor 2, ← mul_add] at weak
  have cut := (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) r)).mp weak
  change (volume (a • X)).toReal^r + (volume (b • Y)).toReal^r ≤ (volume Z).toReal^r at cut
  rw [scaled_roof_vol ha, scaled_roof_vol hb, scaled_roof_root ha ENNReal.toReal_nonneg,
    scaled_roof_root hb ENNReal.toReal_nonneg] at cut
  exact cut

end C181Broader
