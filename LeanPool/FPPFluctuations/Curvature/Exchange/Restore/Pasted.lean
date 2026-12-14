/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.HoleTests
import LeanPool.FPPFluctuations.Curvature.Identity.One.Bounds

/-! The tested field for the removed core uses the completed option layer in the dyadic hole. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice
open scoped ENNReal

private theorem restore_shell_off_option_layer {N : ℕ} {I : ℤ × ℤ}
    (hI : I ∈ shellIntervals N) (hcentral : I ≠ (0, 1)) : I.2 ≤ 0 ∨ 1 ≤ I.1 := by
  simp only [shellIntervals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range] at hI
  rcases hI with ((rfl | rfl) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩
  · exact (hcentral rfl).elim
  · exact Or.inl le_rfl
  · exact Or.inr (one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2))
  · exact Or.inl (neg_nonpos.mpr (by positivity : 0 ≤ (2 : ℤ) ^ j))

/-- The ordinary shell paste tolerates replacement of its central layer by an admissible option
provided the corresponding completed option shell passes. -/
theorem restore_option_shellZ_le (μ : PtNorm 1) (t : ℝ) (L d : ℕ)
    (N c₁ uStar ε Cε lam Z r h : ℝ) (o : Site) (j : ℕ) (old completed : RSample)
    (hL : (0 : ℝ) < L) (hr : 0 < r) (hs : h * r = (2 : ℝ) ^ j * L)
    (hold : ShellTestOn μ t L d N c₁ uStar ε Cε lam Z r (fun _ => True) o old)
    (hnew : ShellTestOn μ t L d N c₁ uStar ε Cε lam Z r (InHole L h r) o completed)
    (κ : OptionKind) (hκ : κ.IsAdmissible (siteCell d o.2)) :
    let s : ℤ := 2 ^ j
    let field : Config 1 := fun e => if layerOf L e = o.1
      then κ.field L t d o.1 (primaryField completed) (auxField completed) e
      else if (o.1 : ℤ) - s ≤ layerOf L e ∧ layerOf L e < o.1 + s
        then primaryField completed e else primaryField old e
    shellZ μ t (((o.2 * d : ℤ) : ℝ) - t * ((o.1 : ℝ) * L))
      L N c₁ uStar ε Cε lam o.1 r field ≤ ENNReal.ofReal Z := by
  intro s field
  let hline := (((o.2 * d : ℤ) : ℝ) - t * ((o.1 : ℝ) * L))
  let base : Config 1 := fun e => if (o.1 : ℤ) - s ≤ layerOf L e ∧ layerOf L e < o.1 + s
    then primaryField completed e else primaryField old e
  have hbase := upper_shellZ_hole_paste μ t L d N c₁ uStar ε Cε lam Z r h o j old completed
    hL hr hs hold hnew
  change shellZ μ t hline L N c₁ uStar ε Cε lam o.1 r base ≤ _ at hbase
  apply Finset.sup_le
  intro I hI
  let χ := chiRatio (((I.2 : ℝ) - I.1) * L) r
  change intervalZ μ t hline L (o.1 + I.1) (o.1 + I.2) c₁ uStar ε Cε field *
    ENNReal.ofReal (χ ^ (-lam)) ≤ _
  by_cases hcent : I = (0, 1)
  · subst I
    have hhole : InHole L h r (0, 1) := by
      rw [InHole, hs]
      norm_num
      exact le_mul_of_one_le_left hL.le (one_le_pow₀ (by norm_num))
    have ht := hnew.2 hhole κ hκ
    have he : intervalZ μ t hline L (o.1 + (0 : ℤ)) (o.1 + 1) c₁ uStar ε Cε field =
        intervalZ μ t hline L (o.1 + (0 : ℤ)) (o.1 + 1) c₁ uStar ε Cε
          (κ.field L t d o.1 (primaryField completed) (auxField completed)) := by
      apply one_intervalZ_congr
      rintro x ⟨a, ha, hb, _, hLayer⟩
      have ha' : layerOf L x = (o.1 : ℤ) := by omega
      simp only [field, ha', ite_true]
    rw [he, add_zero]
    have hχ : 0 < chiRatio (L : ℝ) r := (div_pos hL hr).trans_le (le_max_left ..)
    have hχ' : χ = chiRatio (L : ℝ) r := by norm_num [χ]
    rw [hχ']
    calc
      _ ≤ ENNReal.ofReal (Z * chiRatio (L : ℝ) r ^ lam) *
          ENNReal.ofReal (chiRatio (L : ℝ) r ^ (-lam)) := mul_le_mul' ht le_rfl
      _ = ENNReal.ofReal Z := by
        rw [← ENNReal.ofReal_mul' (Real.rpow_nonneg hχ.le _), mul_assoc,
          ← Real.rpow_add hχ, add_neg_cancel, Real.rpow_zero, mul_one]
  · have hoff := restore_shell_off_option_layer hI hcent
    have he : intervalZ μ t hline L (o.1 + I.1) (o.1 + I.2) c₁ uStar ε Cε field =
        intervalZ μ t hline L (o.1 + I.1) (o.1 + I.2) c₁ uStar ε Cε base := by
      apply one_intervalZ_congr
      rintro x ⟨a, ha, hb, _, hLayer⟩
      have hne : layerOf L x ≠ (o.1 : ℤ) := by rcases hoff with h | h <;> omega
      simp only [field, base, hne, ite_false]
    rw [he]
    exact (Finset.le_sup hI).trans hbase

end FPPCurvature
