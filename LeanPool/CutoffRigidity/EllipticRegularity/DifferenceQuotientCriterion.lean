/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Modified for Lean Pool from the cutoff-rigidity elliptic regularity development.

module

public import LeanPool.CutoffRigidity.EllipticRegularity.DifferenceQuotientBound
import TauCeti.Analysis.Sobolev.DifferenceQuotient

/-! # Bounded difference quotients give a weak derivative
-/

@[expose] public section

open Filter MeasureTheory TopologicalSpace
open scoped ContDiff Distributions Topology

namespace CutoffRigidity.Riemann.Diff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem Lp_inner_eq_integral (y z : Lp ℝ 2 (volume : Measure E)) :
    inner ℝ y z = ∫ x, y x * z x := by
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [mul_comm]

theorem Lp_norm_sq_eq (y : Lp ℝ 2 (volume : Measure E)) : ‖y‖ ^ 2 = ∫ x, y x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Lp_inner_eq_integral]
  congr 1; funext x; ring

theorem Lp_norm_eq_l2 (y : Lp ℝ 2 (volume : Measure E)) : ‖y‖ = l2 (fun x => y x) := by
  unfold l2
  have := Lp_norm_sq_eq y
  rw [← this, Real.sqrt_sq (norm_nonneg _)]

theorem norm_toLp_eq_l2 {g : E → ℝ} (hg : MemLp g 2 volume) : ‖hg.toLp g‖ = l2 g := by
  rw [Lp_norm_eq_l2]
  unfold l2
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  simp [hx]

/-- Tau Ceti's difference-quotient criterion applied on the sequence `1 / (n + 1)`. -/
theorem exists_hasWDeriv_of_bdd_dq {v : E} {f : E → ℝ} (hf : MemLp f 2 volume) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ n : ℕ, l2 (dq v (1 / ((n : ℝ) + 1)) f) ≤ M) :
    ∃ w, MemLp w 2 volume ∧ HasWDeriv Set.univ v f w ∧ l2 w ≤ M := by
  have hfLoc := (hf.locallyIntegrable (by norm_num)).locallyIntegrableOn Set.univ
  have hTendsto : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      positivity
  have hBound (K : Set E) :
      ∃ᶠ t in 𝓝[≠] (0 : ℝ),
        eLpNorm (fun x => t⁻¹ * (f (x + t • v) - f x)) 2 (volume.restrict K) ≤
          ENNReal.ofReal M := by
    apply hTendsto.frequently
    refine Eventually.frequently (Eventually.of_forall fun n => ?_)
    let difference := dq v (1 / ((n : ℝ) + 1)) f
    have hDifference : MemLp difference 2 volume := memLp_dq hf
    have hNorm : (eLpNorm difference 2 volume).toReal ≤ M := by
      rw [← Lp.norm_toLp difference hDifference, norm_toLp_eq_l2]
      exact hb n
    calc eLpNorm (fun x => (1 / ((n : ℝ) + 1))⁻¹ *
          (f (x + (1 / ((n : ℝ) + 1)) • v) - f x)) 2 (volume.restrict K)
        = eLpNorm difference 2 (volume.restrict K)
          := by
            unfold difference dq
            simp only [div_eq_inv_mul, mul_comm]
      _ ≤ eLpNorm difference 2 volume := eLpNorm_restrict_le _ _ _ _
      _ ≤ ENNReal.ofReal M := (ENNReal.le_ofReal_iff_toReal_le hDifference.eLpNorm_ne_top hM).2
        hNorm
  let existence (m : Measure E) : Prop := ∃ w : E →₂[m] ℝ, ‖w‖ ≤ M ∧
    TauCeti.HasWeakLineDerivOn volume (⊤ : Opens E) f w v
  have hInitial : existence (volume.restrict (⊤ : Opens E)) :=
    TauCeti.exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le
      (Ω := (⊤ : Opens E)) hfLoc v hM (fun K _ _ => hBound K)
  have hMeasure : (volume : Measure E).restrict (⊤ : Opens E) = volume :=
    Measure.restrict_univ
  obtain ⟨w, hwNorm, hwWeak⟩ : existence volume := hMeasure ▸ hInitial
  refine ⟨w, Lp.memLp w, ⟨hfLoc, hwWeak.locallyIntegrableOn_deriv, ?_⟩,
    (Lp_norm_eq_l2 w).symm.le.trans hwNorm⟩
  intro φ hφ
  let test : 𝓓((⊤ : Opens E), ℝ) := ⟨φ, hφ.1, hφ.2.1, hφ.2.2⟩
  have hDeriv (x : E) : lineDeriv ℝ φ x v = pd v φ x :=
    (hφ.1.differentiable (by simp) x).lineDeriv_eq_fderiv
  simpa only [test, TestFunction.coe_mk, smul_eq_mul, mul_comm, hDeriv]
    using hwWeak.integral_lineDeriv_smul_eq_neg_integral_smul test

end CutoffRigidity.Riemann.Diff
