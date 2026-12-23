/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevLattice
public import LeanPool.SolaUnique.Library.DMOP.Products.Full
public import LeanPool.SolaUnique.Library.DMOP.ReverseLevels.Tail
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # prop:lift#level-weight

Use the same clipped absolute value for both signs. The pointwise version constructed
from the chosen representative has the asserted bounds even on the exceptional set.
-/

public section

open MeasureTheory Filter

namespace PLaplace.Paper.prop_lift

variable {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {Ω : TopologicalSpace.Opens (Fin n → ℝ)}

private theorem clipped_abs (w : SobolevSpace Ω p) :
    ∃ z : SobolevSpace Ω p, (z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => min 1 |w.value x|) ∧ ‖z‖ ≤ ‖w‖ := by
  have hl := DMOP.DF1_lipschitzWith_abs.const_min 1
  have hle (t : ℝ) : |min 1 (|t|)| ≤ |t| := by
    rw [abs_of_nonneg (le_min zero_le_one (abs_nonneg t))]
    exact min_le_right _ _
  obtain ⟨z, hv, hg⟩ := exists_sobolev_lipschitz_comp w hl hle
  refine ⟨z, hv, DMOP.DF1_norm_le_of_le ?_ ?_⟩
  · rw [← one_mul ‖w.value‖]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hv] with x hx
    rw [hx, one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact hle _
  · rw [← one_mul ‖w.grad‖]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hg] with x hx
    rw [hx, norm_smul]
    have h := norm_deriv_le_of_lipschitz (x₀ := w.value x) hl
    rw [NNReal.coe_one] at h
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- prop:lift#level-weight. At each positive height the cutoff
belongs to the bounded Sobolev class with the stated norm bound. Its representative
equals one on the bad set, and multiplication by it decreases either level measure. -/
theorem level_weight (hp : 1 < p)
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (u₀ : SobolevSpace Ω p) (u₀t : (Fin n → ℝ) → ℝ)
    (h₀ : IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL u₀ u₀t)
    (m : ℝ) (hm : 0 < m) :
    let ζ := fun t : ℝ => min 1 (2 * |t| / m)
    ∃ z : SobolevSpace Ω p,
      (z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => ζ (u₀.value x)) ∧
      MemLp z.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ‖z‖ ≤ 2 / m * ‖u₀‖ ∧
      IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL z (fun x => ζ (u₀t x)) ∧
      (∀ x, 0 ≤ ζ (u₀t x) ∧ ζ (u₀t x) ≤ 1 ∧ (m / 2 ≤ |u₀t x| → ζ (u₀t x) = 1)) ∧
      ∀ β : FiniteMeasure ↥(Problem.dirichlet.carrier Ω),
        ∃ θ : FiniteMeasure ↥(Problem.dirichlet.carrier Ω),
          (θ : Measure ↥(Problem.dirichlet.carrier Ω)) =
            (β : Measure ↥(Problem.dirichlet.carrier Ω)).withDensity
              (fun x => ENNReal.ofReal (ζ (u₀t x))) ∧
          (θ : Measure ↥(Problem.dirichlet.carrier Ω)) ≤ (β : Measure
              ↥(Problem.dirichlet.carrier Ω)) := by
  intro ζ
  have hc : 0 ≤ 2 / m := by positivity
  obtain ⟨z, hz, hzn⟩ := clipped_abs ((2 / m) • u₀)
  have he : z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => ζ (u₀.value x) := by
    filter_upwards [hz, Lp.coeFn_smul (2 / m) u₀.value] with x hx hy
    rw [hx, DMOP.DR1_value_smul, hy, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
      div_mul_eq_mul_div]
  have hb (t : ℝ) : 0 ≤ ζ t ∧ ζ t ≤ 1 :=
    ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hq : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) (fun x => ζ (u₀t x)) :=
    DMOP.DR1_qc_comp (F := ζ) (by unfold ζ; fun_prop) h₀.1
  have hae : (fun x => ζ (u₀t x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] z.value := by
    filter_upwards [he, h₀.2.1] with x hx hy
    rw [hx, hy]
  refine ⟨z, he, ?_, ?_, ⟨hq, hae, ?_⟩, ?_, ?_⟩
  · refine memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 ?_
    filter_upwards [he] with x hx
    rw [hx, Real.norm_eq_abs, abs_of_nonneg (hb _).1]
    exact (hb _).2
  · rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc] at hzn
  · intro w f hw hf
    exact Capacity.qe_eq_of_ae_eq hp Ω hq (DMOP.DR1_qc_mono hf.1 (Set.subset_univ _))
      (hae.trans (hw.symm.trans (ae_restrict_of_ae hf.2.symm)))
  · intro x
    refine ⟨(hb _).1, (hb _).2, fun hx => min_eq_left ((le_div_iff₀ hm).mpr ?_)⟩
    linarith
  · intro β
    let B := (β : Measure ↥(Problem.dirichlet.carrier Ω))
    have hle : B.withDensity (fun x => ENNReal.ofReal (ζ (u₀t x))) ≤ B := by
      refine (withDensity_mono (g := 1) (Eventually.of_forall fun x => ?_)).trans
        (withDensity_one.le)
      exact ENNReal.ofReal_le_one.mpr (hb _).2
    exact ⟨⟨_, isFiniteMeasure_of_le _ hle⟩, rfl, hle⟩

end PLaplace.Paper.prop_lift

end
