/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Adapts DiffReg2 and DiffRegSmooth, using the pool's existing Friedrichs form.

module

public import LeanPool.CutoffRigidity.Friedrichs.ChartRegularity
public import LeanPool.CutoffRigidity.Friedrichs.Resolvent

/-! # Smooth representatives of the weighted diffusion semigroup -/

public section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold NNReal

namespace CutoffRigidity.Riemann.Diff

open CutCur

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [MeasurableSpace M] [BorelSpace M]
  {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : IsWeightedVolume F μ V)

/-- A function is locally of Sobolev order `m` in every preferred chart. -/
@[expose] def ChartLocSob (m : ℕ) (u : M → ℝ) : Prop :=
  ∀ center : M, LocSob (stdOrthonormalBasis ℝ F) (chartAt F center).target m
    (u ∘ (chartAt F center).symm)

include hV hμ in
/-- Taking a positive-parameter Friedrichs resolvent gains two local Sobolev orders. -/
theorem chartLocSob_resolvent {lam : ℝ} (hlam : 0 < lam) (m : ℕ) (g : M →₂[μ] ℝ)
    (hg : ChartLocSob F m (g : M → ℝ)) :
    ChartLocSob F (m + 2) ((diffFormData F hV hμ).resolvent lam g : M → ℝ) := by
  intro center
  let S := diffFormData F hV hμ
  obtain ⟨_, hu, heq, hcoeff, hell⟩ :=
    chart_regular_data F hV hμ (S.resolvent_mem_Q hlam g) g (g : M → ℝ)
      (Lp.stronglyMeasurable g).measurable Filter.EventuallyEq.rfl (S.E_resolvent hlam g) center
  exact weak_solution_locSob_step (stdOrthonormalBasis ℝ F) (chartAt F center).open_target
    hcoeff hell (smooth_density F hV center)
    (fun _ hx ↦ weightedChartDensity_pos F V center hx) lam hu heq m (hg center)

include hV hμ in
/-- Every iterate of the unit resolvent gains twice its order in local Sobolev regularity. -/
theorem chartLocSob_resolvent_pow (k : ℕ) (g : M →₂[μ] ℝ) :
    ChartLocSob F (2 * k) ((((diffFormData F hV hμ).R ^ k) g : M →₂[μ] ℝ) : M → ℝ) := by
  induction k with
  | zero =>
    simpa using (show ChartLocSob F 0 (g : M → ℝ) from fun center ↦
      LocL2.locSob_zero (locL2_chart F hV hμ g center))
  | succ k ih =>
    let S := diffFormData F hV hμ
    have hp : (S.R ^ (k + 1)) g = S.resolvent 1 ((S.R ^ k) g) := by
      rw [pow_succ', S.resolvent_one]
      rfl
    change ChartLocSob F (2 * (k + 1)) (((S.R ^ (k + 1)) g : M →₂[μ] ℝ) : M → ℝ)
    rw [Nat.mul_succ, hp]
    exact chartLocSob_resolvent F hV hμ one_pos (2 * k) _ ih

include hV hμ in
/-- An element in the range of every power of the unit resolvent has a smooth representative. -/
theorem exists_smooth_of_resolvent_powers (u : M →₂[μ] ℝ)
    (h : ∀ k : ℕ, ∃ w : M →₂[μ] ℝ, u = ((diffFormData F hV hμ).R ^ k) w) :
    ∃ v : M → ℝ, MSmooth F v ∧ (u : M → ℝ) =ᵐ[μ] v := by
  refine exists_smooth_of_chart_smooth F hV hμ u fun center ↦
    exists_smooth_of_locSob (b := stdOrthonormalBasis ℝ F)
      (chartAt F center).open_target fun m ↦ ?_
  obtain ⟨g, hg⟩ := h m
  rw [hg]
  exact (chartLocSob_resolvent_pow F hV hμ m g center).mono (by omega)

include hV hμ in
/-- Every positive-time Friedrichs semigroup output has a smooth representative. -/
theorem smooth_rep_semigroup {t : ℝ≥0} (ht : t ≠ 0) (g : M →₂[μ] ℝ) :
    ∃ v : M → ℝ, MSmooth F v ∧
      ((diffFormData F hV hμ).semigroup t g : M → ℝ) =ᵐ[μ] v := by
  refine exists_smooth_of_resolvent_powers F hV hμ _ fun k ↦ ?_
  obtain ⟨B, hB⟩ := (diffFormData F hV hμ).semigroup_eq_pow_mul ht k
  exact ⟨B g, by rw [hB]; rfl⟩

end CutoffRigidity.Riemann.Diff
