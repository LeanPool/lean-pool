/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzdReverseBudget

/-! Supports the binary-movie formalization, beginning with `priorPass`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (d : X → Bool)
/-- Passage in the chosen color initialized with its stationary interior weights. -/
def priorPass := colorPassage C d (fun j => C.π j) (fun j => (C.positive j).le)
/-- Unfiltered exit-time density of the stationary-prior color passage. -/
def guardGross (u : ℝ) := successDensity (priorPass C d) (fun _ _ => 1) u
theorem prior_decreasing (i : Inside d) :
    AntitoneOn (fun t => ageRow (priorPass C d) t i) (Ici 0) := by
  let f := fun t => ageRow (priorPass C d) t i
  let dd := fun t => -(∑ j, entering C d j * propM (killedQ (priorPass C d)) t j i)
  have h (t : ℝ) : HasDerivAt f (dd t) t :=
    residualPalm_deriv C d (fun _ _ => 1) (fun _ _ => ⟨zero_le_one, le_rfl⟩) t i
  apply
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun t _ => (h t).continuousAt.continuousWithinAt) (fun t _ => (h t).hasDerivWithinAt)
  intro t ht; apply neg_nonpos.mpr; apply Finset.sum_nonneg; intro j _
  apply mul_nonneg _ (killed_kernel_nonneg (priorPass C d) (interior_subset ht) ..)
  exact
    Finset.sum_nonneg fun k _ => by
      split <;>
        first
        | exact le_rfl
        | exact mul_nonneg (C.positive _).le (C.nonneg ..)
theorem guard_fraction (u : ℝ) (hu : 0 ≤ u) (j : Inside d) : ageRow
    (priorPass C d) u j/C.π j ∈ Icc 0 1 := by
  refine ⟨div_nonneg (age_nonneg _ _ hu _) (C.positive _).le,(div_le_one (C.positive _)).mpr ?_⟩
  simpa [age_initial,priorPass,colorPassage] using prior_decreasing C d j (show
    (0:ℝ)∈Ici 0 from by simp) (show u∈Ici 0 from hu) hu
theorem guard_antitone : AntitoneOn (guardGross C d) (Ici 0) := by
  intro s hs t ht hst
  apply Finset.sum_le_sum;intro i _;apply Finset.sum_le_sum;intro e _
  simp only [mul_one]
  exact mul_le_mul_of_nonneg_right (prior_decreasing C d i hs ht hst) ((priorPass C d).out0 ..)
theorem guard_budget (u : ℝ) (hu : 0 < u) : guardGross C d u ≤ 1 / u := by
  have cs : Continuous (guardGross C d) :=
    continuous_iff_continuousAt.mpr fun t =>
      (success_derivative (priorPass C d) _ t).continuousAt
  have low :=
    intervalIntegral.integral_mono_on (μ := volume) hu.le
      (intervalIntegrable_const (c := guardGross C d u)) (cs.intervalIntegrable 0 u)
      (fun t h => guard_antitone C d h.1 hu.le h.2)
  have up :=
    finite_gate_budget (priorPass C d) (fun _ _ => 1) (fun _ _ => ⟨zero_le_one, le_rfl⟩) u
      hu.le
  have nn : 0 ≤ ∑ j, if d j then 0 else C.π j :=
    Finset.sum_nonneg fun j _ => by
      split <;>
        first
        | exact le_rfl
        | exact (C.positive _).le
  have hA : (∑ i : Inside d, C.π i) ≤ 1 := by linarith [C.norm, palette_sum d C.π]
  change (∫ t in 0..u, guardGross C d t) ≤ ∑ i : Inside d, C.π i at up
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at low
  exact (le_div_iff₀ hu).mpr ((low.trans up).trans hA)
end A62U12.Ideal
