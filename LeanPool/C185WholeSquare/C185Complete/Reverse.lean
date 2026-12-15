/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Complete.Decode

/-!
# Reverse in complete
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Mix C185Grade C185Square C185Multi C185Fine C185Collar
namespace C185Complete
variable {N q : ℕ}

/-- Terminal-block refill kernel driven by a fresh field with site law `μ`. -/
def refillK (hq : 21 ≤ q) (μ : Measure ℝ) (s : ℝ) :=
  draw (@refill N q hq) (fun _ => fullMass N μ s)
private theorem seed_rows (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    (∀ z, 0≤fullMass N μ s z) ∧ ∑ z,fullMass N μ s z=1 := by
  refine ⟨fun _ => measureReal_nonneg,?_⟩
  simpa [fullMass,law] using sum_measureReal_preimage_singleton (μ := grid N μ)
    Finset.univ (f := squareField N s) (fun z _ => field_measurable N s (measurableSet_singleton z))
theorem refill_rows (hq : 21 ≤ q) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    Rows (@refillK N q hq μ s) := draw_rows _ (fun _ => seed_rows μ s)

theorem refill_action (hq : 21 ≤ q) (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] (s : ℝ) :
    runK (word (copies N q) (cellMass (q-1) ν s)) (refillK hq μ s) =
    law ((grid N ν).prod (grid N μ)) (fun z => assembleWords (Cuts N q hq) (terminal (Cuts N q
      hq)) s
      (portion _ (terminal (Cuts N q hq))ᶜ (squareField N s z.1)) z.2) := by
  let J := fun z : (Site N → ℝ) × (Site N → ℝ) => (read hq (squareField N s z.1),
    squareField N s z.2)
  have meas : Measurable J := (((measurable_of_finite (@read N q hq)).comp (field_measurable N
    s)).comp measurable_fst).prodMk
      ((field_measurable N s).comp measurable_snd)
  have P : lift (@readMass N q hq ν s) (fun _ => fullMass N μ s) = law ((grid N ν).prod (grid N
    μ)) J := by
    funext p
    have eq : J ⁻¹' {p} = ((read hq ∘ squareField N s) ⁻¹' {p.1}) ×ˢ ((squareField N s) ⁻¹'
      {p.2}) := by
      ext z; change J z=p ↔ _;exact Prod.ext_iff
    simp only [lift,readMass,fullMass,law,eq,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
  rw [←iid_words hq ν s,refillK,draw_action,P,
    push_observe _ _ (fun x => meas (measurableSet_singleton x))]
  exact congrArg (law _) (funext fun z => uses_only_blocks hq s z.1 z.2)

/-- Decoder that refills terminal blocks, places block words, and redraws seam letters. -/
def back (hq : 21 ≤ q) (μ : Measure ℝ) (s : ℝ) :=
  compK (refillK (N:=N) hq μ s)
    (compK (delta (place (Cuts N q hq))) (rebuild μ s (seams (Cuts N q hq))))
theorem back_rows (hq : 21 ≤ q) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    Rows (@back N q hq μ s) :=
  compose_rows (refill_rows hq μ s) (compose_rows (delta_rows _) (rebuild_rows μ s _))

/-- Total variation between the square under `ν` and the output from feeding its words to the `μ`
decoder. -/
def loss (hq : 21 ≤ q) (μ ν : Measure ℝ) (s : ℝ) :=
  C185Poisson.tv (fullMass N ν s) (runK (word (copies N q) (cellMass (q-1) ν s)) (back hq μ s))
/-- A single stochastic decoder of the complete words, parameterized by the
reference only, pays the physical seam cost plus the physical terminal cost. -/
theorem physical_reverse (hq : 21 ≤ q) (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] (s : ℝ) :
    @loss N q hq μ ν s ≤ reverseLoss N q hq μ ν s + redrawLoss (Cuts N q hq) (terminal (Cuts N
      q hq)) μ ν s := by
  let C := Cuts N q hq
  let G := law (grid N ν) (groups C ∘ squareField N s)
  let U := runK (word (copies N q) (cellMass (q-1) ν s)) (refillK hq μ s)
  have E : push (place C) G = masked ((seams C).map atEdge) ν s := by
    have m := (measurable_of_finite (groups C)).comp (field_measurable N s)
    dsimp only [G]; rw [push_observe _ _ (fun x => m (measurableSet_singleton x))]
    exact congrArg (law _) (funext fun x => place_groups C (squareField N s x))
  have first : C185Poisson.tv G U = redrawLoss C (terminal C) μ ν s := by
    dsimp only [G,U,C]; rw [law_groups,refill_action];rfl
  let K := rebuild μ s (seams C)
  have bound : C185Poisson.tv (runK (push (place C) G) K) (runK (push (place C) U) K)
      ≤ redrawLoss C (terminal C) μ ν s :=
    (contraction (rebuild_rows μ s _) (hasSum_fintype _).summable (hasSum_fintype _).summable).trans
      ((push_contract _ G U).trans_eq first)
  rw [E] at bound
  have tri := finite_triangle (fullMass N ν s) (runK (masked ((seams C).map atEdge) ν s) K)
    (runK (push (place C) U) K)
  unfold loss back
  rw [compose_action (refill_rows hq μ s) (hasSum_fintype _).summable,
    compose_action (delta_rows _) (hasSum_fintype _).summable]
  exact tri.trans (add_le_add (le_refl _) bound)
end C185Complete
