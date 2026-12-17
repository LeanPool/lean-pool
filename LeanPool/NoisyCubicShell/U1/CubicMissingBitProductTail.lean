/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicMissingBitFiniteProduct
public import LeanPool.NoisyCubicShell.U1.PhysicalProductDetector

/-! # Cubic Missing Bit Product Tail -/

@[expose] public section

namespace U1.Chi
open Finset Filter MeasureTheory ProbabilityTheory U1.OpenFace
open scoped ENNReal

noncomputable section

/-- Hoeffding for the finite product law itself, with a separate local readout per vote. -/
theorem missingBitProductMajority_hoeffding {N : ℕ} (hN : 0 < N) {A : Type*} [Fintype A]
    (μ : Fin N → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hTot : ∀ i, ∑ a, μ i a = 1)
    (vote : Fin N → A → Bit) (t : Bit) (θ : ℝ) (hθ : 0 ≤ θ)
    (hmean : ∀ i, θ ≤ ∑ a, μ i a * bitSign (vote i a + t)) :
    finiteEventMass (missingBitProductMass μ)
        (fun w => missingBitMajority (fun i => vote i (w i)) ≠ t) ≤
      Real.exp (-θ ^ 2 * (N : ℝ) / 8) :=
  by
  classical
  let : MeasurableSpace A := ⊤
  let : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let p (i : Fin N) : PMF A :=
    PMF.ofFintype (fun a => ENNReal.ofReal (μ i a))
      (by rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hμ i a), hTot, ENNReal.ofReal_one])
  let m (i : Fin N) := (p i).toMeasure
  let M := Measure.pi m
  let x (i : Fin N) (a : A) := bitSign (vote i a + t)
  let X (i : Fin N) (w : Fin N → A) := x i (w i)
  have hmx (i : Fin N) : Measurable (x i) := fun _ _ => trivial
  have hmeas (i : Fin N) : Measurable (X i) := (hmx i).comp (measurable_pi_apply i)
  have hindep : iIndepFun X M :=
    iIndepFun_pi (μ := m) (X := x) (fun i => (hmx i).aemeasurable)
  have hb (i : Fin N) : ∀ᵐ w ∂M, X i w ∈ Set.Icc (-1 : ℝ) 1 :=
    by
    apply Eventually.of_forall
    intro w
    by_cases hz : vote i (w i) + t = 0 <;> norm_num [X, x, bitSign, hz]
  have hE (i : Fin N) : θ ≤ ∫ w, X i w ∂M :=
    by
    change θ ≤ ∫ w, x i (Function.eval i w) ∂Measure.pi m
    have he := measurePreserving_eval m i
    have hm :=
      (hmx i).aestronglyMeasurable (μ := Measure.map (Function.eval i) (Measure.pi m))
    rw [← integral_map he.measurable.aemeasurable hm, he.map_eq]
    change θ ≤ ∫ a, x i a ∂(p i).toMeasure
    rw [PMF.integral_eq_sum]
    simpa only [smul_eq_mul, p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hμ _ _), x] using
      hmean i
  have hsum :
    θ * (((univ : Finset (Fin N)).card : ℕ) : ℝ) / 2 ≤
      ∑ i ∈ (univ : Finset (Fin N)), ∫ w, X i w ∂M :=
    by
    have hs : ∑ i : Fin N, θ ≤ ∑ i : Fin N, ∫ w, X i w ∂M := sum_le_sum fun i _ => hE i
    rw [sum_const, nsmul_eq_mul] at hs
    have hp : 0 ≤ ((univ : Finset (Fin N)).card : ℝ) * θ := by positivity
    linarith only [hs, hp]
  have hfin : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, mem_univ _⟩
  have hTail := detector_hoeffding_contest M X hmeas hindep hb univ hfin θ hθ hsum
  have hSub : {w | missingBitMajority (fun i => vote i (w i)) ≠ t} ⊆ {w | (∑ i, X i w) ≤ 0} :=
    fun _ h => missingBitMajority_error_sign _ _ h
  have hMass (w : Fin N → A) : M.real { w } = missingBitProductMass μ w :=
    by
    rw [measureReal_def, Measure.pi_singleton]
    simp only [m, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ENNReal.toReal_prod, missingBitProductMass, p, PMF.ofFintype_apply]
    exact prod_congr rfl fun i _ => ENNReal.toReal_ofReal (hμ _ _)
  let E := univ.filter (fun w : Fin N → A => missingBitMajority (fun i => vote i (w i)) ≠ t)
  have hCast :
    (↑E : Set (Fin N → A)) = {w | missingBitMajority (fun i => vote i (w i)) ≠ t} :=
    by
    ext w
    simp [E]
  have hBound := (measureReal_mono (μ := M) hSub).trans hTail
  rw [← hCast, ← sum_measureReal_singleton] at hBound
  simp_rw [hMass] at hBound
  have hMeasure :
    finiteEventMass (missingBitProductMass μ)
        (fun w => missingBitMajority (fun i => vote i (w i)) ≠ t) =
      ∑ w ∈ E, missingBitProductMass μ w :=
    by
    unfold finiteEventMass E
    rw [sum_filter]
    exact
      sum_congr rfl fun w _ => by
        by_cases hw : missingBitMajority (fun i => vote i (w i)) ≠ t <;> simp [hw]
  rw [hMeasure]
  simpa only [card_univ, Fintype.card_fin] using hBound

end
end U1.Chi
