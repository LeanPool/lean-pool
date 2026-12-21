/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorJointFlow

/-! Exact cancellation of the operational speed on a pure patch. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped NNReal BoundedContinuousFunction Topology

namespace C201.AppendixB.Selector
open SpeedChange.OneSided

theorem scaled_inverseTime {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : Flow ℝ≥0 X) (ψ : Flow ℝ≥0 Y) (ρ : X →ᵇ ℝ) (d : Y →ᵇ ℝ) {l b : ℝ} (hl : 0 < l)
    (hb : ∀ x, l ≤ ρ x) (hp : 0 < b) (hd : ∀ y, b ≤ d y) (c : ℝ≥0) (x : X) (y : Y)
    (he : ∀ t, ρ (φ t x) = (c : ℝ) * d (ψ (c * t) y)) (u : ℝ≥0) :
    c * inverseTime φ ρ hl hb u x = inverseTime ψ d hp hd u y := by
  let v := inverseTime φ ρ hl hb u x
  have H : (∫ t in 0..((c * v : ℝ≥0) : ℝ), d (ψ t.toNNReal y)) = (u : ℝ) := by
    have h :=
      intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := (v : ℝ))
        (fun t : ℝ => d (ψ t.toNNReal y)) (c : ℝ)
    rw [mul_zero, ← intervalIntegral.integral_smul] at h
    rw [NNReal.coe_mul, ← h, ← inverseTime_clock φ ρ hl hb u x]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [he, smul_eq_mul]
    erw [Real.toNNReal_mul (show 0 ≤ (c : ℝ) from c.2), Real.toNNReal_coe]
  apply NNReal.eq
  apply (liftedIso ψ d hp hd (0, y)).injective
  change
    liftedIso ψ d hp hd (0, y) ((c * v : ℝ≥0) : ℝ) =
      (liftedIso ψ d hp hd (0, y)) ((liftedIso ψ d hp hd (0, y)).symm (u : ℝ))
  rw [OrderIso.apply_symm_apply, liftedIso_apply]
  simpa only [add_zero] using H

variable {ι κ E T : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]
  (a : ι → C(SelectorCircle, ℝ)) (ha : ∀ i s, 0 ≤ a i s) (w : ι → ℝ≥0) (J : ι → E)
  (σ : ι → κ → E) (q : E →+ T) (hq : Continuous q)

omit [Fintype ι] in
theorem frozen_clock (i : ι) (p : SelectorState) (t : ℝ≥0) :
    selectorClock 0 a ha w i t p = (w i * ⟨a i p.1, ha i p.1⟩) * t := by
  apply NNReal.eq
  change
    (w i : ℝ) * (∫ r in 0..(t : ℝ), a i (selectorFlow 0 r.toNNReal p).1) =
      (w i : ℝ) * a i p.1 * (t : ℝ)
  simp only [selectorFlow_position, mul_zero, Real.sqrt_zero, zero_mul, AddCircle.coe_zero,
    add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

omit [Fintype ι] in
/-- The lifted displacement path for a single cell with fixed drift and noise vectors. -/
def cellPath (i : ι) (b : BlockNoise ι κ) : HalfLinePath E :=
  ⟨⟨fun t => (t : ℝ) • J i + ∑ j, (b (i, j)).1 t • σ i j,
      (NNReal.continuous_coe.smul continuous_const).add
        (continuous_finsetSum _ fun j _ => (b (i, j)).1.continuous.smul continuous_const)⟩,
    by
    change ((0 : ℝ≥0) : ℝ) • J i + ∑ j, (b (i, j)).1 0 • σ i j = 0
    simp [fun j => (b (i, j)).2]⟩

omit [Fintype ι] in
theorem cellPath_continuous (i : ι) : Continuous (cellPath J σ i) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  refine ((NNReal.continuous_coe.comp continuous_snd).smul continuous_const).add ?_
  apply continuous_finsetSum
  intro j _
  exact
    (continuous_eval.comp
          ((continuous_subtype_val.comp
                ((continuous_apply (i, j)).comp continuous_fst)).prodMk
            continuous_snd)).smul
      continuous_const

theorem frozen_pure_displacement (i : ι) (p : SelectorState) (b : BlockNoise ι κ)
    (h : ∀ j, j ≠ i → a j p.1 = 0) (t : ℝ≥0) :
    clockedDisplacement (selectorClock 0 a ha w) J σ t (p, b) =
      (cellPath J σ i b).1 (w i * ⟨a i p.1, ha i p.1⟩ * t) := by
  classical
  unfold clockedDisplacement
  rw [Finset.sum_eq_single i]
  · simp only [frozen_clock]; rfl
  · intro j _ hj
    have z : selectorClock 0 a ha w j t p = 0 := by
      rw [frozen_clock]
      apply NNReal.eq
      change (w j : ℝ) * a j p.1 * (t : ℝ) = 0
      rw [h j hj, mul_zero, zero_mul]
    change
      ((selectorClock 0 a ha w j t p) : ℝ) • J j +
          ∑ k, (b (j, k)).1 (selectorClock 0 a ha w j t p) • σ j k =
        0
    rw [z]
    simp [fun k => (b (j, k)).2]
  · simp

/-- Pulls the cell density back to positions equipped with a displacement path. -/
def cellDensity (d : T →ᵇ ℝ) : T × HalfLinePath E →ᵇ ℝ :=
  d.compContinuous ⟨Prod.fst, continuous_fst⟩

/-- Inverts the physical clock along the path confined to one cell. -/
def cellTime (d : T →ᵇ ℝ) {lo : ℝ} (hl : 0 < lo) (hd : ∀ y, lo ≤ d y) (i : ι) (t : ℝ≥0)
    (y : T) (b : BlockNoise ι κ) : ℝ≥0 :=
  inverseTime (halfLinePhysicalFlow q hq) (cellDensity d) hl (fun z => hd z.1) t
    (y, cellPath J σ i b)

/-- The sum of cell densities weighted by the mixture weights and selector rates. -/
def blendValue (d : ι → T →ᵇ ℝ) (x : Sample ι κ T) : ℝ :=
  ∑ i, (w i : ℝ) * a i x.2.1.1 * d i x.1

omit [Fintype κ] [AddCommGroup T] [IsTopologicalAddGroup T] in
theorem blend_pure (d : ι → T →ᵇ ℝ) (x : Sample ι κ T) (i : ι)
    (h : ∀ j, j ≠ i → a j x.2.1.1 = 0) :
    blendValue a w d x = (w i : ℝ) * a i x.2.1.1 * d i x.1 := by
  classical
  unfold blendValue
  exact
    Finset.sum_eq_single i (fun j _ hj => by simp [h j hj])
      (fun hn => (hn (Finset.mem_univ i)).elim)

/-- At every lag and for each retained Brownian realization, the physical
increment on a pure patch is literally the original single-block increment. -/
theorem frozen_pure_physical (d : ι → T →ᵇ ℝ) (ρ : Sample ι κ T →ᵇ ℝ) {lo l : ℝ} (hl : 0 < lo)
    (hd : ∀ i y, lo ≤ d i y) (hp : 0 < l) (hb : ∀ x, l ≤ ρ x)
    (hr : ∀ x, ρ x = blendValue a w d x) (i : ι) (x : Sample ι κ T)
    (h : ∀ j, j ≠ i → a j x.2.1.1 = 0) (u : ℝ≥0) :
    clockedDisplacement (selectorClock 0 a ha w) J σ
        (inverseTime (selectorOperationalFlow 0 a ha w J σ q hq) ρ hp hb u x) x.2 =
      (cellPath J σ i x.2.2).1 (cellTime J σ q hq (d i) hl (hd i) i u x.1 x.2.2) := by
  let c : ℝ≥0 := w i * ⟨a i x.2.1.1, ha i x.2.1.1⟩
  let φ := selectorOperationalFlow 0 a ha w J σ q hq
  let ψ := halfLinePhysicalFlow q hq
  have he (t : ℝ≥0) :
    ρ (φ t x) = (c : ℝ) * cellDensity (d i) (ψ (c * t) (x.1, cellPath J σ i x.2.2)) := by
    have hy : (φ t x).2.1.1 = x.2.1.1 := by
      change (selectorFlow 0 t x.2.1).1 = _
      simp
    rw [hr, blend_pure _ _ _ _ i (by rw [hy]; exact h), hy]
    have e : (φ t x).1 = x.1 + q ((cellPath J σ i x.2.2).1 (c * t)) :=
      congrArg (fun v => x.1 + q v) (frozen_pure_displacement a ha w J σ i x.2.1 x.2.2 h t)
    rw [e]
    rfl
  have et :=
    scaled_inverseTime φ ψ ρ (cellDensity (d i)) hp hb hl (fun z => hd i z.1) c x
      (x.1, cellPath J σ i x.2.2) he u
  exact
    (frozen_pure_displacement a ha w J σ i x.2.1 x.2.2 h _).trans
      (congrArg (cellPath J σ i x.2.2).1 et)

end C201.AppendixB.Selector
