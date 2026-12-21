/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZEStoppedLaw
public import LeanPool.BinaryMovieApproximation.A62U12.ZDRefreshRows

/-! Joined whole-movie comparison with the actual Bernoulli refresh law. -/

@[expose] public section
noncomputable section
namespace A62U12.Window
open MeasureTheory Set
open scoped ENNReal NNReal
variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Draw the next marked interval using the kernel row of the tape’s current mark. -/
def regDraw (K : J → J → ℝ≥0∞) (f : Marked J → ℝ≥0∞) (a : Tape J × Marked J) : ℝ≥0∞ :=
  draw (K a.1.2.1) f a.2

omit [Fintype J] in
theorem regDraw_meas [Countable J] (K : J → J → ℝ≥0∞) (f : Marked J → ℝ≥0∞) (hf : Measurable f) :
    Measurable (regDraw K f) := by
  have hk : Measurable (fun p : J × J => K p.1 p.2) := measurable_of_countable _
  exact (hk.comp (show Measurable (fun a : Tape J × Marked J => (a.1.2.1,a.2.1)) by fun_prop)).mul
    (hf.comp measurable_snd)

/-- Draw the next marked interval using the mixture of its current row and the refresh law. -/
def regFresh (s d : ℝ≥0∞) (K : J → J → ℝ≥0∞) (R : J → ℝ≥0∞) (g : Marked J → ℝ≥0∞)
    (a : Tape J × Marked J) : ℝ≥0∞ := refreshed s d (K a.1.2.1) R g a.2

omit [Fintype J] in
theorem regFresh_meas [Countable J] (s d : ℝ≥0∞) (K : J → J → ℝ≥0∞) (R : J → ℝ≥0∞)
    (g : Marked J → ℝ≥0∞) (hg : Measurable g) : Measurable (regFresh s d K R g) :=
  (measurable_const.mul (regDraw_meas K g hg)).add
    (measurable_const.mul (regDraw_meas (fun _ => R) g hg))

theorem refreshed_integral (τ : Measure ℝ≥0) [SFinite τ] (s d : ℝ≥0∞) (K R : J → ℝ≥0∞)
    (hK : ∑ j, K j = 1) (hR : ∑ j, R j = 1) (hpart : s + d = 1)
    (g : Marked J → ℝ≥0∞) (hg : Measurable g) (hg1 : ∀ j, ∫⁻ t, g (j, t) ∂τ ≤ 1) :
    (∫⁻ z, refreshed s d K R g z ∂(Measure.count.prod τ)) ≤ 1 := by
  unfold refreshed
  rw [lintegral_add_left (f:=fun z => s*draw K g z) (measurable_const.mul (draw_meas K g hg)) _,
    lintegral_const_mul s (draw_meas K g hg),lintegral_const_mul d (draw_meas R g hg)]
  simpa only [mul_one,hpart] using add_le_add (mul_le_mul_right (draw_le τ K hK g hg 1 hg1) s)
    (mul_le_mul_right (draw_le τ R hR g hg 1 hg1) d)

/-- There exist two countably additive stopped movie measures, individually
identified with the actual ideal and refreshed emission constructions on every
measurable event. Their event difference in BOTH directions is bounded by the
length-weighted initial error plus the reached-entrance bound; no arbitrary
coupling or already-established movie discrepancy is a hypothesis. -/
theorem register_movie_measures (ν : Measure (Marked J))
    (ξ : Measure Fraction) [IsProbabilityMeasure ξ] (τ : Measure ℝ≥0) [SFinite τ]
    (color : J → Bool) (hc : Measurable color)
    (p q b₀ f g b : Marked J → ℝ≥0∞) (hp : Measurable p) (hq : Measurable q) (hb₀ : Measurable b₀)
    (hf : Measurable f) (hg : Measurable g) (hb : Measurable b)
    (hpq : ∀ z, p z ≤ q z + b₀ z) (hqp : ∀ z, q z ≤ p z + b₀ z)
    (hfg : ∀ z, f z ≤ g z + b z) (hgf : ∀ z, g z ≤ f z + b z)
    (hf1 : ∀ j, ∫⁻ t, f (j, t) ∂τ ≤ 1) (hg1 : ∀ j, ∫⁻ t, g (j, t) ∂τ ≤ 1)
    (K : J → J → ℝ≥0∞) (R : J → ℝ≥0∞) (hK : ∀ j, ∑ k, K j k = 1)
    (hR : ∑ k, R k = 1) (s d ε M : ℝ≥0∞) (hpart : s + d = 1)
    (he : ∀ j, ∫⁻ t, b (j, t) ∂τ ≤ ε) (W : ℝ)
    (hcount : ∀ n, initial (ν.prod ξ) (fun r => (r.1.2 : ℝ≥0∞)) (fun r => p r.1)
      (origin color) (count (Measure.count.prod τ) (regDraw K f) (advance color) Prod.fst W n) ≤
        M) :
    let η := (∫⁻ z, (z.2 : ℝ≥0∞)*b₀ z ∂ν) + (s*ε + d*(1+1))*M
    ∃ P Q : Measure (Set.Icc 0 W → Bool), ∀ E, MeasurableSet E →
      P E = movieEvent ν ξ (Measure.count.prod τ) color p (regDraw K f) W E ∧
      Q E = movieEvent ν ξ (Measure.count.prod τ) color q (regFresh s d K R g) W E ∧
      P E ≤ Q E + η ∧ Q E ≤ P E + η := by
  have hfm := regDraw_meas K f hf
  have hgm := regFresh_meas s d K R g hg
  obtain ⟨P,hP⟩ := exists_movieMeasure ν ξ (Measure.count.prod τ) color hc p hp (regDraw K f) hfm W
  obtain ⟨Q,hQ⟩ := exists_movieMeasure ν ξ (Measure.count.prod τ) color hc q hq (regFresh s d K R
    g) hgm W
  refine ⟨P,Q,?_⟩; intro E hE; refine ⟨hP E hE,hQ E hE,?_⟩
  rw [hP E hE,hQ E hE]
  let bc := fun a : Tape J × Marked J => refreshError s d (K a.1.2.1) R f g b a.2
  exact movieEvent_transfer ν ξ (Measure.count.prod τ) color hc p q b₀ hp hq hb₀
    (regDraw K f) (regFresh s d K R g) bc hfm hgm W E hE (s*ε+d*(1+1)) M hpq hqp
    (fun a => (refresh_dominates s d hpart (K a.1.2.1) R f g b hfg hgf a.2).1)
    (fun a => (refresh_dominates s d hpart (K a.1.2.1) R f g b hfg hgf a.2).2)
    (fun h => refreshed_integral τ s d (K h.2.1) R (hK _) hR hpart g hg hg1)
    (fun h _ => refresh_error_integral τ s d (K h.2.1) R (hK _) hR f g b hf hg hb ε hf1 hg1 he)
    hcount

end A62U12.Window
