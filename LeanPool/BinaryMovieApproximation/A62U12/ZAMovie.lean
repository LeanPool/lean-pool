/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZWindow
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The history used here carries the full right-continuous movie, stored as a
function of real time, and its physical next-entrance time. No grid or bound on
the number of entrances is imposed. -/

@[expose] public section
noncomputable section
namespace A62U12.Window
open MeasureTheory Set
open scoped ENNReal NNReal
variable {J : Type*} [MeasurableSpace J]

/-- State of a window reconstruction: end time, current mark, and Boolean trace. -/
abbrev Tape (J : Type*) := ℝ × J × (ℝ → Bool)
/-- A discrete mark paired with its nonnegative duration. -/
abbrev Marked (J : Type*) := J × ℝ≥0
/-- Allowed fractional position within an interval, including both endpoints. -/
abbrev Fraction := Set.Icc (0 : ℝ) 1

/-- Initialize the tape with the mark’s color and the unelapsed fraction of its duration. -/
def origin (color : J → Bool) (r : Marked J × Fraction) : Tape J :=
  ((1-(r.2:ℝ))*(r.1.2:ℝ), r.1.1, fun _ => color r.1.1)

/-- Append the next marked interval and switch color at the previous end time. -/
def advance (color : J → Bool) (a : Tape J × Marked J) : Tape J :=
  (a.1.1 + (a.2.2:ℝ), a.2.1, fun t => if a.1.1 ≤ t then color a.2.1 else a.1.2.2 t)

theorem origin_meas (color : J → Bool) (hc : Measurable color) : Measurable (origin color) := by
  unfold origin
  fun_prop

theorem advance_meas (color : J → Bool) (hc : Measurable color) : Measurable (advance color) := by
  unfold advance
  refine Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop) ?_)
  refine Measurable.of_eval (fun t => ?_)
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (by fun_prop) (by fun_prop)

/-- Restrict the tape’s Boolean trace to the closed observation window. -/
def clip (W : ℝ) (h : Tape J) (t : Set.Icc 0 W) : Bool := h.2.2 t

theorem clip_meas (W : ℝ) : Measurable (@clip J W) := by
  unfold clip
  exact Measurable.of_eval (fun t => (measurable_snd.comp measurable_snd).eval)

omit [MeasurableSpace J] in
/-- The actual update leaves every time strictly before this entrance unchanged,
and assigns the new color at the crossing itself. -/
theorem advance_reads (color : J → Bool) (h : Tape J) (z : Marked J) (t : ℝ) :
    (advance color (h,z)).2.2 t = if h.1 ≤ t then color z.1 else h.2.2 t := rfl

/-- Supremum of capped probabilities that the completed movie lies in E.
For a nonexplosive normalized model this is the physical movie event law.
The primitive mark/time measure ν uses joint words, never a separately
unweighted origin mark; ξ is the independent uniform interior fraction in
the physical specialization. -/
def movieEvent (ν : Measure (Marked J)) (ξ : Measure Fraction) (μ : Measure (Marked J))
    (color : J → Bool) (p : Marked J → ℝ≥0∞) (f : Tape J × Marked J → ℝ≥0∞)
    (W : ℝ) (E : Set (Set.Icc 0 W → Bool)) : ℝ≥0∞ :=
  ⨆ n, initial (ν.prod ξ) (fun r => (r.1.2 : ℝ≥0∞)) (fun r => p r.1) (origin color)
    (value μ f (advance color) Prod.fst W ((clip W ⁻¹' E).indicator 1) n)

/-- Eventwise TV inequality on the entire closed interval at physical times.
Both sides are defined independently by their actual positive density rows.
No overlap probability or TV bound on a movie is an input. -/
theorem movieEvent_transfer (ν : Measure (Marked J))
    (ξ : Measure Fraction) [IsProbabilityMeasure ξ] (μ : Measure (Marked J)) [SFinite μ]
    (color : J → Bool) (hc : Measurable color)
    (p q b₀ : Marked J → ℝ≥0∞) (hp : Measurable p) (hq : Measurable q) (hb₀ : Measurable b₀)
    (f g b : Tape J × Marked J → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (W : ℝ) (E : Set (Set.Icc 0 W → Bool)) (hE : MeasurableSet E) (e M : ℝ≥0∞)
    (hpq : ∀ z, p z ≤ q z + b₀ z) (hqp : ∀ z, q z ≤ p z + b₀ z)
    (hfg : ∀ x, f x ≤ g x + b x) (hgf : ∀ x, g x ≤ f x + b x)
    (hg1 : ∀ h, ∫⁻ z, g (h, z) ∂μ ≤ 1)
    (hb : ∀ h : Tape J, h.1 ≤ W → ∫⁻ z, b (h,z) ∂μ ≤ e)
    (hcount : ∀ n, initial (ν.prod ξ) (fun r => (r.1.2 : ℝ≥0∞)) (fun r => p r.1)
      (origin color) (count μ f (advance color) Prod.fst W n) ≤ M) :
    let B := (∫⁻ z, (z.2 : ℝ≥0∞) * b₀ z ∂ν) + e*M
    movieEvent ν ξ μ color p f W E ≤ movieEvent ν ξ μ color q g W E + B ∧
    movieEvent ν ξ μ color q g W E ≤ movieEvent ν ξ μ color p f W E + B := by
  let s : Set (Tape J) := clip W ⁻¹' E
  have hs : MeasurableSet s := (clip_meas W) hE
  have h1 (x : Tape J) : s.indicator (1 : Tape J → ℝ≥0∞) x ≤ 1 := by
    by_cases h : x ∈ s <;> simp [h]
  have hh := physical_window (ν.prod ξ) μ (fun r => (r.1.2 : ℝ≥0∞))
    (fun r => p r.1) (fun r => q r.1) (fun r => b₀ r.1) (origin color)
    f g b (advance color) Prod.fst W (s.indicator 1) e M
    (by fun_prop) (hp.comp measurable_fst) (hq.comp measurable_fst) (origin_meas color hc)
    hf hg (advance_meas color hc) measurable_fst (measurable_const.indicator hs) h1 hg1
    (fun r => hpq _) (fun r => hqp _) hfg hgf hb hcount
  have hfrac := fraction_error ν ξ (fun z : Marked J => (z.2:ℝ≥0∞)) b₀ (by fun_prop) hb₀
  simpa only [movieEvent, hfrac] using hh

end A62U12.Window
