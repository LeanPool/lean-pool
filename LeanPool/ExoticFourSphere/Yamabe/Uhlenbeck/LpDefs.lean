/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import LeanPool.ExoticFourSphere.Yamabe.Rn.Coordinates

/-!
# Lp bounds without measurability assumptions

`LpBound μ p f C` bounds a possibly non-measurable field by a measurable
majorant of Lp norm ≤ C. Useful for vector bundle sections described via
arbitrary pointwise trivializations: asserting `MemLp` of the raw field
would not work. Avoids repetition of measurability side goals during
estimation; only when integrating do we need measurability.

The wrapper `UniformLpBound l μ p f` for a family asks for a single real constant C
which works eventually.
-/

namespace ExoticFourSphere

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Yamabe.Uhlenbeck.Estimates

variable {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [NormedAddCommGroup F]

/-- Finiteness of the Lp seminorm, including at exponent zero. -/
def MemLpSeminorm (f : X → E) (p : ℝ≥0∞) (μ : Measure X) : Prop :=
  eLpNorm f p μ < ∞

namespace MemLpSeminorm

variable {f : X → E} {μ : Measure X} {p : ℝ≥0∞}

lemma eLpNorm_lt_top (h : MemLpSeminorm f p μ) : eLpNorm f p μ < ∞ := h

lemma aestronglyMeasurable (h : MemLpSeminorm f p μ) : AEStronglyMeasurable f μ :=
  aestronglyMeasurable_of_eLpNorm_lt_top h.eLpNorm_lt_top

lemma toMemLp (h : MemLpSeminorm f p μ) (hp : p ≠ 0) : MemLp f p μ :=
  (memLp_iff_eLpNorm_of_ne_zero hp).2 h.eLpNorm_lt_top

lemma ofMemLp (h : MemLp f p μ) : MemLpSeminorm f p μ := h.eLpNorm_lt_top

lemma toMemLpOfFiniteMeasure [IsFiniteMeasure μ] (h : MemLpSeminorm f p μ) :
    MemLp f p μ := (memLp_iff_eLpNorm_of_isFiniteMeasure).2 h.eLpNorm_lt_top

lemma norm (h : MemLpSeminorm f p μ) : MemLpSeminorm (fun x => ‖f x‖) p μ := by
  change eLpNorm (fun x => ‖f x‖) p μ < ∞
  rw [eLpNorm_norm f h.aestronglyMeasurable]
  exact h.eLpNorm_lt_top

lemma ofReal_lpNorm (h : MemLpSeminorm f p μ) :
    ENNReal.ofReal (lpNorm f p μ) = eLpNorm f p μ := by
  rw [← toReal_eLpNorm, ENNReal.ofReal_toReal h.eLpNorm_lt_top.ne]

end MemLpSeminorm

/-- Bounded in Lp by C (via an a.e. measurable majorant). -/
def LpBound (μ : Measure X) (p : ℝ≥0∞) (f : X → E) (C : ℝ) : Prop :=
  ∃ g : X → ℝ, (∀ᵐ x ∂μ, ‖f x‖ ≤ g x) ∧ MemLpSeminorm g p μ ∧ lpNorm g p μ ≤ C

/-- Eventual uniform Lp bound. -/
def UniformLpBound {ι : Type*} (l : Filter ι) (μ : Measure X) (p : ℝ≥0∞)
    (f : ι → X → E) : Prop :=
  ∃ C, ∀ᶠ i in l, LpBound μ p (f i) C

/-- Ball about zero, punctured iff requested. -/
def region (punc : Bool) (r : ℝ) : Set E4 :=
  {x | ‖x‖ < r ∧ (punc = true → x ≠ 0)}

lemma isOpen_region (punc : Bool) (r : ℝ) : IsOpen (region punc r) := by
  change IsOpen ({x : E4 | ‖x‖ < r} ∩ {x : E4 | punc = true → x ≠ 0})
  refine (isOpen_lt (continuous_norm : Continuous (fun x : E4 => ‖x‖))
    (continuous_const (y := r))).inter ?_
  change IsOpen {x : E4 | punc = true → x ≠ 0}
  cases punc
  · simp
  · simpa using! isOpen_ne_fun continuous_id' (continuous_const (y := (0:E4)))

lemma region_mono {punc : Bool} {r s : ℝ} (h : s ≤ r) : region punc s ⊆ region punc r :=
  fun _ hx => ⟨hx.1.trans_le h, hx.2⟩

instance (punc : Bool) (r : ℝ) : IsFiniteMeasure (volume.restrict (region punc r)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  refine lt_of_le_of_lt (measure_mono (t := Metric.ball 0 r) ?_) measure_ball_lt_top
  intro x h
  simpa [Metric.mem_ball] using h.1

/-- Interior-uniform Lp bounds on a ball (or punctured ball). -/
def InteriorLpBound {ι : Type*} (l : Filter ι) (punc : Bool) (r : ℝ) (p : ℝ≥0∞)
    (f : ι → E4 → E) : Prop :=
  ∀ s : ℝ, 0 < s → s < r → UniformLpBound l (volume.restrict (region punc s)) p f

end Yamabe.Uhlenbeck.Estimates

end

end ExoticFourSphere
