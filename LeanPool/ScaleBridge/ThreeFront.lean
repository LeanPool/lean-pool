/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.ScaleBridge.Impedance

/-!
# Scale bridge — the three-front solve

Candidate only. Claims only what is proved below.
Lean core only (`Rat`), no Mathlib.

Declared model: front `i` has physical boundary width `W_i`
and observed dimensionless load `y_i`, related by
`y_i = a * W_i + b`, where `a` is the scale (load per unit
physical width, absorbing the carrier wavelength) and `b` is
a width-independent load offset (`sigma` in the gate record).
The observed load is read off bounces as
`y = R_sharp / R_eff - 1`, proved below to recover the model
load exactly.

Proved: two fronts of distinct widths determine `a` and `b`
uniquely, with explicit formulas; a third front is then a
prediction, not a fit — it is consistent exactly when a
stated determinant condition holds, and when it fails no
`(a, b)` fits all three fronts. Degenerate designs are
characterized just as sharply: equal widths are either
inconsistent or underdetermined with explicit distinct
solutions, and one front alone never identifies the scale.
Rescaling the width unit rescales `a` inversely and leaves
every prediction unchanged, so `a` is meaningless without its
width convention. Interpolation between the two solved fronts
stays inside the observed load band; slope sensitivity to
load errors is bounded by twice the error over the width
separation.

Fence: this is identifiability of the declared linear model,
not a measurement. The gate record is explicit that no
measured reflection and no physical widths exist yet, so
nothing here is solved on real data today. The design is the
claim: two fronts solve, the third decides.
-/

namespace LeanPool.ScaleBridge

public section

/-! ## The linear load model -/

/-- Load model: scale `a` times physical width `W`, plus
width-independent offset `b`. -/
@[expose] def loadModel (a b W : Rat) : Rat := a * W + b

/-- Slope recovered from two fronts. -/
@[expose] def slopeOf (W₁ W₂ y₁ y₂ : Rat) : Rat :=
  (y₂ - y₁) / (W₂ - W₁)

/-- Intercept recovered from two fronts. -/
@[expose] def interceptOf (W₁ W₂ y₁ y₂ : Rat) : Rat :=
  y₁ - slopeOf W₁ W₂ y₁ y₂ * W₁

/-- Load predicted at a third width from the first two
fronts. -/
@[expose] def predictedLoad (W₁ W₂ y₁ y₂ W₃ : Rat) : Rat :=
  interceptOf W₁ W₂ y₁ y₂ + slopeOf W₁ W₂ y₁ y₂ * W₃

/-- Observed load read off sharp and effective bounces. -/
@[expose] def observedLoad (rSharpVal rEffVal : Rat) : Rat :=
  rSharpVal / rEffVal - 1


/-- Division bound helper (core has the strict forms only):
`lo * den ≤ num` with positive `den` gives `lo ≤ num / den`. -/
theorem le_div_of_mul_le {lo num den : Rat} (hden : 0 < den)
    (h : lo * den ≤ num) : lo ≤ num / den := by
  by_cases heq : lo * den = num
  · have h1 : lo = num / den := by grind
    grind
  · have hlt : lo < num / den := by
      rw [Rat.lt_div_iff hden]
      grind
    grind

theorem div_le_of_le_mul {hi num den : Rat} (hden : 0 < den)
    (h : num ≤ hi * den) : num / den ≤ hi := by
  by_cases heq : num = hi * den
  · have h1 : num / den = hi := by grind
    grind
  · have hlt : num / den < hi := by
      rw [Rat.div_lt_iff hden]
      grind
    grind

/-! ## Two distinct widths solve uniquely -/

/-- Uniqueness: two fronts of distinct widths admit at most
one `(a, b)`. -/
theorem two_front_unique {a b a' b' W₁ W₂ y₁ y₂ : Rat}
    (hW : W₁ ≠ W₂)
    (h1 : loadModel a b W₁ = y₁) (h2 : loadModel a b W₂ = y₂)
    (h1' : loadModel a' b' W₁ = y₁) (h2' : loadModel a' b' W₂ = y₂) :
    a = a' ∧ b = b' := by
  unfold loadModel at h1 h2 h1' h2'
  constructor <;> grind

/-- Existence: the explicit slope and intercept fit both
fronts whenever the widths are distinct. -/
theorem two_front_solve {W₁ W₂ y₁ y₂ : Rat} (hW : W₁ ≠ W₂) :
    loadModel (slopeOf W₁ W₂ y₁ y₂) (interceptOf W₁ W₂ y₁ y₂) W₁ = y₁
      ∧ loadModel (slopeOf W₁ W₂ y₁ y₂) (interceptOf W₁ W₂ y₁ y₂) W₂
          = y₂ := by
  unfold loadModel interceptOf slopeOf
  constructor <;> grind

/-- The two-front solve, complete: exactly one scale and
offset fit two fronts of distinct widths. -/
theorem two_front_solve_unique {W₁ W₂ y₁ y₂ : Rat} (hW : W₁ ≠ W₂) :
    ∃ a b : Rat,
      loadModel a b W₁ = y₁ ∧ loadModel a b W₂ = y₂
        ∧ ∀ a' b' : Rat,
            loadModel a' b' W₁ = y₁ → loadModel a' b' W₂ = y₂ →
            a' = a ∧ b' = b := by
  refine ⟨slopeOf W₁ W₂ y₁ y₂, interceptOf W₁ W₂ y₁ y₂,
    (two_front_solve hW).1, (two_front_solve hW).2, ?_⟩
  intro a' b' h1' h2'
  exact two_front_unique hW h1' h2'
    (two_front_solve hW).1 (two_front_solve hW).2

/-- Any solution has the recovered slope and intercept:
the formulas are forced, not chosen. -/
theorem slope_forced {a b W₁ W₂ y₁ y₂ : Rat} (hW : W₁ ≠ W₂)
    (h1 : loadModel a b W₁ = y₁) (h2 : loadModel a b W₂ = y₂) :
    a = slopeOf W₁ W₂ y₁ y₂ ∧ b = interceptOf W₁ W₂ y₁ y₂ := by
  have h := two_front_unique hW h1 h2
    (two_front_solve hW).1 (two_front_solve hW).2
  exact h

/-- Swapping the two fronts changes nothing: slope is
symmetric under simultaneous swap of widths and loads. -/
theorem slopeOf_swap {W₁ W₂ y₁ y₂ : Rat} (hW : W₁ ≠ W₂) :
    slopeOf W₂ W₁ y₂ y₁ = slopeOf W₁ W₂ y₁ y₂ := by
  unfold slopeOf
  grind

/-! ## The third front predicts or falsifies -/

/-- Any `(a, b)` fitting the first two fronts predicts the
third load to be `predictedLoad`. There is no freedom left
to fit it. -/
theorem third_front_prediction {a b W₁ W₂ y₁ y₂ W₃ : Rat}
    (hW : W₁ ≠ W₂)
    (h1 : loadModel a b W₁ = y₁) (h2 : loadModel a b W₂ = y₂) :
    loadModel a b W₃ = predictedLoad W₁ W₂ y₁ y₂ W₃ := by
  have h := slope_forced hW h1 h2
  unfold predictedLoad loadModel
  rw [← h.1, ← h.2]
  grind

/-- Consistency of a third front is exactly the determinant
condition `(W₃ - W₁) * (y₂ - y₁) = (W₂ - W₁) * (y₃ - y₁)`:
the three points are collinear in the width-load plane. -/
theorem third_front_consistent_iff {W₁ W₂ W₃ y₁ y₂ y₃ : Rat}
    (hW : W₁ ≠ W₂) :
    (∃ a b : Rat, loadModel a b W₁ = y₁ ∧ loadModel a b W₂ = y₂
        ∧ loadModel a b W₃ = y₃)
      ↔ (W₃ - W₁) * (y₂ - y₁) = (W₂ - W₁) * (y₃ - y₁) := by
  constructor
  · rintro ⟨a, b, h1, h2, h3⟩
    unfold loadModel at h1 h2 h3
    grind
  · intro h
    refine ⟨slopeOf W₁ W₂ y₁ y₂, interceptOf W₁ W₂ y₁ y₂,
      (two_front_solve hW).1, (two_front_solve hW).2, ?_⟩
    unfold loadModel interceptOf slopeOf
    grind

/-- Falsification form: if the determinant condition fails,
no scale and offset fit all three fronts. A mispredicted
third front kills the linear width model as stated; there is
no refit. -/
theorem third_front_falsifies {W₁ W₂ W₃ y₁ y₂ y₃ : Rat}
    (hW : W₁ ≠ W₂)
    (h : (W₃ - W₁) * (y₂ - y₁) ≠ (W₂ - W₁) * (y₃ - y₁)) :
    ¬ ∃ a b : Rat, loadModel a b W₁ = y₁ ∧ loadModel a b W₂ = y₂
        ∧ loadModel a b W₃ = y₃ := by
  intro hex
  exact h ((third_front_consistent_iff hW).mp hex)

/-- Predicted load in interpolation form: a weighted average
of the two observed loads with weights from the widths. -/
theorem predictedLoad_weights {W₁ W₂ y₁ y₂ W₃ : Rat}
    (hW : W₁ ≠ W₂) :
    predictedLoad W₁ W₂ y₁ y₂ W₃
      = ((W₂ - W₃) * y₁ + (W₃ - W₁) * y₂) / (W₂ - W₁) := by
  unfold predictedLoad interceptOf slopeOf
  grind

/-- Interpolation stays in band: a third width between the
two solved widths has predicted load inside any band
containing both observed loads. Extrapolation has no such
guarantee, which is a design constraint on front choice. -/
theorem predictedLoad_mem_band {W₁ W₂ y₁ y₂ W₃ lo hi : Rat}
    (hW : W₁ < W₂) (h3lo : W₁ ≤ W₃) (h3hi : W₃ ≤ W₂)
    (hy1lo : lo ≤ y₁) (hy1hi : y₁ ≤ hi)
    (hy2lo : lo ≤ y₂) (hy2hi : y₂ ≤ hi) :
    lo ≤ predictedLoad W₁ W₂ y₁ y₂ W₃
      ∧ predictedLoad W₁ W₂ y₁ y₂ W₃ ≤ hi := by
  rw [predictedLoad_weights (by grind)]
  have hden : (0 : Rat) < W₂ - W₁ := by grind
  have hw1 : 0 ≤ W₂ - W₃ := by grind
  have hw2 : 0 ≤ W₃ - W₁ := by grind
  constructor
  · apply le_div_of_mul_le hden
    have h1 : (W₂ - W₃) * lo ≤ (W₂ - W₃) * y₁ :=
      Rat.mul_le_mul_of_nonneg_left hy1lo hw1
    have h2 : (W₃ - W₁) * lo ≤ (W₃ - W₁) * y₂ :=
      Rat.mul_le_mul_of_nonneg_left hy2lo hw2
    grind
  · apply div_le_of_le_mul hden
    have h1 : (W₂ - W₃) * y₁ ≤ (W₂ - W₃) * hi :=
      Rat.mul_le_mul_of_nonneg_left hy1hi hw1
    have h2 : (W₃ - W₁) * y₂ ≤ (W₃ - W₁) * hi :=
      Rat.mul_le_mul_of_nonneg_left hy2hi hw2
    grind

/-! ## Degenerate designs: where the scale is not identified -/

/-- Equal widths with different observed loads: no solution.
The model says load is a function of width; equal widths
must give equal loads. -/
theorem equal_widths_inconsistent {W y₁ y₂ : Rat} (hy : y₁ ≠ y₂) :
    ¬ ∃ a b : Rat, loadModel a b W = y₁ ∧ loadModel a b W = y₂ := by
  rintro ⟨a, b, h1, h2⟩
  exact hy (h1.symm.trans h2)

/-- Equal widths with equal loads: underdetermined, with
explicit distinct solutions `(a, b)` and `(a + 1, b - W)`.
Distinct widths are necessary, not a convenience. -/
theorem equal_widths_underdetermined {a b W y : Rat}
    (h : loadModel a b W = y) :
    loadModel (a + 1) (b - W) W = y ∧ a + 1 ≠ a := by
  constructor
  · unfold loadModel at h ⊢
    grind
  · grind

/-- One front never identifies the scale: for every proposed
scale `a'` there is an offset fitting the single front. The
missing scale cannot be read off one boundary, however well
measured. -/
theorem one_front_underdetermined (W y a' : Rat) :
    ∃ b' : Rat, loadModel a' b' W = y :=
  ⟨y - a' * W, by unfold loadModel; grind⟩

/-- Width-unit convention: rescaling widths by `s` rescales
the recovered scale by `1 / s` and leaves loads unchanged.
The number `a` alone, without its width unit, carries no
physical scale; predictions are the invariant content. -/
theorem loadModel_width_rescale {s : Rat} (_hs : s ≠ 0)
    (a b W : Rat) :
    loadModel a b (s * W) = loadModel (s * a) b W := by
  unfold loadModel
  grind

theorem slope_width_rescale {s W₁ W₂ y₁ y₂ : Rat}
    (_hs : s ≠ 0) (hW : W₁ ≠ W₂) :
    slopeOf (s * W₁) (s * W₂) y₁ y₂ = (1 / s) * slopeOf W₁ W₂ y₁ y₂ := by
  unfold slopeOf
  grind

/-! ## Sign, monotonicity, and sensitivity -/

/-- Positive scale means wider fronts carry strictly more
load; nonnegative scale means load is monotone in width. -/
theorem loadModel_strict_mono {a b W₁ W₂ : Rat}
    (ha : 0 < a) (hW : W₁ < W₂) :
    loadModel a b W₁ < loadModel a b W₂ := by
  unfold loadModel
  have := Rat.mul_lt_mul_of_pos_left hW ha
  grind

theorem loadModel_mono {a b W₁ W₂ : Rat}
    (ha : 0 ≤ a) (hW : W₁ ≤ W₂) :
    loadModel a b W₁ ≤ loadModel a b W₂ := by
  unfold loadModel
  have hmul : a * W₁ ≤ a * W₂ :=
    Rat.mul_le_mul_of_nonneg_left hW ha
  grind

/-- Contrapositive readout: wider front, smaller observed
load forces negative scale — a sign test on the model from
two fronts alone. -/
theorem negative_scale_of_decreasing {a b W₁ W₂ y₁ y₂ : Rat}
    (hW : W₁ < W₂) (hy : y₂ < y₁)
    (h1 : loadModel a b W₁ = y₁) (h2 : loadModel a b W₂ = y₂) :
    a < 0 := by
  by_cases ha : 0 ≤ a
  · have hmono := loadModel_mono (b := b) ha (by grind : W₁ ≤ W₂)
    grind
  · grind

/-- Physical sign package: nonnegative scale, offset, and
width give nonnegative load, hence attenuation in `(0, 1]`
through the impedance module. -/
theorem loadModel_nonneg {a b W : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : 0 ≤ W) :
    0 ≤ loadModel a b W := by
  unfold loadModel
  have := Rat.mul_nonneg ha hW
  grind

/-- Slope sensitivity, exact: perturbing the observed loads
by `d₁, d₂` perturbs the recovered scale by
`(d₂ - d₁) / (W₂ - W₁)`. Width separation is the lever arm;
close widths amplify load error without bound as they
approach each other. -/
theorem slope_perturbation {W₁ W₂ y₁ y₂ d₁ d₂ : Rat}
    (_hW : W₁ ≠ W₂) :
    slopeOf W₁ W₂ (y₁ + d₁) (y₂ + d₂) - slopeOf W₁ W₂ y₁ y₂
      = (d₂ - d₁) / (W₂ - W₁) := by
  unfold slopeOf
  grind

/-- Bounded form: load errors within `e` and width
separation at least `d > 0` bound the scale error by
`2 * e / d`, on both sides. -/
theorem slope_error_bound {W₁ W₂ y₁ y₂ d₁ d₂ e d : Rat}
    (hW : W₁ < W₂) (hd : d ≤ W₂ - W₁) (hdpos : 0 < d)
    (he : 0 ≤ e)
    (h1lo : -e ≤ d₁) (h1hi : d₁ ≤ e)
    (h2lo : -e ≤ d₂) (h2hi : d₂ ≤ e) :
    -2 * e / d
        ≤ slopeOf W₁ W₂ (y₁ + d₁) (y₂ + d₂) - slopeOf W₁ W₂ y₁ y₂
      ∧ slopeOf W₁ W₂ (y₁ + d₁) (y₂ + d₂) - slopeOf W₁ W₂ y₁ y₂
          ≤ 2 * e / d := by
  rw [slope_perturbation (by grind)]
  have hsep : (0 : Rat) < W₂ - W₁ := by grind
  have hnum_lo : -2 * e ≤ d₂ - d₁ := by grind
  have hnum_hi : d₂ - d₁ ≤ 2 * e := by grind
  constructor
  · apply le_div_of_mul_le hsep
    have hle : -2 * e / d ≤ 0 :=
      div_le_of_le_mul hdpos (by grind)
    have h1 : (-2 * e / d) * (W₂ - W₁) ≤ (-2 * e / d) * d := by
      have hmul : (-(-2 * e / d)) * d
          ≤ (-(-2 * e / d)) * (W₂ - W₁) :=
        Rat.mul_le_mul_of_nonneg_left hd (by grind)
      grind
    have heq : (-2 * e / d) * d = -2 * e := by grind
    grind
  · apply div_le_of_le_mul hsep
    have h1 : (2 * e / d) * d ≤ (2 * e / d) * (W₂ - W₁) := by
      apply Rat.mul_le_mul_of_nonneg_left hd
      exact le_div_of_mul_le hdpos (by grind)
    have heq : (2 * e / d) * d = 2 * e := by grind
    grind

/-! ## From bounces to loads and back -/

/-- If the effective bounce is the sharp bounce attenuated
by the model load at width `W`, the observed load recovers
the model load exactly. -/
theorem observedLoad_recovers {rSharpVal a b W : Rat}
    (hden : 1 + loadModel a b W ≠ 0)
    (heff : rSharpVal / (1 + loadModel a b W) ≠ 0) :
    observedLoad rSharpVal (rSharpVal / (1 + loadModel a b W))
      = loadModel a b W := by
  unfold observedLoad
  grind

/-- Conversely, an observed load equal to the model load
forces the effective bounce to be the attenuated sharp
bounce. The bounce-level and load-level models are the same
statement. -/
theorem observedLoad_forces_bounce {rSharpVal rEffVal a b W : Rat}
    (heff : rEffVal ≠ 0) (hden : 1 + loadModel a b W ≠ 0)
    (h : observedLoad rSharpVal rEffVal = loadModel a b W) :
    rEffVal = rSharpVal / (1 + loadModel a b W) := by
  unfold observedLoad at h
  grind

/-- Synthetic recovery sanity check, exact: widths `1, 2`
with loads `5/2, 9/2` recover scale `2` and offset `1/2`,
and predict load `13/2` at width `3`. A check of the
formulas, not data. -/
theorem synthetic_recovery :
    slopeOf 1 2 (5 / 2) (9 / 2) = 2
      ∧ interceptOf 1 2 (5 / 2) (9 / 2) = 1 / 2
      ∧ predictedLoad 1 2 (5 / 2) (9 / 2) 3 = 13 / 2 := by
  unfold predictedLoad interceptOf slopeOf
  refine ⟨by grind, by grind, by grind⟩

end

end LeanPool.ScaleBridge
