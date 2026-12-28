/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AgcBeamEvolution.Evolution
import Mathlib.Algebra.Order.Field.Rat

/-!
# Attainment: when evolved states hit their targets

Candidate only. Claims only what Lean proves.

Attainment is characterised exactly, not estimated.
Evolved dilution equals a declared target `r` if and
only if one explicit linear equation in the initial
areas, the increments, and the step count holds; half
dilution is the equal-areas case. Attainment can also
be forced: for any prescribed positive step count and
any target other than `1`, an explicit source increment
is exhibited that attains the target dilution exactly
at that step, and likewise an explicit flux increment
attains any prescribed injected flux and any prescribed
injection margin. Attainment is not unique: scaling a
whole history by `2` attains the same dilution at
every step and has different evolved source area wherever
the original evolved source area is nonzero. Under
strict cross drift a dilution value is attained at
most once, because dilution moves strictly; under zero
cross drift an attained value persists at every step.
-/

namespace LeanPool.AgcBeamEvolution

public section

/-- State-level attainment equation: dilution equals
`r` exactly when `(1 - r) * src = r * beam`, at nonzero
total area. This linear equation is the whole content
of dilution attainment. -/
theorem dilution_eq_iff {s : BeamState} {r : Rat}
    (harea : totalArea s ≠ 0) :
    dilution s = r ↔ (1 - r) * s.src = r * s.beam := by
  unfold dilution totalArea at *
  constructor <;> intro h <;> grind

theorem dilution_eq_iff' {s : BeamState} {r : Rat}
    (harea : totalArea s ≠ 0) :
    dilution s = r ↔ s.src = r * totalArea s := by
  unfold dilution at *
  constructor <;> intro h <;> grind

/-- Main declaration: evolved dilution attainment
characterised exactly. After `t` steps dilution equals
the declared target `r` if and only if
`(1 - r) * (src + t * srcStep) = r * (beam + t *
beamStep)`, one linear equation in the initial state,
the increments, and the step count. No other evolved
state attains `r`, and every state satisfying the
equation does. -/
theorem dilution_attainment_iff {p : BeamParams}
    {s : BeamState} {r : Rat} {t : Nat}
    (harea : totalArea (evolve p s t) ≠ 0) :
    dilution (evolve p s t) = r ↔
      (1 - r) * (s.src + (t : Rat) * p.srcStep)
        = r * (s.beam + (t : Rat) * p.beamStep) := by
  rw [dilution_eq_iff harea, evolve_src, evolve_beam]

/-- Attainment persists under zero cross drift: a
target attained initially is attained at every step,
because dilution is exactly constant. -/
theorem attainment_persists_of_cross_zero
    {p : BeamParams} {s : BeamState} {r : Rat}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam)
    (hu : 0 ≤ p.srcStep) (hv : 0 ≤ p.beamStep)
    (hcross : crossDrift p s = 0)
    (h0 : dilution s = r) (t : Nat) :
    dilution (evolve p s t) = r := by
  rw [dilution_evolve_eq_of_cross_zero
    hsrc hbeam hu hv hcross t, h0]

/-- Under strict cross drift a dilution value is
attained at most once: two distinct step counts cannot
both attain the same target, in either direction of
travel. -/
theorem attainment_at_most_once {p : BeamParams}
    {s : BeamState} {r : Rat}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam)
    (hu : 0 ≤ p.srcStep) (hv : 0 ≤ p.beamStep)
    (hcross : crossDrift p s ≠ 0)
    {t t' : Nat} (htt : t < t')
    (h1 : dilution (evolve p s t) = r)
    (h2 : dilution (evolve p s t') = r) : False := by
  have firstArea := evolve_totalArea_pos hsrc hbeam hu hv t
  have secondArea := evolve_totalArea_pos hsrc hbeam hu hv t'
  have difference := dilution_evolve_sub firstArea.ne' secondArea.ne'
  rw [h1, h2, sub_self] at difference
  have delta : 0 < (t' : Rat) - t := sub_pos.mpr (by exact_mod_cast htt)
  have numerator := mul_ne_zero hcross delta.ne'
  have denominator := Rat.mul_pos secondArea firstArea
  exact div_ne_zero numerator denominator.ne' difference.symm

/-! ## Driven attainment by explicit construction -/

/-- Main declaration: driven dilution attainment by
explicit construction. For any prescribed positive
step count `t`, any target `r ≠ 1`, and nonzero
evolved beam area, the exhibited source increment
`u = (r * (beam + t * beamStep) / (1 - r) - src) / t`
drives the evolved dilution to exactly `r` at step
`t`. The construction is a formula, not a search. -/
theorem driven_dilution_attainment {p : BeamParams}
    {s : BeamState} {r : Rat} {t : Nat}
    (ht : (t : Rat) ≠ 0) (hr : r ≠ 1)
    (hbeam : s.beam + (t : Rat) * p.beamStep ≠ 0) :
    ∃ u : Rat,
      u = (r * (s.beam + (t : Rat) * p.beamStep)
            / (1 - r) - s.src) / (t : Rat)
      ∧ dilution (evolve (withSrcStep p u) s t) = r := by
  let increment := (r * (s.beam + (t : Rat) * p.beamStep) / (1 - r) - s.src) / (t : Rat)
  let final := evolve (withSrcStep p increment) s t
  refine ⟨increment, rfl, ?_⟩
  have source : final.src = r * (s.beam + (t : Rat) * p.beamStep) / (1 - r) := by
    dsimp only [final]
    rw [evolve_src]
    simp only [withSrcStep, increment]
    grind
  have beam : final.beam = s.beam + (t : Rat) * p.beamStep := evolve_beam _ _ _
  have area : totalArea final ≠ 0 := by
    unfold totalArea
    rw [source, beam]
    grind
  change dilution final = r
  rw [dilution_eq_iff area, source, beam]
  grind

/-- The driven source increment is unique: any two
source increments attaining the same target at the
same positive step count, with the target other than
`1`, are equal. Forcing attainment determines the
increment exactly. -/
theorem driven_srcStep_unique {p : BeamParams}
    {s : BeamState} {r u u' : Rat} {t : Nat}
    (ht : (t : Rat) ≠ 0) (hr : r ≠ 1)
    (harea : totalArea (evolve (withSrcStep p u) s t) ≠ 0)
    (harea' :
      totalArea (evolve (withSrcStep p u') s t) ≠ 0)
    (h1 : dilution (evolve (withSrcStep p u) s t) = r)
    (h2 : dilution (evolve (withSrcStep p u') s t) = r) :
    u = u' := by
  have first := (dilution_attainment_iff harea).mp h1
  have second := (dilution_attainment_iff harea').mp h2
  simp only [withSrcStep] at first second
  grind

/-- Driven attainment through the beam instead: for
any prescribed positive step count and any nonzero
target, an explicit beam increment attains the target
dilution. Instrument change and source growth are
interchangeable handles on attainment, with different
formulas. -/
theorem driven_beam_attainment {p : BeamParams}
    {s : BeamState} {r : Rat} {t : Nat}
    (ht : (t : Rat) ≠ 0) (hr : r ≠ 0)
    (hsrc : s.src + (t : Rat) * p.srcStep ≠ 0) :
    ∃ v : Rat,
      v = ((1 - r) * (s.src + (t : Rat) * p.srcStep) / r
            - s.beam) / (t : Rat)
      ∧ dilution (evolve (withBeamStep p v) s t) = r := by
  let increment := ((1 - r) * (s.src + (t : Rat) * p.srcStep) / r - s.beam) / (t : Rat)
  let final := evolve (withBeamStep p increment) s t
  refine ⟨increment, rfl, ?_⟩
  have source : final.src = s.src + (t : Rat) * p.srcStep := evolve_src _ _ _
  have beam : final.beam = (1 - r) * (s.src + (t : Rat) * p.srcStep) / r := by
    dsimp only [final]
    rw [evolve_beam]
    simp only [withBeamStep, increment]
    grind
  have area : totalArea final ≠ 0 := by
    unfold totalArea
    rw [source, beam]
    grind
  change dilution final = r
  rw [dilution_eq_iff area, source, beam]
  grind

/-- Main declaration: half-dilution attainment. The
evolved dilution is exactly `1 / 2` if and only if
the evolved source and beam areas are equal, and an
explicit source increment forces half dilution after
any prescribed positive number of steps at nonzero
evolved beam area. -/
theorem half_dilution_attainment {p : BeamParams}
    {s : BeamState} {t : Nat}
    (harea : totalArea (evolve p s t) ≠ 0) :
    (dilution (evolve p s t) = 1 / 2 ↔
      s.src + (t : Rat) * p.srcStep
        = s.beam + (t : Rat) * p.beamStep)
    ∧ ((t : Rat) ≠ 0 →
        s.beam + (t : Rat) * p.beamStep ≠ 0 →
        ∃ u : Rat,
          dilution (evolve (withSrcStep p u) s t)
            = 1 / 2) := by
  constructor
  · rw [dilution_attainment_iff harea]
    constructor <;> intro h <;> grind
  · intro ht hbeam
    obtain ⟨u, -, hu⟩ := driven_dilution_attainment
      ht (by grind : (1 / 2 : Rat) ≠ 1) hbeam
    exact ⟨u, hu⟩

theorem third_dilution_attainment_iff {p : BeamParams}
    {s : BeamState} {t : Nat}
    (harea : totalArea (evolve p s t) ≠ 0) :
    dilution (evolve p s t) = 1 / 3 ↔
      2 * (s.src + (t : Rat) * p.srcStep)
        = s.beam + (t : Rat) * p.beamStep := by
  rw [dilution_attainment_iff harea]
  constructor <;> intro h <;> grind

theorem two_thirds_dilution_attainment_iff
    {p : BeamParams} {s : BeamState} {t : Nat}
    (harea : totalArea (evolve p s t) ≠ 0) :
    dilution (evolve p s t) = 2 / 3 ↔
      s.src + (t : Rat) * p.srcStep
        = 2 * (s.beam + (t : Rat) * p.beamStep) := by
  rw [dilution_attainment_iff harea]
  constructor <;> intro h <;> grind

/-! ## Non-unique attainment histories -/

/-- Main declaration: attainment is not unique. The
doubled history, scaled state under scaled parameters,
attains exactly the same dilution at every step as the
original history, while its evolved source area is
twice as large and genuinely different whenever the
evolved source area is nonzero. A dilution value, even
a whole dilution history, does not determine the
areas that produced it. -/
theorem attainment_nonunique {p : BeamParams}
    {s : BeamState} (t : Nat)
    (hsrc : (evolve p s t).src ≠ 0) :
    dilution (evolve (scaleParams 2 p) (scaleState 2 s) t)
        = dilution (evolve p s t)
      ∧ (evolve (scaleParams 2 p) (scaleState 2 s) t).src
          = 2 * (evolve p s t).src
      ∧ (evolve (scaleParams 2 p) (scaleState 2 s) t).src
          ≠ (evolve p s t).src := by
  refine ⟨dilution_evolve_scale (by grind) p t, ?_, ?_⟩
  · rw [evolve_scale]
    unfold scaleState
    grind
  · rw [evolve_scale]
    unfold scaleState
    grind

/-- Flux-blindness of dilution attainment: two
histories differing only in flux increment attain the
same dilution at every step. Dilution attainment
constrains areas and area increments only. -/
theorem dilution_attainment_flux_blind {p : BeamParams}
    {s : BeamState} (g : Rat) (t : Nat) :
    dilution (evolve (withFluxStep p g) s t)
      = dilution (evolve p s t) := by
  unfold dilution totalArea
  rw [evolve_src, evolve_src, evolve_beam, evolve_beam]
  rfl

/-! ## Flux and margin attainment -/

theorem flux_attainment_iff {p : BeamParams}
    {s : BeamState} {target : Rat} {t : Nat} :
    (evolve p s t).flux = target ↔
      s.flux + (t : Rat) * p.fluxStep = target := by
  rw [evolve_flux]

theorem margin_attainment_iff {c : Rat} {p : BeamParams}
    {s : BeamState} {target : Rat} {t : Nat} :
    margin c (evolve p s t) = target ↔
      margin c s
        + (t : Rat)
          * (p.fluxStep - c * (p.srcStep + p.beamStep))
        = target := by
  rw [evolve_margin]

/-- Main declaration: driven flux and margin
attainment by explicit construction. After any
prescribed positive number of steps, the exhibited
flux increment attains any prescribed injected flux
exactly, and another exhibited flux increment attains
any prescribed injection margin at any declared
threshold coefficient exactly. Deeper injection is a
complete handle on flux-side attainment, independent
of the area history. -/
theorem driven_flux_attainment {p : BeamParams}
    {s : BeamState} {target : Rat} {t : Nat}
    (ht : (t : Rat) ≠ 0) :
    (∃ g : Rat,
      g = (target - s.flux) / (t : Rat)
      ∧ (evolve (withFluxStep p g) s t).flux = target)
    ∧ ∀ c mtarget : Rat, ∃ g : Rat,
        g = (mtarget - margin c s) / (t : Rat)
          + c * (p.srcStep + p.beamStep)
        ∧ margin c (evolve (withFluxStep p g) s t)
            = mtarget := by
  constructor
  · refine ⟨(target - s.flux) / (t : Rat), rfl, ?_⟩
    rw [evolve_flux]
    change s.flux + (t : Rat)
        * ((target - s.flux) / (t : Rat)) = target
    grind
  · intro c mtarget
    refine ⟨(mtarget - margin c s) / (t : Rat)
      + c * (p.srcStep + p.beamStep), rfl, ?_⟩
    rw [evolve_margin]
    change margin c s + (t : Rat)
        * (((mtarget - margin c s) / (t : Rat)
            + c * (p.srcStep + p.beamStep))
          - c * (p.srcStep + p.beamStep)) = mtarget
    grind

/-- Driven total-area attainment: an explicit source
increment attains any prescribed total area after any
prescribed positive number of steps. -/
theorem driven_area_attainment {p : BeamParams}
    {s : BeamState} {target : Rat} {t : Nat}
    (ht : (t : Rat) ≠ 0) :
    ∃ u : Rat,
      totalArea (evolve (withSrcStep p u) s t)
        = target := by
  refine ⟨(target - totalArea s) / (t : Rat)
    - p.beamStep, ?_⟩
  rw [evolve_totalArea]
  change totalArea s + (t : Rat)
      * (((target - totalArea s) / (t : Rat)
          - p.beamStep) + p.beamStep) = target
  grind

end

end LeanPool.AgcBeamEvolution
