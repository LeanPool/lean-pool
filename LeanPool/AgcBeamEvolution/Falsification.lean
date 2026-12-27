/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AgcBeamEvolution.Attainment

/-!
# Falsification thresholds and the capstone

Candidate only. Claims only what Lean proves.

Thresholds for evolved states are sharp
if-and-only-if statements: evolved dilution at least
or above a declared target exactly on an explicit
linear inequality, with no slack in either direction,
so an evolved observation on the wrong side kills the
stated scenario assumptions rather than a fitted
parameter, because there is no fitted parameter to
adjust. The endpoint attainments are impossible:
evolved dilution at positive areas is never `0`,
never `1`, and never above `1`; a positive peak is
strictly dimmed at every step; under strict cross
drift dilution never returns to an earlier value. A
concrete declared-beam witness is computed exactly:
a source at the FAST beam area proxy under the
Arecibo beam proxy attains half dilution in one
declared beam-shrink step to the FAST proxy. The
capstone collects the evolution, invariant, direction,
attainment, driven construction, threshold, and
impossibility statements with the candidate fence.
-/

namespace LeanPool.AgcBeamEvolution

public section

/-! ## Sharp dilution thresholds for evolved states -/

theorem dilution_ge_iff {s : BeamState} {r : Rat}
    (harea : 0 < totalArea s) :
    r ≤ dilution s ↔ r * s.beam ≤ (1 - r) * s.src := by
  unfold dilution totalArea at *
  constructor
  · intro h
    have h' : r / 1 ≤ s.src / (s.src + s.beam) := by grind
    have hc := cross_le_of_div_le (by grind) harea h'
    grind
  · intro h
    have h' : r / 1 ≤ s.src / (s.src + s.beam) := by
      apply div_le_div_of_cross (by grind) harea
      grind
    grind

theorem dilution_gt_iff {s : BeamState} {r : Rat}
    (harea : 0 < totalArea s) :
    r < dilution s ↔ r * s.beam < (1 - r) * s.src := by
  unfold dilution totalArea at *
  constructor
  · intro h
    have h' : r / 1 < s.src / (s.src + s.beam) := by grind
    have hc := cross_lt_of_div_lt (by grind) harea h'
    grind
  · intro h
    have h' : r / 1 < s.src / (s.src + s.beam) := by
      apply div_lt_div_of_cross_lt (by grind) harea
      grind
    grind

theorem dilution_le_iff {s : BeamState} {r : Rat}
    (harea : 0 < totalArea s) :
    dilution s ≤ r ↔ (1 - r) * s.src ≤ r * s.beam := by
  have h := dilution_gt_iff harea (r := r) (s := s)
  constructor <;> intro hh <;> grind

/-- Main declaration: sharp falsification thresholds
for evolved dilution. After `t` steps, dilution at
least the declared target `r` if and only if
`r * (beam + t * beamStep) ≤ (1 - r) * (src + t *
srcStep)`, and likewise strictly. An evolved dilution
reading below `r` excludes exactly the scenarios on
the wrong side of that line; the line has no slack. -/
theorem dilution_threshold_iff {p : BeamParams}
    {s : BeamState} {r : Rat} {t : Nat}
    (harea : 0 < totalArea (evolve p s t)) :
    (r ≤ dilution (evolve p s t) ↔
      r * (s.beam + (t : Rat) * p.beamStep)
        ≤ (1 - r) * (s.src + (t : Rat) * p.srcStep))
    ∧ (r < dilution (evolve p s t) ↔
      r * (s.beam + (t : Rat) * p.beamStep)
        < (1 - r) * (s.src + (t : Rat) * p.srcStep))
    ∧ (dilution (evolve p s t) ≤ r ↔
      (1 - r) * (s.src + (t : Rat) * p.srcStep)
        ≤ r * (s.beam + (t : Rat) * p.beamStep)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dilution_ge_iff harea, evolve_src, evolve_beam]
  · rw [dilution_gt_iff harea, evolve_src, evolve_beam]
  · rw [dilution_le_iff harea, evolve_src, evolve_beam]

/-! ## Impossible attainments -/

/-- Main declaration: impossible attainments. From a
positive state under nonnegative area increments, at
every step count evolved dilution is strictly between
`0` and `1`, never attains either endpoint, a
positive peak is strictly dimmed and never brightened,
and under strict cross drift dilution never returns
to its initial value after any positive number of
steps. Any claimed evolved reading violating these
kills the stated scenario assumptions. -/
theorem impossible_attainments {p : BeamParams}
    {s : BeamState} {peak : Rat}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam)
    (hu : 0 ≤ p.srcStep) (hv : 0 ≤ p.beamStep)
    (hpeak : 0 < peak) (t : Nat) :
    0 < dilution (evolve p s t)
      ∧ dilution (evolve p s t) < 1
      ∧ dilution (evolve p s t) ≠ 0
      ∧ dilution (evolve p s t) ≠ 1
      ∧ ¬ (1 ≤ dilution (evolve p s t))
      ∧ dilutedPeak peak (evolve p s t) < peak
      ∧ (crossDrift p s ≠ 0 → 0 < t →
          dilution (evolve p s t) ≠ dilution s) := by
  have hpos := dilution_evolve_pos hsrc hbeam hu hv t
  have hlt := dilution_evolve_lt_one hsrc hbeam hu hv t
  refine ⟨hpos, hlt, by grind, by grind, by grind,
    dilutedPeak_lt hpeak (evolve_src_pos hsrc hu t)
      (evolve_beam_pos hbeam hv t), ?_⟩
  intro hcross ht
  by_cases hc : 0 < crossDrift p s
  · have h := dilution_evolve_gt_of_cross_pos
      hsrc hbeam hu hv hc ht
    grind
  · have hc' : crossDrift p s < 0 := by grind
    have h := dilution_evolve_lt_of_cross_neg
      hsrc hbeam hu hv hc' ht
    grind

/-- Wrong-direction falsification: under positive
cross drift an evolved dilution at or below the
initial value after positive steps is impossible, and
under negative cross drift an evolved dilution at or
above it is impossible. Direction is a kill criterion,
not a fit. -/
theorem wrong_direction_impossible {p : BeamParams}
    {s : BeamState}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam)
    (hu : 0 ≤ p.srcStep) (hv : 0 ≤ p.beamStep)
    {t : Nat} (ht : 0 < t) :
    (0 < crossDrift p s →
      ¬ (dilution (evolve p s t) ≤ dilution s))
    ∧ (crossDrift p s < 0 →
      ¬ (dilution s ≤ dilution (evolve p s t))) := by
  constructor
  · intro hc hle
    have h := dilution_evolve_gt_of_cross_pos
      hsrc hbeam hu hv hc ht
    grind
  · intro hc hle
    have h := dilution_evolve_lt_of_cross_neg
      hsrc hbeam hu hv hc ht
    grind

/-! ## Concrete declared-beam witness -/

/-- Concrete witness on the declared beams: a source
whose area proxy equals the FAST beam area proxy `9`,
observed under the Arecibo beam area proxy `49 / 4`,
has dilution `36 / 85`; one declared beam-shrink step
of `-13 / 4`, exactly the declared area-proxy
difference, brings the beam to the FAST proxy and
attains half dilution exactly. This is a synthetic instrument change. Monaci et al. §3.1 report a smaller
FAST peak than the Arecibo peak. -/
theorem concrete_beam_witness :
    dilution ⟨fastBeamArea, areciboBeamArea, 0⟩ = 36 / 85
      ∧ (evolve ⟨0, fastBeamArea - areciboBeamArea, 0⟩
          ⟨fastBeamArea, areciboBeamArea, 0⟩ 1).beam
        = fastBeamArea
      ∧ dilution (evolve ⟨0, fastBeamArea - areciboBeamArea, 0⟩
          ⟨fastBeamArea, areciboBeamArea, 0⟩ 1) = 1 / 2
      ∧ areciboBeamArea - fastBeamArea = 13 / 4 := by
  have hstate :
      evolve ⟨0, fastBeamArea - areciboBeamArea, 0⟩
          ⟨fastBeamArea, areciboBeamArea, 0⟩ 1
        = ⟨fastBeamArea, fastBeamArea, 0⟩ := by
    apply state_ext
    · rw [evolve_src]
      unfold fastBeamArea fastBeamArcmin
      grind
    · rw [evolve_beam]
      unfold fastBeamArea areciboBeamArea fastBeamArcmin areciboBeamArcmin
      grind
    · rw [evolve_flux]
      grind
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold dilution totalArea fastBeamArea areciboBeamArea fastBeamArcmin areciboBeamArcmin
    grind
  · rw [hstate]
  · rw [hstate]
    unfold dilution totalArea fastBeamArea fastBeamArcmin
    grind
  · unfold areciboBeamArea fastBeamArea fastBeamArcmin areciboBeamArcmin
    grind

/-- The same witness read as attainment: the
beam-shrink step attains half dilution because the
evolved areas are equal, exactly the half-attainment
locus, and dilution strictly rose from `36 / 85`. -/
theorem concrete_witness_rises :
    dilution ⟨fastBeamArea, areciboBeamArea, 0⟩
      < dilution (evolve ⟨0, fastBeamArea - areciboBeamArea, 0⟩
          ⟨fastBeamArea, areciboBeamArea, 0⟩ 1) := by
  have h := concrete_beam_witness
  rw [h.1, h.2.2.1]
  grind

/-! ## Capstone -/

/-- Main declaration: capstone. From a positive state
under nonnegative area increments, the evolved state
has the exact closed form, the cross drift is
invariant and gives strict increase under positive drift
and constancy under zero drift, evolved dilution attains a declared target
exactly on the explicit linear equation and can be
driven to any target other than `1` by the exhibited
source increment, thresholds are sharp
if-and-only-if statements, the injection margin
evolves affinely, and the endpoint attainments `0`
and `1` never occur. Candidate only: the increments
are declared scenario inputs, the beams and grid are
declared observational inputs, and no counterpart,
absence, classification, or observation is proved. -/
theorem capstone_beam_evolution {p : BeamParams}
    {s : BeamState} {r : Rat}
    (hsrc : 0 < s.src) (hbeam : 0 < s.beam)
    (hu : 0 ≤ p.srcStep) (hv : 0 ≤ p.beamStep)
    (t : Nat) :
    (evolve p s t).src = s.src + (t : Rat) * p.srcStep
      ∧ (evolve p s t).beam
          = s.beam + (t : Rat) * p.beamStep
      ∧ (evolve p s t).flux
          = s.flux + (t : Rat) * p.fluxStep
      ∧ crossDrift p (evolve p s t) = crossDrift p s
      ∧ 0 < dilution (evolve p s t)
      ∧ dilution (evolve p s t) < 1
      ∧ (dilution (evolve p s t) = r ↔
          (1 - r) * (s.src + (t : Rat) * p.srcStep)
            = r * (s.beam + (t : Rat) * p.beamStep))
      ∧ (r ≤ dilution (evolve p s t) ↔
          r * (s.beam + (t : Rat) * p.beamStep)
            ≤ (1 - r) * (s.src + (t : Rat) * p.srcStep))
      ∧ (∀ c : Rat, margin c (evolve p s t)
          = margin c s
            + (t : Rat)
              * (p.fluxStep
                - c * (p.srcStep + p.beamStep)))
      ∧ ((t : Rat) ≠ 0 → r ≠ 1 →
          s.beam + (t : Rat) * p.beamStep ≠ 0 →
          ∃ u : Rat,
            dilution (evolve (withSrcStep p u) s t) = r)
      ∧ (0 < crossDrift p s → 0 < t →
          dilution s < dilution (evolve p s t))
      ∧ (crossDrift p s = 0 →
          dilution (evolve p s t) = dilution s) := by
  have harea_pos : 0 < totalArea (evolve p s t) :=
    evolve_totalArea_pos hsrc hbeam hu hv t
  have harea : totalArea (evolve p s t) ≠ 0 := by grind
  refine ⟨evolve_src p s t, evolve_beam p s t,
    evolve_flux p s t, evolve_crossDrift p s t,
    dilution_evolve_pos hsrc hbeam hu hv t,
    dilution_evolve_lt_one hsrc hbeam hu hv t,
    dilution_attainment_iff harea,
    (dilution_threshold_iff harea_pos).1,
    fun c => evolve_margin c p s t, ?_,
    fun hc ht => dilution_evolve_gt_of_cross_pos
      hsrc hbeam hu hv hc ht,
    fun hc => dilution_evolve_eq_of_cross_zero
      hsrc hbeam hu hv hc t⟩
  intro ht hr hb
  obtain ⟨u, -, hu'⟩ :=
    driven_dilution_attainment ht hr hb
  exact ⟨u, hu'⟩

end

end LeanPool.AgcBeamEvolution
