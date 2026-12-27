/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.PlanetYWarp.Basic

/-!
# Degradation index: bounds, monotonicity, ordering, fences

Candidate only. No discovery claim.

The degradation index is Joseph Bolle's proposed model,
calibrated on a dead-planet candidate, for scoring how
degraded a live Planet Y candidate would have to be to hide:
`DI = 0.45 * albedoTerm + 0.25 * methane + 0.20 * atmLoss
+ 0.10 * thermal`, where the albedo term is
`clip(log10(0.75 / p) / log10(75))` for geometric albedo `p`.
The logarithm is not evaluated in Lean: the albedo term enters
as an abstract component in the unit interval, with its
monotonicity in albedo stated as a declared law where used,
and each declared scenario carries an explicit rational
enclosure for its albedo term so the reported index values
are checked, not asserted. Methane, atmosphere-loss and
thermal components are unmeasured for Planet Y; the index is
a prior that predicts an albedo and magnitude band, which a
detection or a Rubin non-detection would then score. Nothing
here measures a real body's degradation.

Proved: weights sum to one; the index lies in the unit
interval exactly when components do in the senses stated; it
is monotone and strictly monotone in each component with
exact sensitivity coefficients; component uncertainty
propagates with the weights as Lipschitz constants; the
declared model examples order as fresh Earth below fresh
Mercury below darkened Earth below dark Mercury below the
dead-candidate calibration below bare dark Earth; each
reported value is enclosed by its declared components; and
the index alone does not identify its components, stated as
decoder-impossibility theorems.
-/

namespace LeanPool.PlanetYWarp

public section

/-- The proposed degradation index over abstract components:
albedo term, methane term, atmosphere-loss term, thermal
term, each intended in the unit interval. Proposed model
only; components unmeasured for Planet Y. -/
@[expose] def degradationIndex (a m t h : Rat) : Rat :=
  45 / 100 * a + 25 / 100 * m + 20 / 100 * t + 10 / 100 * h

theorem di_weights_sum :
    (45 / 100 : Rat) + 25 / 100 + 20 / 100 + 10 / 100 = 1 := by
  grind

theorem di_weight_order :
    (10 / 100 : Rat) < 20 / 100 ∧ (20 / 100 : Rat) < 25 / 100
      ∧ (25 / 100 : Rat) < 45 / 100 := by
  refine ⟨by grind, by grind, by grind⟩

theorem di_zero : degradationIndex 0 0 0 0 = 0 := by
  unfold degradationIndex; grind

theorem di_one : degradationIndex 1 1 1 1 = 1 := by
  unfold degradationIndex; grind

theorem di_constant (c : Rat) :
    degradationIndex c c c c = c := by
  unfold degradationIndex; grind

/-- Unit-interval bounds: components in `[0, 1]` put the index
in `[0, 1]`. The index is a convex combination, so its range
is the components' range. -/
theorem di_mem_unit {a m t h : Rat}
    (ha : InInterval 0 1 a) (hm : InInterval 0 1 m)
    (ht : InInterval 0 1 t) (hh : InInterval 0 1 h) :
    InInterval 0 1 (degradationIndex a m t h) := by
  unfold degradationIndex InInterval at *
  constructor <;> grind

theorem di_nonneg {a m t h : Rat}
    (ha : 0 ≤ a) (hm : 0 ≤ m) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    0 ≤ degradationIndex a m t h := by
  unfold degradationIndex; grind

theorem di_le_one_of {a m t h : Rat}
    (ha : a ≤ 1) (hm : m ≤ 1) (ht : t ≤ 1) (hh : h ≤ 1) :
    degradationIndex a m t h ≤ 1 := by
  unfold degradationIndex; grind

/-- Converse fences: an index above one forces some component
above one, and an index below zero forces some component
below zero. Out-of-range readings cannot be blamed on the
weights. -/
theorem di_gt_one_forces_component {a m t h : Rat}
    (hdi : 1 < degradationIndex a m t h) :
    1 < a ∨ 1 < m ∨ 1 < t ∨ 1 < h := by
  by_cases ha : 1 < a
  · exact Or.inl ha
  · by_cases hm : 1 < m
    · exact Or.inr (Or.inl hm)
    · by_cases ht : 1 < t
      · exact Or.inr (Or.inr (Or.inl ht))
      · by_cases hh : 1 < h
        · exact Or.inr (Or.inr (Or.inr hh))
        · exfalso
          have := di_le_one_of (Rat.not_lt.mp ha) (Rat.not_lt.mp hm)
            (Rat.not_lt.mp ht) (Rat.not_lt.mp hh)
          grind

theorem di_lt_zero_forces_component {a m t h : Rat}
    (hdi : degradationIndex a m t h < 0) :
    a < 0 ∨ m < 0 ∨ t < 0 ∨ h < 0 := by
  by_cases ha : a < 0
  · exact Or.inl ha
  · by_cases hm : m < 0
    · exact Or.inr (Or.inl hm)
    · by_cases ht : t < 0
      · exact Or.inr (Or.inr (Or.inl ht))
      · by_cases hh : h < 0
        · exact Or.inr (Or.inr (Or.inr hh))
        · exfalso
          have := di_nonneg (Rat.not_lt.mp ha) (Rat.not_lt.mp hm)
            (Rat.not_lt.mp ht) (Rat.not_lt.mp hh)
          grind

theorem di_eq_one_iff {a m t h : Rat}
    (ha : a ≤ 1) (hm : m ≤ 1) (ht : t ≤ 1) (hh : h ≤ 1) :
    degradationIndex a m t h = 1 ↔ a = 1 ∧ m = 1 ∧ t = 1 ∧ h = 1 := by
  unfold degradationIndex
  constructor
  · intro hdi
    refine ⟨by grind, by grind, by grind, by grind⟩
  · intro hdi
    rw [hdi.1, hdi.2.1, hdi.2.2.1, hdi.2.2.2]; grind

theorem di_eq_zero_iff {a m t h : Rat}
    (ha : 0 ≤ a) (hm : 0 ≤ m) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    degradationIndex a m t h = 0 ↔ a = 0 ∧ m = 0 ∧ t = 0 ∧ h = 0 := by
  unfold degradationIndex
  constructor
  · intro hdi
    refine ⟨by grind, by grind, by grind, by grind⟩
  · intro hdi
    rw [hdi.1, hdi.2.1, hdi.2.2.1, hdi.2.2.2]; grind

/-! ## Monotonicity and exact sensitivities -/

theorem di_mono_albedo {a a' m t h : Rat} (hle : a ≤ a') :
    degradationIndex a m t h ≤ degradationIndex a' m t h := by
  unfold degradationIndex;
  have hw := Rat.mul_le_mul_of_nonneg_left hle (show (0:Rat) ≤ 45 / 100 by grind)
  grind

theorem di_mono_methane {a m m' t h : Rat} (hle : m ≤ m') :
    degradationIndex a m t h ≤ degradationIndex a m' t h := by
  unfold degradationIndex;
  have hw := Rat.mul_le_mul_of_nonneg_left hle (show (0:Rat) ≤ 25 / 100 by grind)
  grind

theorem di_mono_atm {a m t t' h : Rat} (hle : t ≤ t') :
    degradationIndex a m t h ≤ degradationIndex a m t' h := by
  unfold degradationIndex;
  have hw := Rat.mul_le_mul_of_nonneg_left hle (show (0:Rat) ≤ 20 / 100 by grind)
  grind

theorem di_mono_thermal {a m t h h' : Rat} (hle : h ≤ h') :
    degradationIndex a m t h ≤ degradationIndex a m t h' := by
  unfold degradationIndex;
  have hw := Rat.mul_le_mul_of_nonneg_left hle (show (0:Rat) ≤ 10 / 100 by grind)
  grind

theorem di_mono_all {a m t h a' m' t' h' : Rat}
    (ha : a ≤ a') (hm : m ≤ m') (ht : t ≤ t') (hh : h ≤ h') :
    degradationIndex a m t h ≤ degradationIndex a' m' t' h' := by
  unfold degradationIndex; grind

theorem di_strictMono_albedo {a a' m t h : Rat} (hle : a < a') :
    degradationIndex a m t h < degradationIndex a' m t h := by
  unfold degradationIndex;
  have hw := Rat.mul_lt_mul_of_pos_left hle (show (0:Rat) < 45 / 100 by grind)
  grind

theorem di_strictMono_methane {a m m' t h : Rat} (hle : m < m') :
    degradationIndex a m t h < degradationIndex a m' t h := by
  unfold degradationIndex;
  have hw := Rat.mul_lt_mul_of_pos_left hle (show (0:Rat) < 25 / 100 by grind)
  grind

theorem di_strictMono_atm {a m t t' h : Rat} (hle : t < t') :
    degradationIndex a m t h < degradationIndex a m t' h := by
  unfold degradationIndex;
  have hw := Rat.mul_lt_mul_of_pos_left hle (show (0:Rat) < 20 / 100 by grind)
  grind

theorem di_strictMono_thermal {a m t h h' : Rat} (hle : h < h') :
    degradationIndex a m t h < degradationIndex a m t h' := by
  unfold degradationIndex;
  have hw := Rat.mul_lt_mul_of_pos_left hle (show (0:Rat) < 10 / 100 by grind)
  grind

/-- Exact sensitivity: moving one component by `d` moves the
index by its weight times `d`, no more and no less. The
albedo term is the strongest lever, thermal the weakest. -/
theorem di_sensitivity (a m t h d : Rat) :
    degradationIndex (a + d) m t h - degradationIndex a m t h
        = 45 / 100 * d
      ∧ degradationIndex a (m + d) t h - degradationIndex a m t h
        = 25 / 100 * d
      ∧ degradationIndex a m (t + d) h - degradationIndex a m t h
        = 20 / 100 * d
      ∧ degradationIndex a m t (h + d) - degradationIndex a m t h
        = 10 / 100 * d := by
  unfold degradationIndex
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- Uncertainty propagation: component errors bounded by
`ea, em, et, eh` bound the index error by the weighted sum.
Unmeasured components enter the error budget at exactly
their weights. -/
theorem di_error_bound {a m t h a' m' t' h' ea em et eh : Rat}
    (ha : absRat (a' - a) ≤ ea) (hm : absRat (m' - m) ≤ em)
    (ht : absRat (t' - t) ≤ et) (hh : absRat (h' - h) ≤ eh) :
    absRat (degradationIndex a' m' t' h'
        - degradationIndex a m t h)
      ≤ 45 / 100 * ea + 25 / 100 * em + 20 / 100 * et
        + 10 / 100 * eh := by
  rw [absRat_le_iff] at *
  unfold degradationIndex
  constructor <;> grind

theorem di_interval_propagation {a m t h lo hi : Rat}
    (ha : InInterval lo hi a) (hm : InInterval lo hi m)
    (ht : InInterval lo hi t) (hh : InInterval lo hi h) :
    InInterval lo hi (degradationIndex a m t h) := by
  unfold degradationIndex InInterval at *
  constructor <;> grind

/-- Albedo direction under the declared law: if the albedo
term is antitone in geometric albedo (darker surface, larger
term; the declared logarithmic law, a hypothesis here), then
the index is antitone in albedo at fixed other components.
Darkening can only raise the index in this model. -/
theorem di_antitone_albedo {term : Rat → Rat} {m t h p p' : Rat}
    (hlaw : ∀ u v : Rat, u ≤ v → term v ≤ term u)
    (hp : p ≤ p') :
    degradationIndex (term p') m t h
      ≤ degradationIndex (term p) m t h :=
  di_mono_albedo (hlaw p p' hp)

theorem di_clip_components_mem (a m t h : Rat) :
    InInterval 0 1
      (degradationIndex (clip01 a) (clip01 m) (clip01 t)
        (clip01 h)) :=
  di_mem_unit (clip01_mem a) (clip01_mem m) (clip01_mem t)
    (clip01_mem h)

/-! ## Declared scenario enclosures

Each scenario declares its methane, atmosphere-loss and
thermal components from the analysis record and a rational
enclosure for its albedo term (the logarithmic term, enclosed
rather than evaluated). The reported index value must then
lie in the propagated enclosure; that check is proved. -/

theorem di_fresh_earth_enclosure {a : Rat}
    (ha : InInterval (51 / 1000) (52 / 1000) a) :
    InInterval (142 / 1000) (144 / 1000)
      (degradationIndex a (2 / 10) (2 / 10) (3 / 10))
      ∧ absRat (degradationIndex a (2 / 10) (2 / 10) (3 / 10)
          - diFreshEarth) < 1 / 1000 := by
  unfold degradationIndex diFreshEarth InInterval absRat at *
  constructor
  · constructor <;> grind
  · split <;> grind

theorem di_darkened_earth_enclosure {a : Rat}
    (ha : InInterval (466 / 1000) (467 / 1000) a) :
    InInterval (564 / 1000) (566 / 1000)
      (degradationIndex a (7 / 10) (6 / 10) (6 / 10))
      ∧ absRat (degradationIndex a (7 / 10) (6 / 10) (6 / 10)
          - diDarkenedEarth) < 1 / 1000 := by
  unfold degradationIndex diDarkenedEarth InInterval absRat at *
  constructor
  · constructor <;> grind
  · split <;> grind

theorem di_bare_earth_enclosure {a : Rat}
    (ha : InInterval (678 / 1000) (679 / 1000) a) :
    InInterval (810 / 1000) (812 / 1000)
      (degradationIndex a (9 / 10) 1 (8 / 10))
      ∧ absRat (degradationIndex a (9 / 10) 1 (8 / 10)
          - diBareEarth) < 1 / 1000 := by
  unfold degradationIndex diBareEarth InInterval absRat at *
  constructor
  · constructor <;> grind
  · split <;> grind

theorem di_fresh_mercury_enclosure {a : Rat}
    (ha : InInterval (145 / 1000) (146 / 1000) a) :
    InInterval (290 / 1000) (292 / 1000)
      (degradationIndex a (3 / 10) (6 / 10) (3 / 10))
      ∧ absRat (degradationIndex a (3 / 10) (6 / 10) (3 / 10)
          - diFreshMercury) < 1 / 1000 := by
  unfold degradationIndex diFreshMercury InInterval absRat at *
  constructor
  · constructor <;> grind
  · split <;> grind

theorem di_dark_mercury_enclosure {a : Rat}
    (ha : InInterval (627 / 1000) (628 / 1000) a) :
    InInterval (751 / 1000) (753 / 1000)
      (degradationIndex a (8 / 10) 1 (7 / 10))
      ∧ absRat (degradationIndex a (8 / 10) 1 (7 / 10)
          - diDarkMercury) < 1 / 1000 := by
  unfold degradationIndex diDarkMercury InInterval absRat at *
  constructor
  · constructor <;> grind
  · split <;> grind

theorem di_dead_candidate_enclosure {a : Rat}
    (ha : InInterval (627 / 1000) (628 / 1000) a) :
    InInterval (786 / 1000) (788 / 1000)
      (degradationIndex a (9 / 10) (9 / 10) 1)
      ∧ absRat (degradationIndex a (9 / 10) (9 / 10) 1
          - diDeadCandidate) < 1 / 1000 := by
  unfold degradationIndex diDeadCandidate InInterval absRat at *
  constructor
  · constructor <;> grind
  · split <;> grind

/-- Declared model-example ordering: fresh Earth, fresh
Mercury, darkened Earth, dark Mercury, dead-candidate
calibration, bare dark Earth. Model examples only; no real
body is ordered here. -/
theorem di_scenario_ordering :
    diFreshEarth < diFreshMercury
      ∧ diFreshMercury < diDarkenedEarth
      ∧ diDarkenedEarth < diDarkMercury
      ∧ diDarkMercury < diDeadCandidate
      ∧ diDeadCandidate < diBareEarth
      ∧ diBareEarth < 1
      ∧ 0 < diFreshEarth := by
  unfold diFreshEarth diFreshMercury diDarkenedEarth
    diDarkMercury diDeadCandidate diBareEarth
  refine ⟨by grind, by grind, by grind, by grind, by grind,
    by grind, by grind⟩

theorem di_scenario_gaps :
    diDarkMercury - diFreshMercury = 461 / 1000
      ∧ diBareEarth - diFreshEarth = 668 / 1000
      ∧ diDarkenedEarth - diFreshEarth = 422 / 1000
      ∧ diDeadCandidate - diDarkMercury = 35 / 1000 := by
  unfold diDarkMercury diFreshMercury diBareEarth diFreshEarth
    diDarkenedEarth diDeadCandidate
  refine ⟨by grind, by grind, by grind, by grind⟩

/-! ## Identifiability fences -/

/-- With three components declared, the fourth is determined
by the index: the albedo term is recoverable exactly. This is
the scoring direction: a measured albedo band plus declared
components pins the index, and conversely. -/
theorem di_albedo_term_recoverable {a m t h : Rat} :
    a = (degradationIndex a m t h - 25 / 100 * m
      - 20 / 100 * t - 10 / 100 * h) / (45 / 100) := by
  unfold degradationIndex; grind

theorem di_methane_recoverable {a m t h : Rat} :
    m = (degradationIndex a m t h - 45 / 100 * a
      - 20 / 100 * t - 10 / 100 * h) / (25 / 100) := by
  unfold degradationIndex; grind

/-- But the index alone identifies nothing: the same index
value is realized by a pure-albedo state and a pure-methane
state with different components, so no decoder recovers any
component from the index alone. Degradation state cannot be
read off a single number without declared components. -/
theorem di_alone_cannot_identify :
    degradationIndex 1 0 0 0 = degradationIndex 0 (18 / 10) 0 0
      ∧ degradationIndex 1 0 0 0 = 45 / 100
      ∧ ¬ (∃ f : Rat → Rat, ∀ a m t h : Rat,
          f (degradationIndex a m t h) = a)
      ∧ ¬ (∃ f : Rat → Rat, ∀ a m t h : Rat,
          f (degradationIndex a m t h) = m) := by
  unfold degradationIndex
  refine ⟨by grind, by grind, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have h1 := hf 1 0 0 0
    have h2 := hf 0 (18 / 10) 0 0
    grind
  · rintro ⟨f, hf⟩
    have h1 := hf 1 0 0 0
    have h2 := hf 0 (18 / 10) 0 0
    grind

theorem di_tradeoff_exact {a m t h d : Rat} :
    degradationIndex (a + d) (m - 18 / 10 * d) t h
      = degradationIndex a m t h := by
  unfold degradationIndex; grind

/-- Main: index bounds and weights. Weights sum to one,
components in the unit interval keep the index there,
out-of-range indices force out-of-range components, and the
extremal values are attained only at extremal components. -/
theorem degradation_weights_bounds :
    (45 / 100 : Rat) + 25 / 100 + 20 / 100 + 10 / 100 = 1
      ∧ (∀ a m t h : Rat, InInterval 0 1 a → InInterval 0 1 m
          → InInterval 0 1 t → InInterval 0 1 h
          → InInterval 0 1 (degradationIndex a m t h))
      ∧ (∀ a m t h : Rat, 1 < degradationIndex a m t h
          → 1 < a ∨ 1 < m ∨ 1 < t ∨ 1 < h)
      ∧ (∀ c : Rat, degradationIndex c c c c = c)
      ∧ degradationIndex 0 0 0 0 = 0
      ∧ degradationIndex 1 1 1 1 = 1 := by
  exact ⟨di_weights_sum,
    fun a m t h ha hm ht hh => di_mem_unit ha hm ht hh,
    fun a m t h hdi => di_gt_one_forces_component hdi,
    di_constant, di_zero, di_one⟩

/-- Main: monotonicity with exact sensitivities and error
propagation. The index rises with every component, strictly,
at exactly its weight per unit, and component uncertainty
propagates at the weights. -/
theorem degradation_monotonicity :
    (∀ a a' m t h : Rat, a < a'
        → degradationIndex a m t h < degradationIndex a' m t h)
      ∧ (∀ a m m' t h : Rat, m < m'
        → degradationIndex a m t h < degradationIndex a m' t h)
      ∧ (∀ a m t t' h : Rat, t < t'
        → degradationIndex a m t h < degradationIndex a m t' h)
      ∧ (∀ a m t h h' : Rat, h < h'
        → degradationIndex a m t h < degradationIndex a m t h')
      ∧ (∀ a m t h d : Rat,
          degradationIndex (a + d) m t h - degradationIndex a m t h
            = 45 / 100 * d)
      ∧ (∀ a m t h a' m' t' h' ea em et eh : Rat,
          absRat (a' - a) ≤ ea → absRat (m' - m) ≤ em
          → absRat (t' - t) ≤ et → absRat (h' - h) ≤ eh
          → absRat (degradationIndex a' m' t' h'
              - degradationIndex a m t h)
            ≤ 45 / 100 * ea + 25 / 100 * em + 20 / 100 * et
              + 10 / 100 * eh) := by
  exact ⟨fun a a' m t h hh => di_strictMono_albedo hh,
    fun a m m' t h hh => di_strictMono_methane hh,
    fun a m t t' h hh => di_strictMono_atm hh,
    fun a m t h h' hh => di_strictMono_thermal hh,
    fun a m t h d => (di_sensitivity a m t h d).1,
    fun a m t h a' m' t' h' ea em et eh ha hm ht hh =>
      di_error_bound ha hm ht hh⟩

/-- Main: declared model examples order and enclose as
reported, fresh Earth lowest and bare dark Earth highest,
with the dead-candidate calibration between dark Mercury and
bare Earth. Model examples only. -/
theorem degradation_scenario_ordering :
    diFreshEarth < diFreshMercury
      ∧ diFreshMercury < diDarkenedEarth
      ∧ diDarkenedEarth < diDarkMercury
      ∧ diDarkMercury < diDeadCandidate
      ∧ diDeadCandidate < diBareEarth
      ∧ diDarkMercury - diFreshMercury = 461 / 1000
      ∧ (∀ a : Rat, InInterval (51 / 1000) (52 / 1000) a
          → absRat (degradationIndex a (2 / 10) (2 / 10) (3 / 10)
              - diFreshEarth) < 1 / 1000)
      ∧ (∀ a : Rat, InInterval (627 / 1000) (628 / 1000) a
          → absRat (degradationIndex a (8 / 10) 1 (7 / 10)
              - diDarkMercury) < 1 / 1000) := by
  exact ⟨di_scenario_ordering.1, di_scenario_ordering.2.1,
    di_scenario_ordering.2.2.1, di_scenario_ordering.2.2.2.1,
    di_scenario_ordering.2.2.2.2.1, di_scenario_gaps.1,
    fun a ha => (di_fresh_earth_enclosure ha).2,
    fun a ha => (di_dark_mercury_enclosure ha).2⟩

/-- Main: identifiability fence. One component is recoverable
from the index plus the other three declared components, but
no component is recoverable from the index alone. -/
theorem degradation_nonidentifiability :
    (∀ a m t h : Rat,
        a = (degradationIndex a m t h - 25 / 100 * m
          - 20 / 100 * t - 10 / 100 * h) / (45 / 100))
      ∧ degradationIndex 1 0 0 0
          = degradationIndex 0 (18 / 10) 0 0
      ∧ ¬ (∃ f : Rat → Rat, ∀ a m t h : Rat,
          f (degradationIndex a m t h) = a)
      ∧ ¬ (∃ f : Rat → Rat, ∀ a m t h : Rat,
          f (degradationIndex a m t h) = m)
      ∧ ∀ a m t h d : Rat,
          degradationIndex (a + d) (m - 18 / 10 * d) t h
            = degradationIndex a m t h := by
  exact ⟨fun a m t h => di_albedo_term_recoverable,
    di_alone_cannot_identify.1, di_alone_cannot_identify.2.2.1,
    di_alone_cannot_identify.2.2.2,
    fun a m t h d => di_tradeoff_exact⟩

end

end LeanPool.PlanetYWarp
