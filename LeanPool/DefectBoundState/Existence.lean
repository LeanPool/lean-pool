/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DefectBoundState.Eigen

/-!
# Defect bound state: existence and sign regimes

Candidate model only. Claims only what Lean proves.

The pure on-site defect `s = t` is the sharp case: the defect relation
is linear, `d * r + t = 0`, so the decay factor is forced to `r = -t /
d` and the energy to `E = a + d + t^2 / d`. A bound mode exists iff the
defect is strong enough, `d < -t` or `t < d`, and then it is unique. The
sign regimes are exact: repulsive `d > t` gives alternating decay above
the band, attractive `d < -t` monotone decay below it, and a weak defect
`-t ≤ d ≤ t` binds nothing, with the threshold cases `d = ±t` sitting
exactly at the band edges with non-decaying profiles. The stiffness-only
defect `d = 0` is characterized separately: it binds only when the
boundary coefficient satisfies `s > 2t` and `t / (s - t)` has a rational square root.

Declared model inputs throughout. The defect strength is not derived
from anything here; the existence condition is a condition on it.
-/

namespace LeanPool.DefectBoundState

public section

/-- Pure on-site defect relation is linear:
at `s = t` the relation `(t - s) r^2 + d r + t = 0`
is exactly `d * r + t = 0`. -/
theorem pure_relation_iff {d t r : Rat} :
    defectRelation d t t r ↔ d * r + t = 0 := by
  unfold defectRelation
  constructor <;> intro h <;> grind

theorem pure_r_eq {d t r : Rat}
    (hd : d ≠ 0) (h : defectRelation d t t r) :
    r = -t / d := by
  have hlin : d * r + t = 0 := pure_relation_iff.1 h
  grind

theorem pure_energy_eq {a d t r : Rat}
    (hd : d ≠ 0) (h : defectRelation d t t r) :
    defectEnergy a d t r = a + d + t * t / d := by
  have hr : r = -t / d := pure_r_eq hd h
  unfold defectEnergy
  rw [hr]
  grind

/-- The forced decay factor `-t / d` lies in
`(-1, 1)` and is nonzero exactly in the strong
defect regime `d < -t` or `t < d`, for `t > 0`.
This one interval fact is the whole existence
condition. -/
theorem neg_div_mem_iff {d t : Rat} (ht : 0 < t) :
    (-1 < -t / d ∧ -t / d < 1 ∧ -t / d ≠ 0)
      ↔ (d < -t ∨ t < d) := by
  constructor
  · intro h
    obtain ⟨h1, h2, hne⟩ := h
    have hd : d ≠ 0 := by
      intro hd0
      subst hd0
      grind
    by_cases hdpos : 0 < d
    · right
      have h3 : t / d < 1 := by grind
      rw [Rat.div_lt_iff hdpos] at h3
      grind
    · left
      have hdneg : d < 0 := by grind
      have h3 : t / (-d) < 1 := by
        have heq : -t / d = t / (-d) := by grind
        grind
      rw [Rat.div_lt_iff (by grind : (0 : Rat) < -d)]
        at h3
      grind
  · intro h
    rcases h with h | h
    · have hd : d < 0 := by grind
      have hfrac : t / (-d) < 1 := by
        rw [Rat.div_lt_iff (by grind : (0 : Rat) < -d)]
        grind
      have heq : -t / d = t / (-d) := by grind
      have hpos : 0 < t / (-d) :=
        div_pos_of_pos ht (by grind)
      refine ⟨by grind, by grind, by grind⟩
    · have hd : 0 < d := by grind
      have hfrac : t / d < 1 := by
        rw [Rat.div_lt_iff hd]
        grind
      have hpos : 0 < t / d := div_pos_of_pos ht hd
      refine ⟨by grind, by grind, by grind⟩

/-- Main: explicit pure on-site bound mode. For
`t > 0` and a strong defect `d < -t` or `t < d`,
the ansatz with `A = 1`, decay factor `r = -t / d`,
and energy `E = a + d + t^2 / d` is a bound mode
of the pure on-site defect. -/
theorem pure_onsite_explicit :
    ∀ a d t : Rat, 0 < t → (d < -t ∨ t < d) →
      IsBoundMode a d t t (a + d + t * t / d) 1 (-t / d)
        ∧ defectRelation d t t (-t / d)
        ∧ (a + d + t * t / d)
            = defectEnergy a d t (-t / d) := by
  intro a d t ht hstrong
  have hd : d ≠ 0 := by
    rcases hstrong with h | h <;> grind
  have hmem := (neg_div_mem_iff ht).2 hstrong
  have hrel : defectRelation d t t (-t / d) := by
    rw [pure_relation_iff]
    grind
  have hE : (a + d + t * t / d)
      = defectEnergy a d t (-t / d) := by
    unfold defectEnergy
    grind
  refine ⟨?_, hrel, hE⟩
  rw [bound_mode_characterization a d t t _ 1 (-t / d)
    (by grind : t ≠ 0)]
  exact ⟨by grind, hmem.1, hmem.2.1, hmem.2.2, hE, hrel⟩

/-- Main: existence condition on defect strength.
For `t > 0`, a pure on-site bound mode exists iff
the defect is strong: `d < -t` or `t < d`. Weak
defects bind nothing, however the amplitude and
decay factor are chosen; this is an iff, not a
sufficient condition with slack. -/
theorem pure_onsite_existence_iff :
    ∀ a d t : Rat, 0 < t →
      ((∃ E A r : Rat, IsBoundMode a d t t E A r)
        ↔ (d < -t ∨ t < d)) := by
  intro a d t ht
  constructor
  · rintro ⟨E, A, r, hmode⟩
    have hchar := (bound_mode_characterization
      a d t t E A r (by grind : t ≠ 0)).1 hmode
    have hd : d ≠ 0 := by
      intro hd0
      subst hd0
      have hlin : (0 : Rat) * r + t = 0 :=
        pure_relation_iff.1 hchar.2.2.2.2.2
      grind
    have hr : r = -t / d := pure_r_eq hd hchar.2.2.2.2.2
    have hmem : -1 < -t / d ∧ -t / d < 1
        ∧ -t / d ≠ 0 := by
      rw [← hr]
      exact ⟨hchar.2.1, hchar.2.2.1, hchar.2.2.2.1⟩
    exact (neg_div_mem_iff ht).1 hmem
  · intro hstrong
    exact ⟨a + d + t * t / d, 1, -t / d,
      (pure_onsite_explicit a d t ht hstrong).1⟩

/-- Main: sign regimes of the pure on-site bound
mode. Repulsive strong defect `d > t`: alternating
decay `-1 < r < 0`, energy strictly above the band.
Attractive strong defect `d < -t`: monotone decay
`0 < r < 1`, energy strictly below the band. The
sign of the defect, the sign pattern of the
profile, and the side of the band are locked
together; a sign mismatch kills the model. -/
theorem sign_regimes :
    ∀ a d t E A r : Rat, 0 < t →
      IsBoundMode a d t t E A r →
      (t < d → -1 < r ∧ r < 0 ∧ a + 2 * t < E)
        ∧ (d < -t → 0 < r ∧ r < 1 ∧ E < a - 2 * t)
        ∧ (0 < d → r < 0)
        ∧ (d < 0 → 0 < r) := by
  intro a d t E A r ht hmode
  have hchar := (bound_mode_characterization
    a d t t E A r (by grind : t ≠ 0)).1 hmode
  have hlin : d * r + t = 0 :=
    pure_relation_iff.1 hchar.2.2.2.2.2
  have hband := no_bound_in_band a d t t E A r ht hmode
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hd
    have hrneg : r < 0 := by
      by_cases hrpos : 0 ≤ r
      · have h := Rat.mul_nonneg
          (show (0 : Rat) ≤ d by grind) hrpos
        grind
      · grind
    exact ⟨hchar.2.1, hrneg, hband.2.2 hrneg⟩
  · intro hd
    have hrpos : 0 < r := by
      by_cases hrneg : r ≤ 0
      · have h := mul_nonpos_of_nonpos_of_nonneg
          (show d ≤ 0 by grind) (show (0 : Rat) ≤ -r by grind)
        grind
      · grind
    exact ⟨hrpos, hchar.2.2.1, hband.2.1 hrpos⟩
  · intro hd
    by_cases hrpos : 0 ≤ r
    · have h := Rat.mul_nonneg
        (show (0 : Rat) ≤ d by grind) hrpos
      grind
    · grind
  · intro hd
    by_cases hrneg : r ≤ 0
    · have h := mul_nonpos_of_nonpos_of_nonneg
        (show d ≤ 0 by grind) (show (0 : Rat) ≤ -r by grind)
      grind
    · grind

/-- Main: no bound mode for a weak defect. If
`-t ≤ d ≤ t` with `t > 0`, there is no pure
on-site bound mode at any energy, amplitude, or
decay factor. The threshold is sharp: at `d = t`
the forced factor is `r = -1` at the upper band
edge, at `d = -t` it is `r = 1` at the lower edge,
both non-decaying. -/
theorem no_bound_weak_defect :
    ∀ a d t : Rat, 0 < t → -t ≤ d → d ≤ t →
      (¬ ∃ E A r : Rat, IsBoundMode a d t t E A r)
        ∧ (d = t → -t / d = -1
            ∧ bulkEnergy a t (-t / d) = a + 2 * t)
        ∧ (d = -t → -t / d = 1
            ∧ bulkEnergy a t (-t / d) = a - 2 * t) := by
  intro a d t ht h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro hex
    have hstrong := (pure_onsite_existence_iff
      a d t ht).1 hex
    rcases hstrong with h | h <;> grind
  · intro hd
    rw [hd]
    have hfrac : -t / t = -1 := by grind
    rw [hfrac]
    exact ⟨rfl, bulkEnergy_neg_one a t⟩
  · intro hd
    rw [hd]
    have hfrac : -t / (-t) = 1 := by grind
    rw [hfrac]
    exact ⟨rfl, bulkEnergy_one a t⟩

/-- Main: uniqueness of the pure on-site bound
mode. Two bound modes of the same pure on-site
defect have the same decay factor and the same
energy; only the amplitude is free. There is no
second bound state hiding at another energy. -/
theorem pure_onsite_uniqueness :
    ∀ a d t E₁ A₁ r₁ E₂ A₂ r₂ : Rat, 0 < t →
      IsBoundMode a d t t E₁ A₁ r₁ →
      IsBoundMode a d t t E₂ A₂ r₂ →
      r₁ = r₂ ∧ E₁ = E₂
        ∧ r₁ = -t / d
        ∧ E₁ = a + d + t * t / d := by
  intro a d t E₁ A₁ r₁ E₂ A₂ r₂ ht h1 h2
  have hc1 := (bound_mode_characterization
    a d t t E₁ A₁ r₁ (by grind : t ≠ 0)).1 h1
  have hc2 := (bound_mode_characterization
    a d t t E₂ A₂ r₂ (by grind : t ≠ 0)).1 h2
  have hstrong : d < -t ∨ t < d :=
    (pure_onsite_existence_iff a d t ht).1
      ⟨E₁, A₁, r₁, h1⟩
  have hd : d ≠ 0 := by
    rcases hstrong with h | h <;> grind
  have hr1 : r₁ = -t / d := pure_r_eq hd hc1.2.2.2.2.2
  have hr2 : r₂ = -t / d := pure_r_eq hd hc2.2.2.2.2.2
  have hE1 : E₁ = a + d + t * t / d := by
    rw [hc1.2.2.2.2.1]
    exact pure_energy_eq hd hc1.2.2.2.2.2
  have hE2 : E₂ = a + d + t * t / d := by
    rw [hc2.2.2.2.2.1]
    exact pure_energy_eq hd hc2.2.2.2.2.2
  exact ⟨by grind, by grind, hr1, hE1⟩

/-! ## Stiffness-only defect -/

theorem stiffness_relation_iff {s t r : Rat} :
    defectRelation 0 s t r
      ↔ (s - t) * (r * r) = t := by
  unfold defectRelation
  constructor <;> intro h <;> grind

/-- Main: stiffness-only defect characterization.
With `d = 0` and `t > 0`, a bound mode forces the
boundary coefficient to satisfy `s > 2t`, with `r^2 = t / (s - t)` and energy
`E = a - s * r`; conversely any decay factor in
`(-1, 1)`, nonzero, satisfying the stiffness
relation carries a bound mode at that energy. In
particular `s ≤ 2t` excludes geometric bound modes for these boundary rows. -/
theorem stiffness_only_characterization :
    ∀ a s t : Rat, 0 < t →
      (∀ E A r : Rat, IsBoundMode a 0 s t E A r →
          2 * t < s ∧ r * r = t / (s - t)
            ∧ E = a - s * r)
        ∧ (∀ r : Rat, -1 < r → r < 1 → r ≠ 0 →
            defectRelation 0 s t r →
            IsBoundMode a 0 s t (a - s * r) 1 r)
        ∧ (s ≤ 2 * t →
            ¬ ∃ E A r : Rat, IsBoundMode a 0 s t E A r) := by
  intro a s t ht
  have hforward : ∀ E A r : Rat,
      IsBoundMode a 0 s t E A r →
      2 * t < s ∧ r * r = t / (s - t)
        ∧ E = a - s * r := by
    intro E A r hmode
    have hchar := (bound_mode_characterization
      a 0 s t E A r (by grind : t ≠ 0)).1 hmode
    have hrel : (s - t) * (r * r) = t :=
      stiffness_relation_iff.1 hchar.2.2.2.2.2
    have hsq := sq_lt_one_of_mem hchar.2.1 hchar.2.2.1
    have hst : t < s := by
      by_cases hle : s ≤ t
      · have h := mul_nonpos_of_nonpos_of_nonneg
          (show s - t ≤ 0 by grind) hsq.1
        grind
      · grind
    have hs2 : 2 * t < s := by
      by_cases hle : s ≤ 2 * t
      · have hmul := Rat.mul_le_mul_of_nonneg_right
          (show s - t ≤ t by grind) hsq.1
        have hlt : t * (r * r) < t := by
          have h := Rat.mul_lt_mul_of_pos_left
            hsq.2 ht
          grind
        grind
      · grind
    have hr2 : r * r = t / (s - t) := by
      have hne : s - t ≠ 0 := by grind
      grind
    have hE : E = a - s * r := by
      rw [hchar.2.2.2.2.1]
      unfold defectEnergy
      grind
    exact ⟨hs2, hr2, hE⟩
  refine ⟨hforward, ?_, ?_⟩
  · intro r h1 h2 hr hrel
    rw [bound_mode_characterization a 0 s t
      (a - s * r) 1 r (by grind : t ≠ 0)]
    refine ⟨by grind, h1, h2, hr, ?_, hrel⟩
    unfold defectEnergy
    grind
  · intro hs hex
    obtain ⟨E, A, r, hmode⟩ := hex
    have hgt : 2 * t < s := (hforward E A r hmode).1
    grind

end

end LeanPool.DefectBoundState
