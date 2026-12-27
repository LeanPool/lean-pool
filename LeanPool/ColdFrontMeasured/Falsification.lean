/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.ColdFrontMeasured.Attenuation

/-!
# Joint two-front constraints and falsification

Candidate only; bounce predicted, not measured.
Hard boxes from Vikhlinin et al. 2001
(arXiv:astro-ph/0008496; A3667) and Sonkamble et al.
2024 (arXiv:2404.19549; RXCJ0352.9+1941, spectral
errors 90 percent confidence), not posteriors. Closed
boxes are outward-rounded supersets; the joint
rectangle is exact for those rounded boxes only, while
ordering and falsification bounds cover the
observational subsets.

Two fronts under one declared law constrain more
than either alone: their bounce ordering and energy
ordering are decisive even though the RXCJ0352 sign
is not, their joint prediction rectangle is exact,
and a measured pair outside it falsifies at least
one box or the law, with no refit. Shared effects
(common attenuation load, common calibration scale)
preserve the ordering, so ordering is the robust
joint observable. Kill criteria are stated as
theorems, before any measurement exists.
-/

namespace LeanPool.ColdFrontMeasured

public section

/-- Front ordering is decisive: every admissible A3667
bounce exceeds every admissible RXCJ0352 bounce, and
the same for reflected energy, even though the
RXCJ0352 sign is undetermined. Difference and sum
lie in the stated exact-arithmetic windows. -/
theorem front_ordering {cA qA cX qX : Rat}
    (hA : InBox (31 / 10) (47 / 10) (69 / 100)
      (767 / 1000) cA qA)
    (hX : InBox (132 / 100) (142 / 100) (678 / 1000)
      (864 / 1000) cX qX) :
    bounceOf (zOf cX qX) < bounceOf (zOf cA qA)
    ∧ reflected (bounceOf (zOf cX qX))
      < reflected (bounceOf (zOf cA qA))
    ∧ 260 / 1000
      < bounceOf (zOf cA qA) - bounceOf (zOf cX qX)
    ∧ bounceOf (zOf cA qA) - bounceOf (zOf cX qX)
      < 622 / 1000
    ∧ 306 / 1000
      < bounceOf (zOf cA qA) + bounceOf (zOf cX qX)
    ∧ bounceOf (zOf cA qA) + bounceOf (zOf cX qX)
      < 668 / 1000 := by
  have hA' := a3667_measured_tight hA
  have hX' := rxcj_measured_tight hX
  refine ⟨by grind, by grind, by grind, by grind,
    by grind, by grind⟩

/-- Impedance ordering underneath: every admissible
A3667 ratio exceeds every admissible RXCJ0352 ratio.
The bounce ordering is inherited, not accidental. -/
theorem front_z_ordering {cA qA cX qX : Rat}
    (hA : InBox (31 / 10) (47 / 10) (69 / 100)
      (767 / 1000) cA qA)
    (hX : InBox (132 / 100) (142 / 100) (678 / 1000)
      (864 / 1000) cX qX) :
    zOf cX qX < zOf cA qA := by
  have hzA := zOf_mem (by grind) (by grind) hA
  have hzX := zOf_mem (by grind) (by grind) hX
  unfold zOf at *
  grind

/-- Joint rectangle exactness: a bounce pair is
attainable from the two boxes iff each component lies
in its corner interval. No joint slack, no hidden
correlation assumed or needed; the fronts are
independent boxes under one law. Exact joint rectangle
for the closed rounded
rational boxes. This is not an observational
attainment claim: rounded `q` endpoints lie outside
the published squared-ratio intervals. -/
theorem joint_rectangle_exact {rA rX : Rat} :
    (bounceOf (31 / 10 * (69 / 100)) ≤ rA
      ∧ rA ≤ bounceOf (47 / 10 * (767 / 1000))
      ∧ bounceOf (132 / 100 * (678 / 1000)) ≤ rX
      ∧ rX ≤ bounceOf (142 / 100 * (864 / 1000)))
    ↔ (∃ cA qA : Rat,
        InBox (31 / 10) (47 / 10) (69 / 100)
          (767 / 1000) cA qA
        ∧ bounceOf (zOf cA qA) = rA)
      ∧ (∃ cX qX : Rat,
        InBox (132 / 100) (142 / 100) (678 / 1000)
          (864 / 1000) cX qX
        ∧ bounceOf (zOf cX qX) = rX) := by
  have hA := bounce_image_exact
    (clo := 31 / 10) (chi := 47 / 10)
    (qlo := 69 / 100) (qhi := 767 / 1000) (r := rA)
    (by grind) (by grind) (by grind) (by grind)
  have hX := bounce_image_exact
    (clo := 132 / 100) (chi := 142 / 100)
    (qlo := 678 / 1000) (qhi := 864 / 1000) (r := rX)
    (by grind) (by grind) (by grind) (by grind)
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨hA.mp ⟨h1, h2⟩, hX.mp ⟨h3, h4⟩⟩
  · rintro ⟨h1, h2⟩
    have hA' := hA.mpr h1
    have hX' := hX.mpr h2
    exact ⟨hA'.1, hA'.2, hX'.1, hX'.2⟩

/-- Joint falsification, disjunctive form: if a
measured pair (read through the declared law from
admissible-looking ratios) falls outside the tight
windows, the two boxes cannot both hold. At least
one published box or the impedance law fails; the
theorem does not say which, and no refit is offered. -/
theorem joint_falsification {cA qA cX qX : Rat}
    (hA : InBox (31 / 10) (47 / 10) (69 / 100)
      (767 / 1000) cA qA)
    (hX : InBox (132 / 100) (142 / 100) (678 / 1000)
      (864 / 1000) cX qX)
    (hobs : bounceOf (zOf cA qA) ≤ 362 / 1000
      ∨ 566 / 1000 ≤ bounceOf (zOf cA qA)
      ∨ bounceOf (zOf cX qX) ≤ -56 / 1000
      ∨ 102 / 1000 ≤ bounceOf (zOf cX qX)) :
    False := by
  have hA' := a3667_measured_tight hA
  have hX' := rxcj_measured_tight hX
  rcases hobs with h | h | h | h <;> grind

/-- Shared attenuation preserves ordering: under a
common boundary load, A3667 coherent bounce still
exceeds RXCJ0352 coherent bounce, and the gap is the
sharp gap scaled by the attenuation factor. -/
theorem shared_load_ordering {cA qA cX qX t : Rat}
    (hA : InBox (31 / 10) (47 / 10) (69 / 100)
      (767 / 1000) cA qA)
    (hX : InBox (132 / 100) (142 / 100) (678 / 1000)
      (864 / 1000) cX qX)
    (ht : 0 ≤ t) :
    rEff (zOf cX qX) t < rEff (zOf cA qA) t
    ∧ rEff (zOf cA qA) t - rEff (zOf cX qX) t
      = atten t * (bounceOf (zOf cA qA)
        - bounceOf (zOf cX qX)) := by
  have hord := (front_ordering hA hX).1
  have ha := atten_pos ht
  unfold rEff
  constructor
  · exact Rat.mul_lt_mul_of_pos_right hord ha
  · grind

/-- Shared calibration scale preserves ordering: if
both ratios are scaled by a common positive factor
(a common systematic in the impedance law), the
A3667 bounce still exceeds the RXCJ0352 bounce.
Ordering survives the systematics that move levels. -/
theorem shared_scale_ordering {cA qA cX qX s : Rat}
    (hA : InBox (31 / 10) (47 / 10) (69 / 100)
      (767 / 1000) cA qA)
    (hX : InBox (132 / 100) (142 / 100) (678 / 1000)
      (864 / 1000) cX qX)
    (hs : 0 < s) :
    bounceOf (s * zOf cX qX) < bounceOf (s * zOf cA qA) := by
  have hz := front_z_ordering hA hX
  obtain ⟨hcA1, hcA2, hqA1, hqA2⟩ := hA
  obtain ⟨hcX1, hcX2, hqX1, hqX2⟩ := hX
  have hzXpos : (0 : Rat) < s * zOf cX qX := by
    unfold zOf
    apply Rat.mul_pos hs
    exact Rat.mul_pos (by grind) (by grind)
  apply bounce_strictMono hzXpos
  have m := Rat.mul_lt_mul_of_pos_left hz hs
  grind

/-! ## Kill criteria, stated before measurement -/

theorem a3667_falsifies_low {c q : Rat}
    (h : InBox (31 / 10) (47 / 10) (69 / 100)
      (767 / 1000) c q)
    (hobs : bounceOf (zOf c q) ≤ 362 / 1000) : False := by
  have h' := a3667_measured_tight h
  grind

theorem a3667_falsifies_high {c q : Rat}
    (h : InBox (31 / 10) (47 / 10) (69 / 100)
      (767 / 1000) c q)
    (hobs : 566 / 1000 ≤ bounceOf (zOf c q)) : False := by
  have h' := a3667_measured_tight h
  grind

theorem rxcj_falsifies_energy {c q : Rat}
    (h : InBox (132 / 100) (142 / 100) (678 / 1000)
      (864 / 1000) c q)
    (hobs : 2601 / 250000
      ≤ reflected (bounceOf (zOf c q))) : False := by
  have h' := rxcj_measured_tight h
  grind

/-- Passive kill: a measured amplitude at or beyond
`1` in magnitude, read as a bounce, contradicts every
positive impedance ratio at once. This falsifies the
passive-interface model before either box is reached. -/
theorem passive_falsifies {z r : Rat} (hz : 0 < z)
    (h : r = bounceOf z) (hobs : 1 ≤ r ∨ r ≤ -1) :
    False := by
  have hmem := bounce_mem hz
  rcases hobs with h1 | h1 <;> grind

/-- Capstone: A3667 sign decisive with tight window,
RXCJ0352 sign open with tight energy bound, ordering
decisive, and `57/100` unreachable under any
attenuation on the A3667 box. One statement carrying
the project's measurement claims, each conditional on
its stated box and the declared law. Candidate only;
bounce predicted, not measured. -/
theorem capstone_measured_fronts {cA qA cX qX : Rat}
    (hA : InBox (31 / 10) (47 / 10) (69 / 100)
      (767 / 1000) cA qA)
    (hX : InBox (132 / 100) (142 / 100) (678 / 1000)
      (864 / 1000) cX qX) :
    SignDecisivePos (31 / 10) (47 / 10) (69 / 100)
        (767 / 1000)
    ∧ ¬ SignDecisivePos (132 / 100) (142 / 100)
        (678 / 1000) (864 / 1000)
    ∧ 362 / 1000 < bounceOf (zOf cA qA)
    ∧ bounceOf (zOf cA qA) < 566 / 1000
    ∧ -56 / 1000 < bounceOf (zOf cX qX)
    ∧ bounceOf (zOf cX qX) < 102 / 1000
    ∧ reflected (bounceOf (zOf cX qX)) < 2601 / 250000
    ∧ bounceOf (zOf cX qX) < bounceOf (zOf cA qA)
    ∧ ∀ alpha : Rat, 0 < alpha → alpha ≤ 1 →
        alpha * bounceOf (zOf cA qA) < 57 / 100 := by
  have hA' := a3667_measured_tight hA
  have hX' := rxcj_measured_tight hX
  have hord := (front_ordering hA hX).1
  refine ⟨a3667_sign_decisive.1,
    rxcj_neither_decisive.1, hA'.1, hA'.2.1, hX'.1,
    hX'.2.1, hX'.2.2.1, hord, ?_⟩
  intro alpha ha0 ha1
  have hrpos : 0 < bounceOf (zOf cA qA) := by grind
  have m1 : alpha * bounceOf (zOf cA qA)
      ≤ 1 * bounceOf (zOf cA qA) :=
    Rat.mul_le_mul_of_nonneg_right ha1 (by grind)
  grind

end

end LeanPool.ColdFrontMeasured
