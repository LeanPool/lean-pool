/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.Chord.IntervalCheck

/-!
# Symmetries of the free-weight certificates

Three changes of a certificate keep it valid, with no new check:

- `swapEnds`: the chord's two ends trade places, the chord's share given to
  the start becomes `1 - split`; the vectors are the same, relabelled.
- `mirror`: the weights of the rotations by 20° and 220° trade places and the
  split becomes `1 - split`; each vector is reflected across the vertical axis
  and relabelled (start ↔ end, 190° ↔ 350°, 250° ↔ 290°). A reflection keeps
  every norm.
- `reverse`: the same weights, the order read backwards. The vectors sum to
  zero, so the partial sums backwards are the opposites of the partial sums
  forwards.

They generate a group of eight elements (`Entry.orbit`). The orders of the
rotation argument fall into 48 orbits: 6 of tight orders, 42 with a single
checked certificate each.
-/

@[expose] public section


namespace BellmanForest.Chord

/-- Partial sums within `radius` read backwards. -/
theorem FreeCertificate.reverse {vectors : Fin 6 → ℂ} {radius : ℝ}
    (certificate : FreeCertificate vectors radius) :
    FreeCertificate (vectors ∘ Fin.rev) radius := by
  have total := certificate.balanced
  rw [Fin.sum_univ_six] at total
  have opposite {vector : ℂ} (inside : WithinRadius radius vector) :
      WithinRadius radius (-vector) := by
    unfold WithinRadius at *
    simpa only [Complex.neg_re, Complex.neg_im, neg_mul_neg] using inside
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_six]
    change vectors 5 + vectors 4 + vectors 3 + vectors 2 + vectors 1 + vectors 0 = 0
    linear_combination total
  · change WithinRadius radius (vectors 5)
    rw [show vectors 5 = -(vectors 0 + vectors 1 + vectors 2 + vectors 3 + vectors 4) by
      linear_combination total]
    exact opposite certificate.fifth
  · change WithinRadius radius (vectors 5 + vectors 4)
    rw [show vectors 5 + vectors 4 = -(vectors 0 + vectors 1 + vectors 2 + vectors 3) by
      linear_combination total]
    exact opposite certificate.fourth
  · change WithinRadius radius (vectors 5 + vectors 4 + vectors 3)
    rw [show vectors 5 + vectors 4 + vectors 3 = -(vectors 0 + vectors 1 + vectors 2) by
      linear_combination total]
    exact opposite certificate.third
  · change WithinRadius radius (vectors 5 + vectors 4 + vectors 3 + vectors 2)
    rw [show vectors 5 + vectors 4 + vectors 3 + vectors 2 = -(vectors 0 + vectors 1) by
      linear_combination total]
    exact opposite certificate.second
  · change WithinRadius radius (vectors 5 + vectors 4 + vectors 3 + vectors 2 + vectors 1)
    rw [show vectors 5 + vectors 4 + vectors 3 + vectors 2 + vectors 1 = -vectors 0 by
      linear_combination total]
    exact opposite certificate.first

/-- Reflection across the vertical axis. -/
def reflect (vector : ℂ) : ℂ := ⟨-vector.re, vector.im⟩

theorem reflect_add (first second : ℂ) :
    reflect (first + second) = reflect first + reflect second := by
  apply Complex.ext <;> simp [reflect, add_comm]

theorem withinRadius_reflect {radius : ℝ} {vector : ℂ} (inside : WithinRadius radius vector) :
    WithinRadius radius (reflect vector) := by
  unfold WithinRadius reflect at *
  simpa only [neg_mul_neg] using inside

/-- Partial sums within `radius` reflected. -/
theorem FreeCertificate.reflect {vectors : Fin 6 → ℂ} {radius : ℝ}
    (certificate : FreeCertificate vectors radius) :
    FreeCertificate (reflect ∘ vectors) radius := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have total := certificate.balanced
    rw [Fin.sum_univ_six] at total ⊢
    simp only [Function.comp_apply, ← reflect_add, total]
    apply Complex.ext <;> simp [BellmanForest.Chord.reflect]
  · exact withinRadius_reflect certificate.first
  · simpa only [Function.comp_apply, ← reflect_add] using withinRadius_reflect certificate.second
  · simpa only [Function.comp_apply, ← reflect_add] using withinRadius_reflect certificate.third
  · simpa only [Function.comp_apply, ← reflect_add] using withinRadius_reflect certificate.fourth
  · simpa only [Function.comp_apply, ← reflect_add] using withinRadius_reflect certificate.fifth

/-- Chord start ↔ chord end. -/
def swapLabel : Fin 6 → Fin 6 := ![4, 1, 2, 3, 0, 5]

/-- Start ↔ end, 190° ↔ 350°, 250° ↔ 290°. -/
def mirrorLabel : Fin 6 → Fin 6 := ![4, 5, 3, 2, 0, 1]

theorem swapLabel_involutive : Function.Involutive swapLabel := by
  intro index
  fin_cases index <;> rfl

theorem mirrorLabel_involutive : Function.Involutive mirrorLabel := by
  intro index
  fin_cases index <;> rfl

theorem rev_involutive : Function.Involutive (Fin.rev : Fin 6 → Fin 6) := Fin.rev_rev

namespace Entry

variable (entry : Entry)

/-- Transport a certificate by exchanging the ends of the chord. -/
def swapEnds : Entry :=
  ⟨swapLabel ∘ entry.order, entry.left, entry.base, entry.right, 1 - entry.split⟩

/-- Transport a certificate by reflecting the frame across the chord normal. -/
def mirror : Entry :=
  ⟨mirrorLabel ∘ entry.order, entry.right, entry.base, entry.left, 1 - entry.split⟩

/-- Transport a certificate by reversing the visiting order. -/
def reverse : Entry := ⟨entry.order ∘ Fin.rev, entry.left, entry.base, entry.right, entry.split⟩

/-- The eight images of an entry under the three symmetries. -/
def orbit : List Entry :=
  [entry, entry.reverse, entry.swapEnds, entry.swapEnds.reverse, entry.mirror,
    entry.mirror.reverse, entry.mirror.swapEnds, entry.mirror.swapEnds.reverse]

theorem vectors_swapEnds (index : Fin 6) :
    entry.swapEnds.weights.vectors (swapLabel index) = entry.weights.vectors index := by
  fin_cases index <;>
    simp only [swapEnds, weights, swapLabel, FreeWeights.vectors, FreeWeights.chordShare,
      FreeWeights.share190, FreeWeights.share350, Fin.isValue] <;>
    apply Complex.ext <;> push_cast <;> ring

theorem vectors_mirror (index : Fin 6) :
    entry.mirror.weights.vectors (mirrorLabel index) = reflect (entry.weights.vectors index) := by
  fin_cases index <;>
    simp only [mirror, weights, mirrorLabel, FreeWeights.vectors, FreeWeights.chordShare,
      FreeWeights.share190, FreeWeights.share350, reflect, Fin.isValue] <;>
    apply Complex.ext <;> push_cast <;> ring

theorem total_mirror : entry.mirror.total = entry.total := by
  simp only [total, mirror]
  ring

variable {entry}

theorem Valid.swapEnds (valid : entry.Valid) : entry.swapEnds.Valid := by
  refine ⟨valid.leftNonneg, valid.baseNonneg, valid.rightNonneg, valid.positive,
    swapLabel_involutive.bijective.comp valid.bijective, ?_⟩
  have same : entry.swapEnds.weights.vectors ∘ entry.swapEnds.order =
      entry.weights.vectors ∘ entry.order := by
    funext position
    exact entry.vectors_swapEnds (entry.order position)
  rw [same]
  exact valid.certificate

theorem Valid.mirror (valid : entry.Valid) : entry.mirror.Valid := by
  refine ⟨valid.rightNonneg, valid.baseNonneg, valid.leftNonneg,
    entry.total_mirror ▸ valid.positive, mirrorLabel_involutive.bijective.comp valid.bijective, ?_⟩
  have same : entry.mirror.weights.vectors ∘ entry.mirror.order =
      reflect ∘ (entry.weights.vectors ∘ entry.order) := by
    funext position
    exact entry.vectors_mirror (entry.order position)
  have radiusEq : entry.mirror.radius = entry.radius := by
    simp only [radius, total_mirror]
  rw [same, radiusEq]
  exact valid.certificate.reflect

theorem Valid.reverse (valid : entry.Valid) : entry.reverse.Valid :=
  ⟨valid.leftNonneg, valid.baseNonneg, valid.rightNonneg, valid.positive,
    valid.bijective.comp rev_involutive.bijective, valid.certificate.reverse⟩

theorem Valid.orbit (valid : entry.Valid) {image : Entry} (member : image ∈ entry.orbit) :
    image.Valid := by
  simp only [Entry.orbit, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact valid
  · exact valid.reverse
  · exact valid.swapEnds
  · exact valid.swapEnds.reverse
  · exact valid.mirror
  · exact valid.mirror.reverse
  · exact valid.mirror.swapEnds
  · exact valid.mirror.swapEnds.reverse

end Entry

end BellmanForest.Chord
