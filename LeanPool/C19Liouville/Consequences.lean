/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Liouville.Native
public import LeanPool.C19Core.Reversal

/-! # Finite-time native volume and measurable event consequences -/

@[expose] public section

namespace Liouville

open LeanDirac MeasureTheory

noncomputable section

variable {S E : Type} [Fintype S] [Fintype E]
variable (h : ℝ) (bond : E → Bond S)

/-- The inverse of one complete native two-layer update. -/
def nativePairInverse (z : Coord S × Coord S) : Coord S × Coord S :=
  (encode (LeanGauge.advance h bond (decode z.2) (decode z.1)), z.1)

theorem nativePairStep_inverse_left (z : Coord S × Coord S) :
    nativePairStep h bond (nativePairInverse h bond z) = z := by
  rcases z with ⟨q, r⟩
  simp [nativePairStep, nativePairInverse, decode_encode, encode_decode,
    LeanGauge.advance_reverse]

theorem nativePairStep_inverse_right (z : Coord S × Coord S) :
    nativePairInverse h bond (nativePairStep h bond z) = z := by
  rcases z with ⟨p, q⟩
  simp [nativePairStep, nativePairInverse, decode_encode, encode_decode,
    LeanGauge.advance_reverse]

theorem nativePairStep_bijective : Function.Bijective (nativePairStep h bond) := by
  constructor
  · exact Function.LeftInverse.injective (nativePairStep_inverse_right h bond)
  · exact Function.RightInverse.surjective (nativePairStep_inverse_left h bond)

/-- The Liouville property holds after any finite number of native updates. -/
theorem nativePairStep_iterate_measurePreserving (n : ℕ) :
    MeasurePreserving ((nativePairStep h bond)^[n])
      ((volume : Measure (Coord S)).prod volume)
      ((volume : Measure (Coord S)).prod volume) := by
  induction n with
  | zero => simpa using (MeasurePreserving.id
      ((volume : Measure (Coord S)).prod volume))
  | succ n ih =>
      simpa [Function.iterate_succ] using
        ih.comp (nativePairStep_measurePreserving h bond)

/-- Every measurable phase-space event has exactly the same volume under
the preimage of one native update. -/
theorem nativePairStep_preimage_volume (A : Set (Coord S × Coord S))
    (hA : MeasurableSet A) :
    ((volume : Measure (Coord S)).prod volume)
        ((nativePairStep h bond) ⁻¹' A) =
      ((volume : Measure (Coord S)).prod volume) A :=
  (nativePairStep_measurePreserving h bond).measure_preimage hA.nullMeasurableSet

/-- The same measurable-event statement holds at every finite time layer. -/
theorem nativePairStep_iterate_preimage_volume (n : ℕ)
    (A : Set (Coord S × Coord S)) (hA : MeasurableSet A) :
    ((volume : Measure (Coord S)).prod volume)
        (((nativePairStep h bond)^[n]) ⁻¹' A) =
      ((volume : Measure (Coord S)).prod volume) A :=
  (nativePairStep_iterate_measurePreserving h bond n).measure_preimage hA.nullMeasurableSet

/-- Apply the generic finite theorem to the canonical directed 19-point
face-and-edge geometry. Its bond map is taken from C19Core. -/
theorem c19_pair_volume {S : Type} [Fintype S] (geometry : C19Lattice S)
    (h : ℝ) :
    MeasurePreserving (nativePairStep h (c19Bond geometry))
      ((volume : Measure (Coord S)).prod volume)
      ((volume : Measure (Coord S)).prod volume) :=
  nativePairStep_measurePreserving h (c19Bond geometry)

theorem c19_iterate_volume {S : Type} [Fintype S] (geometry : C19Lattice S)
    (h : ℝ) (n : ℕ) :
    MeasurePreserving ((nativePairStep h (c19Bond geometry))^[n])
      ((volume : Measure (Coord S)).prod volume)
      ((volume : Measure (Coord S)).prod volume) :=
  nativePairStep_iterate_measurePreserving h (c19Bond geometry) n

end
end Liouville
