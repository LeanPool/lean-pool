/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Place.Defs
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Place.Value

/-! Places over a set of primes. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L]

/-- Places over S and infinity. -/
def places (S : Set Nat.Primes) : Set (Place K) :=
  {v | v.base.elim True (· ∈ S)}

variable {K} {S : Set Nat.Primes}

@[simp] lemma inf_mem_places (v : NumberField.InfinitePlace K) :
    Place.inf v ∈ places K S := trivial

@[simp] lemma fin_mem_places (v : FinPlace K) :
    Place.fin v ∈ places K S ↔ v.resPrime ∈ S := Iff.rfl

lemma Place.IsInf.mem_places {v : Place K} (hv : v.IsInf) : v ∈ places K S := by
  cases v <;> simp_all

@[simp] lemma comap_mem_places (f : K →+* L) (w : Place L) :
    w.comap f ∈ places K S ↔ w ∈ places L S := by simp [places]

lemma places_mono : Monotone (places K) := by
  rintro _ _ h (v|v) hv
  · exact inf_mem_places v
  · exact (fin_mem_places v).mpr (h ((fin_mem_places v).mp hv))

lemma places_finite (h : S.Finite) : (places K S).Finite := by
  refine ((Place.finite_base K none).union
    (h.biUnion fun p _ ↦ Place.finite_base K (some p))).subset ?_
  rintro (_|v) hv
  · exact Or.inl rfl
  · exact Or.inr (Set.mem_biUnion hv rfl)

end OAI.NumberTheory.Transcendence.Arith
