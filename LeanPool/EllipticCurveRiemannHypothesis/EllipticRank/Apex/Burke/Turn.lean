/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Burke.Geom

/-! # Stable turns of state maps -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
open Die Finset

variable {I : Type} [Fintype I] {A : I → ℝ}

open scoped Classical in
/-- The type of states, functions `I → ℕ`. -/
abbrev State (I : Type) := I → ℕ

open scoped Classical in
/-- Permutation preserving geometric weights. -/
def Stable (A : I → ℝ) (f : State I → State I) :=
  Function.Bijective f ∧ ∀ z, (iid A).w (f z) = (iid A).w z

open scoped Classical in
theorem Stable.id (A : I → ℝ) : Stable A id :=
  ⟨Function.bijective_id,fun _ => rfl⟩

open scoped Classical in
theorem Stable.comp {f g} (hf : Stable A f) (hg : Stable A g) : Stable A (f ∘ g) :=
  ⟨hf.1.comp hg.1,fun _ => (hf.2 _).trans (hg.2 _)⟩

open scoped Classical in
theorem Stable.mean {f} (h : Stable A f) {v : State I → ℝ} {a : ℝ}
    (hv : (iid A).Mean v a) : (iid A).Mean (fun z => v (f z)) a :=
  Die.pull (Equiv.ofBijective f h.1) (fun z => (h.2 z).symm) hv

section
variable {I : Type} (i j k : I)

open scoped Classical in
/-- Exchange common minimum on `i,j` with `k`. -/
def turn (z : State I) (t : I) : ℕ :=
  if t=i ∨ t=j then z t - min (z i) (z j) + z k
  else if t=k then min (z i) (z j) else z t

end

open scoped Classical in
/-- Turn preserves full product law if minimum has distribution
matching that at k. Indeed involution, preserves sums of entries
i+k and j+k, so preserves weights. -/
theorem stable_turn {i j k : I} (h : ratio (A k) = ratio (A i) * ratio (A j))
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) : Stable A (turn i j k) := by
  constructor
  · apply Function.Involutive.bijective
    intro z
    ext t
    simp only [turn,b.symm,c.symm]
    by_cases e : t=i
    · rw [e]; simp; omega
    by_cases e' : t=j
    · rw [e']; simp; omega
    simp only [e, e', or_self, ↓reduceIte, true_or, or_true, Nat.add_min_add_right]
    split <;> subst_vars <;> omega
  intro z
  simp only [iid,Die.pi,Function.comp_apply, geom, prod_mul_distrib]
  congr 1
  let s : Finset I := {i,j,k}
  rw [←prod_mul_prod_compl s, ← prod_mul_prod_compl s (fun t => ratio (A t)^z t)]
  congr 1
  · simp only [s,prod_insert (show i ∉ ({j,k} : Finset I) by simp [a,b]),
      prod_insert (show j ∉ ({k} : Finset I) by simp [c]),prod_singleton,h,mul_pow]
    have ei : turn i j k z i + turn i j k z k = z i + z k := by
      simp [turn,b.symm,c.symm]; omega
    have ej : turn i j k z j + turn i j k z k = z j + z k := by
      simp [turn,b.symm,c.symm]; omega
    calc
      _ = ratio (A i) ^ (turn i j k z i + turn i j k z k) *
          ratio (A j) ^ (turn i j k z j + turn i j k z k) := by ring
      _ = _ := by rw [ei,ej]; ring
  · refine prod_congr rfl fun t ht => ?_
    simp [s] at ht
    simp [turn,ht]

end Burke
end OAI.NumberTheory.EllipticRank.Apex
