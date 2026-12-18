/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.Factor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Coordinates of a single abelian quotient

The rational section need only split the linear coordinate map.
It is never required to be a group homomorphism. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law Chowla.Sieve

variable {G ι : Type*} [Group G]

/-- A quotient chart on a pair of subgroups of the trajectory group. -/
structure Layer (U V : Subgroup G) (ι : Type*) where
  /-- Additive quotient coordinates on the larger subgroup. -/
  proj : G → ι → ℝ
  /-- Section selecting an element with the prescribed quotient coordinates. -/
  lift : (ι → ℝ) → G
  mul : ∀ g ∈ U, ∀ h ∈ U, proj (g * h) = proj g + proj h
  kernel : ∀ g ∈ U, proj g = 0 ↔ g ∈ V
  mem : ∀ x, lift x ∈ U
  split : ∀ x, proj (lift x) = x

variable {B U V : Subgroup G} {L : Action G} {p : ℕ}

namespace Layer

variable (A : Layer U V ι)

lemma one : A.proj 1 = 0 := (A.kernel 1 U.one_mem).mpr V.one_mem

lemma inv {g : G} (hg : g ∈ U) : A.proj g⁻¹ = -A.proj g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← A.mul _ (U.inv_mem hg) _ hg, inv_mul_cancel, A.one]

lemma rem_mem {a g r : G} (ha : a ∈ U) (hg : g ∈ U) (hr : r ∈ U) :
    rem g (a, r) ∈ U :=
  U.mul_mem (U.mul_mem (U.inv_mem ha) hg) (U.inv_mem hr)

lemma proj_rem {a g r : G} (ha : a ∈ U) (hg : g ∈ U) (hr : r ∈ U) :
    A.proj (rem g (a, r)) = -A.proj a + A.proj g + -A.proj r := by
  rw [show rem g (a, r) = a⁻¹ * g * r⁻¹ from rfl, A.mul _ (U.mul_mem (U.inv_mem ha) hg)
    _ (U.inv_mem hr), A.mul _ (U.inv_mem ha) _ hg, A.inv ha, A.inv hr]

lemma rem_iff {a g r : G} (ha : a ∈ U) (hg : g ∈ U) (hr : r ∈ U) :
    rem g (a, r) ∈ V ↔ A.proj g = A.proj a + A.proj r := by
  rw [← A.kernel _ (rem_mem ha hg hr), A.proj_rem ha hg hr]
  constructor
  · intro h
    have h' := congrArg (fun x => A.proj a + x + A.proj r) h
    simpa only [add_zero] using (show A.proj g = A.proj a + 0 + A.proj r from
      Eq.trans (by abel) h')
  · intro h
    rw [h]
    abel

/-- Two lifted factors whose projections sum to the projection of `g`. -/
def candidates (g : G) (r : ι → ℝ) : G × G := (A.lift (A.proj g - r), A.lift r)

lemma candidate_mem {g : G} (hg : g ∈ U) (r : ι → ℝ) :
    rem g (A.candidates g r) ∈ V := by
  rw [candidates, A.rem_iff (A.mem _) hg (A.mem _), A.split, A.split, sub_add_cancel]

/-- The local residue lies in the next subgroup as soon as the two
new factors have precisely the prescribed projection. -/
lemma residue {l : G →* G} {f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hU : ∀ g ∈ U, l g ∈ U) (hl : ∀ g ∈ U, A.proj (l g) = f (A.proj g))
    {x y : ι → ℝ} {a r : G}
    (ha : a ∈ U) (hr : r ∈ U) (hx : f x = A.proj a) (hy : f y = A.proj r) :
    (l (A.lift x))⁻¹ * a ∈ V ∧ r * (l (A.lift y))⁻¹ ∈ V := by
  have hsx := hU _ (A.mem x)
  have hsy := hU _ (A.mem y)
  constructor
  · rw [← A.kernel _ (U.mul_mem (U.inv_mem hsx) ha), A.mul _ (U.inv_mem hsx) _ ha,
      A.inv hsx, hl _ (A.mem x), A.split, hx, neg_add_cancel]
  · rw [← A.kernel _ (U.mul_mem hr (U.inv_mem hsy)), A.mul _ hr _ (U.inv_mem hsy),
      A.inv hsy, hl _ (A.mem y), A.split, hy, add_neg_cancel]

end Layer

end Chowla.Transport
