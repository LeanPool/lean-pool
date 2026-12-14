/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order

-- Modified by Lean Pool contributors for this port.

/-! # Subshifts and finite local constraints on groups -/

@[expose] public section

namespace MinimalSubshift

/-- Left-shift action `(g · x)(h) = x(g⁻¹ h)` of a group `G` on `A^G`
(`arXiv:2507.05474v2`, §2.2, PDF p. 8). -/
def shiftLeft {G A : Type*} [Group G] (g : G) (x : G → A) : G → A :=
  fun h => x (g⁻¹ * h)

lemma shiftLeft_one {H A : Type*} [Group H] (x : H → A) :
    shiftLeft (1 : H) x = x := by
  funext h
  simp [shiftLeft]

lemma shiftLeft_mul {H A : Type*} [Group H] (g₁ g₂ : H) (x : H → A) :
    shiftLeft (g₁ * g₂) x = shiftLeft g₁ (shiftLeft g₂ x) := by
  funext h
  simp [shiftLeft, mul_assoc]

/-- Right invariance under generators implies right invariance under their subgroup. -/
lemma apply_mul_eq_of_mem_closure {G A : Type*} [Group G] (x : G → A) {S : Set G}
    (hgen : ∀ s ∈ S, ∀ g, x (g * s) = x g) {s : G} (hs : s ∈ Subgroup.closure S) :
    ∀ g, x (g * s) = x g := by
  refine Subgroup.closure_induction hgen (fun g => by simp) ?_ ?_ hs
  · intro a b _ _ ha hb g
    rw [← mul_assoc, hb (g * a), ha g]
  · intro a _ ha g
    have h := ha (g * a⁻¹)
    rwa [inv_mul_cancel_right, eq_comm] at h

/-- For a finite support `F : Finset G` and an `F`-pattern `p : F → A`, the cylinder set
`C_p = {x ∈ A^G : x|_F = p}` (`arXiv:2507.05474v2`, §2.2, equation (2.5), PDF p. 8). -/
def cylinder {G A : Type*} (F : Finset G) (p : F → A) : Set (G → A) :=
  {x : G → A | ∀ f : F, x f.1 = p f}

/-- A subshift `X ∈ 𝒮(A^G)` is a non-empty, closed, `G`-shift-invariant subset of `A^G`
equipped with the product topology (`arXiv:2507.05474v2`, Definition 2.1 on PDF p. 6
and §2.2 on PDF p. 8). -/
def IsSubshift {G A : Type*} [Group G] [TopologicalSpace A]
    (X : Set (G → A)) : Prop :=
  X.Nonempty ∧ IsClosed X ∧ ∀ (g : G) (x : G → A), x ∈ X → shiftLeft g x ∈ X

/-- A subshift `X ∈ 𝒮(A^G)` is minimal (`X ∈ 𝒮_min(A^G)`) if it has no proper subshifts
(`arXiv:2507.05474v2`, Definition 2.5 on PDF p. 7 and §2.2 on PDF p. 8). -/
def IsMinimalSubshift {G A : Type*} [Group G] [TopologicalSpace A]
    (X : Set (G → A)) : Prop :=
  IsSubshift X ∧ ∀ (Y : Set (G → A)), IsSubshift Y → Y ⊆ X → Y = X

/-- A subshift `X ⊆ A^G` is of finite type if `X` is non-empty and there exist a finite defining
window `F : Finset G` and a collection `P : Set (F → A)` of forbidden `F`-patterns (automatically
finite whenever `A` is finite) such that `X` consists of all configurations whose `G`-shifts
avoid every `p ∈ P`. See equation (2.6) and the defining-window paragraph in §2.2 of
`arXiv:2507.05474v2` (PDF p. 9). -/
def IsSFT {G A : Type*} [Group G] (X : Set (G → A)) : Prop :=
  X.Nonempty ∧
    ∃ (F : Finset G) (P : Set (F → A)),
      X = {x : G → A | ∀ (g : G) (p : F → A), p ∈ P → shiftLeft g x ∉ cylinder F p}

/-- Question 7.18(i) (`\label{q:sofic-min-exist}`) of Doucha, Melleray, and Tsankov
(*"Dense and comeager conjugacy classes in zero-dimensional dynamics"*, `arXiv:2507.05474v2`,
Section 7.3, PDF p. 31; also Question 1 of Salo, `arXiv:2507.06599`, Section 1, PDF p. 1):
does there exist a countable non-finitely generated group `G` which admits a non-trivial,
minimal subshift of finite type over a finite discrete alphabet `A`? -/
def ExistsNonFGMinimalSFT : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Countable G),
    ¬ Group.FG G ∧
    ∃ (A : Type) (_ : Fintype A) (_ : TopologicalSpace A)
      (_ : DiscreteTopology A) (X : Set (G → A)),
      X.Nontrivial ∧ IsSFT X ∧ IsMinimalSubshift X

end MinimalSubshift
