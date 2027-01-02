/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Panel

/-! # Membership in the output of a pack of pieces -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing

namespace Pack

variable {e : Env} {S : Stock e.d} (M : Pack e S)

open scoped Classical in
theorem out_good : M.out.Good where
  x := by rintro x y z ⟨k,h⟩; exact Set.mem_iUnion.mpr ⟨k,(M.good k).x h⟩
  y := by rintro x y z ⟨k,h⟩; exact Set.mem_iUnion.mpr ⟨k,(M.good k).y h⟩
  z := by rintro x y z ⟨k,h⟩; exact Set.mem_iUnion.mpr ⟨k,(M.good k).z h⟩
  tags := by rintro x y z ⟨k,h⟩; exact (M.good k).tags h

open scoped Classical in
theorem out_iff_x {x y z k} (hx : x ∈ (M.P k).xs) :
    M.out.edge x y z ↔ (M.P k).edge x y z :=
  ⟨by
    rintro ⟨k',h⟩
    cases M.split.x hx ((M.good k').x h)
    exact h, fun h => ⟨_,h⟩⟩

open scoped Classical in
theorem out_iff_y {x y z k} (hy : y ∈ (M.P k).ys) :
    M.out.edge x y z ↔ (M.P k).edge x y z :=
  ⟨by
    rintro ⟨k',h⟩
    cases M.split.y hy ((M.good k').y h)
    exact h, fun h => ⟨_,h⟩⟩

open scoped Classical in
theorem out_iff_z {x y z k} (hz : z ∈ (M.P k).zs) :
    M.out.edge x y z ↔ (M.P k).edge x y z :=
  ⟨by
    rintro ⟨k',h⟩
    cases M.split.z hz ((M.good k').z h)
    exact h, fun h => ⟨_,h⟩⟩

end Pack

namespace Piece

variable {e : Env} {S : Stock e.d}

open scoped Classical in
theorem Packed.good {P : Piece S} (h : P.Packed e) : P.Good := by
  obtain ⟨M,rfl⟩ := h
  exact M.out_good

open scoped Classical in
theorem packed {P : Piece S} (hp : P.Good) (A : Panel e S) (ha : A.Valid P) :
    P.Packed e := by
  refine ⟨{
    K := Unit
    P := fun _ => P
    split := by constructor <;> intros <;> exact Subsingleton.elim _ _
    good := fun _ => hp
    A := fun _ => A
    valid := fun _ => ha
  }, ?_⟩
  ext <;> simp [Pack.out, union]

open scoped Classical in
theorem Packed.union {K : Type} [Finite K] {P : K → Piece S}
    (hp : ∀ k, (P k).Packed e) (hs : Split P) : (Piece.union P).Packed e := by
  choose M h using hp
  have he : P = fun k => (M k).out := funext h
  rw [he] at hs ⊢
  refine ⟨{
    K := (k : K) × (M k).K
    P := fun i => (M i.1).P i.2
    split := { x := ?_, y := ?_, z := ?_ }
    good := fun i => (M i.1).good i.2
    A := fun i => (M i.1).A i.2
    valid := fun i => (M i.1).valid i.2
  }, ?_⟩
  · rintro ⟨k,i⟩ ⟨l,j⟩ x h₁ h₂
    have hk : k = l := hs.x (Set.mem_iUnion.mpr ⟨i,h₁⟩) (Set.mem_iUnion.mpr ⟨j,h₂⟩)
    subst l
    exact congrArg _ ((M k).split.x h₁ h₂)
  · rintro ⟨k,i⟩ ⟨l,j⟩ y h₁ h₂
    have hk : k = l := hs.y (Set.mem_iUnion.mpr ⟨i,h₁⟩) (Set.mem_iUnion.mpr ⟨j,h₂⟩)
    subst l
    exact congrArg _ ((M k).split.y h₁ h₂)
  · rintro ⟨k,i⟩ ⟨l,j⟩ z h₁ h₂
    have hk : k = l := hs.z (Set.mem_iUnion.mpr ⟨i,h₁⟩) (Set.mem_iUnion.mpr ⟨j,h₂⟩)
    subst l
    exact congrArg _ ((M k).split.z h₁ h₂)
  · ext <;> simp [Piece.union, Pack.out]

end Piece
end OAI.NumberTheory.EllipticRank.Housing
