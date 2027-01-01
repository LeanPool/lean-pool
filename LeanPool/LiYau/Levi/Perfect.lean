/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Levi.Quotient

/-! # Isolating the perfect part of a bounded adjoint quotient -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau.Levi
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
local notation "Op" => E →L[ℝ] E

variable {S T : Submodule ℝ E} {p : E →L[ℝ] F} {s : F →L[ℝ] E}
variable {A : G →L[ℝ] E →L[ℝ] E} {L : E →L[ℝ] E →L[ℝ] E}
open LiYau.Rotation

variable {B : G →L[ℝ] G →L[ℝ] G} {f : G →L[ℝ] E}
variable (sk : ∀ x y, L x y = -L y x) (jac : ∀ x, Rotation.Derivation L (L x))
  (h : CompactType B) (a : Block L S T) (b : Slice S T p s)
  (ab : ∀ v ∈ S, ∀ w ∈ S, L v w ∈ T)

variable {Y : Submodule ℝ E}

/-- The span of the projected bracket values in the quotient space. -/
def derived (L : E →L[ℝ] E →L[ℝ] E) (p : E →L[ℝ] F) :=
  Submodule.span ℝ {w | ∃ x y, p (L x y) = w}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem derived_mem (x y : E) : p (L x y) ∈ derived L p :=
  Submodule.subset_span ⟨x,y,rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem derived_perfect {q : E →L[ℝ] derived L p}
    {M : derived L p →L[ℝ] derived L p →L[ℝ] derived L p}
    (j : ∀ x y, p (L x y) = (M (q x) (q y) : F)) : Perfect M := by
  let D := derived L p
  let S := Submodule.span ℝ {w | ∃ x y, M x y = w}
  have k : D ≤ S.map D.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,rfl⟩
    exact ⟨M (q x) (q y),Submodule.subset_span ⟨_,_,rfl⟩,(j x y).symm⟩
  apply top_unique
  intro v _
  obtain ⟨w,i,e⟩ := k v.property
  exact (Subtype.ext e : w = v) ▸ i

include sk jac

theorem perfect_quotient (d : Block L ⊤ Y) (u : Slice ⊤ Y p s) :
    let D := derived L p
    ∃ (q : E →L[ℝ] D) (f : D →L[ℝ] E) (B : D →L[ℝ] D →L[ℝ] D),
      CompactType B ∧ (∀ x, q (f x) = x) ∧ (∀ x y, q (L x y) = B (q x) (q y)) ∧
      (∀ y ∈ Y, q y = 0) ∧ (∀ y, q y = 0 → ∀ x, L x y ∈ Y) ∧ Lift B L f Y := by
  let D := derived L p
  let M := action L p s
  have t (x y : E) : M x (p y) = p (L x y) := u.project (d.lower x) (by trivial)
  have m (x) (w) : M x w ∈ D := derived_mem (p:=p) x (s w)
  obtain ⟨P,a,b,c⟩ := (d.slice u).projection (S:=D) (fun x v _ => m x v)
  let q := (P.comp p).codRestrict D (fun x => a (p x))
  let f := s.comp D.subtypeL
  let B := (action L q f).comp f
  have r (x : D) : q (f x) = x := by
    apply Subtype.ext
    change P (p (s x)) = x
    rw [u.cancel,b _ x.property]
  have e (x y) : (q (L x y) : F) = p (L x y) := b _ (derived_mem x y)
  have g (x y) : p (L x (f (q y))) = p (L x y) := by
    change p (L x (s (P (p y)))) = _
    rw [← t,u.cancel]
    exact (c x (p y)).trans ((b _ (m x _)).trans (t x y))
  have j (x y) : q (L x y) = B (q x) (q y) := by
    change q (L x y) = q (L (f (q x)) (f (q y)))
    apply Subtype.ext
    rw [e,e,g,sk (f (q x)) y,map_neg,g,sk y x,map_neg,neg_neg]
  have z (y) (i : y ∈ Y) : q y = 0 := by
    apply Subtype.ext
    change P (p y) = 0
    rw [u.kills _ i,map_zero]
  have w : Perfect B := derived_perfect (q:=q) (fun x y => by rw [← j,e])
  refine ⟨q,f,B,quotient_type r j w (d.map_bound z) sk jac,r,j,z,fun y i x => ?_,fun x y => ?_⟩
  · apply u.ker (by trivial)
    rw [← g x y,i,map_zero,map_zero,map_zero]
  have l : p (L (f x) (f y)) = (B x y : F) := (e _ _).symm
  change L (f x) (f y) - s (B x y) ∈ Y
  rw [← l]
  exact u.error _ (by trivial)

end
end LiYau.Levi
