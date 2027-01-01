/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Lie.CartanExists
public import LeanPool.LiYau.Levi.Correct
public import LeanPool.LiYau.JordanCartan

/-! # Centralizing lifts of the abelian part of the bounded quotient -/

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

variable {B : G →L[ℝ] G →L[ℝ] G} {M : G →L[ℝ] F →L[ℝ] F}
open ContinuousLinearMap

variable {f : G →L[ℝ] E} {q : E →L[ℝ] G} {Y : Submodule ℝ E}
    {V : ℕ → Submodule ℝ E} {n : ℕ}
variable (d : Section L Y B q f) (z : Flag L Y V n)

/-- Kernel elements annihilated by the bracket with the chosen lift. -/
def central (L : E →L[ℝ] E →L[ℝ] E) (q : E →L[ℝ] G) (f : G →L[ℝ] E) :
    Submodule ℝ E where
  carrier := {x | q x = 0 ∧ ∀ v, L (f v) x = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨i,j⟩ ⟨k,l⟩
    simp [i,k,j,l]
  smul_mem' := by
    rintro t x ⟨i,j⟩
    simp [i,j]

include d z in
theorem central_cover (x : E) (i : q x = 0) : ∃ w ∈ central L q f, x-w ∈ Y := by
  obtain ⟨y,j,e⟩ := (d.bounded z).reduce Y (fun u => z.quotient.lower (f u))
    (x:=x) (fun u => d.radical x i (f u))
  have a := d.kills _ j
  rw [map_sub,i,sub_zero] at a
  exact ⟨y,⟨a,e⟩,by simpa using Y.neg_mem j⟩

omit [FiniteDimensional ℝ G] [FiniteDimensional ℝ E] in
include d z in
theorem central_lie (x) (i : x ∈ central L q f) (y) (j : y ∈ central L q f) :
    L x y ∈ central L q f := by
  refine ⟨by rw [d.project,i.1];simp,fun v => ?_⟩
  rw [z.jacobi _ _ _,i.2,j.2]
  simp

open LieAlgebra

theorem cartan_inside (sk : ∀ x y, L x y = -L y x)
    (jac : ∀ x, Rotation.Derivation L (L x)) {C : Submodule ℝ E}
    (c : ∀ x ∈ C, ∀ y ∈ C, L x y ∈ C) :
    ∃ U : Submodule ℝ E, U ≤ C ∧ (∀ x ∈ C, ∃ w ∈ U, ∃ y ∈ C, ∃ v ∈ C, w + L y v = x) ∧
      ∀ v ∈ U, ∀ w ∈ U, L v w ∈ U ∧ ∃ n : ℕ, (L v^n) w = 0 := by
  let : LieRing E := {
    bracket := fun x y => L x y
    add_lie := fun x y z => by change L (x+y) z = _;rw [map_add];rfl
    lie_add := fun x y z => map_add (L x) y z
    lie_self := fun x => by
      change L x x = 0
      have e : (2:ℝ) • L x x = 0 := by rw [two_smul,add_eq_zero_iff_eq_neg];exact sk _ _
      exact (smul_eq_zero.mp e).resolve_left (by norm_num)
    leibniz_lie := jac }
  let : LieAlgebra ℝ E := { lie_smul := fun t x y => map_smul (L x) t y }
  let J : LieSubalgebra ℝ E := { toSubmodule := C, lie_mem' := fun i j => c _ i _ j }
  obtain ⟨x,h⟩ := exists_isCartanSubalgebra_engel ℝ J
  let H := LieSubalgebra.engel ℝ x
  let U := H.toSubmodule.map J.toSubmodule.subtype
  refine ⟨U,?_,?_,?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  · intro y i
    obtain ⟨w,j,v,e⟩ := Jordan.engel_cover x (⟨y,i⟩:J)
    exact ⟨w,⟨w,j,rfl⟩,x,x.property,v,v.property,congrArg Subtype.val e⟩
  rintro _ ⟨v,i,rfl⟩ _ ⟨w,j,rfl⟩
  obtain ⟨m,e⟩ := Jordan.cartan_action H (v:=v) (w:=w) i j
  have b (k : ℕ) : (L v ^ k) w = (((ad ℝ J v)^k) w : J).val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih]
      rfl
  refine ⟨⟨⁅(show J from v),(show J from w)⁆,H.lie_mem i j,rfl⟩,m,?_⟩
  exact (b m).trans (congrArg Subtype.val e)


include d z in
theorem central_cartan :
    ∃ U : Submodule ℝ E, U ≤ central L q f ∧
      (∀ x, q x = 0 → x ∈ U ⊔ Y) ∧
      ∀ v ∈ U, ∀ w ∈ U, L v w ∈ U ∧ ∃ n : ℕ, (L v^n) w = 0 := by
  obtain ⟨U,u,b,c⟩ := cartan_inside z.skew z.jacobi (central_lie d z)
  refine ⟨U,u,fun x i => ?_,c⟩
  obtain ⟨w,j,l⟩ := central_cover d z x i
  obtain ⟨a,g,y,_,v,k,e⟩ := b w j
  have t := Y.add_mem (d.radical v k.1 y) l
  exact Submodule.mem_sup.mpr ⟨a,g,_,t,by rw [← add_assoc,e];abel⟩

end
end LiYau.Levi
