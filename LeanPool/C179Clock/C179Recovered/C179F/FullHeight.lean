/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179F.AllPrimePhysical

/-! # Full Height

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179F
open C179 A62U5.RoundTwo UpperHalfPlane IntermediateField Polynomial
open scoped UpperHalfPlane
noncomputable section
theorem physical_all (u : ℍ) (w : Cell → ℍ) (hw : Function.Injective w)
    (hx : transverse w u.re) (tr : Transcendental (constants w u.re) (u.im : ℂ)) :
    Nonempty (SignChart (fun k => dist u (w k)) 1) ∧
    ∀ q, 0<q → RootInput (fun k => dist u (w k)) q := by
  let F := constants w u.re
  let h (i : HC) : F := ⟨hi w u.re i, Subfield.subset_closure (Or.inl (Or.inl (Or.inl ⟨i,rfl⟩)))⟩
  let l (i : HC) : F := ⟨lo w u.re i, Subfield.subset_closure (Or.inl (Or.inl (Or.inr ⟨i,rfl⟩)))⟩
  let c (i : HC) : F := ⟨weight w i, Subfield.subset_closure (Or.inl (Or.inr ⟨i,rfl⟩))⟩
  have cn (i) : c i ≠ 0 := fun e => weight_nz w i (congrArg Subtype.val e)
  have hn (i) : h i ≠ 0 := fun e => private_nz hx i (congrArg Subtype.val e)
  have inj : Function.Injective h := fun i j e => private_hi hw hx (congrArg Subtype.val e)
  have dis (i j) : h i ≠ l j := fun e => private_apart hx i j (congrArg Subtype.val e)
  let B := RatFunc F
  let ae := heightRatEquiv (u.im:ℂ) tr
  let f : B →+* ℂ := (IntermediateField.adjoin F {(u.im:ℂ)}).val.toRingHom.comp ae.toRingHom
  let : Algebra B ℂ := f.toAlgebra
  let D := quadCell h l c
  have physical (i) : algebraMap B ℂ (D i) = halfRad (fun j => dist u (w j)) i := by
    change f (quadCell h l c i) = _
    unfold quadCell
    simp only [map_div₀]
    change (ae (algebraMap _ _ _) : ℂ) / (ae (algebraMap _ _ _) : ℂ) = _
    have ep (p : F[X]) : ae (algebraMap F[X] B p)=aeval (AdjoinSimple.gen F (u.im:ℂ)) p :=
      heightRatEquiv_algebraMap _ tr p
    rw [ep,ep]; simp only [map_mul,map_sub,aeval_C,aeval_X]
    exact factor_physical u w i
  have dn := quadCell_ne h l c cn
  have dt := private_simple_detects _ dn (private_quad_orders h l c cn hn inj dis) Nat.prime_two
  refine ⟨⟨signOfHalf _ D physical dn dt⟩,?_⟩
  intro q hq
  let z : F := ⟨phase q,Subfield.subset_closure (Or.inr ⟨q,rfl⟩)⟩
  have prim : IsPrimitiveRoot z q :=
    (show IsPrimitiveRoot (F.subtype z) q from Complex.isPrimitiveRoot_exp q
      hq.ne').of_map_of_injective F.subtype_injective
  apply full_root F (u.im:ℂ) (Complex.ofReal_ne_zero.mpr u.im_ne_zero) tr _ h l c cn
    (factor_physical u w) (fun b => (ae b).property) D dn dt physical hq (algebraMap F B z)
    (prim.map_of_injective (algebraMap F B).injective)
end
end C179F
