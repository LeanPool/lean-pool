/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.FinitePartial
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-! # Basis Expansion

Support for the physical clock synchronization theorem. -/

public section
namespace C179Ax.BasisExpansion
open IntermediateField Set Finset
variable {C E F J : Type*} [Field C] [Field E] [Field F]
    [Algebra C E] [Algebra E F] [Algebra C F] [IsScalarTower C E F]
local notation "j" => algebraMap E F

omit [IsScalarTower C E F] in
/-- Two ambient-valued derivations agreeing on generators agree on the entire
simple/rational field; no stability assumption on their images. -/
theorem agree_adjoin (d e : Derivation C E F) (T : Set E) (h : ∀ t ∈ T, d t = e t)
    (x : adjoin C T) : d x.val=e x.val := by
  apply IntermediateField.adjoin_induction (motive:=fun z _ => d z=e z) _ h _ _ _ _ x.property
  · intro a; rw [d.map_algebraMap,e.map_algebraMap]
  · intro a b _ _ ha hb; rw [map_add,map_add,ha,hb]
  · intro a _ ha; rw [d.leibniz_inv,e.leibniz_inv,ha]
  · intro a b _ _ ha hb; rw [d.leibniz,e.leibniz,ha,hb]

omit [IsScalarTower C E F] in
theorem agree_total (d e : Derivation C E F) (T : Set E) (h : ∀ t ∈ T, d t = e t)
    (algebraic : ∀ x : E, IsSeparable (adjoin C T) x) : d=e := by
  apply Derivation.ext
  intro x
  exact FinitePartial.ambient_unique d e (agree_adjoin d e T h) x (algebraic x)

/-- The commutator is constructed directly, avoiding extra Lie algebra towers. -/
@[expose] def bracket (a b : Derivation C E E) : Derivation C E E :=
  Derivation.mk' (a.toLinearMap.comp b.toLinearMap - b.toLinearMap.comp a.toLinearMap) (by
    intro x y
    simp only [LinearMap.sub_apply,LinearMap.comp_apply, Derivation.coeFn_coe,
      Derivation.leibniz,smul_eq_mul,map_add]
    ring)

variable [Fintype J] [DecidableEq J]

/-- Commutativity and expansion for *every* ambient-valued derivation follow
from the Kronecker evaluations and separability over the actual generated basis. -/
theorem native_coordinates (t : J → E) (p : J → Derivation C E E)
    (atBasis : ∀ i l, p i (t l) = if i = l then 1 else 0)
    (alg : ∀ x : E, IsSeparable (adjoin C (range t)) x) :
    (∀ i l x,p i (p l x)=p l (p i x)) ∧
    ∀ (d : Derivation C E F) (a : E),d a=∑ i,d (t i)*j (p i a) := by
  classical
  have commute (i l : J) : bracket (p i) (p l)=0 := by
    apply agree_total _ _ _ _ alg
    rintro _ ⟨m,rfl⟩
    change p i (p l (t m))-p l (p i (t m))=0
    simp [atBasis,apply_ite]
  constructor
  · intro i l x
    have h := Derivation.congr_fun (commute i l) x
    exact sub_eq_zero.mp h
  · intro d
    let U : Derivation C E F := ∑ i,d (t i) • ((Algebra.linearMap E F).compDer (p i))
    have evaluate (a : E) : U a=∑ i,d (t i)*j (p i a) := by
      simp [U,smul_eq_mul,Derivation.coe_comp]
    have eqd : d=U := by
      apply agree_total _ _ _ _ alg
      rintro _ ⟨l,rfl⟩;rw [evaluate];simp [atBasis,apply_ite]
    intro a
    exact (Derivation.congr_fun eqd a).trans (evaluate a)

end C179Ax.BasisExpansion
