/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Place
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.North.Pole

/-! # Embeddings of number fields and orbit labels at primes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField

open North
open scoped Topology

/-! Embeddings of number fields in the algebraic closure, and
specification for the orbit labels at primes. -/

open scoped Classical in
/-- The embeddings of `K` into the fixed algebraic closure `QB`. -/
def Emb (K : Type) [Field K] := K →+* QB

namespace Emb

variable {K L M : Type} [Field K] [Field L] [Field M]

open scoped Classical in
instance : FunLike (Emb K) K QB := inferInstanceAs (FunLike (K →+* QB) K QB)
open scoped Classical in
instance : RingHomClass (Emb K) K QB := inferInstanceAs (RingHomClass (K →+* QB) K QB)

open scoped Classical in
/-- As a ring hom. -/
def hom (a : Emb K) : K →+* QB := a

open scoped Classical in
@[simp] lemma hom_apply (a : Emb K) (x : K) : a.hom x = a x := rfl
open scoped Classical in
lemma injective (a : Emb K) : Function.Injective a := a.hom.injective

open scoped Classical in
@[ext] lemma ext {a b : Emb K} (h : ∀ x, a x = b x) : a = b := DFunLike.ext _ _ h

open scoped Classical in
/-- The restriction of an embedding of `L` to `K` along `f : K →+* L`. -/
def comp (a : Emb L) (f : K →+* L) : Emb K := a.hom.comp f

open scoped Classical in
@[simp] lemma comp_apply (a : Emb L) (f : K →+* L) (x : K) : a.comp f x = a (f x) := rfl

open scoped Classical in
instance : MulAction GQ (Emb K) where
  smul g a := g.toAlgHom.toRingHom.comp a.hom
  one_smul _ := ext fun _ ↦ rfl
  mul_smul _ _ _ := ext fun _ ↦ rfl

open scoped Classical in
@[simp] lemma smul_apply (g : GQ) (a : Emb K) (x : K) : (g • a) x = g (a x) := rfl

open scoped Classical in
lemma smul_comp (g : GQ) (a : Emb L) (f : K →+* L) :
    (g • a).comp f = g • a.comp f := rfl

open scoped Classical in
/-- The equivalence between `Emb K` and `ℚ`-algebra homomorphisms `K →ₐ[ℚ] QB`. -/
def alg [CharZero K] : Emb K ≃ (K →ₐ[ℚ] QB) := RingHom.equivRatAlgHom K QB
open scoped Classical in
@[simp] lemma alg_apply [CharZero K] (a : Emb K) (x : K) : alg a x = a x := rfl

variable [NumberField K]

open scoped Classical in
instance : Fintype (Emb K) := Fintype.ofEquiv _ alg.symm

open scoped Classical in
lemma card (K : Type) [Field K] [NumberField K] :
    Fintype.card (Emb K) = Module.finrank ℚ K :=
  (Fintype.card_congr alg).trans (AlgHom.card ..)

open scoped Classical in
instance : Nonempty (Emb K) := Fintype.card_pos_iff.mp (by rw [card]; exact Module.finrank_pos)

open scoped Classical in
lemma trans (a b : Emb K) : ∃ g : GQ, g • a = b := by
  let := a.hom.toAlgebra
  exact ⟨AlgEquiv.ofBijective ((alg b).liftNormal QB) (AlgHom.normal_bijective ℚ QB QB _),
    ext ((alg b).liftNormal_commutes QB)⟩

open scoped Classical in
lemma extend [NumberField L] (a : Emb K) (f : K →+* L) : ∃ b : Emb L, b.comp f = a := by
  obtain ⟨b⟩ := (inferInstance : Nonempty (Emb L))
  obtain ⟨g,h⟩ := trans (b.comp f) a
  exact ⟨g • b,h⟩

open scoped Classical in
lemma generator (K : Type) [Field K] [NumberField K] :
    ∃ x : K, Function.Injective (fun a : Emb K ↦ a x) := by
  obtain ⟨x,h⟩ := Field.exists_primitive_element ℚ K
  exact ⟨x,fun {a b} e ↦ alg.injective
    ((Field.primitive_element_iff_algHom_eq_of_eval ℚ QB
      (fun _ ↦ IsAlgClosed.splits _) x (alg a)).mp h (alg b) e)⟩

open scoped Classical in
lemma eventually_smul (a : Emb K) (g : GQ) : ∀ᶠ h in 𝓝 g, h • a = g • a := by
  obtain ⟨x,h⟩ := generator K
  exact (eventually_eval ℚ g (a x)).mono (fun _ e ↦ h e)

end Emb

open scoped Classical in
/-- `v` labels the embeddings of `K` by places over `p`, compatibly with norms, local Galois orbits
and ramification. -/
structure IsPlaceMap {K : Type} [Field K] [NumberField K] (p : Nat.Primes)
    (v : Emb K → V K) : Prop where
  prime : ∀ a, (v a).p = p
  norm_pow : ∀ a : Emb K, ∀ x : K, x ≠ 0 →
    ‖via p (a x)‖ ^ (v a).e = (p.val : ℝ) ^ (-(v a).ord x)
  fiber : ∀ a b, v a = v b ↔ ∃ g : GLoc p, loc p g • a = b
  count : ∀ w : V K, w.p = p → Set.ncard {a | v a = w} = w.e * w.f
  inertia_count : ∀ a, Set.ncard {b | ∃ g ∈ inertia p, loc p g • a = b} = (v a).e

open scoped Classical in
/-- The assumption that place labels of embeddings exist at every prime and that local fixed
elements are approximable from `K`. -/
class NFBridge : Prop where
  places (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    ∃ v : Emb K → V K, IsPlaceMap p v
  approx {K : Type} [Field K] [NumberField K] (p : Nat.Primes) (a : Emb K)
    (y : QL p) : (∀ g : GLoc p, loc p g • a = a → g y = y) →
    ∀ ε : ℝ, 0 < ε → ∃ x : K, ‖via p (a x) - y‖ < ε

end OAI.NumberTheory.RankCircuits.XL.Seed
