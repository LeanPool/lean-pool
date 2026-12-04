/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.LinearAlgebra.Trace

/-! # Linear algebra behind Razmyslov's central polynomial

McConnell–Robson, *Noncommutative Noetherian Rings*, 13.5.8:

* `AlternatingMap.sum_update_eq_trace_smul` (13.5.8(iv)): if `f` is an alternating map in as
  many arguments as the rank of the free module `M`, then for every endomorphism `β` of `M`,
  `∑ᵢ f(v₁, …, β vᵢ, …, v_t) = (trace β) • f(v)`.
* `Matrix.trace_mulLeftRight` (13.5.8(v)): the endomorphism `x ↦ r x s` of `Mₙ(A)` has trace
  `tr r · tr s`.
* `Matrix.eq_of_forall_trace_mul_eq`: the trace form on `Mₙ(A)` is nondegenerate.
-/

@[expose] public section



namespace DartLean

namespace CentralPoly

open Module

variable {A M N ι κ : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N]
  [Module A N]

omit [AddCommGroup M] in
theorem update_eq_comp_swap [DecidableEq ι] (v : ι → M) (β : M → M) {a b : ι} (hab : a ≠ b)
    (h : v a = v b) :
    Function.update v b (β (v b)) = Function.update v a (β (v a)) ∘ Equiv.swap a b := by
  funext j
  by_cases hja : j = a
  · subst hja
    simp [Function.update_of_ne hab, Function.update_of_ne hab.symm, h]
  · by_cases hjb : j = b
    · subst hjb
      simp [h]
    · simp [Equiv.swap_apply_of_ne_of_ne hja hjb, Function.update_of_ne hja,
        Function.update_of_ne hjb]

/-- The multilinear map `v ↦ ∑ᵢ f(v₁, …, β vᵢ, …, v_t)`. -/
noncomputable def derivMulti [Fintype ι] [DecidableEq ι] (f : M [⋀^ι]→ₗ[A] N)
    (β : M →ₗ[A] M) : MultilinearMap (RingHom.id A) (fun _ : ι => M) N :=
  ∑ i, f.toMultilinearMap.compLinearMap (Function.update (fun _ => LinearMap.id) i β)

theorem derivMulti_apply [Fintype ι] [DecidableEq ι] (f : M [⋀^ι]→ₗ[A] N) (β : M →ₗ[A] M)
    (v : ι → M) : derivMulti f β v = ∑ i, f (Function.update v i (β (v i))) := by
  rw [derivMulti, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MultilinearMap.compLinearMap_apply]
  refine congrArg f (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- The "derivative" of an alternating map along an endomorphism `β`:
`v ↦ ∑ᵢ f(v₁, …, β vᵢ, …, v_t)`, again an alternating map. -/
noncomputable def derivAlt [Fintype ι] [DecidableEq ι] (f : M [⋀^ι]→ₗ[A] N)
    (β : M →ₗ[A] M) : M [⋀^ι]→ₗ[A] N where
  toMultilinearMap := derivMulti f β
  map_eq_zero_of_eq' v a b h hab := by
    change derivMulti f β v = 0
    rw [derivMulti_apply, Fintype.sum_eq_add a b hab]
    · rw [update_eq_comp_swap v β hab h, f.map_swap _ hab, add_neg_cancel]
    · rintro c ⟨hca, hcb⟩
      exact f.map_eq_zero_of_eq _ (i := a) (j := b)
        (by rw [Function.update_of_ne hca.symm, Function.update_of_ne hcb.symm, h])
        hab

theorem derivAlt_apply [Fintype ι] [DecidableEq ι] (f : M [⋀^ι]→ₗ[A] N) (β : M →ₗ[A] M)
    (v : ι → M) : derivAlt f β v = ∑ i, f (Function.update v i (β (v i))) :=
  derivMulti_apply f β v

/-- **McConnell–Robson 13.5.8(iv).** For an alternating map `f` in `t` arguments on a free module
of rank `t`, and any endomorphism `β`, `∑ᵢ f(v₁, …, β vᵢ, …, v_t) = (trace β) • f(v)`. -/
theorem _root_.AlternatingMap.sum_update_eq_trace_smul [Fintype ι] [DecidableEq ι] [Fintype κ]
    (b : Basis κ A M) (hc : Fintype.card ι = Fintype.card κ)
    (f : M [⋀^ι]→ₗ[A] N) (β : M →ₗ[A] M) (v : ι → M) :
    ∑ i, f (Function.update v i (β (v i))) = LinearMap.trace A M β • f v := by
  classical
  rw [← derivAlt_apply]
  suffices h : derivAlt f β = LinearMap.trace A M β • f by rw [h]; rfl
  refine b.ext_alternating fun w hw => ?_
  have hbij : Function.Bijective w := (Fintype.bijective_iff_injective_and_card w).2 ⟨hw, hc⟩
  set e := Equiv.ofBijective w hbij
  rw [derivAlt_apply, smul_apply, LinearMap.trace_eq_matrix_trace A b,
    Matrix.trace, Finset.sum_smul, ← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = _ • f fun i => b (w i)
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  set u : ι → M := fun j => b (w j)
  have hlin : ∀ x : M, f (Function.update u i x) = f.toMultilinearMap.toLinearMap u i x :=
    fun x => (MultilinearMap.toLinearMap_apply _ _ _ _).symm
  rw [hlin, ← b.sum_repr (β (b (w i))), map_sum,
    Finset.sum_eq_single (w i)]
  · rw [map_smul, ← hlin, show b (w i) = u i from rfl, Function.update_eq_self]
    rfl
  · intro k _ hk
    obtain ⟨j, rfl⟩ := hbij.2 k
    have hji : j ≠ i := fun h => hk (h ▸ rfl)
    rw [map_smul, ← hlin, f.map_eq_zero_of_eq _ (i := i) (j := j)
      (by rw [Function.update_self, Function.update_of_ne hji]) hji.symm, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

variable {n : Type*} [Fintype n]

theorem stdBasis_repr_apply (M : Matrix n n A) (p : n × n) :
    (Matrix.stdBasis A n n).repr M p = M p.1 p.2 := by
  simp [Matrix.stdBasis]

/-- **McConnell–Robson 13.5.8(v).** The endomorphism `x ↦ r x s` of `Mₙ(A)` has trace
`tr r · tr s`. -/
theorem trace_mulLeft_comp_mulRight (r s : Matrix n n A) :
    LinearMap.trace A (Matrix n n A)
      ((LinearMap.mulLeft A r).comp (LinearMap.mulRight A s)) = r.trace * s.trace := by
  classical
  rw [LinearMap.trace_eq_matrix_trace A (Matrix.stdBasis A n n), Matrix.trace, Matrix.trace,
    Matrix.trace, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, stdBasis_repr_apply, Matrix.stdBasis_eq_single]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]

/-- The trace form on `Mₙ(A)` is nondegenerate. -/
theorem matrix_eq_of_forall_trace_mul_eq {X Y : Matrix n n A}
    (h : ∀ s : Matrix n n A, (X * s).trace = (Y * s).trace) : X = Y := by
  classical
  ext i j
  have := h (Matrix.single j i 1)
  simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq'] using this

end CentralPoly

end DartLean
