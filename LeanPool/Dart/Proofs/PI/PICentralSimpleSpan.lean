/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.PI.PIMultilinearization
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Multilinear identities pass to linear spans and to scalar extensions

A **multilinear** polynomial `f ∈ ℤ⟨x₁,…,x_d⟩` (`IsMultilinear`: every word uses every variable
exactly once) is, for every `A`-algebra `S` (`A` commutative), an `A`-multilinear function of its
`d` arguments. Hence if `f` vanishes on all tuples drawn from a subset `T ⊆ S` it vanishes on all
tuples drawn from `Submodule.span A T` (`evalPI_eq_zero_of_mem_span`). This is the classical
statement that multilinear identities pass to central extensions (McConnell–Robson,
*Noncommutative Noetherian Rings*, 13.1.10). Applied to `T = 1 ⊗ D ⊆ L ⊗[F] D`, which spans
`L ⊗[F] D` over `L`, a multilinear identity of `D` is an identity of every scalar extension
`L ⊗[F] D` (`evalPI_tensor_eq_zero`).
-/

@[expose] public section

namespace DartLean

namespace P51

open MonoidAlgebra
open scoped TensorProduct



variable {d : ℕ}

/-- In a word with no repeated letter that contains `k`, the word evaluated at `update r k x` is
`a * x * b` for elements `a, b` independent of `x`. -/
theorem exists_list_prod_update {S : Type*} [Ring S] [DecidableEq (Fin d)] (r : Fin d → S)
    (k : Fin d) {l : List (Fin d)} (hl : l.Nodup) (hk : k ∈ l) :
    ∃ a b : S, ∀ x : S, (l.map (Function.update r k x)).prod = a * x * b := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hk
  have hnd := List.nodup_append.mp hl
  have h₁ : k ∉ l₁ := fun h => (hnd.2.2 k h k List.mem_cons_self) rfl
  have h₂ : k ∉ l₂ := fun h => (List.nodup_cons.mp hnd.2.1).1 h
  refine ⟨(l₁.map r).prod, (l₂.map r).prod, fun x => ?_⟩
  have e₁ : l₁.map (Function.update r k x) = l₁.map r :=
    List.map_congr_left fun i hi => Function.update_of_ne (by rintro rfl; exact h₁ hi) _ _
  have e₂ : l₂.map (Function.update r k x) = l₂.map r :=
    List.map_congr_left fun i hi => Function.update_of_ne (by rintro rfl; exact h₂ hi) _ _
  simp [List.map_append, List.prod_append, e₁, e₂, mul_assoc]

/-- A multilinear polynomial is linear in each argument: `x ↦ f(r₁,…,x,…,r_d)` (with `x` in slot
`k`) is an `A`-linear map. -/
theorem exists_linearMap_evalPI_update {A S : Type*} [CommRing A] [Ring S] [Algebra A S]
    {f : FreeIntAlgebra d} (hf : IsMultilinear f) (r : Fin d → S) (k : Fin d) :
    ∃ φ : S →ₗ[A] S, ∀ x : S, evalPI (Function.update r k x) f = φ x := by
  classical
  have hw : ∀ w ∈ f.coeff.support, ∃ a b : S, ∀ x : S,
      FreeMonoid.lift (Function.update r k x) w = a * x * b := by
    intro w hw
    obtain ⟨hnd, hall⟩ := hf w hw
    obtain ⟨a, b, h⟩ := exists_list_prod_update r k hnd (hall k)
    exact ⟨a, b, fun x => by rw [FreeMonoid.lift_apply]; exact h x⟩
  choose a b hab using hw
  refine ⟨∑ w ∈ f.coeff.support.attach,
    (f.coeff w.val : ℤ) • ((LinearMap.mulRight A (b w.val w.property)).comp
      (LinearMap.mulLeft A (a w.val w.property))), fun x => ?_⟩
  rw [evalPI_apply, Finsupp.sum, ← Finset.sum_attach, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hab w.val w.property x]
  simp [mul_assoc]

/-- **A multilinear identity on a set is an identity on its span.** -/
theorem evalPI_eq_zero_of_mem_span {A S : Type*} [CommRing A] [Ring S] [Algebra A S]
    {f : FreeIntAlgebra d} (hf : IsMultilinear f) {T : Set S}
    (hT : ∀ r : Fin d → S, (∀ i, r i ∈ T) → evalPI r f = 0)
    (r : Fin d → S) (hr : ∀ i, r i ∈ Submodule.span A T) : evalPI r f = 0 := by
  classical
  -- Induct on the set `s` of slots allowed to range over the span (the rest stay in `T`).
  suffices H : ∀ s : Finset (Fin d), ∀ r : Fin d → S, (∀ i, i ∉ s → r i ∈ T) →
      (∀ i, r i ∈ Submodule.span A T) → evalPI r f = 0 from
    H Finset.univ r (fun i hi => absurd (Finset.mem_univ i) hi) hr
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun r hT' _ => hT r fun i => hT' i (Finset.notMem_empty i)
  | insert k s hks ih =>
    intro r hT' hspan
    obtain ⟨φ, hφ⟩ := exists_linearMap_evalPI_update (A := A) hf r k
    have hvan : T ⊆ LinearMap.ker φ := by
      intro t ht
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← hφ]
      refine ih _ (fun i hi => ?_) (fun i => ?_)
      · by_cases hik : i = k
        · subst hik; simpa using ht
        · rw [Function.update_of_ne hik]
          exact hT' i (by simp [hik, hi])
      · by_cases hik : i = k
        · subst hik; simpa using Submodule.subset_span ht
        · rw [Function.update_of_ne hik]; exact hspan i
    have := (Submodule.span_le.mpr hvan) (hspan k)
    rw [LinearMap.mem_ker, ← hφ, Function.update_eq_self] at this
    exact this

/-- **Multilinear identities pass to scalar extensions.** If a multilinear `f` is an identity of
the `F`-algebra `D`, it is an identity of `L ⊗[F] D` for every commutative `F`-algebra `L`. -/
theorem evalPI_tensor_eq_zero {F L D : Type*} [CommRing F] [CommRing L] [Algebra F L] [Ring D]
    [Algebra F D] {f : FreeIntAlgebra d} (hf : IsMultilinear f)
    (hid : ∀ r : Fin d → D, evalPI r f = 0) (r : Fin d → L ⊗[F] D) : evalPI r f = 0 := by
  classical
  set T : Set (L ⊗[F] D) := Set.range (Algebra.TensorProduct.includeRight : D →ₐ[F] L ⊗[F] D)
  refine evalPI_eq_zero_of_mem_span (A := L) hf (T := T) (fun s hs => ?_) r fun i => ?_
  · choose a ha using hs
    have : s = fun i => Algebra.TensorProduct.includeRight (a i) := funext fun i => (ha i).symm
    rw [this, ← evalPI_map, hid, map_zero]
  · generalize r i = y
    induction y using TensorProduct.inductionOn with
    | tmul l x =>
      have : l ⊗ₜ[F] x = l • ((1 : L) ⊗ₜ[F] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    | add x y hx hy => exact add_mem hx hy

/-- A multilinear identity is transported along a ring isomorphism (indeed along any surjective
ring hom); stated for `AlgEquiv`/`RingEquiv` via `RingHomClass`. -/
theorem evalPI_eq_zero_of_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    {n : ℕ} {P : FreeIntAlgebra n} (hid : ∀ r : Fin n → R, evalPI r P = 0) (s : Fin n → S) :
    evalPI s P = 0 := by
  have := congrArg e (hid fun i => e.symm (s i))
  rw [evalPI_map e, map_zero] at this
  simpa using this

end P51

end DartLean
