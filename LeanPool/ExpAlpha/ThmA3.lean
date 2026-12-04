/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.ThmA2
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Theorem A, part 3: linear algebra over ℚ.
-/

@[expose] public section

open Module

namespace ExpAlpha

/-- a maximal independent subfamily of a finite family of vectors, with the coefficients
expressing all the vectors -/
theorem exists_indep_subfamily {V : Type*} [AddCommGroup V] [Module ℚ V] {m : ℕ} (v : Fin m → V) :
    ∃ (n : ℕ) (idx : Fin n → Fin m), LinearIndependent ℚ (v ∘ idx) ∧
      n = finrank ℚ (Submodule.span ℚ (Set.range v)) ∧
      ∀ k, ∃ lam : Fin n → ℚ, v k = ∑ i, lam i • v (idx i) := by
  classical
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℚ (Set.range v)
  have hbfin : b.Finite := (Set.finite_range v).subset hbsub
  let : Fintype b := hbfin.fintype
  have hpre : ∀ w : b, ∃ k, v k = (w : V) := fun w => hbsub w.2
  choose kk hkk using hpre
  obtain ⟨e⟩ : Nonempty (Fin (Fintype.card b) ≃ b) := ⟨(Fintype.equivFin b).symm⟩
  have hfun : (v ∘ fun i => kk (e i)) = (Subtype.val : b → V) ∘ e := by
    funext i
    exact hkk (e i)
  refine ⟨Fintype.card b, fun i => kk (e i), ?_, ?_, ?_⟩
  · rw [hfun]
    exact hbli.comp e e.injective
  · rw [← hbspan]
    have h := finrank_span_eq_card hbli
    rw [Subtype.range_coe] at h
    exact h.symm
  · intro k
    have hr : Set.range ((Subtype.val : b → V) ∘ e) = b := by
      rw [Set.range_comp, e.range_eq_univ, Set.image_univ, Subtype.range_coe]
    have hk : v k ∈ Submodule.span ℚ (Set.range ((Subtype.val : b → V) ∘ e)) := by
      rw [hr, hbspan]
      exact Submodule.subset_span (Set.mem_range_self k)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hk
    refine ⟨c, ?_⟩
    rw [← hc]
    apply Finset.sum_congr rfl
    intro i _
    change c i • ((e i : b) : V) = c i • v (kk (e i))
    rw [hkk]

/-- Rational vectors that are linearly independent over `ℚ` remain independent over a
characteristic-zero field. -/
theorem rational_independent_after_extension {K : Type*} [Field K] [CharZero K] {𝔅 : Type*} {n : ℕ}
    (w : Fin n → 𝔅 → ℚ) (hw : LinearIndependent ℚ w) (t : Fin n → K)
    (ht : ∀ β, ∑ i, t i * ((w i β : ℚ) : K) = 0) : t = 0 := by
  classical
  rw [Fintype.linearIndependent_iff] at hw
  have key : ∀ (ψ : K →ₗ[ℚ] ℚ), ∀ i, ψ (t i) = 0 := by
    intro ψ
    apply hw (fun i => ψ (t i))
    funext β
    have h1 := congrArg ψ (ht β)
    rw [map_sum, map_zero] at h1
    rw [Finset.sum_apply]
    refine Eq.trans ?_ h1
    apply Finset.sum_congr rfl
    intro i _
    have e : t i * ((w i β : ℚ) : K) = (w i β) • t i := by rw [Rat.smul_def, mul_comm]
    rw [e, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  funext i
  exact (Module.forall_dual_apply_eq_zero_iff ℚ (t i)).mp (fun ψ ↦ key ψ i)

/-- Rational vectors independent over `ℚ` are independent over a number field. -/
theorem indep_over_field {K : Type*} [Field K] [NumberField K] {𝔅 : Type*} {n : ℕ}
    (w : Fin n → 𝔅 → ℚ) (hw : LinearIndependent ℚ w) (t : Fin n → K)
    (ht : ∀ β, ∑ i, t i * ((w i β : ℚ) : K) = 0) : t = 0 :=
  rational_independent_after_extension w hw t ht

/-- a common denominator for a finite array of rationals -/
theorem exists_common_den {m n : ℕ} (lam : Fin m → Fin n → ℚ) :
    ∃ L : ℕ, 0 < L ∧ ∀ k i, ∃ z : ℤ, (z : ℚ) = (L : ℚ) * lam k i := by
  classical
  refine ⟨∏ k, ∏ i, (lam k i).den, ?_, ?_⟩
  · exact Finset.prod_pos (fun k _ => Finset.prod_pos (fun i _ => (lam k i).den_pos))
  · intro k i
    apply exists_int_eq_mul_rat
    exact (Finset.dvd_prod_of_mem (fun i => (lam k i).den) (Finset.mem_univ i)).trans
      (Finset.dvd_prod_of_mem (fun k => ∏ i, (lam k i).den) (Finset.mem_univ k))

end ExpAlpha
