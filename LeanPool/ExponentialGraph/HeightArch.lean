/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.TypeStar

/-! # Archimedean height under finite extension -/

public section

namespace ExponentialGraph

open NumberField Finset Real

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]

/-- An archimedean place sum weighted by the multiplicity of a place equals
its sum over complex embeddings, with conjugate embeddings counted separately. -/
theorem archSum_eq_embeddings (x : K) (f : ℝ → ℝ) :
    (∑ v : InfinitePlace K, (v.mult : ℝ) * f (v x)) = ∑ φ : K →+* ℂ, f ‖φ x‖ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ : K →+* ℂ ↦ f ‖φ x‖)]
  apply Finset.sum_congr rfl
  intro v _
  have h (φ : K →+* ℂ) (hφ : φ ∈ Finset.univ.filter (fun ψ ↦ InfinitePlace.mk ψ = v)) :
      f ‖φ x‖ = f (v x) := by
    rw [← (Finset.mem_filter.mp hφ).2, InfinitePlace.apply]
  rw [Finset.sum_congr rfl h, Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

variable [Algebra K L]

open Classical in
private theorem card_extending_embedding (ψ : K →+* ℂ) :
    (Finset.univ.filter (fun φ : L →+* ℂ ↦ φ.comp (algebraMap K L) = ψ)).card =
      Module.finrank K L := by
  classical
  let : Algebra K ℂ := ψ.toAlgebra
  rw [← AlgHom.card K L ℂ]
  change _ = (Finset.univ : Finset (L →ₐ[K] ℂ)).card
  symm
  apply Finset.card_nbij AlgHom.toRingHom
  · intro σ hσ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    ext z
    exact σ.commutes z
  · exact AlgHom.toRingHom_injective.injOn
  · intro φ hφ
    have hf := (Finset.mem_filter.mp hφ).2
    refine ⟨⟨φ, fun z ↦ ?_⟩, Finset.mem_univ _, rfl⟩
    exact RingHom.congr_fun hf z

/-- Extension of the base field multiplies the archimedean height contribution
by the relative degree. -/
theorem archSum_algebraMap (x : K) (f : ℝ → ℝ) :
    (∑ v : InfinitePlace L, (v.mult : ℝ) * f (v (algebraMap K L x))) =
      (Module.finrank K L : ℝ) * ∑ v : InfinitePlace K, (v.mult : ℝ) * f (v x) := by
  classical
  rw [archSum_eq_embeddings, archSum_eq_embeddings, Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ (fun φ : L →+* ℂ ↦ φ.comp (algebraMap K L))
    (fun φ : L →+* ℂ ↦ f ‖φ (algebraMap K L x)‖)]
  apply Finset.sum_congr rfl
  intro ψ _
  have h (φ : L →+* ℂ)
      (hφ : φ ∈ Finset.univ.filter (fun w ↦ w.comp (algebraMap K L) = ψ)) :
      f ‖φ (algebraMap K L x)‖ = f ‖ψ x‖ := by
    change f ‖(φ.comp (algebraMap K L)) x‖ = _
    rw [(Finset.mem_filter.mp hφ).2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, card_extending_embedding, nsmul_eq_mul]

end ExponentialGraph
