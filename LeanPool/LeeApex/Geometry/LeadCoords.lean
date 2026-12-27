/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Geometry.Choices
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Independence of coordinates on a component and under linear restriction. -/

@[expose] public section

namespace Thresholds.Geo

open MvPolynomial Thresholds.Clean

variable {K σ τ : Type*} [Field K] {u v : ℕ}

/-- Existence of independent quotient coordinate classes selected from the given family. -/
def indepOn (p : Ideal (MvPolynomial σ K)) (e : τ → σ) (u : ℕ) : Prop :=
  ∃ c : Fin u → τ, AlgebraicIndependent K (fun i => Ideal.Quotient.mk p (X (e (c i))))

section
variable {p q : Ideal (MvPolynomial σ K)} {e : τ → σ}

theorem indepOn_shrink (h : v ≤ u) (hi : indepOn p e u) : indepOn p e v := by
  obtain ⟨c, hc⟩ := hi
  exact ⟨c ∘ Fin.castLE h, hc.comp _ (Fin.castLE_injective h)⟩

end

end Thresholds.Geo
