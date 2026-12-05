/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Cohomology.ChartRestriction
public import LeanPool.ExoticFourSphere.Yamabe.Cohomology.ThomClass

/-!
# Cohomology: Trace
-/

namespace ExoticFourSphere

noncomputable section

public section
namespace Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

open Topology TopologicalSpace Set Yamabe.Fredholm

variable {X : Type*} [TopologicalSpace X] {d : ℤ}

/-- Incl defined by `⟨_, continuous_subtype_val⟩`. -/
@[expose] def incl (U : Opens X) : C(U, X) := ⟨_, continuous_subtype_val⟩

variable (t : TraceAtlas d X)

/-- A representative of a positive local generator at `x`: a cochain
supported at `x` agreeing on some neighborhood with the pullback of the
Thom cocycle by some positive chart. -/
@[expose] def LocalGenerator (x : X) (a : cochainComplex X) : Prop :=
  supp a ⊆ {x} ∧
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (o : LinearOrientation E) (f : X → E) (U : Opens X) (c : C(U,E)),
    t.positive o f x ∧ x ∈ U ∧ (∀ z, c z = f z.val) ∧ IsOpenEmbedding c ∧
      cochainComplex.pull (incl U) a = cochainComplex.pull c (thom o (f x))

/-- The is trace with `normalized`, `coboundary`, `homogeneous`. -/
structure IsTrace (τ : cochainComplex X →ₗ[ℚ] ℚ) : Prop where
  normalized : ∀ {x a}, t.LocalGenerator x a → τ a = 1
  coboundary : ∀ {a : cochainComplex X}, IsCompact (supp a) → τ ((cochainComplex X).d a) = 0
  homogeneous : ∀ a, τ ((cochainComplex X).p d a) = τ a

/-- A choice of trace. Meaningful on compactly supported cocycles. -/
def trace : cochainComplex X →ₗ[ℚ] ℚ :=
  Classical.epsilon t.IsTrace

theorem tr_spec_of_exists (h : ∃ τ, t.IsTrace τ) : t.IsTrace t.trace :=
  Classical.epsilon_spec h

end Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

end

end

end ExoticFourSphere
