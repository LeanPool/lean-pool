/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.MinimalData

/-! # Point set -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **Definition 10.3.** `a ∈ P(M)` when some strong section of size `λ₀`, containing `M₀` and
`a`, computes `tp(a/M₀) = p₀`. -/
def InPointSet {K : AbstractElementaryClass.{u}} (D : MinimalData K) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) (a : M.carrier) : Prop :=
  ∃ (N : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier N.carrier)
    (g : Language.Embedding K.τ N.carrier M.carrier) (b : N.carrier),
    K.Mem N ∧ K.Strong f ∧ K.Strong g ∧ Model.card N = D.lam0 ∧
    g.comp f = incl ∧ g b = a ∧ D.realizes N f b

/-- Strong maps carry P-points along a map of copies of `M₀`. -/
theorem inPointSet_map {K : AbstractElementaryClass.{u}} (D : MinimalData K) {M N : Model K.τ}
    (g : Language.Embedding K.τ M.carrier N.carrier) (hg : K.Strong g)
    {c : Language.Embedding K.τ D.M0.carrier M.carrier}
    {c' : Language.Embedding K.τ D.M0.carrier N.carrier} (hc : g.comp c = c')
    {x : M.carrier} (hx : InPointSet D M c x) : InPointSet D N c' (g x) := by
  obtain ⟨N0, f0, g0, b, hN0, hf0, hg0, hcard, hcomp, hb, hreal⟩ := hx
  refine ⟨N0, f0, g.comp g0, b, hN0, hf0, K.strong_trans g0 g hg0 hg, hcard, ?_, ?_, hreal⟩
  · rw [Language.Embedding.comp_assoc, hcomp, hc]
  · rw [Language.Embedding.comp_apply, hb]

/-- A finite ordered list of distinct points of `P(M)` is independent when, in a section of size
`λ₀`, its type over `M₀` is the product of the corresponding copies of `p₀`. -/
structure FiniteIndependent {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (xs : List M.carrier) : Prop where
  nodup : xs.Nodup
  inP : ∀ a, a ∈ xs → InPointSet D M incl a
  product : ∀ (N : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier N.carrier)
    (g : Language.Embedding K.τ N.carrier M.carrier) (ys : List N.carrier),
    K.Mem N → K.Strong f → K.Strong g → Model.card N = D.lam0 → g.comp f = incl →
    ys.map g = xs → D.productCopies N f ys

end
end AEC
