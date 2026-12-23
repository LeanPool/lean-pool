/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.Sets.Opens

/-!
# Definitions for absolute continuity on lines

open coordinate boxes, local `Lʳ` and local `W^{1,r}` membership over the frozen
`HasWeakGradient`, and ACL representatives on boxes.

Lines are indexed by a point `x` of the box and a direction `i`: the line through `x` in
direction `i` is `t ↦ Function.update x i t`.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace

/-- The open coordinate box `∏ᵢ (aᵢ, bᵢ)`. -/
def openBox {n : ℕ} (a b : Fin n → ℝ) : TopologicalSpace.Opens (Fin n → ℝ) :=
  ⟨Set.univ.pi fun i => Set.Ioo (a i) (b i),
    isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo⟩

/-- `f ∈ Lʳ_loc(Ω)`: `f ∈ Lʳ(V)` for every open `V` with compact closure contained in `Ω`. -/
def MemLpLoc {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ) (_hr : 1 ≤ r)
    (f : (Fin n → ℝ) → F) : Prop :=
  ∀ V : TopologicalSpace.Opens (Fin n → ℝ),
    IsCompact (closure (V : Set (Fin n → ℝ))) →
    closure (V : Set (Fin n → ℝ)) ⊆ Ω →
    MemLp f (ENNReal.ofReal r) (volume.restrict (V : Set (Fin n → ℝ)))

/-- `u ∈ W^{1,r}_loc(Ω)` with weak gradient `G`, for an exponent `1 ≤ r`. -/
def MemSobolevLoc {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ) (_hr : 1 ≤ r)
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  MemLpLoc Ω r _hr u ∧ MemLpLoc Ω r _hr G ∧ HasWeakGradient Ω u G

/-- `v` is absolutely continuous on a.e. line of the box `∏ᵢ (aᵢ, bᵢ)` in every direction `i`, on
every compact subinterval, with classical partial derivative `G · i` a.e. on the line. -/
def IsACLRepOnBox {n : ℕ} (a b : Fin n → ℝ) (v : (Fin n → ℝ) → ℝ)
    (G : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ i : Fin n, ∀ᵐ x ∂volume.restrict (openBox a b : Set (Fin n → ℝ)),
    (∀ c d : ℝ, a i < c → c ≤ d → d < b i →
      AbsolutelyContinuousOnInterval (fun t => v (Function.update x i t)) c d) ∧
    ∀ᵐ t ∂volume.restrict (Set.Ioo (a i) (b i)),
      HasDerivAt (fun s => v (Function.update x i s)) (G (Function.update x i t) i) t

/-- On every open box `B(a,b)` with `closure B(a,b) ⊆ Ω`, some a.e. representative of `u` is ACL
with partials `G`. -/
def HasACLRepsOnBoxes {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ a b : Fin n → ℝ, (∀ i, a i < b i) →
    closure (openBox a b : Set (Fin n → ℝ)) ⊆ Ω →
    ∃ v : (Fin n → ℝ) → ℝ,
      v =ᵐ[volume.restrict (openBox a b : Set (Fin n → ℝ))] u ∧ IsACLRepOnBox a b v G

end PLaplace

end
