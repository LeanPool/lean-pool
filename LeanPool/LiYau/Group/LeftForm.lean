/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Operator
public import LeanPool.LiYau.Form.Orbit

/-! # Translation invariance from the quadratic form to the heat flow -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [Group X]
  [IsTopologicalGroup X] [SecondCountableTopology X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {t r s c R M N : ℝ} {a b : F} {f g : X → ℝ}

omit [SecondCountableTopology X]

/-- Left-translation invariance of the form-domain realization and energy. -/
def LeftForm (D : FormData μ F) : Prop :=
  ∀ z : X, ∀ u : F, ∃ v : F, D.j v = leftL2 z (D.j u) ∧ D.energy v v = D.energy u u

namespace LeftForm
variable (H : LeftForm D)
include H h

omit [CompleteSpace F] in
theorem energy (z : X) {u v : F} (e : D.j u = leftL2 z (D.j a))
    (i : D.j v = leftL2 z (D.j b)) : D.energy u v = D.energy a b := by
  have q {x y : F} (k : D.j y = leftL2 z (D.j x)) : D.energy y y = D.energy x x := by
    obtain ⟨w,l,r⟩ := H z x
    rwa [h.injective (k.trans l.symm)]
  have j := q (x:=a+b) (y:=u+v) (by rw [map_add,map_add,map_add,e,i])
  rw [map_add D.energy,map_add D.energy] at j
  change D.energy u (u+v) + D.energy v (u+v) = D.energy a (a+b) + D.energy b (a+b) at j
  simp only [map_add,h.symm v u,h.symm b a,q e,q i] at j
  linarith

omit [CompleteSpace F] in
theorem operator (z : X) {v w : Lp ℝ 2 μ} (l : D.HasOperator v w) :
    D.HasOperator (leftL2 z v) (leftL2 z w) := by
  obtain ⟨a,rfl,i⟩ := l
  obtain ⟨u,e,_⟩ := H z a
  refine ⟨u,e,fun b => ?_⟩
  obtain ⟨y,g,_⟩ := H z⁻¹ b
  have k : D.j b = leftL2 z (D.j y) := by rw [g,leftL2_inverse]
  rw [H.energy (h:=h) z e k,i,k,LinearIsometry.inner_map_map]

theorem heat (z : X) (ht : 0 ≤ t) (v : Lp ℝ 2 μ) :
    leftL2 z (h.heat t v) = h.heat t (leftL2 z v) := by
  have a := h.strong_orbit ht (u:=fun s => leftL2 z (h.heat s v))
    ((leftL2 z).continuous.comp (h.heat_continuous v)).continuousOn (by
      intro s hs
      obtain ⟨g,l,i,_⟩ := h.heat_equation hs.1 v
      refine ⟨_, H.operator (h:=h) z l, ?_⟩
      have k := (leftL2 z).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s i
      rw [map_neg] at k
      exact k)
  simpa only [sub_zero,h.heat_zero] using a

end LeftForm
end
end LiYau.FormData.IsDirichlet
