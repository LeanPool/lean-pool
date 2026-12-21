/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.BodyUnique
public import LeanPool.LiYau.LocalHomExtend

/-! # Local multiplication and uniqueness of the integrated map -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Integration
open Weighted Large
omit [Fintype ι]

variable {S A B : E →L[ℝ] E} {P Q F G : E → X} {u : E}
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)

variable {m n : X → X}

local notation "φ" => extChartAt I (1:X)
variable [IsTopologicalGroup X]


omit [IsTopologicalGroup X] in
theorem frame : ∃ P Q, Pair (X:=X) I 1 1 P Q := by
  apply pair_exists
  intro v
  simp

theorem Realizes.unique (h : Realizes I S m) (k : Realizes I S n) : m =ᶠ[𝓝 1] n := by
  obtain ⟨P,Q,b⟩ := frame (I:=I) (X:=X)
  obtain ⟨D,d,c,e,_⟩ := smooth_inverse b.p (b.left 0) b.start
  have t := (b.left 0).continuousAt.tendsto
  rw [b.p] at t
  have g := (h.smooth.continuousAt.tendsto.comp t).mul
    (k.smooth.continuousAt.tendsto.comp t).inv
  rw [h.one,k.one,inv_one,mul_one] at g
  have i : ∀ᶠ u in 𝓝 (0:E), m (P u) * (n (P u))⁻¹ ∈ (φ).source ∧
      ∃ A, Body I (m ∘ P) u A ∧ Body I (n ∘ P) u A := by
    filter_upwards [t.eventually h.law,t.eventually k.law,
      g.eventually (extChartAt_source_mem_nhds (I:=I) (1:X))] with u a w l
    obtain ⟨A,p,_⟩ := b.law u
    exact ⟨l,_,a _ _ _ rfl p,w _ _ _ rfl p⟩
  obtain ⟨ρ,r,j⟩ := Metric.mem_nhds_iff.mp i
  have f := c.continuousAt.tendsto
  rw [d] at f
  filter_upwards [e,f.eventually (ball_mem_nhds _ r)] with x a w
  have z := equal_on (I:=I) (P:=m ∘ P) (Q:=n ∘ P) (by simp [b.p,h.one,k.one])
    r (fun _ y => j y) w
  simpa [a] using z

theorem Realizes.local_law (h : Realizes I S m) : ∃ U, LocalHom.Law m U := by
  obtain ⟨P,Q,b⟩ := frame (I:=I) (X:=X)
  obtain ⟨D,d,c,e,_⟩ := smooth_inverse b.p (b.left 0) b.start
  have t := (b.left 0).continuousAt.tendsto
  rw [b.p] at t
  have a : Tendsto Prod.fst (𝓝 ((1:X),(0:E))) (𝓝 1) := continuous_fst.tendsto _
  have j := t.comp (continuous_snd.tendsto ((1:X),(0:E)))
  have l := a.mul j
  rw [one_mul] at l
  have w := h.smooth.continuousAt.tendsto
  rw [h.one] at w
  have g := (w.comp l).mul ((w.comp a).mul (w.comp j)).inv
  rw [one_mul,one_mul,inv_one] at g
  let F := fun (x:X) (u:E) => m (x * P u)
  let G := fun (x:X) (u:E) => m x * m (P u)
  have i : ∀ᶠ z in 𝓝 ((1:X),(0:E)), F z.1 z.2 * (G z.1 z.2)⁻¹ ∈ (φ).source ∧
      ∃ A, Body I (F z.1) z.2 A ∧ Body I (G z.1) z.2 A := by
    filter_upwards [l.eventually h.law,j.eventually h.law,
      g.eventually (extChartAt_source_mem_nhds (I:=I) (1:X))] with z y v k
    obtain ⟨A,p,_⟩ := b.law z.2
    have q : Body I (fun u => z.1 * P u) z.2 A := by simpa using (body_const _ z.1).mul p
    refine ⟨k,_,y _ _ _ rfl q,?_⟩
    simpa [G,Function.comp_def] using (body_const _ (m z.1)).mul (v _ _ _ rfl p)
  rw [nhds_prod_eq] at i
  obtain ⟨U,p,W,q,k⟩ := mem_prod_iff.mp i
  obtain ⟨ρ,r,o⟩ := Metric.mem_nhds_iff.mp q
  have f := c.continuousAt.tendsto
  rw [d] at f
  refine ⟨U ∩ {y | P (D y) = y ∧ D y ∈ ball 0 ρ},
    inter_mem p (inter_mem e (f.eventually (ball_mem_nhds _ r))),h.one,?_⟩
  intro x hx y hy
  have z := equal_on (I:=I) (P:=F x) (Q:=G x) (by simp [F,G,b.p,h.one])
    r (fun u a => k (show (x,u) ∈ U ×ˢ W from ⟨hx.1,o a⟩)) hy.2.2
  simpa [F,G,hy.2.1] using z

end Integration
end Horizontal
end
end LiYau
