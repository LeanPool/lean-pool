/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Factor
public import LeanPool.LiYau.Blow.LeafNet
public import LeanPool.LiYau.Levi.Kernel
public import LeanPool.LiYau.Levi.Shadow

/-! # Doubling at infinity from a bounded flag and the Levi section -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.Horizontal
noncomputable section
namespace Blow
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)
open Weighted LiYau.Rotation
variable {N : ℕ} {L R : E →L[ℝ] E →L[ℝ] E} (W : Weights (layers L N))
variable {F G : ℝ → E → X} {J M K : ℝ × E → E →L[ℝ] E} {A B : E →L[ℝ] E}
variable {P : E → X} {Q : X → E} {u : E} {ρ C D : ℝ}

open NormedSpace
open Large (Line)
variable {U Y : Submodule ℝ E}
local notation "adG" => adjointDerivative I X
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {α β : ℝ → E} {D₁ : ℝ × E → E →L[ℝ] E}


variable {D₀ : Type*} [NormedAddCommGroup D₀] [NormedSpace ℝ D₀]
  {q : E →L[ℝ] D₀} {j : D₀ →L[ℝ] E} {C₀ : E →L[ℝ] D₀}

open LiYau.Levi

variable {W : Weights (layers L N)} {P₀ : E → X} {v₀ : E}

open Large (body_comp field_inj cast_field)

variable {v₁ v₂ : E}

variable (b₀ : ∀ x, q (j x) = x) (stable : ∀ g : X, ∀ w, q w = 0 → q (Ad I g w) = 0)
variable (h : Leaves V W q j C₀ F ρ C)

variable [LocallyCompactSpace X] [SecondCountableTopology X] [IsTopologicalGroup X]
  [FiniteDimensional ℝ D₀] {B₀ : D₀ →L[ℝ] D₀ →L[ℝ] D₀}
variable (d : Levi.Section (adjointDerivative I X) (lowering I X) B₀ q j)

omit [Fintype ι] [LocallyCompactSpace X] [SecondCountableTopology X] [IsTopologicalGroup X] in
include d in
theorem radical_stable (g : X) (w : E) (i : q w = 0) : q (Ad I g w) = 0 := by
  apply d.ker
  intro v
  rw [adjoint_natural]
  have k := d.radical w i (Ad I g⁻¹ v)
  rw [adjoint_skew I X] at k
  exact lowering_stable g _ (by simpa using (lowering I X).neg_mem k)

omit [Fintype ι] [LocallyCompactSpace X] [SecondCountableTopology X] [IsTopologicalGroup X]
  [FiniteDimensional ℝ D₀] in
theorem model_agrees (t : adFlag I X (Module.finrank ℝ E) = ⊤)
    (u : U ≤ central (adjointDerivative I X) q j) (x) (i : x ∈ U) :
    model (adjointDerivative I X) q j x = adjointDerivative I X x :=
  model_central (levi_flag t) (u i)

include d

omit [IsTopologicalGroup X] in
theorem radical_net (t : adFlag I X (Module.finrank ℝ E) = ⊤)
    (ctrl : ControlDistance V) : Balanced.Cover (steps I X q) := by
  have z := levi_flag t
  obtain ⟨U,R,u,_,sub,h,e,k⟩ := normal_shadow d z (ad_split t)
  let L := shadow (model adG q j) R
  let N := Module.finrank ℝ E + 1
  obtain ⟨W⟩ := weights L N
  have nil : tower L (N+1) = ⊥ := tower_nil k
  have sk := model_skew (q:=q) (f:=j) z
  have jac := model_jacobi d z
  obtain ⟨F,J,C,g,s,c,p,a,v⟩ := normal_family W ctrl h rfl nil sub u d.kills d.right e
    (shadow_skew sk R) (h.jacobi sk jac) (model_agrees t u) (fun g w => lowering_stable g w)
  have f (v w) : exp (R v) (j w) = j w := by
    apply h.fix
    change normal q j (j w) ∈ U
    rw [normal_zero d]
    exact U.zero_mem
  obtain ⟨ρ,B,l⟩ := leaves W h.rotation h.bounded f g s c p a v
  exact l.net d.right (radical_stable d) ctrl

variable [MeasurableSpace X] [BorelSpace X]
theorem section_volume (t : adFlag I X (Module.finrank ℝ E) = ⊤)
    (ctrl : ControlDistance V) (b : BallIntersection X) (μ : Measure X) [μ.IsHaarMeasure] :
    ∃ B : ℝ, ∀ᶠ R : ℝ in atTop, μ (ball (1:X) (2*R)) ≤ ENNReal.ofReal B * μ (ball 1 R) := by
  let : IsIsometricSMul X X := ctrl.isometric
  obtain ⟨Z,U,B,o,m,a,k⟩ := ctrl.rotation_net _ (d.bounded (levi_flag t))
  obtain ⟨δ,p,i⟩ := small d.right (radical_stable d) a o
    (fun v γ g t => k _ v t (g.ad_exp _))
  obtain ⟨ε,c,r⟩ := Metric.mem_nhds_iff.mp
    (ctrl.uniform_family a (ball_mem_nhds (1:X) (by norm_num : (0:ℝ)<1)))
  exact Balanced.product_volume μ b p i (radical_net d t ctrl) m c (fun _ j => r (mem_ball.mpr j))

end Blow
end
end LiYau.Horizontal
