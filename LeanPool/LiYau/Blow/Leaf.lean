/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Normal

/-! # Completing the radical frame with transverse coordinates -/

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

/-- A chart at the identity with a controlled body derivative and transverse coordinate. -/
structure Leaf (I : ModelWithCorners ℝ E H) {X : Type*} [MetricSpace X] [ChartedSpace H X]
    [Group X] (q : E →L[ℝ] D₀) (j : D₀ →L[ℝ] E) (P : E
      → X) (L : Op) (C : E →L[ℝ] D₀) (ρ D : ℝ) : Prop where
  nonneg : 0 ≤ D
  center : P 0 = 1
  smooth : ∀ u, ContMDiffAt 𝓘(ℝ,E) I 1 P u
  bounds : ∀ u, ‖u‖ < ρ → ∃ B A : Op, Body I P u B ∧
    (∀ v, q (B v) = 0) ∧ Good D A ∧ B + j.comp C = L * A

/-- A family of scaled leaf charts with uniform bounds and a rescaled transverse coordinate. -/
structure Leaves (V : ι → GroupLieAlgebra I X) (W : Weights (layers L N))
    (q : E →L[ℝ] D₀) (j : D₀ →L[ℝ] E) (H₀ : E →L[ℝ] D₀) (F : ℝ → E → X) (ρ D : ℝ) : Prop where
  pos : 0 < ρ
  large : 1 ≤ D
  chart : ∀ r : ℝ, 0 < r → r < ρ → Leaf I q j (F r) (scale W r) (r⁻¹ • H₀) ρ D
  cost : ∀ r : ℝ, 0 < r → r < ρ → ∀ u, ‖u‖ < ρ → ∃ t ≤ D*r⁻¹, Travel V 1 (F r u) t
  bound : ∀ r : ℝ, 0 < r → r < ρ → ‖W.normalized N r‖ ≤ D

omit [LieGroup I ∞ X] [I.Boundaryless]

theorem leaves (a : ∀ v, Rotation.Derivation L (R v))
    (b : ∃ B : ℝ, 0 < B ∧ ∀ v, ‖exp (R v)‖ ≤ B)
    (fix : ∀ v w, exp (R v) (j w) = j w)
    (e : ∀ᶠ r in 𝓝 (0 : ℝ), F r 0 = 1)
    (s : ∀ r u, ContMDiffAt 𝓘(ℝ, E) I 1 (F r) u)
    (d : ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ × E in 𝓝 (0, 0), 0 < z.1 →
      ∃ t ≤ C * z.1⁻¹, Travel V 1 (F z.1 z.2) t)
    (c : ContinuousAt J (0, 0)) (i : J (0, 0) + (W.normalized N 0).comp (j.comp C₀) = 1)
    (k : ∀ᶠ z : ℝ × E in 𝓝 (0, 0), 0 < z.1 →
        ∃ w, Body I (F z.1) z.2 (frame W R z.1 w * J z) ∧
          ∀ v, q ((frame W R z.1 w * J z) v) = 0) :
    ∃ ρ D, Leaves V W q j C₀ F ρ D := by
  obtain ⟨B,_,l⟩ := b
  obtain ⟨D,m,r⟩ := uniform W B
  obtain ⟨C,p,g⟩ := d
  let Y := 2*D+C+‖W.normalized N 0‖
  have y : 2*D ≤ Y := by unfold Y;linarith [norm_nonneg (W.normalized N 0)]
  let K (z : ℝ × E) := J z + (W.normalized N z.1).comp (j.comp C₀)
  have c₀ : ContinuousAt K (0,0) :=
    c.add (((W.normalized_continuous N).comp continuous_fst).continuousAt.clm_comp
      continuousAt_const)
  have f : ∀ᶠ z in 𝓝 ((0:ℝ),(0:E)), ‖K z-1‖ < 1/8 :=
    (c₀.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simp [K,i]))
  have h : ∀ᶠ r in 𝓝 (0:ℝ), ‖W.normalized N r‖ < Y :=
    ((W.normalized_continuous N).norm.tendsto 0).eventually
      (gt_mem_nhds (by unfold Y;linarith))
  have o := (continuousAt_fst (p:=((0:ℝ),(0:E)))).eventually
    (e.and (h.and (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))))
  obtain ⟨ρ,pρ,u⟩ := Metric.mem_nhds_iff.mp (o.and (f.and (k.and g)))
  have w (r : ℝ) (hr : 0 < r) (j : r < ρ) (x : E) (hx : ‖x‖ < ρ) :
      (r,x) ∈ ball ((0:ℝ),(0:E)) ρ := by
    simpa [mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos hr] using And.intro j hx
  have z : ‖(0:E)‖ < ρ := by simp [pρ]
  refine ⟨ρ,Y,pρ,by linarith,?_,?_,fun t ht l => (u (w t ht l _ z)).1.2.1.le⟩
  · intro t ht l₀
    have H := (u (w t ht l₀ _ z)).1
    refine ⟨by linarith,H.1,s _,fun x hx => ?_⟩
    obtain ⟨_,i₀,v,_⟩ := u (w t ht l₀ x hx)
    obtain ⟨v₀,h₀,n⟩ := v ht
    obtain ⟨A,b₀,j₀⟩ := rotated_operator W v₀ ht.ne' i₀ a m
      (fun z => r t ⟨ht.le,H.2.2.le⟩ _ (l z))
    refine ⟨_,A,h₀,n,fun v => ⟨(b₀ v).1.trans (mul_le_mul_of_nonneg_right y (norm_nonneg _)),
      (b₀ v).2.trans (mul_le_mul_of_nonneg_right y (norm_nonneg _))⟩,?_⟩
    rw [← j₀,← mul_assoc]
    change frame W R t v₀ * J (t,x) + _ = frame W R t v₀ * (J (t,x) + _)
    rw [mul_add]
    congr 1
    ext v
    change j (t⁻¹ • C₀ v) = exp (R v₀) (scale W t (W.normalized N t (j (C₀ v))))
    rw [vector W ht.ne',map_smul,map_smul,fix]
  intro t ht l₀ x hx
  obtain ⟨t',t₀,t₁⟩ := (u (w t ht l₀ x hx)).2.2.2 ht
  exact ⟨t',t₀.trans (mul_le_mul_of_nonneg_right
    (by unfold Y;linarith [norm_nonneg (W.normalized N 0)]) (by positivity)),t₁⟩

end Blow
end
end LiYau.Horizontal
