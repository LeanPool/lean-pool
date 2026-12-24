/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Rotate
public import LeanPool.LiYau.Blow.Cover

/-! # A chart criterion allowing unrestricted oscillation by bounded rotations -/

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

omit [LieGroup I ∞ X] [I.Boundaryless]

theorem criterion (a : ∀ v, Rotation.Derivation L (R v))
    (b : ∃ B : ℝ, 0 < B ∧ ∀ v, ‖NormedSpace.exp (R v)‖ ≤ B)
    (e : ∀ᶠ r in 𝓝 (0 : ℝ), F r 0 = 1)
    (s : ∀ r u, ContMDiffAt 𝓘(ℝ, E) I 1 (F r) u)
    (c : ContinuousAt J (0, 0)) (i : J (0, 0) = 1)
    (k : ∀ᶠ z : ℝ × E in 𝓝 (0, 0), 0 < z.1 →
      ∃ v, Body I (F z.1) z.2 (NormedSpace.exp (R v) * (scale W z.1 * J z)))
    (d : ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ × E in 𝓝 (0, 0), 0 < z.1 →
      ∃ t ≤ C * z.1⁻¹, Travel V 1 (F z.1 z.2) t) :
    ∃ ρ C, Atlas V W F ρ C := by
  obtain ⟨B,_,l⟩ := b
  obtain ⟨D,m,q⟩ := uniform W B
  obtain ⟨C,p,g⟩ := d
  let Y := 2*D+C+‖W.normalized N 0‖
  have y : 2*D ≤ Y := by unfold Y;linarith [norm_nonneg (W.normalized N 0)]
  have f : ∀ᶠ z in 𝓝 ((0:ℝ),(0:E)), ‖J z-1‖ < 1/8 :=
    (c.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simp [i]))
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
  refine ⟨ρ,Y,pρ,by linarith,?_,?_,fun r hr j => (u (w r hr j _ z)).1.2.1.le⟩
  · intro r hr j
    have H := (u (w r hr j _ z)).1
    refine ⟨by linarith,H.1,s _,fun x hx => ?_⟩
    obtain ⟨_,i₀,v,_⟩ := u (w r hr j x hx)
    obtain ⟨v₀,h₀⟩ := v hr
    obtain ⟨A,t,o⟩ := rotated W hr.ne' i₀ a m
      (fun z => q r ⟨hr.le,H.2.2.le⟩ _ (l z)) h₀
    exact ⟨A,fun u => ⟨(t u).1.trans (mul_le_mul_of_nonneg_right y (norm_nonneg _)),
      (t u).2.trans (mul_le_mul_of_nonneg_right y (norm_nonneg _))⟩,o⟩
  intro r hr j x hx
  obtain ⟨t,t₀,t₁⟩ := (u (w r hr j x hx)).2.2.2 hr
  exact ⟨t,t₀.trans (mul_le_mul_of_nonneg_right
    (by unfold Y;linarith [norm_nonneg (W.normalized N 0)]) (by positivity)),t₁⟩

end Blow
end
end LiYau.Horizontal
