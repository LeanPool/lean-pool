/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Word
public import LeanPool.LiYau.Lie.LargeLine

/-! # Building rotating words from arbitrary bounded families of lines -/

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

variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable {δ : ℝ → ℝ → X} {ξ : ℝ → E}

def first (v : E) (l : E →L[ℝ] ℝ) (z : ℝ × E) : Op :=
  l.smulRight (W.normalized N z.1 v)

def move (v : E) (l : E →L[ℝ] ℝ) (z : ℝ × E) : Op :=
  drift W v (-l z.2) z.1

theorem limit_line (v : E) (l : E →L[ℝ] ℝ) : Limit (first W v l) (move W v l) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op)
  unfold first move drift
  refine ⟨?_,?_,by simp⟩
  · have j := W.normalized_continuous N
    apply Continuous.continuousAt
    fun_prop
  · apply NormedSpace.exp_continuous.continuousAt.comp
    have j := down_continuous W v
    fun_prop

omit [I.Boundaryless]

theorem cost_scale (A : ControlDistance V) (b : ∃ B, ∀ r, ‖ξ r‖ ≤ B)
    (g : ∀ r, Line ((T).symm (ξ r)) (δ r)) (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r, 0 < r → r < 1 → ∀ u, |u| ≤ |t| →
      ∃ s ≤ C*r⁻¹, Travel V 1 (δ r (r⁻¹*u)) s := by
  obtain ⟨B,h⟩ := b
  obtain ⟨C,p,k⟩ := line_cost A B
  refine ⟨C*(|t|+1),by positivity,fun r j i u e => ?_⟩
  obtain ⟨s,v,d⟩ := k _ (h r) _ (g r) (r⁻¹*u)
  refine ⟨s,v.trans ?_,d⟩
  rw [abs_mul,abs_of_pos (inv_pos.mpr j),mul_assoc,add_mul,one_mul,mul_comm _ |u|]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right e (by positivity)) (one_le_inv₀ j |>.mpr i.le)) p.le

theorem cheap_line (A : ControlDistance V) (b : ∃ B, ∀ r, ‖ξ r‖ ≤ B)
    (g : ∀ r, Line ((T).symm (ξ r)) (δ r)) (t : ℝ) :
    Cheap V (fun r => δ r (r⁻¹*t)) := by
  obtain ⟨C,p,k⟩ := cost_scale A b g t
  exact ⟨C,p,(gt_mem_nhds one_pos : ∀ᶠ r in 𝓝 (0:ℝ), r < 1).mono
    fun r j i => k r i j _ le_rfl⟩

theorem word_line (A : ControlDistance V) (v : E) (i : v ∈ Y)
    (b : ∃ B, ∀ r, ‖ξ r‖ ≤ B) (g : ∀ r, Line ((T).symm (ξ r)) (δ r))
    (e : ∀ r, ξ r = exp (R (α r)) v)
    (k : ∀ r, 0 < r → ∀ t, Carry W I R Y r (δ r (r⁻¹ * t))⁻¹ (α r) (α r) (drift W v (-t) r))
    (l : E →L[ℝ] ℝ) :
    Word V W R Y α (fun r u => δ r (r⁻¹*l u)) (first W v l) (move W v l) := by
  refine ⟨Eventually.of_forall (fun r => by simp [(g r).1]),?_,?_,?_⟩
  · intro r u
    exact ((g r).regular _).comp u ((r⁻¹ • l).contDiff.contMDiff.contMDiffAt)
  · obtain ⟨C,p,h⟩ := cost_scale A b g 1
    refine ⟨C,p,?_⟩
    have m : ∀ᶠ z : ℝ × E in 𝓝 (0,0), |l z.2| < 1 :=
      ((l.continuous.comp continuous_snd).abs.tendsto (0,0)).eventually (gt_mem_nhds (by simp))
    filter_upwards [m,(continuousAt_fst (p:=((0:ℝ),(0:E)))).eventually
      (gt_mem_nhds one_pos)] with z a j q
    exact h _ q j _ (by simpa using a.le)
  refine Eventually.of_forall fun z p => ⟨?_,?_,k _ p _⟩
  · intro w
    change scale W z.1 (l w • W.normalized N z.1 v) ∈ Y
    rw [map_smul,vector W p.ne']
    exact Y.smul_mem _ (Y.smul_mem _ i)
  have q : frame W R z.1 (α z.1) * first W v l z =
      l.smulRight (z.1⁻¹ • T ((T).symm (ξ z.1))) := by
    ext w
    change frame W R z.1 _ (l w • W.normalized N z.1 v) = l w • _
    rw [frame_apply,map_smul,vector W p.ne',map_smul,map_smul,
      ContinuousLinearEquiv.apply_symm_apply,e]
  rw [q]
  exact Moves.body l _ ((g _).2 _)

end Blow
end
end LiYau.Horizontal
