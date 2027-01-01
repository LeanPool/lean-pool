/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.WeightedChart

/-! # Realizing normalized derivatives by paths of linear cost -/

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
local notation "U" => adLayer V
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Weighted
variable (W : Weights (adLayer V))
local notation "Op" => E →L[ℝ] E
variable {F G : ℝ → E → X} {J M K L : ℝ × E → E →L[ℝ] E} {A B : E →L[ℝ] E}

/-- Realizability of a linear map by a controlled family of scaled charts. -/
def Attain (W : Weights (adLayer V)) (A : E →L[ℝ] E) :=
  ∃ (F : ℝ → E → X) (J M : ℝ × E → E →L[ℝ] E), Family W F J M ∧ J (0,0) = A ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ × E in 𝓝 (0,0), 0 < z.1 →
      ∃ s ≤ C*z.1, Travel V 1 (F z.1 z.2) s

omit [I.Boundaryless] [LieGroup I ∞ X] in
theorem Attain.zero : Attain W 0 := by
  refine ⟨_,_,_,Family.one W,rfl,1,one_pos,Eventually.of_forall fun z p => ?_⟩
  exact ⟨0,by simpa using p.le,Travel.refl _ _⟩

omit [I.Boundaryless] in
theorem Attain.add {W : Weights (adLayer V)} (u : Attain W A) (v : Attain W B) :
    Attain W (A+B) := by
  obtain ⟨F,J,M,h,e,c,q,j⟩ := u
  obtain ⟨G,K,L,k,d,b,p,l⟩ := v
  refine ⟨_,_,_,h.mul k,by rw [k.adj_zero,one_mul,e,d],c+b,by positivity,?_⟩
  filter_upwards [j,l] with z i t a
  obtain ⟨s,w,f⟩ := i a
  obtain ⟨r,y,g⟩ := t a
  exact ⟨_,by rw [add_mul]; exact add_le_add w y,path_product f g⟩

theorem Attain.basic (i : ι) (l : E →L[ℝ] ℝ) :
    Attain W (l.smulRight (T (V i))) := by
  obtain ⟨γ,h⟩ := flow_exists (V i)
  have k := h.family W (layer_basic V i) l
  refine ⟨_,_,_,k,by rw [W.normalized_basic],1,one_pos,?_⟩
  have t : Tendsto (fun z : ℝ × E => z.1 * l z.2) (𝓝 (0,0)) (𝓝 0) := by
    simpa using! (show Continuous (fun z : ℝ × E => z.1 * l z.2) by fun_prop).tendsto (0,0)
  have m : ∀ᶠ z : ℝ × E in 𝓝 (0,0), |l z.2| < 1 :=
    ((l.continuous.comp continuous_snd).abs.tendsto (0,0)).eventually (gt_mem_nhds (by simp))
  filter_upwards [t.eventually h.travel,m] with z j a p
  simp only [zero_add,pow_one]
  refine ⟨_,?_,j⟩
  rw [abs_mul,abs_of_pos p,one_mul]
  exact mul_le_of_le_one_right p.le a.le

omit [I.Boundaryless] in
theorem Attain.full (h : ∀ v : E, ∀ l : E →L[ℝ] ℝ, Attain W (l.smulRight v)) :
    Attain W 1 := by
  have a (s : Finset κ) :
      Attain W (∑ i ∈ s, (W.B.coord i).toContinuousLinearMap.smulRight (W.B i)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact Attain.zero W
    | @insert i s p k => rw [Finset.sum_insert p];exact (h _ _).add k
  have j : (∑ i, (W.B.coord i).toContinuousLinearMap.smulRight (W.B i)) = 1 := by
    ext v
    simp [Module.Basis.coord_apply]
  rw [← j]
  exact a _

end Weighted
end Horizontal
end
end LiYau
