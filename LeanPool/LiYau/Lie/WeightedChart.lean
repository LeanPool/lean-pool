/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.ScaledArc

/-! # Coordinates of the second kind adapted to the weighted filtration -/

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
variable {F G : ℝ → E → X} {J M K L : ℝ × E → E →L[ℝ] E}

omit [Fintype ι]

/-- Existence of normalized coordinates with the specified weighted derivative at the origin. -/
def Coord (W : Weights (adLayer V)) (A : E →L[ℝ] E) :=
  ∃ (P : E → X) (J M : ℝ × E → E →L[ℝ] E),
    P 0 = 1 ∧ ContMDiffAt 𝓘(ℝ,E) I 1 P 0 ∧ Body I P 0 A ∧
    Family W (fun r u => P (W.scale r u)) J M ∧ J (0,0) = A

omit [LieGroup I ∞ X] [I.Boundaryless] in
theorem Coord.zero : Coord W 0 := by
  refine ⟨fun _ => 1,_,_,rfl,contMDiffAt_const,?_,Family.one W,rfl⟩
  exact body_const (0 : E) (1 : X)

variable {W : Weights (adLayer V)}
omit [I.Boundaryless] in
theorem Coord.add {A B : E →L[ℝ] E} (h : Coord W A) (k : Coord W B) : Coord W (A+B) := by
  obtain ⟨P,J,M,a,b,c,d,e⟩ := h
  obtain ⟨Q,K,L,i,j,l,m,n⟩ := k
  refine ⟨fun z => P z * Q z,_,_,by simp [a,i],b.mul j,?_,d.mul m,?_⟩
  · have z := c.mul l
    rw [i,inv_one,Ad_one] at z
    exact z
  · rw [m.adj_zero,one_mul,e,n]

variable (W)
theorem coordinate (i : κ) :
    Coord W ((W.B.coord i).toContinuousLinearMap.smulRight (W.B i)) := by
  let l := (W.B.coord i).toContinuousLinearMap
  let v := (T).symm (W.B i)
  have e : T v = W.B i := (T).apply_symm_apply _
  obtain ⟨γ,h⟩ := flow_exists v
  have b : T v ∈ U (W.level i) := e.symm ▸ W.mem i
  have k := h.family W b l
  have a : ∀ r u, l (W.scale r u) = r^(W.level i+1) * l u := by
    intro r u
    have q : l.comp (W.scale r) = r^(W.level i+1) • l := by
      apply ContinuousLinearMap.coe_injective
      apply W.B.ext
      intro j
      change l (W.scale r (W.B j)) = r^(W.level i+1) * l (W.B j)
      rw [W.scale_basis,map_smul,smul_eq_mul]
      by_cases z : i = j
      · rw [z]
      simp [l,Module.Basis.coord_apply,Finsupp.single_eq_of_ne z]
    exact DFunLike.congr_fun q u
  have m : (fun r u => γ (r^(W.level i+1) * l u)) =
      (fun r u => (γ ∘ l) (W.scale r u)) := by ext; simp only [Function.comp_apply,a]
  rw [m] at k
  refine ⟨γ ∘ l,_,_,by simp [h.1],?_,?_,k,?_⟩
  · exact h.regular.comp_of_eq l.contDiff.contDiffAt.contMDiffAt (map_zero l)
  · have d : Moves v γ (1*l 0) := by rw [map_zero,mul_zero]; exact h.2.self_of_nhds
    have z := Moves.body l 1 d
    simpa [e,Function.comp_def] using! z
  rw [e,W.normalized_basis]

theorem coordinates : Coord W 1 := by
  have a (s : Finset κ) :
      Coord W (∑ i ∈ s, (W.B.coord i).toContinuousLinearMap.smulRight (W.B i)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact Coord.zero W
    | @insert i s p k =>
      rw [Finset.sum_insert p]
      exact (coordinate W i).add k
  have j : (∑ i, (W.B.coord i).toContinuousLinearMap.smulRight (W.B i)) = 1 := by
    ext v
    simp [Module.Basis.coord_apply]
  rw [← j]
  exact a _

end Weighted
end Horizontal
end
end LiYau
