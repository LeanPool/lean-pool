/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Levi.Stabilizer
public import LeanPool.LiYau.Balanced.Neighborhood

/-! # A closed subgroup admitting local square roots and strict midpoint costs -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau.Levi
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
local notation "Op" => E →L[ℝ] E

variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]
local notation "Form" => E →L[ℝ] E →L[ℝ] ℝ
variable (D : X →* E →L[ℝ] E) (P : E →L[ℝ] E →L[ℝ] ℝ)

/-- The subgroup whose induced action preserves the predicate `P`. -/
def stabilizer : Subgroup X where
  carrier := {x | pull (D x) P = P}
  one_mem' := by rw [mem_ofPred_eq,map_one,pull_one]
  mul_mem' := by
    intro x y a b
    change pull (D (x*y)) P = P
    rw [map_mul,pull_mul,show pull (D x) P = P from a]
    exact b
  inv_mem' := by
    intro x a
    have e : pull (D (x*x⁻¹)) P = P := by rw [mul_inv_cancel,map_one,pull_one]
    rw [map_mul,pull_mul,show pull (D x) P = P from a] at e
    exact e

omit [FiniteDimensional ℝ E] [IsTopologicalGroup X] in
theorem stabilizer_closed (c : Continuous D) : IsClosed (stabilizer D P : Set X) := by
  have e : (stabilizer D P : Set X) = ⋂ v, ⋂ w, {x | P (D x v) (D x w) = P v w} := by
    ext x
    simp only [mem_iInter,mem_ofPred_eq]
    change pull (D x) P = P ↔ _
    exact ⟨fun i v w => DFunLike.congr_fun (DFunLike.congr_fun i v) w,
      fun i => by ext v w;exact i v w⟩
  rw [e]
  exact isClosed_iInter fun v => isClosed_iInter fun w =>
    isClosed_eq (by fun_prop) continuous_const

omit [FiniteDimensional ℝ E] [IsTopologicalGroup X] in
theorem stabilizer_square (c : Continuous D)
    (s : ∀ U ∈ 𝓝 (1 : X), (fun z => z * z) '' U ∈ 𝓝 (1 : X)) :
    ∀ U ∈ 𝓝 (1:stabilizer D P), (fun z => z*z) '' U ∈ 𝓝 (1:stabilizer D P) := by
  intro U u
  rw [nhds_subtype] at u
  obtain ⟨V,v,i⟩ := Filter.mem_comap.mp u
  have k := c.tendsto 1
  rw [map_one] at k
  have j := s _ (inter_mem v (k.eventually (pull_square P)))
  filter_upwards [(continuous_subtype_val.tendsto (1:stabilizer D P)).eventually j] with x hx
  obtain ⟨y,⟨a,b⟩,e⟩ := hx
  have t : y ∈ stabilizer D P := b (by rw [← map_mul,e];exact x.property)
  exact ⟨⟨y,t⟩,i (show (⟨y,t⟩:stabilizer D P) ∈ Subtype.val ⁻¹' V from a),Subtype.ext e⟩

omit [IsTopologicalGroup X] in
theorem subgroup_cost (Z : Subgroup X) (c : Balanced.LocalCost X) : Balanced.LocalCost Z := by
  obtain ⟨f,e,h,k⟩ := c
  refine ⟨fun x => f x,e,?_,?_⟩
  · filter_upwards [(continuous_subtype_val.tendsto (1:Z)).eventually h] with x i
    exact ⟨i.1.comp continuous_subtype_val.continuousAt,
      fun a => i.2 (fun b => a (Subtype.ext b))⟩
  have t : Continuous (fun p : Z × Z => (p.1.val,p.2.val)) := by fun_prop
  filter_upwards [(t.tendsto (1,1)).eventually k] with p i
  exact fun a => i (fun b => a (Subtype.ext b))

end
end LiYau.Levi
