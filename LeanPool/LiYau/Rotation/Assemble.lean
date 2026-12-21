/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Rotation.Jacobi

/-! # Combining the rotations of a basis of a Cartan supplement -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau
noncomputable section
namespace Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Op" => E →L[ℝ] E
variable {A D S : E →L[ℝ] E} {U W : Submodule ℝ E}

open scoped BigOperators
variable {L : E →L[ℝ] E →L[ℝ] E} {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem assemble [Finite ι] (h : U ⊔ W = ⊤) (b : Module.Basis ι ℝ U)
    (s : ∀ v w, L v w ∈ W) (F : ℕ → Submodule ℝ E)
    (a : ∀ v ∈ W, ∀ n : ℕ, ∀ w ∈ F (n+1), L v w ∈ F n)
    (S : ι → E →L[ℝ] E)
    (p : ∀ i, ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, ‖exp (t • S i)‖ ≤ B)
    (c : ∀ i j, Commute (S i) (S j))
    (d : ∀ i, Derivation L (S i))
    (g : ∀ i, ∀ v ∈ U, S i v = 0)
    (m : ∀ i, ∀ v, S i v ∈ W)
    (k : ∀ i, ∀ n : ℕ, ∀ w ∈ F (n+1), (L (b i) - S i) w ∈ F n) :
    ∃ R, Modification L R U W ∧
      ∀ v : E, ∀ n : ℕ, ∀ w ∈ F (n+1), (L v - R v) w ∈ F n := by
  let := Fintype.ofFinite ι
  obtain ⟨P, j, y⟩ := supplement h
  let α := fun i => (b.coord i).toContinuousLinearMap.comp P
  let R : E →L[ℝ] E →L[ℝ] E := ∑ i, (α i).smulRight (S i)
  have e (v) : R v = ∑ i, α i v • S i := by
    unfold R
    rw [sum_apply]
    rfl
  have f (v w) : R v w = ∑ i, α i v • S i w := by
    rw [e,sum_apply]
    rfl
  refine ⟨R,⟨h,s,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro v hv
    rw [e]
    simp [α,j v hv]
  · intro v w hw
    rw [f]
    simp [g _ w hw]
  · intro v w
    rw [f]
    exact W.sum_mem fun i _ => W.smul_mem _ (m i w)
  · intro v x z
    rw [f,f,f,map_sum,map_sum,sum_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [d i x z,smul_add,map_smul,map_smul]
    rfl
  · intro v w
    rw [e,e]
    exact commute_sum _ c _ _ _ _
  · obtain ⟨B,hB,q⟩ := uniform_sum S c p Finset.univ
    exact ⟨B,hB,fun v => by rw [e];exact q _⟩
  · intro v n w hw
    have z := a _ (y v) n w hw
    have o : (P v:E) = ∑ i, α i v • (b i:E) := by
      exact (congrArg U.subtype (b.sum_repr (P v))).symm.trans (by rw [map_sum];rfl)
    have l : L (P v) w = ∑ i, α i v • L (b i) w := by
      rw [o,map_sum,sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul];rfl
    have r := (F n).sum_mem (t:=Finset.univ) (fun i _ => (F n).smul_mem (α i v) (k i n w hw))
    change (∑ i, α i v • (L (b i) w - S i w)) ∈ F n at r
    simp only [smul_sub,Finset.sum_sub_distrib,← l,← f] at r
    rw [map_sub] at z
    change L v w - L (P v) w ∈ F n at z
    change L v w - R v w ∈ F n
    rw [← sub_add_sub_cancel (L v w) (L (P v) w) (R v w)]
    exact (F n).add_mem z r

end Rotation
end
end LiYau
