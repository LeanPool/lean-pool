/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ShearScale
public import LeanPool.LiYau.Vector.WeightedAll

/-! # The entire Grushin family -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
open Shear
local notation "R₂" => (Fin 2 → ℝ)
local notation "J₂" => 𝓘(ℝ,Fin 2 → ℝ)
local notation "R₃" => (Fin 3 → ℝ)
local notation "J₃" => 𝓘(ℝ,Fin 3 → ℝ)

/-- The fields ∂ₓ and xᵏ∂ᵧ, including the elliptic case k = 0. -/
def grushin (k : ℕ) (i : Fin 2) : Field J₂ R₂ :=
  if i = 0 then axis 0 else Shear.shear 0 0 1 1 k

/-- The dilation weights of the Grushin model, with degree `k + 1` on the second axis. -/
def grushinWeights (k : ℕ) (i : Fin 2) := if i = 0 then 1 else k+1

theorem grushin_pos (k : ℕ) (i : Fin 2) : 0 < grushinWeights k i := by
  unfold grushinWeights
  split <;> omega

theorem grushin_degree (k : ℕ) :
    DegreeOne (grushin k) (Homeomorph.refl R₂) (anisotropic (grushinWeights k)) := by
  apply degree
  intro i
  fin_cases i
  · exact law_axis (i:=(0:Fin 2)) rfl
  exact law_shear (i:=(0:Fin 2)) (j:=1) (k:=k) (u:=0) rfl rfl 1 (by simp)

theorem grushin_vertical (k : ℕ) (x : R₂) :
    coordinateWord (grushin k) (repeated 0 (.leaf 1) k) x =
      (k.factorial : ℝ) • Pi.basisFun ℝ (Fin 2) 1 := by
  have g (y : R₂) : coordinateWord (grushin k) (.leaf 1) y =
      ((1:ℝ) * y 0 ^ k) • Pi.basisFun ℝ (Fin 2) 1 := by
    change 0 + _ = _
    rw [zero_add]
  simpa only [one_mul] using repeated_val (r:=0) (i:=0) (V:=grushin k) rfl _ g x

theorem grushin_rank (k : ℕ) : BracketRank (grushin k) 0 := by
  apply rank_of_axes
  intro i
  fin_cases i
  · exact ⟨.leaf 0,1,one_ne_zero,(one_smul ℝ _).symm⟩
  exact ⟨_,_,by exact_mod_cast k.factorial_ne_zero,grushin_vertical k 0⟩

theorem grushin_all (k : ℕ) :
    letI :=
      ((grushin_degree k).accessible (realCoordinates _) (grushin_pos k) (grushin_rank k)).metric
    let W : Fin 2 → Field J₂ R₂ := fun i => ⟨(grushin k i).val,(grushin k i).property⟩
    SubunitDistance W ∧
      ∃ B : ∀ i, Adjoint volume (W i) ((0 : Fin 2 → R₂ → ℝ) i),
        ∃ p δ N, 1 ≤ δ ∧ 0 < N ∧ AllScales W δ N ∧ Estimates B p δ N :=
  weighted_all _ _ (grushin_pos k) (grushin_degree k) (grushin_rank k)

end
end LiYau.VectorForm
