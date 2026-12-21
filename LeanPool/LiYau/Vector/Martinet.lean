/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Grushin

/-! # Flat Martinet and higher power shears -/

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

/-- The fields ∂ₓ + (yᵏ/2)∂𝓏 and ∂ᵧ. Flat Martinet corresponds to k = 2. -/
def martinet (k : ℕ) (i : Fin 2) : Field J₃ R₃ :=
  if i = 0 then Shear.shear (Pi.basisFun ℝ (Fin 3) 0) 1 2 (1/2) k else axis 1

/-- The dilation weights of the Martinet model, with degree `k + 1` on the third axis. -/
def martinetWeights (k : ℕ) (i : Fin 3) := if i = 2 then k+1 else 1

theorem martinet_pos (k : ℕ) (i : Fin 3) : 0 < martinetWeights k i := by
  unfold martinetWeights
  split <;> omega

theorem martinet_degree (k : ℕ) :
    DegreeOne (martinet k) (Homeomorph.refl R₃) (anisotropic (martinetWeights k)) := by
  apply degree
  intro i
  fin_cases i
  · exact law_shear (i:=(1:Fin 3)) (j:=2) (k:=k) (u:=Pi.basisFun ℝ (Fin 3) 0)
      rfl rfl (1/2) (fun a p => by rw [scale_axis];simp [martinetWeights])
  exact law_axis (i:=(1:Fin 3)) rfl

theorem martinet_vertical (k : ℕ) (h : 0 < k) (x : R₃) :
    coordinateWord (martinet k) (repeated 1 (.leaf 0) k) x =
      ((1/2:ℝ) * k.factorial) • Pi.basisFun ℝ (Fin 3) 2 := by
  cases k with
  | zero => omega
  | succ k =>
    exact vertical (r:=1) (s:=0) (i:=1) (j:=2) (V:=martinet (k+1)) rfl
      (Pi.basisFun ℝ (Fin 3) 0) rfl x

theorem martinet_rank (k : ℕ) (h : 0 < k) : BracketRank (martinet k) 0 := by
  apply rank_of_axes
  intro i
  fin_cases i
  · refine ⟨.leaf 0,1,one_ne_zero,?_⟩
    change Pi.basisFun ℝ (Fin 3) 0 + ((1/2:ℝ) * (0:ℝ)^k) • Pi.basisFun ℝ (Fin 3) 2 =
      (1:ℝ) • Pi.basisFun ℝ (Fin 3) 0
    simp [zero_pow h.ne']
  · exact ⟨.leaf 1,1,one_ne_zero,(one_smul ℝ _).symm⟩
  exact ⟨_,(1/2:ℝ) * k.factorial,by positivity,martinet_vertical k h 0⟩

theorem martinet_all (k : ℕ) (h : 0 < k) :
    letI := ((martinet_degree k).accessible (realCoordinates _) (martinet_pos k)
      (martinet_rank k h)).metric
    let W : Fin 2 → Field J₃ R₃ := fun i => ⟨(martinet k i).val,(martinet k i).property⟩
    SubunitDistance W ∧
      ∃ B : ∀ i, Adjoint volume (W i) ((0 : Fin 2 → R₃ → ℝ) i),
        ∃ p δ N, 1 ≤ δ ∧ 0 < N ∧ AllScales W δ N ∧ Estimates B p δ N :=
  weighted_all _ _ (martinet_pos k) (martinet_degree k) (martinet_rank k h)

end
end LiYau.VectorForm
