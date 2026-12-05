/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187NativeProjectedModeIntegral
public import LeanPool.C187.C187PhysicalCompactReducedDerivative

/-! Ground-mode and reduced-inverse readback for the exact shifted trapped
weak resolvent. -/

@[expose] public section

open Filter MeasureTheory InnerProductSpace
open scoped Topology InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy s : ℝ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "Op" => State →L[ℝ] State

private theorem physicalForm_swap (w : KatoPlane → ℝ) (u v : State) :
    physicalForm ωx ωy 0 w u v = physicalForm ωx ωy 0 w v u := by
  have hk : (∑ i : Fin (N + M) × Fin 2, ∫ x, formPartials u i x * formPartials v i x) =
      ∑ i : Fin (N + M) × Fin 2, ∫ x, formPartials v i x * formPartials u i x := by
    apply Finset.sum_congr rfl
    intro i _
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  have hw (W : X → ℝ) :
      (∫ x, W x * u x * v x) = ∫ x, W x * v x * u x :=
    integral_congr_ae (Eventually.of_forall fun _ => mul_right_comm _ _ _)
  unfold physicalForm weightedSchrodingerForm
  rw [hk, hw (oscillatorWeight ωx ωy), hw (configurationPairWeight w)]

private theorem graph_reduced_resolvent_binding {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (j : F →L[ℝ] H) (hj : Function.Injective j)
    (A : F →L[ℝ] F →L[ℝ] ℝ) (hAc : IsCoercive A)
    (T : H →L[ℝ] F) (R : H →L[ℝ] H) (hR : R = j.comp T)
    (hT : ∀ v y, A (T v) y = ⟪v, j y⟫_ℝ)
    (τ : ℝ) (hτ : τ ≠ 0) (z x₁ : F) (f : StrongDual ℝ F)
    (hSym : ∀ x y, A x y = A y x)
    (hAz : ∀ y, A z y = τ * ⟪j z, j y⟫_ℝ)
    (hWeak : ∀ y, A x₁ y - τ * ⟪j x₁, j y⟫_ℝ = -(f y - f z * ⟪j z, j y⟫_ℝ)) :
    R (j z) = τ⁻¹ • j z ∧
    (∀ v : H, f (T v) - f z * ⟪j z, R v⟫_ℝ = ⟪-(j x₁), v⟫_ℝ - τ * ⟪-(j x₁), R v⟫_ℝ) ∧
    (∀ v : H, R v = 0 → ⟪-(j x₁), v⟫_ℝ = 0) := by
  have hComp (v : H) : R v = j (T v) := congrArg (fun Q : H →L[ℝ] H => Q v) hR
  have hEigen (y : F) : A (τ⁻¹ • z) y = ⟪j z, j y⟫_ℝ := by
    have hScale := congrArg (fun Q : F →L[ℝ] ℝ => Q y) (A.map_smul τ⁻¹ z)
    change A (τ⁻¹ • z) y = τ⁻¹ * A z y at hScale
    rw [hScale, hAz y, ← mul_assoc, inv_mul_cancel₀ hτ, one_mul]
  have hJoin : T (j z) = τ⁻¹ • z :=
    weakGraph_eq_of_same_pairing (E := F) (B := A) hAc
      (fun y => (hT (j z) y).trans (hEigen y).symm)
  refine ⟨(hComp _).trans ((congrArg (fun x : F => j x) hJoin).trans (j.map_smul _ _)), ?_, ?_⟩
  · intro v
    have hout := hWeak (T v)
    rw [hSym x₁ (T v), hT v x₁] at hout
    rw [hComp v, inner_neg_left, inner_neg_left]
    linarith only [hout, real_inner_comm v (j x₁)]
  · intro v hv
    have hTv : T v = 0 := hj ((hComp v).symm.trans (hv.trans j.map_zero.symm))
    have hh : ⟪v, j x₁⟫_ℝ = 0 := by rw [← hT v x₁, hTv, map_zero, zero_apply]
    rw [inner_neg_left, (real_inner_comm v (j x₁)).trans hh, neg_zero]

private theorem remove_shift_sub (x s e y : ℝ) :
    (x + s * y) - (e + s) * y = x - e * y := by ring

attribute [local irreducible] oscillatorHilbertState physicalForm in
theorem physical_weak_ground_and_reduced_resolvent_binding {w : KatoPlane → ℝ}
    (hrel : PhysicalRelativePairBound N M w) (hs : 0 < s)
    (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
    (hR : R = (J).comp T) (hA : @trappedGraphPair N M ωx ωy 0 w s A)
    (hT : ∀ v y, A (T v) y = ⟪v, J y⟫_ℝ)
    (E : ℝ) (hE : 0 < E + s) (z x₁ : G)
    (hGround : IsGappedPhysicalGroundState ωx ωy 0 w E (J z))
    (f : StrongDual ℝ G)
    (hWeak : ∀ y : G, physicalForm ωx ωy 0 w (J x₁) (J y) - E * ⟪J x₁, J y⟫_ℝ =
      -(f y - f z * ⟪J z, J y⟫_ℝ)) :
    R (J z) = (E + s)⁻¹ • J z ∧
    (∀ v : State, f (T v) - f z * ⟪J z, R v⟫_ℝ =
      ⟪-(J x₁), v⟫_ℝ - (E + s) * ⟪-(J x₁), R v⟫_ℝ) ∧
    (∀ v : State, R v = 0 → ⟪-(J x₁), v⟫_ℝ = 0) := by
  have hAc := @trappedGraphPair_zero_coercive N M ωx ωy s w hs A hA
  have hJ := @native_zero_trapped_graph_state_injective N M ωx ωy s w hs A hA
  have hSym (y z' : G) : A y z' = A z' y := by
    calc
      A y z' = physicalForm ωx ωy 0 w (J y) (J z') + s * ⟪J y, J z'⟫_ℝ := hA y z'
      _ = physicalForm ωx ωy 0 w (J z') (J y) + s * ⟪J z', J y⟫_ℝ :=
        congrArg₂ (· + s * ·) (physicalForm_swap (ωx := ωx) (ωy := ωy) w (J y) (J z'))
          (real_inner_comm _ _)
      _ = A z' y := (hA z' y).symm
  have hAz (y : G) : A z y = (E + s) * ⟪J z, J y⟫_ℝ := by
    have hForm := hGround.2.2.1 (J y)
      (@oscillatorHilbertState_mem_formDomain N M ωx ωy w hrel y)
    exact (hA z y).trans
      ((congrArg (fun q : ℝ => q + s * ⟪J z, J y⟫_ℝ) hForm).trans (add_mul E s _).symm)
  have hW (y : G) : A x₁ y - (E + s) * ⟪J x₁, J y⟫_ℝ =
      -(f y - f z * ⟪J z, J y⟫_ℝ) :=
    (congrArg (fun q : ℝ => q - (E + s) * ⟪J x₁, J y⟫_ℝ) (hA x₁ y)).trans
      ((remove_shift_sub _ s E _).trans (hWeak y))
  exact graph_reduced_resolvent_binding (H := State) (F := G) J hJ A hAc T R hR hT
    (E + s) hE.ne' z x₁ f hSym hAz hW

end C187.PassB
