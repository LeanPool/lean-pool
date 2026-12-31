/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BoundedGraphPotential
public import LeanPool.C187.C187CutoffGraphCoercivity
public import LeanPool.C187.C187WeakGraphBilinear
public import LeanPool.C187.C187ShiftedWeakResolvent

/-! Coercive weak resolvents for the exact physical bounded cutoff forms. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}

local notation "Cfg" => Configuration N M
local notation "Graph" => oscillatorHilbertGraph N M 0 0
local notation "J" => oscillatorHilbertState N M 0 0

private noncomputable def cutoffBilin {W : Cfg → ℝ} {C : ℝ}
    (hW : Measurable W) (hC : ∀ x, ‖W x‖ ≤ C) (s : ℝ) :
    LinearMap.BilinForm ℝ Graph :=
  (1 / 2 : ℝ) • (∑ i : Fin (N + M) × Fin 2, weakGraphInnerPull (weakGraphDerivative i)) +
    boundedGraphPotentialBilin hW hC + s • weakGraphInnerPull (J).toLinearMap

private theorem cutoffBilin_apply {W : Cfg → ℝ} {C : ℝ}
    (hW : Measurable W) (hC : ∀ x, ‖W x‖ ≤ C) (s : ℝ) (z y : Graph) :
    cutoffBilin hW hC s z y =
      (1 / 2 : ℝ) * (∑ i : Fin (N + M) × Fin 2, ⟪weakGraphDerivative i z, weakGraphDerivative i
          y⟫_ℝ) +
        (∫ x, W x * J z x * J y x) + s * ⟪J z, J y⟫_ℝ := by
  change (((1 / 2 : ℝ) • (∑ i : Fin (N + M) × Fin 2,
      weakGraphInnerPull (weakGraphDerivative i)) +
      boundedGraphPotentialBilin hW hC + s • weakGraphInnerPull (J).toLinearMap :
      LinearMap.BilinForm ℝ Graph) z y) = _
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply]
  simp only [LinearMap.smul_apply, LinearMap.BilinForm.sum_apply,
    smul_eq_mul, weakGraphInnerPull_apply, boundedGraphPotentialBilin_apply,
    ContinuousLinearMap.coe_coe]

attribute [local irreducible] cutoffBilin in
private theorem cutoffBilin_symmetric {W : Cfg → ℝ} {C : ℝ}
    (hW : Measurable W) (hC : ∀ x, ‖W x‖ ≤ C) (s : ℝ) (z y : Graph) :
    cutoffBilin hW hC s z y = cutoffBilin hW hC s y z := by
  have hgrad : (∑ i : Fin (N + M) × Fin 2, ⟪weakGraphDerivative i z, weakGraphDerivative i y⟫_ℝ) =
      ∑ i : Fin (N + M) × Fin 2, ⟪weakGraphDerivative i y, weakGraphDerivative i z⟫_ℝ :=
    Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  have hpot : (∫ x, W x * J z x * J y x) = ∫ x, W x * J y x * J z x := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by ring
  exact (cutoffBilin_apply hW hC s z y).trans
    ((congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg ((1 / 2 : ℝ) * ·) hgrad) hpot)
      (congrArg (s * ·) (real_inner_comm (J y) (J z)))).trans
      (cutoffBilin_apply hW hC s y z).symm)

attribute [local irreducible] cutoffBilin physicalKinetic in
private theorem cutoffBilin_diagonal {W : Cfg → ℝ} {C : ℝ}
    (hW : Measurable W) (hC : ∀ x, ‖W x‖ ≤ C) (s : ℝ) (z : Graph) :
    cutoffBilin hW hC s z z =
      physicalKinetic (J z) + s * ‖J z‖ ^ 2 + ∫ x, W x * (J z x) ^ 2 := by
  have hk := physicalKinetic_eq_graph (z := oscillatorHilbertData N M z) z.property
  change physicalKinetic (J z) = (1 / 2 : ℝ) *
    (∑ i : Fin (N + M) × Fin 2, ‖weakGraphDerivative i z‖ ^ 2) at hk
  have hgrad : (1 / 2 : ℝ) *
      (∑ i : Fin (N + M) × Fin 2, ⟪weakGraphDerivative i z, weakGraphDerivative i z⟫_ℝ) =
      physicalKinetic (J z) := by
    simp_rw [real_inner_self_eq_norm_sq]
    exact hk.symm
  have hi : (∫ x, W x * J z x * J z x) = ∫ x, W x * (J z x) ^ 2 := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by ring
  calc
    _ = _ := cutoffBilin_apply hW hC s z z
    _ = physicalKinetic (J z) + (∫ x, W x * (J z x) ^ 2) + s * ‖J z‖ ^ 2 :=
      congrArg₂ (· + ·) (congrArg₂ (· + ·) hgrad hi)
        (congrArg (s * ·) (real_inner_self_eq_norm_sq (J z)))
    _ = _ := add_right_comm _ _ _

attribute [local irreducible] cutoffBilin physicalKinetic in
private theorem cutoffBilin_upper {W : Cfg → ℝ} {C : ℝ}
    (hW : Measurable W) (hC : ∀ a, ‖W a‖ ≤ C) (hCpos : 0 ≤ C)
    (s : ℝ) (hs : 0 ≤ s) (z : Graph) :
    cutoffBilin hW hC s z z ≤ (C + s + 1) * ‖z‖ ^ 2 := by
  let k := physicalKinetic (J z)
  have hK : k = (1 / 2) * ∑ i : Fin (N + M) × Fin 2,
      ‖weakGraphDerivative i z‖ ^ 2 := by
    have h := physicalKinetic_eq_graph (z := oscillatorHilbertData N M z) z.property
    exact h
  have hk : 0 ≤ k := by rw [hK]; positivity
  have h := (oscillatorHilbertData_norm_comparison (z : OscillatorHilbertSpace N M)).1
  change ‖J z‖ ^ 2 + (1 / 2) * (∑ i : Fin (N + M) × Fin 2, ‖weakGraphDerivative i z‖ ^ 2) +
    ‖(oscillatorHilbertData N M z).2.2‖ ^ 2 ≤ ‖z‖ ^ 2 at h
  rw [← hK] at h
  have hm : ‖J z‖ ^ 2 + k ≤ ‖z‖ ^ 2 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans h
  have hpot := boundedGraphPotentialBilin_diag_le hW hC z
  rw [boundedGraphPotentialBilin_apply] at hpot
  have hpot' : (∫ x, W x * (J z x) ^ 2) ≤ C * ‖J z‖ ^ 2 := by
    refine (le_of_eq ?_).trans hpot
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by ring
  rw [cutoffBilin_diagonal hW hC s z]
  calc
    _ ≤ k + (C + s) * ‖J z‖ ^ 2 := by linarith only [hpot']
    _ ≤ (C + s + 1) * (‖J z‖ ^ 2 + k) := by
      have hc := mul_nonneg (add_nonneg hCpos hs) hk
      nlinarith only [hc, sq_nonneg ‖J z‖]
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

private theorem solve_bounded_bilin {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : LinearMap.BilinForm ℝ E) (j : E →L[ℝ] H) (c : ℝ)
    (hSym : ∀ x y, B x y = B y x)
    (hlo : ∀ z, 1 / 4 * ‖z‖ ^ 2 ≤ B z z)
    (hhi : ∀ z, B z z ≤ c * ‖z‖ ^ 2) :
    ∃ R : H →L[ℝ] E, ∀ f y, B (R f) y = ⟪f, j y⟫_ℝ := by
  let A := B.mkContinuous₂ c
    (weakGraphBilin_bound_of_diag B hSym
      (fun z => (mul_nonneg (by norm_num) (sq_nonneg _)).trans (hlo z)) hhi)
  have hA : IsCoercive A := by
    refine ⟨1 / 4, by norm_num, fun z => ?_⟩
    change 1 / 4 * ‖z‖ * ‖z‖ ≤ B z z
    rw [mul_assoc, ← pow_two]
    exact hlo z
  exact exists_weakGraphBilin_solver (B := A) hA j

attribute [local irreducible] cutoffBilin physicalKinetic configurationPairWeight in
/-- Every bounded joint cutoff has an exact weak resolvent on the native
antisymmetric gradient graph at one common positive mass shift. -/
theorem exists_uniform_boundedCutoffWeakResolvents {w : KatoPlane → ℝ}
    (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w) (ωx ωy g : ℝ) :
    ∃ s > 0, ∀ n : ℕ, ∃ R : ConfigurationL2 N M →L[ℝ] Graph,
      ∀ f y, let x := R f
        (1 / 2 : ℝ) * (∑ i : Fin (N + M) × Fin 2,
          ⟪x.val.snd.fst i, y.val.snd.fst i⟫_ℝ) +
          (∫ a, signedTrapPairCutoff (oscillatorWeight ωx ωy) (configurationPairWeight w) g n a *
            J x a * J y a) + s * ⟪J x, J y⟫_ℝ = ⟪f, J y⟫_ℝ := by
  have hShift := exists_uniform_cutoffGraphCoerciveShift (N := N) (M := M) hw hrel ωx ωy g
  obtain ⟨s, hs, hlo⟩ := hShift
  refine ⟨s, hs, fun n => ?_⟩
  let W := signedTrapPairCutoff (oscillatorWeight (N := N) (M := M) ωx ωy)
    (configurationPairWeight w) g n
  let C : ℝ := (n : ℝ) + |g| * n
  have hW : Measurable W := measurable_signedTrapPairCutoff
    (continuous_oscillatorWeight ωx ωy).measurable (measurable_configurationPairWeight hw) g n
  have hC : ∀ a, ‖W a‖ ≤ C :=
    norm_signedTrapPairCutoff_le_index g (oscillatorWeight_nonneg ωx ωy) n
  have hCpos : 0 ≤ C := by dsimp [C]; positivity
  let B : LinearMap.BilinForm ℝ Graph := cutoffBilin hW hC s
  have hlo' (z : Graph) : (1 / 4) * ‖z‖ ^ 2 ≤ B z z := by
    exact (hlo n z).trans_eq (cutoffBilin_diagonal hW hC s z).symm
  have hsym (x y : Graph) : B x y = B y x := cutoffBilin_symmetric hW hC s x y
  have hupper (z : Graph) : B z z ≤ (C + s + 1) * ‖z‖ ^ 2 :=
    cutoffBilin_upper hW hC hCpos s hs.le z
  have hsolve : ∃ R : ConfigurationL2 N M →L[ℝ] Graph, ∀ f y,
      B (R f) y = ⟪f, J y⟫_ℝ :=
    solve_bounded_bilin (E := Graph) (H := ConfigurationL2 N M) B J
      (C + s + 1) hsym hlo' hupper
  obtain ⟨R, hR⟩ := hsolve
  refine ⟨R, fun f y => ?_⟩
  have he : B (R f) y = ⟪f, J y⟫_ℝ := hR f y
  exact (cutoffBilin_apply hW hC s (R f) y).symm.trans he

attribute [local irreducible] cutoffBilin physicalKinetic configurationPairWeight in
/-- The literal bounded cutoff forms share a positive shift and the same coercivity bound. -/
theorem exists_uniform_boundedCutoffMassForms {w : KatoPlane → ℝ}
    (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w) (ωx ωy g : ℝ) :
    ∃ s > 0, ∀ n : ℕ, ∃ B : Graph →L[ℝ] Graph →L[ℝ] ℝ,
      (∀ x y, B x y = B y x) ∧
      (∀ x, (1 / 4 : ℝ) * ‖x‖ * ‖x‖ ≤ B x x) ∧
      (∀ x y, B x y =
        (1 / 2 : ℝ) * (∑ i : Fin (N + M) × Fin 2, ⟪x.val.snd.fst i, y.val.snd.fst i⟫_ℝ) +
        (∫ a, signedTrapPairCutoff (oscillatorWeight ωx ωy) (configurationPairWeight w) g n a *
          J x a * J y a) + s * ⟪J x, J y⟫_ℝ) := by
  have uniformShift := exists_uniform_cutoffGraphCoerciveShift (N := N) (M := M) hw hrel ωx ωy g
  rcases uniformShift with ⟨s, hs, hlo⟩
  refine ⟨s, hs, fun n => ?_⟩
  let W := signedTrapPairCutoff (oscillatorWeight (N := N) (M := M) ωx ωy)
    (configurationPairWeight w) g n
  let C : ℝ := (n : ℝ) + |g| * n
  have hW : Measurable W := measurable_signedTrapPairCutoff
    (continuous_oscillatorWeight ωx ωy).measurable (measurable_configurationPairWeight hw) g n
  have hC : ∀ a, ‖W a‖ ≤ C :=
    norm_signedTrapPairCutoff_le_index g (oscillatorWeight_nonneg ωx ωy) n
  have hCpos : 0 ≤ C := by dsimp [C]; positivity
  let P : LinearMap.BilinForm ℝ Graph := cutoffBilin hW hC s
  have hlo' (z : Graph) : (1 / 4) * ‖z‖ ^ 2 ≤ P z z := by
    rw [show P z z = _ from cutoffBilin_diagonal hW hC s z]
    exact hlo n z
  have hsym (x y : Graph) : P x y = P y x := cutoffBilin_symmetric hW hC s x y
  have hupper (z : Graph) : P z z ≤ (C + s + 1) * ‖z‖ ^ 2 :=
    cutoffBilin_upper hW hC hCpos s hs.le z
  let A := P.mkContinuous₂ (C + s + 1)
    (weakGraphBilin_bound_of_diag P hsym
      (fun z => (mul_nonneg (by norm_num) (sq_nonneg _)).trans (hlo' z)) hupper)
  refine ⟨A, hsym, fun z => ?_, fun x y => ?_⟩
  · have hn (r : ℝ) : 1 / 4 * r * r = 1 / 4 * r ^ 2 := by ring
    exact (hn ‖z‖).le.trans (hlo' z)
  · exact cutoffBilin_apply hW hC s x y

end C187.PassB
