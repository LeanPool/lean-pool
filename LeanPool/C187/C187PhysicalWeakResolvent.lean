/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HilbertFormGraph
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.BilinearForm.Hom

/-! The shifted weak resolvent for the actual real antisymmetric form. -/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}

private noncomputable abbrev FormVector (N M : ℕ) (ωx ωy : ℝ) : Type :=
  oscillatorHilbertGraph N M ωx ωy

private noncomputable def graphDerivative {ωx ωy : ℝ} (i : Fin (N + M) × Fin 2) :
    FormVector N M ωx ωy →ₗ[ℝ] ConfigurationL2 N M where
  toFun z := z.val.snd.fst i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def graphTrap {ωx ωy : ℝ} :
    FormVector N M ωx ωy →ₗ[ℝ] ConfigurationL2 N M where
  toFun z := z.val.snd.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def innerPull {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (j : E →ₗ[ℝ] F) :
    LinearMap.BilinForm ℝ E :=
  (innerₗ F).compl₁₂ j j

private theorem innerPull_apply {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (j : E →ₗ[ℝ] F) (z y : E) :
    innerPull j z y = ⟪j z, j y⟫_ℝ := rfl

private noncomputable def weightedPairBilin {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [AddCommGroup E] [Module ℝ E] (J : E →ₗ[ℝ] Lp ℝ 2 μ)
    (V : α → ℝ) (hInt : ∀ z y : E, Integrable (fun x ↦ V x * J z x * J y x) μ) :
    LinearMap.BilinForm ℝ E := by
  let P (z y : E) : ℝ := ∫ x, V x * J z x * J y x ∂μ
  have hSymm (z y : E) : P z y = P y z :=
    integral_congr_ae (Eventually.of_forall fun x ↦ mul_right_comm (V x) (J z x) (J y x))
  have hAdd (z y v : E) : P (z + y) v = P z v + P y v := by
    let F (u : Lp ℝ 2 μ) : ℝ := ∫ x, V x * u x * J v x ∂μ
    calc
      P (z + y) v = F (J z + J y) := congrArg F (map_add J z y)
      _ = _ := by
        unfold F P
        rw [← integral_add (hInt z v) (hInt y v)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add (J z) (J y)] with x hx
        change (J z + J y) x = J z x + J y x at hx
        rw [hx, mul_add, add_mul]
  have hSmul (a : ℝ) (z v : E) : P (a • z) v = a • P z v := by
    let F (u : Lp ℝ 2 μ) : ℝ := ∫ x, V x * u x * J v x ∂μ
    calc
      P (a • z) v = F (a • J z) := congrArg F (map_smul J a z)
      _ = _ := by
        change (∫ x, V x * (a • J z) x * J v x ∂μ) =
          a * (∫ x, V x * J z x * J v x ∂μ)
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul a (J z)] with x hx
        change (a • J z) x = a * J z x at hx
        rw [hx, mul_left_comm (V x) a (J z x), mul_assoc]
  exact LinearMap.mk₂ ℝ P hAdd hSmul
    (fun z y v ↦ by rw [hSymm z (y + v), hAdd, hSymm y z, hSymm v z])
    (fun a z y ↦ by rw [hSymm z (a • y), hSmul, hSymm y z])

private noncomputable def physicalPairBilin {w : KatoPlane → ℝ} (hw : Measurable w)
    (hrel : PhysicalRelativePairBound N M w) (ωx ωy : ℝ) :
    LinearMap.BilinForm ℝ (FormVector N M ωx ωy) :=
  weightedPairBilin (μ := (volume : Measure (Configuration N M)))
    (oscillatorHilbertState N M ωx ωy).toLinearMap (configurationPairWeight w)
    (fun z y ↦
      (physicalForm_integrable hw (oscillatorHilbertState_mem_formDomain hrel z)
        (oscillatorHilbertState_mem_formDomain hrel y)).2.2)

private theorem physicalPairBilin_apply {w : KatoPlane → ℝ} (hw : Measurable w)
    (hrel : PhysicalRelativePairBound N M w) {ωx ωy : ℝ} (z y : FormVector N M ωx ωy) :
    physicalPairBilin hw hrel ωx ωy z y =
      ∫ x, configurationPairWeight w x * oscillatorHilbertState N M ωx ωy z x *
        oscillatorHilbertState N M ωx ωy y x := rfl

private noncomputable def shiftedFormBilin {w : KatoPlane → ℝ} (hw : Measurable w)
    (hrel : PhysicalRelativePairBound N M w) (ωx ωy g shift : ℝ) :
    LinearMap.BilinForm ℝ (FormVector N M ωx ωy) :=
  (1 / 2 : ℝ) • (∑ i : Fin (N + M) × Fin 2, innerPull (graphDerivative i)) +
    innerPull graphTrap + g • physicalPairBilin hw hrel ωx ωy +
      shift • innerPull (oscillatorHilbertState N M ωx ωy).toLinearMap

private theorem realL2_inner_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v : Lp ℝ 2 μ) : ⟪u, v⟫_ℝ = ∫ x, u x * v x ∂μ := by
  simp only [L2.inner_def, Real.inner_apply]

private theorem shiftedFormBilin_apply {w : KatoPlane → ℝ} (hw : Measurable w)
    (hrel : PhysicalRelativePairBound N M w) {ωx ωy g shift : ℝ}
    (z y : FormVector N M ωx ωy) :
    let J := oscillatorHilbertState N M ωx ωy
    shiftedFormBilin hw hrel ωx ωy g shift z y =
      physicalForm ωx ωy g w (J z) (J y) + shift * ⟪J z, J y⟫_ℝ := by
  let J := oscillatorHilbertState N M ωx ωy
  have hz : oscillatorHilbertData N M (z : OscillatorHilbertSpace N M) ∈ oscillatorGraph ωx
      ωy := z.property
  have hy : oscillatorHilbertData N M (y : OscillatorHilbertSpace N M) ∈ oscillatorGraph ωx
      ωy := y.property
  have hD (z : FormVector N M ωx ωy)
      (h : oscillatorHilbertData N M (z : OscillatorHilbertSpace N M) ∈ oscillatorGraph ωx ωy)
      (i : Fin (N + M) × Fin 2) :
      formPartials (J z) i =ᵐ[volume] graphDerivative i z := by
    exact formPartials_ae_eq (ae_eq_refl _) h.1 (fun j ↦ Lp.memLp (graphDerivative j z)) i
  have hkin (i : Fin (N + M) × Fin 2) :
      ⟪graphDerivative i z, graphDerivative i y⟫_ℝ =
        ∫ x, formPartials (J z) i x * formPartials (J y) i x :=
    (realL2_inner_eq_integral (graphDerivative i z) (graphDerivative i y)).trans
      (integral_congr_ae (by
        filter_upwards [hD z hz i, hD y hy i] with x hx hy'
        change formPartials (J z) i x = graphDerivative i z x at hx
        change formPartials (J y) i x = graphDerivative i y x at hy'
        exact congrArg₂ (fun a b : ℝ ↦ a * b) hx.symm hy'.symm))
  have htrap : ⟪graphTrap z, graphTrap y⟫_ℝ =
      ∫ x, oscillatorWeight ωx ωy x * J z x * J y x :=
    (realL2_inner_eq_integral (graphTrap z) (graphTrap y)).trans
      (integral_congr_ae (by
        filter_upwards [hz.2.1, hy.2.1] with x hx hy'
        let U := oscillatorWeight ωx ωy x
        change graphTrap z x = Real.sqrt U * J z x at hx
        change graphTrap y x = Real.sqrt U * J y x at hy'
        calc
          graphTrap z x * graphTrap y x = (Real.sqrt U * J z x) * (Real.sqrt U * J y x) :=
            congrArg₂ (fun a b : ℝ ↦ a * b) hx hy'
          _ = (Real.sqrt U) ^ 2 * J z x * J y x := by ring
          _ = U * J z x * J y x :=
            congrArg (fun a : ℝ ↦ a * J z x * J y x)
              (Real.sq_sqrt (oscillatorWeight_nonneg ωx ωy x))))
  change shiftedFormBilin hw hrel ωx ωy g shift z y =
    physicalForm ωx ωy g w (J z) (J y) + shift * ⟪J z, J y⟫_ℝ
  simp only [shiftedFormBilin, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.BilinForm.sum_apply, smul_eq_mul, innerPull_apply, physicalPairBilin_apply,
    hkin, htrap]
  rfl

private theorem physicalForm_symmetric (ωx ωy g : ℝ) (w : KatoPlane → ℝ)
    (u v : ConfigurationL2 N M) :
    physicalForm ωx ωy g w u v = physicalForm ωx ωy g w v u := by
  have hk : (∑ i : Fin (N + M) × Fin 2, ∫ x, formPartials u i x * formPartials v i x) =
      ∑ i : Fin (N + M) × Fin 2, ∫ x, formPartials v i x * formPartials u i x := by
    apply Finset.sum_congr rfl
    intro i _
    exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hw (W : Configuration N M → ℝ) :
      (∫ x, W x * u x * v x) = ∫ x, W x * v x * u x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ mul_right_comm _ _ _)
  unfold physicalForm weightedSchrodingerForm
  rw [hk, hw (oscillatorWeight ωx ωy), hw (configurationPairWeight w)]

private theorem shiftedFormBilin_symmetric {w : KatoPlane → ℝ} (hw : Measurable w)
    (hrel : PhysicalRelativePairBound N M w) {ωx ωy g shift : ℝ}
    (z y : FormVector N M ωx ωy) :
    shiftedFormBilin hw hrel ωx ωy g shift z y =
      shiftedFormBilin hw hrel ωx ωy g shift y z := by
  let J := oscillatorHilbertState N M ωx ωy
  have hzy : shiftedFormBilin hw hrel ωx ωy g shift z y =
      physicalForm ωx ωy g w (J z) (J y) + shift * ⟪J z, J y⟫_ℝ :=
    shiftedFormBilin_apply hw hrel z y
  have hyz : shiftedFormBilin hw hrel ωx ωy g shift y z =
      physicalForm ωx ωy g w (J y) (J z) + shift * ⟪J y, J z⟫_ℝ :=
    shiftedFormBilin_apply hw hrel y z
  exact hzy.trans ((congrArg₂ (· + ·) (physicalForm_symmetric ωx ωy g w (J z) (J y))
    (congrArg (shift * ·) (real_inner_comm (J y) (J z)))).trans hyz.symm)

private theorem bilin_bound_of_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : LinearMap.BilinForm ℝ E) {c : ℝ}
    (hs : ∀ z y, B z y = B y z) (hpos : ∀ z, 0 ≤ B z z)
    (hup : ∀ z, B z z ≤ c * ‖z‖ ^ 2) (x y : E) :
    ‖B x y‖ ≤ c * ‖x‖ * ‖y‖ := by
  have hpair (z v : E) : 2 * |B z v| ≤ B z z + B v v := by
    have hAdd := hpos (z + v)
    have hSub := hpos (z - v)
    simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, hs v z] at hAdd hSub
    have habs : |B z v| ≤ (B z z + B v v) / 2 :=
      abs_le.mpr ⟨by linarith only [hAdd], by linarith only [hSub]⟩
    linarith only [habs]
  by_cases hx : x = 0
  · subst x
    simp
  by_cases hy : y = 0
  · subst y
    simp
  have hxy : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  rw [Real.norm_eq_abs]
  apply (mul_le_mul_iff_left₀ hxy).mp
  let z := ‖y‖ • x
  let v := ‖x‖ • y
  have hp := hpair z v
  have hB : |B z v| = ‖x‖ * ‖y‖ * |B x y| := by
    simp only [z, v, map_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (norm_nonneg x), abs_of_nonneg (norm_nonneg y)]
    ring
  rw [hB] at hp
  have hz : B z z ≤ c * (‖x‖ * ‖y‖) ^ 2 := by
    simpa only [z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y),
      mul_comm ‖y‖ ‖x‖] using hup z
  have hv : B v v ≤ c * (‖x‖ * ‖y‖) ^ 2 := by
    simpa only [v, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)] using hup v
  calc
    _ ≤ c * (‖x‖ * ‖y‖) ^ 2 := by linarith only [hp, hz, hv]
    _ = _ := by ring

private theorem shiftedFormBilin_diag_eq {w : KatoPlane → ℝ} (hw : Measurable w)
    (hrel : PhysicalRelativePairBound N M w) {ωx ωy g shift : ℝ} (z : FormVector N M ωx ωy) :
    shiftedFormBilin hw hrel ωx ωy g shift z z =
      shiftedPhysicalEnergy ωx ωy g w shift (oscillatorHilbertState N M ωx ωy z) := by
  let u : ConfigurationL2 N M := oscillatorHilbertState N M ωx ωy z
  calc
    _ = physicalForm ωx ωy g w u u + shift * ⟪u, u⟫_ℝ := shiftedFormBilin_apply hw hrel z z
    _ = _ := congrArg (fun a : ℝ ↦ physicalForm ωx ωy g w u u + shift * a)
      (real_inner_self_eq_norm_sq u)

private theorem shiftedFormBilin_diag_bounds {w : KatoPlane → ℝ} (hw : Measurable w)
    (hrel : PhysicalRelativePairBound N M w) {ωx ωy g shift c : ℝ} (hc : 0 < c)
    (hcompare : ∀ q ∈ oscillatorGraph (N := N) (M := M) ωx ωy,
      (1 / 2) * oscillatorGraphEnergy q ≤ shiftedPhysicalEnergy ωx ωy g w shift q.1 ∧
      shiftedPhysicalEnergy ωx ωy g w shift q.1 ≤ c * oscillatorGraphEnergy q)
    (z : FormVector N M ωx ωy) :
    (1 / 4) * ‖z‖ ^ 2 ≤ shiftedFormBilin hw hrel ωx ωy g shift z z ∧
      shiftedFormBilin hw hrel ωx ωy g shift z z ≤ c * ‖z‖ ^ 2 := by
  let q : OscillatorGraphSpace N M := oscillatorHilbertData N M z.val
  have hq : q ∈ oscillatorGraph ωx ωy := z.property
  obtain ⟨hlo, hhi⟩ := hcompare q hq
  have hnorm : oscillatorGraphEnergy q ≤ ‖z‖ ^ 2 ∧
      ‖z‖ ^ 2 ≤ 2 * oscillatorGraphEnergy q :=
    oscillatorHilbertData_norm_comparison (N := N) (M := M) z.val
  have hstate : oscillatorHilbertState N M ωx ωy z = q.1 := rfl
  have hB : shiftedFormBilin hw hrel ωx ωy g shift z z =
      shiftedPhysicalEnergy ωx ωy g w shift q.1 :=
    (shiftedFormBilin_diag_eq hw hrel z).trans
      (congrArg (shiftedPhysicalEnergy ωx ωy g w shift) hstate)
  have hLow : (1 / 4) * ‖z‖ ^ 2 ≤ shiftedPhysicalEnergy ωx ωy g w shift q.1 := by
    have hdown := hnorm.2
    linarith only [hlo, hdown]
  exact ⟨hLow.trans_eq hB.symm,
    hB.trans_le (hhi.trans (mul_le_mul_of_nonneg_left hnorm.1 hc.le))⟩

private theorem exists_continuousBilin_of_diag {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : LinearMap.BilinForm ℝ E) {c : ℝ}
    (hDiag : ∀ z, (1 / 4) * ‖z‖ ^ 2 ≤ B z z ∧ B z z ≤ c * ‖z‖ ^ 2)
    (hSym : ∀ z y, B z y = B y z) :
    ∃ A : E →L[ℝ] E →L[ℝ] ℝ, IsCoercive A ∧ ∀ z y, A z y = B z y := by
  have hBound := bilin_bound_of_diag B hSym
    (fun z ↦ (mul_nonneg (by norm_num) (sq_nonneg _)).trans (hDiag z).1)
    (fun z ↦ (hDiag z).2)
  let A := B.mkContinuous₂ c hBound
  refine ⟨A, ⟨1 / 4, by norm_num, fun z ↦ ?_⟩, fun _ _ ↦ rfl⟩
  change (1 / 4) * ‖z‖ * ‖z‖ ≤ B z z
  rw [mul_assoc, ← pow_two]
  exact (hDiag z).1

private theorem exists_shiftedFormBilin_diag {w : KatoPlane → ℝ} (hw : Measurable w)
    (hrel : PhysicalRelativePairBound N M w) (ωx ωy g : ℝ) :
    ∃ shift > (0 : ℝ), ∃ c : ℝ, ∀ z : FormVector N M ωx ωy,
      let B := shiftedFormBilin hw hrel ωx ωy g shift
      (1 / 4) * ‖z‖ ^ 2 ≤ B z z ∧ B z z ≤ c * ‖z‖ ^ 2 := by
  have hCompare := @exists_shiftedPhysicalEnergy_comparison N M w hrel ωx ωy g
  obtain ⟨shift, hshift, c, hc, hcompare⟩ := hCompare
  exact ⟨shift, hshift, c, fun z ↦ shiftedFormBilin_diag_bounds hw hrel hc hcompare z⟩

private theorem exists_shiftedContinuous_of_diag {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℝ → LinearMap.BilinForm ℝ E) (P : ℝ → E → E → ℝ)
    (hDiag : ∃ shift > (0 : ℝ), ∃ c : ℝ, ∀ z : E,
      (1 / 4) * ‖z‖ ^ 2 ≤ B shift z z ∧ B shift z z ≤ c * ‖z‖ ^ 2)
    (hSym : ∀ shift z y, B shift z y = B shift y z)
    (hPair : ∀ shift z y, B shift z y = P shift z y) :
    ∃ shift > (0 : ℝ), ∃ A : E →L[ℝ] E →L[ℝ] ℝ,
      IsCoercive A ∧ ∀ z y, A z y = P shift z y := by
  obtain ⟨shift, hshift, c, hBounds⟩ := hDiag
  obtain ⟨A, hA, hApply⟩ := exists_continuousBilin_of_diag (B shift) hBounds (hSym shift)
  exact ⟨shift, hshift, A, hA, fun z y ↦ (hApply z y).trans (hPair shift z y)⟩

attribute [local irreducible] oscillatorHilbertState shiftedFormBilin in
private theorem exists_continuous_shiftedForm {w : KatoPlane → ℝ} (hw : Measurable w)
    (hrel : PhysicalRelativePairBound N M w) (ωx ωy g : ℝ) :
    ∃ shift > (0 : ℝ),
      ∃ A : FormVector N M ωx ωy →L[ℝ] FormVector N M ωx ωy →L[ℝ] ℝ,
        IsCoercive A ∧ ∀ z y, A z y =
          physicalForm ωx ωy g w (oscillatorHilbertState N M ωx ωy z)
            (oscillatorHilbertState N M ωx ωy y) +
            shift * ⟪oscillatorHilbertState N M ωx ωy z,
              oscillatorHilbertState N M ωx ωy y⟫_ℝ :=
  @exists_shiftedContinuous_of_diag (FormVector N M ωx ωy) _ _
    (fun shift ↦ shiftedFormBilin hw hrel ωx ωy g shift)
    (fun shift z y ↦ physicalForm ωx ωy g w (oscillatorHilbertState N M ωx ωy z)
      (oscillatorHilbertState N M ωx ωy y) +
      shift * ⟪oscillatorHilbertState N M ωx ωy z, oscillatorHilbertState N M ωx ωy y⟫_ℝ)
    (@exists_shiftedFormBilin_diag N M w hw hrel ωx ωy g)
    (fun shift ↦ @shiftedFormBilin_symmetric N M w hw hrel ωx ωy g shift)
    (fun shift ↦ @shiftedFormBilin_apply N M w hw hrel ωx ωy g shift)

private theorem solve_coercive_bilin {X H : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : X →L[ℝ] X →L[ℝ] ℝ} (hA : IsCoercive A) (J : X →L[ℝ] H) :
    ∃ S : H →L[ℝ] X, ∀ f : H, (∀ y, A (S f) y = ⟪f, J y⟫_ℝ) ∧
      ∀ z, (∀ y, A z y = ⟪f, J y⟫_ℝ) → z = S f := by
  let e := hA.continuousLinearEquivOfBilin
  let S := e.symm.toContinuousLinearMap.comp J.adjoint
  refine ⟨S, fun f ↦ ⟨?_, ?_⟩⟩
  · intro y
    rw [← hA.continuousLinearEquivOfBilin_apply]
    change ⟪e (e.symm (J.adjoint f)), y⟫_ℝ = _
    rw [e.apply_symm_apply]
    exact J.adjoint_inner_left y f
  · intro z hz
    have he : J.adjoint f = e z :=
      hA.unique_continuousLinearEquivOfBilin fun y ↦ (J.adjoint_inner_left y f).trans (hz y).symm
    change z = e.symm (J.adjoint f)
    rw [he, e.symm_apply_apply]

/-- A mass shift gives the physical form a bounded linear weak resolvent.
It takes L² forcing to the actual form domain, where testing against every
actual antisymmetric form-domain vector determines the response uniquely. -/
theorem exists_physicalWeakResolvent_of_relativePairBound {w : KatoPlane → ℝ}
    (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w) (ωx ωy g : ℝ) :
    ∃ shift > (0 : ℝ), ∃ R : ConfigurationL2 N M →L[ℝ] ConfigurationL2 N M,
      ∀ f, R f ∈ physicalFormDomain ωx ωy w ∧
        (∀ v ∈ physicalFormDomain ωx ωy w,
          physicalForm ωx ωy g w (R f) v + shift * ⟪R f, v⟫_ℝ = ⟪f, v⟫_ℝ) ∧
        (∀ u ∈ physicalFormDomain ωx ωy w,
          (∀ v ∈ physicalFormDomain ωx ωy w,
            physicalForm ωx ωy g w u v + shift * ⟪u, v⟫_ℝ = ⟪f, v⟫_ℝ) →
          u = R f) := by
  obtain ⟨shift, hshift, A, hA, hPair⟩ := exists_continuous_shiftedForm hw hrel ωx ωy g
  let J := oscillatorHilbertState N M ωx ωy
  obtain ⟨S, hS⟩ :=
    solve_coercive_bilin (X := FormVector N M ωx ωy) (H := ConfigurationL2 N M) hA J
  refine ⟨shift, hshift, J.comp S, fun f ↦ ⟨oscillatorHilbertState_mem_formDomain hrel (S f),
      ?_, ?_⟩⟩
  · intro v hv
    obtain ⟨y, rfl⟩ := exists_oscillatorHilbertState_eq hrel hv
    exact (hPair (S f) y).symm.trans ((hS f).1 y)
  · intro u hu hsol
    obtain ⟨z, rfl⟩ := exists_oscillatorHilbertState_eq hrel hu
    have hz : z = S f := (hS f).2 z fun y ↦
      (hPair z y).trans (hsol (J y) (oscillatorHilbertState_mem_formDomain hrel y))
    exact congrArg J hz

/-- The bounded weak resolvent inherits symmetry of the actual form. -/
theorem physicalWeakResolvent_isSelfAdjoint {w : KatoPlane → ℝ}
    {ωx ωy g shift : ℝ}
    {R : ConfigurationL2 N M →L[ℝ] ConfigurationL2 N M}
    (hR : ∀ f, R f ∈ physicalFormDomain ωx ωy w ∧
      ∀ v ∈ physicalFormDomain ωx ωy w,
        physicalForm ωx ωy g w (R f) v + shift * ⟪R f, v⟫_ℝ = ⟪f, v⟫_ℝ) :
    IsSelfAdjoint R := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f h
  change ⟪R f, h⟫_ℝ = ⟪f, R h⟫_ℝ
  calc
    _ = ⟪h, R f⟫_ℝ := real_inner_comm h (R f)
    _ = physicalForm ωx ωy g w (R h) (R f) + shift * ⟪R h, R f⟫_ℝ :=
      ((hR h).2 _ (hR f).1).symm
    _ = physicalForm ωx ωy g w (R f) (R h) + shift * ⟪R f, R h⟫_ℝ := by
      rw [physicalForm_symmetric ωx ωy g w (R h) (R f), real_inner_comm (R f) (R h)]
    _ = _ := (hR f).2 _ (hR h).1

end C187.PassB

end
