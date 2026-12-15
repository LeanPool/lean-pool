/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.WeakDerivativeMollification
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous

/-! Weak Derivative Translation for the accepted finite-energy statements. -/

@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace CXS6105f.DirichletCore

/-- Complex L² for Lebesgue measure on the full line. -/
abbrev FullLineL2 := Lp ℂ 2 (volume : Measure ℝ)

/-- Translate a function on the real line by evaluating it at x − δ. -/
def rightTranslate (U : ℝ → ℂ) (δ : ℝ) : ℝ → ℂ := fun x => U (x-δ)

/-- Right translation by δ acting on full-line L² classes. -/
def rightTranslateLp (δ : ℝ) (U : FullLineL2) : FullLineL2 := DomAddAct.mk (-δ) +ᵥ U

/-- Translate the coordinate multiple, adding δ times the translated orbital. -/
def weightedTranslateLp (δ : ℝ) (U W : FullLineL2) : FullLineL2 :=
  rightTranslateLp δ W + δ • rightTranslateLp δ U


lemma rightTranslateLp_coeFn (δ : ℝ) (U : FullLineL2) :
    (fun x => rightTranslateLp δ U x) =ᵐ[volume] rightTranslate (fun x => U x) δ := by
  have h := DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-δ)) U
  filter_upwards [h] with x hx
  exact hx.trans (by congr 1; simp [sub_eq_add_neg, add_comm])

lemma rightTranslateLp_zero (U : FullLineL2) : rightTranslateLp 0 U = U := by
  simp [rightTranslateLp]

lemma continuous_rightTranslateLp (U : FullLineL2) :
    Continuous (fun δ => rightTranslateLp δ U) := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  exact (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const

lemma tendsto_rightTranslateLp (U : FullLineL2) :
    Tendsto (fun δ => rightTranslateLp δ U) (𝓝 0) (𝓝 U) := by
  simpa [rightTranslateLp_zero] using (continuous_rightTranslateLp U).tendsto 0

lemma tendsto_weightedTranslateLp (U W : FullLineL2) :
    Tendsto (fun δ => weightedTranslateLp δ U W) (𝓝 0) (𝓝 W) := by
  have h := (tendsto_rightTranslateLp W).add
    (tendsto_id.smul (tendsto_rightTranslateLp U))
  simpa [weightedTranslateLp] using h

lemma weightedTranslateLp_coeFn (δ : ℝ) (U W : FullLineL2)
    (hW : (fun x => W x) =ᵐ[volume] (fun x => x • U x)) :
    (fun x => weightedTranslateLp δ U W x) =ᵐ[volume]
      (fun x => x • rightTranslate (fun x => U x) δ x) := by
  have hw :=
    (measurePreserving_sub_right (volume : Measure ℝ) δ).quasiMeasurePreserving.ae_eq_comp hW
  filter_upwards [Lp.coeFn_add (rightTranslateLp δ W) (δ • rightTranslateLp δ U),
    Lp.coeFn_smul δ (rightTranslateLp δ U), rightTranslateLp_coeFn δ W,
    rightTranslateLp_coeFn δ U, hw] with x hsum hsmul hwt hut hweight
  change weightedTranslateLp δ U W x = x • U (x-δ)
  change W (x-δ) = (x-δ) • U (x-δ) at hweight
  change (rightTranslateLp δ W + δ • rightTranslateLp δ U) x = _
  rw [hsum]
  simp only [Pi.add_apply]
  rw [hsmul]
  simp only [Pi.smul_apply]
  rw [hwt, hut, rightTranslate, rightTranslate, hweight, ← add_smul]
  congr 1
  ring

lemma rightTranslate_memLp {U : ℝ → ℂ} (hU : MemLp U 2 volume) (δ : ℝ) :
    MemLp (rightTranslate U δ) 2 volume :=
  hU.comp_measurePreserving (measurePreserving_sub_right volume δ)

lemma rightTranslate_ae_congr {U U' : ℝ → ℂ} (h : U =ᵐ[volume] U') (δ : ℝ) :
    rightTranslate U δ =ᵐ[volume] rightTranslate U' δ :=
  (measurePreserving_sub_right volume δ).quasiMeasurePreserving.ae_eq_comp h

lemma translated_test_compact {φ : ℝ → ℝ} (hcφ : HasCompactSupport φ) (δ : ℝ) :
    HasCompactSupport (fun x => φ (x+δ)) := by
  have hc : Continuous (fun y : ℝ => y - δ) := continuous_id.sub continuous_const
  apply HasCompactSupport.of_support_subset_isCompact (hcφ.isCompact.image hc)
  intro x hx
  refine ⟨x+δ, subset_tsupport φ hx, ?_⟩
  dsimp
  ring

lemma deriv_translated_test {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (δ : ℝ) :
    deriv (fun x => φ (x+δ)) = fun x => deriv φ (x+δ) := by
  funext x
  have h := (hφ (x+δ)).hasDerivAt.comp x
    ((hasDerivAt_id x).add (hasDerivAt_const x δ))
  simpa only [Function.comp_def, Pi.add_apply, id_eq, add_zero, mul_one] using h.deriv

/-- Translation preserves the genuine compact-C1 integral identity. -/
theorem FullLineWeakDerivative.translate {U V : ℝ → ℂ}
    (h : FullLineWeakDerivative U V) (δ : ℝ) :
    FullLineWeakDerivative (rightTranslate U δ) (rightTranslate V δ) := by
  intro φ hφ hdφ hcφ
  let ψ : ℝ → ℝ := fun x => φ (x+δ)
  have hψ : Differentiable ℝ ψ := hφ.comp (differentiable_id.add (differentiable_const δ))
  have hdψ : deriv ψ = fun x => deriv φ (x+δ) := deriv_translated_test hφ δ
  have hcψ : Continuous (deriv ψ) := by
    rw [hdψ]
    exact hdφ.comp (continuous_id.add continuous_const)
  obtain ⟨hV,hU,he⟩ := h ψ hψ hcψ (translated_test_compact hcφ δ)
  have hVi : Integrable (fun x => φ x • rightTranslate V δ x) volume := by
    simpa [ψ, rightTranslate] using hV.comp_sub_right δ
  have hUi : Integrable (fun x => deriv φ x • rightTranslate U δ x) volume := by
    rw [hdψ] at hU
    simpa [rightTranslate] using hU.comp_sub_right δ
  refine ⟨hVi,hUi,?_⟩
  have heV : (∫ x, φ x • rightTranslate V δ x) = ∫ x, ψ x • V x := by
    simpa [ψ, rightTranslate] using integral_sub_right_eq_self (fun x => ψ x • V x) δ
  have heU : (∫ x, deriv φ x • rightTranslate U δ x) = ∫ x, deriv ψ x • U x := by
    simpa [hdψ, rightTranslate] using
      integral_sub_right_eq_self (fun x => deriv ψ x • U x) δ
  rw [heV,heU]
  exact he

/-- The genuine weak identity is unaffected by changing L2 representatives. -/
theorem FullLineWeakDerivative.congr_ae {U V U' V' : ℝ → ℂ}
    (h : FullLineWeakDerivative U V) (hU : U =ᵐ[volume] U') (hV : V =ᵐ[volume] V') :
    FullLineWeakDerivative U' V' := by
  intro φ hφ hdφ hcφ
  obtain ⟨hiV,hiU,he⟩ := h φ hφ hdφ hcφ
  have heV : (fun x => φ x • V x) =ᵐ[volume] (fun x => φ x • V' x) := by
    filter_upwards [hV] with x hx
    rw [hx]
  have heU : (fun x => deriv φ x • U x) =ᵐ[volume] (fun x => deriv φ x • U' x) := by
    filter_upwards [hU] with x hx
    rw [hx]
  refine ⟨hiV.congr heV,hiU.congr heU,?_⟩
  rw [← integral_congr_ae heV, ← integral_congr_ae heU]
  exact he

lemma rightTranslate_zero_before {U : ℝ → ℂ}
    (hU : ∀ x, x ≤ 0 → U x = 0) (δ : ℝ) :
    ∀ x, x ≤ δ → rightTranslate U δ x = 0 := by
  intro x hx
  exact hU (x-δ) (by linarith)

lemma rightTranslate_zeroExtend_before (F : HL2) (δ : ℝ) :
    ∀ x, x ≤ δ → rightTranslate (zeroExtend F) δ x = 0 := by
  apply rightTranslate_zero_before
  intro x hx
  simp [zeroExtend, not_lt.mpr hx]

lemma rightTranslate_ae_zero_before {V : ℝ → ℂ}
    (hV : ∀ᵐ x ∂volume, x < 0 → V x = 0) (δ : ℝ) :
    ∀ᵐ x ∂volume, x < δ → rightTranslate V δ x = 0 := by
  have h := (measurePreserving_sub_right (volume : Measure ℝ) δ).quasiMeasurePreserving.ae hV
  filter_upwards [h] with x hx
  intro hxd
  exact hx (by linarith)

lemma rightTranslateLp_norm (δ : ℝ) (U : FullLineL2) :
    ‖rightTranslateLp δ U‖ = ‖U‖ := by
  exact DomAddAct.norm_vadd_Lp (DomAddAct.mk (-δ)) U

lemma tendsto_rightTranslateLp_norm_sub (U : FullLineL2) :
    Tendsto (fun δ => ‖rightTranslateLp δ U - U‖) (𝓝 0) (𝓝 0) := by
  simpa using ((tendsto_rightTranslateLp U).sub (tendsto_const_nhds (x := U))).norm

lemma tendsto_weightedTranslateLp_norm_sub (U W : FullLineL2) :
    Tendsto (fun δ => ‖weightedTranslateLp δ U W - W‖) (𝓝 0) (𝓝 0) := by
  simpa using ((tendsto_weightedTranslateLp U W).sub (tendsto_const_nhds (x := W))).norm

lemma rightTranslateLp_toLp {U : ℝ → ℂ} (hU : MemLp U 2 volume) (δ : ℝ) :
    rightTranslateLp δ (hU.toLp U) =
      (rightTranslate_memLp hU δ).toLp (rightTranslate U δ) := by
  apply Lp.ext
  exact (rightTranslateLp_coeFn δ (hU.toLp U)).trans
    ((rightTranslate_ae_congr (MemLp.coeFn_toLp hU) δ).trans
      (MemLp.coeFn_toLp (rightTranslate_memLp hU δ)).symm)

lemma weighted_rightTranslate_identity (U : ℝ → ℂ) (δ x : ℝ) :
    x • rightTranslate U δ x =
      rightTranslate (fun y => y • U y) δ x + δ • rightTranslate U δ x := by
  change x • U (x-δ) = (x-δ) • U (x-δ) + δ • U (x-δ)
  rw [← add_smul]
  congr 1
  ring

lemma weighted_rightTranslate_memLp {U : ℝ → ℂ}
    (hU : MemLp U 2 volume) (hW : MemLp (fun x => x • U x) 2 volume) (δ : ℝ) :
    MemLp (fun x => x • rightTranslate U δ x) 2 volume := by
  have h : MemLp (rightTranslate (fun x => x • U x) δ + δ • rightTranslate U δ) 2 volume :=
    MemLp.add (rightTranslate_memLp hW δ)
      ((rightTranslate_memLp hU δ).const_smul δ)
  refine MemLp.ae_eq ?_ h
  filter_upwards [] with x
  exact (weighted_rightTranslate_identity U δ x).symm

lemma weightedTranslateLp_toLp {U : ℝ → ℂ}
    (hU : MemLp U 2 volume) (hW : MemLp (fun x => x • U x) 2 volume) (δ : ℝ) :
    weightedTranslateLp δ (hU.toLp U) (hW.toLp (fun x => x • U x)) =
      (weighted_rightTranslate_memLp hU hW δ).toLp
        (fun x => x • rightTranslate U δ x) := by
  apply Lp.ext
  have hWrep : (fun x => (hW.toLp (fun y => y • U y)) x) =ᵐ[volume]
      (fun x => x • (hU.toLp U) x) := by
    filter_upwards [MemLp.coeFn_toLp hW, MemLp.coeFn_toLp hU] with x hw hu
    rw [hw, hu]
  have ht := weightedTranslateLp_coeFn δ (hU.toLp U) (hW.toLp _) hWrep
  have hu := rightTranslate_ae_congr (MemLp.coeFn_toLp hU) δ
  have he : (fun x => x • rightTranslate (fun y => hU.toLp U y) δ x) =ᵐ[volume]
      (fun x => x • rightTranslate U δ x) := by
    filter_upwards [hu] with x hx
    rw [hx]
  exact ht.trans (he.trans (MemLp.coeFn_toLp (weighted_rightTranslate_memLp hU hW δ)).symm)

lemma tendsto_rightTranslate_toLp {U : ℝ → ℂ} (hU : MemLp U 2 volume) :
    Tendsto (fun δ => (rightTranslate_memLp hU δ).toLp (rightTranslate U δ))
      (𝓝 0) (𝓝 (hU.toLp U)) := by
  simpa only [← rightTranslateLp_toLp hU] using tendsto_rightTranslateLp (hU.toLp U)

lemma tendsto_weighted_rightTranslate_toLp {U : ℝ → ℂ}
    (hU : MemLp U 2 volume) (hW : MemLp (fun x => x • U x) 2 volume) :
    Tendsto (fun δ => (weighted_rightTranslate_memLp hU hW δ).toLp
      (fun x => x • rightTranslate U δ x)) (𝓝 0) (𝓝 (hW.toLp _)) := by
  simpa only [← weightedTranslateLp_toLp hU hW] using
    tendsto_weightedTranslateLp (hU.toLp U) (hW.toLp _)

lemma FullLineWeakDerivative.translateLp {U V : FullLineL2}
    (h : FullLineWeakDerivative (fun x => U x) (fun x => V x)) (δ : ℝ) :
    FullLineWeakDerivative (fun x => rightTranslateLp δ U x)
      (fun x => rightTranslateLp δ V x) :=
  (h.translate δ).congr_ae (rightTranslateLp_coeFn δ U).symm
    (rightTranslateLp_coeFn δ V).symm

/-- An AE support condition may be made literal without changing the weak identity. -/
lemma supported_rep_ae {V : ℝ → ℂ} (δ : ℝ)
    (hV : ∀ᵐ x ∂volume, x < δ → V x = 0) :
    (Ici δ).indicator V =ᵐ[volume] V := by
  filter_upwards [hV] with x hx
  by_cases hxd : δ ≤ x
  · simp [hxd]
  · simp [hxd, hx (lt_of_not_ge hxd)]

lemma supported_rep_zero_before (V : ℝ → ℂ) (δ : ℝ) :
    ∀ x, x < δ → (Ici δ).indicator V x = 0 := by
  intro x hx
  simp [not_le.mpr hx]

lemma rightTranslateLp_zeroExtend_coeFn (F : HL2) (δ : ℝ) :
    (fun x => rightTranslateLp δ (zeroExtendLp F) x) =ᵐ[volume]
      rightTranslate (zeroExtend F) δ :=
  (rightTranslateLp_coeFn δ (zeroExtendLp F)).trans
    (rightTranslate_ae_congr (zeroExtendLp_coeFn F) δ)

lemma rightTranslateLp_zeroExtend_ae_zero_before (F : HL2) (δ : ℝ) :
    ∀ᵐ x ∂volume, x ≤ δ → rightTranslateLp δ (zeroExtendLp F) x = 0 := by
  filter_upwards [rightTranslateLp_zeroExtend_coeFn F δ] with x hx
  intro hxd
  rw [hx]
  exact rightTranslate_zeroExtend_before F δ x hxd

end CXS6105f.DirichletCore
