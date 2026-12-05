/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BoundedSignedPathWeak
public import LeanPool.C187.C187BrownianCutoffLimit
public import LeanPool.C187.C187CoordinateReindex
public import LeanPool.C187.C187PhysicalForm
public import LeanPool.C187.C187PhysicalTensor
public import Mathlib.Tactic.Linarith

/-! Bringing the bounded path weak equation to the ordinary physical configuration coordinates. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}

local notation "X" => Configuration N M
local notation "I" => (Fin (N + M) × Fin 2)
local notation "Y" => KatoEuclideanConfiguration (N + M)
local notation "K" => (Fin (N + M) ⊕ Fin (N + M))
local notation "Z" => KatoConfiguration (N + M)

/-- Particle regrouping followed by the inverse heat coordinates is the
printed map to labeled planar positions. -/
theorem inverseKatoEuclidean_particleAxisReindex (x : X) :
    (katoEuclideanEquiv (N + M)).symm (particleAxisReindex (N + M) x) =
      labeledPositions x := by
  funext i
  apply Prod.ext
  · change particleAxisReindex (N + M) x (Sum.inl i) = x (i, 0)
    exact particleAxisReindex_inl x i
  · change particleAxisReindex (N + M) x (Sum.inr i) = x (i, 1)
    exact particleAxisReindex_inr x i

/-- The species-labeled planar coordinate map preserves volume. -/
theorem measurePreserving_labeledPositions :
    MeasurePreserving (labeledPositions (N := N) (M := M)) := by
  let e := katoEuclideanEquiv (N + M)
  let E := particleAxisReindex (N + M)
  have hp : MeasurePreserving (e.symm ∘ E) :=
    (volume_preserving_katoEuclideanEquiv (N + M)).symm.comp E.measurePreserving
  have heq : (e.symm ∘ E) = (labeledPositions (N := N) (M := M)) :=
    funext inverseKatoEuclidean_particleAxisReindex
  exact heq ▸ hp

/-- Anisotropic trap potential on the planar path configuration. -/
noncomputable def boundedCutoffPathTrap (L : ℕ) (ωx ωy : ℝ) (a : KatoConfiguration L) : ℝ :=
  ∑ i : Fin L, (ωx ^ 2 * (a i).1 ^ 2 + ωy ^ 2 * (a i).2 ^ 2) / 2

theorem continuous_boundedCutoffPathTrap (L : ℕ) (ωx ωy : ℝ) :
    Continuous (boundedCutoffPathTrap L ωx ωy) := by
  unfold boundedCutoffPathTrap
  apply continuous_finsetSum
  intro i _
  exact ((continuous_const.mul (((continuous_apply i).fst).pow 2)).add
    (continuous_const.mul (((continuous_apply i).snd).pow 2))).div_const _

theorem boundedCutoffPathTrap_nonneg (L : ℕ) (ωx ωy : ℝ) (a : KatoConfiguration L) :
    0 ≤ boundedCutoffPathTrap L ωx ωy a := by
  unfold boundedCutoffPathTrap
  apply Finset.sum_nonneg
  intro i _
  positivity

/-- Applying the native simultaneous cutoff in the two coordinate descriptions
gives precisely the same real potential. -/
theorem signedTrapPairCutoff_labeledPositions (ωx ωy g : ℝ) (w : KatoPlane → ℝ)
    (n : ℕ) (x : X) :
    signedTrapPairCutoff (boundedCutoffPathTrap (N + M) ωx ωy) (pairPotential w) g n
      (labeledPositions x) =
    signedTrapPairCutoff (oscillatorWeight ωx ωy) (configurationPairWeight w) g n x := rfl

private theorem inner_toLp_pull_axes (E : X ≃ₗᵢ[ℝ] Y)
    {f : Y → ℝ} {v : X → ℝ} (hf : MemLp f 2 volume) (hv : MemLp v 2 volume)
    (hf' : MemLp (f ∘ E) 2 volume) (hv' : MemLp (v ∘ E.symm) 2 volume) :
    ⟪hf'.toLp (f ∘ E), hv.toLp v⟫_ℝ = ⟪hf.toLp f, hv'.toLp (v ∘ E.symm)⟫_ℝ := by
  rw [inner_toLp_real, inner_toLp_real]
  simpa only [Function.comp_apply, E.symm_apply_apply] using
    E.measurePreserving.integral_comp E.toMeasurableEquiv.measurableEmbedding
      (fun y ↦ f y * v (E.symm y))

private theorem unshift_bounded_weak_form {ι : Type*} [Fintype ι]
    {u v f g W : EuclideanSpace ℝ ι → ℝ} {Du Dv : ι → EuclideanSpace ℝ ι → ℝ}
    {B rate : ℝ} (hW : Measurable W) (hWbound : ∀ x, |W x| ≤ B)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hDu : ∀ i, MemLp (Du i) 2 volume) (hDv : ∀ i, MemLp (Dv i) 2 volume)
    (hforce : ∀ x, g x = f x + (B - W x) * u x)
    (heq : freeMixedWeakForm (rate + B) hu hv hDu hDv = ⟪hg.toLp g, hv.toLp v⟫_ℝ) :
    (1 / 2 : ℝ) * (∑ i, ⟪(hDu i).toLp (Du i), (hDv i).toLp (Dv i)⟫_ℝ) +
      (∫ x, W x * u x * v x) + rate * ⟪hu.toLp u, hv.toLp v⟫_ℝ =
      ⟪hf.toLp f, hv.toLp v⟫_ℝ := by
  have huv : Integrable (fun x => u x * v x) := hu.integrable_mul hv
  have hfv : Integrable (fun x => f x * v x) := hf.integrable_mul hv
  have hwuv : Integrable (fun x ↦ W x * u x * v x) := by
    refine (huv.mul_bdd (c := B) hW.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hWbound x)).congr ?_
    exact ae_of_all _ fun x ↦ by
      change (u x * v x) * W x = W x * u x * v x
      ring
  have hbu : Integrable (fun x ↦ B * (u x * v x)) := huv.const_mul B
  have hsum : Integrable (fun x ↦ f x * v x + B * (u x * v x)) := hfv.add hbu
  have hForceInner :
      ⟪hg.toLp g, hv.toLp v⟫_ℝ =
        ⟪hf.toLp f, hv.toLp v⟫_ℝ + B * ⟪hu.toLp u, hv.toLp v⟫_ℝ -
          ∫ x, W x * u x * v x := by
    calc
      _ = ∫ x, (f x * v x + B * (u x * v x)) - W x * u x * v x := by
        rw [inner_toLp_real]
        apply integral_congr_ae
        exact ae_of_all _ fun x ↦ by
          change g x * v x = f x * v x + B * (u x * v x) - W x * u x * v x
          rw [hforce]
          ring
      _ = _ := by
        rw [integral_sub hsum hwuv, integral_add hfv hbu, integral_const_mul,
          inner_toLp_real, inner_toLp_real]
  rw [freeMixedWeakForm, hForceInner, add_mul] at heq
  linarith only [heq]

theorem configSignedPathLaplace_ne_top {L : ℕ}
    {W : KatoConfiguration L → ℝ} (hW : Measurable W) {B rate : ℝ} (hWbound : ∀ x, |W x| ≤ B)
    (hRate : B < rate) {F : KatoConfiguration L → ℝ≥0∞} (hF : Measurable F)
    {A : ℝ≥0∞} (hA : A ≠ ∞) (hFa : ∀ x, F x ≤ A) (hFint : (∫⁻ x, F x) ≠ ∞)
    (x : KatoConfiguration L) : configSignedPathLaplace W F rate x ≠ ∞ := by
  let D (a : KatoConfiguration L) := ENNReal.ofReal (B - W a)
  have hD : Measurable D := (measurable_const.sub hW).ennreal_ofReal
  have hB : 0 ≤ B := (abs_nonneg (W 0)).trans (hWbound 0)
  have hq : 0 < rate + B := add_pos_of_pos_of_nonneg (hB.trans_lt hRate) hB
  have hDb (a : KatoConfiguration L) : D a ≤ ENNReal.ofReal (2 * B) := by
    apply ENNReal.ofReal_le_ofReal
    have ha := (abs_le.mp (hWbound a)).1
    linarith
  have hsmall : ENNReal.ofReal (2 * B) * ENNReal.ofReal (rate + B)⁻¹ < 1 := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hB), ENNReal.ofReal_lt_one]
    simpa only [div_eq_mul_inv, one_mul] using
      ((div_lt_iff₀ hq).mpr (show 2 * B < 1 * (rate + B) by linarith))
  rw [configSignedPathLaplace_eq_positive hW hWbound F rate x]
  exact (configTerminalOccupationLaplace_memLp hD hF ENNReal.ofReal_ne_top hA
    hDb hFa hFint hq hsmall).2.1 x

private theorem bounded_terminal_toReal_memLp
    {F : Z → ℝ≥0∞} (hF : Measurable F) {A : ℝ≥0∞} (hA : A ≠ ∞)
    (hFa : ∀ x, F x ≤ A) (hFint : (∫⁻ x, F x) ≠ ∞) :
    MemLp (fun x ↦ (F x).toReal) 2 volume := by
  have hf : Measurable (fun x ↦ (F x).toReal) := hF.ennreal_toReal
  have hL1 : Integrable (fun x ↦ (F x).toReal) :=
    integrable_toReal_of_lintegral_ne_top hF.aemeasurable hFint
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
  refine (hL1.const_mul A.toReal).mono_nonneg (hf.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ sq_nonneg _) ?_
  exact ae_of_all _ fun x ↦ by
    rw [pow_two]
    have hfin : F x ≠ ∞ := ((hFa x).trans_lt hA.lt_top).ne
    exact mul_le_mul_of_nonneg_right ((ENNReal.toReal_le_toReal hfin hA).2 (hFa x))
      ENNReal.toReal_nonneg

/-- The actual signed bounded path transform, in printed coordinates, satisfies
the unshifted potential equation against every ordinary real weak H¹ test. -/
theorem bounded_configSignedPathLaplace_physical_weak_form
    {W : Z → ℝ} (hW : Measurable W) {B rate : ℝ} (hWbound : ∀ x, |W x| ≤ B)
    (hRate : B < rate) {F : Z → ℝ≥0∞} (hF : Measurable F)
    {A : ℝ≥0∞} (hA : A ≠ ∞) (hFa : ∀ x, F x ≤ A) (hFint : (∫⁻ x, F x) ≠ ∞) :
    let u (x : X) := (configSignedPathLaplace W F rate (labeledPositions x)).toReal
    let f (x : X) := (F (labeledPositions x)).toReal
    ∃ hu : MemLp u 2 volume, ∃ hf : MemLp f 2 volume, ∃ Du : I → X → ℝ,
      ∃ hDu : ∀ i, MemLp (Du i) 2 volume, HasWeakPartials u Du ∧
        ∀ {v : X → ℝ} {Dv : I → X → ℝ} (hv : MemLp v 2 volume)
          (hDv : ∀ i, MemLp (Dv i) 2 volume) (_hWv : HasWeakPartials v Dv),
          (1 / 2 : ℝ) * (∑ i, ⟪(hDu i).toLp (Du i), (hDv i).toLp (Dv i)⟫_ℝ) +
            (∫ x, W (labeledPositions x) * u x * v x) +
            rate * ⟪hu.toLp u, hv.toLp v⟫_ℝ = ⟪hf.toLp f, hv.toLp v⟫_ℝ := by
  intro u f
  let U := configSignedPathLaplace W F rate
  let e := katoEuclideanEquiv (N + M)
  let E := particleAxisReindex (N + M)
  let j := particleAxisIndexEquiv (N + M)
  let ua (y : Y) := (U (e.symm y)).toReal
  let ga (y : Y) := (F (e.symm y) + ENNReal.ofReal (B - W (e.symm y)) * U (e.symm y)).toReal
  let g (x : X) :=
    (F (labeledPositions x) + ENNReal.ofReal (B - W (labeledPositions x)) *
      U (labeledPositions x)).toReal
  obtain ⟨hua, hga, Da, hDa, hWa, hEqAxes⟩ :=
    bounded_configSignedPathLaplace_weak_form hW hWbound hRate hF hA hFa hFint
  change MemLp ua 2 volume at hua
  change MemLp ga 2 volume at hga
  have hcoord (x : X) : e.symm (E x) = labeledPositions x :=
    inverseKatoEuclidean_particleAxisReindex x
  have hu : MemLp u 2 volume := by
    simpa only [u, ua, U, Function.comp_def, hcoord] using
      hua.comp_measurePreserving E.measurePreserving
  have hg : MemLp g 2 volume := by
    simpa only [g, ga, Function.comp_def, hcoord] using
      hga.comp_measurePreserving E.measurePreserving
  have hf : MemLp f 2 volume :=
    (bounded_terminal_toReal_memLp hF hA hFa hFint).comp_measurePreserving
      (measurePreserving_labeledPositions (N := N) (M := M))
  let Du (i : I) : X → ℝ := Da (j i) ∘ E
  have hDu (i : I) : MemLp (Du i) 2 volume :=
    (hDa (j i)).comp_measurePreserving E.measurePreserving
  have hEs : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ j.symm).symm = E := by
    change _ = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ j
    rw [LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_symm]
  have hWu : HasWeakPartials u Du := by
    have h := hWa.reindex j.symm
    let R := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ j.symm).symm
    change HasWeakPartials (ua ∘ R) (fun i ↦ Da (j i) ∘ R) at h
    rw [show R = E from hEs] at h
    simpa only [u, Du, ua, U, Function.comp_def, hcoord] using h
  refine ⟨hu, hf, Du, hDu, hWu, ?_⟩
  intro v Dv hv hDv hWv
  let va : Y → ℝ := v ∘ E.symm
  let Dva (k : K) : Y → ℝ := Dv (j.symm k) ∘ E.symm
  have hva : MemLp va 2 volume := hv.comp_measurePreserving E.symm.measurePreserving
  have hDva (k : K) : MemLp (Dva k) 2 volume :=
    (hDv (j.symm k)).comp_measurePreserving E.symm.measurePreserving
  have hWva : HasWeakPartials va Dva := hWv.reindex j
  have hEqY := hEqAxes hva hDva hWva
  have hMass : ⟪hu.toLp u, hv.toLp v⟫_ℝ = ⟪hua.toLp ua, hva.toLp va⟫_ℝ := by
    rw [inner_toLp_real, inner_toLp_real]
    calc
      _ = ∫ x, (ua (E x) * v (E.symm (E x))) := by
        apply integral_congr_ae
        refine ae_of_all _ fun x => ?_
        simp only [E.symm_apply_apply, ua, u, hcoord, U]
      _ = _ := E.measurePreserving.integral_comp E.toMeasurableEquiv.measurableEmbedding
        (fun y => ua y * v (E.symm y))
  have hForce : ⟪hg.toLp g, hv.toLp v⟫_ℝ = ⟪hga.toLp ga, hva.toLp va⟫_ℝ := by
    rw [inner_toLp_real, inner_toLp_real]
    calc
      _ = ∫ x, (ga (E x) * v (E.symm (E x))) := by
        apply integral_congr_ae
        refine ae_of_all _ fun x => ?_
        simp only [E.symm_apply_apply, ga, g, hcoord]
      _ = _ := E.measurePreserving.integral_comp E.toMeasurableEquiv.measurableEmbedding
        (fun y => ga y * v (E.symm y))
  have hGrad : (∑ i, ⟪(hDu i).toLp (Du i), (hDv i).toLp (Dv i)⟫_ℝ) =
      ∑ k, ⟪(hDa k).toLp (Da k), (hDva k).toLp (Dva k)⟫_ℝ := by
    refine Fintype.sum_equiv j _ _ fun i ↦ ?_
    simpa only [Dva, j.symm_apply_apply] using
      inner_toLp_pull_axes E (hDa (j i)) (hDv i) (hDu i)
        ((hDv i).comp_measurePreserving E.symm.measurePreserving)
  have hEqX : freeMixedWeakForm (rate + B) hu hv hDu hDv = ⟪hg.toLp g, hv.toLp v⟫_ℝ := by
    rw [freeMixedWeakForm, hMass, hGrad, hForce]
    exact hEqY
  have hforce (x : X) : g x = f x + (B - W (labeledPositions x)) * u x := by
    have hFfin : F (labeledPositions x) ≠ ∞ := ((hFa _).trans_lt hA.lt_top).ne
    have hUfin : U (labeledPositions x) ≠ ∞ :=
      configSignedPathLaplace_ne_top hW hWbound hRate hF hA hFa hFint _
    have hBnonneg : 0 ≤ B - W (labeledPositions x) :=
      sub_nonneg.mpr ((le_abs_self _).trans (hWbound _))
    change (F (labeledPositions x) + ENNReal.ofReal (B - W (labeledPositions x)) *
      U (labeledPositions x)).toReal = _
    rw [ENNReal.toReal_add hFfin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUfin),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hBnonneg]
  exact unshift_bounded_weak_form (hW.comp continuous_labeledPositions.measurable)
    (fun x ↦ hWbound (labeledPositions x)) hu hv hf hg hDu hDv hforce hEqX

end C187.PassB
