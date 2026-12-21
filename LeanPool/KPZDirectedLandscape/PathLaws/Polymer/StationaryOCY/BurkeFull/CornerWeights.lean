/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.Notation
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Characterization.SteinTools
public import LeanPool.KPZDirectedLandscape.PathLaws.Probability.ScalarLaws

/-! # Corner weights -/

@[expose] public section

/-!
# Compact weights at a Burke corner

Coordinate splitting and compact product tests for Z, `rem:Stein-operators`.
The scalar characterizations apply to finite weighted measures, including
zero mass. The upper coordinates remain arbitrary throughout.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF.PRODUCT

/-- Split a coordinate from its complement; Z, `rem:Stein-operators`. -/
noncomputable def split {d n : ℕ} (j : Fin n) :
    ((Fin d → ℝ) × (Fin n → ℝ)) ≃L[ℝ]
      (((Fin d → ℝ) × ({i : Fin n // i ≠ j} → ℝ)) × ℝ) := by
  classical
  exact LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (coordinateComplement j z, z.2 j)
      invFun := fun w => (w.1.1, fun i => if hi : i = j then w.2 else w.1.2 ⟨i, hi⟩)
      left_inv := by
        intro z
        refine Prod.ext ?_ ?_
        · rfl
        · funext i
          dsimp only [coordinateComplement]
          split_ifs with hi
          · exact congrArg z.2 hi.symm
          · rfl
      right_inv := by
        intro w
        apply Prod.ext
        · refine Prod.ext ?_ ?_
          · rfl
          · funext i
            exact dite_eq_right i.property
        · exact dite_eq_left rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Compact product tests after splitting a coordinate;
Z, `rem:Stein-operators`. -/
noncomputable def tensor {d n : ℕ} (U : Set (Fin d → ℝ)) (V : Fin n → Set ℝ)
    (j : Fin n)
    (h : ((Fin d → ℝ) × ({i : Fin n // i ≠ j} → ℝ)) → ℝ)
    (hh : is_compact_c1_test
      (U ×ˢ coordinateDomain (fun i : {i : Fin n // i ≠ j} => V i.val)) h)
    (f : ℝ → ℝ) (hf : is_compact_c1_test (V j) f) :
    {T : ((Fin d → ℝ) × (Fin n → ℝ)) → ℝ //
      is_compact_c1_test (U ×ˢ coordinateDomain V) T} := by
  let e := split (d := d) j
  let T := fun w : ((Fin d → ℝ) × ({i : Fin n // i ≠ j} → ℝ)) × ℝ =>
    h w.1 * f w.2
  have hT : HasCompactSupport T := by
    apply HasCompactSupport.of_support_subset_isCompact (hh.2.1.isCompact.prod hf.2.1.isCompact)
    intro z hz
    exact ⟨subset_tsupport _ (mul_ne_zero_iff.mp hz).1,
      subset_tsupport _ (mul_ne_zero_iff.mp hz).2⟩
  refine ⟨T ∘ e, (hh.1.comp (contDiff_fst.comp e.contDiff)).mul
    (hf.1.comp (contDiff_snd.comp e.contDiff)), hT.comp_homeomorph e.toHomeomorph, ?_⟩
  have hs : tsupport (T ∘ e) ⊆ e ⁻¹' (tsupport h ×ˢ tsupport f) := by
    apply closure_minimal
    · intro z hz
      exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz),
        subset_tsupport _ (right_ne_zero_of_mul hz)⟩
    · exact (isClosed_closure.prod isClosed_closure).preimage e.continuous
  intro z hz
  obtain ⟨hhz, hfz⟩ := hs hz
  have hu := hh.2.2 hhz
  have hv := hf.2.2 hfz
  refine ⟨hu.1, fun i => ?_⟩
  by_cases hi : i = j
  · subst i; exact hv
  · exact hu.2 ⟨i, hi⟩

/-- Only the scalar factor varies in its coordinate direction;
Z, `rem:Stein-operators`. -/
theorem tensor_partial {d n : ℕ} (U : Set (Fin d → ℝ)) (V : Fin n → Set ℝ)
    (j : Fin n)
    (h : ((Fin d → ℝ) × ({i : Fin n // i ≠ j} → ℝ)) → ℝ)
    (hh : is_compact_c1_test
      (U ×ˢ coordinateDomain (fun i : {i : Fin n // i ≠ j} => V i.val)) h)
    (f : ℝ → ℝ) (hf : is_compact_c1_test (V j) f)
    (z : (Fin d → ℝ) × (Fin n → ℝ)) :
    fderiv ℝ (tensor U V j h hh f hf).val z (0, Pi.single j 1) =
      h (coordinateComplement j z) * deriv f (z.2 j) := by
  classical
  let T := tensor U V j h hh f hf
  let e : (Fin d → ℝ) × (Fin n → ℝ) := (0, Pi.single j 1)
  have hline : HasDerivAt (fun u : ℝ => z + u • e) e 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
  have hd := (T.property.1.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp only [zero_smul, add_zero])
  have he (u : ℝ) : T.val (z + u • e) =
      h (coordinateComplement j z) * f (z.2 j + u) := by
    change h (coordinateComplement j (z + u • e)) * f ((z + u • e).2 j) = _
    congr 2
    · apply Prod.ext
      · change z.1 + u • (0 : Fin d → ℝ) = z.1
        rw [smul_zero, add_zero]
      · funext i
        change (z.2 + u • Pi.single j (1 : ℝ) : Fin n → ℝ) i.val = z.2 i.val
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne i.property, smul_zero, add_zero]
    · change (z.2 + u • Pi.single j (1 : ℝ) : Fin n → ℝ) j = z.2 j + u
      simp only [Pi.add_apply, Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one]
  simp only [Function.comp_def] at hd
  rw [funext he] at hd
  have hd' := ((hf.1.differentiable one_ne_zero (z.2 j)).hasDerivAt.comp_of_eq 0
    ((hasDerivAt_id (0 : ℝ)).const_add (z.2 j)) (by simp only [id_eq, add_zero])).const_mul
      (h (coordinateComplement j z))
  have heq := hd.unique hd'
  simpa only [mul_one] using heq

/-- Flatten the lower increments and ratio into one vector;
Z, `eq:one-corner-product-law`. -/
noncomputable def pack (d m : ℕ) :
    (((Fin d → ℝ) × (Fin m → ℝ)) × ℝ) ≃L[ℝ]
      ((Fin d → ℝ) × (Fin (m + 1) → ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (z.1.1, Fin.snoc z.1.2 z.2)
      invFun := fun w => ((w.1, fun i => w.2 i.castSucc), w.2 (Fin.last m))
      left_inv := by intro z; simp only [Fin.snoc_castSucc, Fin.snoc_last, Prod.mk.eta]
      right_inv := by
        intro w
        refine Prod.ext ?_ ?_
        · rfl
        · funext i
          change Fin.snoc (α := fun _ : Fin (m + 1) => ℝ)
            (fun j => w.2 j.castSucc) (w.2 (Fin.last m)) i = w.2 i
          exact Fin.lastCases (by rw [Fin.snoc_last]) (fun j => by rw [Fin.snoc_castSucc]) i
      map_add' := by
        intro z w
        refine Prod.ext ?_ ?_
        · rfl
        · funext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;>
            simp only [Fin.snoc_last, Fin.snoc_castSucc, Prod.fst_add, Prod.snd_add, Pi.add_apply]
      map_smul' := by
        intro c z
        refine Prod.ext ?_ ?_
        · rfl
        · funext i
          change Fin.snoc (α := fun _ : Fin (m + 1) => ℝ) (fun j => c • z.1.2 j)
            (c • z.2) i = c • Fin.snoc (α := fun _ : Fin (m + 1) => ℝ) z.1.2 z.2 i
          refine Fin.lastCases ?_ (fun j => ?_) i <;>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] }

/-- Packing appends the ratio to the lower increments;
Z, `eq:one-corner-product-law`. -/
theorem pack_apply (d m : ℕ) (z : (((Fin d → ℝ) × (Fin m → ℝ)) × ℝ)) :
    pack d m z = (z.1.1, Fin.snoc z.1.2 z.2) := rfl

/-- Fixed free energies are measurable; Z, `eq:Z`. -/
theorem measurable_F {β : PositiveReal} {n : ℕ} (u : ℝ) (k : Fin (n + 1)) :
    Measurable (fun M : Model β n => F M u k) :=
  (measurable_Z_F k).2.comp (measurable_id.prodMk measurable_const)

/-- Fixed ratios are measurable; Z, `eq:vertical`. -/
theorem measurable_G {β : PositiveReal} {n : ℕ} (u : ℝ) (i : Fin n) :
    Measurable (fun M : Model β n => G M u i) :=
  ((measurable_Z_F i.succ).1.comp (measurable_id.prodMk measurable_const)).div
    ((measurable_Z_F i.castSucc).1.comp (measurable_id.prodMk measurable_const))

/-- The full finite corner vector is measurable; Z, `eq:one-corner-product-law`. -/
theorem measurable_C {β : PositiveReal} {n : ℕ+} (x : DownRightPath n) {p q m : ℕ}
    (k : Fin p → Fin (n.val + 1)) (s t : (r : Fin p) → horizontalInterval x (k r))
    (ℓ : Fin q → Fin n.val) (a : Fin (m + 1) → ℝ) :
    Measurable (fun M : Model β n.val => C M x k s t ℓ a) := by
  have hh (i : Fin (n.val + 1)) (v : horizontalInterval x i) :
      Measurable (fun M : Model β n.val => horizontal M x i v) := by
    unfold horizontal horizontalAlong
    split_ifs
    · exact (measurable_F _ _).sub (measurable_F _ _)
    · exact (measurable_F _ _).sub (measurable_F _ _)
    · exact (measurable_F _ _).sub (measurable_F _ _)
  have hU : Measurable (fun M : Model β n.val => U M x k s t ℓ) := by
    apply Measurable.of_eval
    intro i
    refine Fin.addCases (fun r => ?_) (fun r => ?_) i
    · simp only [U, Fin.append_left]
      convert (hh (k r) (t r)).sub (hh (k r) (s r)) using 1
    · simpa only [U, Fin.append_right] using measurable_G (x.val (ℓ r)) (ℓ r)
  exact (hU.prodMk (Measurable.of_eval fun j =>
    (measurable_F _ _).sub (measurable_F _ _))).prodMk (measurable_G _ _)

/-- Log-partition moments give the first moment of each lower increment;
R, `LP_logZRL`, used in Z, `rem:Stein-operators`. -/
theorem integrable_X {β : PositiveReal} {n m : ℕ}
    (P : Measure (Model β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (a : Fin (m + 1) → ℝ) (j : Fin m) : Integrable (fun M => X M a j) P := by
  have hF (u : ℝ) : Integrable (fun M : Model β n => F M u 0) P := by
    obtain ⟨_, _, h⟩ := annealed_log_Z_moments P hB (0 : Fin (n + 1)) |u| (abs_nonneg u) 1
    have hi := (h u le_rfl).1
    simp only [pow_one] at hi
    have hl : Integrable (fun M : Model β n => Real.log (Z M u 0)) P :=
      hi.mono' (((measurable_Z_F (0 : Fin (n + 1))).1.comp
        (measurable_id.prodMk measurable_const)).log.aestronglyMeasurable)
        (.of_forall fun M => le_rfl)
    exact hl.const_mul β.val⁻¹
  exact (hF (a j.succ)).sub (hF (a j.castSucc))

/-- Compact complement weights preserve a Gaussian coordinate law;
Z, `rem:Stein-operators`. The first moment is required only for this coordinate. -/
theorem weighted_gaussian {d n : ℕ} (U : Set (Fin d → ℝ)) (V : Fin n → Set ℝ)
    (μ : Measure ((Fin d → ℝ) × (Fin n → ℝ))) [IsFiniteMeasure μ]
    (j : Fin n) (v : ℝ≥0) (hV : V j = univ)
    (hFirst : Integrable (fun z => z.2 j) μ)
    (hstein : ∀ T, is_compact_c1_test (U ×ˢ coordinateDomain V) T →
      Integrable (fun z => z.2 j * T z) μ ∧
      Integrable (fun z => fderiv ℝ T z (0, Pi.single j 1)) μ ∧
      (∫ z, z.2 j * T z ∂μ) = (v : ℝ) * ∫ z, fderiv ℝ T z (0, Pi.single j 1) ∂μ)
    (h : ((Fin d → ℝ) × ({i : Fin n // i ≠ j} → ℝ)) → ℝ)
    (hh : is_compact_c1_test
      (U ×ˢ coordinateDomain (fun i : {i : Fin n // i ≠ j} => V i.val)) h)
    (hn : ∀ z, 0 ≤ h z) :
    Integrable (fun z => h (coordinateComplement j z)) μ ∧
      weightedLaw μ (fun z => z.2 j)
        (fun z => Real.toNNReal (h (coordinateComplement j z)))
        ((measurable_pi_apply j).comp measurable_snd).aemeasurable
        (by
          have hc : Continuous (coordinateComplement (E := Fin d → ℝ) j) := by
            unfold coordinateComplement; fun_prop
          exact (hh.1.continuous.comp hc).measurable.real_toNNReal.aemeasurable) =
        ENNReal.ofReal (∫ z, h (coordinateComplement j z) ∂μ) • gaussianReal 0 v := by
  let Y := fun z : (Fin d → ℝ) × (Fin n → ℝ) => z.2 j
  let w := fun z => Real.toNNReal (h (coordinateComplement j z))
  have hY : Measurable Y := (measurable_pi_apply j).comp measurable_snd
  have hhM : Measurable (fun z => h (coordinateComplement j z)) :=
    hh.1.continuous.measurable.comp (by unfold coordinateComplement; fun_prop)
  have hwM : Measurable w := hhM.real_toNNReal
  have hwr z : (w z : ℝ) = h (coordinateComplement j z) := Real.coe_toNNReal _ (hn _)
  obtain ⟨B, hB⟩ := hh.2.1.exists_bound_of_continuous hh.1.continuous
  have hi : Integrable (fun z => h (coordinateComplement j z)) μ :=
    (integrable_const B).mono' hhM.aestronglyMeasurable (.of_forall fun z => hB _)
  have hwi : Integrable (fun z => (w z : ℝ)) μ := by simpa only [hwr] using hi
  let ρ := weightedLaw μ Y w hY.aemeasurable hwM.aemeasurable
  have : IsFiniteMeasure ρ := isFiniteMeasure_weightedLaw_provider μ Y w hY.aemeasurable hwi
  -- Bounded weights preserve the existing first moment.
  have hρFirst : Integrable (fun y : ℝ => y) ρ := by
    apply (integrable_weightedLaw_iff_provider μ Y w hY.aemeasurable hwM.aemeasurable
      id measurable_id.aestronglyMeasurable).mpr
    simpa only [hwr, id_eq] using
      hFirst.bdd_mul hhM.aestronglyMeasurable (.of_forall fun z => hB _)
  -- Product tests supply the finite weighted measure's scalar Stein identity.
  have hρStein : satisfies_compact_stein_identity id 0 v ρ := by
    intro f hf hfc
    have hft : is_compact_c1_test (V j) f := ⟨hf, hfc, by rw [hV]; exact subset_univ _⟩
    let T := tensor U V j h hh f hft
    obtain ⟨hL, hD, he⟩ := hstein T.val T.property
    have hLP : Integrable (fun z => (w z : ℝ) * ((Y z - 0) * f (Y z))) μ :=
      hL.congr (.of_forall fun z => by
        change Y z * (h (coordinateComplement j z) * f (Y z)) = _
        dsimp only
        rw [hwr]; ring)
    have hDP : Integrable (fun z => (w z : ℝ) * deriv f (Y z)) μ := by
      simpa only [T, tensor_partial, hwr] using hD
    have hLρ : Integrable (fun y : ℝ => (y - 0) * f y) ρ :=
      (integrable_weightedLaw_iff_provider μ Y w hY.aemeasurable hwM.aemeasurable _
        ((measurable_id.sub_const 0).mul hf.continuous.measurable).aestronglyMeasurable).mpr hLP
    have hDρ : Integrable (deriv f) ρ :=
      (integrable_weightedLaw_iff_provider μ Y w hY.aemeasurable hwM.aemeasurable _
        (hf.continuous_deriv le_rfl).aestronglyMeasurable).mpr hDP
    refine ⟨hLρ, hDρ, ?_⟩
    change (∫ y, (y - 0) * f y ∂ρ) = (v : ℝ) * ∫ y, deriv f y ∂ρ
    rw [(integral_weightedLaw_provider μ Y w hY.aemeasurable hwM.aemeasurable _ hLρ).2,
      (integral_weightedLaw_provider μ Y w hY.aemeasurable hwM.aemeasurable _ hDρ).2]
    simp only [T, tensor_partial] at he
    convert he using 1
    · apply integral_congr_ae
      exact .of_forall fun z => by
        change (w z : ℝ) * ((Y z - 0) * f (Y z)) = Y z * (h (coordinateComplement j z) * f (Y z))
        rw [hwr]; ring
    · simp only [hwr]; rfl
  have he := eq_smul_gaussianReal_of_compact_stein_provider ρ 0 v hρFirst hρStein
  rw [weightedLaw_univ_provider μ Y w hY.aemeasurable hwi] at he
  simp only [hwr] at he
  exact ⟨hi, he⟩

/-- Compact complement weights preserve a positive Gamma coordinate law;
Z, `rem:Stein-operators`, including zero weighted mass. -/
theorem weighted_gamma {d n : ℕ} (U : Set (Fin d → ℝ)) (V : Fin n → Set ℝ)
    (μ : Measure ((Fin d → ℝ) × (Fin n → ℝ))) [IsFiniteMeasure μ]
    (j : Fin n) (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hV : V j = Ioi 0)
    (hpos : ∀ᵐ z ∂μ, 0 < z.2 j)
    (hstein : ∀ T, is_compact_c1_test (U ×ˢ coordinateDomain V) T →
      Integrable (fun z => z.2 j * fderiv ℝ T z (0, Pi.single j 1) +
        (a - r * z.2 j) * T z) μ ∧
      (∫ z, z.2 j * fderiv ℝ T z (0, Pi.single j 1) + (a - r * z.2 j) * T z ∂μ) = 0)
    (h : ((Fin d → ℝ) × ({i : Fin n // i ≠ j} → ℝ)) → ℝ)
    (hh : is_compact_c1_test
      (U ×ˢ coordinateDomain (fun i : {i : Fin n // i ≠ j} => V i.val)) h)
    (hn : ∀ z, 0 ≤ h z) :
    Integrable (fun z => h (coordinateComplement j z)) μ ∧
      weightedLaw μ (fun z => z.2 j)
        (fun z => Real.toNNReal (h (coordinateComplement j z)))
        ((measurable_pi_apply j).comp measurable_snd).aemeasurable
        (by
          have hc : Continuous (coordinateComplement (E := Fin d → ℝ) j) := by
            unfold coordinateComplement; fun_prop
          exact (hh.1.continuous.comp hc).measurable.real_toNNReal.aemeasurable) =
        ENNReal.ofReal (∫ z, h (coordinateComplement j z) ∂μ) • gammaMeasure a r := by
  let Y := fun z : (Fin d → ℝ) × (Fin n → ℝ) => z.2 j
  let w := fun z => Real.toNNReal (h (coordinateComplement j z))
  have hY : Measurable Y := (measurable_pi_apply j).comp measurable_snd
  have hhM : Measurable (fun z => h (coordinateComplement j z)) :=
    hh.1.continuous.measurable.comp (by unfold coordinateComplement; fun_prop)
  have hwM : Measurable w := hhM.real_toNNReal
  have hwr z : (w z : ℝ) = h (coordinateComplement j z) := Real.coe_toNNReal _ (hn _)
  obtain ⟨B, hB⟩ := hh.2.1.exists_bound_of_continuous hh.1.continuous
  have hi : Integrable (fun z => h (coordinateComplement j z)) μ :=
    (integrable_const B).mono' hhM.aestronglyMeasurable (.of_forall fun z => hB _)
  have hwi : Integrable (fun z => (w z : ℝ)) μ := by simpa only [hwr] using hi
  let ρ := weightedLaw μ Y w hY.aemeasurable hwM.aemeasurable
  have : IsFiniteMeasure ρ := isFiniteMeasure_weightedLaw_provider μ Y w hY.aemeasurable hwi
  have hρpos : ∀ᵐ y ∂ρ, 0 < y :=
    (ae_map_iff (hY.aemeasurable.mono_ac (withDensity_absolutelyContinuous μ _))
      measurableSet_Ioi).mpr
      ((withDensity_absolutelyContinuous μ _).ae_le hpos)
  -- The combined Gamma operator is transported as one integrable function.
  have hρStein : satisfies_gamma_stein_identity ρ a r := by
    intro f hf
    have hft : is_compact_c1_test (V j) f := by rw [hV]; exact hf
    let T := tensor U V j h hh f hft
    obtain ⟨_, he⟩ := hstein T.val T.property
    have hscalar := integrable_gamma_stein_test ρ a r f hf
    refine ⟨hscalar, ?_⟩
    rw [(integral_weightedLaw_provider μ Y w hY.aemeasurable hwM.aemeasurable _ hscalar).2]
    convert he using 1
    apply integral_congr_ae
    exact .of_forall fun z => by
      dsimp only
      rw [hwr, tensor_partial]
      change h (coordinateComplement j z) * (z.2 j * deriv f (z.2 j) +
        (a - r * z.2 j) * f (z.2 j)) =
          z.2 j * (h (coordinateComplement j z) * deriv f (z.2 j)) +
            (a - r * z.2 j) * (h (coordinateComplement j z) * f (z.2 j))
      ring
  have he := (eq_smul_gammaMeasure_iff_stein_provider ρ a r ha hr hρpos).mpr hρStein
  rw [weightedLaw_univ_provider μ Y w hY.aemeasurable hwi] at he
  simp only [hwr] at he
  exact ⟨hi, he⟩

end PathLaws.StationaryOCY.BF.PRODUCT
