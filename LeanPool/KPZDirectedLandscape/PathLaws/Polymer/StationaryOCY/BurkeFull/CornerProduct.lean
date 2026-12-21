/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.CornerWeights

/-! # Corner product -/

@[expose] public section

/-!
# The complete one-corner product law

Z, `rem:Stein-operators` and `eq:one-corner-product-law`. Compact
nonnegative weights identify every coordinate law, and the accepted compact
product theorem supplies the joint law with the entire upper vector.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF

namespace PRODUCT

/-- The upper ratios have positive coordinates; Z, `eq:upper-path-variables`. -/
def upperDomain (p q : ℕ) : Set (Fin (p + q) → ℝ) :=
  {u | ∀ r : Fin q, 0 < u (Fin.natAdd p r)}

/-- The lower coordinates consist of real increments and a positive ratio;
Z, `eq:one-corner-product-law`. -/
def lowerDomain (m : ℕ) : Fin (m + 1) → Set ℝ :=
  Fin.lastCases (Ioi 0) (fun _ => univ)

private theorem upperDomain_open (p q : ℕ) : IsOpen (upperDomain p q) := by
  have he : upperDomain p q = ⋂ r : Fin q, {u : Fin (p + q) → ℝ | 0 < u (Fin.natAdd p r)} := by
    ext u; simp only [upperDomain, mem_ofPred_eq, mem_iInter]
  rw [he]
  exact isOpen_iInter_of_finite fun r => isOpen_lt continuous_const (continuous_apply (Fin.natAdd p
    r))

private theorem lowerDomain_open (m : ℕ) (i : Fin (m + 1)) : IsOpen (lowerDomain m i) := by
  unfold lowerDomain
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.lastCases_last] using (isOpen_Ioi : IsOpen (Ioi (0 : ℝ)))
  · simpa only [Fin.lastCases_castSucc] using (isOpen_univ : IsOpen (univ : Set ℝ))

/-- Pull a compact test back to the original corner coordinates;
Z, `rem:Stein-operators`. -/
noncomputable def cornerTest {p q m : ℕ}
    (T : ((Fin (p + q) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ)
    (hT : is_compact_c1_test
      (upperDomain p q ×ˢ coordinateDomain (lowerDomain m)) T) : FullCornerTest p q m :=
  ⟨T ∘ pack (p + q) m, hT.1.comp (pack (p + q) m).contDiff,
    hT.2.1.comp_homeomorph (pack (p + q) m).toHomeomorph, by
      intro z hz
      have hdom := hT.2.2 ((tsupport_comp_subset_preimage T (pack (p + q) m).continuous) hz)
      exact ⟨by simpa only [coordinateDomain, lowerDomain, pack_apply, Fin.snoc_last,
        Fin.lastCases_last, mem_Ioi] using hdom.2 (Fin.last m), hdom.1⟩⟩

private theorem pack_horizontal (d m : ℕ) (j : Fin m) :
    pack d m ((0, Pi.single j 1), 0) = (0, Pi.single j.castSucc 1) := by
  classical
  apply Prod.ext
  · rfl
  · funext i
    refine Fin.lastCases ?_ (fun r => ?_) i
    · simp [pack_apply]
    · simp [pack_apply, Pi.single_apply, Fin.castSucc_inj]

private theorem pack_vertical (d m : ℕ) :
    pack d m ((0, 0), 1) = (0, Pi.single (Fin.last m) 1) := by
  classical
  apply Prod.ext
  · rfl
  · funext i
    refine Fin.lastCases ?_ (fun r => ?_) i
    · simp [pack_apply]
    · simp [pack_apply]

private theorem cornerTest_horizontal {p q m : ℕ}
    (T : ((Fin (p + q) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ)
    (hT : is_compact_c1_test
      (upperDomain p q ×ˢ coordinateDomain (lowerDomain m)) T)
    (j : Fin m) (z : (((Fin (p + q) → ℝ) × (Fin m → ℝ)) × ℝ)) :
    horizontalPartial (cornerTest T hT) j z =
      fderiv ℝ T (pack (p + q) m z) (0, Pi.single j.castSucc 1) := by
  have hd := (hT.1.differentiable one_ne_zero (pack (p + q) m z)).hasFDerivAt.comp z
    (pack (p + q) m).hasFDerivAt
  change fderiv ℝ (T ∘ pack (p + q) m) z _ = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ T (pack (p + q) m z)) (pack_horizontal (p + q) m j)

private theorem cornerTest_vertical {p q m : ℕ}
    (T : ((Fin (p + q) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ)
    (hT : is_compact_c1_test
      (upperDomain p q ×ˢ coordinateDomain (lowerDomain m)) T)
    (z : (((Fin (p + q) → ℝ) × (Fin m → ℝ)) × ℝ)) :
    verticalPartial (cornerTest T hT) z =
      fderiv ℝ T (pack (p + q) m z) (0, Pi.single (Fin.last m) 1) := by
  have hd := (hT.1.differentiable one_ne_zero (pack (p + q) m z)).hasFDerivAt.comp z
    (pack (p + q) m).hasFDerivAt
  change fderiv ℝ (T ∘ pack (p + q) m) z _ = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ T (pack (p + q) m z)) (pack_vertical (p + q) m)

/-- Separating the last coordinate of a finite product measure;
Z, `eq:one-corner-product-law`, including an empty increment family. -/
theorem map_pi_last (m : ℕ) (ν : Fin (m + 1) → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.pi ν).map (fun v => ((fun j : Fin m => v j.castSucc), v (Fin.last m))) =
      (Measure.pi (fun j : Fin m => ν j.castSucc)).prod (ν (Fin.last m)) := by
  have h := (measurePreserving_piFinSuccAbove ν (Fin.last m)).map_eq
  have hswap := (Measure.measurePreserving_swap (μ := ν (Fin.last m))
    (ν := Measure.pi (fun j : Fin m => ν ((Fin.last m).succAbove j)))).map_eq
  rw [← h, Measure.map_map measurable_swap (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).measurable] at hswap
  simp only [Fin.succAbove_last] at hswap
  convert hswap using 2
  funext v
  change (fun j => v j.castSucc, v (Fin.last m)) =
    (Fin.removeNth (Fin.last m) v, v (Fin.last m))
  apply Prod.ext
  · funext j
    exact congrArg v (Fin.succAbove_last_apply j).symm
  · rfl

end PRODUCT

open PRODUCT

/-- The full corner vector has the Gaussian–Gamma product law;
Z, `rem:Stein-operators` and `eq:one-corner-product-law`.
The exact Stein contracts are the parallel inputs from
KH-PROVE-BF-GAUSS and KH-PROVE-BF-GAMMA. -/
theorem corner_product_law_of_deps
    (hgauss : ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (_hind : iIndepFun (fun i M => M.val i) P)
    (x : DownRightPath n) {p q m : ℕ}
    (k : Fin p → Fin (n.val + 1)) (_hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r))
    (_hst : ∀ r, (s r).val < (t r).val)
    (ℓ : Fin q → Fin n.val) (_hℓ : Function.Injective ℓ)
    (_hℓ0 : ∀ r, 0 < (ℓ r).val)
    (a : Fin (m + 1) → ℝ) (_ha : StrictMono a)
    (_ha0 : a 0 = x.val 0) (f : FullCornerTest p q m) (j : Fin m),
    Integrable (fun M => X M a j * f.val (C M x k s t ℓ a)) P ∧
    Integrable (fun M => horizontalPartial f j (C M x k s t ℓ a)) P ∧
    (∫ M, X M a j * f.val (C M x k s t ℓ a) ∂P) =
      (a j.succ - a j.castSucc) *
        ∫ M, horizontalPartial f j (C M x k s t ℓ a) ∂P)
    (hgamma : ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (_hind : iIndepFun (fun i M => M.val i) P)
    (x : DownRightPath n) {p q m : ℕ}
    (k : Fin p → Fin (n.val + 1)) (_hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r))
    (_hst : ∀ r, (s r).val < (t r).val)
    (ℓ : Fin q → Fin n.val) (_hℓ : Function.Injective ℓ)
    (_hℓ0 : ∀ r, 0 < (ℓ r).val)
    (a : Fin (m + 1) → ℝ) (_ha : StrictMono a)
    (_ha0 : a 0 = x.val 0) (f : FullCornerTest p q m),
    Integrable (fun M =>
      G M (x.val 0) 0 * verticalPartial f (C M x k s t ℓ a) +
        (β.val⁻¹ - G M (x.val 0) 0 / β.val ^ 2) *
          f.val (C M x k s t ℓ a)) P ∧
    (∫ M,
      G M (x.val 0) 0 * verticalPartial f (C M x k s t ℓ a) +
        (β.val⁻¹ - G M (x.val 0) 0 / β.val ^ 2) *
          f.val (C M x k s t ℓ a) ∂P) = 0)
    {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (_hind : iIndepFun (fun i M => M.val i) P)
    (x : DownRightPath n) {p q m : ℕ}
    (k : Fin p → Fin (n.val + 1)) (_hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r))
    (_hst : ∀ r, (s r).val < (t r).val)
    (ℓ : Fin q → Fin n.val) (_hℓ : Function.Injective ℓ)
    (_hℓ0 : ∀ r, 0 < (ℓ r).val)
    (a : Fin (m + 1) → ℝ) (_ha : StrictMono a)
    (_ha0 : a 0 = x.val 0) :
    HasLaw
      (fun M => (U M x k s t ℓ, (X M a, G M (x.val 0) 0)))
      ((P.map (fun M => U M x k s t ℓ)).prod
        ((Measure.pi (fun j : Fin m =>
          gaussianReal 0
            ⟨a j.succ - a j.castSucc,
              (sub_pos.mpr (_ha j.castSucc_lt_succ)).le⟩)).prod
          (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹))) P := by
  let Y := fun M : Model β n.val => pack (p + q) m (C M x k s t ℓ a)
  have hY : Measurable Y := (pack (p + q) m).continuous.measurable.comp (measurable_C x k s t ℓ a)
  let μ := P.map Y
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr
    inferInstance
  have hYX (M : Model β n.val) (j : Fin m) : (Y M).2 j.castSucc = X M a j := by
    simp only [Y, pack_apply, C, Fin.snoc_castSucc]
  have hYG (M : Model β n.val) : (Y M).2 (Fin.last m) = G M (x.val 0) 0 := by
    simp only [Y, pack_apply, C, Fin.snoc_last]
  let ν : Fin (m + 1) → Measure ℝ := Fin.lastCases
    (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹)
    (fun j => gaussianReal 0 ⟨a j.succ - a j.castSucc,
      (sub_pos.mpr (_ha j.castSucc_lt_succ)).le⟩)
  have hshape : 0 < β.val⁻¹ := inv_pos.mpr β.property
  have hrate : 0 < (β.val ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos β.property)
  have : ∀ i, IsProbabilityMeasure (ν i) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [ν, Fin.lastCases_last] using isProbabilityMeasure_gammaMeasure hshape hrate
    · simp only [ν, Fin.lastCases_castSucc]
      exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0
        ⟨a j.succ - a j.castSucc, (sub_pos.mpr (_ha j.castSucc_lt_succ)).le⟩
  -- Positivity confines the actual joint law to the compact tests' open domain.
  have hCD : MeasurableSet (coordinateDomain (lowerDomain m)) := by
    have heq : coordinateDomain (lowerDomain m) = Set.pi univ (lowerDomain m) := by
      ext z
      simp only [coordinateDomain, mem_ofPred_eq, mem_pi, mem_univ, true_implies]
    rw [heq]
    exact MeasurableSet.pi countable_univ (fun i _ => (lowerDomain_open m i).measurableSet)
  have hdom : ∀ᵐ z ∂μ, z.1 ∈ upperDomain p q ∧ z.2 ∈ coordinateDomain (lowerDomain m) := by
    apply (ae_map_iff hY.aemeasurable ((upperDomain_open p q).measurableSet.prod hCD)).mpr
    apply Filter.Eventually.of_forall
    intro M
    refine ⟨fun r => ?_, fun i => ?_⟩
    · change 0 < U M x k s t ℓ (Fin.natAdd p r)
      rw [U, Fin.append_right]
      exact (vertical_ratio_provider M _ _).1
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Y, pack_apply, C, lowerDomain, Fin.lastCases_last, Fin.snoc_last, mem_Ioi]
        exact (vertical_ratio_provider M _ _).1
      · simp only [lowerDomain, Fin.lastCases_castSucc, mem_univ]
  have hνdom : ∀ i, ∀ᵐ z ∂ν i, z ∈ lowerDomain m i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [ν, lowerDomain, Fin.lastCases_last, mem_Ioi] using
        gammaMeasure_ae_pos_provider _ _ hshape hrate
    · simp only [lowerDomain, Fin.lastCases_castSucc, mem_univ, Filter.eventually_true]
  -- The two scalar characterizations identify every compact weighted coordinate law.
  have hprod : μ = (μ.map Prod.fst).prod (Measure.pi ν) := by
    apply eq_prod_pi_of_compact_weighted_coordinate_laws_provider
      (upperDomain p q) (lowerDomain m) (upperDomain_open p q) (lowerDomain_open m)
      μ ν hdom hνdom
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [ν, Fin.lastCases_last]
      apply weighted_gamma (upperDomain p q) (lowerDomain m) μ (Fin.last m)
        β.val⁻¹ (β.val ^ 2)⁻¹ hshape hrate (by simp only [lowerDomain, Fin.lastCases_last])
        (hdom.mono fun z hz => by
          simpa only [lowerDomain, Fin.lastCases_last, mem_Ioi] using hz.2 (Fin.last m))
      intro T hT
      let f := cornerTest T hT
      obtain ⟨hI, he⟩ := hgamma P _hB _hind x k _hk s t _hst ℓ _hℓ _hℓ0 a _ha _ha0 f
      have hc : Continuous (fun z => z.2 (Fin.last m) *
          fderiv ℝ T z (0, Pi.single (Fin.last m) 1) +
          (β.val⁻¹ - (β.val ^ 2)⁻¹ * z.2 (Fin.last m)) * T z) := by
        exact ((continuous_apply _ |>.comp continuous_snd).mul
          ((hT.1.continuous_fderiv (by norm_num)).clm_apply continuous_const)).add
          ((continuous_const.sub (continuous_const.mul (continuous_apply _ |>.comp
            continuous_snd))).mul
            hT.1.continuous)
      have hformula (M : Model β n.val) :
          (Y M).2 (Fin.last m) * fderiv ℝ T (Y M) (0, Pi.single (Fin.last m) 1) +
            (β.val⁻¹ - (β.val ^ 2)⁻¹ * (Y M).2 (Fin.last m)) * T (Y M) =
          G M (x.val 0) 0 * verticalPartial f (C M x k s t ℓ a) +
            (β.val⁻¹ - G M (x.val 0) 0 / β.val ^ 2) * f.val (C M x k s t ℓ a) := by
        rw [hYG, cornerTest_vertical]
        simp only [Y, f, cornerTest, Function.comp_def]
        ring
      refine ⟨(integrable_map_measure hc.aestronglyMeasurable hY.aemeasurable).mpr
        (hI.congr (.of_forall fun M => (hformula M).symm)), ?_⟩
      rw [integral_map hY.aemeasurable hc.aestronglyMeasurable]
      exact (integral_congr_ae (.of_forall hformula)).trans he
    · simp only [ν, Fin.lastCases_castSucc]
      apply weighted_gaussian (upperDomain p q) (lowerDomain m) μ j.castSucc
        ⟨a j.succ - a j.castSucc, (sub_pos.mpr (_ha j.castSucc_lt_succ)).le⟩
        (by simp only [lowerDomain, Fin.lastCases_castSucc])
      · apply (integrable_map_measure
          ((measurable_pi_apply j.castSucc).comp measurable_snd).aestronglyMeasurable
            hY.aemeasurable).mpr
        simpa only [Function.comp_def, hYX] using integrable_X P _hB a j
      · intro T hT
        let f := cornerTest T hT
        obtain ⟨hL, hD, he⟩ := hgauss P _hB _hind x k _hk s t _hst ℓ _hℓ _hℓ0 a _ha _ha0 f j
        have hcL : Continuous (fun z => z.2 j.castSucc * T z) :=
          ((continuous_apply _).comp continuous_snd).mul hT.1.continuous
        have hcD : Continuous (fun z => fderiv ℝ T z (0, Pi.single j.castSucc 1)) :=
          (hT.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
        refine ⟨(integrable_map_measure hcL.aestronglyMeasurable hY.aemeasurable).mpr ?_,
          (integrable_map_measure hcD.aestronglyMeasurable hY.aemeasurable).mpr ?_, ?_⟩
        · simpa only [Function.comp_def, hYX, Y, f, cornerTest] using hL
        · simpa only [Function.comp_def, Y, f, cornerTest_horizontal] using hD
        · rw [integral_map hY.aemeasurable hcL.aestronglyMeasurable,
            integral_map hY.aemeasurable hcD.aestronglyMeasurable]
          simp only [f, cornerTest_horizontal] at he
          simpa only [NNReal.toReal, hYX, Y, f, cornerTest, Function.comp_def] using he
  -- Undo the coordinate packing; product measures retain the entire upper marginal.
  let R := fun z : (Fin (p + q) → ℝ) × (Fin (m + 1) → ℝ) =>
    (z.1, ((fun j : Fin m => z.2 j.castSucc), z.2 (Fin.last m)))
  have hR : Measurable R := by fun_prop
  have hmap : μ.map R =
      (μ.map Prod.fst).prod ((Measure.pi (fun j : Fin m => ν j.castSucc)).prod (ν (Fin.last m)))
        := by
    conv_lhs => rw [hprod]
    have h := Measure.map_prod_map (μ.map Prod.fst) (Measure.pi ν) measurable_id
      (show Measurable (fun v : Fin (m + 1) → ℝ =>
        ((fun j : Fin m => v j.castSucc), v (Fin.last m))) by fun_prop)
    rw [Measure.map_id, map_pi_last] at h
    exact h.symm
  have hupper : μ.map Prod.fst = P.map (fun M => U M x k s t ℓ) := by
    rw [Measure.map_map measurable_fst hY]
    congr 1
  have hRY : R ∘ Y = (fun M => (U M x k s t ℓ, (X M a, G M (x.val 0) 0))) := by
    funext M
    simp only [Function.comp_def, R, Y, pack_apply, C, Fin.snoc_castSucc, Fin.snoc_last]
  rw [← hRY]
  refine ⟨(hR.comp hY).aemeasurable, ?_⟩
  rw [← Measure.map_map hR hY]
  change μ.map R = _
  rw [hmap, hupper]
  simp only [ν, Fin.lastCases_castSucc, Fin.lastCases_last]

end PathLaws.StationaryOCY.BF
