/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberTransition

/-! # Brownian chamber density

Certificates for the determinant in `brownian_chamber_killed_transition`.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The determinant in `brownian_chamber_killed_transition` is integrable on the
whole endpoint space, including in dimension zero. -/
theorem integrable_brownian_chamber_det {n : ℕ} (T : ℝ≥0) (x : Fin n → ℝ) :
    Integrable (fun y : Fin n → ℝ =>
      Matrix.det (fun i j => gaussianPDFReal (x i) T (y j))) volume := by
  classical
  -- Each determinant term is a product of integrable one-coordinate densities.
  have hdet : (fun y : Fin n → ℝ =>
      Matrix.det (fun i j => gaussianPDFReal (x i) T (y j))) =
      fun y => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        ∏ i, gaussianPDFReal (x (σ i)) T (y i) :=
    funext fun y => Matrix.det_apply' _
  rw [hdet]
  exact integrable_finsetSum _ fun σ _ =>
    (Integrable.fintype_prod (fun i => integrable_gaussianPDFReal (x (σ i)) T)).const_mul _

/-- The determinant in `brownian_chamber_killed_transition` is continuous in
the endpoint vector. -/
theorem continuous_brownian_chamber_det {n : ℕ} (T : ℝ≥0) (x : Fin n → ℝ) :
    Continuous (fun y : Fin n → ℝ =>
      Matrix.det (fun i j => gaussianPDFReal (x i) T (y j))) := by
  -- Continuity follows from the finite determinant expansion and the Gaussian formula.
  unfold gaussianPDFReal
  fun_prop


private theorem exists_ordered_margin {n : ℕ} (a b : Fin n → ℝ)
    (hab : ∀ i j, i < j → b i < a j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j, i < j → b i + ε < a j - ε := by
  -- Finitely many strict gaps persist for sufficiently small positive margins.
  have hnear : ∀ᶠ ε : ℝ in nhds 0, ∀ i j, i < j → b i + ε < a j - ε := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases hij : i < j
    · have hh := (isOpen_lt
          (show Continuous (fun ε : ℝ => b i + ε) from continuous_const.add continuous_id)
          (show Continuous (fun ε : ℝ => a j - ε) from continuous_const.sub continuous_id)
          ).mem_nhds (x := 0) (by
            simpa only [Set.mem_ofPred_eq, add_zero, sub_zero] using (hab i j hij))
      exact Filter.Eventually.mono hh fun ε hε _ => hε
    · exact Filter.Eventually.of_forall fun _ h => (hij h).elim
  obtain ⟨ε, hε, hεnear⟩ := (hnear.and_frequently (frequently_gt_nhds (0 : ℝ))).exists
  exact ⟨ε, hεnear, hε⟩

private theorem chamber_eq_iUnion_boxes {n : ℕ} :
    {w : Fin n → ℝ | StrictMono w} =
      ⋃ q : {q : (Fin n → ℚ) × (Fin n → ℚ) //
        ∀ i j, i < j → (q.2 i : ℝ) < (q.1 j : ℝ)},
        Set.univ.pi (fun i => Set.Icc (q.val.1 i : ℝ) (q.val.2 i : ℝ)) := by
  classical
  -- Approximate each coordinate from both sides while preserving the strict gaps.
  ext w
  constructor
  · intro hw
    obtain ⟨ε, hε, hgap⟩ := exists_ordered_margin w w hw
    have hleft (i : Fin n) := exists_rat_btwn (show w i - ε < w i by linarith only [hε])
    have hright (i : Fin n) := exists_rat_btwn (show w i < w i + ε by linarith only [hε])
    choose a ha using hleft
    choose b hb using hright
    have hq : ∀ i j, i < j → (b i : ℝ) < (a j : ℝ) := by
      intro i j hij
      exact ((hb i).2.trans (hgap i j hij)).trans (ha j).1
    refine Set.mem_iUnion.mpr ⟨⟨(a, b), hq⟩, ?_⟩
    intro i _
    exact ⟨(ha i).2.le, (hb i).1.le⟩
  · intro hw
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hw
    intro i j hij
    exact ((hq i (Set.mem_univ i)).2.trans_lt (q.property i j hij)).trans_le
      (hq j (Set.mem_univ j)).1


private theorem exists_separated_box_in_open {n : ℕ} (y : Fin n → ℝ)
    (hy : StrictMono y) (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hyU : y ∈ U) :
    ∃ a b : Fin n → ℝ, (∀ i, a i < y i ∧ y i < b i) ∧
      (∀ i j, i < j → b i < a j) ∧
      Set.univ.pi (fun i => Set.Icc (a i) (b i)) ⊆ U := by
  classical
  obtain ⟨ε, hε, hgap⟩ := exists_ordered_margin y y hy
  obtain ⟨u, hu, hsub⟩ := isOpen_pi_iff'.mp hU y hyU
  -- Shrink each coordinate neighbourhood inside the gap-preserving interval.
  have hnb (i : Fin n) : u i ∩ Set.Ioo (y i - ε) (y i + ε) ∈ nhds (y i) := by
    apply Filter.inter_mem ((hu i).1.mem_nhds (hu i).2)
    exact Ioo_mem_nhds (by linarith only [hε]) (by linarith only [hε])
  have hbox (i : Fin n) := exists_Icc_mem_subset_of_mem_nhds (hnb i)
  choose a b hab hnh hsmall using hbox
  have hstrict (i : Fin n) : a i < y i ∧ y i < b i := Icc_mem_nhds_iff.mp (hnh i)
  refine ⟨a, b, hstrict, ?_, ?_⟩
  · intro i j hij
    have hb := (hsmall i ⟨(hstrict i).1.le.trans (hstrict i).2.le, le_rfl⟩).2.2
    have ha := (hsmall j ⟨le_rfl, (hstrict j).1.le.trans (hstrict j).2.le⟩).2.1
    exact (hb.trans (hgap i j hij)).trans ha
  · intro z hz
    apply hsub
    intro i hi
    exact (hsmall i (hz i hi)).1


/-- The determinant in `brownian_chamber_killed_transition` is nonnegative
on the ascending chamber. -/
theorem brownian_chamber_det_nonneg {n : ℕ}
    (W : Fin n → ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : ∀ i, IsBrownianReal (fun t w => w t) (W i).toMeasure)
    (T : ℝ≥0) (hT : 0 < T) (x : Fin n → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) (hy : StrictMono y) :
    0 ≤ Matrix.det (fun i j => gaussianPDFReal (x i) T (y j)) := by
  classical
  let d : (Fin n → ℝ) → ℝ := fun z =>
    Matrix.det (fun i j => gaussianPDFReal (x i) T (z j))
  by_contra hn
  have hdneg : d y < 0 := lt_of_not_ge hn
  let U := {z | d z < d y / 2}
  have hU : IsOpen U := isOpen_lt (continuous_brownian_chamber_det T x) continuous_const
  have hyU : y ∈ U := by dsimp [U]; linarith only [hdneg]
  obtain ⟨a, b, hab, hgap, hsub⟩ := exists_separated_box_in_open y hy U hU hyU
  let B : Fin n → Set ℝ := fun i => Set.Icc (a i) (b i)
  let K := Set.univ.pi B
  have hK : MeasurableSet K := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcompact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hfinite : volume K < ⊤ := hcompact.measure_lt_top
  have hnear : K ∈ nhds y := set_pi_mem_nhds Set.finite_univ
    (fun i _ => Icc_mem_nhds (hab i).1 (hab i).2)
  have hpos : 0 < volume K := Measure.measure_pos_of_mem_nhds volume hnear
  have hrealpos : 0 < (volume K).toReal := ENNReal.toReal_pos hpos.ne' hfinite.ne
  have horder : ∀ i j, i < j → ∀ p ∈ B i, ∀ q ∈ B j, p < q := by
    intro i j hij p hp q hq
    exact (hp.2.trans_lt (hgap i j hij)).trans_le hq.1
  -- The accepted ordered rectangle formula makes the determinant integral nonnegative.
  have hmass := (brownian_chamber_killed_transition W hW T hT x hx B hK horder).2
  have hnonneg : 0 ≤ ∫ z in K, d z := by
    rw [← hmass]
    exact ENNReal.toReal_nonneg
  -- On the chosen neighbourhood the integral is bounded by a negative constant.
  have hint := (integrable_brownian_chamber_det T x).integrableOn (s := K)
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hfinite⟩
  have hbound : (∫ z in K, d z) ≤ ∫ _ in K, d y / 2 := by
    apply integral_mono_ae hint (integrable_const _)
    filter_upwards [ae_restrict_mem hK] with z hz
    exact (hsub hz).le
  rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm] at hbound
  have hneg : (volume K).toReal * (d y / 2) < 0 := mul_neg_of_pos_of_neg hrealpos (by linarith only
    [hdneg])
  linarith only [hnonneg, hbound, hneg]


private theorem finite_measure_ext_rectangles {n : ℕ} (μ ν : Measure (Fin n → ℝ))
    [IsFiniteMeasure μ]
    (h : ∀ B : Fin n → Set ℝ, (∀ i, MeasurableSet (B i)) →
      μ (Set.univ.pi B) = ν (Set.univ.pi B)) : μ = ν := by
  classical
  -- Measurable products form a generating π-system, with the whole space as a finite cover.
  apply Measure.ext_of_generateFrom_of_iUnion
    (Set.univ.pi '' Set.univ.pi (fun _ : Fin n => {s : Set ℝ | MeasurableSet s}))
    (fun _ : ℕ => Set.univ) generateFrom_pi.symm isPiSystem_pi
  · simp only [Set.iUnion_const]
  · intro i
    refine ⟨fun _ => Set.univ, ?_, ?_⟩
    · intro j _
      change MeasurableSet (Set.univ : Set ℝ)
      exact MeasurableSet.univ
    · exact Set.pi_univ _
  · intro i
    exact measure_ne_top μ _
  · rintro s ⟨B, hB, rfl⟩
    exact h B (fun i => hB i (Set.mem_univ i))

/-- On an ordered measurable product, the density in
`brownian_chamber_killed_transition` gives the killed endpoint mass. -/
theorem brownian_chamber_killed_transition_density_product {n : ℕ}
    (W : Fin n → ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : ∀ i, IsBrownianReal (fun t w => w t) (W i).toMeasure)
    (T : ℝ≥0) (hT : 0 < T) (x : Fin n → ℝ) (hx : StrictMono x) :
    let Q := fun i => (W i).toMeasure.map (brownianChamberPath T (x i))
    let A := {X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) |
      ∀ u : Set.Icc (0 : ℝ) T, StrictMono (fun i => X i u)}
    let N := ((Measure.pi Q).restrict A).map
      (fun X => fun i => X i ⟨T, T.val_nonneg, le_rfl⟩)
    ∀ B : Fin n → Set ℝ, MeasurableSet (Set.univ.pi B) →
      (∀ i j, i < j → ∀ a ∈ B i, ∀ b ∈ B j, a < b) →
      N (Set.univ.pi B) =
        (volume.withDensity (fun y => ENNReal.ofReal
          (Matrix.det (fun i j => gaussianPDFReal (x i) T (y j))))) (Set.univ.pi B) := by
  classical
  intro Q A N B hB horder
  let d : (Fin n → ℝ) → ℝ := fun y =>
    Matrix.det (fun i j => gaussianPDFReal (x i) T (y j))
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.univ.pi B)] d := by
    filter_upwards [ae_restrict_mem hB] with y hy
    apply brownian_chamber_det_nonneg W hW T hT x hx y
    intro i j hij
    exact horder i j hij _ (hy i (Set.mem_univ i)) _ (hy j (Set.mem_univ j))
  have hformula := brownian_chamber_killed_transition W hW T hT x hx B hB horder
  have hreal := congrArg ENNReal.ofReal hformula.2
  -- Convert the real-valued formula to the nonnegative density integral.
  rw [ofReal_integral_eq_lintegral_ofReal hformula.1 hnonneg,
    ← withDensity_apply _ hB] at hreal
  rw [ENNReal.ofReal_toReal (measure_ne_top N _)] at hreal
  exact hreal


/-- The killed endpoint measure in `brownian_chamber_killed_transition` is
exactly the Gaussian determinant density restricted to the ascending chamber. -/
theorem brownian_chamber_killed_transition_density {n : ℕ}
    (W : Fin n → ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : ∀ i, IsBrownianReal (fun t w => w t) (W i).toMeasure)
    (T : ℝ≥0) (hT : 0 < T) (x : Fin n → ℝ) (hx : StrictMono x) :
    let Q := fun i => (W i).toMeasure.map (brownianChamberPath T (x i))
    let A := {X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) |
      ∀ u : Set.Icc (0 : ℝ) T, StrictMono (fun i => X i u)}
    let N := ((Measure.pi Q).restrict A).map
      (fun X => fun i => X i ⟨T, T.val_nonneg, le_rfl⟩)
    N = (volume.withDensity (fun y => ENNReal.ofReal
      (Matrix.det (fun i j => gaussianPDFReal (x i) T (y j))))).restrict
        {y | StrictMono y} := by
  classical
  intro Q A N
  let D : Measure (Fin n → ℝ) := volume.withDensity (fun y => ENNReal.ofReal
    (Matrix.det (fun i j => gaussianPDFReal (x i) T (y j))))
  let C : Set (Fin n → ℝ) := {y | StrictMono y}
  let e := fun X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) =>
    fun i => X i ⟨T, T.val_nonneg, le_rfl⟩
  have he : Measurable e := measurable_pi_iff.mpr fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hC : MeasurableSet C := by
    change MeasurableSet {y : Fin n → ℝ | ∀ i j, i < j → y i < y j}
    simp_rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro hij
    exact measurableSet_lt (measurable_pi_apply i : Measurable (fun y : Fin n → ℝ => y i))
      (measurable_pi_apply j : Measurable (fun y : Fin n → ℝ => y j))
  have hA : MeasurableSet A := measurableSet_ordered_paths
  -- The terminal vector of a path surviving through T belongs to the chamber.
  have hsupp : N.restrict C = N := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply (ae_map_iff he.aemeasurable hC).mpr
    filter_upwards [ae_restrict_mem hA] with X hX
    exact hX ⟨T, T.val_nonneg, le_rfl⟩
  -- Intersect each product with a separated compact box and compare its mass.
  have hbox (a b : Fin n → ℝ) (hab : ∀ i j, i < j → b i < a j) :
      N.restrict (Set.univ.pi fun i => Set.Icc (a i) (b i)) =
        D.restrict (Set.univ.pi fun i => Set.Icc (a i) (b i)) := by
    apply finite_measure_ext_rectangles
    intro B hB
    have hprod : MeasurableSet (Set.univ.pi B) := MeasurableSet.univ_pi hB
    rw [Measure.restrict_apply hprod, Measure.restrict_apply hprod, ← Set.pi_inter_distrib]
    apply brownian_chamber_killed_transition_density_product W hW T hT x hx
    · exact MeasurableSet.univ_pi fun i => (hB i).inter measurableSet_Icc
    · intro i j hij p hp q hq
      exact (hp.2.2.trans_lt (hab i j hij)).trans_le hq.2.1
  -- The countable rational boxes cover the chamber, so their restrictions agree there.
  have hchamber : N.restrict C = D.restrict C := by
    rw [show C = _ from chamber_eq_iUnion_boxes, Measure.restrict_iUnion_congr]
    intro q
    exact hbox _ _ q.property
  exact hsupp.symm.trans hchamber

end PathLaws
