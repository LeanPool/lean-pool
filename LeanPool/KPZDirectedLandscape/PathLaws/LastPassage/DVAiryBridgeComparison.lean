/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.Analysis.Complex.ExponentialBounds
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryActualGridLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVBridgeComparisonRejection
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVBridgeSpliceComponentProjection
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.ConditioningMixtureVariation
public import Mathlib.MeasureTheory.Measure.SubFinite
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Analysis.PSeries

/-! # DV airy bridge comparison -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal ProbabilityTheory

namespace PathLaws

noncomputable section

/-- The overlap coupling used in DOV `E:scrBkcouple`: put the common part of
two probability laws on the diagonal and couple their residuals by a scaled
product. The disagreement mass is at most half the signed variation. -/
theorem exists_overlap_measure_coupling {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (μ ν : ProbabilityMeasure X) :
    ∃ π : ProbabilityMeasure (X × X), π.toMeasure.map Prod.fst = μ.toMeasure ∧
      π.toMeasure.map Prod.snd = ν.toMeasure ∧
      π.toMeasure {z | z.1 ≠ z.2} ≤
        ((μ.toMeasure.toSignedMeasure - ν.toMeasure.toSignedMeasure).totalVariation univ) / 2 := by
  let a := μ.toMeasure - ν.toMeasure
  let b := ν.toMeasure - μ.toMeasure
  let σ := μ.toMeasure - a
  let τ := ν.toMeasure - b
  -- The two residuals are the Jordan parts, so subtracting them leaves one common law.
  have ha : a + σ = μ.toMeasure :=
    (add_comm _ _).trans (Measure.sub_add_cancel_of_le Measure.sub_le)
  have hb : b + τ = ν.toMeasure :=
    (add_comm _ _).trans (Measure.sub_add_cancel_of_le Measure.sub_le)
  have hcommon : σ = τ := by
    apply Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
    have h := Measure.sub_toSignedMeasure_eq_toSignedMeasure_sub
      (μ := μ.toMeasure) (ν := ν.toMeasure)
    change μ.toMeasure.toSignedMeasure - ν.toMeasure.toSignedMeasure =
      a.toSignedMeasure - b.toSignedMeasure at h
    apply sub_eq_zero.mp
    calc
      σ.toSignedMeasure - τ.toSignedMeasure =
          ((a + σ).toSignedMeasure - (b + τ).toSignedMeasure) -
            (a.toSignedMeasure - b.toSignedMeasure) := by
        simp only [Measure.toSignedMeasure_add]
        abel
      _ = 0 := by
        rw [Measure.toSignedMeasure_congr ha, Measure.toSignedMeasure_congr hb, h, sub_self]
  rw [← hcommon] at hb
  have hinf : σ = μ.toMeasure ⊓ ν.toMeasure := by
    apply le_antisymm
    · exact le_inf ((Measure.le_add_left (le_refl σ) : σ ≤ a + σ).trans_eq ha)
        ((Measure.le_add_left (le_refl σ) : σ ≤ b + σ).trans_eq hb)
    · let ρ := μ.toMeasure ⊓ ν.toMeasure
      let : IsFiniteMeasure ρ := isFiniteMeasure_of_le μ.toMeasure (show ρ ≤ μ.toMeasure from
        inf_le_left)
      have hρ : μ.toMeasure - ρ + ρ = μ.toMeasure :=
        Measure.sub_add_cancel_of_le inf_le_left
      have hres : a ≤ μ.toMeasure - ρ := Measure.sub_le_of_le_add
        (calc
          μ.toMeasure = μ.toMeasure - ρ + ρ := hρ.symm
          _ ≤ μ.toMeasure - ρ + ν.toMeasure :=
            add_le_add_right (show ρ ≤ ν.toMeasure from inf_le_right) (μ.toMeasure - ρ))
      apply Measure.le_of_add_le_add_left (μ := a)
      rw [ha]
      exact (add_le_add_left hres ρ).trans_eq hρ
  let d := a univ
  have hd : d = b univ := by
    have h₁ := congrArg (fun (m : Measure X) => m univ) ha
    have h₂ := congrArg (fun (m : Measure X) => m univ) hb
    simp only [add_apply, measure_univ] at h₁ h₂
    exact (ENNReal.add_left_inj (measure_ne_top σ univ)).mp (h₁.trans h₂.symm)
  have htv : ((μ.toMeasure.toSignedMeasure - ν.toMeasure.toSignedMeasure).totalVariation univ) /
      2 = d := by
    rw [SignedMeasure.totalVariation, Measure.toJordanDecomposition_toSignedMeasure_sub]
    change (a univ + b univ) / 2 = d
    rw [← hd, ← two_mul, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
  -- Couple the residuals by their product, with total mass equal to either residual.
  let R : Measure (X × X) := d⁻¹ • a.prod b
  have hR₁ : R.map Prod.fst = a := by
    dsimp only [R]
    rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, ← hd, smul_smul]
    by_cases hzero : d = 0
    · have hz : a = 0 := Measure.measure_univ_eq_zero.mp hzero
      rw [hz, smul_zero]
    · rw [ENNReal.inv_mul_cancel hzero (measure_ne_top a univ), one_smul]
  have hR₂ : R.map Prod.snd = b := by
    dsimp only [R]
    rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, smul_smul]
    by_cases hzero : d = 0
    · have hz : b = 0 := Measure.measure_univ_eq_zero.mp (hd.symm.trans hzero)
      rw [hz, smul_zero]
    · rw [ENNReal.inv_mul_cancel hzero (measure_ne_top a univ), one_smul]
  -- The overlap is supported on pairs with equal coordinates.
  let diag : X → X × X := fun x => (x, x)
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  let π := R + (μ.toMeasure ⊓ ν.toMeasure).map diag
  have hπ₁ : π.map Prod.fst = μ.toMeasure := by
    dsimp only [π]
    rw [Measure.map_add _ _ measurable_fst, hR₁,
      Measure.map_map measurable_fst hdiag, show Prod.fst ∘ diag = id from rfl,
      Measure.map_id, ← hinf, ha]
  have hπ₂ : π.map Prod.snd = ν.toMeasure := by
    dsimp only [π]
    rw [Measure.map_add _ _ measurable_snd, hR₂,
      Measure.map_map measurable_snd hdiag, show Prod.snd ∘ diag = id from rfl,
      Measure.map_id, ← hinf, hb]
  have : IsProbabilityMeasure (π.map Prod.fst) := by rw [hπ₁]; infer_instance
  let : IsProbabilityMeasure π :=
    Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
  refine ⟨⟨π, inferInstance⟩, hπ₁, hπ₂, ?_⟩
  have hoff : MeasurableSet {z : X × X | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  change π _ ≤ _
  dsimp only [π]
  rw [htv, add_apply, Measure.map_apply hdiag hoff,
    show diag ⁻¹' {z : X × X | z.1 ≠ z.2} = ∅ by ext; simp [diag],
    measure_empty, add_zero]
  calc
    _ ≤ R univ := measure_mono (subset_univ _)
    _ = R.map Prod.fst univ := by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
    _ = d := by rw [hR₁]

private theorem totalVariation_map_sub_div_two_le {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : X → Y} (hf : Measurable f) :
    (((μ.map f).toSignedMeasure - (ν.map f).toSignedMeasure).totalVariation univ) / 2 ≤
      ((μ.toSignedMeasure - ν.toSignedMeasure).totalVariation univ) / 2 := by
  let s := μ.toSignedMeasure - ν.toSignedMeasure
  have hmap : s.map f = (μ.map f).toSignedMeasure - (ν.map f).toSignedMeasure := by
    ext E hE
    rw [VectorMeasure.map_apply _ hf hE, Measure.toSignedMeasure_sub_apply hE,
      measureReal_def, measureReal_def, Measure.map_apply hf hE, Measure.map_apply hf hE]
    exact Measure.toSignedMeasure_sub_apply (hf hE)
  simp only [← hmap, SignedMeasure.totalVariation_eq_variation]
  apply ENNReal.div_le_div_right
  exact (VectorMeasure.variation_map_le (μ := s) (φ := f) univ).trans_eq
    (by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ])

end

namespace LastPassage

open PathLaws.DL PathLaws.BrownianBridgeGibbs
open AiryBridgeGraph AiryBridgeCellGluing AiryBridgeGridMixture
open DVAiryActualGridGibbs DVAiryActualGridLaw
open DVBridgeSpliceEvents DVBridgeSpliceKernel DVBridgeSpliceProjection
open DVBridgeSpliceComponentProjection

noncomputable section

local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))

private theorem paddedLaw_toMeasure (n : ℕ) : (paddedLaw n).toMeasure =
    (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).toMeasure.map
      (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0) := rfl

private theorem measurable_topSlab (k : ℕ) (t : ℝ) :
    Measurable (fun (L : LineEnsemble) (i : Fin k) => (L i.val).restrict (Icc 0 t)) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact (ContinuousMap.measurable_eval u.val).comp (measurable_pi_apply i.val)

private theorem splice_budget_totalVariation
    (P : ProbabilityMeasure LineEnsemble) (hP : Tendsto paddedLaw atTop (𝓝 P))
    (hstrict : ∀ᵐ L ∂P.toMeasure, ∀ s : ℝ, StrictAnti (fun i : ℕ => L i s))
    {k ℓ : ℕ} (hk : 0 < k) (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hδ : 0 < δ)
    (Good : Set (legalObservations k ℓ t ht hℓ hk)) (hGood : MeasurableSet Good)
    (a b : ℝ≥0∞)
    (hbad : (P.toMeasure.map (gridObservation k ℓ t)).comap
      (Subtype.val : legalObservations k ℓ t ht hℓ hk → _) Goodᶜ ≤ a)
    (hreject : ∀ h ∈ Good, spliceKernel t ht hℓ δ hk h
      (Prod.mk h.val ⁻¹' physicalAcceptance t ht hℓ)ᶜ ≤ b) :
    let hlegal := ae_legal_grid k ℓ t P.toMeasure hstrict
    let B := gridMixture k ℓ t ht hℓ δ P.toMeasure hlegal
    let _ : IsProbabilityMeasure B := gridMixture_isProbability k ℓ t ht hℓ δ _ hlegal
    let top := fun (f : Fin (2 * k) → C(Icc (0 : ℝ) t, ℝ)) (i : Fin k) =>
      f ⟨i.val, by omega⟩
    let A := P.toMeasure.map (fun (L : LineEnsemble) (i : Fin k) => (L i.val).restrict (Icc 0 t))
    (((B.map top).toSignedMeasure - A.toSignedMeasure).totalVariation univ) / 2 ≤ a + b := by
  classical
  intro hlegal B hB top A
  let S := legalObservations k ℓ t ht hℓ hk
  let H := gridObservation k ℓ t
  let ν₀ := P.toMeasure.map H
  let ν := ν₀.comap (Subtype.val : S → _)
  let grid (h : S) : legalGrids k ℓ := ⟨h.val.1, h.property.1⟩
  have hH : Measurable H := measurable_gridObservation k ℓ t
  have hgrid : Measurable grid := (measurable_fst.comp measurable_subtype_coe).subtype_mk
  -- Keep the full wall in the common observation law. Its grid marginal mixes B.
  obtain ⟨hfull, hgridLaw⟩ := parabolicAiry_grid_legal P hstrict hk hℓ t ht
  have hν : ν.map Subtype.val = ν₀ := by
    dsimp only [ν]
    rw [map_comap_subtype_coe (measurableSet_legalObservations k ℓ t ht hℓ hk)]
    apply Measure.restrict_eq_self_of_ae_mem
    have hS : MeasurableSet S := measurableSet_legalObservations k ℓ t ht hℓ hk
    change ν₀ S = 1 at hfull
    have hmass : ν₀ univ = 1 := (Measure.map_apply hH MeasurableSet.univ).trans measure_univ
    apply ae_iff.2
    change ν₀ Sᶜ = 0
    rw [measure_compl hS (measure_ne_top ν₀ S), hfull, hmass, tsub_self]
  have : IsProbabilityMeasure ν₀ := (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2
    inferInstance
  have : IsProbabilityMeasure (ν.map Subtype.val) := by rw [hν]; infer_instance
  let : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_of_map measurable_subtype_coe.aemeasurable
  let κ := spliceKernel t ht hℓ δ hk
  let η := (gridKernel (k := k) t ht hℓ).comap (Subtype.val : S → _) measurable_subtype_coe
  have : IsMarkovKernel κ := spliceKernel_markov t ht hℓ δ hk
  have : IsMarkovKernel η := legalGridKernel_markov t ht hℓ hk
  let G (h : S) := Prod.mk h.val ⁻¹' physicalAcceptance t ht hℓ
  let cost : S → ℝ≥0∞ := Good.piecewise (fun _ => b) (fun _ => 1)
  have hcost : Measurable cost := Measurable.piecewise hGood measurable_const measurable_const
  -- DV (64) and (68): charge conditional rejection on Good and unit mass outside it.
  have htv := totalVariation_mixture_cond_le ν κ η G cost hcost (ae_of_all _ (fun h => by
    have hG := (measurableSet_physicalAcceptance (k := k) t ht hℓ).preimage
      (measurable_const.prodMk measurable_id : Measurable (Prod.mk h.val))
    obtain ⟨hpos, heq⟩ := spliceKernel_conditioning t ht hℓ δ hk h
    refine ⟨hG, hpos.ne', heq, ?_⟩
    by_cases hh : h ∈ Good
    · simpa only [cost, piecewise_eq_of_mem _ _ _ hh] using hreject h hh
    · simpa only [cost, piecewise_eq_of_notMem _ _ _ hh] using
        (prob_le_one : κ h (G h)ᶜ ≤ 1)))
  have hmean : (∫⁻ h, cost h ∂ν) ≤ a + b := by
    dsimp only [cost]
    rw [lintegral_piecewise hGood.nullMeasurableSet, lintegral_const, lintegral_const,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ, one_mul, add_comm]
    apply add_le_add hbad
    calc
      b * ν Good ≤ b * 1 := by gcongr; exact prob_le_one
      _ = b := mul_one b
  let glue := glueCellsTotal (2 * k) ℓ t ht hℓ
  have hglue : Measurable glue := measurable_glueCellsTotal (2 * k) ℓ t ht hℓ
  have htop : Measurable top := Measurable.of_eval fun i => measurable_pi_apply _
  have hread : Measurable (top ∘ glue) := htop.comp hglue
  -- The actual joint grid law has second marginal equal to the mixture of η.
  have hη : η ∘ₘ ν = P.toMeasure.map (gridCells k ℓ t) := by
    have hj := (parabolicAiry_grid_joint paddedLaw paddedLaw_toMeasure P hP hstrict
      hk hℓ t ht).1
    have hsnd := congrArg Measure.snd hj
    rw [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd
      (hH.prodMk (measurable_gridCells k ℓ t))] at hsnd
    change P.toMeasure.map (gridCells k ℓ t) = gridKernel (k := k) t ht hℓ ∘ₘ ν₀ at hsnd
    rw [hsnd]
    ext E hE
    rw [Measure.bind_apply hE η.aemeasurable, Measure.bind_apply hE
      (gridKernel (k := k) t ht hℓ).aemeasurable, ← hν,
      lintegral_map ((gridKernel (k := k) t ht hℓ).measurable_coe hE) measurable_subtype_coe]
    rfl
  have hA : (η ∘ₘ ν).map (top ∘ glue) = A := by
    rw [hη, Measure.map_map hread (measurable_gridCells k ℓ t)]
    congr 1
    funext L i
    have hmatch : gridCells k ℓ t L ∈ matchingGridCells k ℓ t ht hℓ := by
      intro j r s _ u hu hv _
      rfl
    change (glue (gridCells k ℓ t L)) ⟨i.val, _⟩ = (L i.val).restrict (Icc 0 t)
    rw [show glue (gridCells k ℓ t L) =
      glueCells (2 * k) ℓ t ht hℓ ⟨gridCells k ℓ t L, hmatch⟩ from
      glueCellsTotal_apply (2 * k) ℓ t ht hℓ ⟨gridCells k ℓ t L, hmatch⟩]
    ext u
    obtain ⟨r, hr⟩ := mem_iUnion.mp
      (show u ∈ ⋃ r, cell t ℓ r by rw [cell_cover t ℓ hℓ]; exact mem_univ u)
    exact concatenate_apply t ht ℓ hℓ _ r ⟨u, hr⟩
  -- The joint top-row splice law agrees with the literal conditional bridge sample.
  change ν.map grid = legalObservationLaw k ℓ t P.toMeasure at hgridLaw
  have hBmix : (κ ∘ₘ ν).map (top ∘ glue) = B.map top := by
    ext E hE
    have hm : Measurable (fun g => conditionalLaw (k := k) t ht hℓ δ g (top ⁻¹' E)) :=
      (Measure.measurable_coe (htop hE)).comp (measurable_conditionalLaw t ht hℓ δ)
    rw [Measure.map_apply hread hE, Measure.bind_apply (hread hE) κ.aemeasurable,
      Measure.map_apply htop hE, show B = (ν.map grid).bind (conditionalLaw t ht hℓ δ) by
        rw [hgridLaw]; rfl,
      Measure.bind_apply (htop hE) (measurable_conditionalLaw t ht hℓ δ).aemeasurable,
      lintegral_map hm hgrid]
    apply lintegral_congr
    intro h
    have hfiber := (spliceKernel_slab_laws t ht hℓ δ hδ hk h).1
    change ((κ h).map glue).map top = (conditionalLaw t ht hℓ δ (grid h)).map top at hfiber
    rw [Measure.map_map htop hglue] at hfiber
    exact (Measure.map_apply hread hE).symm.trans
      ((congrArg (fun m : Measure _ => m E) hfiber).trans (Measure.map_apply htop hE))
  -- Contract variation under gluing and projection, then restore the target order.
  have hc := totalVariation_map_sub_div_two_le (η ∘ₘ ν) (κ ∘ₘ ν) hread
  rw [Measure.toSignedMeasure_congr hA, Measure.toSignedMeasure_congr hBmix] at hc
  rw [← neg_sub, SignedMeasure.totalVariation_neg]
  exact hc.trans (htv.trans hmean)

/-- DV Theorem 7.2 and DOV `T:bridge-rep` compare the actual Airy slab to
the literal grid mixture, using half the signed total variation. -/
theorem parabolicAiry_top_gridMixture_totalVariation :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ (P : ProbabilityMeasure LineEnsemble), Tendsto paddedLaw atTop (𝓝 P) →
      ∀ (k ℓ : ℕ) (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (hk : 3 ≤ k) (γ : ℝ),
        c * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ → γ ≤ 2 →
        t * (k : ℝ) ^ ((2 : ℝ) / 3 + γ) ≤ ℓ →
        let μ := P.toMeasure
        let δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
        ∃ hlegal : ∀ᵐ L ∂μ, observations (2 * k) ℓ t L ∈ legalGrids k ℓ,
          let B := gridMixture k ℓ t ht hℓ δ μ hlegal
          let _ : IsProbabilityMeasure B := gridMixture_isProbability k ℓ t ht hℓ δ μ hlegal
          let projectTop := fun (f : Fin (2 * k) → C(Icc (0 : ℝ) t, ℝ)) (i : Fin k) =>
            f ⟨i.val, by omega⟩
          let A := μ.map (fun (L : LineEnsemble) (i : Fin k) => (L i.val).restrict (Icc 0 t))
          (((B.map projectTop).toSignedMeasure - A.toSignedMeasure).totalVariation univ) / 2 ≤
            ENNReal.ofReal ((ℓ : ℝ) * Real.exp (-d * γ * (k : ℝ) ^ (γ / 12))) := by
  obtain ⟨c₀, d₀, C, d₁, hc₀, hd₀, hC, hd₁, hrejection⟩ := dv_bridge_comparison_rejection
  obtain ⟨c₁, d₂, hc₁, hd₂, habsorb⟩ := dv_bridge_conditional_absorption C d₁ hC.le hd₁
  let d := min d₀ d₂ / 2
  have hd : 0 < d := half_pos (lt_min hd₀ hd₂)
  let R := max 1 (Real.log 2 / d)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨c₂, _, hscale⟩ := dv_bridge_cutoff_log_scales R hR
  let c := max c₀ (max c₁ c₂)
  refine ⟨c, d, hc₀.trans_le (le_max_left _ _), hd, ?_⟩
  intro P hP k ℓ t ht hℓ hk γ hcut hγ hmesh μ δ
  -- Identify the strict order and the clock limits on this very same path law.
  obtain ⟨P₀, hP₀, hstrict, hrect⟩ :=
    rescaledMelon_actual_ordered_padded_path_limit paddedLaw paddedLaw_toMeasure
  have hsame : P₀ = P := tendsto_nhds_unique hP₀ hP
  subst P₀
  refine ⟨ae_legal_grid k ℓ t μ hstrict, ?_⟩
  have hlog : 1 < Real.log (k : ℝ) := by
    have h3 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).2
      Real.exp_one_lt_three
    exact h3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  have htransfer {c' : ℝ} (hle : c' ≤ c) :
      c' * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.log_pos hlog).le)
      (zero_le_one.trans hlog.le)).trans_lt hcut
  let U := (k : ℝ) ^ (γ / 12)
  let a := (ℓ : ℝ) * Real.exp (-d₀ * γ * U)
  let b := 8 * (k : ℝ) * ℓ * Real.exp (-(U ^ 4) / 64) +
    2 * (k : ℝ) * ℓ * Real.exp (C * U - d₁ * U ^ 6)
  obtain ⟨hGood, hbad, hreject⟩ := hrejection paddedLaw paddedLaw_toMeasure P hP hstrict hrect
    k hk t ht γ (htransfer (le_max_left _ _)) hγ ℓ hmesh
  have htv := splice_budget_totalVariation P hP hstrict (by omega : 0 < k) t ht hℓ δ
    (by dsimp [δ]; positivity) _ hGood (ENNReal.ofReal a) (ENNReal.ofReal b) hbad
    (fun h hh => (hreject h hh).2)
  -- Absorb the exact two conditional terms and the exceptional observation mass.
  have hb : b ≤ (ℓ : ℝ) * Real.exp (-d₂ * γ * U) :=
    habsorb k ℓ γ hk hγ (htransfer ((le_max_left _ _).trans (le_max_right _ _)))
  obtain ⟨hRγ, _, hRU⟩ := hscale k γ hk hγ
    (htransfer ((le_max_right _ _).trans (le_max_right _ _)))
  have hγpos : 0 < γ := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn (zero_le_one.trans hlog.le)
    linarith
  have hγU : 0 ≤ γ * U := by dsimp [U]; positivity
  have hlog2 : Real.log 2 ≤ d * γ * U := by
    have h₁ : Real.log 2 ≤ d * R :=
      (div_le_iff₀ hd).mp (le_max_right _ _) |>.trans_eq (mul_comm _ _)
    have hlogU : Real.log (k : ℝ) ≤ U := by
      calc
        Real.log (k : ℝ) = 1 * Real.log (k : ℝ) := (one_mul _).symm
        _ ≤ R * Real.log (k : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hlog.le)
        _ ≤ U := hRU
    have h₂ : R ≤ γ * U := hRγ.le.trans (mul_le_mul_of_nonneg_left hlogU hγpos.le)
    exact h₁.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h₂ hd.le)
  have hexp (e : ℝ) (he : min d₀ d₂ ≤ e) :
      Real.exp (-e * γ * U) ≤ Real.exp (-d * γ * U) / 2 := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right he hγU
    dsimp [d] at hlog2 ⊢
    nlinarith only [hh, hlog2]
  have ha' := mul_le_mul_of_nonneg_left (hexp d₀ (min_le_left _ _)) (Nat.cast_nonneg ℓ)
  have hb' := hb.trans (mul_le_mul_of_nonneg_left (hexp d₂ (min_le_right _ _)) (Nat.cast_nonneg ℓ))
  refine htv.trans ?_
  rw [← ENNReal.ofReal_add (by dsimp [a]; positivity) (by dsimp [b]; positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [a] at ha' ⊢
  linarith only [ha', hb']

/-- DOV `E:scrBkcouple` at the optimized mesh. The two marginals of
each coupling are the actual top Airy slab and the top of the literal
comparison mixture. -/
theorem parabolicAiry_top_gridMixture_summable_coupling
    (P : ProbabilityMeasure LineEnsemble) (hP : Tendsto paddedLaw atTop (𝓝 P))
    (x : ℝ) (hx : 0 < x) :
    let k (n : ℕ) := n + 2
    let ℓ (n : ℕ) := ⌈x * (k n : ℝ) ^ ((6 : ℝ) / 7)⌉₊
    let δ (n : ℕ) := (k n : ℝ) ^ (-(8 : ℝ) / 21)
    let E (n : ℕ) := Fin (k n) → C(Icc (0 : ℝ) x, ℝ)
    ∃ (hlegal : ∀ n, ∀ᵐ L ∂P.toMeasure,
        observations (2 * k n) (ℓ n) x L ∈ legalGrids (k n) (ℓ n))
      (π : ∀ n, ProbabilityMeasure (E n × E n)),
      (∀ n, (π n).toMeasure.map Prod.fst =
        P.toMeasure.map (fun (L : LineEnsemble) (i : Fin (k n)) => (L i.val).restrict (Icc 0 x))) ∧
      (∀ (n) (hℓ : 0 < ℓ n), (π n).toMeasure.map Prod.snd =
        (gridMixture (k n) (ℓ n) x hx hℓ (δ n) P.toMeasure (hlegal n)).map
          (fun (f : Fin (2 * k n) → C(Icc (0 : ℝ) x, ℝ)) (i : Fin (k n)) =>
            f ⟨i.val, i.isLt.trans_le (Nat.le_mul_of_pos_left _ (by decide))⟩)) ∧
      Summable (fun n => (π n).toMeasure.real {q | q.1 ≠ q.2}) := by
  intro k ℓ δ E
  obtain ⟨c, d, hc, hd, htv⟩ := parabolicAiry_top_gridMixture_totalVariation
  obtain ⟨P₀, hP₀, hstrict, _⟩ :=
    rescaledMelon_actual_ordered_padded_path_limit paddedLaw paddedLaw_toMeasure
  have hsame : P₀ = P := tendsto_nhds_unique hP₀ hP
  subst P₀
  let γ : ℝ := 4 / 21
  have hγ : 0 < γ := by norm_num [γ]
  have hpower : (2 : ℝ) / 3 + γ = 6 / 7 := by norm_num [γ]
  have hspacing : -(1 : ℝ) / 3 - γ / 4 = -(8 : ℝ) / 21 := by norm_num [γ]
  have hkpos (n : ℕ) : (0 : ℝ) < k n := by dsimp [k]; positivity
  have hmesh (n : ℕ) : x * (k n : ℝ) ^ ((2 : ℝ) / 3 + γ) ≤ ℓ n := by
    rw [hpower]
    exact Nat.le_ceil _
  have hℓ (n : ℕ) : 0 < ℓ n := by
    have hp : 0 < x * (k n : ℝ) ^ ((2 : ℝ) / 3 + γ) := by positivity
    exact_mod_cast hp.trans_le (hmesh n)
  let hlegal := fun n => ae_legal_grid (k n) (ℓ n) x P.toMeasure hstrict
  let slab (n : ℕ) (L : LineEnsemble) : E n := fun i => (L i.val).restrict (Icc 0 x)
  let top (n : ℕ) (f : Fin (2 * k n) → C(Icc 0 x, ℝ)) : E n :=
    fun i => f ⟨i.val, i.isLt.trans_le (Nat.le_mul_of_pos_left _ (by decide))⟩
  let A (n : ℕ) : ProbabilityMeasure (E n) :=
    ⟨P.toMeasure.map (slab n), (Measure.isProbabilityMeasure_map_iff
      (measurable_topSlab (k n) x).aemeasurable).2 inferInstance⟩
  let B (n : ℕ) : ProbabilityMeasure (E n) := by
    let := gridMixture_isProbability (k n) (ℓ n) x hx (hℓ n) (δ n) _ (hlegal n)
    have htop : Measurable (top n) := Measurable.of_eval fun i => measurable_pi_apply _
    exact ⟨(gridMixture (k n) (ℓ n) x hx (hℓ n) (δ n) _ (hlegal n)).map (top n),
      (Measure.isProbabilityMeasure_map_iff htop.aemeasurable).2 inferInstance⟩
  -- Choose overlap couplings for every rank, including the finitely many below the cutoff.
  choose π hf hs hπ using fun n => exists_overlap_measure_coupling (A n) (B n)
  refine ⟨hlegal, π, hf, fun n _ => hs n, ?_⟩
  have hkAtTop : Tendsto (fun n : ℕ => (k n : ℝ)) atTop atTop := by
    simpa only [k, Nat.cast_add, Nat.cast_ofNat] using
      tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hlogAtTop := Real.tendsto_log_atTop.comp hkAtTop
  have hcut : ∀ᶠ n in atTop,
      c * Real.log (Real.log (k n : ℝ)) / Real.log (k n : ℝ) < γ := by
    have he := Real.isLittleO_log_id_atTop.bound (show 0 < γ / (2 * c) by positivity)
    filter_upwards [hlogAtTop.eventually he, hlogAtTop.eventually (eventually_gt_atTop 0)]
      with n hn hlog
    change 0 < Real.log (k n : ℝ) at hlog
    change ‖Real.log (Real.log (k n : ℝ))‖ ≤ γ / (2 * c) * ‖Real.log (k n : ℝ)‖ at hn
    rw [Real.norm_of_nonneg hlog.le, Real.norm_eq_abs] at hn
    have hle := (le_abs_self (Real.log (Real.log (k n : ℝ)))).trans hn
    apply (div_lt_iff₀ hlog).2
    have hc' := mul_le_mul_of_nonneg_left hle hc.le
    have heq : c * (γ / (2 * c) * Real.log (k n : ℝ)) =
        γ * Real.log (k n : ℝ) / 2 := by field_simp
    rw [heq] at hc'
    exact hc'.trans_lt (half_lt_self (mul_pos hγ hlog))
  -- The ceiling grows at most linearly. The stretched exponential eventually beats k⁻³.
  have hsum : Summable (fun n : ℕ => (x + 1) * (k n : ℝ) ^ (-2 : ℝ)) :=
    ((summable_nat_add_iff 2).2 (Real.summable_nat_rpow.mpr (by norm_num))).mul_left _
  apply hsum.of_norm_bounded_eventually_nat
  have hdecay := (isLittleO_log_rpow_atTop (show 0 < γ / 12 by positivity)).bound
    (show 0 < d * γ / 3 by positivity)
  filter_upwards [hcut, eventually_ge_atTop 1, hkAtTop.eventually hdecay] with n hcutn hn hdecayn
  have hk3 : 3 ≤ k n := by dsimp [k]; omega
  have hkn : 1 ≤ (k n : ℝ) := by exact_mod_cast (show 1 ≤ k n by omega)
  have hℓbound : (ℓ n : ℝ) ≤ (x + 1) * (k n : ℝ) := by
    have hr : (k n : ℝ) ^ ((6 : ℝ) / 7) ≤ k n :=
      (Real.rpow_le_rpow_of_exponent_le hkn (show (6 : ℝ) / 7 ≤ 1 by norm_num)).trans_eq
        (Real.rpow_one _)
    exact (Nat.ceil_lt_add_one (show 0 ≤ x * (k n : ℝ) ^ ((6 : ℝ) / 7) by positivity)).le.trans
      ((add_le_add (mul_le_mul_of_nonneg_left hr hx.le) hkn).trans_eq (by ring))
  have hlog := Real.log_nonneg hkn
  have hpow : 0 ≤ (k n : ℝ) ^ (γ / 12) := by positivity
  change ‖Real.log (k n : ℝ)‖ ≤ d * γ / 3 * ‖(k n : ℝ) ^ (γ / 12)‖ at hdecayn
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hpow] at hdecayn
  have hexp : Real.exp (-d * γ * (k n : ℝ) ^ (γ / 12)) ≤ (k n : ℝ) ^ (-3 : ℝ) := by
    calc
      _ ≤ Real.exp (Real.log (k n : ℝ) * (-3)) :=
        Real.exp_le_exp.mpr (by linarith only [hdecayn])
      _ = _ := (Real.rpow_def_of_pos (hkpos n) _).symm
  obtain ⟨hlegal', hbound⟩ :=
    htv P hP (k n) (ℓ n) x hx (hℓ n) hk3 γ hcutn (by norm_num [γ]) (hmesh n)
  have htarget :
      ((A n).toMeasure.toSignedMeasure - (B n).toMeasure.toSignedMeasure).totalVariation univ /
        2 ≤ ENNReal.ofReal ((ℓ n : ℝ) * Real.exp (-d * γ * (k n : ℝ) ^ (γ / 12))) := by
    rw [← neg_sub, SignedMeasure.totalVariation_neg]
    let B' := gridMixture (k n) (ℓ n) x hx (hℓ n)
      ((k n : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)) P.toMeasure hlegal'
    let : IsProbabilityMeasure B' := gridMixture_isProbability _ _ _ hx (hℓ n) _ _ hlegal'
    have hB' : B'.map (top n) = (B n).toMeasure := by
      change (gridMixture (k n) (ℓ n) x hx (hℓ n)
        ((k n : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)) P.toMeasure hlegal').map (top n) = _
      rw [hspacing]
      rfl
    change ((B'.map (top n)).toSignedMeasure - (A n).toMeasure.toSignedMeasure).totalVariation univ
      /
      2 ≤ _ at hbound
    rwa [Measure.toSignedMeasure_congr hB'] at hbound
  rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hπ n).trans htarget)
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  refine hreal.trans ((mul_le_mul hℓbound hexp (Real.exp_nonneg _) (by positivity)).trans_eq ?_)
  rw [mul_assoc]
  congr 1
  calc
    (k n : ℝ) * (k n : ℝ) ^ (-3 : ℝ) =
        (k n : ℝ) ^ (1 : ℝ) * (k n : ℝ) ^ (-3 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add (hkpos n)]; norm_num

end
end LastPassage
end PathLaws
