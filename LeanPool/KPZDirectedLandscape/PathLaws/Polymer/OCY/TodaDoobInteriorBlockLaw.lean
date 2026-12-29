/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.TodaDoobInteriorBlockBridge

/-! Exterior observations for the fixed-start interior Toda block law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology ContDiff

namespace PathLaws.Polymer.OCY

/-- The terminal row is read from the exterior observation in
`free_toda_interior_block_joint`: block coordinates are read at the right
exterior endpoint, and the other coordinates from their full paths. -/
def interiorBlockTerminal {N : ℕ} {I : Finset (Fin (N + 1))} {t a b : ℝ≥0}
    (hbt : b ≤ t) (o : InteriorBlockObservation I t a b) : TodaState N :=
  fun i => if hi : i ∈ I then o.1 ⟨i, hi⟩ ⟨t, Or.inr hbt, le_rfl⟩
    else o.2 ⟨i, hi⟩ ⟨t, t.coe_nonneg, le_rfl⟩

/-- The terminal row read from the observation is measurable, using the
coordinate evaluations in `free_toda_interior_block_joint`. -/
theorem measurable_interiorBlockTerminal {N : ℕ} {I : Finset (Fin (N + 1))}
    {t a b : ℝ≥0} (hbt : b ≤ t) : Measurable (@interiorBlockTerminal N I t a b hbt) := by
  classical
  -- Each coordinate is an evaluation from its observed path.
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ I
  · simp only [interiorBlockTerminal, dite_eq_left hi]
    exact (ContinuousMap.measurable_eval _).comp
      ((measurable_pi_apply (⟨i, hi⟩ : {i // i ∈ I})).comp measurable_fst)
  · simp only [interiorBlockTerminal, dite_eq_right hi]
    exact (ContinuousMap.measurable_eval _).comp
      ((measurable_pi_apply (⟨i, hi⟩ : {i // i ∉ I})).comp measurable_snd)

/-- The terminal row read from the observation agrees with the literal terminal
row in `exists_smooth_whittaker_doob_top_bridge`. -/
theorem interiorBlockTerminal_observe {N : ℕ} (I : Finset (Fin (N + 1)))
    {t a b : ℝ≥0} (hbt : b ≤ t) (x : TodaState N) (w : InputPaths N) :
    interiorBlockTerminal hbt (observeInteriorBlock I t a b x w) =
      fun i => x i + w i t := by
  classical
  -- Both observation branches evaluate to the original path at the horizon.
  funext i
  by_cases hi : i ∈ I
  · simp [interiorBlockTerminal, observeInteriorBlock, hi]
  · simp only [interiorBlockTerminal, observeInteriorBlock, dite_eq_right hi, brownianSegment,
      ContinuousMap.coe_mk]
    rfl

/-- The disjoint-bond potential in `toda_block_weight_factorization`, read
from the complementary observed paths. The zero block is only a filler. -/
noncomputable def interiorBlockDisjointPotential {N : ℕ}
    {I : Finset (Fin (N + 1))} {t a b : ℝ≥0} (hbt : b ≤ t)
    (o : InteriorBlockObservation I t a b) (u : Icc (a : ℝ) (b : ℝ)) : ℝ :=
  ∑ i : Fin N, if i.succ ∈ I ∨ i.castSucc ∈ I then 0 else
    Real.exp (interiorBlockWindowPaths hbt o 0 i.succ u -
      interiorBlockWindowPaths hbt o 0 i.castSucc u)

/-- The disjoint bonds in `toda_disjoint_bond_weight_congr` do not depend on
the selected-path filler. -/
theorem interiorBlockDisjointPotential_eq {N : ℕ}
    {I : Finset (Fin (N + 1))} {t a b : ℝ≥0} (hbt : b ≤ t)
    (o : InteriorBlockObservation I t a b)
    (z : {i // i ∈ I} → InteriorBlockWindow a b) :
    (fun u : Icc (a : ℝ) (b : ℝ) =>
      ∑ i : Fin N, if i.succ ∈ I ∨ i.castSucc ∈ I then 0 else
        Real.exp (interiorBlockWindowPaths hbt o z i.succ u -
          interiorBlockWindowPaths hbt o z i.castSucc u)) =
      interiorBlockDisjointPotential hbt o := by
  classical
  -- Both assemblies agree on every complementary coordinate.
  apply toda_disjoint_bond_weight_congr
  intro i hi
  simp only [interiorBlockWindowPaths, dite_eq_right hi]

/-- The middle-window factorization from `toda_block_weight_factorization`,
with its disjoint factor expressed solely through the observation. -/
theorem interiorBlock_middle_weight_factorization {N : ℕ}
    (I : Finset (Fin (N + 1))) {t a b : ℝ≥0} (hbt : b ≤ t)
    (o : InteriorBlockObservation I t a b)
    (z : {i // i ∈ I} → InteriorBlockWindow a b) :
    let τ := volume.comap (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ)
    let p := interiorBlockWindowPaths hbt o z
    Integrable (fun u => ∑ i : Fin N, Real.exp (p i.succ u - p i.castSucc u)) τ ∧
    Integrable (interiorBlockDisjointPotential hbt o) τ ∧
    Integrable (interiorBlockPotential hbt o z) τ ∧
    Real.exp (-(∫ u, ∑ i : Fin N, Real.exp (p i.succ u - p i.castSucc u) ∂τ)) =
      Real.exp (-(∫ u, interiorBlockDisjointPotential hbt o u ∂τ)) *
      Real.exp (-(∫ u, interiorBlockPotential hbt o z u ∂τ)) := by
  intro τ p
  -- Apply the accepted partition and remove the arbitrary filler from disjoint bonds.
  obtain ⟨hfull, hparts, _, _, _, hfactor⟩ := toda_block_weight_factorization N a b I
  have hdisjoint : Integrable (fun u : Icc (a : ℝ) (b : ℝ) =>
      ∑ i : Fin N, if i.succ ∈ I ∨ i.castSucc ∈ I then 0 else
        Real.exp (interiorBlockWindowPaths hbt o z i.succ u -
          interiorBlockWindowPaths hbt o z i.castSucc u)) τ := (hparts p).2
  have h := hfactor p
  rw [interiorBlockDisjointPotential_eq hbt o z] at hdisjoint h
  exact ⟨hfull p, hdisjoint, (hparts p).1, h⟩

local instance exteriorBlockLocallyCompact (t a b : ℝ≥0) :
    LocallyCompactSpace (InteriorBlockExterior t a b) :=
  ((isClosed_Iic.union isClosed_Ici).inter isClosed_Iic).locallyCompactSpace

private def exteriorRow {N : ℕ} {I : Finset (Fin (N + 1))} {t a b : ℝ≥0}
    (o : InteriorBlockObservation I t a b) (v : InteriorBlockExterior t a b) : TodaState N :=
  fun i => if hi : i ∈ I then o.1 ⟨i, hi⟩ v
    else o.2 ⟨i, hi⟩ ⟨v.val, v.val.coe_nonneg, v.property.2⟩

private noncomputable def exteriorBond {N : ℕ} {I : Finset (Fin (N + 1))}
    {t a b : ℝ≥0} (o : InteriorBlockObservation I t a b)
    (v : InteriorBlockExterior t a b) : ℝ :=
  ∑ i : Fin N, Real.exp (exteriorRow o v i.succ - exteriorRow o v i.castSucc)

private def leftTime {t a b : ℝ≥0} (hab : a < b) (hbt : b ≤ t)
    (s : Icc (0 : ℝ) (a : ℝ)) : InteriorBlockExterior t a b :=
  ⟨⟨s.val, s.property.1⟩, Or.inl s.property.2, s.property.2.trans (hab.le.trans hbt)⟩

private def rightTime {t a b : ℝ≥0} (s : Icc (b : ℝ) (t : ℝ)) :
    InteriorBlockExterior t a b :=
  ⟨⟨s.val, b.coe_nonneg.trans s.property.1⟩, Or.inr s.property.1, s.property.2⟩

private instance finite_time (p q : ℝ) :
    IsFiniteMeasure (volume.comap (Subtype.val : Icc p q → ℝ)) := by
  constructor
  rw [comap_subtypeVal_apply measurableSet_Icc, Subtype.coe_image_univ]
  exact measure_Icc_lt_top

private theorem continuous_exteriorBond {N : ℕ} (I : Finset (Fin (N + 1)))
    (t a b : ℝ≥0) : Continuous (fun p : InteriorBlockObservation I t a b ×
      InteriorBlockExterior t a b => exteriorBond p.1 p.2) := by
  classical
  -- Evaluate each observed coordinate continuously on the exterior domain.
  have he (i : Fin (N + 1)) : Continuous (fun p : InteriorBlockObservation I t a b ×
      InteriorBlockExterior t a b => exteriorRow p.1 p.2 i) := by
    by_cases hi : i ∈ I
    · simp only [exteriorRow, dite_eq_left hi]
      fun_prop
    · simp only [exteriorRow, dite_eq_right hi]
      fun_prop
  -- The full potential is a finite sum of continuous bond functions.
  unfold exteriorBond
  exact continuous_finsetSum _ fun i _ => ((he i.succ).sub (he i.castSucc)).rexp

private theorem measurable_disjointWeight {N : ℕ} (I : Finset (Fin (N + 1)))
    {t a b : ℝ≥0} (hbt : b ≤ t) :
    (∀ o : InteriorBlockObservation I t a b,
      Integrable (interiorBlockDisjointPotential hbt o) (volume.comap Subtype.val)) ∧
    Measurable (fun o : InteriorBlockObservation I t a b =>
      Real.exp (-(∫ u, interiorBlockDisjointPotential hbt o u ∂volume.comap Subtype.val))) := by
  classical
  -- The zero filler assembles a measurable full window from complement paths.
  have hm : Measurable (fun o : InteriorBlockObservation I t a b =>
      interiorBlockWindowPaths hbt o 0) := .of_eval fun i => by
    by_cases hi : i ∈ I
    · simp only [interiorBlockWindowPaths, dite_eq_left hi]
      exact measurable_const
    · apply ContinuousMap.measurable_iff_eval.mpr
      intro u
      simp only [interiorBlockWindowPaths, dite_eq_right hi, ContinuousMap.coe_mk]
      exact (ContinuousMap.measurable_eval _).comp
        ((measurable_pi_apply (⟨i, hi⟩ : {i // i ∉ I})).comp measurable_snd)
  -- Transfer integrability and measurability from the accepted bond partition.
  obtain ⟨_, hi, _, hw, _, _⟩ := toda_block_weight_factorization N (a : ℝ) (b : ℝ) I
  exact ⟨fun o => (hi (interiorBlockWindowPaths hbt o 0)).2, hw.comp hm⟩

private theorem exterior_integrable {N : ℕ} (I : Finset (Fin (N + 1)))
    {t a b : ℝ≥0} (hab : a < b) (hbt : b ≤ t) :
    (∀ o : InteriorBlockObservation I t a b,
      Integrable (fun s => exteriorBond o (leftTime hab hbt s)) (volume.comap Subtype.val)) ∧
    (∀ o : InteriorBlockObservation I t a b,
      Integrable (fun s => exteriorBond o (rightTime s)) (volume.comap Subtype.val)) ∧
    (∀ o : InteriorBlockObservation I t a b,
      Integrable (interiorBlockDisjointPotential hbt o) (volume.comap Subtype.val)) := by
  -- Restrict the continuous exterior bond sum to each compact time interval.
  have hc := continuous_exteriorBond I t a b
  refine ⟨?_, ?_, (measurable_disjointWeight I (a := a) hbt).1⟩
  · intro o
    have h : Continuous (fun s : Icc (0 : ℝ) (a : ℝ) => exteriorBond o (leftTime hab hbt s)) :=
      hc.comp (continuous_const.prodMk (by fun_prop))
    simpa only [integrableOn_univ] using
      h.continuousOn.integrableOn_compact (μ := volume.comap Subtype.val) isCompact_univ
  · intro o
    have h : Continuous (fun s : Icc (b : ℝ) (t : ℝ) => exteriorBond o (rightTime s)) :=
      hc.comp (continuous_const.prodMk (by fun_prop))
    simpa only [integrableOn_univ] using
      h.continuousOn.integrableOn_compact (μ := volume.comap Subtype.val) isCompact_univ

private noncomputable def exteriorFactor {N : ℕ} {I : Finset (Fin (N + 1))}
    {t a b : ℝ≥0} (hab : a < b) (hbt : b ≤ t)
    (ψ : TodaState N → ℝ) (x : TodaState N) (_hpos : 0 < ψ x)
    (_hl : ∀ o : InteriorBlockObservation I t a b,
      Integrable (fun s => exteriorBond o (leftTime hab hbt s)) (volume.comap Subtype.val))
    (_hr : ∀ o : InteriorBlockObservation I t a b,
      Integrable (fun s => exteriorBond o (rightTime s)) (volume.comap Subtype.val))
    (_hd : ∀ o : InteriorBlockObservation I t a b,
      Integrable (interiorBlockDisjointPotential hbt o) (volume.comap Subtype.val))
    (o : InteriorBlockObservation I t a b) : ℝ :=
  Real.exp (-((∫ s, exteriorBond o (leftTime hab hbt s) ∂volume.comap Subtype.val) +
    (∫ s, exteriorBond o (rightTime s) ∂volume.comap Subtype.val) +
    (∫ s, interiorBlockDisjointPotential hbt o s ∂volume.comap Subtype.val))) *
      ψ (interiorBlockTerminal hbt o) / ψ x

private theorem measurable_exteriorFactor {N : ℕ} {I : Finset (Fin (N + 1))}
    {t a b : ℝ≥0} (hab : a < b) (hbt : b ≤ t)
    (ψ : TodaState N → ℝ) (hψ : Continuous ψ) (x : TodaState N) (hpos : 0 < ψ x)
    (hl : ∀ o : InteriorBlockObservation I t a b,
      Integrable (fun s => exteriorBond o (leftTime hab hbt s)) (volume.comap Subtype.val))
    (hr : ∀ o : InteriorBlockObservation I t a b,
      Integrable (fun s => exteriorBond o (rightTime s)) (volume.comap Subtype.val))
    (hd : ∀ o : InteriorBlockObservation I t a b,
      Integrable (interiorBlockDisjointPotential hbt o) (volume.comap Subtype.val)) :
    Measurable (exteriorFactor hab hbt ψ x hpos hl hr hd) := by
  -- Integrate the continuous exterior bond potential over the two compact intervals.
  have hc := continuous_exteriorBond I t a b
  have hml := (hc.comp (continuous_fst.prodMk
    (show Continuous (fun p : InteriorBlockObservation I t a b × Icc (0 : ℝ) (a : ℝ) =>
      leftTime hab hbt p.2) by unfold leftTime; fun_prop))).stronglyMeasurable.integral_prod_right'
        (ν := volume.comap (Subtype.val : Icc (0 : ℝ) (a : ℝ) → ℝ))
  have hmr := (hc.comp (continuous_fst.prodMk
    (show Continuous (fun p : InteriorBlockObservation I t a b × Icc (b : ℝ) (t : ℝ) =>
      @rightTime t a b p.2) by unfold rightTime; fun_prop))).stronglyMeasurable.integral_prod_right'
        (ν := volume.comap (Subtype.val : Icc (b : ℝ) (t : ℝ) → ℝ))
  -- Use the accepted measurable disjoint weight and the observed terminal row.
  have hmd := (measurable_disjointWeight I (a := a) hbt).2
  have hy := hψ.measurable.comp (measurable_interiorBlockTerminal (I := I) (a := a) hbt)
  convert (((hml.measurable.add hmr.measurable).neg.exp.mul hmd).mul hy).div_const (ψ x) using 1
  funext o
  simp only [exteriorFactor, Function.comp_def, Pi.mul_apply, Pi.add_apply, Pi.neg_apply,
    neg_add, Real.exp_add]

private theorem integral_window {p q : ℝ≥0} (hpq : p ≤ q) (f : ℝ → ℝ)
    (hf : Continuous f) :
    Integrable (fun s : Icc (p : ℝ) (q : ℝ) => f s) (volume.comap Subtype.val) ∧
    IntervalIntegrable f volume (p : ℝ) (q : ℝ) ∧
    (∫ s : Icc (p : ℝ) (q : ℝ), f s ∂volume.comap Subtype.val) =
      ∫ s in (p : ℝ)..(q : ℝ), f s := by
  -- Compact continuity supplies both integrability certificates for the conversion.
  refine ⟨?_, hf.intervalIntegrable _ _, ?_⟩
  · simpa only [integrableOn_univ, Function.comp_def] using
      (hf.comp continuous_subtypeVal).continuousOn.integrableOn_compact
        (μ := volume.comap (Subtype.val : Icc (p : ℝ) (q : ℝ) → ℝ)) isCompact_univ
  -- Convert the subtype integral to the oriented interval integral.
  rw [integral_subtype_comap measurableSet_Icc, integral_Icc_eq_integral_Ioc]
  exact (intervalIntegral.integral_of_le (show (p : ℝ) ≤ q from hpq)).symm

private theorem density_factor {N : ℕ} (I : Finset (Fin (N + 1)))
    {t a b : ℝ≥0} (hab : a < b) (hbt : b ≤ t)
    (ψ : TodaState N → ℝ) (x : TodaState N) (hpos : 0 < ψ x)
    (hleft : ∀ o : InteriorBlockObservation I t a b,
      Integrable (fun s => exteriorBond o (leftTime hab hbt s)) (volume.comap Subtype.val))
    (hright : ∀ o : InteriorBlockObservation I t a b,
      Integrable (fun s => exteriorBond o (rightTime s)) (volume.comap Subtype.val))
    (hdisjoint : ∀ o : InteriorBlockObservation I t a b,
      Integrable (interiorBlockDisjointPotential hbt o) (volume.comap Subtype.val))
    (w : InputPaths N) :
    IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
      Real.exp ((x i.succ + w i.succ s.toNNReal) -
        (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ) ∧
    Integrable (fun u : Icc (a : ℝ) (b : ℝ) => ∑ i : Fin N,
      Real.exp (interiorBlockWindowPaths hbt (observeInteriorBlock I t a b x w)
        (interiorBlockSegment I a b x w) i.succ u -
        interiorBlockWindowPaths hbt (observeInteriorBlock I t a b x w)
          (interiorBlockSegment I a b x w) i.castSucc u)) (volume.comap Subtype.val) ∧
    Integrable (interiorBlockPotential hbt (observeInteriorBlock I t a b x w)
      (interiorBlockSegment I a b x w)) (volume.comap Subtype.val) ∧
    Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
      Real.exp ((x i.succ + w i.succ s.toNNReal) -
        (x i.castSucc + w i.castSucc s.toNNReal)))) * ψ (fun i => x i + w i t) / ψ x =
      exteriorFactor hab hbt ψ x hpos hleft hright hdisjoint (observeInteriorBlock I t a b x w) *
        Real.exp (-(∫ u, interiorBlockPotential hbt (observeInteriorBlock I t a b x w)
          (interiorBlockSegment I a b x w) u ∂volume.comap Subtype.val)) := by
  classical
  let V := fun s : ℝ => ∑ i : Fin N, Real.exp ((x i.succ + w i.succ s.toNNReal) -
    (x i.castSucc + w i.castSucc s.toNNReal))
  have hV : Continuous V := by unfold V; fun_prop
  -- Record the full and incident integrability certificates before using their integrals.
  refine ⟨hV.intervalIntegrable _ _,
    (interiorBlock_middle_weight_factorization I hbt _ _).1,
    (interior_block_weight_data I hbt).1 _ _, ?_⟩
  -- Split the full bond energy at the two endpoints, allowing equality at either exterior end.
  have hsum : (∫ s in 0..(t : ℝ), V s) =
      (∫ s in 0..(a : ℝ), V s) + (∫ s in (b : ℝ)..(t : ℝ), V s) +
      (∫ s in (a : ℝ)..(b : ℝ), V s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hV.intervalIntegrable 0 (a : ℝ))
        (hV.intervalIntegrable (a : ℝ) (t : ℝ)),
      ← intervalIntegral.integral_add_adjacent_intervals (hV.intervalIntegrable (a : ℝ) (b : ℝ))
        (hV.intervalIntegrable (b : ℝ) (t : ℝ))]
    ring
  have hrow (v : InteriorBlockExterior t a b) :
      exteriorRow (observeInteriorBlock I t a b x w) v = fun i => x i + w i v.val := by
    funext i
    by_cases hi : i ∈ I
    · simp [exteriorRow, observeInteriorBlock, hi]
    · simp only [exteriorRow, observeInteriorBlock, dite_eq_right hi, brownianSegment,
        ContinuousMap.coe_mk]
      rfl
  -- The exterior observation recovers all bonds before and after the window.
  have hl : (∫ s, exteriorBond (observeInteriorBlock I t a b x w) (leftTime hab hbt s)
      ∂volume.comap Subtype.val) = ∫ s in 0..(a : ℝ), V s := by
    have h := (integral_window (show (0 : ℝ≥0) ≤ a from zero_le) V hV).2.2
    simp only [NNReal.coe_zero] at h
    rw [← h]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by
      simp only [exteriorBond, hrow, leftTime, V, Real.toNNReal_of_nonneg s.property.1]
      rfl
  have hr : (∫ s, exteriorBond (observeInteriorBlock I t a b x w) (rightTime s)
      ∂volume.comap Subtype.val) = ∫ s in (b : ℝ)..(t : ℝ), V s := by
    rw [← (integral_window hbt V hV).2.2]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by
      simp only [exteriorBond, hrow, rightTime, V,
        Real.toNNReal_of_nonneg (b.coe_nonneg.trans s.property.1)]
      rfl
  let p := interiorBlockWindowPaths hbt (observeInteriorBlock I t a b x w)
    (interiorBlockSegment I a b x w)
  have hp (i : Fin (N + 1)) (u : Icc (a : ℝ) (b : ℝ)) :
      p i u = x i + w i ⟨u.val, a.coe_nonneg.trans u.property.1⟩ := by
    by_cases hi : i ∈ I
    · simp [p, interiorBlockWindowPaths, interiorBlockSegment, hi]
    · simp only [p, interiorBlockWindowPaths, dite_eq_right hi, observeInteriorBlock,
        brownianSegment, ContinuousMap.coe_mk]
      rfl
  -- The accepted middle partition separates disjoint and incident energies.
  have hm := (interiorBlock_middle_weight_factorization I hbt
    (observeInteriorBlock I t a b x w) (interiorBlockSegment I a b x w)).2.2.2
  have hmiddle : Real.exp (-(∫ s in (a : ℝ)..(b : ℝ), V s)) =
      Real.exp (-(∫ u, interiorBlockDisjointPotential hbt
        (observeInteriorBlock I t a b x w) u ∂volume.comap Subtype.val)) *
      Real.exp (-(∫ u, interiorBlockPotential hbt (observeInteriorBlock I t a b x w)
        (interiorBlockSegment I a b x w) u ∂volume.comap Subtype.val)) := by
    rw [← (integral_window hab.le V hV).2.2]
    convert hm using 2
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun u => by
      change V u = ∑ i : Fin N, Real.exp (p i.succ u - p i.castSucc u)
      simp only [hp, V, Real.toNNReal_of_nonneg (a.coe_nonneg.trans u.property.1)]
      rfl
  -- Reassemble the terminal ratio and the three exponential factors.
  change Real.exp (-(∫ s in 0..(t : ℝ), V s)) * _ / _ = _
  rw [hsum, neg_add, Real.exp_add, hmiddle]
  dsimp only [exteriorFactor]
  rw [hl, hr, interiorBlockTerminal_observe]
  simp only [neg_add, Real.exp_add]
  ring

-- Push a measurable density through the joint observation.
private theorem map_density {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) (f : Ω → D) (hf : Measurable f) (r : D → ℝ≥0∞) (hr : Measurable r) :
    (P.withDensity (fun w => r (f w))).map f = (P.map f).withDensity r := by
  apply Measure.ext_of_lintegral
  intro g hg
  -- Change variables in the weighted integral on the observation space.
  rw [lintegral_map hg hf, lintegral_withDensity_eq_lintegral_mul P
    (f := fun w => r (f w)) (g := fun w => g (f w)) (hr.comp hf) (hg.comp hf)]
  simp only [Pi.mul_apply]
  rw [← lintegral_map (f := fun d => r d * g d) (hr.mul hg) hf,
    lintegral_withDensity_eq_lintegral_mul _ hr hg]
  rfl

/-- Corwin–Hammond, `RNFKeqnSpec`: at a fixed Toda starting row, the literal
Whittaker–Toda Doob law conditioned on the exterior of an arbitrary finite
block has the product bridge law tilted by the incident bonds. The terminal
marginal is the same conservative Whittaker–Toda transition. -/
theorem exists_smooth_whittaker_doob_interior_block_bridge (N : ℕ) :
    ∃ ψ : TodaState N → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, whittakerValue N x (ψ x)) ∧
      ∀ W : ProbabilityMeasure C(ℝ≥0, ℝ),
        IsBrownianReal (fun u w => w u) W.toMeasure →
        let R := fun (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) =>
          Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal)))) *
            ψ (fun i => x i + w i t) / ψ x
        (∀ (x : TodaState N) (t : ℝ≥0),
          (∀ w : InputPaths N,
            Integrable (fun u : Iic t => ∑ i : Fin N,
              Real.exp ((x i.succ + w i.succ u.val) -
                (x i.castSucc + w i.castSucc u.val))) (occupationTimeMeasure t) ∧
            IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
              Real.exp ((x i.succ + w i.succ s.toNNReal) -
                (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
          (∀ w, 0 < R t x w) ∧ Integrable (R t x) (brownianInputLaw N W) ∧
          (∫ w, R t x w ∂brownianInputLaw N W) = 1) ∧
        ∃ K : ℝ≥0 → Kernel (TodaState N) (TodaState N),
          isConservativeTransitionSemigroup N K ∧
          (∀ t x, K t x = Measure.map (fun w : InputPaths N => fun i => x i + w i t)
            ((brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R t x w)))) ∧
          ∀ (I : Finset (Fin (N + 1))) (x : TodaState N) (t a b : ℝ≥0)
            (hab : a < b) (hbt : b ≤ t),
            let τ := volume.comap (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ)
            let O := observeInteriorBlock I t a b x
            let U := interiorBlockSegment I a b x
            let Y := fun w : InputPaths N => fun i => x i + w i t
            let P := brownianInputLaw N W
            let Q := P.withDensity (fun w => ENNReal.ofReal (R t x w))
            let ρ := fun o z => Real.exp (-(∫ u, interiorBlockPotential hbt o z u ∂τ))
            let F := fun o => Measure.pi fun i =>
              (brownianBridgeLaw (show (a : ℝ) < b from hab) (interiorBlockEndpoints hab hbt o i).1
                (interiorBlockEndpoints hab hbt o i).2 W : Measure (InteriorBlockWindow a b))
            (∀ o z, Integrable (interiorBlockPotential (I := I) hbt o z) τ) ∧
              Measurable (Function.uncurry ρ) ∧ (∀ o z, 0 < ρ o z ∧ ρ o z ≤ 1) ∧
              ∃ hQ : IsProbabilityMeasure Q, letI := hQ
                ∃ B : Kernel (InteriorBlockObservation I t a b)
                    ({i // i ∈ I} → InteriorBlockWindow a b),
                  IsMarkovKernel B ∧
                  (∀ o, Integrable (ρ o) (F o) ∧ 0 < (∫ z, ρ o z ∂F o) ∧
                    B o = (ENNReal.ofReal (∫ z, ρ o z ∂F o))⁻¹ •
                      (F o).withDensity (fun z => ENNReal.ofReal (ρ o z))) ∧
                  Q.map Y = K t x ∧
                  Q.map (fun w => (O w, U w)) = (Q.map O) ⊗ₘ B ∧
                  condDistrib U O Q =ᵐ[Q.map O] B := by
  classical
  -- Retain the accepted Whittaker witness, density certificates and semigroup.
  obtain ⟨ψ, hs, hψ, haccepted⟩ := exists_smooth_whittaker_doob_top_bridge N
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW R
  obtain ⟨hcert, K, hsem, hK, hwhole⟩ := haccepted W hW
  refine ⟨hcert, K, hsem, hK, ?_⟩
  intro I x t a b hab hbt τ O U Y P Q ρ F
  have ht : (0 : ℝ) < t := lt_of_lt_of_le
    (a.coe_nonneg.trans_lt (show (a : ℝ) < b from hab)) hbt
  obtain ⟨_, _, _, hQ, _, _, _, _, _⟩ := hwhole x t ht
  have := hQ
  obtain ⟨hi, hm, hb⟩ := interior_block_weight_data I hbt
  obtain ⟨B, hB, hBa, htilt⟩ := exists_interior_block_tilt N I W hab hbt
  have := hB
  have hO : Measurable O := measurable_observe I t a b x
  have hU : Measurable U := measurable_segment I a b x
  let κ := (blockBridgeKernel (show (a : ℝ) < b from hab) W).comap
    (interiorBlockEndpoints (I := I) hab hbt) (measurable_endpoints hab hbt)
  obtain ⟨hleft, hright, hdisjoint⟩ := exterior_integrable I hab hbt
  let c := exteriorFactor (I := I) hab hbt ψ x (hψ x).2.1 hleft hright hdisjoint
  have hc : Measurable c := measurable_exteriorFactor hab hbt ψ hs.continuous x
    (hψ x).2.1 hleft hright hdisjoint
  have hcp (o) : 0 < c o :=
    div_pos (mul_pos (Real.exp_pos _) (hψ _).2.1) (hψ x).2.1
  let η := fun p : InteriorBlockObservation I t a b ×
    ({i // i ∈ I} → InteriorBlockWindow a b) => ENNReal.ofReal (c p.1) * ENNReal.ofReal (ρ p.1 p.2)
  have hη : Measurable η := (hc.ennreal_ofReal.comp measurable_fst).mul hm.ennreal_ofReal
  have hd : (fun w => ENNReal.ofReal (R t x w)) = fun w => η (O w, U w) := by
    funext w
    rw [show R t x w = c (O w) * ρ (O w) (U w) from
      (density_factor I hab hbt ψ x (hψ x).2.1 hleft hright hdisjoint w).2.2.2,
      ENNReal.ofReal_mul (hcp (O w)).le]
  -- Push the factored density through the free joint law, then normalize each fiber.
  have hJ : Q.map (fun w => (O w, U w)) = ((P.map O) ⊗ₘ κ).withDensity η := by
    change (P.withDensity _).map _ = _
    rw [hd, map_density P (fun w => (O w, U w)) (hO.prodMk hU) η hη]
    exact congrArg (fun μ => μ.withDensity η) (free_toda_interior_block_joint N I W hW x hab hbt)
  have hn := htilt (P.map O) (fun o => ENNReal.ofReal (c o)) hc.ennreal_ofReal
  dsimp only at hn
  have hJoint : Q.map (fun w => (O w, U w)) = (Q.map O) ⊗ₘ B := by
    rw [← hJ, Measure.fst_map_prodMk hO hU] at hn
    exact hn
  exact ⟨hi, hm, hb, hQ, B, hB, hBa, (hK t x).symm, hJoint,
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hO hU hJoint⟩

end PathLaws.Polymer.OCY
