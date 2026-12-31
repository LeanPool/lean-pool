/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicLandscapeLawInterface
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicOneStepProjectivity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetMeasurableComposition
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Order.MonotoneConvergence

/-! # Continuum dyadic projective family -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory

open scoped Topology

namespace PathLaws.DL

local notation "Sheet" => C(ℝ × ℝ, ℝ)

private def rationalSheetEval (f : Sheet) (p : ℚ × ℚ) : EReal :=
  (f (p.1, p.2) : EReal)

private theorem rationalSheetEval_embedding : MeasurableEmbedding rationalSheetEval := by
  apply Measurable.measurableEmbedding
  · exact Measurable.of_eval fun p => (ContinuousMap.measurable_eval
      ((p.1 : ℝ), (p.2 : ℝ))).coe_real_ereal
  · -- Agreement at rational endpoints determines the entire continuous sheet.
    intro f g h
    apply ContinuousMap.ext
    intro p
    exact (Rat.denseRange_cast.prodMap Rat.denseRange_cast).induction_on p
      (isClosed_eq f.continuous g.continuous)
      (fun r => EReal.coe_injective (congrFun h r))

private noncomputable def rationalSeamSup (q : Sheet × Sheet) (p : ℚ × ℚ) : EReal :=
  ⨆ n : ℕ, (airySheetNatComposition n q (p.1, p.2) : EReal)

private theorem measurable_rationalSeamSup : Measurable rationalSeamSup := by
  -- Each coordinate is the countable supremum of continuous window readouts.
  apply Measurable.of_eval
  intro p
  exact Measurable.iSup fun n => ((ContinuousMap.measurable_eval
    ((p.1 : ℝ), (p.2 : ℝ))).comp
    (continuous_airySheetCompactComposition n (Nat.cast_nonneg n)).measurable).coe_real_ereal

/-- A total measurable representative for the real-seam operation of DOV Proposition 9.2.
Recover the continuous sheet from its extended-real suprema on rational endpoint pairs
when they belong to the evaluation range, and use the zero sheet otherwise. -/
@[no_expose] noncomputable def airySheetRealSeamComposition (q : Sheet × Sheet) : Sheet := by
  classical
  exact if rationalSeamSup q ∈ Set.range rationalSheetEval then
    rationalSheetEval_embedding.invFun (rationalSeamSup q) else 0

/-- The real-seam representative of DOV Proposition 9.2 is measurable by the
measurable embedding of continuous sheets into their rational evaluations. -/
theorem measurable_airySheetRealSeamComposition : Measurable airySheetRealSeamComposition := by
  classical
  exact (rationalSheetEval_embedding.measurable_invFun.comp measurable_rationalSeamSup).piecewise
    (rationalSheetEval_embedding.measurableSet_range.preimage measurable_rationalSeamSup)
    measurable_const

private theorem realSeamComposition_eq_of_readout (q : Sheet × Sheet) (f : Sheet)
    (h : rationalSeamSup q = rationalSheetEval f) : airySheetRealSeamComposition q = f := by
  simp only [airySheetRealSeamComposition, h, Set.mem_range_self, ite_true]
  exact rationalSheetEval_embedding.leftInverse_invFun f

/-- The real-seam representative agrees with every continuous attained output
of DOV Proposition 9.2. Each endpoint pair can use its own seam radius. -/
theorem airySheetRealSeamComposition_eq_of_attained (q : Sheet × Sheet) (f : Sheet)
    (hf : ∀ x y : ℝ, (∀ z, q.1 (x, z) + q.2 (z, y) ≤ f (x, y)) ∧
      ∃ z, q.1 (x, z) + q.2 (z, y) = f (x, y)) :
    airySheetRealSeamComposition q = f := by
  apply realSeamComposition_eq_of_readout
  funext p
  let x : ℝ := p.1
  let y : ℝ := p.2
  obtain ⟨hbound, w, hw⟩ := hf x y
  change (⨆ n : ℕ, (airySheetNatComposition n q (x, y) : EReal)) = (f (x, y) : EReal)
  apply le_antisymm
  · -- Every window's attained value obeys the global upper bound.
    refine iSup_le fun n => EReal.coe_le_coe_iff.mpr ?_
    obtain ⟨v, _, hv, _⟩ :=
      airySheetCompactComposition_attains n (Nat.cast_nonneg n) q.1 q.2 (x, y)
    exact hv.trans_le (hbound v)
  · -- Some window contains the maximizing seam for this particular endpoint pair.
    obtain ⟨n, hn⟩ := exists_nat_gt |w|
    obtain ⟨v, _, hv, hmax⟩ :=
      airySheetCompactComposition_attains n (Nat.cast_nonneg n) q.1 q.2 (x, y)
    refine le_iSup_of_le n (EReal.coe_le_coe_iff.mpr ?_)
    exact hw.symm.trans_le ((hmax w (abs_le.mp hn.le)).trans_eq hv.symm)

private theorem monotone_natComposition_eval (q : Sheet × Sheet) (p : ℝ × ℝ) :
    Monotone (fun n => airySheetNatComposition n q p) := by
  intro m n hmn
  obtain ⟨u, hu, heu, _⟩ :=
    airySheetCompactComposition_attains m (Nat.cast_nonneg m) q.1 q.2 p
  obtain ⟨v, _, hev, hmax⟩ :=
    airySheetCompactComposition_attains n (Nat.cast_nonneg n) q.1 q.2 p
  have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  have hun : u ∈ Set.Icc (-(n : ℝ)) (n : ℝ) :=
    ⟨(neg_le_neg hmn').trans hu.1, hu.2.trans hmn'⟩
  exact heu.trans_le ((hmax u hun).trans_eq hev.symm)

/-- On the compact-stabilization domain the real-seam representative agrees
with `airySheetMeasurableComposition` from DOV Proposition 9.2. -/
theorem airySheetRealSeamComposition_eq_airySheetMeasurableComposition
    (q : Sheet × Sheet) (hq : q ∈ airySheetCompositionDomain) :
    airySheetRealSeamComposition q = airySheetMeasurableComposition q := by
  -- Evaluate the accepted compact-open limit and compare it with the monotone supremum.
  have hlim : Tendsto (fun n => airySheetNatComposition n q) atTop
      (𝓝 (airySheetMeasurableComposition q)) := by
    simpa only [airySheetMeasurableComposition, dite_eq_left hq] using
      Classical.choose_spec (airySheetCompositionDomain_exists_limit q hq)
  apply realSeamComposition_eq_of_readout
  funext p
  let r : ℝ × ℝ := (p.1, p.2)
  have hval := (continuous_coe_real_ereal.comp (continuous_eval_const r)).continuousAt.tendsto.comp
    hlim
  have hmono : Monotone (fun n => (airySheetNatComposition n q r : EReal)) :=
    fun _ _ h => EReal.coe_le_coe_iff.mpr (monotone_natComposition_eval q r h)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) hval

/-- A common level represents both endpoints of every interval in the family,
including intervals with negative endpoints (DOV `L:landscape-S`). -/
def IsDyadicIntervalLevel (F : Finset DyadicInterval) (k : ℕ) : Prop :=
  ∀ I ∈ F, ∃ a b : ℤ, (2 : ℝ)^k * I.val.1.val = a ∧
    (2 : ℝ)^k * I.val.2.val = b

/-- Every finite family has a common level, by `finite_common_dyadicIntervalLevel`. -/
theorem exists_dyadicIntervalLevel (F : Finset DyadicInterval) :
    ∃ k, IsDyadicIntervalLevel F k :=
  finite_common_dyadicIntervalLevel F

/-- A common level remains common after one doubling of the integer numerators
(DOV `L:landscape-S`). -/
theorem IsDyadicIntervalLevel.succ {F : Finset DyadicInterval} {k : ℕ}
    (h : IsDyadicIntervalLevel F k) : IsDyadicIntervalLevel F (k + 1) := by
  intro I hI
  obtain ⟨a, b, ha, hb⟩ := h I hI
  refine ⟨2 * a, 2 * b, ?_, ?_⟩
  · push_cast
    rw [pow_succ]
    nlinarith [ha]
  · push_cast
    rw [pow_succ]
    nlinarith [hb]

/-- Every refinement of a common level is common, by repeated doubling as in
`IsDyadicIntervalLevel.succ`. -/
theorem IsDyadicIntervalLevel.mono {F : Finset DyadicInterval} {k l : ℕ}
    (h : IsDyadicIntervalLevel F k) (hkl : k ≤ l) : IsDyadicIntervalLevel F l := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.succ

/-- The integer grid interval representing a dyadic interval at a common level
(DOV `L:landscape-S`). -/
noncomputable def dyadicIntervalGrid {F : Finset DyadicInterval} {k : ℕ}
    (h : IsDyadicIntervalLevel F k) (I : F) : ContinuumGridInterval := by
  let a := Classical.choose (h I I.property)
  let b := Classical.choose (Classical.choose_spec (h I I.property))
  have ha := (Classical.choose_spec (Classical.choose_spec (h I I.property))).1
  have hb := (Classical.choose_spec (Classical.choose_spec (h I I.property))).2
  refine ⟨(a, b), ?_⟩
  have hp : (0 : ℝ) < (2 : ℝ)^k := by positivity
  have hi := I.val.property
  have : (a : ℝ) < b := by rw [← ha, ← hb]; exact mul_lt_mul_of_pos_left hi hp
  exact_mod_cast this

/-- The grid endpoints have the prescribed integer numerators, by
`finite_common_dyadicIntervalLevel`. -/
theorem dyadicIntervalGrid_endpoints {F : Finset DyadicInterval} {k : ℕ}
    (h : IsDyadicIntervalLevel F k) (I : F) :
    (2 : ℝ)^k * I.val.val.1.val = (dyadicIntervalGrid h I).val.1 ∧
    (2 : ℝ)^k * I.val.val.2.val = (dyadicIntervalGrid h I).val.2 := by
  exact Classical.choose_spec (Classical.choose_spec (h I I.property))

/-- Refining once doubles both integer numerators, by uniqueness of integer
representations at the specified level (DOV `L:landscape-S`). -/
theorem dyadicIntervalGrid_succ {F : Finset DyadicInterval} {k : ℕ}
    (h : IsDyadicIntervalLevel F k) (h' : IsDyadicIntervalLevel F (k + 1))
    (I : F) : dyadicIntervalGrid h' I = continuumGridDouble (dyadicIntervalGrid h I) := by
  obtain ⟨ha, hb⟩ := dyadicIntervalGrid_endpoints h I
  obtain ⟨ha', hb'⟩ := dyadicIntervalGrid_endpoints h' I
  apply Subtype.ext
  apply Prod.ext
  · change (dyadicIntervalGrid h' I).val.1 = 2 * (dyadicIntervalGrid h I).val.1
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [← ha', ← ha, pow_succ]
    ring
  · change (dyadicIntervalGrid h' I).val.2 = 2 * (dyadicIntervalGrid h I).val.2
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [← hb', ← hb, pow_succ]
    ring


/-- The scaled sheet law at positive duration in DOV `D:directed-landscape`. -/
noncomputable def dyadicScaledSheetLaw (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (d : ℝ) (hd : 0 < d) : Measure C(ℝ × ℝ, ℝ) :=
  σ.toMeasure.map (continuumLandscapeScaleSheet d hd)

private theorem measurable_scale (d : ℝ) (hd : 0 < d) :
    Measurable (continuumLandscapeScaleSheet d hd) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro p
  change Measurable (fun f : C(ℝ × ℝ, ℝ) =>
    d ^ ((1 : ℝ) / 3) * f (p.1 * d ^ (-(2 : ℝ) / 3), p.2 * d ^ (-(2 : ℝ) / 3)))
  exact measurable_const.mul (ContinuousMap.measurable_eval _)

private instance scaled_probability (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (d : ℝ) (hd : 0 < d) : IsProbabilityMeasure (dyadicScaledSheetLaw σ d hd) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_scale d hd).aemeasurable).2 inferInstance

/-- The single total real-seam composer has the output law and simultaneously
attained bounds of DOV Proposition 9.2 at every pair of positive durations. -/
def IsDyadicSheetCompositionLaw (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) : Prop :=
  ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
    ((dyadicScaledSheetLaw σ a ha).prod (dyadicScaledSheetLaw σ b hb)).map
        airySheetRealSeamComposition = dyadicScaledSheetLaw σ (a + b) (add_pos ha hb) ∧
    ∀ᵐ p ∂(dyadicScaledSheetLaw σ a ha).prod (dyadicScaledSheetLaw σ b hb),
      ∀ x y : ℝ, (∀ z, p.1 (x,z) + p.2 (z,y) ≤ airySheetRealSeamComposition p (x,y)) ∧
        ∃ z, p.1 (x,z) + p.2 (z,y) = airySheetRealSeamComposition p (x,y)

/-- The conull-subtype input from DOV Proposition 9.2. For each pair of positive
durations the product of the scaled laws carries a measurable continuous-sheet
composer on a measurable conull set, with the sum-duration law and all-real
attainment on that set. -/
def IsDyadicSheetCompositionLawOnConullSets (σ : ProbabilityMeasure Sheet) : Prop :=
  ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
    let μ := (dyadicScaledSheetLaw σ a ha).prod (dyadicScaledSheetLaw σ b hb)
    ∃ G : Set (Sheet × Sheet), MeasurableSet G ∧ (∀ᵐ q ∂μ, q ∈ G) ∧
      ∃ comp : G → Sheet, Measurable comp ∧
        (μ.comap (Subtype.val : G → Sheet × Sheet)).map comp =
          dyadicScaledSheetLaw σ (a + b) (add_pos ha hb) ∧
        ∀ q : G, ∀ x y : ℝ,
          (∀ z, q.val.1 (x, z) + q.val.2 (z, y) ≤ comp q (x, y)) ∧
            ∃ z, q.val.1 (x, z) + q.val.2 (z, y) = comp q (x, y)

/-- DOV Proposition 9.2 in its conull-subtype form supplies the law and
simultaneous attainment for the same total composer at all positive durations. -/
theorem IsDyadicSheetCompositionLaw.of_conull
    {σ : ProbabilityMeasure Sheet} (h : IsDyadicSheetCompositionLawOnConullSets σ) :
    IsDyadicSheetCompositionLaw σ := by
  intro a b ha hb
  let μ := (dyadicScaledSheetLaw σ a ha).prod (dyadicScaledSheetLaw σ b hb)
  obtain ⟨G, hG, hconull, comp, _, hlaw, hattained⟩ := h a b ha hb
  -- Pointwise attainment identifies the supplied output sheet on the whole subtype.
  have heq (q : G) : airySheetRealSeamComposition q.val = comp q :=
    airySheetRealSeamComposition_eq_of_attained q.val (comp q) (hattained q)
  -- Inclusion sends the subtype law back to the original product law.
  let μG := μ.comap (Subtype.val : G → Sheet × Sheet)
  have hincl : μG.map Subtype.val = μ :=
    (map_comap_subtypeVal hG μ).trans (Measure.restrict_eq_self_of_ae_mem hconull)
  change μ.map airySheetRealSeamComposition = _ ∧ _
  constructor
  · rw [← hincl, Measure.map_map measurable_airySheetRealSeamComposition measurable_subtypeVal]
    exact (congrArg (fun f => μG.map f) (funext heq)).trans hlaw
  · -- Transfer the simultaneous bounds and attainment on the same conull event.
    filter_upwards [hconull] with q hq
    rw [heq ⟨q, hq⟩]
    exact hattained ⟨q, hq⟩

/-- The mesh of the level in DOV `L:landscape-S`. -/
noncomputable def dyadicStep (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ k
/-- Every dyadic mesh is positive, as in DOV `L:landscape-S`. -/
theorem dyadicStep_pos (k : ℕ) : 0 < dyadicStep k := by
  unfold dyadicStep
  positivity

/-- The joint readout of all intervals in a finite family from one grid,
as in DOV `L:landscape-S`. -/
noncomputable def dyadicIntervalReadoutLaw (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (F : Finset DyadicInterval) (k : ℕ) (h : IsDyadicIntervalLevel F k) :
    Measure (F → C(ℝ × ℝ, ℝ)) :=
  (Measure.infinitePi fun _ : ℤ => dyadicScaledSheetLaw σ (dyadicStep k) (dyadicStep_pos k)).map
    (fun ω I => continuumGridField airySheetRealSeamComposition ω (dyadicIntervalGrid h I))

private theorem measurable_readout (F : Finset DyadicInterval) (k : ℕ)
    (h : IsDyadicIntervalLevel F k) : Measurable
    (fun ω I => continuumGridField airySheetRealSeamComposition ω (dyadicIntervalGrid h I)) := by
  apply Measurable.of_eval
  intro I
  exact (measurable_pi_apply (dyadicIntervalGrid h I)).comp
    (measurable_continuumGridField _ measurable_airySheetRealSeamComposition)

/-- Each grid readout is a probability law, by `measurable_continuumGridField`. -/
theorem dyadicIntervalReadoutLaw_probability (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (F : Finset DyadicInterval) (k : ℕ) (h : IsDyadicIntervalLevel F k) :
    IsProbabilityMeasure (dyadicIntervalReadoutLaw σ F k h) := by
  exact (Measure.isProbabilityMeasure_map_iff (measurable_readout F k h).aemeasurable).2
    inferInstance

private theorem step_double (k : ℕ) : dyadicStep k = 2 * dyadicStep (k + 1) := by
  unfold dyadicStep
  rw [pow_succ]
  ring

private theorem whole_grid_step (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hc : IsDyadicSheetCompositionLaw σ) (k : ℕ) :
    (Measure.infinitePi fun _ : ℤ => dyadicScaledSheetLaw σ (dyadicStep k) (dyadicStep_pos k)).map
      (fun ω p => continuumGridField airySheetRealSeamComposition ω p) =
    (Measure.infinitePi fun _ : ℤ => dyadicScaledSheetLaw σ (dyadicStep (k+1)) (dyadicStep_pos
      (k+1))).map
      (fun ω p => continuumGridField airySheetRealSeamComposition ω (continuumGridDouble p)) := by
  -- Use block durations at the fine and coarse meshes.
  let η (n : ℕ) := dyadicScaledSheetLaw σ ((n+1 : ℝ) * dyadicStep (k+1)) (mul_pos (by positivity)
    (dyadicStep_pos _))
  let ξ (n : ℕ) := dyadicScaledSheetLaw σ ((n+1 : ℝ) * dyadicStep k) (mul_pos (by positivity)
    (dyadicStep_pos _))
  -- The single total composer gives the two block output-law recursions.
  have hη (n : ℕ) : ((η 0).prod (η n)).map airySheetRealSeamComposition = η (n+1) := by
    have h := (hc (dyadicStep (k+1)) ((n+1 : ℝ) * dyadicStep (k+1))
      (dyadicStep_pos _) (mul_pos (by positivity) (dyadicStep_pos _))).1
    have he : dyadicStep (k+1) + ((n+1 : ℝ) * dyadicStep (k+1)) = ((n+1+1 : ℝ) * dyadicStep (k+1))
      := by ring
    simpa only [η, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, one_mul, he] using h
  have hξ (n : ℕ) : ((ξ 0).prod (ξ n)).map airySheetRealSeamComposition = ξ (n+1) := by
    have h := (hc (dyadicStep k) ((n+1 : ℝ) * dyadicStep k)
      (dyadicStep_pos _) (mul_pos (by positivity) (dyadicStep_pos _))).1
    have he : dyadicStep k + ((n+1 : ℝ) * dyadicStep k) = ((n+1+1 : ℝ) * dyadicStep k) := by ring
    simpa only [ξ, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, one_mul, he] using h
  -- The same product laws carry the simultaneous attained bounds.
  have hmη (n : ℕ) : ∀ᵐ p ∂(η 0).prod (η n), ∀ x y : ℝ,
      (∀ z, p.1 (x,z) + p.2 (z,y) ≤ airySheetRealSeamComposition p (x,y)) ∧
      ∃ z, p.1 (x,z) + p.2 (z,y) = airySheetRealSeamComposition p (x,y) := by
    simpa [η] using (hc (dyadicStep (k+1)) ((n+1 : ℝ) * dyadicStep (k+1))
      (dyadicStep_pos _) (mul_pos (by positivity) (dyadicStep_pos _))).2
  have hmξ (n : ℕ) : ∀ᵐ p ∂(ξ 0).prod (ξ n), ∀ x y : ℝ,
      (∀ z, p.1 (x,z) + p.2 (z,y) ≤ airySheetRealSeamComposition p (x,y)) ∧
      ∃ z, p.1 (x,z) + p.2 (z,y) = airySheetRealSeamComposition p (x,y) := by
    simpa [ξ] using (hc (dyadicStep k) ((n+1 : ℝ) * dyadicStep k)
      (dyadicStep_pos _) (mul_pos (by positivity) (dyadicStep_pos _))).2
  -- Two fine steps have exactly the duration of one coarse step.
  have hs : ξ 0 = η 1 := by
    simp only [ξ, η]
    congr 1
    convert step_double k using 1 <;> norm_num
  -- Transfer the complete grid law before selecting any finite family.
  have h := continuumDyadicOneStepProjectivity_jointLaw η ξ airySheetRealSeamComposition
    measurable_airySheetRealSeamComposition hη hξ hmη hmξ hs
  simpa [η, ξ] using h

/-- Consecutive common resolutions give the same joint sheet law, by
`continuumDyadicOneStepProjectivity_jointLaw` and `dyadicIntervalGrid_succ`. -/
theorem dyadicIntervalReadoutLaw_succ (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hc : IsDyadicSheetCompositionLaw σ) (F : Finset DyadicInterval) (k : ℕ)
    (h : IsDyadicIntervalLevel F k) (h' : IsDyadicIntervalLevel F (k + 1)) :
    dyadicIntervalReadoutLaw σ F k h = dyadicIntervalReadoutLaw σ F (k+1) h' := by
  let R : (ContinuumGridInterval → C(ℝ × ℝ, ℝ)) → F → C(ℝ × ℝ, ℝ) :=
    fun f I => f (dyadicIntervalGrid h I)
  have hR : Measurable R := Measurable.of_eval fun I => measurable_pi_apply _
  have hf := measurable_continuumGridField _ measurable_airySheetRealSeamComposition
  have hd : Measurable (fun ω p => continuumGridField airySheetRealSeamComposition ω
      (continuumGridDouble p)) := Measurable.of_eval fun p =>
    (measurable_pi_apply (continuumGridDouble p)).comp hf
  -- Restrict the whole-grid equality to the selected integer intervals.
  have he := congrArg (fun μ => μ.map R) (whole_grid_step σ hc k)
  rw [Measure.map_map hR hf, Measure.map_map hR hd] at he
  unfold dyadicIntervalReadoutLaw
  convert he using 1 <;> apply congrArg (fun f => Measure.map f _) <;> funext ω I
  · rfl
  · exact congrArg (continuumGridField airySheetRealSeamComposition ω)
      (dyadicIntervalGrid_succ h h' I)

/-- The joint law is independent of the common resolution, by repeated
`dyadicIntervalReadoutLaw_succ` and comparison at the maximum level. -/
theorem dyadicIntervalReadoutLaw_eq (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hc : IsDyadicSheetCompositionLaw σ) (F : Finset DyadicInterval)
    (k l : ℕ) (hk : IsDyadicIntervalLevel F k) (hl : IsDyadicIntervalLevel F l) :
    dyadicIntervalReadoutLaw σ F k hk = dyadicIntervalReadoutLaw σ F l hl := by
  -- Iterate one-step agreement, then compare at the maximum level.
  have aux : ∀ (a b : ℕ) (hab : a ≤ b) (ha : IsDyadicIntervalLevel F a)
      (hb : IsDyadicIntervalLevel F b),
      dyadicIntervalReadoutLaw σ F a ha = dyadicIntervalReadoutLaw σ F b hb := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro ha hb; rfl
    | succ b hab ih =>
      intro ha hb
      exact (ih ha (ha.mono hab)).trans
        (dyadicIntervalReadoutLaw_succ σ hc F b (ha.mono hab) hb)
  exact (aux k (max k l) (le_max_left _ _) hk (hk.mono (le_max_left _ _))).trans
    (aux l (max k l) (le_max_right _ _) hl (hl.mono (le_max_right _ _))).symm

/-- The finite sheet law chooses any common resolution of DOV `L:landscape-S`. -/
noncomputable def dyadicIntervalFamilyLaw (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (F : Finset DyadicInterval) : Measure (F → C(ℝ × ℝ, ℝ)) :=
  dyadicIntervalReadoutLaw σ F (Classical.choose (exists_dyadicIntervalLevel F))
    (Classical.choose_spec (exists_dyadicIntervalLevel F))

/-- The selected joint law has the readout at every common level, by
`dyadicIntervalReadoutLaw_eq`. -/
theorem dyadicIntervalFamilyLaw_readout (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hc : IsDyadicSheetCompositionLaw σ) (F : Finset DyadicInterval) (k : ℕ)
    (h : IsDyadicIntervalLevel F k) :
    dyadicIntervalFamilyLaw σ F = dyadicIntervalReadoutLaw σ F k h :=
  dyadicIntervalReadoutLaw_eq σ hc F _ k _ h

/-- The finite sheet law is a probability, by `dyadicIntervalReadoutLaw_probability`. -/
theorem dyadicIntervalFamilyLaw_probability (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (F : Finset DyadicInterval) : IsProbabilityMeasure (dyadicIntervalFamilyLaw σ F) :=
  dyadicIntervalReadoutLaw_probability σ F _ _

/-- The finite sheet laws are projective, by restriction of the same grid
readout in DOV `L:landscape-S`. -/
theorem dyadicIntervalFamilyLaw_projective (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hc : IsDyadicSheetCompositionLaw σ) :
    IsProjectiveMeasureFamily (α := fun _ : DyadicInterval => C(ℝ × ℝ, ℝ)) (dyadicIntervalFamilyLaw
      σ) := by
  intro F G hGF
  -- Use one grid for both families; restriction preserves the chosen numerators.
  let k := Classical.choose (exists_dyadicIntervalLevel F)
  let hF := Classical.choose_spec (exists_dyadicIntervalLevel F)
  have hG : IsDyadicIntervalLevel G k := fun I hI => hF I (hGF hI)
  rw [dyadicIntervalFamilyLaw_readout σ hc G k hG,
    dyadicIntervalFamilyLaw_readout σ hc F k hF]
  unfold dyadicIntervalReadoutLaw
  rw [Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : DyadicInterval => C(ℝ × ℝ,
    ℝ)) hGF) (measurable_readout F k hF)]
  congr 1

end PathLaws.DL
