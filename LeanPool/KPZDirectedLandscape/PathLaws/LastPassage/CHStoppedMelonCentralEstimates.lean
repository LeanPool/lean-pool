/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStoppedMelonCompactModulus
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStoppedExteriorAdmissibility
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStoppedGibbsWallTests
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHCentralMinimumGapPhysicalWindow
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMelonStoppingGoodEvent
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHScalarCappedBridgeComparison

/-! # CH stopped melon central estimates -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open PathLaws.BrownianBridgeGibbs
open scoped ENNReal NNReal

namespace PathLaws.DL

/-- Left endpoint of the normalized inner window in Corwin–Hammond (31). -/
noncomputable def chInnerLeft (d : ℝ) : ℝ := 1 / d
/-- Right endpoint of the normalized inner window in Corwin–Hammond (31). -/
noncomputable def chInnerRight (d : ℝ) : ℝ := 1 - 1 / d

/-- The affine unit clock for the inner window in Corwin–Hammond (31). -/
noncomputable def chInnerTime (d : ℝ) (hd : 3 ≤ d) : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) where
  toFun u := ⟨chInnerLeft d + (chInnerRight d - chInnerLeft d) * u,
    by
      have hpos : 0 < d := by linarith
      have hs : 0 < 1 / d := by positivity
      have ht : 1 / d ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hd
      have hspan : 0 ≤ 1 - 1 / d - 1 / d := by linarith
      dsimp [chInnerLeft, chInnerRight]
      constructor
      · linarith [mul_nonneg hspan u.property.1]
      · linarith [mul_nonneg hspan (sub_nonneg.mpr u.property.2)]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop

private theorem ch_inner_time_measurable {Ω : Type*} [MeasurableSpace Ω]
    (d : Ω → ℝ) (hd : ∀ x, 3 ≤ d x) (hdm : Measurable d) (u : Icc (0 : ℝ) 1) :
    Measurable (fun x => chInnerTime (d x) (hd x) u) := by
  have hleft : Measurable (fun x => 1 / d x) := measurable_const.div hdm
  apply Measurable.subtype_mk
  dsimp [chInnerTime, chInnerLeft, chInnerRight]
  fun_prop

-- The normalized inner data consists of the new duration, the sampled pins,
-- and the lower wall restricted by the same affine map.
private noncomputable def chInnerBridgeData {k : ℕ} (d : ℝ) (hd : 3 ≤ d)
    (wall : C(Icc (0 : ℝ) 1, ℝ)) (rows : Fin k → C(Icc (0 : ℝ) 1, ℝ)) :=
  let t := chInnerTime d hd
  (((⟨d - 2, by linarith⟩, (fun i => rows i (t ⟨0, by norm_num⟩),
    fun i => rows i (t ⟨1, by norm_num⟩))) :
      {v : ℝ // 0 < v} × ((Fin k → ℝ) × (Fin k → ℝ))), wall.comp t)

private theorem ch_inner_bridge_data_measurable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (d : Ω → ℝ) (wall : Ω → C(Icc (0 : ℝ) 1, ℝ))
    (rows : Ω → Fin k → C(Icc (0 : ℝ) 1, ℝ)) (hd : ∀ x, 3 ≤ d x)
    (hdm : Measurable d) (hwm : Measurable wall) (hrm : Measurable rows) :
    Measurable (fun x => chInnerBridgeData (d x) (hd x) (wall x) (rows x)) := by
  have htime := fun u => ch_inner_time_measurable d hd hdm u
  have hpin (u : Icc (0 : ℝ) 1) : Measurable (fun x i => rows x i (chInnerTime (d x) (hd x) u)) :=
    Measurable.of_eval fun i => continuous_eval.measurable.comp
      (((measurable_pi_apply i).comp hrm).prodMk (htime u))
  exact ((Measurable.subtype_mk (hdm.sub measurable_const)).prodMk
    ((hpin ⟨0, by norm_num⟩).prodMk (hpin ⟨1, by norm_num⟩))).prodMk
    (ContinuousMap.measurable_iff_eval.mpr fun u =>
      continuous_eval.measurable.comp (hwm.prodMk (htime u)))

private noncomputable def chUnitAcceptance {k : ℕ}
    (data : ({t : ℝ // 0 < t} × ((Fin k → ℝ) × (Fin k → ℝ))) × C(Icc (0 : ℝ) 1, ℝ)) : ℝ≥0∞ :=
  (rescaledMelonFreeBridgeKernel k) data.1
    ((Prod.mk data) ⁻¹' rescaledMelonProperBridgeEvent k)

private theorem ch_unit_acceptance_measurable (k : ℕ) : Measurable (@chUnitAcceptance k) :=
  Kernel.measurable_kernel_prodMk_left
    (κ := (rescaledMelonFreeBridgeKernel k).comap Prod.fst measurable_fst)
    (measurableSet_rescaledMelonProperBridgeEvent k)

/-- The proper event pulls back to physical order and bottom-row clearance,
by `rescaledMelonProperBridgeEvent` and the surjective affine bridge clock. -/
theorem ch_inner_physical_preimage {k : ℕ} {l r : ℝ} (h : l < r)
    (wall : C(Icc l r, ℝ)) (x y : Fin (k + 1) → ℝ) :
    (fun (z : Fin (k + 1) → C(Icc l r, ℝ)) i => bridgeTimeChange h (z i)) ⁻¹'
      ((fun z => (((⟨r - l, sub_pos.mpr h⟩, (x, y)), bridgeTimeChange h wall), z)) ⁻¹'
        rescaledMelonProperBridgeEvent (k + 1)) =
      {z | ∀ u, StrictMono (fun i => z i u) ∧ wall u < z 0 u} := by
  ext z
  change ((∀ i u, wall (bridgeUnitTime h u) < z i (bridgeUnitTime h u)) ∧
    ∀ u, StrictMono (fun i => z i (bridgeUnitTime h u))) ↔ _
  constructor
  · rintro ⟨hw, ho⟩ u
    obtain ⟨v, rfl⟩ := unitTime_surjective h u
    exact ⟨ho v, hw 0 v⟩
  -- Order propagates bottom-row clearance to every row.
  · exact fun hz => ⟨fun i u => (hz _).2.trans_le ((hz _).1.monotone (Fin.zero_le i)),
      fun u => (hz _).1⟩

/-- Physical acceptance mass equals its normalized proper-event section, by
`ch_inner_physical_preimage` and `stopped_physical_bridge_conditioning_eq_unit`. -/
theorem ch_inner_physical_acceptance_mass {k : ℕ} {l r : ℝ} (h : l < r)
    (wall : C(Icc l r, ℝ)) (x y : Fin (k + 1) → ℝ) :
    (Measure.pi fun i => (brownianBridgeLaw h (x i) (y i) standardWienerPathLaw :
      Measure C(Icc l r, ℝ)))
      {z | ∀ u, StrictMono (fun i => z i u) ∧ wall u < z 0 u} =
    (rescaledMelonFreeBridgeKernel (k + 1)) (⟨r - l, sub_pos.mpr h⟩, (x, y))
      ((fun z => (((⟨r - l, sub_pos.mpr h⟩, (x, y)), bridgeTimeChange h wall), z)) ⁻¹'
        rescaledMelonProperBridgeEvent (k + 1)) := by
  rw [← ch_inner_physical_preimage h wall x y, rescaledMelonFreeBridgeKernel_apply]
  exact (stopped_physical_bridge_conditioning_eq_unit (k + 1) h x y _
    ((measurableSet_rescaledMelonProperBridgeEvent (k + 1)).preimage
      (measurable_const.prodMk measurable_id))).1

/-- The inner affine clock agrees with the restriction of the outer clock,
as used in Corwin–Hammond (31). -/
theorem ch_inner_clock_identity {a b : ℝ} (hd : 3 ≤ b - a)
    (j : C(Icc (a + 1) (b - 1), Icc a b))
    (hj : ∀ u, (j u : ℝ) = u) :
    (bridgeUnitTime (show a < b by linarith)).comp (chInnerTime (b - a) hd) =
      j.comp (bridgeUnitTime (show a + 1 < b - 1 by linarith)) := by
  -- The outer duration is nonzero, so the two affine expressions agree.
  ext u
  simp only [ContinuousMap.comp_apply, hj]
  change a + (b - a) * (1 / (b - a) + (1 - 1 / (b - a) - 1 / (b - a)) * u.val) =
    a + 1 + (b - 1 - (a + 1)) * u.val
  field_simp [show b - a ≠ 0 by linarith]
  ring

/-- The sampled normalized pins are the physical inner endpoint evaluations,
by `ch_inner_clock_identity` (Corwin–Hammond (31)). -/
theorem ch_inner_sampled_pins {a b : ℝ} (hd : 3 ≤ b - a)
    (j : C(Icc (a + 1) (b - 1), Icc a b))
    (hj : ∀ u, (j u : ℝ) = u) (p : C(Icc a b, ℝ)) :
    bridgeTimeChange (show a < b by linarith) p
        (chInnerTime (b - a) hd ⟨0, by norm_num⟩) =
      p (j ⟨a + 1, by constructor <;> linarith⟩) ∧
    bridgeTimeChange (show a < b by linarith) p
        (chInnerTime (b - a) hd ⟨1, by norm_num⟩) =
      p (j ⟨b - 1, by constructor <;> linarith⟩) := by
  -- Evaluate the common clock at zero and one.
  have hc := ch_inner_clock_identity hd j hj
  constructor
  · have h := congrArg (fun f => f ⟨0, by norm_num⟩) hc
    simpa [bridgeTimeChange, ContinuousMap.comp_apply, bridgeUnitTime] using congrArg p h
  · have h := congrArg (fun f => f ⟨1, by norm_num⟩) hc
    simpa [bridgeTimeChange, ContinuousMap.comp_apply, bridgeUnitTime] using congrArg p h

/-- The physical low-acceptance event of Corwin–Hammond Proposition 5.6 (31).
The new pins are the sampled heights at the two inward unit cuts. -/
noncomputable def chInnerLowAcceptance {k : ℕ} {a b : ℝ} (h : a + 1 < b - 1)
    (wall : C(Icc a b, ℝ)) (δ : ℝ) : Set (Fin (k + 1) → C(Icc a b, ℝ)) :=
  let inc : Icc (a + 1) (b - 1) → Icc a b :=
    inclusion (fun _ hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  let s := inc ⟨a + 1, le_rfl, h.le⟩
  let t := inc ⟨b - 1, h.le, le_rfl⟩
  {p | (Measure.pi fun i => (brownianBridgeLaw h (p i s) (p i t)
      standardWienerPathLaw : Measure C(Icc (a + 1) (b - 1), ℝ)))
    {q | ∀ u, StrictMono (fun i => q i u) ∧ wall (inc u) < q 0 u} < ENNReal.ofReal δ}

private theorem ch_inner_low_acceptance_test {k : ℕ} {a b : ℝ} (hd : 3 ≤ b - a)
    (wall : C(Icc a b, ℝ)) (rows : Fin (k + 1) → C(Icc a b, ℝ)) (δ : ℝ) :
    let h : a < b := by linarith
    let d := max 3 (b - a)
    chUnitAcceptance (chInnerBridgeData d (le_max_left _ _) (bridgeTimeChange h wall)
      (fun i => bridgeTimeChange h (rows i))) < ENNReal.ofReal δ ↔
      rows ∈ chInnerLowAcceptance (by linarith) wall δ := by
  let sub : Icc (a + 1) (b - 1) ⊆ Icc a b := Icc_subset_Icc (by linarith) (by linarith)
  let j : C(Icc (a + 1) (b - 1), Icc a b) := ⟨inclusion sub, continuous_inclusion sub⟩
  -- On the physical window the clamp is inactive. Both sampled pins and the
  -- restricted wall use the physical inner clock.
  dsimp only
  simp only [max_eq_right hd, chInnerBridgeData, chUnitAcceptance]
  have hmid : a + 1 < b - 1 := by linarith
  have hw : bridgeTimeChange hmid (wall.comp j) =
      (bridgeTimeChange (show a < b by linarith) wall).comp (chInnerTime (b - a) hd) := by
    simp only [bridgeTimeChange, ContinuousMap.comp_assoc, ch_inner_clock_identity hd j (fun _
      => rfl)]
  have hp := fun i => ch_inner_sampled_pins hd j (fun _ => rfl) (rows i)
  simp only [(hp _).1, (hp _).2, ← hw]
  have hm := ch_inner_physical_acceptance_mass hmid (wall.comp j)
    (fun i => rows i (j ⟨a + 1, le_rfl, hmid.le⟩))
    (fun i => rows i (j ⟨b - 1, hmid.le, le_rfl⟩))
  have hdur : (⟨b - 1 - (a + 1), sub_pos.mpr hmid⟩ : {t : ℝ // 0 < t}) =
      ⟨b - a - 2, by linarith⟩ := Subtype.ext (by dsimp; ring)
  rw [hdur] at hm
  rw [← hm]
  rfl

private theorem ch_physical_wall_certificate {a b : ℝ} (h : a < b) (K : NNReal)
    (f : ℝ → ℝ) (wall : C(Icc a b, ℝ)) (hf : ∀ u : Icc a b, f u = wall u)
    (hs : chStoppedWallSupports K (b - a) (bridgeTimeChange h wall)) :
    ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc a b) g ∧
      (∀ u ∈ Icc a b, f u ≤ g u) ∧
      (∀ v : ℝ → ℝ, ConcaveOn ℝ (Icc a b) v →
        (∀ u ∈ Icc a b, f u ≤ v u) → ∀ u ∈ Icc a b, g u ≤ v u) ∧
      LipschitzWith K (fun u : Icc a b => g u) := by
  -- Pull the two support lines back by the inverse unit clock.
  have hends :
      bridgeTimeChange h wall ⟨0, by norm_num⟩ = f a ∧
      bridgeTimeChange h wall ⟨1, by norm_num⟩ = f b :=
    ⟨(congrArg wall (Subtype.ext (show a + (b - a) * 0 = a by ring))).trans (hf ⟨a, le_rfl,
      h.le⟩).symm,
     (congrArg wall (Subtype.ext (show a + (b - a) * 1 = b by ring))).trans (hf ⟨b, h.le,
       le_rfl⟩).symm⟩
  have hlines (t : Icc a b) :
      f t ≤ f a + (K : ℝ) * (t - a) ∧ f t ≤ f b + (K : ℝ) * (b - t) := by
    obtain ⟨u, rfl⟩ := unitTime_surjective h t
    obtain ⟨hl, hr⟩ := hs u
    change wall (bridgeUnitTime h u) ≤ _ at hl hr
    rw [← hf, hends.1] at hl
    rw [← hf, hends.2] at hr
    change f (a + (b - a) * u.val) ≤ _ at hl hr
    change f (a + (b - a) * u.val) ≤ f a + (K : ℝ) * (a + (b - a) * u.val - a) ∧
      f (a + (b - a) * u.val) ≤ f b + (K : ℝ) * (b - (a + (b - a) * u.val))
    constructor
    · convert hl using 1; ring
    · convert hr using 1; ring
  exact ch_support_leastConcaveMajorant h f K (fun t ht => (hlines ⟨t, ht⟩).1)
    (fun t ht => (hlines ⟨t, ht⟩).2)

/-- The strict adjacent near-contact event in Corwin–Hammond (32) and (6).
At rank one the index of an adjacent pair belongs to `Fin 0`. -/
def chStrictSmallGap {s t : ℝ} (n : ℕ) (δ : ℝ) :
    Set (Fin (n + 1) → C(Icc s t, ℝ)) :=
  {p | ∃ i : Fin n, ∃ u : Icc s t, p i.succ u - p i.castSucc u < δ}

/-- The strict test (32) is Borel by `measurableSet_chCentralSmallGap`,
taking a countable union of the closed-threshold tests below the cutoff. -/
theorem measurableSet_chStrictSmallGap {s t : ℝ} (n : ℕ) (δ : ℝ) :
    MeasurableSet (chStrictSmallGap (s := s) (t := t) n δ) := by
  have heq : chStrictSmallGap (s := s) (t := t) n δ =
      ⋃ q : {q : ℚ // (q : ℝ) < δ}, chCentralSmallGap n (q.val : ℝ) := by
    ext p
    simp only [chStrictSmallGap, chCentralSmallGap, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨i, u, hu⟩
      obtain ⟨q, hq, hδ⟩ := exists_rat_btwn hu
      exact ⟨⟨q, hδ⟩, i, u, hq.le⟩
    · rintro ⟨q, i, u, hu⟩
      exact ⟨i, u, hu.trans_lt q.property⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q => measurableSet_chCentralSmallGap n q.val

private theorem ch_inner_gap_test {n : ℕ} {a b : ℝ} (hd : 3 ≤ b - a)
    (j : C(Icc (a + 1) (b - 1), Icc a b)) (hj : ∀ u, (j u : ℝ) = u)
    (rows : Fin (n + 1) → C(Icc a b, ℝ)) (δ : ℝ) :
    let d := max 3 (b - a)
    (fun i => (bridgeTimeChange (show a < b by linarith) (rows i)).comp
      (chInnerTime d (le_max_left _ _))) ∈ chStrictSmallGap n δ ↔
    (fun i => (rows i).comp j) ∈ chStrictSmallGap n δ := by
  -- The two clocks land at the same physical times, and cover the central window.
  have hc := ch_inner_clock_identity hd j hj
  simp only [max_eq_right hd, chStrictSmallGap, mem_ofPred_eq, bridgeTimeChange,
    ContinuousMap.comp_assoc, hc, ContinuousMap.comp_apply]
  exact exists_congr fun i => ((unitTime_surjective (show a + 1 < b - 1 by linarith)).exists
    (p := fun u => rows i.succ (j u) - rows i.castSucc (j u) < δ)).symm

/-- The actual guarded stopped low-acceptance event of Corwin–Hammond (31). -/
noncomputable def chGuardedInnerLowAcceptance {N n : ℕ} {T U V : ℝ} (hT : 0 < T)
    (hk : n + 1 < N + 1) (hU : U < -(T + 2)) (hV : T + 2 < V) (M δ : ℝ) :
    Set (Fin (N + 1) → C(Icc U V, ℝ)) :=
  {X |
    let l := chGuardedSupportLeft hT hk hU.le hV.le M X
    let r := chGuardedSupportRight hT hk hU.le hV.le M X
    let hg := chGuardedSupport_guards hT hk hU hV M X
    let inc : C(Icc l r, Icc U V) :=
      ⟨inclusion (Icc_subset_Icc hg.1.1.le hg.1.2.2.le), continuous_inclusion _⟩
    (fun i => (X (rescaledMelonTopRow hk.le i).val).comp inc) ∈
      chInnerLowAcceptance hg.2.2.1
        ((X (rescaledMelonLowerRow hk).val).comp inc) δ}

private theorem ch_stopped_good_mass {Ω D S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : Set Ω) (hE : MeasurableSet E)
    (O : Ω → D) (Y : Ω → S) (κ : Ω → Measure S) (B : Set (D × S)) (hB : MeasurableSet B)
    (hsample : Measurable (fun X => (O X, Y X))) (ε : ℝ) (hε : 0 < ε)
    (hpred : IntegrableOn (fun X => ∫ z, B.indicator (1 : D × S → ℝ) (O X, z) ∂κ X) E P)
    (hint : (∫ X in E, B.indicator (1 : D × S → ℝ) (O X, Y X) ∂P) =
      ∫ X in E, ∫ z, B.indicator (1 : D × S → ℝ) (O X, z) ∂κ X ∂P)
    (hbound : ∀ X ∈ E, κ X (Prod.mk (O X) ⁻¹' B) < ENNReal.ofReal ε) :
    P.real (((fun X => (O X, Y X)) ⁻¹' B) ∩ E) < ε := by
  let F := B.indicator (1 : D × S → ℝ)
  have hfiber (X : Ω) (hX : X ∈ E) : (∫ z, F (O X, z) ∂κ X) < ε := by
    change (∫ z, (Prod.mk (O X) ⁻¹' B).indicator (1 : S → ℝ) z ∂κ X) < _
    have hsec : MeasurableSet (Prod.mk (O X) ⁻¹' B) :=
      hB.preimage (measurable_const.prodMk measurable_id)
    rw [integral_indicator_one hsec]
    exact ENNReal.toReal_lt_of_lt_ofReal (hbound X hX)
  have hsampleB := hB.preimage hsample
  have hleft : (∫ X in E, F (O X, Y X) ∂P) = P.real (((fun X => (O X, Y X)) ⁻¹' B) ∩ E) :=
    (integral_indicator_one hsampleB).trans (measureReal_restrict_apply hsampleB)
  rw [← hleft, hint]
  by_cases hnull : P E = 0
  · rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
    exact hε
  have hpos : 0 < ∫ X in E, (ε - ∫ z, F (O X, z) ∂κ X) ∂P := by
    have hae := (ae_restrict_mem (μ := P) hE).mono fun X hX => sub_pos.mpr (hfiber X hX)
    apply (integral_pos_iff_support_of_nonneg_ae (hae.mono fun X hX => hX.le)
      ((integrable_const _).sub hpred)).2
    have hsupport : Function.support (fun X => ε - ∫ z, F (O X, z) ∂κ X)
        =ᵐ[P.restrict E] Set.univ := by
      filter_upwards [hae] with X hX
      exact iff_of_true hX.ne' (mem_univ X)
    rw [measure_congr hsupport, Measure.restrict_apply_univ]
    exact pos_iff_ne_zero.mpr hnull
  rw [integral_sub (integrable_const _) hpred, integral_const, smul_eq_mul,
    measureReal_def, Measure.restrict_apply_univ, ← measureReal_def] at hpos
  exact (sub_pos.mp hpos).trans_le
    (mul_le_of_le_one_left hε.le (measureReal_le_one (μ := P) (s := E)))

private theorem ch_add_bad_exterior_budget {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A E : Set Ω) (ε : ℝ)
    (hA : P.real (A ∩ E) < ε / 2) (hbad : P.real Eᶜ ≤ ε / 2) : P.real A < ε := calc
  P.real A ≤ P.real ((A ∩ E) ∪ Eᶜ) := measureReal_mono (subset_inter_union_compl_right A E)
  _ ≤ P.real (A ∩ E) + P.real Eᶜ := measureReal_union_le _ _
  _ < ε := by linarith

private theorem measurable_max_three_sub {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] :
    Measurable (fun z : ((ℝ × ℝ) × β) × γ => max 3 (z.1.1.2 - z.1.1.1)) :=
  measurable_const.max ((measurable_snd.comp (measurable_fst.comp measurable_fst)).sub
    (measurable_fst.comp (measurable_fst.comp measurable_fst)))

/-- The unit-interval gap test is measurable jointly in the inner time data and the sample. -/
private theorem measurableSet_innerTime_gapTest {α : Type*} [MeasurableSpace α] (n : ℕ) (δ : ℝ)
    (d : α × (Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)) → ℝ) (ht : ∀ z, 3 ≤ d z) (hdm : Measurable d) :
    MeasurableSet ((fun (z : α × (Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ))) i =>
      (z.2 i).comp (chInnerTime (d z) (ht z))) ⁻¹' chStrictSmallGap n δ) :=
  (measurableSet_chStrictSmallGap n δ).preimage <|
    Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun u =>
      continuous_eval.measurable.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
        (ch_inner_time_measurable d ht hdm u))

/-- Corwin–Hammond (31)–(32), (35) and (6) on the actual stopped melon
in the fixed-budget construction of §5.2. At outer radius `T + 2`, the
accepted half-inset argument in `ch_support_windows_separated_for_regularization_at_add_two`
uses `K = 4M` in Lemma 5.5 and (34), giving separation `2 * (T + 2) - 1 > 3`
as required by the approved Proposition 5.6 scope. On (29) the guarded clocks
agree with the extended right-slope cuts in Definition 5.4 by
`ch_derivativeThresholds_eq_guardedSupport_event29`. The cutoff is shared
and uniform in the melon size for this fixed error budget. -/
theorem rescaledMelon_stopped_central_estimates (n : ℕ) (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε) :
    ∃ L : ℕ, ∃ hL : T + 2 ≤ L, ∃ M : ℝ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m : ℕ in atTop, ∃ hk : n + 1 < (m + 1) + 1,
        let U : ℝ := -(L : ℝ) - 1
        let V : ℝ := (L : ℝ) + 3
        let hU : U < -(T + 2) := by dsimp [U]; linarith
        let hV : T + 2 < V := by dsimp [V]; linarith
        let P : Measure (Fin (m + 2) → C(Icc U V, ℝ)) := (rescaledBrownianMelonLaw ⟨m + 2, by
          omega⟩).toMeasure.map (rescaledMelonNormalizedWindow U V)
        let low := chGuardedInnerLowAcceptance hT hk hU hV M δ
        let central : Set (Fin (m + 2) → C(Icc U V, ℝ)) := {X |
          let l := chGuardedSupportLeft hT hk hU.le hV.le M X
          let r := chGuardedSupportRight hT hk hU.le hV.le M X
          let hg := (chGuardedSupport_guards hT hk hU hV M X).2
          let sub := Icc_subset_Icc hg.1.le hg.2.2.le
          (fun i => (X (rescaledMelonTopRow hk.le i).val).comp ⟨inclusion sub, continuous_inclusion
            sub⟩) ∈ chStrictSmallGap (s := l + 1) (t := r - 1) n δ}
        let sub : Icc (-T) T ⊆ Icc U V := Icc_subset_Icc (by linarith) (by linarith)
        let core := (fun X i => (X (rescaledMelonTopRow hk.le i).val).comp
          ⟨inclusion sub, continuous_inclusion sub⟩) ⁻¹' chStrictSmallGap n δ
        (MeasurableSet low ∧ P.real low < ε) ∧
          (MeasurableSet central ∧ P.real central < ε) ∧ MeasurableSet core ∧ P.real core < ε := by
  classical
  obtain ⟨L, hL, C, hevent⟩ := rescaledMelon_stopping_good_event (n + 1) (by omega) (T + 2) (ε /
    2) (by linarith) (by positivity)
  let M := max C 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  let K : NNReal := ⟨4 * M, by positivity⟩
  have hK : 0 < K := by exact_mod_cast (show (0 : ℝ) < 4 * M by positivity)
  obtain ⟨δ, hδ, huniform⟩ := ch_central_acceptance_and_gap_uniform_threshold_physical
    n K M (2 * (T + 2)) hK hM (by linarith) (ε / 2) (by positivity)
  refine ⟨L, hL, M, hM, δ, hδ, ?_⟩
  let U : ℝ := -(L : ℝ) - 1
  filter_upwards [hevent, (tendsto_add_atTop_nat 1).eventually
    (rescaledMelonTime_eventually_pos_at U)] with m ⟨hk, h29⟩ hclock
  refine ⟨hk, ?_⟩
  intro U V hU hV P low central coreSub core
  let Ω := Fin (m + 2) → C(Icc U V, ℝ)
  let S := Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)
  let D := (ℝ × ℝ) × ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) × C(Icc (0 : ℝ) 1, ℝ)
  let left : Ω → ℝ := chGuardedSupportLeft hT hk hU.le hV.le M
  let right : Ω → ℝ := chGuardedSupportRight hT hk hU.le hV.le M
  let hg := fun X => (chGuardedSupport_guards hT hk hU hV M X).1
  have hstop : ∀ l r, U < l → l < r → r < V → MeasurableSet[MeasurableSpace.comap
        (rescaledMelonSubwindowObserve (rescaledMelonTopBlock (m + 1) (n + 1)) U V l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X} := by
    intro l r _ _ _
    simpa only [left, right, add_zero, sub_zero] using
      chGuardedSupport_stopping_domain hT hk hU.le hV.le M 0 l r
  let p (X : Ω) : {p : ℝ × ℝ // U ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ V} :=
    ⟨(left X, right X), (hg X).1.le, (hg X).2.1, (hg X).2.2.le⟩
  let q (X : Ω) : {p : ℝ × ℝ // U ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ V} :=
    ⟨(left X, right X), (hg X).1.le, (hg X).2.1.le, (hg X).2.2.le⟩
  let w (X : Ω) := rescaledMelonAffineReadout (X (rescaledMelonLowerRow hk).val) (q X)
  let Y : Ω → S := fun X i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk.le i).val) (q X)
  let x := fun (X : Ω) i => X (rescaledMelonTopRow hk.le i).val
    ⟨left X, (hg X).1.le, ((hg X).2.1.trans (hg X).2.2).le⟩
  let y := fun (X : Ω) i => X (rescaledMelonTopRow hk.le i).val
    ⟨right X, ((hg X).1.trans (hg X).2.1).le, (hg X).2.2.le⟩
  have hx (X : Ω) : (fun i => Y X i ⟨0, by norm_num⟩) = x X := by
    simp only [Y, x, rescaledMelonAffineReadout, ContinuousMap.coe_mk, q, mul_zero, add_zero]
  have hy (X : Ω) : (fun i => Y X i ⟨1, by norm_num⟩) = y X := by
    simp only [Y, y, rescaledMelonAffineReadout, ContinuousMap.coe_mk, q, mul_one,
      show left X + (right X - left X) = right X by ring]
  let O : Ω → D := fun X => ((left X, right X), (x X, y X), w X)
  let E : Set Ω := {X | chStoppedBoundaryGood n T M (left X) (right X) (w X) (x X) (y X)}
  -- Apply stopped Gibbs to the good exterior and the bounded joint low test.
  have hE := ch_stoppedBoundaryGood_exterior_measurable hk U V T M left right hg hstop
  obtain ⟨κ, hO, hm, _, hκeq, _, hjoint⟩ :=
    rescaledMelon_stopping_gibbs_boundary_joint_test hk.le (by omega) hclock left right hg hk hstop
  have hE' : MeasurableSet E := hm _ hE
  let d : D × S → ℝ := fun z => max 3 (z.1.1.2 - z.1.1.1)
  let ht : ∀ z, 3 ≤ d z := fun _ => le_max_left _ _
  have hdm : Measurable d := measurable_max_three_sub
  let Ltest : Set (D × S) :=
    {z | chUnitAcceptance (chInnerBridgeData (d z) (ht z) z.1.2.2 z.2) < ENNReal.ofReal δ}
  have hLtest : MeasurableSet Ltest := measurableSet_lt ((ch_unit_acceptance_measurable _).comp
    (ch_inner_bridge_data_measurable d _ Prod.snd ht hdm (measurable_snd.comp (measurable_snd.comp
      measurable_fst)) measurable_snd)) measurable_const
  let Gtest : Set (D × S) :=
    (fun z i => (z.2 i).comp (chInnerTime (d z) (ht z))) ⁻¹' chStrictSmallGap n δ
  have hGtest : MeasurableSet Gtest := measurableSet_innerTime_gapTest n δ d ht hdm
  -- The test on the actual stopped sample is the physical acceptance test.
  let inc := fun X : Ω => (⟨inclusion (Icc_subset_Icc (hg X).1.le (hg X).2.2.le),
    continuous_inclusion _⟩ : C(Icc (left X) (right X), Icc U V))
  have hd_all (X : Ω) : 3 ≤ right X - left X := by
    have hl : left X ≤ -(T + 2) + 1 / 2 := min_le_right _ _
    have hr : T + 2 - 1 / 2 ≤ right X := le_max_right _ _
    linarith
  have hlow : (fun X => (O X, Y X)) ⁻¹' Ltest = low := Set.ext fun X =>
    ch_inner_low_acceptance_test (hd_all X) ((X (rescaledMelonLowerRow hk).val).comp (inc X))
      (fun i => (X (rescaledMelonTopRow hk.le i).val).comp (inc X)) δ
  have hsample := (hO.mono hm le_rfl).prodMk
    (rescaledMelonStoppingInterior_readout_measurable hk.le U V left right hg hstop)
  have hcentral : (fun X => (O X, Y X)) ⁻¹' Gtest = central := by
    ext X
    let sub : Icc (left X + 1) (right X - 1) ⊆ Icc (left X) (right X) :=
      Icc_subset_Icc (by linarith) (by linarith)
    exact ch_inner_gap_test (hd_all X) ⟨inclusion sub, continuous_inclusion sub⟩ (fun _ => rfl)
      (fun i => (X (rescaledMelonTopRow hk.le i).val).comp (inc X)) δ
  have hcore : MeasurableSet core := (measurableSet_chStrictSmallGap n δ).preimage <|
    Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun u =>
      (ContinuousMap.measurable_eval (inclusion coreSub u)).comp (measurable_pi_apply _)
  -- On the good exterior, transfer the section to the physical avoiding law.
  have hfiber (X : Ω) (hX : X ∈ E) : κ X (Prod.mk (O X) ⁻¹' Ltest) < ENNReal.ofReal (ε / 2) ∧
      κ X (Prod.mk (O X) ⁻¹' Gtest) < ENNReal.ofReal (ε / 2) := by
    have hb : chStoppedBoundaryGood n T M (left X) (right X) (w X) (x X) (y X) := hX
    obtain ⟨hd, hu, _⟩ := ch_stoppedBoundaryGood_geometry hT _ _ _ hb
    obtain ⟨_, _, _, _, hs, hox, hoy, hwx, hwy, hrange⟩ := hb
    let wallX := (X (rescaledMelonLowerRow hk).val).comp (inc X)
    let f : ℝ → ℝ := fun t => wallX (projIcc _ _ (hg X).2.1.le t)
    have hf (u : Icc (left X) (right X)) : f u = wallX u :=
        congrArg wallX (projIcc_of_mem _ u.property)
    have hfx : f (left X) < x X 0 := by
      rw [hf ⟨left X, le_rfl, (hg X).2.1.le⟩]
      simpa only [wallX, ContinuousMap.comp_apply, w, rescaledMelonAffineReadout,
        ContinuousMap.coe_mk, inc, inclusion, q, mul_zero, add_zero] using hwx
    have hfy : f (right X) < y X 0 := by
      rw [hf ⟨right X, (hg X).2.1.le, le_rfl⟩]
      simpa only [wallX, ContinuousMap.comp_apply, w, rescaledMelonAffineReadout,
        ContinuousMap.coe_mk, inc, inclusion, q, mul_one,
        show left X + (right X - left X) = right X by ring] using hwy
    have hfm : Measurable (fun u : Icc (left X) (right X) => f u) :=
      (wallX.continuous.comp continuous_projIcc).measurable.comp measurable_subtypeVal
    have hcert := ch_physical_wall_certificate (hg X).2.1 K f wallX hf hs
    have hsmall := (huniform _ _ hd hu f hfm hcert _ _ hox hoy hfx hfy hrange)
    let sub : Icc (left X + 1) (right X - 1) ⊆ Icc (left X) (right X) :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hmid : ∀ u : Icc (left X + 1) (right X - 1), f u = wallX (inclusion sub u) :=
      fun u => hf (inclusion sub u)
    let read := fun (z : Fin (n + 1) → C(Icc (left X) (right X), ℝ)) i =>
      bridgeTimeChange (hg X).2.1 (z i)
    have hread : Measurable read := Measurable.of_eval fun i =>
      (continuous_bridgeTimeChange (hg X).2.1).measurable.comp (measurable_pi_apply i)
    let avoid : Set S := {z | (∀ i u, w X u < z i u) ∧ ∀ u, StrictMono (fun i => z i u)}
    let μ (x y : Fin (n + 1) → ℝ) := Measure.pi fun i =>
      (brownianBridgeLaw (hg X).2.1 (x i) (y i) standardWienerPathLaw :
        Measure C(Icc (left X) (right X), ℝ))
    have hlaw : rescaledMelonTopBlockBridgeLaw hk.le X (p X) = (cond (μ (fun i => Y X i ⟨0, by
      norm_num⟩) (fun i => Y X i ⟨1, by norm_num⟩)) (read ⁻¹' avoid)).map read :=
      stopped_melon_bridge_fiber_eq_physical hk X (p X)
    rw [hx X, hy X] at hlaw
    -- The conditioned laws use the same pins, lower wall and order event.
    have havoid : read ⁻¹' avoid = {z | (∀ u, StrictMono (fun i => z i u)) ∧
          ∀ u : Icc (left X) (right X), f u < z 0 u} := by
      refine (ch_inner_physical_preimage (hg X).2.1 wallX (x X) (y X)).trans ?_
      ext z
      change (∀ u : Icc (left X) (right X), StrictMono (fun i => z i u) ∧ wallX u < z 0 u) ↔
        (∀ u, StrictMono (fun i => z i u)) ∧ ∀ u : Icc (left X) (right X), f u < z 0 u
      simp only [hf, forall_and]
      exact Iff.rfl
    have hmass (B : Set (D × S)) (hB : MeasurableSet B) : κ X (Prod.mk (O X) ⁻¹' B) = cond (μ (x
        X) (y X)) {z | (∀ u, StrictMono (fun i => z i u)) ∧ ∀ u : Icc (left X) (right X), f u < z
        0 u} (read ⁻¹' (Prod.mk (O X) ⁻¹' B)) := by
      rw [hκeq X, hlaw, Measure.map_apply hread (hB.preimage measurable_prodMk_left), havoid]
    constructor
    · -- For (31), the inner wall and pins are the actual restricted data.
      have hpre : read ⁻¹' (Prod.mk (O X) ⁻¹' Ltest) = chInnerLowAcceptance (by linarith) wallX δ
        := Set.ext fun z => ch_inner_low_acceptance_test hd wallX z δ
      rw [hmass Ltest hLtest, hpre]
      simpa only [chInnerLowAcceptance, forall_and, hmid] using hsmall.1
    · -- For (32), the existential test implies the strict attained minimum test.
      rw [hmass Gtest hGtest]
      refine (measure_mono ?_).trans_lt hsmall.2
      let j : C(Icc (left X + 1) (right X - 1), Icc (left X) (right X)) :=
        ⟨inclusion sub, continuous_inclusion sub⟩
      intro z hz
      obtain ⟨i, u, hu⟩ := (ch_inner_gap_test hd j (fun _ => rfl) z δ).mp hz
      cases n with
      | zero => exact Fin.elim0 i
      | succ n =>
        let rows := fun i => (z i).comp j
        obtain ⟨i₀, u₀, hleast, htest⟩ := ch_adjacent_gap_compact_minimum (by linarith) n rows δ
        exact ⟨i₀, u₀, hleast, htest.mpr ⟨i, u, hu⟩⟩
  -- Integrate the strict good-fiber estimate and add the budget from (29).
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (measurable_rescaledMelonNormalizedWindow U V).aemeasurable).2
      (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).prop
  have hgood (B : Set (D × S)) (hB : MeasurableSet B) (hbound : ∀ X ∈ E, κ X (Prod.mk (O X) ⁻¹' B)
      < ENNReal.ofReal (ε / 2)) : P.real (((fun X => (O X, Y X)) ⁻¹' B) ∩ E) < ε / 2 := by
    let F := B.indicator (1 : D × S → ℝ)
    have hFbound (z : D × S) : ‖F z‖ ≤ 1 := by by_cases hz : z ∈ B <;> simp [F, hz]
    obtain ⟨_, _, hpred, hint⟩ := (hjoint E hE).2 F (measurable_const.indicator hB) 1 hFbound
    exact ch_stopped_good_mass P E hE' O Y (fun X => κ X) B hB hsample (ε / 2)
      (by positivity) hpred hint hbound
  have hsub := ch_rescaledMelon_event29_stoppedBoundaryGood m n hT hM hk
    (show U ≤ -(T + 3) by dsimp [U]; linarith) (show T + 3 ≤ V by dsimp [V]; linarith) hclock
  have hElarge : 1 - ε / 2 ≤ P.real E := by
    refine (h29 M (le_max_left _ _)).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    filter_upwards [hsub] with X hX hgood
    change chStoppedBoundaryGood n T M (left X) (right X) (w X) (x X) (y X)
    rw [← hx X, ← hy X]
    exact hX hgood
  have hbad : P.real Eᶜ ≤ ε / 2 := by rw [probReal_compl_eq_one_sub hE']; linarith
  have hlowGood := hlow ▸ hgood Ltest hLtest (fun X hX => (hfiber X hX).1)
  have hcentralGood := hcentral ▸ hgood Gtest hGtest (fun X hX => (hfiber X hX).2)
  -- On the good exterior the full fixed core lies inside the central window.
  have hcoreSub : core ∩ E ⊆ central ∩ E := by
    rintro X ⟨⟨i, u, hu⟩, hX⟩
    have hsub := (ch_stoppedBoundaryGood_geometry hT _ _ _ hX).2.2
    exact ⟨⟨i, ⟨u, hsub u.property⟩, hu⟩, hX⟩
  exact ⟨⟨hlow ▸ hLtest.preimage hsample, ch_add_bad_exterior_budget P low E ε hlowGood hbad⟩,
    ⟨hcentral ▸ hGtest.preimage hsample, ch_add_bad_exterior_budget P central E ε hcentralGood
    hbad⟩, hcore, ch_add_bad_exterior_budget P core E ε ((measureReal_mono hcoreSub).trans_lt
    hcentralGood) hbad⟩

/-- Corwin–Hammond (31) at fixed budget in §5.2, with `K = 4M` and the approved half-unit
insets and three-unit separation of `rescaledMelon_stopped_central_estimates`.
The guarded cuts agree with the extended right-slope cuts on (29). -/
theorem rescaledMelon_stopped_inner_acceptance_low_tail (n : ℕ) (T ε : ℝ)
    (hT : 0 < T) (hε : 0 < ε) :
    ∃ L : ℕ, ∃ hL : T + 2 ≤ L, ∃ M : ℝ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m : ℕ in atTop, ∃ hk : n + 1 < (m + 1) + 1,
        let U : ℝ := -(L : ℝ) - 1
        let V : ℝ := (L : ℝ) + 3
        let hU : U < -(T + 2) := by dsimp [U]; linarith
        let hV : T + 2 < V := by dsimp [V]; linarith
        let P : Measure (Fin (m + 2) → C(Icc U V, ℝ)) :=
          (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
            (rescaledMelonNormalizedWindow U V)
        let low := chGuardedInnerLowAcceptance hT hk hU hV M δ
        MeasurableSet low ∧ P.real low < ε := by
  obtain ⟨L, hL, M, hM, δ, hδ, h⟩ := rescaledMelon_stopped_central_estimates n T ε hT hε
  refine ⟨L, hL, M, hM, δ, hδ, ?_⟩
  filter_upwards [h] with m hm
  exact ⟨hm.choose, hm.choose_spec.1⟩

/-- The bad exterior event for Corwin–Hammond Proposition 3.6 at the inward
unit cuts in §5.2 is the union of either shifted pin bound failing and (31)
at the same cutoff. Its exterior measurability comes from
`stopped_melon_good_event_measurable` at these clocks. -/
theorem ch_guarded_shifted_modulus_bad_exterior {N n : ℕ} {T U V : ℝ} (hT : 0 < T)
    (hk : n + 1 < N + 1) (hU : U < -(T + 2)) (hV : T + 2 < V) (M B δ : ℝ) :
    let left := fun X => chGuardedSupportLeft hT hk hU.le hV.le M X + 1
    let right := fun X => chGuardedSupportRight hT hk hU.le hV.le M X - 1
    let hg := fun X => (chGuardedSupport_guards hT hk hU hV M X).2
    let stop := fun l r (_ : U < l) (_ : l < r) (_ : r < V) =>
      chGuardedSupport_stopping_domain hT hk hU.le hV.le M 1 l r
    let q := fun X => ⟨(left X, right X), (hg X).1.le, (hg X).2.1.le, (hg X).2.2.le⟩
    let Y := fun X i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk.le i).val) (q X)
    let x := fun X i => Y X i ⟨0, by norm_num⟩
    let y := fun X i => Y X i ⟨1, by norm_num⟩
    let w := fun X => rescaledMelonAffineReadout (X (rescaledMelonLowerRow hk).val) (q X)
    let F := fun X => Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨right X - left X, sub_pos.mpr (hg X).2.1⟩, (x X i, y X i))
    let G := {X | (∀ i, |x X i| ≤ B) ∧ (∀ i, |y X i| ≤ B) ∧ ENNReal.ofReal δ ≤
      F X {z | (∀ i u, w X u < z i u) ∧ ∀ u, StrictMono (fun i => z i u)}}
    let bad := ({X | ∃ i, B < |x X i|} ∪ {X | ∃ i, B < |y X i|}) ∪
      chGuardedInnerLowAcceptance hT hk hU hV M δ
    Gᶜ = bad ∧ MeasurableSet[rescaledMelonStoppingExterior
      (rescaledMelonTopBlock N (n + 1)) U V left right stop] bad := by
  intro left right hg stop q Y x y w F G bad
  have hm : MeasurableSet[rescaledMelonStoppingExterior
      (rescaledMelonTopBlock N (n + 1)) U V left right stop] Gᶜ :=
    (stopped_melon_good_event_measurable hk left right hg stop B δ).compl
  suffices heq : Gᶜ = bad from ⟨heq, heq ▸ hm⟩
  -- Transfer the consumer's normalized acceptance mass to the physical cuts.
  ext X
  let sub : Icc (left X) (right X) ⊆ Icc U V := Icc_subset_Icc (hg X).1.le (hg X).2.2.le
  let wall := (X (rescaledMelonLowerRow hk).val).comp
    (⟨inclusion sub, continuous_inclusion sub⟩ : C(Icc (left X) (right X), Icc U V))
  have hmass := ch_inner_physical_acceptance_mass (hg X).2.1 wall (x X) (y X)
  rw [rescaledMelonFreeBridgeKernel_apply] at hmass
  change _ = F X {z | (∀ i u, w X u < z i u) ∧ ∀ u, StrictMono (fun i => z i u)} at hmass
  have hlow : X ∈ chGuardedInnerLowAcceptance hT hk hU hV M δ ↔
      F X {z | (∀ i u, w X u < z i u) ∧ ∀ u, StrictMono (fun i => z i u)} < ENNReal.ofReal δ := by
    rw [← hmass]
    simp only [chGuardedInnerLowAcceptance, chInnerLowAcceptance, mem_ofPred_eq, x, y, Y, q,
      rescaledMelonAffineReadout, ContinuousMap.coe_mk, mul_zero, add_zero, mul_one,
      show left X + (right X - left X) = right X by ring]
    rfl
  simp only [G, bad, mem_compl_iff, mem_ofPred_eq, mem_union, not_and_or, not_forall, not_le, hlow]
  exact or_assoc.symm

end PathLaws.DL
