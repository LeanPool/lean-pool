/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBridgeTimeChange
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberEntranceSublinear

/-! # Coalesced Brownian bridge paths -/

@[expose] public section

namespace PathLaws
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The inverse identity `bridgeToMotion_inverse` determines a bridge with
its terminal value from its motion image (DOV SS:brownian). -/
theorem bridgeToMotion_injective_of_terminal_eq {T : ℝ} (hT : 0 < T)
    (p q : C(Set.Icc (0 : ℝ) T, ℝ))
    (hterminal : p ⟨T, hT.le, le_rfl⟩ = q ⟨T, hT.le, le_rfl⟩)
    (h : bridgeToMotion hT p = bridgeToMotion hT q) : p = q := by
  -- The inverse clock gives all interior values; the endpoint is given.
  ext s
  by_cases hs : (s : ℝ) < T
  · rw [bridgeToMotion_inverse hT p s hs, bridgeToMotion_inverse hT q s hs, h]
  · have he : s = ⟨T, hT.le, le_rfl⟩ := by
      apply Subtype.ext
      exact le_antisymm s.property.2 (le_of_not_gt hs)
    simpa only [he] using hterminal

/-- The zero-start entrance law has a measurable full-measure domain on which
all rows start at zero, stay strictly ordered at positive times, and grow
sublinearly, by `brownianChamberEntranceContinuousLaw_sublinear` and
`brownianChamberEntranceZeroPath_ordered` (DOV SS:brownian). -/
theorem exists_brownianChamberEntrance_bridge_domain {n : ℕ}
    (P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)))
    (Q : ProbabilityMeasure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ)))
    (hQ : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (Q : Measure (Fin n → C({t : ℝ≥0 // 0 < t}, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha) = brownianChamberEntranceWindow n a q)
    (hP : (P : Measure (Fin n → C(ℝ≥0, ℝ))).map
      brownianChamberEntrancePositiveRestrict = (Q : Measure _))
    (hzero : ∀ᵐ X ∂(P : Measure (Fin n → C(ℝ≥0, ℝ))), ∀ i, X i 0 = 0) :
    ∃ S : Set (Fin n → C(ℝ≥0, ℝ)), MeasurableSet S ∧
      (∀ᵐ X ∂(P : Measure (Fin n → C(ℝ≥0, ℝ))), X ∈ S) ∧
      ∀ X ∈ S, (∀ i, X i 0 = 0) ∧
        (∀ t : {t : ℝ≥0 // 0 < t}, StrictMono (fun i => X i t.val)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ R : ℝ≥0, ∀ t : {t : ℝ≥0 // 0 < t},
          R ≤ t.val → ‖fun i => X i t.val‖ / (t.val : ℝ) < ε) := by
  -- Transfer the simultaneous tail event through the positive-time restriction.
  have htail : ∀ᵐ X ∂(P : Measure (Fin n → C(ℝ≥0, ℝ))),
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ≥0, ∀ t : {t : ℝ≥0 // 0 < t},
        R ≤ t.val → ‖fun i => X i t.val‖ / (t.val : ℝ) < ε := by
    have ht := brownianChamberEntranceContinuousLaw_sublinear Q hQ
    rw [← hP] at ht
    exact ae_of_ae_map (measurable_brownianChamberEntrancePositiveRestrict n).aemeasurable ht
  have horder := brownianChamberEntranceZeroPath_ordered P Q hQ hP
  have hgood : ∀ᵐ X ∂(P : Measure (Fin n → C(ℝ≥0, ℝ))),
      (∀ i, X i 0 = 0) ∧
      (∀ t : {t : ℝ≥0 // 0 < t}, StrictMono (fun i => X i t.val)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ≥0, ∀ t : {t : ℝ≥0 // 0 < t},
        R ≤ t.val → ‖fun i => X i t.val‖ / (t.val : ℝ) < ε) := by
    filter_upwards [hzero, horder, htail] with X hz ho ht
    exact ⟨hz, ho, ht⟩
  -- A measurable null superset of the complement supplies a Borel domain.
  obtain ⟨B, hBsub, hBm, hBnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  refine ⟨Bᶜ, hBm.compl, ?_, ?_⟩
  · apply ae_iff.mpr
    simpa only [Set.mem_compl_iff, not_not, Set.ofPred_mem_eq] using hBnull
  · intro X hX
    by_contra h
    exact hX (hBsub h)

/-- The inverse DOV bridge clock on the interval before the terminal time. -/
noncomputable def bridgeInverseTime {T : ℝ} :
    C({s : Set.Icc (0 : ℝ) T // (s : ℝ) < T}, ℝ≥0) :=
  ⟨fun s => ⟨(s.val : ℝ) / (T - s.val),
      div_nonneg s.val.property.1 (sub_pos.mpr s.property).le⟩,
    (((continuous_subtypeVal.comp continuous_subtypeVal : Continuous (fun s : {s : Set.Icc (0 : ℝ)
      T // (s : ℝ) < T} => (s.val : ℝ))).div
      (continuous_const.sub (continuous_subtypeVal.comp continuous_subtypeVal))
      (fun s => ne_of_gt (sub_pos.mpr s.property))).nnRealMk _)⟩

/-- Before the terminal time, the inverse clock followed by the forward clock
is the identity, by the DOV §2 time-change formula. -/
theorem bridgeMotionTime_inverseTime {T : ℝ} (hT : 0 < T)
    (s : {s : Set.Icc (0 : ℝ) T // (s : ℝ) < T}) :
    bridgeMotionTime hT (bridgeInverseTime s) = s.val := by
  -- Clear the positive denominator in the two clock formulas.
  apply Subtype.ext
  dsimp [bridgeMotionTime, bridgeInverseTime]
  change T * ((s.val : ℝ) / (T - s.val)) / (1 + (s.val : ℝ) / (T - s.val)) = s.val
  field_simp [ne_of_gt hT, ne_of_gt (sub_pos.mpr s.property)]
  ring

/-- The literal inverse-clock expression is continuous before the terminal
point, using `bridgeInverseTime` and continuity of the motion path (DOV §2). -/
theorem continuous_bridgeInversePath {T : ℝ} (X : C(ℝ≥0, ℝ)) :
    Continuous (fun s : {s : Set.Icc (0 : ℝ) T // (s : ℝ) < T} =>
      (T - s.val) / Real.sqrt T * X (bridgeInverseTime s)) := by
  -- Compose the motion path with the continuous inverse clock and scale.
  exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_subtypeVal)).div_const
    _).mul
    (X.continuous.comp bridgeInverseTime.continuous)

/-- A zero-start entrance law and a measurable full-measure bridge domain exist,
by `existsUnique_brownianChamberEntranceContinuousLaw`,
`exists_brownianChamberEntranceZeroPathLift` and
`exists_brownianChamberEntrance_bridge_domain` (DOV SS:brownian). -/
theorem exists_brownianChamberEntrance_bridge_law_domain (n : ℕ) :
    ∃ (P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)))
      (S : Set (Fin n → C(ℝ≥0, ℝ))),
      (∀ (a q : ℝ≥0) (ha : 0 < a),
        (P : Measure (Fin n → C(ℝ≥0, ℝ))).map
          (brownianChamberEntranceGlobalRestrict a q ha ∘
            brownianChamberEntrancePositiveRestrict) = brownianChamberEntranceWindow n a q) ∧
      MeasurableSet S ∧ (∀ᵐ X ∂(P : Measure (Fin n → C(ℝ≥0, ℝ))), X ∈ S) ∧
      ∀ X ∈ S, (∀ i, X i 0 = 0) ∧
        (∀ t : {t : ℝ≥0 // 0 < t}, StrictMono (fun i => X i t.val)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ R : ℝ≥0, ∀ t : {t : ℝ≥0 // 0 < t},
          R ≤ t.val → ‖fun i => X i t.val‖ / (t.val : ℝ) < ε) := by
  -- Lift the accepted positive-time entrance law to continuous zero-start rows.
  obtain ⟨Q, hQ, _⟩ := existsUnique_brownianChamberEntranceContinuousLaw n
  obtain ⟨P, hP0, hPQ⟩ := exists_brownianChamberEntranceZeroPathLift Q hQ
  -- Retain the literal window laws and choose a measurable full-measure domain.
  obtain ⟨S, hSm, hSae, hS⟩ := exists_brownianChamberEntrance_bridge_domain P Q hQ hPQ hP0
  exact ⟨P, S, fun a q ha => brownianChamberEntranceZeroPathLaw_window P Q hQ hPQ a q ha,
    hSm, hSae, hS⟩

/-- At positive bridge times the inverse-clock path factors through the
sublinear ratio, by the DOV §2 inverse-clock formula. -/
theorem bridgeInversePath_eq_ratio {T : ℝ} (hT : 0 < T)
    (X : C(ℝ≥0, ℝ))
    (s : {s : Set.Icc (0 : ℝ) T // (s : ℝ) < T}) (hs : 0 < (s.val : ℝ)) :
    (T - s.val) / Real.sqrt T * X (bridgeInverseTime s) =
      (s.val : ℝ) / Real.sqrt T *
        (X (bridgeInverseTime s) / (bridgeInverseTime s : ℝ)) := by
  -- The clock and both scaling factors have nonzero denominators.
  have hd : T - (s.val : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr s.property)
  have hr : Real.sqrt T ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hT)
  change (T - (s.val : ℝ)) / Real.sqrt T * X (bridgeInverseTime s) =
    (s.val : ℝ) / Real.sqrt T * (X (bridgeInverseTime s) / ((s.val : ℝ) / (T - s.val)))
  field_simp [hd, hr, ne_of_gt hs]

/-- The inverse clock tends to infinity as bridge time approaches the terminal
point, by the DOV §2 time-change formula. -/
theorem tendsto_bridgeInverseTime_at_terminal {T : ℝ} (hT : 0 < T) :
    Filter.Tendsto (bridgeInverseTime (T := T))
      (Filter.comap (fun s : {s : Set.Icc (0 : ℝ) T // (s : ℝ) < T} => (s.val : ℝ))
        (nhds T)) Filter.atTop := by
  -- Every fixed clock time corresponds to a point strictly before T.
  apply Filter.tendsto_atTop.2
  intro R
  let a : ℝ := T * (R : ℝ) / (1 + (R : ℝ))
  have ha : a < T := by
    dsimp [a]
    rw [div_lt_iff₀ (show (0 : ℝ) < 1 + R by positivity)]
    nlinarith only [hT]
  have he : ∀ᶠ x : ℝ in nhds T, a < x := isOpen_Ioi.mem_nhds ha
  rw [Filter.eventually_comap]
  filter_upwards [he] with x hx s hs
  -- Cross-multiplication compares the inverse clock with R.
  change (R : ℝ) ≤ (s.val : ℝ) / (T - s.val)
  rw [le_div_iff₀ (sub_pos.mpr s.property)]
  have hs' : a < (s.val : ℝ) := by simpa only [← hs] using hx
  dsimp [a] at hs'
  rw [div_lt_iff₀ (show (0 : ℝ) < 1 + R by positivity)] at hs'
  nlinarith only [hs']

/-- The inverse-clock expression tends to zero at the terminal time whenever
the entrance rows satisfy the sublinear bound of
`brownianChamberEntranceContinuousLaw_sublinear` (DOV SS:brownian). -/
theorem tendsto_bridgeInversePath_at_terminal {n : ℕ} {T : ℝ} (hT : 0 < T)
    (X : Fin n → C(ℝ≥0, ℝ))
    (hX : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ≥0, ∀ t : {t : ℝ≥0 // 0 < t},
      R ≤ t.val → ‖fun i => X i t.val‖ / (t.val : ℝ) < ε) (i : Fin n) :
    Filter.Tendsto (fun s : {s : Set.Icc (0 : ℝ) T // (s : ℝ) < T} =>
      (T - s.val) / Real.sqrt T * X i (bridgeInverseTime s))
      (Filter.comap (fun s : {s : Set.Icc (0 : ℝ) T // (s : ℝ) < T} => (s.val : ℝ))
        (nhds T)) (nhds 0) := by
  -- Each scalar row divided by clock time tends to zero by the vector bound.
  have hratio : Filter.Tendsto (fun r : ℝ≥0 => X i r / (r : ℝ)) Filter.atTop (nhds 0) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨R, hR⟩ := hX ε hε
    refine ⟨R + 1, ?_⟩
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity : (0 : ℝ≥0) < R + 1) hr
    have hRr : R ≤ r := (le_add_of_nonneg_right (by positivity : (0 : ℝ≥0) ≤ 1)).trans hr
    have hbound := hR ⟨r, hr0⟩ hRr
    have hle : ‖X i r‖ / (r : ℝ) ≤ ‖fun j => X j r‖ / (r : ℝ) :=
      div_le_div_of_nonneg_right (norm_le_pi_norm (fun j => X j r) i) r.val_nonneg
    rw [dist_zero_right, Real.norm_eq_abs]
    change |X i r / (r : ℝ)| < ε
    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ r from r.val_nonneg)]
    simpa only [Real.norm_eq_abs] using hle.trans_lt hbound
  -- The clock goes to infinity while the prefactor converges to sqrt T.
  have hclock := tendsto_bridgeInverseTime_at_terminal hT
  have hpref : Filter.Tendsto
      (fun s : {s : Set.Icc (0 : ℝ) T // (s : ℝ) < T} => (s.val : ℝ) / Real.sqrt T)
      (Filter.comap (fun s : {s : Set.Icc (0 : ℝ) T // (s : ℝ) < T} => (s.val : ℝ))
        (nhds T)) (nhds (T / Real.sqrt T)) := Filter.tendsto_comap.div_const _
  have hprod := hpref.mul (hratio.comp hclock)
  have he : ∀ᶠ s in Filter.comap
      (fun s : {s : Set.Icc (0 : ℝ) T // (s : ℝ) < T} => (s.val : ℝ)) (nhds T),
      0 < (s.val : ℝ) := by
    rw [Filter.eventually_comap]
    filter_upwards [isOpen_Ioi.mem_nhds hT] with x hx s hs
    have hx' : 0 < x := hx
    simpa only [hs] using hx'
  -- On a neighborhood of T, use the factorization through the ratio.
  apply Filter.Tendsto.congr' ?_ (by simpa only [mul_zero] using hprod)
  filter_upwards [he] with s hs
  exact (bridgeInversePath_eq_ratio hT (X i) s hs).symm

/-- Sublinear entrance rows have continuous inverse-clock bridges with zero
terminal value, using `continuous_bridgeInversePath` and
`tendsto_bridgeInversePath_at_terminal` (DOV SS:brownian). -/
theorem exists_bridgeInversePath {n : ℕ} {T : ℝ} (hT : 0 < T)
    (X : Fin n → C(ℝ≥0, ℝ))
    (hX : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ≥0, ∀ t : {t : ℝ≥0 // 0 < t},
      R ≤ t.val → ‖fun i => X i t.val‖ / (t.val : ℝ) < ε) :
    ∃ Y : Fin n → C(Set.Icc (0 : ℝ) T, ℝ),
      (∀ i, Y i ⟨T, hT.le, le_rfl⟩ = 0) ∧
      ∀ i (s : Set.Icc (0 : ℝ) T) (hs : (s : ℝ) < T),
        Y i s = (T - s) / Real.sqrt T * X i (bridgeInverseTime ⟨s, hs⟩) := by
  classical
  -- Define the inverse expression before T and prescribe zero at T.
  let f (i : Fin n) (s : Set.Icc (0 : ℝ) T) : ℝ :=
    if hs : (s : ℝ) < T then (T - s) / Real.sqrt T * X i (bridgeInverseTime ⟨s, hs⟩) else 0
  have hf (i : Fin n) : Continuous (f i) := by
    have hinterior : ContinuousOn (f i) {s | (s : ℝ) < T} := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have heq : (fun s : {s : Set.Icc (0 : ℝ) T // (s : ℝ) < T} => f i s.val) =
          (fun s => (T - s.val) / Real.sqrt T * X i (bridgeInverseTime s)) := by
        funext s
        exact dite_eq_left s.property
      change Continuous (fun s : {s : Set.Icc (0 : ℝ) T // (s : ℝ) < T} => f i s.val)
      rw [heq]
      exact continuous_bridgeInversePath (X i)
    apply continuous_iff_continuousAt.mpr
    intro s
    by_cases hs : (s : ℝ) < T
    · exact hinterior.continuousAt ((isOpen_Iio.preimage continuous_subtypeVal).mem_nhds hs)
    · -- At T, the sublinear tail gives a common epsilon neighborhood.
      have hsT : (s : ℝ) = T := le_antisymm s.property.2 (le_of_not_gt hs)
      have hfT : f i s = 0 := dite_eq_right hs
      apply Metric.continuousAt_iff.mpr
      intro ε hε
      have hlim := tendsto_bridgeInversePath_at_terminal hT X hX i
      have hev := hlim (Metric.ball_mem_nhds (0 : ℝ) hε)
      change ∀ᶠ s in Filter.comap (fun s : {s : Set.Icc (0 : ℝ) T // (s : ℝ) < T} => (s.val : ℝ))
        (nhds T),
        (T - s.val) / Real.sqrt T * X i (bridgeInverseTime s) ∈ Metric.ball 0 ε at hev
      rw [Filter.eventually_comap] at hev
      obtain ⟨δ, hδ, hδbound⟩ := Metric.mem_nhds_iff.mp hev
      refine ⟨δ, hδ, ?_⟩
      intro u hu
      by_cases huT : (u : ℝ) < T
      · have hdist : dist (u : ℝ) T < δ := by
          simpa only [← hsT, Subtype.dist_eq] using hu
        have hb := hδbound hdist ⟨u, huT⟩ rfl
        simpa only [Metric.mem_ball, f, dite_eq_left huT, hfT] using hb
      · have huEq : u = s := by
          apply Subtype.ext
          exact (le_antisymm u.property.2 (le_of_not_gt huT)).trans hsT.symm
        subst u
        simpa only [dist_self] using hε
  -- The continuous maps retain the literal evaluations and terminal value.
  refine ⟨fun i => ⟨f i, hf i⟩, ?_, ?_⟩
  · intro i
    exact dite_eq_right (lt_irrefl T)
  · intro i s hs
    exact dite_eq_left hs

/-- The continuous inverse-clock extension is measurable on any domain of
sublinear rows, by `exists_bridgeInversePath` and coordinate evaluations
(DOV SS:brownian). -/
theorem exists_measurable_bridgeInversePath {n : ℕ} {T : ℝ} (hT : 0 < T)
    (S : Set (Fin n → C(ℝ≥0, ℝ)))
    (hS : ∀ X ∈ S, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ≥0,
      ∀ t : {t : ℝ≥0 // 0 < t}, R ≤ t.val → ‖fun i => X i t.val‖ / (t.val : ℝ) < ε) :
    ∃ E : S → (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)), Measurable E ∧
      (∀ X i, E X i ⟨T, hT.le, le_rfl⟩ = 0) ∧
      ∀ X i (s : Set.Icc (0 : ℝ) T) (hs : (s : ℝ) < T),
        E X i s = (T - s) / Real.sqrt T * X.val i (bridgeInverseTime ⟨s, hs⟩) := by
  classical
  -- Choose the continuous extensions supplied by the sublinear bound.
  have hext (X : S) := exists_bridgeInversePath hT X.val (hS X.val X.property)
  choose E hEterminal hEeval using hext
  refine ⟨E, ?_, hEterminal, hEeval⟩
  -- Each bridge evaluation is a fixed scalar multiple of a motion evaluation.
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  by_cases hs : (s : ℝ) < T
  · have heq : (fun X : S => E X i s) =
        (fun X : S => (T - s) / Real.sqrt T * X.val i (bridgeInverseTime ⟨s, hs⟩)) := by
      funext X
      exact hEeval X i s hs
    rw [heq]
    exact measurable_const.mul ((ContinuousMap.measurable_eval _).comp
      ((measurable_pi_apply i).comp measurable_subtypeVal))
  · have hsT : s = ⟨T, hT.le, le_rfl⟩ := by
      apply Subtype.ext
      exact le_antisymm s.property.2 (le_of_not_gt hs)
    subst s
    have heq : (fun X : S => E X i ⟨T, hT.le, le_rfl⟩) = (fun _ => 0) :=
      funext (fun X => hEterminal X i)
    rw [heq]
    exact measurable_const

/-- The forward clock recovers a motion path from its continuous inverse-clock
extension, by `bridgeMotionTime_inverseTime` and the DOV §2 formulas. -/
theorem bridgeToMotion_of_inversePath {T : ℝ} (hT : 0 < T)
    (X : C(ℝ≥0, ℝ)) (Y : C(Set.Icc (0 : ℝ) T, ℝ))
    (hY : ∀ (s : Set.Icc (0 : ℝ) T) (hs : (s : ℝ) < T),
      Y s = (T - s) / Real.sqrt T * X (bridgeInverseTime ⟨s, hs⟩)) :
    bridgeToMotion hT Y = X := by
  ext r
  -- The forward clock is strictly before T and its inverse clock is r.
  have hs : (bridgeMotionTime hT r : ℝ) < T := by
    change T * (r : ℝ) / (1 + (r : ℝ)) < T
    rw [div_lt_iff₀ (show (0 : ℝ) < 1 + (r : ℝ) by positivity)]
    nlinarith only [hT]
  have hr : bridgeInverseTime ⟨bridgeMotionTime hT r, hs⟩ = r := by
    apply NNReal.eq
    change (T * (r : ℝ) / (1 + (r : ℝ))) / (T - T * (r : ℝ) / (1 + (r : ℝ))) = r
    have hden : T - T * (r : ℝ) / (1 + (r : ℝ)) ≠ 0 := by
      apply ne_of_gt
      change 0 < T - (bridgeMotionTime hT r : ℝ)
      exact sub_pos.mpr hs
    field_simp [ne_of_gt hT, hden, show (1 + (r : ℝ)) ≠ 0 by positivity]
    ring
  -- The accepted inverse identity has the same positive scale on both sides.
  have hv := bridgeToMotion_inverse hT Y (bridgeMotionTime hT r) hs
  change Y (bridgeMotionTime hT r) =
    (T - (bridgeMotionTime hT r : ℝ)) / Real.sqrt T *
      bridgeToMotion hT Y (bridgeInverseTime ⟨bridgeMotionTime hT r, hs⟩) at hv
  rw [hY _ hs, hr] at hv
  have hc : (T - (bridgeMotionTime hT r : ℝ)) / Real.sqrt T ≠ 0 :=
    ne_of_gt (div_pos (sub_pos.mpr hs) (Real.sqrt_pos.2 hT))
  exact (mul_left_cancel₀ hc hv).symm

/-- The continuous inverse-clock construction pushes an actual probability law
back to the zero-start entrance law, by `exists_measurable_bridgeInversePath`
and `bridgeToMotion_of_inversePath` (DOV SS:brownian). -/
theorem exists_brownianCoalescedBridgePathLaw (n : ℕ) {T : ℝ} (hT : 0 < T) :
    ∃ (P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)))
      (B : ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)))
      (S : Set (Fin n → C(ℝ≥0, ℝ)))
      (E : S → (Fin n → C(Set.Icc (0 : ℝ) T, ℝ))),
      (∀ (a q : ℝ≥0) (ha : 0 < a),
        (P : Measure (Fin n → C(ℝ≥0, ℝ))).map
          (brownianChamberEntranceGlobalRestrict a q ha ∘
            brownianChamberEntrancePositiveRestrict) = brownianChamberEntranceWindow n a q) ∧
      MeasurableSet S ∧ (∀ᵐ X ∂(P : Measure _), X ∈ S) ∧ Measurable E ∧
      (∀ X i, E X i ⟨T, hT.le, le_rfl⟩ = 0) ∧
      (∀ X i, E X i ⟨0, le_rfl, hT.le⟩ = 0) ∧
      (∀ X i j, i < j → ∀ s : Set.Icc (0 : ℝ) T,
        0 < (s : ℝ) → (s : ℝ) < T → E X i s < E X j s) ∧
      (∀ X i (s : Set.Icc (0 : ℝ) T) (hs : (s : ℝ) < T),
        E X i s = (T - s) / Real.sqrt T * X.val i (bridgeInverseTime ⟨s, hs⟩)) ∧
      (B : Measure _) = ((P : Measure _).comap (Subtype.val : S → _)).map E ∧
      (B : Measure (Fin n → C(Set.Icc (0 : ℝ) T, ℝ))).map (fun Y i => bridgeToMotion hT (Y i))
        = (P : Measure _) := by
  classical
  -- Choose the entrance law, its Borel full-measure domain, and its extension.
  obtain ⟨P, S, hP, hSm, hSae, hS⟩ := exists_brownianChamberEntrance_bridge_law_domain n
  obtain ⟨E, hEm, hEt, hEe⟩ := exists_measurable_bridgeInversePath hT S
    (fun X hX => (hS X hX).2.2)
  -- Zero start transfers through the inverse clock at zero.
  have hEzero (X : S) (i : Fin n) : E X i ⟨0, le_rfl, hT.le⟩ = 0 := by
    have hz := hEe X i ⟨0, le_rfl, hT.le⟩ hT
    have hc : bridgeInverseTime ⟨⟨0, le_rfl, hT.le⟩, hT⟩ = 0 := by
      apply NNReal.eq
      change (0 : ℝ) / (T - 0) = 0
      exact zero_div _
    rw [hc, (hS X.val X.property).1 i, mul_zero] at hz
    exact hz
  -- Positive-time ordering transfers through the forward clock.
  have hEorder (X : S) : ∀ i j, i < j → ∀ s : Set.Icc (0 : ℝ) T,
      0 < (s : ℝ) → (s : ℝ) < T → E X i s < E X j s := by
    apply (bridgeToMotion_family_order_iff hT (E X)).2
    intro i j hij r hr
    rw [bridgeToMotion_of_inversePath hT (X.val i) (E X i) (hEe X i),
      bridgeToMotion_of_inversePath hT (X.val j) (E X j) (hEe X j)]
    exact (hS X.val X.property).2.1 ⟨r, hr⟩ hij
  let μS := (P : Measure (Fin n → C(ℝ≥0, ℝ))).comap (Subtype.val : S → _)
  have hSprob : IsProbabilityMeasure μS :=
    (MeasurableEmbedding.subtypeVal hSm).isProbabilityMeasure_comap
      (by simpa only [Subtype.range_coe] using hSae)
  let B : ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)) :=
    ⟨μS.map E, (Measure.isProbabilityMeasure_map_iff hEm.aemeasurable).2 hSprob⟩
  refine ⟨P, B, S, E, hP, hSm, hSae, hEm, hEt, hEzero, hEorder, hEe, rfl, ?_⟩
  -- The forward transform composed with E is the subtype inclusion.
  have hm : Measurable (fun Y : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) =>
      fun i => bridgeToMotion hT (Y i)) :=
    Measurable.of_eval fun i => (continuous_bridgeToMotion hT).measurable.comp (measurable_pi_apply
      i)
  change (μS.map E).map _ = _
  rw [Measure.map_map hm hEm]
  have heq : (fun Y : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) =>
      fun i => bridgeToMotion hT (Y i)) ∘ E = (Subtype.val : S → _) := by
    funext X i
    exact bridgeToMotion_of_inversePath hT (X.val i) (E X i) (hEe X i)
  rw [heq]
  exact (map_comap_subtypeVal hSm _).trans (Measure.restrict_eq_self_of_ae_mem hSae)

/-- Interior finite evaluations of the constructed bridge law are the literal
inverse-clock evaluations of the entrance paths, by
`exists_brownianCoalescedBridgePathLaw` (DOV SS:brownian). -/
theorem brownianCoalescedBridgePathLaw_fin_eval {n m : ℕ} {T : ℝ}
    (P : Measure (Fin n → C(ℝ≥0, ℝ)))
    (B : Measure (Fin n → C(Set.Icc (0 : ℝ) T, ℝ)))
    (S : Set (Fin n → C(ℝ≥0, ℝ)))
    (E : S → (Fin n → C(Set.Icc (0 : ℝ) T, ℝ))) (hEm : Measurable E)
    (hE : ∀ X i (s : Set.Icc (0 : ℝ) T) (hs : (s : ℝ) < T),
      E X i s = (T - s) / Real.sqrt T * X.val i (bridgeInverseTime ⟨s, hs⟩))
    (hB : B = (P.comap (Subtype.val : S → _)).map E)
    (t : Fin m → Set.Icc (0 : ℝ) T) (ht : ∀ k, (t k : ℝ) < T) :
    B.map (fun Y k i => Y i (t k)) =
      (P.comap (Subtype.val : S → _)).map
        (fun X k i => (T - t k) / Real.sqrt T * X.val i (bridgeInverseTime ⟨t k, ht k⟩)) := by
  -- Compose the measurable finite-evaluation map with the path construction.
  have hm : Measurable (fun Y : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) =>
      fun k : Fin m => fun i => Y i (t k)) := by
    exact Measurable.of_eval fun k => Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval (t k)).comp (measurable_pi_apply i)
  rw [hB, Measure.map_map hm hEm]
  congr 1
  funext X k i
  exact hE X i (t k) (ht k)

end PathLaws

end
