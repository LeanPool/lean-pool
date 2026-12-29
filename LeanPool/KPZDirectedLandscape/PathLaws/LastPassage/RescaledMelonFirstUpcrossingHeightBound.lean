/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHFirstUpcrossingStoppingDomain
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonStoppedGibbsConditional
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHAvoidingBridgeHalfBound

/-! The first-upcrossing bridge in Corwin–Hammond Lemma 5.1, (26). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PathLaws.DL

/-- The clamped clock agrees with the physical time fraction on a legal
stopping interval. Source: Corwin–Hammond Lemma 5.1, (26). -/
theorem firstUpcrossing_clamped_fraction (j l r : ℝ)
    (hl : l ≤ j + 1) (hr : j + 1 ≤ r) (hlr : l < r) :
    max 0 (min 1 ((j + 1 - l) / (r - l))) = (j + 1 - l) / (r - l) := by
  -- The legal interval puts the fraction between zero and one.
  have hd : 0 < r - l := sub_pos.mpr hlr
  have hzero : 0 ≤ (j + 1 - l) / (r - l) := div_nonneg (sub_nonneg.mpr hl) hd.le
  have hone : (j + 1 - l) / (r - l) ≤ 1 := by
    apply (div_le_one hd).2
    linarith
  rw [min_eq_right hone, max_eq_right hzero]

/-- The joint strict-height test is measurable for the clamped time fraction.
Source: Corwin–Hammond Lemma 5.1, (26). -/
theorem measurableSet_firstUpcrossing_joint_height (j a : ℝ) :
    MeasurableSet {p : (ℝ × ℝ) × (Fin 1 → C(Icc (0 : ℝ) 1, ℝ)) |
      a < p.2 0 ⟨max 0 (min 1 ((j + 1 - p.1.1) / (p.1.2 - p.1.1))),
        le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩} := by
  -- The clamped fraction is a measurable unit-interval time, even off the legal domain.
  let t : ((ℝ × ℝ) × (Fin 1 → C(Icc (0 : ℝ) 1, ℝ))) → Icc (0 : ℝ) 1 :=
    fun p => ⟨max 0 (min 1 ((j + 1 - p.1.1) / (p.1.2 - p.1.1))),
      le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have ht : Measurable t := by
    apply Measurable.subtype_mk
    exact measurable_const.max (measurable_const.min
      ((measurable_const.sub (measurable_fst.fst)).div
        ((measurable_fst.snd).sub (measurable_fst.fst))))
  -- Joint evaluation of the sampled path at that time is measurable.
  exact measurableSet_lt measurable_const
    (continuous_eval.measurable.comp (((measurable_pi_apply 0).comp measurable_snd).prodMk ht))

/-- The endpoint-height and strict stopping-time event belongs to the stopped
exterior field. Source: `rescaledMelonStoppingExterior_leftValue_measurable`,
`rescaledMelonStoppingExterior_rightValue_measurable`, and
`rescaledMelonStoppingExterior_left_measurable`, Corwin–Hammond (26). -/
theorem rescaledMelon_firstUpcrossing_goodEvent_measurable {N : ℕ} {A B j x M : ℝ}
    (hA : A < j) (hB : j + 2 < B) :
    let left := fun X : Fin (N + 1) → C(Icc A B, ℝ) =>
      chFirstUpcrossing j x hA.le (by linarith) (X 0)
    let right := fun _ : Fin (N + 1) → C(Icc A B, ℝ) => j + 2
    let guard : ∀ X, A < left X ∧ left X < right X ∧ right X < B :=
      fun X => ⟨(chFirstUpcrossing_strict_guard A B j x 0 hA hB X).1,
        chFirstUpcrossing_lt_right j x hA.le (by linarith) (X 0), hB⟩
    let stop := chFirstUpcrossing_stopping_domain (rescaledMelonTopBlock N 1)
      A B j x 0 hA.le (by linarith)
    MeasurableSet[rescaledMelonStoppingExterior (rescaledMelonTopBlock N 1)
      A B left right stop] {X |
        x ≤ X 0 ⟨left X, (guard X).1.le, ((guard X).2.1.trans (guard X).2.2).le⟩ ∧
        -M ≤ X 0 ⟨right X, ((guard X).1.trans (guard X).2.1).le, (guard X).2.2.le⟩ ∧
        left X < j + 1} := by
  intro left right guard stop
  let m := rescaledMelonStoppingExterior (rescaledMelonTopBlock N 1) A B left right stop
  let : MeasurableSpace (Fin (N + 1) → C(Icc A B, ℝ)) := m
  let i : {i // i ∈ rescaledMelonTopBlock N 1} :=
    ⟨0, by simp [rescaledMelonTopBlock]⟩
  -- Both endpoint values are measurable in the stopped exterior field.
  have hl := rescaledMelonStoppingExterior_leftValue_measurable _ A B left right guard stop i
  have hr := rescaledMelonStoppingExterior_rightValue_measurable _ A B left right guard stop i
  have ht := rescaledMelonStoppingExterior_left_measurable (rescaledMelonTopBlock N 1)
    A B left right (fun X => ⟨(guard X).1, (guard X).2.2⟩) stop
  -- Intersect the two height events with the strict stopping-time event.
  exact (measurableSet_le measurable_const hl).inter
    ((measurableSet_le measurable_const hr).inter (measurableSet_lt ht measurable_const))

/-- The exact joint fiber-to-integral identity at the first upcrossing, by
`rescaledMelon_stopping_gibbs_joint_law` and `chFirstUpcrossing_stopping_domain`.
Source: Corwin–Hammond Lemma 5.1, (26). -/
theorem rescaledMelon_firstUpcrossing_joint_integral {N : ℕ} {A B j x : ℝ}
    (hA : A < j) (hB : j + 2 < B)
    (hclock : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ A) :
    let hk : 1 ≤ N + 1 := by omega
    let left := fun X : Fin (N + 1) → C(Icc A B, ℝ) =>
      chFirstUpcrossing j x hA.le (by linarith) (X 0)
    let right := fun _ : Fin (N + 1) → C(Icc A B, ℝ) => j + 2
    let guard : ∀ X, A < left X ∧ left X < right X ∧ right X < B :=
      fun X => ⟨(chFirstUpcrossing_strict_guard A B j x 0 hA hB X).1,
        chFirstUpcrossing_lt_right j x hA.le (by linarith) (X 0), hB⟩
    let stop := chFirstUpcrossing_stopping_domain (rescaledMelonTopBlock N 1)
      A B j x 0 hA.le (by linarith)
    let P : Measure (Fin (N + 1) → C(Icc A B, ℝ)) :=
      (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).toMeasure.map
        (rescaledMelonNormalizedWindow A B)
    let m := rescaledMelonStoppingExterior (rescaledMelonTopBlock N 1) A B left right stop
    let times := fun X => (left X, right X)
    let Y := fun X i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val)
      ⟨(left X, right X), (guard X).1.le, (guard X).2.1.le, (guard X).2.2.le⟩
    ∃ κ : @Kernel (Fin (N + 1) → C(Icc A B, ℝ))
        (Fin 1 → C(Icc (0 : ℝ) 1, ℝ)) m inferInstance,
      (∀ X, κ X = rescaledMelonTopBlockBridgeLaw hk X
        ⟨(left X, right X), (guard X).1.le, (guard X).2.1, (guard X).2.2.le⟩) ∧
      ∀ (E : Set (Fin (N + 1) → C(Icc A B, ℝ))), MeasurableSet[m] E →
        ∀ (F : ((ℝ × ℝ) × (Fin 1 → C(Icc (0 : ℝ) 1, ℝ))) → ℝ), Measurable F →
          ∀ C : ℝ, (∀ z, ‖F z‖ ≤ C) →
          (∀ X, Integrable (fun z => F (times X, z)) (κ X)) ∧
          IntegrableOn (fun X => F (times X, Y X)) E P ∧
          IntegrableOn (fun X => ∫ z, F (times X, z) ∂κ X) E P ∧
          (∫ X in E, F (times X, Y X) ∂P) =
            ∫ X in E, (∫ z, F (times X, z) ∂κ X) ∂P := by
  classical
  intro hk left right guard stop P m times Y
  -- Apply the joint law to the actual first-upcrossing stopping interval.
  obtain ⟨κ, _, _, _, hκ, _, hjoint⟩ :=
    rescaledMelon_stopping_gibbs_joint_law hk (by omega) hclock left right guard stop
  exact ⟨κ, hκ, fun E hE F hF C hC => (hjoint E hE).2 F hF C hC⟩

/-- On a good stopped fiber, the resampled top row exceeds the half-height
with probability at least one half. Source: Corwin–Hammond Lemma 5.1, (26),
`brownian_avoiding_bridge_half_bound`. -/
theorem rescaledMelon_firstUpcrossing_good_fiber {N : ℕ} {A B j x M : ℝ}
    (hN : 0 < N) (hA : A < j) (hB : j + 2 < B) (hxy : -M ≤ x)
    (X : Fin (N + 1) → C(Icc A B, ℝ))
    (hord : ∀ y, StrictMono (fun i : Fin (N + 1) => X i.rev y)) :
    let l := chFirstUpcrossing j x hA.le (by linarith) (X 0)
    let r := j + 2
    let hlr : l < r := chFirstUpcrossing_lt_right j x hA.le (by linarith) (X 0)
    let hlA : A ≤ l := hA.le.trans (chFirstUpcrossing_mem_Icc j x hA.le (by linarith) (X 0)).1
    let hrB : r ≤ B := hB.le
    let p := (⟨(l, r), hlA, hlr, hrB⟩ :
      {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ B})
    x ≤ X 0 ⟨l, hlA, (hlr.trans_le hrB).le⟩ →
    -M ≤ X 0 ⟨r, hlA.trans hlr.le, hrB⟩ → l < j + 1 →
    (1 / 2 : ℝ≥0∞) ≤ rescaledMelonTopBlockBridgeLaw (by omega : 1 ≤ N + 1) X p
      {Z | (x - M) / 2 < Z 0 ⟨max 0 (min 1 ((j + 1 - l) / (r - l))),
        le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩} := by
  classical
  intro l r hlr hlA hrB p hx hy hlt
  -- The first hit χ is the left endpoint. Since j ≤ χ < j+1, the observation
  -- j+1 is interior to [χ,j+2] and at or before its midpoint.
  have hT : 0 < r - l := sub_pos.mpr hlr
  have hq : 0 < j + 1 - l := sub_pos.mpr hlt
  have hqT : j + 1 - l < r - l := by dsimp [r]; linarith
  have hhalf : 2 * (j + 1 - l) ≤ r - l := by
    have h := (chFirstUpcrossing_mem_Icc j x hA.le (by linarith) (X 0)).1
    dsimp [l, r] at *
    linarith
  let hk : 1 ≤ N + 1 := by omega
  let hp : 1 < N + 1 := by omega
  let pp := (⟨(l, r), hlA, hlr.le, hrB⟩ :
    {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B})
  -- Clamp physical time to obtain a continuous representative of the lower wall.
  let wall := rescaledMelonAffineReadout (X (rescaledMelonLowerRow hp).val) pp
  let top := rescaledMelonAffineReadout (X (rescaledMelonTopRow hk 0).val) pp
  let g : ℝ → ℝ := fun s => wall ⟨max 0 (min 1 (s / (r - l))),
    le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hg : ContinuousOn g (Icc 0 (r - l)) := by
    apply Continuous.continuousOn
    apply wall.continuous.comp
    apply Continuous.subtype_mk
    fun_prop
  have hw (u : Icc (0 : ℝ) 1) :
      BrownianBridgeGibbs.bridgeTimeChange hT (⟨fun t => g t.val, hg.domRestrict⟩ :
        C(Icc (0 : ℝ) (r - l), ℝ)) u = wall u := by
    change wall _ = wall u
    congr 1
    apply Subtype.ext
    simp only [BrownianBridgeGibbs.bridgeUnitTime, ContinuousMap.coe_mk, zero_add,
      sub_zero]
    rw [mul_div_cancel_left₀ _ (ne_of_gt hT), min_eq_right u.property.2, max_eq_right u.property.1]
  have htop0 : top ⟨0, by norm_num⟩ = X 0 ⟨l, hlA, (hlr.trans_le hrB).le⟩ := by
    simp [top, pp, rescaledMelonAffineReadout, rescaledMelonTopRow]
  have htop1 : top ⟨1, by norm_num⟩ = X 0 ⟨r, hlA.trans hlr.le, hrB⟩ := by
    simp [top, pp, rescaledMelonAffineReadout, rescaledMelonTopRow]
  -- Simultaneous strict ordering gives clearance over the entire readout.
  have hwall (u : Icc (0 : ℝ) 1) : wall u < top u := by
    have h := rescaledMelonAffineReadout_ordered X hord pp u
    have h' := h (show (⟨N - 1, by omega⟩ : Fin (N + 1)) < ⟨N, by omega⟩ by simp; omega)
    have hn : N - (N - 1) = 1 := by omega
    simpa [wall, top, rescaledMelonLowerRow, rescaledMelonTopRow, Fin.rev, hn] using h'
  have hg0 : g 0 < top ⟨0, by norm_num⟩ := by
    simpa [g] using hwall ⟨0, by norm_num⟩
  have hgT : g (r - l) < top ⟨1, by norm_num⟩ := by
    simpa [g, ne_of_gt hT] using hwall ⟨1, by norm_num⟩
  -- Apply the deterministic avoiding-bridge bound to the actual lower wall.
  have h := brownian_avoiding_bridge_half_bound (r - l) (j + 1 - l) x M
    (top ⟨0, by norm_num⟩) (top ⟨1, by norm_num⟩) hT hq hqT hhalf hxy
    (htop0 ▸ hx) (htop1 ▸ hy) g hg hg0 hgT
  have hf := firstUpcrossing_clamped_fraction j l r hlt.le (by dsimp [r]; linarith) hlr
  unfold rescaledMelonTopBlockBridgeLaw
  unfold ProbabilityTheory.cond at h
  simp only [dite_eq_left hp]
  convert h using 1; simp only [hw, hf, pp, top, p, wall, Fin.eq_zero]
  rfl
/-- A strict maximum exceedance occurs before the cap, so the first hit is
strictly before it. Source: Corwin–Hammond Lemma 5.1, (26), and
`chFirstUpcrossing_le_iff`. -/
theorem firstUpcrossing_lt_cap_of_strict_max {A B j x : ℝ}
    (hA : A ≤ j) (hB : j + 1 ≤ B) (f : C(Icc A B, ℝ))
    (hmax : x < sSup (f '' {t : Icc A B | t.val ∈ Icc j (j + 1)})) :
    chFirstUpcrossing j x hA hB f < j + 1 := by
  let K : Set (Icc A B) := {t | t.val ∈ Icc j (j + 1)}
  have hc : IsCompact K := isCompact_univ.of_isClosed_subset
    (isClosed_Icc.preimage continuous_subtypeVal) (subset_univ _)
  have hn : K.Nonempty := ⟨⟨j, hA, by linarith⟩, by simp [K]⟩
  -- Compactness gives an actual strict exceedance.
  obtain ⟨t, ht, hval, _⟩ := hc.exists_sSup_image_eq_and_ge hn f.continuous.continuousOn
  have hxt : x < f t := by
    change x < sSup (f '' K) at hmax
    rwa [hval] at hmax
  let g : ℝ → ℝ := fun u => f (Set.projIcc A B (hA.trans (by linarith)) u)
  have hg : Continuous g := f.continuous.comp continuous_projIcc
  have htAB : t.val ∈ Icc A B := t.property
  have hgt : x < g t.val := by simpa [g, Set.projIcc_of_mem _ htAB] using hxt
  -- The half-open search interval is dense in the closed interval.
  have hclosure : t.val ∈ closure (Ico j (j + 1)) := by
    rw [closure_Ico (by linarith : j ≠ j + 1)]
    exact ht
  have hopen : IsOpen {u : ℝ | x < g u} := isOpen_lt continuous_const hg
  obtain ⟨u, hux, hu⟩ := (mem_closure_iff.mp hclosure) _ hopen hgt
  have huAB : u ∈ Icc A B := ⟨hA.trans hu.1, hu.2.le.trans hB⟩
  have hfu : x ≤ f ⟨u, huAB⟩ := by
    have : x < g u := hux
    simpa [g, Set.projIcc_of_mem _ huAB] using this.le
  -- Leastness of the first hit bounds it by this earlier witness.
  exact lt_of_le_of_lt ((chFirstUpcrossing_le_iff j x u hA hB f hu.2).2
    ⟨⟨u, huAB⟩, ⟨hu.1, le_rfl⟩, hfu⟩) hu.2

/-- A strict maximum exceedance gives both parts of the first-hit event.
Source: Corwin–Hammond Lemma 5.1, (26), and
`chFirstUpcrossing_hit_iff`. -/
theorem firstUpcrossing_hit_and_lt_cap_of_strict_max {A B j x : ℝ}
    (hA : A ≤ j) (hB : j + 1 ≤ B) (f : C(Icc A B, ℝ))
    (hmax : x < sSup (f '' {t : Icc A B | t.val ∈ Icc j (j + 1)})) :
    x ≤ f ⟨chFirstUpcrossing j x hA hB f,
      hA.trans (chFirstUpcrossing_mem_Icc j x hA hB f).1,
      (chFirstUpcrossing_mem_Icc j x hA hB f).2.trans hB⟩ ∧
    chFirstUpcrossing j x hA hB f < j + 1 := by
  -- The maximum comparison supplies a genuine hit and hence its endpoint value.
  have hhit := (chUpcrossingHitSet_nonempty_iff_max j x hA hB f).2 hmax.le
  exact ⟨(chFirstUpcrossing_hit_iff j x hA hB f).2 hhit,
    firstUpcrossing_lt_cap_of_strict_max hA hB f hmax⟩

/-- Integrating the stopped bridge estimate bounds the good exterior event by
twice the mass of the observed height event. Source: Corwin–Hammond Lemma 5.1, (26),
and `rescaledMelon_firstUpcrossing_joint_integral`. -/
theorem rescaledMelon_firstUpcrossing_goodEvent_height_bound {N : ℕ} {A B j x M : ℝ}
    (hN : 0 < N) (hA : A < j) (hB : j + 2 < B) (hxy : -M ≤ x)
    (hclock : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ A) :
    let P : Measure (Fin (N + 1) → C(Icc A B, ℝ)) :=
      (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).toMeasure.map
        (rescaledMelonNormalizedWindow A B)
    let left := fun X : Fin (N + 1) → C(Icc A B, ℝ) =>
      chFirstUpcrossing j x hA.le (by linarith) (X 0)
    let E := {X | x ≤ X 0 ⟨left X,
      hA.le.trans (chFirstUpcrossing_mem_Icc j x hA.le (by linarith) (X 0)).1,
      (chFirstUpcrossing_mem_Icc j x hA.le (by linarith) (X 0)).2.trans (by linarith)⟩ ∧
      -M ≤ X 0 ⟨j + 2, by linarith, hB.le⟩ ∧ left X < j + 1}
    let H := {X : Fin (N + 1) → C(Icc A B, ℝ) |
      (x - M) / 2 < X 0 ⟨j + 1, by linarith, by linarith⟩}
    (1 / 2 : ℝ) * P.real E ≤ P.real H := by
  classical
  intro P left E H
  let right := fun _ : Fin (N + 1) → C(Icc A B, ℝ) => j + 2
  let guard : ∀ X, A < left X ∧ left X < right X ∧ right X < B :=
    fun X => ⟨(chFirstUpcrossing_strict_guard A B j x 0 hA hB X).1,
      chFirstUpcrossing_lt_right j x hA.le (by linarith) (X 0), hB⟩
  let stop := chFirstUpcrossing_stopping_domain (rescaledMelonTopBlock N 1)
    A B j x 0 hA.le (by linarith)
  let hk : 1 ≤ N + 1 := by omega
  let times := fun X => (left X, right X)
  let Y := fun X i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk i).val)
    ⟨(left X, right X), (guard X).1.le, (guard X).2.1.le, (guard X).2.2.le⟩
  let S := {p : (ℝ × ℝ) × (Fin 1 → C(Icc (0 : ℝ) 1, ℝ)) |
    (x - M) / 2 < p.2 0 ⟨max 0 (min 1 ((j + 1 - p.1.1) / (p.1.2 - p.1.1))),
      le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩}
  let F : ((ℝ × ℝ) × (Fin 1 → C(Icc (0 : ℝ) 1, ℝ))) → ℝ := S.indicator 1
  -- Use the stopped joint identity with the unit indicator of the height test.
  have hE : MeasurableSet[rescaledMelonStoppingExterior (rescaledMelonTopBlock N 1)
      A B left right stop] E :=
    rescaledMelon_firstUpcrossing_goodEvent_measurable hA hB
  have hEambient : MeasurableSet E :=
    rescaledMelonStoppingExterior_le _ A B left right guard stop E hE
  have hS : MeasurableSet S := measurableSet_firstUpcrossing_joint_height j _
  have hF : Measurable F := measurable_const.indicator hS
  have hFbound (z : (ℝ × ℝ) × (Fin 1 → C(Icc (0 : ℝ) 1, ℝ))) : ‖F z‖ ≤ 1 := by
    by_cases hz : z ∈ S
    · simp [F, indicator_of_mem hz]
    · simp [F, indicator_of_notMem hz]
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (measurable_rescaledMelonNormalizedWindow A B).aemeasurable).2
      (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).prop
  obtain ⟨κ, hκ, hjoint⟩ := rescaledMelon_firstUpcrossing_joint_integral hA hB hclock
  obtain ⟨_, _, hinner, hidentity⟩ := hjoint E hE F hF 1 hFbound
  -- On the restricted measure, almost every fiber is good and strictly ordered.
  have hord : ∀ᵐ X ∂P, ∀ y : Icc A B, StrictMono (fun i : Fin (N + 1) => X i.rev y) :=
    rescaledMelonNormalizedWindow_ordered ⟨N + 1, by omega⟩ hclock
  have hlower : ∀ᵐ X ∂P.restrict E, (1 / 2 : ℝ) ≤ ∫ z, F (times X, z) ∂κ X := by
    filter_upwards [ae_restrict_mem hEambient, ae_restrict_of_ae hord] with X hXE hX
    let SX := {Z | (times X, Z) ∈ S}
    have hSX : MeasurableSet SX := hS.preimage (measurable_const.prodMk measurable_id)
    have htest : (fun z => F (times X, z)) = SX.indicator 1 := rfl
    have hhalf : (1 / 2 : ℝ≥0∞) ≤ κ X SX := by
      rw [hκ]
      exact rescaledMelon_firstUpcrossing_good_fiber hN hA hB hxy X hX
        hXE.1 hXE.2.1 hXE.2.2
    let : IsProbabilityMeasure (κ X) := by
      rw [hκ]
      exact rescaledMelonTopBlockBridgeLaw_isProbability_of_ordered hk (by omega) X hX _
    rw [htest, integral_indicator_one hSX]
    have hreal := ENNReal.toReal_mono (measure_ne_top (κ X) SX) hhalf
    simpa only [measureReal_def, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat] using hreal
  -- Integrate the constant lower bound and substitute the observed integral.
  have hint := integral_mono_ae (integrable_const (1 / 2 : ℝ)) hinner hlower
  rw [setIntegral_const, smul_eq_mul, mul_comm, ← hidentity] at hint
  -- At the observed path the affine readout returns the height at j + 1.
  have hobs (X : Fin (N + 1) → C(Icc A B, ℝ)) (hXE : X ∈ E) :
      (times X, Y X) ∈ S ↔ X ∈ H := by
    have hf := firstUpcrossing_clamped_fraction j (left X) (right X)
      hXE.2.2.le (by dsimp [right]; linarith) (guard X).2.1
    have htime : left X + (right X - left X) *
        max 0 (min 1 ((j + 1 - left X) / (right X - left X))) = j + 1 := by
      rw [hf, mul_div_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt (guard X).2.1))]
      ring
    change (x - M) / 2 < X (rescaledMelonTopRow hk 0).val ⟨_, _⟩ ↔ X ∈ H
    have hrow : (rescaledMelonTopRow hk 0).val = 0 := rfl
    rw [hrow]
    exact Iff.of_eq (congrArg (fun t : Icc A B => (x - M) / 2 < X 0 t)
      (Subtype.ext htime))
  have hH : MeasurableSet H :=
    measurableSet_lt measurable_const (continuous_eval_const _ |>.measurable.comp
      (measurable_pi_apply (0 : Fin (N + 1))))
  -- The observed indicator integrates to the mass of the intersection.
  have hobsIntegral : (∫ X in E, F (times X, Y X) ∂P) = P.real (H ∩ E) := by
    calc
      _ = ∫ X in E, H.indicator (1 : (Fin (N + 1) → C(Icc A B, ℝ)) → ℝ) X ∂P := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hEambient] with X hXE
        by_cases hXH : X ∈ H
        · simp [F, indicator_of_mem hXH, indicator_of_mem ((hobs X hXE).2 hXH)]
        · simp [F, indicator_of_notMem hXH, indicator_of_notMem (mt (hobs X hXE).1 hXH)]
      _ = P.real (H ∩ E) := by
        rw [integral_indicator_one hH, measureReal_def, Measure.restrict_apply hH]
        rfl
  -- The observed intersection is contained in the deterministic-time event.
  exact (hobsIntegral ▸ hint).trans (measureReal_mono inter_subset_left)

/-- For the actual rescaled melon, a strict maximum exceedance on `[j, j+1]`
together with the lower endpoint bound at `j+2` has at most twice the
probability of exceeding the half-height at `j+1`.
Source: Corwin–Hammond Lemma 5.1, (26). -/
theorem rescaledMelon_firstUpcrossing_height_bound {N : ℕ} {A B j x M : ℝ}
    (hN : 0 < N) (hA : A < j) (hB : j + 2 < B) (hxy : -M ≤ x)
    (hclock : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ A) :
    let P : Measure (Fin (N + 1) → C(Icc A B, ℝ)) :=
      (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).toMeasure.map
        (rescaledMelonNormalizedWindow A B)
    (1 / 2 : ℝ) * P.real {X |
      x < sSup (X 0 '' {t : Icc A B | t.val ∈ Icc j (j + 1)}) ∧
      -M ≤ X 0 ⟨j + 2, by linarith, hB.le⟩} ≤
      P.real {X | (x - M) / 2 < X 0 ⟨j + 1, by linarith, by linarith⟩} := by
  intro P
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (measurable_rescaledMelonNormalizedWindow A B).aemeasurable).2
      (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).prop
  have hgood := rescaledMelon_firstUpcrossing_goodEvent_height_bound hN hA hB hxy hclock
  dsimp only at hgood
  -- A strict maximum supplies an earlier hit, while the right endpoint test
  -- supplies the exterior lower bound at the deterministic end of the bridge.
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by norm_num)) hgood
  rintro X ⟨hmax, hend⟩
  obtain ⟨hhit, hcap⟩ := firstUpcrossing_hit_and_lt_cap_of_strict_max
    hA.le (by linarith) (X 0) hmax
  exact ⟨hhit, hend, hcap⟩

end PathLaws.DL
