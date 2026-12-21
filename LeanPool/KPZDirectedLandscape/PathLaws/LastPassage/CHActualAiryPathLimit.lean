/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStoppedMelonCentralEstimates
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMelonUniformHeight
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMelonPathTightness
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHCompactGapStrictOrder

/-! # CH actual airy path limit -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace PathLaws.DL
open BrownianBridgeGibbs

/-- The inward unit shifts of the guarded support points lie in the endpoint
windows required by `rescaledMelon_compact_modulus_of_stopped_good_event`.
This is the deterministic window geometry used in Corwin–Hammond §5.2. -/
theorem chGuardedSupport_shifted_windows {N k : ℕ} {T U V : ℝ}
    (hT : 0 < T) (hk : k < N + 1) (hU : U ≤ -(T + 2))
    (hV : T + 2 ≤ V) (M : ℝ) (X : Fin (N + 1) → C(Icc U V, ℝ)) :
    chGuardedSupportLeft hT hk hU hV M X + 1 ∈ Icc (-T - 2) (-T) ∧
      chGuardedSupportRight hT hk hU hV M X - 1 ∈ Icc T (T + 2) := by
  have hl := (leftSupport (show -(T + 2) ≤ T + 2 by linarith)
    (chSupportLowerPath hk hU hV X) (4 * M)).property
  have hr := (rightSupport (show -(T + 2) ≤ T + 2 by linarith)
    (chSupportLowerPath hk hU hV X) (4 * M)).property
  dsimp [chGuardedSupportLeft, chGuardedSupportRight]
  have hll := le_min hl.1 (show -(T + 2) ≤ -(T + 2) + 1 / 2 by linarith)
  have hli := min_le_right (↑(leftSupport (show -(T + 2) ≤ T + 2 by linarith)
    (chSupportLowerPath hk hU hV X) (4 * M)) : ℝ) (-(T + 2) + 1 / 2)
  have hrr := max_le hr.2 (show T + 2 - 1 / 2 ≤ T + 2 by linarith)
  have hri := le_max_right (↑(rightSupport (show -(T + 2) ≤ T + 2 by linarith)
    (chSupportLowerPath hk hU hV X) (4 * M)) : ℝ) (T + 2 - 1 / 2)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Uniform physical compact modulus for the path tightness in Corwin–Hammond
Proposition 3.6. The fixed-budget Section 5.2 estimate chooses the support
parameter and inward cuts after the error budget, using its half-unit
insets and the approved separation for Proposition 5.6. The resulting
modulus scale works uniformly at all sufficiently large melon sizes.
Proposition 3.5 places the stopping domain before the error budget. That
witness-order obligation is separate from this modulus estimate. -/
theorem rescaledMelon_physical_compact_modulus (n : ℕ) (T ρ ε : ℝ)
    (hT : 0 < T) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ m : ℕ in atTop,
      ∃ hk : n + 1 < (m + 1) + 1,
        (rescaledBrownianMelonLaw ⟨(m + 1) + 1, by omega⟩).toMeasure
          {f | ∃ i : Fin (n + 1), ∃ s t : Icc (-T) T,
            dist s t ≤ d ∧ ρ < dist (f (rescaledMelonTopRow hk.le i).1 s.1)
              (f (rescaledMelonTopRow hk.le i).1 t.1)} ≤ ENNReal.ofReal ε := by
  classical
  -- After fixing the error budget, choose the support and low-acceptance
  -- parameters for the inward cuts, then the height cutoff before the size.
  obtain ⟨L, hL, M, hM, δ, hδ, hcentral⟩ :=
    rescaledMelon_stopped_inner_acceptance_low_tail n T (ε / 3) hT (by positivity)
  let U : ℝ := -(L : ℝ) - 1
  let V : ℝ := (L : ℝ) + 3
  have hU : U < -(T + 2) := by dsimp [U]; linarith
  have hV : T + 2 < V := by dsimp [V]; linarith
  obtain ⟨B, hB, hheight⟩ := rescaledMelon_normalized_uniform_height
    (n + 1) (by omega) hT hU.le hV.le (ε / 3) (by positivity)
  obtain ⟨d, hd, hmod⟩ := rescaledMelon_compact_modulus_of_stopped_good_event
    (n + 1) (by omega) T B ρ δ (ε / 3) hT hB.le hρ hδ (by positivity)
  refine ⟨d, hd, ?_⟩
  filter_upwards [hcentral, (tendsto_add_atTop_nat 1).eventually
    (rescaledMelonTime_eventually_pos_at U)] with m hc hclock
  obtain ⟨hk, hlowmeas, hlow⟩ := hc
  refine ⟨hk, ?_⟩
  let Ω := Fin (m + 2) → C(Icc U V, ℝ)
  let P : Measure Ω := (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).toMeasure.map
    (rescaledMelonNormalizedWindow U V)
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (measurable_rescaledMelonNormalizedWindow U V).aemeasurable).2
      (rescaledBrownianMelonLaw ⟨m + 2, by omega⟩).prop
  let left : Ω → ℝ := fun X => chGuardedSupportLeft hT hk hU.le hV.le M X + 1
  let right : Ω → ℝ := fun X => chGuardedSupportRight hT hk hU.le hV.le M X - 1
  let hg := fun X => (chGuardedSupport_guards hT hk hU hV M X).2
  let stop := fun l r (_ : U < l) (_ : l < r) (_ : r < V) =>
    chGuardedSupport_stopping_domain hT hk hU.le hV.le M 1 l r
  let q := fun X : Ω => (⟨(left X, right X), (hg X).1.le, (hg X).2.1.le, (hg X).2.2.le⟩ : {z : ℝ × ℝ
    // U ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ V})
  let Y := fun X i => rescaledMelonAffineReadout (X (rescaledMelonTopRow hk.le i).1) (q X)
  let x := fun X i => Y X i ⟨0, by norm_num⟩
  let y := fun X i => Y X i ⟨1, by norm_num⟩
  let w := fun X => rescaledMelonAffineReadout (X (rescaledMelonLowerRow hk).1) (q X)
  let F := fun X => Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
    (⟨right X - left X, sub_pos.mpr (hg X).2.1⟩, (x X i, y X i))
  let G : Set Ω := {X | (∀ i, |x X i| ≤ B) ∧ (∀ i, |y X i| ≤ B) ∧
    ENNReal.ofReal δ ≤ F X {z | (∀ i u, w X u < z i u) ∧ ∀ u, StrictMono (fun i => z i u)}}
  let H : Set Ω := {X | ∀ i : Fin (m + 2), i.val < n + 1 → ∀ t : Icc U V,
    t.val ∈ Icc (-(T + 2)) (T + 2) → -B ≤ X i t ∧ X i t ≤ B}
  let low := chGuardedInnerLowAcceptance hT hk hU hV M δ
  -- The simultaneous compact height event is closed.
  have hH : MeasurableSet H := by
    apply IsClosed.measurableSet
    simp only [H, Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun t =>
      isClosed_iInter fun _ => ?_
    have hcont : Continuous (fun X : Ω => X i t) :=
      (continuous_eval_const t).comp (continuous_apply i)
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  have hHp : 1 - ε / 3 ≤ P.real H := hheight m (by omega)
  have hHbad : P.real Hᶜ ≤ ε / 3 := by
    have hsum := measureReal_add_measureReal_compl (μ := P) hH
    have huniv : P.real univ = 1 := by simp [Measure.real]
    rw [huniv] at hsum
    linarith
  -- Both shifted pin vectors are controlled by the same height event.
  have hcover : Gᶜ ⊆ Hᶜ ∪ low := by
    intro X hX
    by_contra hn
    have hheightX : X ∈ H := by simpa using (not_or.mp hn).1
    have hnotlow : X ∉ low := (not_or.mp hn).2
    have hpin : (∀ i, |x X i| ≤ B) ∧ ∀ i, |y X i| ≤ B := by
      constructor <;> intro i
      all_goals
        have hw := chGuardedSupport_shifted_windows hT hk hU.le hV.le M X
        have hrank : (rescaledMelonTopRow hk.le i).1.val < n + 1 := i.rev.isLt
        simp only [x, y, Y, rescaledMelonAffineReadout, ContinuousMap.coe_mk, q,
          mul_zero, add_zero, mul_one, show left X + (right X - left X) = right X by ring]
        apply abs_le.mpr
        apply hheightX _ hrank
        dsimp [left, right]
        constructor <;> linarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2]
    have heq := (ch_guarded_shifted_modulus_bad_exterior hT hk hU hV M B δ).1
    change Gᶜ = _ at heq
    rw [heq] at hX
    rcases hX with (hleft | hright) | hlowX
    · obtain ⟨i, hi⟩ := hleft; exact (not_lt_of_ge (hpin.1 i)) hi
    · obtain ⟨i, hi⟩ := hright; exact (not_lt_of_ge (hpin.2 i)) hi
    · exact hnotlow hlowX
  -- Charge the height complement and low acceptance once each, without independence.
  have hbadreal : P.real Gᶜ ≤ 2 * (ε / 3) := by
    have hm := (measureReal_mono (μ := P) hcover).trans (measureReal_union_le Hᶜ low)
    change P.real low < ε / 3 at hlow
    linarith
  have hbad : P Gᶜ ≤ ENNReal.ofReal (2 * (ε / 3)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P Gᶜ)]
    exact ENNReal.ofReal_le_ofReal hbadreal
  -- Apply the stopped modulus with the deterministic shift and eventual clock guard.
  have h := hmod hk hclock left right hg stop
    (fun X => chGuardedSupport_shifted_windows hT hk hU.le hV.le M X)
    (ENNReal.ofReal (2 * (ε / 3))) hbad
  have he : ENNReal.ofReal (ε / 3) + ENNReal.ofReal (2 * (ε / 3)) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ ε / 3)]
    congr 1; ring_nf
    all_goals positivity
  exact h.trans_eq he


private theorem padded_increment_open (i : ℕ) (T ρ d : ℝ) :
    IsOpen {f : ℕ → C(ℝ, ℝ) | ∃ s t : Icc (-T) T,
      dist s t ≤ d ∧ ρ < dist (f i s.1) (f i t.1)} := by
  classical
  -- The complement is the intersection of the fixed-pair closed bounds.
  apply isClosed_compl_iff.mp
  have heq : {f : ℕ → C(ℝ, ℝ) | ∃ s t : Icc (-T) T,
      dist s t ≤ d ∧ ρ < dist (f i s.1) (f i t.1)}ᶜ =
      ⋂ s : Icc (-T) T, ⋂ t : Icc (-T) T, ⋂ (_ : dist s t ≤ d),
        {f | dist (f i s.1) (f i t.1) ≤ ρ} := by
    ext f
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iInter, not_exists, not_and, not_lt]
  rw [heq]
  exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le (((continuous_eval_const s.1).comp (continuous_apply i)).dist
      ((continuous_eval_const t.1).comp (continuous_apply i))) continuous_const

private theorem padded_modulus_positive
    (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (hQ : ∀ n, (Q n : Measure (ℕ → C(ℝ, ℝ))) =
      (rescaledBrownianMelonLaw (⟨n+1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n+1 then f ⟨i,h⟩ else 0))
    (i : ℕ) (T ρ ε : ℝ) (hT : 0 < T) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      (Q n : Measure (ℕ → C(ℝ, ℝ)))
        {f | ∃ s t : Icc (-T) T,
          dist s t ≤ d ∧ ρ < dist (f i s.1) (f i t.1)} ≤ ENNReal.ofReal ε := by
  classical
  -- Select the physical block of size i+1 and shift its eventual threshold.
  obtain ⟨d, hd, ht⟩ := rescaledMelon_physical_compact_modulus i T ρ ε hT hρ hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp ht
  refine ⟨d, hd, eventually_atTop.mpr ⟨M + 1, ?_⟩⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨hk, hbound⟩ := hM m (by omega)
  rw [hQ (m + 1)]
  rw [Measure.map_apply _ (padded_increment_open i T ρ d).measurableSet]
  swap
  · apply Measurable.of_eval
    intro j
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  -- The padded row i is the physical row read at index zero of the reversed block.
  apply (measure_mono ?_).trans hbound
  rintro f ⟨s, t, hst, hbad⟩
  have hi : i < (m + 1) + 1 := by omega
  refine ⟨0, s, t, hst, ?_⟩
  simpa [rescaledMelonTopRow, Fin.rev, hi] using hbad

/-- Tightness of the actual padded melon path laws, from the physical compact
modulus `rescaledMelon_physical_compact_modulus` and the conditional criterion
`rescaledMelon_padded_path_tightness` (Corwin–Hammond Proposition 3.6). -/
theorem rescaledMelon_actual_padded_path_tightness
    (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (hQ : ∀ n, (Q n : Measure (ℕ → C(ℝ, ℝ))) =
      (rescaledBrownianMelonLaw (⟨n+1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n+1 then f ⟨i,h⟩ else 0)) :
    IsTightMeasureSet (range fun n => (Q n : Measure (ℕ → C(ℝ, ℝ)))) := by
  apply rescaledMelon_padded_path_tightness Q hQ
  intro i m ρ ε hρ hε
  by_cases hm : m = 0
  · subst m
    -- Embed the singleton window into the positive unit window.
    obtain ⟨d, hd, ht⟩ := padded_modulus_positive Q hQ i 1 ρ ε zero_lt_one hρ hε
    refine ⟨d, hd, ?_⟩
    filter_upwards [ht] with n hn
    apply (measure_mono ?_).trans hn
    rintro f ⟨s, t, hst, hbad⟩
    have hs : s.1 ∈ Icc (-(1 : ℝ)) 1 := by have hh := s.2; simp only [Nat.cast_zero, neg_zero,
      mem_Icc] at hh; constructor <;> linarith
    have ht : t.1 ∈ Icc (-(1 : ℝ)) 1 := by have hh := t.2; simp only [Nat.cast_zero, neg_zero,
      mem_Icc] at hh; constructor <;> linarith
    exact ⟨⟨s.1, hs⟩, ⟨t.1, ht⟩, hst, hbad⟩
  · exact padded_modulus_positive Q hQ i m ρ ε (by exact_mod_cast Nat.pos_of_ne_zero hm) hρ hε

/-- The actual padded laws converge with their rectangular projections, by
`ordered_melon_path_limit_of_tightness` and the physical compact modulus
(Corwin–Hammond Proposition 3.6; DOV `T:airy-line`). -/
theorem rescaledMelon_actual_padded_path_limit
    (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (hQ : ∀ n, (Q n : Measure (ℕ → C(ℝ, ℝ))) =
      (rescaledBrownianMelonLaw (⟨n+1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n+1 then f ⟨i,h⟩ else 0)) :
    ∃ P : ProbabilityMeasure (ℕ → C(ℝ, ℝ)),
      Tendsto Q atTop (𝓝 P) ∧
      ∀ (k r N : ℕ) (y : Fin k → ℝ) (_hy : StrictMono y)
        (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N+1),
        Tendsto (orderedRectangleLaw y rank hN) atTop
          (𝓝 (P.map (fun f (i : Fin (k*r)) =>
            f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
              (y (finProdFinEquiv.symm i).1)))) := by
  -- Apply the finite-grid identification to the now established tight family.
  exact ordered_melon_path_limit_of_tightness Q hQ
    (rescaledMelon_actual_padded_path_tightness Q hQ)

private theorem padded_gap_open (k m : ℕ) (δ : ℝ) :
    IsOpen {f : ℕ → C(ℝ, ℝ) | ∃ i : ℕ, i + 1 < k ∧
      ∃ t : Icc (-(m : ℝ)) (m : ℝ), f i t.1 - f (i + 1) t.1 < δ} := by
  rw [isOpen_iff_mem_nhds]
  rintro f ⟨i, hi, t, ht⟩
  have ho : IsOpen {g : ℕ → C(ℝ, ℝ) | g i t.1 - g (i + 1) t.1 < δ} := isOpen_lt
    (((continuous_eval_const t.1).comp (continuous_apply i)).sub
      ((continuous_eval_const t.1).comp (continuous_apply (i + 1)))) continuous_const
  filter_upwards [ho.mem_nhds ht] with g hg
  exact ⟨i, hi, t, hg⟩

private theorem padded_compact_gap
    (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (hQ : ∀ n, (Q n : Measure (ℕ → C(ℝ, ℝ))) =
      (rescaledBrownianMelonLaw (⟨n+1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n+1 then f ⟨i,h⟩ else 0))
    (k m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      (Q n : Measure (ℕ → C(ℝ, ℝ)))
        {f | ∃ i : ℕ, i + 1 < k ∧ ∃ t : Icc (-(m : ℝ)) (m : ℝ),
          f i t.1 - f (i + 1) t.1 < δ} ≤ ENNReal.ofReal ε := by
  classical
  -- With at most one row there is no adjacent pair.
  by_cases hk : k ≤ 1
  · refine ⟨1, zero_lt_one, Filter.Eventually.of_forall ?_⟩
    intro n
    have he : {f : ℕ → C(ℝ, ℝ) | ∃ i : ℕ, i + 1 < k ∧
        ∃ t : Icc (-(m : ℝ)) (m : ℝ), f i t.1 - f (i + 1) t.1 < 1} = ∅ := by
      ext f; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
      intro i hi; omega
    rw [he, measure_empty]; exact bot_le
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    -- Use a positive normalized window containing the requested compact interval.
    let T : ℝ := (m : ℝ) + 1
    have hT : 0 < T := by dsimp [T]; positivity
    obtain ⟨L, hL, M, hM, δ, hδ, ht⟩ :=
      rescaledMelon_stopped_central_estimates n T ε hT hε
    have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    refine ⟨δ * Real.sqrt 2, mul_pos hδ hsqrt, ?_⟩
    -- Shift the eventual system size by one, as in the modulus transfer.
    obtain ⟨B, hB⟩ := eventually_atTop.mp ht
    refine eventually_atTop.mpr ⟨B + 1, ?_⟩
    intro a ha
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨hsize, hc⟩ := hB b (by omega)
    let U : ℝ := -(L : ℝ) - 1
    let V : ℝ := (L : ℝ) + 3
    have hU : U < -(T + 2) := by dsimp [U]; linarith
    have hV : T + 2 < V := by dsimp [V]; linarith
    let sub : Icc (-T) T ⊆ Icc U V := Icc_subset_Icc (by linarith) (by linarith)
    let core : Set (Fin (b + 2) → C(Icc U V, ℝ)) :=
      (fun X i => (X (rescaledMelonTopRow hsize.le i).1).comp
        ⟨inclusion sub, continuous_inclusion sub⟩) ⁻¹' chStrictSmallGap n δ
    have hcoremeas : MeasurableSet core := hc.2.2.1
    have hcore : ((rescaledBrownianMelonLaw (⟨b + 2, by omega⟩ : ℕ+)).toMeasure.map
      (rescaledMelonNormalizedWindow U V)).real core < ε := hc.2.2.2
    let : IsProbabilityMeasure ((rescaledBrownianMelonLaw (⟨b + 2, by omega⟩ : ℕ+)).toMeasure.map
      (rescaledMelonNormalizedWindow U V)) := (Measure.isProbabilityMeasure_map_iff
        (measurable_rescaledMelonNormalizedWindow U V).aemeasurable).2
          (rescaledBrownianMelonLaw (⟨b + 2, by omega⟩ : ℕ+)).prop
    -- Convert the normalized core probability from real mass to ENNReal.
    have hbound : ((rescaledBrownianMelonLaw (⟨b + 2, by omega⟩ : ℕ+)).toMeasure.map
      (rescaledMelonNormalizedWindow U V)) core ≤ ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ((rescaledBrownianMelonLaw (⟨b + 2, by omega⟩ :
        ℕ+)).toMeasure.map (rescaledMelonNormalizedWindow U V)) core)]
      exact ENNReal.ofReal_le_ofReal hcore.le
    rw [hQ (b + 1), Measure.map_apply _ (padded_gap_open (n + 1) m (δ * Real.sqrt 2)).measurableSet]
    swap
    · apply Measurable.of_eval
      intro j
      split
      · exact measurable_pi_apply _
      · exact measurable_const
    have hmap := Measure.map_apply (μ := (rescaledBrownianMelonLaw (⟨b + 2, by omega⟩ :
      ℕ+)).toMeasure) (measurable_rescaledMelonNormalizedWindow (n := b + 2) U V) hcoremeas
    have hb2 := hmap.symm.le.trans hbound
    apply (measure_mono ?_).trans hb2
    rintro f ⟨i, hi, t, hbad⟩
    have hi0 : i < b + 2 := by omega
    have hi1 : i + 1 < b + 2 := by omega
    -- Reverse the adjacent physical indices into the increasing block order.
    let j : Fin n := ⟨n - 1 - i, by omega⟩
    have hj0 : j.succ.rev.val = i := by simp [Fin.val_rev, j]; omega
    have hj1 : j.castSucc.rev.val = i + 1 := by simp [Fin.val_rev, j]; omega
    have htm : t.1 ∈ Icc (-T) T := by
      have ht := t.2
      dsimp [T]
      constructor <;> linarith [ht.1, ht.2]
    refine ⟨j, ⟨t.1, htm⟩, ?_⟩
    simp only [dite_eq_left hi0, dite_eq_left hi1] at hbad
    simp only [ContinuousMap.coe_comp, Function.comp_apply,
      rescaledMelonNormalizedWindow, ContinuousMap.coe_mk,
      rescaledMelonTopRow, hj0, hj1]
    -- The normalized gap is the physical gap divided by the positive square root.
    rw [← sub_div]
    exact (div_lt_iff₀ hsqrt).2 hbad

/-- The actual padded laws converge to one strictly ordered law with the
rectangular projections of `ordered_melon_path_limit_of_tightness`, using the
compact gap estimate of Corwin–Hammond Proposition 3.5 (6). -/
theorem rescaledMelon_actual_ordered_padded_path_limit
    (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (hQ : ∀ n, (Q n : Measure (ℕ → C(ℝ, ℝ))) =
      (rescaledBrownianMelonLaw (⟨n+1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n+1 then f ⟨i,h⟩ else 0)) :
    ∃ P : ProbabilityMeasure (ℕ → C(ℝ, ℝ)),
      Tendsto Q atTop (𝓝 P) ∧
      (∀ᵐ f ∂(P : Measure (ℕ → C(ℝ, ℝ))), ∀ t : ℝ,
        StrictAnti (fun i : ℕ => f i t)) ∧
      ∀ (k r N : ℕ) (y : Fin k → ℝ) (_hy : StrictMono y)
        (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N+1),
        Tendsto (orderedRectangleLaw y rank hN) atTop
          (𝓝 (P.map (fun f (i : Fin (k*r)) =>
            f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
              (y (finProdFinEquiv.symm i).1)))) := by
  obtain ⟨P, hP, hrect⟩ := rescaledMelon_actual_padded_path_limit Q hQ
  exact ⟨P, hP, ae_strictAnti_rows_of_compact_min_gap Q P hP
    (padded_compact_gap Q hQ), hrect⟩

end PathLaws.DL
