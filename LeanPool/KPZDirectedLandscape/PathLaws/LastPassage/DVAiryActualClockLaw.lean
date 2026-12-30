/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryOrderedPathLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryOrderedFixedClockGap

/-! # DV airy actual clock law -/

@[expose] public section
open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal
namespace PathLaws.DL
/-- The actual padded rescaled melon, evaluated and detrended at one clock.
The scaling is that of `orderedRectangleLaw` in DOV `T:airy-line`. -/
noncomputable def detrendedPaddedClockLaw (s : ℝ) (n : ℕ) :
    ProbabilityMeasure (ℕ → ℝ) :=
  (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).map
    (fun f i => if h : i < n + 1 then f ⟨i,h⟩ s + s^2 else s^2)
private noncomputable def paddedPathLaw (n : ℕ) : ProbabilityMeasure (ℕ → C(ℝ, ℝ)) :=
  (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).map
    (fun f i => if h : i < n + 1 then f ⟨i,h⟩ else 0)
private theorem paddedPathLaw_eq (n : ℕ) :
    (paddedPathLaw n : Measure (ℕ → C(ℝ, ℝ))) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i,h⟩ else 0) := by
  exact ProbabilityMeasure.toMeasure_map _
private theorem clock_eq_map (s : ℝ) (n : ℕ) :
    detrendedPaddedClockLaw s n = (paddedPathLaw n).map (fun f i => f i s + s^2) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, paddedPathLaw_eq, Measure.map_map]
  · change Measure.map _ _ = Measure.map _ _
    congr 1
    funext f i
    simp only [Function.comp_def]
    split <;> simp_all
  · exact Measurable.of_eval fun i => ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply
    i)).add_const _
  · exact Measurable.of_eval fun i => by split <;> fun_prop
/-- The actual detrended padded clock has exactly the rectangular readout of
`orderedRectangleLaw` after the finite-size shift. -/
theorem orderedRectangleLaw_eq_detrended_clock_map (s : ℝ) {r N : ℕ}
    (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1) (m : ℕ) :
    orderedRectangleLaw (fun _ : Fin 1 => s) rank hN m =
      (detrendedPaddedClockLaw s (m + N)).map (fun z (a : Fin (1 * r)) =>
        z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s^2) := by
  rw [orderedRectangleLaw_eq_padded_map paddedPathLaw paddedPathLaw_eq, clock_eq_map]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, Measure.map_map]
  · congr 1
    funext f a
    simp only [Function.comp_def, add_sub_cancel_right]
  · exact Measurable.of_eval fun a => (measurable_pi_apply _).sub_const _
  · exact Measurable.of_eval fun i => ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply
    i)).add_const _
private theorem clock_coordinate_limit (s : ℝ) (i : ℕ) :
    ∃ P : ProbabilityMeasure ℝ,
      Tendsto (fun n => (detrendedPaddedClockLaw s n).map (fun z => z i)) atTop (𝓝 P) := by
  let y : Fin 1 → ℝ := fun _ => s
  let rank : Fin 1 → Fin 1 → ℕ := fun _ _ => i
  have hN : ∀ a b, rank a b < i + 1 := by intro a b; simp [rank]
  have hy : StrictMono y := by
    intro a b h
    exact False.elim ((lt_irrefl a) (Subsingleton.elim b a ▸ h))
  obtain ⟨P, hP, _⟩ := ordered_grid_weak_limit y hy rank hN
  let a : Fin (1*1) := ⟨0, by decide⟩
  let e : (Fin (1*1) → ℝ) → ℝ := fun v => v a + s^2
  have he : Continuous e := (continuous_apply a).add_const _
  have ht := (ProbabilityMeasure.continuous_map he).continuousAt.tendsto.comp hP
  refine ⟨P.map e, (tendsto_add_atTop_iff_nat i).1 ?_⟩
  have hid (n : ℕ) : ((orderedRectangleLaw y rank hN n).map e) =
      (detrendedPaddedClockLaw s (n+i)).map (fun z => z i) := by
    rw [orderedRectangleLaw_eq_detrended_clock_map]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map]
    · congr 1
      funext z
      simp only [Function.comp_def, e, rank, sub_add_cancel]
    · exact he.measurable
    · exact Measurable.of_eval fun a => (measurable_pi_apply _).sub_const _
  simpa only [Function.comp_def, hid] using ht
/-- The actual detrended padded singleton clock has a subsequential ranked
law. This uses the finite-rank limits in `ordered_grid_weak_limit` and
`exists_subseq_tendsto_of_countable_marginals`. -/
theorem exists_detrended_clock_subseq (s : ℝ) :
    ∃ P : ProbabilityMeasure (ℕ → ℝ), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun n => detrendedPaddedClockLaw s (φ n)) atTop (𝓝 P) := by
  apply exists_subseq_tendsto_of_countable_marginals (fun _ : ℕ => ℝ)
  intro i
  obtain ⟨P, hP⟩ := clock_coordinate_limit s i
  have hc : IsCompact (closure (range (fun n =>
      (detrendedPaddedClockLaw s n).map (fun z => z i)))) :=
    hP.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) hP.isCompact_insert_range.isClosed)
  simpa only [Set.image, Set.range, mem_ofPred_eq, exists_exists_eq_and] using
    isTightMeasureSet_of_isCompact_closure hc
/-- Every finite readout of a subsequential clock law is the accepted actual
grid limit, by `ordered_grid_weak_limit` and `orderedRectangleLaw_eq_detrended_clock_map`. -/
theorem detrended_clock_subseq_readout (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hP : Tendsto (fun n => detrendedPaddedClockLaw s (φ n)) atTop (𝓝 P))
    {r N : ℕ} (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1) :
    Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
      (𝓝 (P.map (fun z (a : Fin (1 * r)) =>
        z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s^2))) := by
  let y : Fin 1 → ℝ := fun _ => s
  have hy : StrictMono y := by
    intro a b h
    exact False.elim ((lt_irrefl a) (Subsingleton.elim b a ▸ h))
  obtain ⟨G, hG, _⟩ := ordered_grid_weak_limit y hy rank hN
  let e : (ℕ → ℝ) → Fin (1 * r) → ℝ := fun z a =>
    z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s^2
  have he : Continuous e := continuous_pi fun a => (continuous_apply _).sub continuous_const
  have hshift : Tendsto (fun n => (detrendedPaddedClockLaw s n).map e) atTop (𝓝 G) := by
    apply (tendsto_add_atTop_iff_nat N).1
    convert hG using 1
    funext n
    exact (orderedRectangleLaw_eq_detrended_clock_map s rank hN n).symm
  have h₁ := (ProbabilityMeasure.continuous_map he).continuousAt.tendsto.comp hP
  have h₂ := hshift.comp hφ.tendsto_atTop
  have hEq : P.map e = G := tendsto_nhds_unique h₁ h₂
  simpa only [e, y, hEq] using hG

/-- The finite singleton readouts determine the entire ranked law, by
projective uniqueness of measures and `orderedRectangleLaw`. -/
theorem detrended_clock_readout_unique (s : ℝ)
    (P Q : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (a : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s^2))))
    (hQ : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (Q.map (fun z (a : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s^2)))) : P = Q := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  let R : (F : Finset ℕ) → Measure (F → ℝ) :=
    fun F => P.toMeasure.map (fun z i => z i.val)
  have heq (F : Finset ℕ) : P.toMeasure.map (fun z (i : F) => z i.val) =
      Q.toMeasure.map (fun z (i : F) => z i.val) := by
    let e := Fintype.equivFin F
    let rank : Fin 1 → Fin (Fintype.card F) → ℕ := fun _ j => (e.symm j).val
    let N := F.sup id
    have hN : ∀ i j, rank i j < N + 1 := by
      intro i j
      have h := Finset.le_sup (f := id) (e.symm j).property
      dsimp only [id] at h
      dsimp only [rank, N]
      omega
    let read : (ℕ → ℝ) → Fin (1 * Fintype.card F) → ℝ := fun z a =>
      z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s^2
    let recover : (Fin (1 * Fintype.card F) → ℝ) → F → ℝ := fun v i =>
      v (finProdFinEquiv (0, e i)) + s^2
    have hr : Measurable recover := .of_eval fun i => (measurable_pi_apply _).add_const _
    have hd : Measurable read := .of_eval fun a => (measurable_pi_apply _).sub_const _
    have hlimP := hP _ _ rank hN
    have hlimQ := hQ _ _ rank hN
    have hm : P.map read = Q.map read := tendsto_nhds_unique hlimP hlimQ
    have hm' := congrArg (fun M : ProbabilityMeasure (Fin (1 * Fintype.card F) → ℝ) =>
      M.toMeasure.map recover) hm
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hr hd] at hm'
    have hcomp : recover ∘ read = (fun z (i : F) => z i.val) := by
      funext z i
      simp only [Function.comp_def, recover, read, Equiv.symm_apply_apply, rank, sub_add_cancel]
    simpa only [hcomp] using hm'
  have hp : IsProjectiveLimit P.toMeasure R := by intro F; rfl
  have hq : IsProjectiveLimit Q.toMeasure R := by intro F; exact (heq F).symm
  exact hp.unique hq

/-- Subsequence limits of the actual padded clock agree, by
`detrended_clock_subseq_readout` and `detrended_clock_readout_unique`. -/
theorem detrended_clock_subseq_unique (s : ℝ)
    (P Q : ProbabilityMeasure (ℕ → ℝ)) (φ ψ : ℕ → ℕ)
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hP : Tendsto (fun n => detrendedPaddedClockLaw s (φ n)) atTop (𝓝 P))
    (hQ : Tendsto (fun n => detrendedPaddedClockLaw s (ψ n)) atTop (𝓝 Q)) : P = Q := by
  apply detrended_clock_readout_unique s P Q
  · intro r N rank hN
    exact detrended_clock_subseq_readout s P φ hφ hP rank hN
  · intro r N rank hN
    exact detrended_clock_subseq_readout s Q ψ hψ hQ rank hN

-- Open-set Portmanteau transfers any eventual upper bound to the limit.
private theorem open_limit_bound (s : ℝ) (P : ProbabilityMeasure (ℕ → ℝ))
    (φ : ℕ → ℕ) (hP : Tendsto (fun n => detrendedPaddedClockLaw s (φ n)) atTop (𝓝 P))
    (G : Set (ℕ → ℝ)) (hG : IsOpen G) (ε : ℝ≥0∞)
    (hbound : ∀ᶠ n in atTop, (detrendedPaddedClockLaw s (φ n) : Measure (ℕ → ℝ)) G ≤ ε) :
    (P : Measure (ℕ → ℝ)) G ≤ ε := by
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP hG
  exact h.trans (by simpa only [Filter.liminf_const] using Filter.liminf_le_liminf hbound)

-- The prelimit adjacent ranks are ordered whenever the rescaled clock is positive.
private theorem padded_adjacent_order (s : ℝ) (n i : ℕ) (hi : i + 1 < n + 1)
    (ht : 0 < rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ s) :
    ∀ᵐ z ∂(detrendedPaddedClockLaw s n : Measure (ℕ → ℝ)), z (i + 1) ≤ z i := by
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  let f := fun w : Fin N → NonnegativePath => fun j => rescaledBrownianMelonRow N (w j)
  let g : (Fin N → C(ℝ, ℝ)) → ℕ → ℝ := fun v j =>
    if h : j < n + 1 then v ⟨j, h⟩ s + s^2 else s^2
  have hf : Measurable f := .of_eval fun j =>
    (continuous_rescaledBrownianMelonRow N).measurable.comp (measurable_pi_apply j)
  have hg : Measurable g := .of_eval fun j => by
    dsimp only [g]
    split
    · rename_i hj
      exact ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply (⟨j,hj⟩ : Fin
        N))).add_const _
    · exact measurable_const
  have hraw : ∀ᵐ w ∂(brownianMelonLaw N : Measure (Fin N → NonnegativePath)),
      g (f w) (i + 1) ≤ g (f w) i := by
    have hi0 : i < N := by dsimp [N]; omega
    filter_upwards [brownianMelonLaw_reversed_ordered N] with w hw
    have hclock : 0 < Real.toNNReal (rescaledMelonTime N s) := Real.toNNReal_pos.mpr ht
    have hrows := (hw ⟨_, hclock⟩).monotone (Fin.rev_le_rev.mpr
      (show (⟨i, hi0⟩ : Fin N) ≤ ⟨i + 1, hi⟩ by exact Nat.le_succ i))
    simp only [Fin.rev_rev] at hrows
    have hscaled : rescaledBrownianMelonRow N (w ⟨i + 1,hi⟩) s ≤
        rescaledBrownianMelonRow N (w ⟨i, hi0⟩) s := by
      change rescaledMelonScale N * (w _ _ - _ - _) ≤
        rescaledMelonScale N * (w _ _ - _ - _)
      exact mul_le_mul_of_nonneg_left (by linarith) (by dsimp [rescaledMelonScale]; positivity)
    simpa only [g, f, dite_eq_left hi, dite_eq_left (show i < n + 1 by omega), add_comm] using
      add_le_add_right hscaled (s^2)
  change ∀ᵐ z ∂(((brownianMelonLaw N : Measure (Fin N → NonnegativePath)).map f).map g), _
  rw [ae_map_iff hg.aemeasurable, ae_map_iff hf.aemeasurable]
  · exact hraw
  · exact measurableSet_le ((measurable_pi_apply (i + 1)).comp hg)
      ((measurable_pi_apply i).comp hg)
  · exact measurableSet_le (measurable_pi_apply (i + 1)) (measurable_pi_apply i)

-- The accepted small-gap estimate bounds the padded adjacent collision event.
private theorem padded_adjacent_gap (s : ℝ) (i : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (detrendedPaddedClockLaw s n : Measure (ℕ → ℝ))
        {z | |z i - z (i + 1)| < δ} ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hgap⟩ := rescaledBrownianMelonLaw_eventually_top_rows_gap s (i+2) ε hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hgap] with n hn
  obtain ⟨_, hr, hb⟩ := hn
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  let g : (Fin N → C(ℝ, ℝ)) → ℕ → ℝ := fun f j =>
    if h : j < n + 1 then f ⟨j, h⟩ s + s^2 else s^2
  have hg : Measurable g := .of_eval fun j => by
    dsimp only [g]
    split
    · rename_i hj
      exact ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply (⟨j,hj⟩ : Fin
        N))).add_const _
    · exact measurable_const
  have hG : MeasurableSet {z : ℕ → ℝ | |z i - z (i + 1)| < δ} :=
    (isOpen_lt (((continuous_apply i).sub (continuous_apply (i + 1))).abs)
      continuous_const).measurableSet
  change ((rescaledBrownianMelonLaw N).map g : Measure (ℕ → ℝ)) _ ≤ _
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hg hG]
  have hsubset : g ⁻¹' {z : ℕ → ℝ | |z i - z (i + 1)| < δ} ⊆
      {f : Fin N → C(ℝ, ℝ) | ∃ a b : Fin N, a.val < i+2 ∧ b.val < i+2 ∧
        a ≠ b ∧ |f a s - f b s| ≤ δ} := by
    intro f hf
    have hi : i < n + 1 := by omega
    have hj : i + 1 < n + 1 := by omega
    refine ⟨⟨i,hi⟩, ⟨i + 1,hj⟩, by simp, by simp, ?_, ?_⟩
    · intro h
      have := congrArg Fin.val h
      simp only at this
      omega
    · have hh : |(f ⟨i,hi⟩ s + s^2) - (f ⟨i + 1,hj⟩ s + s^2)| < δ := by
        simpa only [mem_preimage, mem_ofPred_eq, g, dite_eq_left hi, dite_eq_left hj] using hf
      convert hh.le using 1
      ring_nf
  calc
    _ ≤ (rescaledBrownianMelonLaw N : Measure (Fin N → C(ℝ, ℝ))) _ := measure_mono hsubset
    _ = ENNReal.ofReal ((rescaledBrownianMelonLaw N : Measure (Fin N → C(ℝ, ℝ))).real _) :=
      (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hb.le

/-- The actual singleton-clock subsequential law is almost surely strictly
decreasing. This transfers `brownianMelonLaw_reversed_ordered` and
`rescaledBrownianMelonLaw_eventually_top_rows_gap` by open-set Portmanteau. -/
theorem detrended_clock_subseq_strictAnti (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hP : Tendsto (fun n => detrendedPaddedClockLaw s (φ n)) atTop (𝓝 P)) :
    ∀ᵐ z ∂(P : Measure (ℕ → ℝ)), StrictAnti z := by
  have horder (i : ℕ) : ∀ᵐ z ∂(P : Measure (ℕ → ℝ)), z (i + 1) ≤ z i := by
    let G : Set (ℕ → ℝ) := {z | z i < z (i + 1)}
    have hG : IsOpen G := isOpen_lt (continuous_apply i) (continuous_apply (i + 1))
    have hguard := brownian_edge_finite_clocks_and_ranks (fun _ : Fin 1 => s) (fun _ => i + 1)
    have hb : ∀ᶠ n in atTop,
        (detrendedPaddedClockLaw s (φ n) : Measure (ℕ → ℝ)) G ≤ 0 := by
      filter_upwards [hφ.tendsto_atTop.eventually hguard] with n hn
      have ha := padded_adjacent_order s (φ n) i (hn 0).2 (hn 0).1
      have hz : (detrendedPaddedClockLaw s (φ n) : Measure (ℕ → ℝ)) G = 0 :=
        measure_eq_zero_iff_ae_notMem.mpr (ha.mono (fun z hz => not_lt_of_ge hz))
      exact hz.le
    have hz : (P : Measure (ℕ → ℝ)) G = 0 := le_antisymm (open_limit_bound s P φ hP G hG 0 hb)
      bot_le
    exact (measure_eq_zero_iff_ae_notMem.mp hz).mono (fun z hz => le_of_not_gt hz)
  have hne (i : ℕ) : ∀ᵐ z ∂(P : Measure (ℕ → ℝ)), z i ≠ z (i + 1) := by
    let E : Set (ℕ → ℝ) := {z | z i = z (i + 1)}
    have hsmall (ε : ℝ) (hε : 0 < ε) : (P : Measure (ℕ → ℝ)) E ≤ ENNReal.ofReal ε := by
      obtain ⟨δ, hδ, hgap⟩ := padded_adjacent_gap s i ε hε
      let G : Set (ℕ → ℝ) := {z | |z i - z (i + 1)| < δ}
      have hG : IsOpen G := isOpen_lt (((continuous_apply i).sub (continuous_apply (i + 1))).abs)
        continuous_const
      have hb := hφ.tendsto_atTop.eventually hgap
      have hlim := open_limit_bound s P φ hP G hG (ENNReal.ofReal ε) hb
      apply (measure_mono ?_).trans hlim
      intro z hz
      simp only [E, mem_ofPred_eq] at hz
      simp only [G, mem_ofPred_eq, hz, sub_self, abs_zero, hδ]
    have hz : (P : Measure (ℕ → ℝ)) E = 0 := by
      apply le_antisymm
      · refine ENNReal.le_of_forall_pos_le_add ?_
        intro ε hε htop
        have hεreal : 0 < ε.toReal := by exact_mod_cast hε
        have h := hsmall (ε.toReal / 2) (by linarith)
        have h' : ENNReal.ofReal (ε.toReal / 2) ≤ ε := by
          rw [← ENNReal.ofReal_toReal (by simp : (ε : ℝ≥0∞) ≠ ⊤)]
          exact ENNReal.ofReal_le_ofReal (half_le_self (le_of_lt hεreal))
        simpa only [zero_add] using h.trans h'
      · exact bot_le
    exact measure_eq_zero_iff_ae_notMem.mp hz
  have hallorder : ∀ᵐ z ∂(P : Measure (ℕ → ℝ)), ∀ i, z (i + 1) ≤ z i := ae_all_iff.mpr horder
  have hallne : ∀ᵐ z ∂(P : Measure (ℕ → ℝ)), ∀ i, z i ≠ z (i + 1) := ae_all_iff.mpr hne
  filter_upwards [hallorder, hallne] with z ho hn
  exact strictAnti_nat_of_succ_lt fun i => lt_of_le_of_ne (ho i) (Ne.symm (hn i))

-- The first count moment and the compact diagonal bound control one interval hit.
private theorem raw_interval_hit_bound (s M : ℝ) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ a b : ℝ, -M ≤ a → a ≤ b →
      let h := (n : ℝ) ^ (-(1 / 3 : ℝ))
      let τ := 1 + 2 * s * h
      let center := 2 * Real.sqrt n + 2 * s * (n : ℝ) ^ (1 / 6 : ℝ)
      let C (w : Fin n → NonnegativePath) := (Finset.univ.filter fun i : Fin n =>
        (w i (Real.toNNReal τ) - center) / Real.sqrt h ∈ Ioc a b).card
      (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real {w | 1 ≤ C w} ≤
        A * (b-a) := by
  classical
  obtain ⟨A, hA, hK⟩ := PathLaws.brownian_scaled_equal_time_kernel_compact_bound s M hM
  refine ⟨A, hA, ?_⟩
  filter_upwards [hK, eventually_gt_atTop 0] with n hn hnpos
  intro a b ha hab
  let h := (n : ℝ) ^ (-(1 / 3 : ℝ))
  let τ := 1 + 2 * s * h
  let center := 2 * Real.sqrt n + 2 * s * (n : ℝ) ^ (1 / 6 : ℝ)
  let t : ℕ → ℝ≥0 := fun _ => Real.toNNReal τ
  let X := Fin 1 × ℝ
  let μ : Measure X := Measure.count.prod volume
  let B : Set X := {x | x.2 ∈ Ioc a b}
  let : DecidablePred (· ∈ B) := Classical.decPred _
  let K (x : X) := (Real.sqrt h / Real.sqrt τ) * hermiteExtendedFiniteKernel n 0
    ((center + Real.sqrt h * x.2) / Real.sqrt τ)
    ((center + Real.sqrt h * x.2) / Real.sqrt τ)
  let C (w : Fin n → NonnegativePath) := (Finset.univ.filter fun i : Fin n =>
    (w i (t 0) - center) / Real.sqrt h ∈ Ioc a b).card
  let P : Measure (Fin n → NonnegativePath) := brownianMelonLaw n
  have ht : 0 < τ := (hn a a ha ha).1
  have ht' : 0 < t 0 := Real.toNNReal_pos.mpr ht
  have htval : (t 0 : ℝ) = τ := by simp [t, ht.le]
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr
    (Real.rpow_pos_of_pos (by exact_mod_cast hnpos) _)
  have hB : MeasurableSet B := measurableSet_Ioc.preimage measurable_snd
  have hmeasure : μ B = ENNReal.ofReal (b-a) := by
    have hBeq : B = univ ×ˢ Ioc a b := by
      ext x
      change x.2 ∈ Ioc a b ↔ x.1 ∈ univ ∧ x.2 ∈ Ioc a b
      simp only [mem_univ, true_and]
    rw [hBeq]
    change (Measure.count : Measure (Fin 1)).prod volume (univ ×ˢ Ioc a b) = _
    rw [Measure.prod_prod]
    simp [Real.volume_Ioc]
  have hfin : μ B ≠ ⊤ := by rw [hmeasure]; exact ENNReal.ofReal_ne_top
  have hreal : μ.real B = b-a := by
    rw [measureReal_def, hmeasure, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hvar := PathLaws.brownianMelonLaw_interval_count_variance_le_mean n t ht' center
    (Real.sqrt h) a b hs
  have hdiag : Integrable (fun x : X => K x * (if x ∈ B then 1 else 0)) μ := by
    simpa only [K, B, htval, μ, X] using hvar.1
  have hmean : (∫ w, (C w : ℝ) ∂P) =
      ∫ x : X, K x * (if x ∈ B then 1 else 0) ∂μ := by
    simpa only [C, P, K, B, htval, μ, X] using hvar.2.2.1
  have hC := (PathLaws.brownianMelonLaw_interval_count_moments_scaled n t ht' center
    (Real.sqrt h) a b hs).2.1
  have hC' : Integrable (fun w => (C w : ℝ)) P := by simpa only [C, P] using hC
  let g (x : X) := A * (if x ∈ B then 1 else 0)
  have hg : Integrable g μ := by
    have h := (integrableOn_const hfin : IntegrableOn (fun _ : X => A) B μ)
    convert h.integrable_indicator hB using 1
    funext x
    by_cases hx : x ∈ B <;> simp [g, hx]
  have hbound : (∫ x : X, K x * (if x ∈ B then 1 else 0) ∂μ) ≤ A * (b-a) := by
    calc
      _ ≤ ∫ x, g x ∂μ := by
        apply integral_mono hdiag hg
        intro x
        by_cases hx : x ∈ B
        · have hx' : -M ≤ x.2 := ha.trans (mem_Ioc.mp hx).1.le
          have hk := (hn x.2 x.2 hx' hx').2
          have hk' : K x ≤ A := (abs_le.mp hk).2
          simpa only [hx, ↓reduceIte, mul_one, g] using hk'
        · simp [hx, g]
      _ = A * (b-a) := by
        have hi : g = B.indicator (fun _ => A) := by
          funext x
          simp [g, Set.indicator]
        rw [hi, integral_indicator_const A hB, smul_eq_mul, hreal]
        ring
  have hm := mul_meas_ge_le_integral_of_nonneg
    (show 0 ≤ᵐ[P] fun w => (C w : ℝ) from Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _)
    hC' 1
  have he : {w | (1 : ℝ) ≤ (C w : ℝ)} = {w | 1 ≤ C w} := by
    ext w
    exact_mod_cast Iff.rfl
  rw [he] at hm
  simpa only [one_mul, C, P, t] using hm.trans (hmean ▸ hbound)

-- Pull one padded rank back through the actual rescaling and compare it to the count.
private theorem padded_interval_bound (s M : ℝ) (hM : 0 ≤ M) (i : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ a b : ℝ, -M ≤ a → a ≤ b →
      (detrendedPaddedClockLaw s n : Measure (ℕ → ℝ)).real
        {z | z i - s^2 ∈ Ioo a b} ≤ A * (b-a) := by
  classical
  obtain ⟨A, hA, hb⟩ := raw_interval_hit_bound s M hM
  refine ⟨A, hA, ?_⟩
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [hshift.eventually hb, eventually_ge_atTop i] with n hn hi
  intro a b ha hab
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  let f := fun w : Fin N → NonnegativePath => fun j => rescaledBrownianMelonRow N (w j)
  let g : (Fin N → C(ℝ, ℝ)) → ℕ → ℝ := fun v j =>
    if hj : j < n + 1 then v ⟨j,hj⟩ s + s^2 else s^2
  have hf : Measurable f := .of_eval fun j =>
    (continuous_rescaledBrownianMelonRow N).measurable.comp (measurable_pi_apply j)
  have hg : Measurable g := .of_eval fun j => by
    dsimp only [g]
    split
    · rename_i hj
      exact ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply (⟨j,hj⟩ : Fin
        N))).add_const _
    · exact measurable_const
  let G : Set (ℕ → ℝ) := {z | z i - s^2 ∈ Ioo a b}
  have hG : MeasurableSet G := measurableSet_Ioo.preimage ((measurable_pi_apply i).sub_const _)
  have hrow (w : Fin N → NonnegativePath) (j : Fin N) :
      rescaledBrownianMelonRow N (w j) s =
        (w j (Real.toNNReal (rescaledMelonTime N s)) -
          (2 * Real.sqrt (N : ℝ) + 2 * s * (N : ℝ) ^ (1 / 6 : ℝ))) /
          Real.sqrt ((N : ℝ) ^ (-(1 / 3 : ℝ))) := by
    change (N : ℝ) ^ (1 / 6 : ℝ) * (w j _ - _ - _) = _
    dsimp only [rescaledMelonScale]
    rw [← brownian_edge_reciprocal_sqrt_scale N N.pos]
    ring
  have hvalid : i < n + 1 := by omega
  have hsub : (g ∘ f) ⁻¹' G ⊆
      {w : Fin N → NonnegativePath | 1 ≤ (Finset.univ.filter fun j : Fin N =>
        (w j (Real.toNNReal (rescaledMelonTime N s)) -
          (2 * Real.sqrt (N : ℝ) + 2 * s * (N : ℝ) ^ (1 / 6 : ℝ))) /
          Real.sqrt ((N : ℝ) ^ (-(1 / 3 : ℝ))) ∈ Ioc a b).card} := by
    intro w hw
    have hw' : rescaledBrownianMelonRow N (w ⟨i,hvalid⟩) s ∈ Ioo a b := by
      simpa only [mem_preimage, mem_ofPred_eq, Function.comp_def, G, g, f,
        dite_eq_left hvalid, add_sub_cancel_right] using hw
    apply Finset.one_le_card.mpr
    refine ⟨⟨i,hvalid⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [← hrow]
    exact ⟨hw'.1, hw'.2.le⟩
  change (((brownianMelonLaw N : Measure (Fin N → NonnegativePath)).map f).map g).real G ≤ _
  rw [measureReal_def, Measure.map_apply hg hG,
    Measure.map_apply hf (hg hG), ← measureReal_def]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (by
    convert hn a b ha hab using 1
    simp only [rescaledMelonTime, N, PNat.mk_coe]
    congr 1)

/-- Each rank of the actual detrended singleton-clock limit has no atoms.
This uses `brownianMelonLaw_interval_count_moments_scaled` and
`brownian_scaled_equal_time_kernel_compact_bound` through the prelimit
interval-hit estimate, then open-set Portmanteau. -/
theorem detrended_clock_subseq_coordinate_atomless (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hP : Tendsto (fun n => detrendedPaddedClockLaw s (φ n)) atTop (𝓝 P))
    (i : ℕ) (u : ℝ) : (P : Measure (ℕ → ℝ)) {z | z i = u} = 0 := by
  let v := u - s^2
  let M := |v| + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨A, hA, hbound⟩ := padded_interval_bound s M hM i
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      (P : Measure (ℕ → ℝ)) {z | z i = u} ≤ ENNReal.ofReal ε := by
    let δ := min 1 (ε / (4*A))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    have hδone : δ ≤ 1 := min_le_left _ _
    have hδε : δ ≤ ε / (4*A) := min_le_right _ _
    have ha : -M ≤ v-δ := by
      have hv := neg_abs_le v
      dsimp [M]
      linarith
    have hlen : A * ((v+δ)-(v-δ)) ≤ ε := by
      have h := (le_div_iff₀ (show 0 < 4*A by positivity)).mp hδε
      nlinarith
    let G : Set (ℕ → ℝ) := {z | z i - s^2 ∈ Ioo (v-δ) (v+δ)}
    have hG : IsOpen G := isOpen_Ioo.preimage ((continuous_apply i).sub continuous_const)
    have hpre : ∀ᶠ n in atTop,
        (detrendedPaddedClockLaw s (φ n) : Measure (ℕ → ℝ)) G ≤ ENNReal.ofReal ε := by
      filter_upwards [hφ.tendsto_atTop.eventually hbound] with n hn
      have hb := hn (v-δ) (v+δ) ha (by linarith)
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (hb.trans hlen)
    have hlim := open_limit_bound s P φ hP G hG (ENNReal.ofReal ε) hpre
    apply (measure_mono ?_).trans hlim
    intro z hz
    change z i = u at hz
    change z i - s^2 ∈ Ioo (v-δ) (v+δ)
    rw [hz]
    dsimp [v]
    exact ⟨by linarith, by linarith⟩
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add ?_
    intro ε hε htop
    have hεreal : 0 < ε.toReal := by exact_mod_cast hε
    have h := hsmall (ε.toReal / 2) (by linarith)
    have h' : ENNReal.ofReal (ε.toReal / 2) ≤ ε := by
      rw [← ENNReal.ofReal_toReal (by simp : (ε : ℝ≥0∞) ≠ ⊤)]
      exact ENNReal.ofReal_le_ofReal (half_le_self (le_of_lt hεreal))
    simpa only [zero_add] using h.trans h'
  · exact bot_le

end PathLaws.DL

end
