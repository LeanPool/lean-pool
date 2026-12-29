/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonJumpLimitSuffix
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBrownianSliceAbsoluteContinuity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetBrownianMarginals
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHActualAiryPathLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.MelonClosePathProbabilityLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.CountableBoxJointTightness
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.SkorokhodFullRepresentation
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.ObservationTrajectoryLift

/-! # Brownian melon close path limit -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace PathLaws.DL

open PathLaws.BrownianBridgeGibbs

noncomputable section
universe u

local macro "realJump(" n:term ", " B:term ", " j:term ", " x:term ", " y:term ", " hx:term ")" :
  term =>
  `(if hj : $j < $n then
      if hg : airySheetPhysicalStart ⟨$n + 1, Nat.succ_pos $n⟩ $x ≤
        rescaledMelonTime ⟨$n + 1, Nat.succ_pos $n⟩ $y then
        sheetMelonJumpAt (sheetBrownianMelon $n $B)
          ⟨(airySheetPhysicalStart ⟨$n + 1, Nat.succ_pos $n⟩ $x,
            rescaledMelonTime ⟨$n + 1, Nat.succ_pos $n⟩ $y), hg⟩
          (mul_nonneg (mul_nonneg zero_le_two (le_of_lt $hx))
            (Real.rpow_nonneg (Nat.cast_nonneg ($n + 1)) _)) ⟨$j, hj⟩
      else 0
    else 0)

private theorem measurable_realJump (n j : ℕ) (x y : ℝ) (hx : 0 < x) :
    Measurable (fun B : SheetBrownianEnvironment => realJump(n, B, j, x, y, hx)) := by
  by_cases hj : j < n
  · by_cases hg : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x ≤
        rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y
    · simp only [hj, hg, dite_true]
      exact (measurable_sheetMelonJumpAt _ (by unfold airySheetPhysicalStart; positivity) _).comp
        (continuous_sheetBrownianMelon n).measurable
    · simp only [hj, hg, dite_true, dite_false, measurable_const]
  · simp only [hj, dite_false, measurable_const]

private noncomputable def closeReadout (n : ℕ) (x y : ℝ) (hx : 0 < x)
    (B : SheetBrownianEnvironment) : SheetJointSpace :=
  (0, sheetBrownianEnsemble n B, (fun a => realJump(n, B, a.1, x, y, hx)), fun _ => false)

private theorem measurable_closeReadout (n : ℕ) (x y : ℝ) (hx : 0 < x) :
    Measurable (closeReadout n x y hx) :=
  measurable_const.prodMk ((measurable_sheetBrownianEnsemble n).prodMk
    ((Measurable.of_eval fun (a : SheetJumpIndex) => measurable_realJump n a.1 x y hx).prodMk
      measurable_const))

private theorem probability_map_comp {E F G : Type*} [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableSpace G] (μ : ProbabilityMeasure E) {f : E → F} {g : F → G}
    (hf : Measurable f) (hg : Measurable g) : (μ.map f).map g = μ.map (g ∘ f) :=
  ProbabilityMeasure.toMeasure_injective (Measure.map_map hg hf)

-- The countable product can carry the real-coordinate jumps by using only
-- the rank component of its rational-indexed coordinates.
private theorem real_jump_joint_subseq
    (β : ProbabilityMeasure SheetBrownianEnvironment) (x y : ℝ) (hx : 0 < x)
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (P : ProbabilityMeasure LineEnsemble)
    (hP : Tendsto (fun n => β.map (sheetBrownianEnsemble n)) atTop (𝓝 P))
    (ht : ∀ j, IsTightMeasureSet (range fun n =>
      (β.map (fun B => realJump(n, B, j, x, y, hx))).toMeasure)) :
    ∃ Q : ProbabilityMeasure SheetJointSpace, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      Tendsto (fun n => β.map (closeReadout (d (φ n)) x y hx)) atTop (𝓝 Q) ∧
      Q.map (fun w => w.2.1) = P := by
  let A : ℕ → SheetBrownianEnvironment → LineEnsemble := fun n => sheetBrownianEnsemble (d n)
  let Z : ℕ → SheetBrownianEnvironment → SheetJumpIndex → ℝ :=
    fun n B a => realJump(d n, B, a.1, x, y, hx)
  have hA : ∀ n, Measurable (A n) := fun n => measurable_sheetBrownianEnsemble (d n)
  have hZ : ∀ n, Measurable (Z n) := fun n => Measurable.of_eval fun a =>
    measurable_realJump (d n) a.1 x y hx
  have hZtight (a : SheetJumpIndex) : IsTightMeasureSet
      (range fun n => (β.map (fun B => Z n B a)).toMeasure) := by
    apply (ht a.1).subset
    rintro _ ⟨n, rfl⟩
    exact ⟨d n, rfl⟩
  obtain ⟨Q, φ, hφ, hQ, _, hQP⟩ := sheetJointLaw_exists_subseq
    (fun _ => β) (fun _ _ => 0) A Z (fun _ _ _ => false)
    (fun _ => measurable_const) hA hZ (fun _ => measurable_const) _ P
    tendsto_const_nhds (hP.comp hd) hZtight
  exact ⟨Q, φ, hφ, hQ, hQP⟩

-- Lift the Skorokhod trajectory through the literal joint readout so that
-- each coupled prelimit is still obtained from a Brownian environment.
private theorem real_jump_joint_lift
    (β : ProbabilityMeasure SheetBrownianEnvironment) (x y : ℝ) (hx : 0 < x)
    (d : ℕ → ℕ) (Q : ProbabilityMeasure SheetJointSpace)
    (hQ : Tendsto (fun n => β.map (closeReadout (d n) x y hx)) atTop (𝓝 Q)) :
    ∃ Γ : ProbabilityMeasure ((ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment)),
      Γ.map (fun u => u.1 0) = Q ∧
      (∀ n, Γ.map (fun u => u.2 n) = β) ∧
      ∀ᵐ u ∂Γ.toMeasure,
        (∀ n, closeReadout (d n) x y hx (u.2 n) = u.1 (n + 1)) ∧
        Tendsto (fun n => u.1 (n + 1)) atTop (𝓝 (u.1 0)) := by
  let F (n : ℕ) := closeReadout (d n) x y hx
  let : PolishSpace (SheetMeetingIndex → Bool) := by
    let : TopologicalSpace.SeparableSpace (SheetMeetingIndex → Bool) := inferInstance
    let : TopologicalSpace.IsCompletelyMetrizableSpace (SheetMeetingIndex → Bool) := inferInstance
    infer_instance
  let : PolishSpace (LineEnsemble × (SheetJumpIndex → ℝ) × (SheetMeetingIndex → Bool)) := by
    let : TopologicalSpace.SeparableSpace (LineEnsemble × (SheetJumpIndex → ℝ) × (SheetMeetingIndex
      → Bool)) := inferInstance
    let : TopologicalSpace.IsCompletelyMetrizableSpace (LineEnsemble × (SheetJumpIndex → ℝ) ×
      (SheetMeetingIndex → Bool)) := inferInstance
    infer_instance
  let : PolishSpace SheetJointSpace := by
    let : TopologicalSpace.IsCompletelyMetrizableSpace C(ℝ × ℝ, ℝ) := inferInstance
    let : TopologicalSpace.IsCompletelyMetrizableSpace (LineEnsemble × (SheetJumpIndex → ℝ) ×
      (SheetMeetingIndex → Bool)) := inferInstance
    let : TopologicalSpace.SeparableSpace SheetJointSpace := inferInstance
    let : TopologicalSpace.IsCompletelyMetrizableSpace SheetJointSpace := inferInstance
    infer_instance
  obtain ⟨μ, hμ, hμ0, hμn, hconv⟩ := PathLaws.exists_full_almostSure_representation hQ
  let : IsProbabilityMeasure μ := hμ
  obtain ⟨ρ, hρ, hρfst, hρn, hρF⟩ := PathLaws.exists_observation_trajectory_lift
    (fun _ => β.toMeasure) F (fun n => measurable_closeReadout (d n) x y hx) μ hμn
  let Γ : ProbabilityMeasure ((ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment)) := ⟨ρ, hρ⟩
  refine ⟨Γ, ?_, ?_, ?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    change ρ.map (fun u => u.1 0) = Q.toMeasure
    rw [← hμ0, ← hρfst, Measure.fst, Measure.map_map (measurable_pi_apply 0) measurable_fst]
    rfl
  · intro n
    apply ProbabilityMeasure.toMeasure_injective
    exact hρn n
  · have hconv' : ∀ᵐ u ∂ρ, Tendsto (fun n => u.1 (n + 1)) atTop (𝓝 (u.1 0)) := by
      rw [← hρfst, Measure.fst] at hconv
      exact (ae_map_iff measurable_fst.aemeasurable
        (measurableSet_tendsto_fun (fun n => measurable_pi_apply (n + 1)) (measurable_pi_apply
          0))).1 hconv
    exact hρF.and hconv'

-- The limiting terminal coordinate is the originally prescribed marginal,
-- since projecting the joint weak limit commutes with the continuous readout.
private theorem real_jump_joint_terminal
    (β : ProbabilityMeasure SheetBrownianEnvironment) (x y : ℝ) (hx : 0 < x)
    (d : ℕ → ℕ) (Q : ProbabilityMeasure SheetJointSpace) (T : ProbabilityMeasure ℝ)
    (hQ : Tendsto (fun n => β.map (closeReadout (d n) x y hx)) atTop (𝓝 Q))
    (hT : Tendsto (fun n => β.map (fun B => realJump(d n, B, 0, x, y, hx)))
      atTop (𝓝 T)) :
    Q.map (fun w => w.2.2.1 (0, ⟨1, by norm_num⟩, 0)) = T := by
  let a : SheetJumpIndex := (0, ⟨1, by norm_num⟩, 0)
  let p : SheetJointSpace → ℝ := fun w => w.2.2.1 a
  have hp : Continuous p := (continuous_apply a).comp
    (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hproj := (ProbabilityMeasure.continuous_map hp).continuousAt.tendsto.comp hQ
  have heq (n : ℕ) : (β.map (closeReadout (d n) x y hx)).map p =
      β.map (fun B => realJump(d n, B, 0, x, y, hx)) :=
    probability_map_comp β (measurable_closeReadout (d n) x y hx) hp.measurable
  have hproj' : Tendsto (fun n => β.map (fun B => realJump(d n, B, 0, x, y, hx)))
      atTop (𝓝 (Q.map p)) := by
    simpa only [Function.comp_def, heq] using hproj
  exact tendsto_nhds_unique hproj' hT

-- Centering each row changes no increment along a path on the unit slice.
private theorem centered_slice_length (A : LineEnsemble) (m : ℕ)
    (t : jumpSimplex m (airySliceInterval 1)) :
    pathLength (airySlicePassageRows (airyCenteredSlice m (-1) 1 A))
      (airySliceInterval 1) t =
    pathLength (fun i => ⟨fun s => A i.rev.val (-1 + s) - A i.rev.val (-1),
      by fun_prop⟩) (airySliceInterval 1) t := by
  have hmem (j : Fin (m + 2)) :
      PathLaws.Simplex.withEndpoints m 0 (1 : ℝ) t.val j ∈ Icc (0 : ℝ) 1 := by
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [PathLaws.Simplex.withEndpoints, Fin.cons_zero] using
        (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, by norm_num⟩)
    · refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last] using
          (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, le_rfl⟩)
      · simpa only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc] using
          (show t.val k ∈ Icc (0 : ℝ) 1 from ⟨t.property.1.1 k, t.property.1.2 k⟩)
  have he (i : Fin (m + 1)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      airySlicePassageRows (airyCenteredSlice m (-1) 1 A) i s =
        A i.rev.val (-1 + s) - A i.rev.val (-1) := by
    change (airyCenteredSlice m (-1) 1 A) i.rev (projIcc 0 1 (by norm_num) s) = _
    rw [projIcc_of_mem _ hs]
    rfl
  unfold pathLength
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [airySliceInterval]
  simp only [NNReal.coe_one]
  rw [he i _ (hmem i.succ), he i _ (hmem i.castSucc)]
  rfl

private theorem transport_optimizer {m : ℕ} (f : RowProfiles m)
    {I J : TimeInterval} (h : I = J) (t : jumpSimplex m J)
    (ht : pathLength f J t = lastPassage f J) :
    pathLength f I (h.symm ▸ t) = lastPassage f I := by
  cases h
  exact ht

private theorem transport_jump_value {m : ℕ} {I J : TimeInterval} (h : I = J)
    (t : jumpSimplex m J) (j : Fin m) : (h.symm ▸ t).val j = t.val j := by
  cases h
  rfl

-- Move all optimizers of the centered [0,1] slice back to [-1,0].
private theorem slice_interior_on_negative_unit (A : LineEnsemble) (m : ℕ)
    (hint : ∀ t : jumpSimplex m (airySliceInterval 1),
      (∀ u : jumpSimplex m (airySliceInterval 1),
        pathLength (airySlicePassageRows (airyCenteredSlice m (-1) 1 A)) _ u ≤
          pathLength (airySlicePassageRows (airyCenteredSlice m (-1) 1 A)) _ t) →
      ∀ j : Fin m, 0 < t.val j ∧ t.val j < 1)
    (t : jumpSimplex m ⟨(-1, 0), by norm_num⟩)
    (ht : pathLength (fun i => A i.rev.val) _ t =
      lastPassage (fun i : Fin (m + 1) => A i.rev.val) ⟨(-1, 0), by norm_num⟩) :
    ∀ j : Fin m, t.val j < 0 := by
  let xy : TimeInterval := airySliceInterval 1
  let h1 : (0 : ℝ) < 1 := by norm_num
  let e := affineJumpSimplexEquiv (k := m) (-1) 1 h1 xy
  have hi : affineTimeInterval (-1) 1 h1 xy = ⟨(-1, 0), by norm_num⟩ := by
    apply Subtype.ext
    norm_num [affineTimeInterval, xy, airySliceInterval]
  let t' : jumpSimplex m (affineTimeInterval (-1) 1 h1 xy) := hi.symm ▸ t
  let v := e.symm t'
  let f : RowProfiles m := fun i => A i.rev.val
  let g : RowProfiles m := fun i => ⟨fun s => A i.rev.val (-1 + s) - A i.rev.val (-1), by fun_prop⟩
  have hg : ∀ i s, g i s = f i (-1 + 1 * s) / 1 - A i.rev.val (-1) := by
    intro i s
    simp [f, g]
  have hl (u : jumpSimplex m xy) :
      pathLength f _ (e u) = pathLength (airySlicePassageRows (airyCenteredSlice m (-1) 1 A)) xy u
        := by
    rw [pathLength_affine f g (-1) 1 1 h1 h1 (fun i => A i.rev.val (-1)) hg xy u]
    simpa only [one_mul] using (centered_slice_length A m u).symm
  have hv : ∀ u : jumpSimplex m xy,
      pathLength (airySlicePassageRows (airyCenteredSlice m (-1) 1 A)) xy u ≤
        pathLength (airySlicePassageRows (airyCenteredSlice m (-1) 1 A)) xy v := by
    intro u
    rw [← hl u, ← hl v, show e v = t' from e.apply_symm_apply t']
    have hm := le_csSup (pathLength_range_compact_bounded_ordinary f _).2.2.1 (Set.mem_range_self (e
      u))
    have ht' : pathLength f (affineTimeInterval (-1) 1 h1 xy) t' =
        lastPassage f (affineTimeInterval (-1) 1 h1 xy) := by
      exact transport_optimizer f hi t ht
    change pathLength f _ (e u) ≤ lastPassage f _ at hm
    exact hm.trans_eq ht'.symm
  intro j
  have hj := (hint v hv j).2
  have he := congrArg (fun u : jumpSimplex m (affineTimeInterval (-1) 1 h1 xy) => u.val j)
    (e.apply_symm_apply t')
  change -1 + 1 * v.val j = t'.val j at he
  have htval : t'.val j = t.val j := by
    exact transport_jump_value hi t j
  rw [htval] at he
  linarith

-- Each suffix of the reversed top block is itself a reversed top block.
private theorem reversed_rowSlice_top (A : LineEnsemble) (k : ℕ)
    (q : Fin (k + 1)) (hqr : q ≤ Fin.last k) :
    rowSlice (fun i : Fin (k + 1) => A i.rev.val) q (Fin.last k) hqr =
      (fun i : Fin ((Fin.last k).val - q.val + 1) => A i.rev.val) := by
  funext i
  have he : (⟨q.val + i.val, by have := i.isLt; have := q.isLt; omega⟩ : Fin (k + 1)).rev.val
    = i.rev.val := by
    simp only [Fin.val_rev, Fin.val_last]
    have := q.isLt
    have := i.isLt
    omega
  exact congrArg A he

-- Strict interiority on every top block excludes a terminal jump at zero.
private theorem suffix_terminal_negative (A : LineEnsemble) (k : ℕ) (hk : 0 < k)
    (Z : Fin (k + 1) → ℝ) (hz : Z (Fin.last k) < -1)
    (h : Z (Fin.last k) ≤ 0)
    (hu : (fun i : Fin k => Z i.rev.castSucc) ∈ jumpSimplex k
      ⟨(Z (Fin.last k), 0), h⟩)
    (hopt : pathLength (fun i => A i.rev.val) _ ⟨_, hu⟩ =
      lastPassage (fun i : Fin (k + 1) => A i.rev.val) ⟨(Z (Fin.last k), 0), h⟩)
    (hint : ∀ m (t : jumpSimplex m ⟨(-1, 0), by norm_num⟩),
      pathLength (fun i => A i.rev.val) _ t =
        lastPassage (fun i : Fin (m + 1) => A i.rev.val) ⟨(-1, 0), by norm_num⟩ →
      ∀ j, t.val j < 0) :
    Z 0 < 0 := by
  let f : RowProfiles k := fun i => A i.rev.val
  have hlr : (0 : Fin (k + 1)) < Fin.last k := by
    change 0 < k
    exact hk
  have hf : rowSlice f 0 (Fin.last k) hlr.le = f :=
    reversed_rowSlice_top A k 0 hlr.le
  let γ : jumpSimplex ((Fin.last k).val - (0 : Fin (k + 1)).val)
      ⟨(Z (Fin.last k), 0), by linarith⟩ := ⟨_, hu⟩
  have hγ : pathLength (rowSlice f 0 (Fin.last k) hlr.le) _ γ =
      lastPassage (rowSlice f 0 (Fin.last k) hlr.le) ⟨(Z (Fin.last k), 0), h⟩ := by
    rw [hf]
    exact hopt
  have hs : ∀ (q : Fin (k + 1)) (hqr : q ≤ Fin.last k)
      (δ : jumpSimplex ((Fin.last k).val - q.val) ⟨(-1, 0), by norm_num⟩),
      pathLength (rowSlice f q (Fin.last k) hqr) _ δ =
        lastPassage (rowSlice f q (Fin.last k) hqr) ⟨(-1, 0), by norm_num⟩ → ∀ i, δ.val i < 0 := by
    intro q hqr δ hδ
    rw [show rowSlice f q (Fin.last k) hqr = _ from reversed_rowSlice_top A k q hqr] at hδ
    exact hint _ δ hδ
  have ht := optimizer_terminal_jump_lt_zero f hlr hz γ hγ hs
  simpa [γ, Fin.val_last, Fin.rev, Fin.castSucc, show k - (k - 1 + 1) = 0 by omega] using ht

-- Apply the limiting suffix theorem on one trajectory, after selecting a
-- rank whose incoming jump lies before the unit slice.
private theorem trajectory_terminal_negative
    (x : ℝ) (hx : 0 < x) (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (u : (ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment))
    (hu : (∀ n, closeReadout (d n) x 0 hx (u.2 n) = u.1 (n + 1)) ∧
      Tendsto (fun n => u.1 (n + 1)) atTop (𝓝 (u.1 0)))
    (hz : Tendsto (fun j : ℕ => (u.1 0).2.2.1 (j, ⟨1, by norm_num⟩, 0)) atTop atBot)
    (hint : ∀ m (t : jumpSimplex m ⟨(-1, 0), by norm_num⟩),
      pathLength (fun i => (u.1 0).2.1 i.rev.val) _ t =
        lastPassage (fun i : Fin (m + 1) => (u.1 0).2.1 i.rev.val)
          ⟨(-1, 0), by norm_num⟩ → ∀ j, t.val j < 0) :
    (u.1 0).2.2.1 (0, ⟨1, by norm_num⟩, 0) < 0 := by
  let A := (u.1 0).2.1
  let Z (j : ℕ) := (u.1 0).2.2.1 (j, ⟨1, by norm_num⟩, 0)
  have hev : ∀ᶠ j : ℕ in atTop, Z j < -1 := hz.eventually (eventually_lt_atBot (-1))
  obtain ⟨k, hk, hzk⟩ := ((eventually_ge_atTop 1).and hev).exists
  have hkp : 0 < k := by omega
  have hA : Tendsto (fun n (i : Fin (k + 1)) =>
      sheetBrownianEnsemble (d n) (u.2 n) i.rev.val) atTop
        (𝓝 (fun i : Fin (k + 1) => A i.rev.val)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hc : Continuous (fun w : SheetJointSpace => w.2.1 i.rev.val) :=
      (continuous_apply i.rev.val).comp (continuous_fst.comp continuous_snd)
    have ht := hc.continuousAt.tendsto.comp hu.2
    apply ht.congr'
    exact Eventually.of_forall fun n => by
      have he := congrArg (fun w : SheetJointSpace => w.2.1 i.rev.val) (hu.1 n)
      exact he.symm
  have hZ : Tendsto (fun n (j : Fin (k + 1)) =>
      if hj : j.val < d n then
        if hg : airySheetPhysicalStart ⟨d n + 1, Nat.succ_pos (d n)⟩ x ≤
          rescaledMelonTime ⟨d n + 1, Nat.succ_pos (d n)⟩ 0 then
          sheetMelonRealJump (sheetBrownianMelon (d n) (u.2 n)) x hx hg ⟨j.val, hj⟩
        else 0
      else 0) atTop (𝓝 (fun j : Fin (k + 1) => Z j.val)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have hc : Continuous (fun w : SheetJointSpace => w.2.2.1 (j.val, ⟨1, by norm_num⟩, 0)) :=
      (continuous_apply _).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
    have ht := hc.continuousAt.tendsto.comp hu.2
    apply ht.congr'
    exact Eventually.of_forall fun n => by
      have he := congrArg (fun w : SheetJointSpace => w.2.2.1 (j.val, ⟨1, by norm_num⟩, 0)) (hu.1 n)
      by_cases hj : j.val < d n
      · by_cases hg : airySheetPhysicalStart ⟨d n + 1, Nat.succ_pos (d n)⟩ x ≤
            rescaledMelonTime ⟨d n + 1, Nat.succ_pos (d n)⟩ 0
        · simpa only [closeReadout, hj, hg, dite_true, sheetMelonRealJump, Function.comp_apply]
          using he.symm
        · simpa only [closeReadout, hj, hg, dite_true, dite_false, Function.comp_apply] using
          he.symm
      · simpa only [closeReadout, hj, dite_false, Function.comp_apply] using he.symm
  obtain ⟨h, hsimplex, hopt⟩ :=
    melon_jump_limit_suffix_is_optimal d hd (fun n => u.2 n) x hx k hkp A (fun j => Z j.val) hA hZ
  exact suffix_terminal_negative A k hkp (fun j => Z j.val) hzk h hsimplex hopt hint

private theorem close_law_eq (β : ProbabilityMeasure SheetBrownianEnvironment)
    (y z : ℝ) (hyz : y < z) (k : ℕ) :
    let s := 2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)
    let a : TimeInterval := ⟨(min (2 * (z - y) * s) 1, 1), min_le_right _ _⟩
    let b := fun B : SheetBrownianEnvironment => realJump(k + 1, B, 0, 2 * (z - y), 0,
      mul_pos (by norm_num) (sub_pos.mpr hyz))
    let M (B : SheetBrownianEnvironment) : RowProfiles (k + 1) := fun j =>
      ⟨fun t => sheetBrownianMelon (k + 1) B j.rev (Real.toNNReal t),
        (sheetBrownianMelon (k + 1) B j.rev).continuous.comp continuous_real_toNNReal⟩
    β.toMeasure.map (fun B => ((greatestOptimizer (M B) a).val (Fin.last k) - 1) / s) =
      (β.map b).toMeasure := by
  intro s a b M
  apply congrArg (fun f : SheetBrownianEnvironment → ℝ => β.toMeasure.map f)
  funext B
  have hM : M B = sheetMelonRows (sheetBrownianMelon (k + 1) B) := rfl
  rw [hM]
  have hl : airySheetPhysicalStart ⟨k + 1 + 1, by omega⟩ (2 * (z - y)) =
      2 * (z - y) * s := by
    simp only [airySheetPhysicalStart, s, PNat.mk_coe, neg_div]
    ring
  have hr : rescaledMelonTime ⟨k + 1 + 1, by omega⟩ 0 = 1 := by
    simp [rescaledMelonTime]
  -- The admissible interval agrees with the physical readout window.
  by_cases h : 2 * (z - y) * s ≤ 1
  · have hg : airySheetPhysicalStart ⟨k + 1 + 1, by omega⟩ (2 * (z - y)) ≤
        rescaledMelonTime ⟨k + 1 + 1, by omega⟩ 0 := by rwa [hl, hr]
    have ha : a = ⟨(airySheetPhysicalStart ⟨k + 1 + 1, by omega⟩ (2 * (z - y)),
        rescaledMelonTime ⟨k + 1 + 1, by omega⟩ 0), hg⟩ :=
      Subtype.ext (Prod.ext ((min_eq_left h).trans hl.symm) hr.symm)
    simp only [b, show 0 < k + 1 by omega, hg, dite_true, sheetMelonJumpAt, airySheetClockInverse,
      s, PNat.mk_coe, neg_div]
    rw [← ha]
    congr 2
  · -- The clipped interval on the finite prefix is a point, so its jump reads zero.
    have hg : ¬ airySheetPhysicalStart ⟨k + 1 + 1, by omega⟩ (2 * (z - y)) ≤
        rescaledMelonTime ⟨k + 1 + 1, by omega⟩ 0 := by rwa [hl, hr]
    let γ := greatestOptimizer (sheetMelonRows (sheetBrownianMelon (k + 1) B)) a
    have ha : a.val.1 = 1 := min_eq_right (le_of_not_ge h)
    have hγ : γ.val (Fin.last k) = 1 :=
      le_antisymm (γ.property.1.2 _) (ha ▸ γ.property.1.1 _)
    change (γ.val (Fin.last k) - 1) / s = b B
    simp only [b, show 0 < k + 1 by omega, hg, dite_true, dite_false, hγ, sub_self, zero_div]

local macro "closeProb(" β:term ", " x:term ", " y:term ", " z:term ", " ε:term ", " n:term ")" :
  term =>
  `(let h : ℝ := 2 * (($n + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)
    if ha : ($x - $ε) * h ≤ 1 + $y * h then
      if hb : ($x + $ε) * h ≤ 1 + $z * h then
        if hε : 0 < $ε then
          if hx : $ε < $x then
            if hyz : $y < $z then
              melonCloseDisjointProbability ($β).toMeasure $x $y $z $ε $n
                (fun i (B : SheetBrownianEnvironment) => sheetBrownianRows ($n + 1) B i)
                hyz hε hx ha hb
            else 0
          else 0
        else 0
      else 0
    else 0)

section BrownianEnvironment

variable (β : ProbabilityMeasure SheetBrownianEnvironment)
    (hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure)
    (hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)
    (h_brownian_melon_jump_fixed_rank_tight : ∀ (x : ℝ) (hx : 0 < x) (y : ℝ) (j : ℕ),
      IsTightMeasureSet (range fun n : ℕ =>
        (β.map (fun B => realJump(n, B, j, x, y, hx))).toMeasure))
    (h_ae_melon_jump_limit_asymptotic : ∀ {Ω : Type u} [MeasurableSpace Ω]
      (μ : ProbabilityMeasure Ω) (x : ℝ) (hx : 0 < x) (y : ℝ)
      (d : ℕ → ℕ) (_hd : Tendsto d atTop atTop)
      (U : ℕ → ℕ → Ω → ℝ) (_hUm : ∀ n j, Measurable (U n j))
      (_hU : ∀ n j, μ.map (U n j) = β.map (fun B => realJump(d n, B, j, x, y, hx)))
      (Z : ℕ → Ω → ℝ) (_hZm : ∀ j, Measurable (Z j))
      (_hZ : ∀ j, ∀ᵐ ω ∂μ.toMeasure, Tendsto (fun n => U n j ω) atTop (𝓝 (Z j ω))),
      ∀ᵐ ω ∂μ.toMeasure,
        Tendsto (fun j : ℕ => Z j ω / Real.sqrt (j + 1)) atTop
          (𝓝 (-1 / Real.sqrt (2 * x))) ∧
        Tendsto (fun j : ℕ => Z j ω) atTop atBot)

-- Coordinate projections of the lifted trajectory retain both the exact
-- finite jump laws and their almost sure limits.
include h_ae_melon_jump_limit_asymptotic in
private theorem real_jump_lift_asymptotic
    (x : ℝ) (hx : 0 < x) (y : ℝ) (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (Γ : ProbabilityMeasure ((ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment)))
    (hβ : ∀ n, Γ.map (fun u => u.2 n) = β)
    (hΓ : ∀ᵐ u ∂Γ.toMeasure,
      (∀ n, closeReadout (d n) x y hx (u.2 n) = u.1 (n + 1)) ∧
      Tendsto (fun n => u.1 (n + 1)) atTop (𝓝 (u.1 0))) :
    ∀ᵐ u ∂Γ.toMeasure,
      Tendsto (fun j : ℕ => (u.1 0).2.2.1 (j, ⟨1, by norm_num⟩, 0)) atTop atBot := by
  let a (j : ℕ) : SheetJumpIndex := (j, ⟨1, by norm_num⟩, 0)
  let U n j (u : (ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment)) :=
    realJump(d n, u.2 n, j, x, y, hx)
  let Z j (u : (ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment)) :=
    (u.1 0).2.2.1 (a j)
  have hUm n j : Measurable (U n j) :=
    (measurable_realJump (d n) j x y hx).comp ((measurable_pi_apply n).comp measurable_snd)
  have hZm j : Measurable (Z j) :=
    (measurable_pi_apply (a j)).comp (measurable_fst.comp
      (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply 0).comp measurable_fst))))
  have hU n j : Γ.map (U n j) = β.map (fun B => realJump(d n, B, j, x, y, hx)) := by
    rw [← hβ n]
    exact (probability_map_comp Γ ((measurable_pi_apply n).comp measurable_snd)
      (measurable_realJump (d n) j x y hx)).symm
  have hZ j : ∀ᵐ u ∂Γ.toMeasure, Tendsto (fun n => U n j u) atTop (𝓝 (Z j u)) := by
    filter_upwards [hΓ] with u hu
    have hp : Continuous (fun w : SheetJointSpace => w.2.2.1 (a j)) :=
      (continuous_apply (a j)).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
    have h := hp.continuousAt.tendsto.comp hu.2
    apply h.congr'
    exact Eventually.of_forall fun n => by
      have he := congrArg (fun w : SheetJointSpace => w.2.2.1 (a j)) (hu.1 n)
      exact he.symm
  let Γup : ProbabilityMeasure (ULift.{u} ((ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment)))
    := Γ.map ULift.up
  let Uup n j := (U n j) ∘ ULift.down
  let Zup j := (Z j) ∘ ULift.down
  have hUmup n j : Measurable (Uup n j) := (hUm n j).comp measurable_down
  have hZmup j : Measurable (Zup j) := (hZm j).comp measurable_down
  have hUup n j : Γup.map (Uup n j) = β.map (fun B => realJump(d n, B, j, x, y, hx)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Γup, ProbabilityMeasure.toMeasure_map, Measure.map_map (hUmup n j) measurable_up]
    exact congrArg ProbabilityMeasure.toMeasure (hU n j)
  have hZup j : ∀ᵐ u ∂Γup.toMeasure, Tendsto (fun n => Uup n j u) atTop (𝓝 (Zup j u)) := by
    rw [show Γup.toMeasure = Γ.toMeasure.map ULift.up from rfl]
    apply (ae_map_iff measurable_up.aemeasurable
      (measurableSet_tendsto_fun (fun n => hUmup n j) (hZmup j))).2
    exact hZ j
  have ha := h_ae_melon_jump_limit_asymptotic Γup x hx y d hd Uup hUmup hUup Zup hZmup hZup
  have ha' := ae_of_ae_map measurable_up.aemeasurable ha
  filter_upwards [ha'] with u hu
  exact hu.2

include hB hind h_brownian_melon_jump_fixed_rank_tight h_ae_melon_jump_limit_asymptotic in
/-- DOV `E:brown-path'` and `L:close-not-dj`: every actual terminal-jump limit is negative.
This uses `brownian_melon_jump_fixed_rank_tight` (DL-PROVE-DOV-MELON-JUMP-TIGHTNESS)
and `ae_melon_jump_limit_asymptotic` (DL-PROVE-DOV-MELON-JUMP-SUBSEQ-ASYMPTOTIC). -/
theorem melon_close_top_jump_every_limit_negative_of_deps
    (y z : ℝ) (hyz : y < z) (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (T : ProbabilityMeasure ℝ)
    (hT : Tendsto (fun n => β.map (fun B =>
      realJump(d n, B, 0, 2 * (z - y), 0, mul_pos (by norm_num) (sub_pos.mpr hyz)))) atTop (𝓝 T)) :
    T.toMeasure (Ici 0) = 0 := by
  let x := 2 * (z - y)
  have hx : 0 < x := mul_pos (by norm_num) (sub_pos.mpr hyz)
  -- The actual padded ensemble converges to the strictly ordered Airy law.
  let R n := β.map (sheetBrownianEnsemble n)
  have hpad n : (R n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0) := by
    exact sheetBrownianEnsemble_law β.toMeasure n (fun i B => B i) hB hind
  obtain ⟨P, hP, hstrict, _⟩ := rescaledMelon_actual_ordered_padded_path_limit R hpad
  -- Extract all ranks jointly and retain the prescribed terminal marginal.
  obtain ⟨Q, φ, hφ, hQ, hQP⟩ := real_jump_joint_subseq β x 0 hx d hd P hP
    (h_brownian_melon_jump_fixed_rank_tight x hx 0)
  let D := d ∘ φ
  have hD : Tendsto D atTop atTop := hd.comp hφ.tendsto_atTop
  have hQT := real_jump_joint_terminal β x 0 hx D Q T hQ (hT.comp hφ.tendsto_atTop)
  obtain ⟨Γ, hΓ0, hΓβ, hΓ⟩ := real_jump_joint_lift β x 0 hx D Q hQ
  have hbot := real_jump_lift_asymptotic β h_ae_melon_jump_limit_asymptotic x hx 0 D hD Γ hΓβ hΓ
  -- Intersect the interiority events before choosing the random suffix rank.
  have hintP : ∀ᵐ A ∂P.toMeasure, ∀ m (t : jumpSimplex m ⟨(-1, 0), by norm_num⟩),
      pathLength (fun i => A i.rev.val) _ t =
        lastPassage (fun i : Fin (m + 1) => A i.rev.val) ⟨(-1, 0), by norm_num⟩ →
      ∀ j, t.val j < 0 := by
    apply ae_all_iff.mpr
    intro m
    filter_upwards [airy_top_rows_optimizer_jumps_interior R hpad P hP hstrict
      (-1) 1 (by norm_num) m] with A hA
    exact fun t ht => slice_interior_on_negative_unit A m hA t ht
  let Ω := (ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment)
  let Y (u : Ω) := u.1 0
  have hY : Measurable Y := (measurable_pi_apply 0).comp measurable_fst
  have hA : Measurable (fun w : SheetJointSpace => w.2.1) := measurable_fst.comp measurable_snd
  have hmap : Γ.toMeasure.map (fun u : Ω => (Y u).2.1) = P.toMeasure := by
    have he := (probability_map_comp Γ hY hA).symm.trans (by rw [hΓ0, hQP])
    exact congrArg ProbabilityMeasure.toMeasure he
  -- Pull the Airy event back to the common trajectory and apply the suffix lemma.
  have hi := ae_of_ae_map (hA.comp hY).aemeasurable (hmap.symm ▸ hintP)
  let J (w : SheetJointSpace) := w.2.2.1 (0, ⟨1, by norm_num⟩, 0)
  have hJ : Measurable J :=
    (measurable_pi_apply _).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have htraj : ∀ᵐ u ∂Γ.toMeasure, J (Y u) < 0 := by
    filter_upwards [hΓ, hbot, hi] with u hu hb hslice
    exact trajectory_terminal_negative x hx D hD u hu hb hslice
  -- The terminal marginal transfers the almost sure strict inequality to T.
  have hterminal : Γ.toMeasure.map (J ∘ Y) = T.toMeasure := by
    have he := (probability_map_comp Γ hY hJ).symm.trans (by rw [hΓ0, hQT])
    exact congrArg ProbabilityMeasure.toMeasure he
  rw [← hterminal, Measure.map_apply (hJ.comp hY) measurableSet_Ici]
  exact measure_eq_zero_iff_ae_notMem.mpr (htraj.mono fun _ h => not_le_of_gt h)

include hB hind h_brownian_melon_jump_fixed_rank_tight h_ae_melon_jump_limit_asymptotic in
/-- DOV `L:close-not-dj`, `E:close-not-dj`: the actual nearby paths have a
vanishing iterated disjointness probability by `melon_close_path_iterated_probability_limit`.
This uses `brownian_melon_jump_fixed_rank_tight` (DL-PROVE-DOV-MELON-JUMP-TIGHTNESS)
and `ae_melon_jump_limit_asymptotic` (DL-PROVE-DOV-MELON-JUMP-SUBSEQ-ASYMPTOTIC). -/
theorem brownian_melon_close_path_iterated_probability_limit_of_deps
    (x : ℝ) (hx : 0 < x) (y z : ℝ) (hyz : y < z) :
    Tendsto (fun ε : ℝ => Filter.limsup (fun n : ℕ =>
      closeProb(β, x, y, z, ε, n)) atTop) (𝓝[>] 0) (𝓝 0) := by
  let B (k : ℕ) (i : Fin (k + 2)) (ω : SheetBrownianEnvironment) := sheetBrownianRows (k + 1) ω i
  have hrows k i : IsTwoSidedBrownianReal (B k i) β.toMeasure := hB _
  have hindrows k : iIndepFun (B k) β.toMeasure :=
    hind.precomp (g := fun i : Fin (k + 2) => -(i.val : ℤ))
      (fun _ _ h => Fin.ext (by exact_mod_cast neg_injective h))
  have hstart : 0 < 2 * (z - y) := mul_pos (by norm_num) (sub_pos.mpr hyz)
  let P (n : ℕ) := β.map (fun ω => realJump(n, ω, 0, 2 * (z - y), 0,
    mul_pos (by norm_num) (sub_pos.mpr hyz)))
  refine (melon_close_path_iterated_probability_limit β.toMeasure x y z hx hyz B hrows hindrows ?_
    ?_).congr' ?_
  · -- Fixed-rank tightness gives compact closure for the size-shifted jump laws.
    have hc : IsCompact (closure (range (fun k => P (k + 1)))) := by
      apply isCompact_closure_of_isTightMeasureSet
      apply (h_brownian_melon_jump_fixed_rank_tight _ hstart 0 0).subset
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k + 1, rfl⟩
    convert hc using 3
    funext k
    apply ProbabilityMeasure.toMeasure_injective
    simpa only [Measure.coe_toProbabilityMeasure, P, show 0 < k + 1 by omega, dite_true, B,
      sheetBrownianMelon] using close_law_eq β y z hyz k
  · -- Every convergent cofinal sequence still has the actual rank-zero law.
    intro f T hf hT
    apply melon_close_top_jump_every_limit_negative_of_deps β hB hind
      h_brownian_melon_jump_fixed_rank_tight h_ae_melon_jump_limit_asymptotic y z hyz
      ((fun k => k + 1) ∘ f) ((tendsto_add_atTop_nat 1).comp hf) T
    apply hT.congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    simpa only [Measure.coe_toProbabilityMeasure, Function.comp_apply, show 0 < f n + 1 by omega,
      dite_true, B,
      sheetMelonRows, sheetBrownianMelon, ContinuousMap.comp] using close_law_eq β y z hyz (f n)
  · -- At small spacings the admissible rank tail gives the same limsup.
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hx)] with ε hε hεx
    apply Filter.limsup_congr
    filter_upwards [eventually_melonCloseDisjointProbability_eq β.toMeasure x y z ε hyz hε hεx B]
      with n hn
    obtain ⟨ha, hb, heq⟩ := hn
    have hpos : 0 < ε := hε
    exact heq.trans (by simp only [ha, hb, hpos, hεx, hyz, dite_true, B])

end BrownianEnvironment
end
end PathLaws.DL
