/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetBrownianMarginals
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetStationarity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetCoupledIncrements
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetLawUniqueness

/-! # Airy sheet actual coupling -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace PathLaws.DL

/-- DOV `D:airy-sheet` (i): a limit of the literal preliminary-sheet laws is
stationary under diagonal shifts, by `preliminaryAirySheet_limit_diagonal_stationary`. -/
theorem preliminaryAirySheet_actual_limit_stationary
    (β : ProbabilityMeasure SheetBrownianEnvironment)
    (hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure)
    (hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)
    (φ : ℕ → ℕ) (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hσ : Tendsto (fun n => β.map (fun B => preliminaryAirySheet (sheetBrownianRows (φ n) B)))
      atTop (𝓝 σ)) :
    ∀ c : ℝ, σ.toMeasure.map (airySheet_diagonalShift c) = σ.toMeasure := by
  intro c
  apply preliminaryAirySheet_limit_diagonal_stationary β.toMeasure
    (fun j B => B j) hB hind
    (fun n => β.map (fun B => preliminaryAirySheet (sheetBrownianRows n B)))
  · intro n
    rw [ProbabilityMeasure.toMeasure_map]
    rfl
  · exact hσ

/-- DOV `L:sheet-lem`, property 1: the finite zero-row identity passes to
the continuous sheet and line limits at every real endpoint. -/
theorem sheetBrownian_trajectory_zero_row
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (u : (ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment))
    (hu : ∀ n, sheetBrownianJointReadout (d n) (u.2 n) = u.1 (n + 1))
    (ht : Tendsto (fun n => u.1 (n + 1)) atTop (𝓝 (u.1 0))) :
    ∀ y : ℝ, (u.1 0).1 (0, y) = (u.1 0).2.1 0 y := by
  intro y
  -- Project the common convergence to the two scalar evaluations.
  have hs := ((continuous_eval_const (0, y)).comp continuous_fst).continuousAt.tendsto.comp ht
  have hl := ((continuous_eval_const y).comp ((continuous_apply 0).comp
    (continuous_fst.comp continuous_snd))).continuousAt.tendsto.comp ht
  apply tendsto_nhds_unique_of_eventuallyEq hs hl
  -- The finite identity holds once the physical clock is nonnegative.
  filter_upwards [hd.eventually (sheetBrownian_time_guard y)] with n hn
  simpa only [Function.comp_apply, ← hu n] using sheetBrownianJointReadout_zero_row (d n) (u.2 n) y
    hn

/-- DOV `D:airy-sheet` (ii): ordered endpoint differences at every
sufficiently large level imply the offset identity for all endpoint orders. -/
theorem airySheet_offset_of_ordered_levels
    (L : PathLaws.BrownianBridgeGibbs.LineEnsemble) (S : C(ℝ × ℝ, ℝ))
    (x : ℝ) (y z : ℚ) (hx : 0 < x)
    (hordered : ∀ a b : ℚ, a < b →
      ∀ᶠ j : ℕ in atTop, ∃
        (ha : -Real.sqrt (((j + 1 : ℕ) : ℝ) / (2 * x)) ≤ a)
        (hb : -Real.sqrt (((j + 1 : ℕ) : ℝ) / (2 * x)) ≤ b),
        airySheetLevelDifference j x a b hx ha hb L = S (x, b) - S (x, a)) :
    ∀ᶠ j : ℕ in atTop, airySheetOffsetDifference x y z hx j L = S (x, z) - S (x, y) := by
  -- Pull the ordered result back along this pair’s cofinal offset.
  by_cases hyz : y < z
  · filter_upwards [(tendsto_add_atTop_nat (airySheetLevelOffset x y z hx)).eventually
      (hordered y z hyz)] with j hj
    obtain ⟨hy, hz, heq⟩ := hj
    simpa only [airySheetOffsetDifference, Nat.add_comm] using heq
  · by_cases hzy : z < y
    · filter_upwards [(tendsto_add_atTop_nat (airySheetLevelOffset x y z hx)).eventually
        (hordered z y hzy)] with j hj
      rw [Nat.add_comm j (airySheetLevelOffset x y z hx)] at hj
      obtain ⟨hz, hy, heq⟩ := hj
      change airySheetLevelDifference _ _ _ _ _ _ _ _ = _
      unfold airySheetLevelDifference at *
      linarith
    · have heq : y = z := le_antisymm (le_of_not_gt hzy) (le_of_not_gt hyz)
      subst z
      filter_upwards [] with j
      simp [airySheetOffsetDifference, airySheetLevelDifference]

/-- DOV `E:pi-tt`: every fixed jump coordinate converges along the same
joint trajectory, by continuity of the product projections. -/
theorem sheetBrownian_trajectory_jump_tendsto
    (u : (ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment))
    (ht : Tendsto (fun n => u.1 (n + 1)) atTop (𝓝 (u.1 0)))
    (a : SheetJumpIndex) :
    Tendsto (fun n => (u.1 (n + 1)).2.2.1 a) atTop (𝓝 ((u.1 0).2.2.1 a)) := by
  exact ((continuous_apply a).comp (continuous_fst.comp
    (continuous_snd.comp continuous_snd))).continuousAt.tendsto.comp ht

/-- DOV `E:asym-Z`: normalization by `√(j + 1)` and by `√j`
have the same large-rank limit. -/
theorem airySheet_jump_normalization (Z : ℕ → ℝ) (c : ℝ)
    (hZ : Tendsto (fun j : ℕ => Z j / Real.sqrt (j + 1)) atTop (𝓝 c)) :
    Tendsto (fun j : ℕ => Z j / Real.sqrt j) atTop (𝓝 c) := by
  -- The ratio of the two normalizers tends to one.
  have hi : Tendsto (fun j : ℕ => (1 : ℝ) / j) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
        Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop))
  have hr : Tendsto (fun j : ℕ => Real.sqrt (1 + 1 / (j : ℝ))) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hi).sqrt
  have hp := hZ.mul hr
  have heq : (fun j : ℕ => Z j / Real.sqrt j) =ᶠ[atTop]
      (fun j : ℕ => (Z j / Real.sqrt (j + 1)) * Real.sqrt (1 + 1 / (j : ℝ))) := by
    filter_upwards [eventually_gt_atTop 0] with j hj
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj
    have hs : Real.sqrt (1 + 1 / (j : ℝ)) =
        Real.sqrt ((j : ℝ) + 1) / Real.sqrt j := by
      rw [← Real.sqrt_div (by positivity : 0 ≤ (j : ℝ) + 1)]
      congr 1
      field_simp
    rw [hs]
    have hn : Real.sqrt ((j : ℝ) + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
    field_simp
  simpa only [mul_one] using (hp.congr' heq.symm)

/-- DOV `E:pi-tt`: after fixing the three source points, one size
cutoff makes all three physical windows valid along the cofinal sequence. -/
theorem sheetBrownian_trajectory_window_cutoff
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (x : Fin 3 → ℝ) (y z : ℝ) :
    ∃ M : ℕ, ∀ i : Fin 3, ∀ m : ℕ,
      airySheetPhysicalStart ⟨d (m + M) + 1, Nat.succ_pos _⟩ (x i) ≤
        rescaledMelonTime ⟨d (m + M) + 1, Nat.succ_pos _⟩ (airySheetSourceEnd y z i) := by
  -- Intersect the three eventual window guards before choosing the cutoff.
  have he : ∀ᶠ n : ℕ in atTop, ∀ i : Fin 3,
      airySheetPhysicalStart ⟨d n + 1, Nat.succ_pos _⟩ (x i) ≤
        rescaledMelonTime ⟨d n + 1, Nat.succ_pos _⟩ (airySheetSourceEnd y z i) := by
    exact Filter.eventually_all.2 (fun i => hd.eventually
      (eventually_sheetMelonWindow (x i) (airySheetSourceEnd y z i)))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 he
  exact ⟨M, fun i m => hM (m + M) (Nat.le_add_left M m) i⟩

/-- DOV `E:pi-tt`: a rational jump readout agrees with the jump used
in the coupled-window construction when their endpoints agree, by
`sheetMelonJumpReadout_eq_coupledJumps`. -/
theorem sheetBrownian_coupled_jump_readout
    (n : ℕ → ℕ) (w : ∀ m, Fin (n m + 1) → NonnegativePath)
    (x : Fin 3 → ℝ) (y z : ℝ)
    (hx : ∀ i, 0 < x i)
    (hwindow : ∀ i m, airySheetPhysicalStart (coupledSize n m) (x i) ≤
      rescaledMelonTime (coupledSize n m) (airySheetSourceEnd y z i))
    (i : Fin 3) (m j : ℕ) (hj : j < n m)
    (a : {q : ℚ // 0 < q}) (b : ℚ)
    (ha : (a.val : ℝ) = x i) (hb : (b : ℝ) = airySheetSourceEnd y z i) :
    sheetMelonJumpReadout (n m) (w m) (j, a, b) =
      airySheetClockInverse (coupledSize n m)
        ((coupledJumps n w x y z hwindow i m).val (⟨j, hj⟩ : Fin (n m)).rev) := by
  -- Both intervals have the same two endpoints and hence the same optimizer.
  have hg : airySheetPhysicalStart (coupledSize n m) (a.val : ℝ) ≤
      rescaledMelonTime (coupledSize n m) (b : ℝ) := by
    simpa only [ha, hb] using hwindow i m
  apply sheetMelonJumpReadout_eq_coupledJumps n w x y z hwindow i m (j, a, b) hj hg
  · apply Subtype.ext
    simp only [coupledWindow, ha, hb]
  · change 0 ≤ airySheetPhysicalStart (coupledSize n m) (x i)
    unfold airySheetPhysicalStart
    have := hx i
    positivity


private theorem ordered_increments_on_trajectory
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (u : (ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment))
    (hu : ∀ n, sheetBrownianJointReadout (d n) (u.2 n) = u.1 (n + 1))
    (ht : Tendsto (fun n => u.1 (n + 1)) atTop (𝓝 (u.1 0)))
    (hZ : ∀ (x : {x : ℚ // 0 < x}) (y : ℚ),
      Tendsto (fun j : ℕ => (u.1 0).2.2.1 (j, x, y) / Real.sqrt (j + 1)) atTop
        (𝓝 (-1 / Real.sqrt (2 * (x.val : ℝ)))))
    (hm : ∀ (x : {x : ℚ // 0 < x}) (y z : ℚ), y < z →
      ∃ a : SheetMeetingIndex, a.val.1 = x.val ∧ a.val.2.1 = y ∧ a.val.2.2.1 = z ∧
        ∀ᶠ n : ℕ in atTop, (sheetBrownianJointReadout (d n) (u.2 n)).2.2.2 a = true)
    (p : {x : ℚ // 0 < x}) (y z : ℚ) (hyz : y < z) :
    ∀ᶠ j : ℕ in atTop, ∃
      (hy : -Real.sqrt (((j + 1 : ℕ) : ℝ) / (2 * (p.val : ℝ))) ≤ y)
      (hz : -Real.sqrt (((j + 1 : ℕ) : ℝ) / (2 * (p.val : ℝ))) ≤ z),
      airySheetLevelDifference j p y z (by exact_mod_cast p.property) hy hz (u.1 0).2.1 =
        (u.1 0).1 (p, z) - (u.1 0).1 (p, y) := by
  classical
  -- Fix the outer spacing before selecting the size tail.
  obtain ⟨a, ha, hay, haz, hmeeting⟩ := hm p y z hyz
  let δ : ℚ := (a.val.2.2.2 : ℚ)⁻¹
  have hδ : 0 < δ := by
    dsimp [δ]
    exact inv_pos.mpr (by exact_mod_cast a.property.2.2.1)
  have hleft : 0 < p.val - δ := by
    have h := a.property.2.2.2
    rw [ha] at h
    exact sub_pos.mpr h
  let q : Fin 3 → {x : ℚ // 0 < x} :=
    ![⟨p.val - δ, hleft⟩, p, ⟨p.val + δ, add_pos p.property hδ⟩]
  let x : Fin 3 → ℝ := fun i => (q i).val
  let b : Fin 3 → ℚ := ![y, y, z]
  have hx : ∀ i, 0 < x i := by
    intro i
    change 0 < ((q i).val : ℝ)
    exact_mod_cast (q i).property
  have h01 : x 0 < x 1 := by
    dsimp [x, q]
    exact_mod_cast (sub_lt_self p.val hδ)
  have h12 : x 1 < x 2 := by
    dsimp [x, q]
    exact_mod_cast (lt_add_of_pos_right p.val hδ)
  have hyzr : (y : ℝ) < z := by exact_mod_cast hyz
  -- Shift once, so all three physical windows are valid for every size.
  obtain ⟨M, hwindow⟩ := sheetBrownian_trajectory_window_cutoff d hd x y z
  let n : ℕ → ℕ := fun m => d (m + M)
  let w : ∀ m, Fin (n m + 1) → NonnegativePath :=
    fun m => sheetBrownianMelon (n m) (u.2 (m + M))
  let F : ℕ → PathLaws.BrownianBridgeGibbs.LineEnsemble :=
    fun m => sheetBrownianEnsemble (n m) (u.2 (m + M))
  let J : Fin 3 → ℕ → ℕ → ℝ := fun i m j => sheetMelonJumpReadout (n m) (w m) (j, q i, b i)
  let Z : Fin 3 → ℕ → ℝ := fun i j => (u.1 0).2.2.1 (j, q i, b i)
  have hn : Tendsto n atTop atTop := hd.comp (tendsto_add_atTop_nat M)
  have hw : ∀ i m, airySheetPhysicalStart (coupledSize n m) (x i) ≤
      rescaledMelonTime (coupledSize n m) (airySheetSourceEnd y z i) := hwindow
  have hends (i : Fin 3) : ((b i : ℚ) : ℝ) = airySheetSourceEnd y z i := by
    fin_cases i <;> simp [b, airySheetSourceEnd]
  -- Identify the finite jumps with the literal rational-coordinate readouts.
  have hjump : ∀ i m j (hj : j < n m),
      J i m j = airySheetClockInverse (coupledSize n m)
        ((coupledJumps n w x y z hw i m).val (⟨j, hj⟩ : Fin (n m)).rev) := by
    intro i m j hj
    exact sheetBrownian_coupled_jump_readout n w x y z hx hw i m j hj (q i) (b i) rfl (hends i)
  have hjumpLim : ∀ i j, Tendsto (fun m => J i m j) atTop (𝓝 (Z i j)) := by
    intro i j
    have h := (sheetBrownian_trajectory_jump_tendsto u ht (j, q i, b i)).comp
      (tendsto_add_atTop_nat M)
    simpa [J, Z, n, w, ← hu, sheetBrownianJointReadout, Function.comp_def] using h
  have hasym : ∀ i, Tendsto (fun k => Z i k / Real.sqrt k) atTop
      (𝓝 (-1 / Real.sqrt (2 * x i))) := by
    intro i
    exact airySheet_jump_normalization _ _ (hZ (q i) (b i))
  -- The fixed meeting label supplies a common occupied point on the size tail.
  have hmeet : ∀ᶠ m in atTop, ∃ R row,
      pathOccupies 0 (Fin.last (n m)) (coupledWindow n x y z hw 0 m)
        (coupledJumps n w x y z hw 0 m) R row ∧
      pathOccupies 0 (Fin.last (n m)) (coupledWindow n x y z hw 2 m)
        (coupledJumps n w x y z hw 2 m) R row := by
    have h0 : x 0 = (a.val.1 : ℝ) - (a.val.2.2.2 : ℝ)⁻¹ := by
      simp [x, q, δ, ha]
    have h2 : x 2 = (a.val.1 : ℝ) + (a.val.2.2.2 : ℝ)⁻¹ := by
      simp [x, q, δ, ha]
    have hmy : (y : ℝ) = (a.val.2.1 : ℝ) := by rw [hay]
    have hmz : (z : ℝ) = (a.val.2.2.1 : ℝ) := by rw [haz]
    have hselect := eventually_coupledJumps_meet_of_sheetMelonMeetingReadout
      n hn w x y z hw a h0 h2 hmy hmz
    have hread := (tendsto_add_atTop_nat M).eventually hmeeting
    filter_upwards [hselect, hread] with m hs hr
    apply hs
    simpa [n, w, sheetBrownianJointReadout] using hr
  -- Project the lifted convergence to the line rows and finite sheet difference.
  have hrows : ∀ m (i : Fin (n m + 1)), F m i.val =
      rescaledBrownianMelonRow (coupledSize n m) (w m i) := by
    intro m i
    exact sheetBrownianEnsemble_valid _ _ i
  have hprofiles : ∀ i, Tendsto (fun m => F m i) atTop (𝓝 ((u.1 0).2.1 i)) := by
    intro i
    have h := ((continuous_apply i).comp (continuous_fst.comp
      continuous_snd)).continuousAt.tendsto.comp ht
    have h := h.comp (tendsto_add_atTop_nat M)
    simpa [F, n, ← hu, sheetBrownianJointReadout, Function.comp_def] using h
  have hsheet : Tendsto (coupledIncrement n w x y z hyzr hw hx) atTop
      (𝓝 ((u.1 0).1 (x 1, z) - (u.1 0).1 (x 1, y))) := by
    have hs := (((continuous_eval_const (x 1, (z : ℝ))).comp continuous_fst).sub
      ((continuous_eval_const (x 1, (y : ℝ))).comp continuous_fst)).continuousAt.tendsto.comp ht
    have hs := hs.comp (tendsto_add_atTop_nat M)
    apply hs.congr'
    filter_upwards [] with m
    have hs0 : 0 ≤ airySheetPhysicalStart (coupledSize n m) (x 1) := by
      unfold airySheetPhysicalStart
      have := hx 1
      positivity
    have hsz := (hw 1 m).trans (rescaledMelonTime_strictMono _ hyzr).le
    have he := sheetBrownianJointReadout_increment (n m) (u.2 (m + M))
      (x 1) y z hs0 (hw 1 m) hsz
    simpa [coupledIncrement, coupledSize, n, w, ← hu, Function.comp_def] using he
  -- The accepted cancellation theorem now gives every sufficiently large level.
  have h := eventually_airy_sheet_coupled_increments n hn w x y z hx h01 h12 hyzr hw
    J Z hjump hjumpLim hasym hmeet F hrows (u.1 0).2.1 (u.1 0).1 hprofiles hsheet
  filter_upwards [h] with j hj
  obtain ⟨hy, hz, heq⟩ := hj
  exact ⟨hy, hz, heq.symm⟩


/-- DOV `L:sheet-lem`, conditional on the parallel results
`sheetBrownianJointLaw_exists_subseq` and `sheetBrownianJointLaw_ae_lift`
(DL-PROVE-DOV-SHEET-ACTUAL-JOINT-LIMIT),
`ae_sheet_melon_jump_limit_asymptotic`
(DL-PROVE-DOV-MELON-JUMP-SUBSEQ-ASYMPTOTIC), and
`ae_sheet_melon_eventually_meeting` (DL-PROVE-DOV-SHEET-ACTUAL-MEETING). -/
theorem airySheetLaw_of_preliminary_subseq_of_deps
    (β : ProbabilityMeasure SheetBrownianEnvironment)
    (hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure)
    (hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)
    (h_sheetBrownianJointLaw_exists_subseq :
      ∀ (P : ProbabilityMeasure PathLaws.BrownianBridgeGibbs.LineEnsemble),
      Tendsto (fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0)) atTop (𝓝 P) →
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)),
      Tendsto (fun n => β.map (fun B => preliminaryAirySheet (sheetBrownianRows (φ n) B))) atTop (𝓝
        σ) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ Q : ProbabilityMeasure SheetJointSpace,
        Tendsto (fun n => β.map (sheetBrownianJointReadout (φ (ψ n)))) atTop (𝓝 Q) ∧
        Q.map Prod.fst = σ ∧ Q.map (fun q => q.2.1) = P)
    (h_sheetBrownianJointLaw_ae_lift :
      ∀ (d : ℕ → ℕ) (Q : ProbabilityMeasure SheetJointSpace),
      Tendsto (fun n => β.map (sheetBrownianJointReadout (d n))) atTop (𝓝 Q) →
      ∃ Γ : ProbabilityMeasure ((ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment)),
        Γ.map (fun u => u.1 0) = Q ∧ (∀ n, Γ.map (fun u => u.2 n) = β) ∧
        ∀ᵐ u ∂Γ.toMeasure,
          (∀ n, sheetBrownianJointReadout (d n) (u.2 n) = u.1 (n + 1)) ∧
          Tendsto (fun n => u.1 (n + 1)) atTop (𝓝 (u.1 0)))
    (h_ae_sheet_melon_jump_limit_asymptotic :
      ∀ (d : ℕ → ℕ), Tendsto d atTop atTop →
      ∀ (Γ : ProbabilityMeasure ((ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment))),
      (∀ n, Γ.map (fun u => u.2 n) = β) →
      (∀ᵐ u ∂Γ.toMeasure,
        (∀ n, sheetBrownianJointReadout (d n) (u.2 n) = u.1 (n + 1)) ∧
        Tendsto (fun n => u.1 (n + 1)) atTop (𝓝 (u.1 0))) →
      ∀ᵐ u ∂Γ.toMeasure, ∀ (x : {x : ℚ // 0 < x}) (y : ℚ),
        Tendsto (fun j : ℕ => (u.1 0).2.2.1 (j, x, y) / Real.sqrt (j + 1)) atTop
          (𝓝 (-1 / Real.sqrt (2 * (x.val : ℝ)))))
    (h_ae_sheet_melon_eventually_meeting :
      ∀ (d : ℕ → ℕ), Tendsto d atTop atTop →
      ∀ (Γ : ProbabilityMeasure ((ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment))),
      (∀ n, Γ.map (fun u => u.2 n) = β) →
      (∀ᵐ u ∂Γ.toMeasure,
        (∀ n, sheetBrownianJointReadout (d n) (u.2 n) = u.1 (n + 1)) ∧
        Tendsto (fun n => u.1 (n + 1)) atTop (𝓝 (u.1 0))) →
      ∀ᵐ u ∂Γ.toMeasure, ∀ (x : {x : ℚ // 0 < x}) (y z : ℚ), y < z →
        ∃ a : SheetMeetingIndex, a.val.1 = x.val ∧ a.val.2.1 = y ∧ a.val.2.2.1 = z ∧
          ∀ᶠ n : ℕ in atTop, (sheetBrownianJointReadout (d n) (u.2 n)).2.2.2 a = true)
    (P : ProbabilityMeasure PathLaws.BrownianBridgeGibbs.LineEnsemble)
    (hP : Tendsto (fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
      (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0)) atTop (𝓝 P))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hσ : Tendsto (fun n => β.map (fun B => preliminaryAirySheet (sheetBrownianRows (φ n) B)))
      atTop (𝓝 σ)) : IsAirySheetLaw P σ := by
  classical
  refine ⟨preliminaryAirySheet_actual_limit_stationary β hB hind φ σ hσ, ?_⟩
  -- Extract and lift the joint limit while preserving both prescribed marginals.
  obtain ⟨ψ, hψ, Q, hQ, hQsheet, hQline⟩ :=
    h_sheetBrownianJointLaw_exists_subseq P hP φ hφ σ hσ
  let d := φ ∘ ψ
  have hd : Tendsto d atTop atTop := (hφ.comp hψ).tendsto_atTop
  obtain ⟨Γ, hΓQ, hΓβ, hΓ⟩ := h_sheetBrownianJointLaw_ae_lift d Q hQ
  have hZ := h_ae_sheet_melon_jump_limit_asymptotic d hd Γ hΓβ hΓ
  have hm := h_ae_sheet_melon_eventually_meeting d hd Γ hΓβ hΓ
  -- The tuple of the limiting line ensemble and sheet is the required coupling.
  let T := fun u : (ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment) =>
    ((u.1 0).2.1, (u.1 0).1)
  let π := Γ.map T
  have hT : Measurable T := by fun_prop
  refine ⟨π, ?_, ?_, ?_⟩
  · have he : π.map Prod.fst = (Γ.map (fun u => u.1 0)).map (fun q => q.2.1) := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [π, ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map measurable_fst hT,
        Measure.map_map (show Measurable (fun q : SheetJointSpace => q.2.1) from
          measurable_fst.comp measurable_snd)
          (show Measurable (fun u : (ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment) => u.1 0)
            from
            (measurable_pi_apply 0).comp measurable_fst)]
      rfl
    rw [he, hΓQ, hQline]
  · have he : π.map Prod.snd = (Γ.map (fun u => u.1 0)).map Prod.fst := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [π, ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map measurable_snd hT,
        Measure.map_map measurable_fst
          (show Measurable (fun u : (ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment) => u.1 0)
            from
            (measurable_pi_apply 0).comp measurable_fst)]
      rfl
    rw [he, hΓQ, hQsheet]
  · have hzero : MeasurableSet {w : PathLaws.BrownianBridgeGibbs.LineEnsemble × C(ℝ × ℝ, ℝ) |
        ∀ y : ℝ, w.2 (0, y) = w.1 0 y} := by
      apply IsClosed.measurableSet
      simp only [Set.ofPred_forall]
      apply isClosed_iInter
      intro y
      exact isClosed_eq ((continuous_eval_const (0, y)).comp continuous_snd)
        ((continuous_eval_const y).comp ((continuous_apply 0).comp continuous_fst))
    have hdiff : MeasurableSet {w : PathLaws.BrownianBridgeGibbs.LineEnsemble × C(ℝ × ℝ, ℝ) |
        ∀ p : {x : ℚ // 0 < x} × ℚ × ℚ, ∀ᶠ j : ℕ in atTop,
          airySheetOffsetDifference p.1 p.2.1 p.2.2 (by exact_mod_cast p.1.property) j w.1 =
            w.2 (p.1, p.2.2) - w.2 (p.1, p.2.1)} := by
      simp only [Filter.eventually_atTop, Set.ofPred_forall, Set.ofPred_exists]
      apply MeasurableSet.iInter
      intro p
      apply MeasurableSet.iUnion
      intro n
      apply MeasurableSet.iInter
      intro j
      apply MeasurableSet.iInter
      intro _
      exact measurableSet_eq_fun ((measurable_airySheetOffsetDifference _ _ _ _ _).comp
        measurable_fst)
        (((ContinuousMap.measurable_eval _).comp measurable_snd).sub
          ((ContinuousMap.measurable_eval _).comp measurable_snd))
    change ∀ᵐ w ∂Γ.toMeasure.map T, _
    apply (ae_map_iff hT.aemeasurable (hzero.inter hdiff)).2
    filter_upwards [hΓ, hZ, hm] with u hu hz hmeeting
    constructor
    · exact sheetBrownian_trajectory_zero_row d hd u hu.1 hu.2
    · intro p
      apply airySheet_offset_of_ordered_levels _ _ p.1 p.2.1 p.2.2
        (by exact_mod_cast p.1.property)
      intro y z hyz
      exact ordered_increments_on_trajectory d hd u hu.1 hu.2 hz hmeeting p.1 y z hyz

end PathLaws.DL
