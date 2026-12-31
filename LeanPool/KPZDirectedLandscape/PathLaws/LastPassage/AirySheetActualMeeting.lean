/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetBrownianJointReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryClosePathCouplingSelection
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.MelonClosePathProbabilityLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FinitePathCode

/-! # Airy sheet actual meeting -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace PathLaws.DL

/-- The complement of completed-graph meeting forces the actual greatest paths
to be adjacent-disjoint, by `jump_tuple_has_path` and
`not_adjacentDisjoint_implies_greatestOptimizerMeeting` (DOV L:close-not-dj). -/
private theorem not_meeting_implies_adjacentDisjoint {N : ℕ} (w : Fin (N + 1) → NonnegativePath)
    (a b : TimeInterval) (ha : a.val.1 ≤ b.val.1) (hb : a.val.2 ≤ b.val.2)
    (h : sheetMelonRows w ∉ greatestOptimizerMeeting 0 (Fin.last N) (by simp) a b) :
    ∃ (p : Path N (N + 1) a) (q : Path N (N + 1) b),
      HasJumpTimes p (greatestOptimizer (sheetMelonRows w) a) ∧
      HasJumpTimes q (greatestOptimizer (sheetMelonRows w) b) ∧ AdjacentDisjoint p q := by
  -- Realize the two optimizer tuples by actual paths.
  obtain ⟨p, hp⟩ := jump_tuple_has_path (N + 1) (greatestOptimizer (sheetMelonRows w) a)
  obtain ⟨q, hq⟩ := jump_tuple_has_path (N + 1) (greatestOptimizer (sheetMelonRows w) b)
  refine ⟨p, q, hp, hq, ?_⟩
  -- Non-disjointness would give the forbidden completed-graph meeting.
  by_contra hd
  apply h
  apply not_adjacentDisjoint_implies_greatestOptimizerMeeting
    (sheetMelonRows w) 0 (Fin.last N) (by simp) a b ha hb p q
  · simpa [sheetMelonRows_fullSlice] using hp
  · simpa [sheetMelonRows_fullSlice] using hq
  · exact hd

/-- The false meeting readout forces disjoint greatest paths on the two guarded
windows, by `eventually_sheetMelonMeetingReadout` and
`not_meeting_implies_adjacentDisjoint` (DOV L:close-not-dj). -/
private theorem eventually_false_meeting_has_disjoint_paths (a : SheetMeetingIndex) :
    ∀ᶠ n : ℕ in atTop, ∃
      (hg₁ : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩
        ((a.val.1 : ℝ) - (a.val.2.2.2 : ℝ)⁻¹) ≤
          rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (a.val.2.1 : ℝ))
      (hg₂ : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩
        ((a.val.1 : ℝ) + (a.val.2.2.2 : ℝ)⁻¹) ≤
          rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (a.val.2.2.1 : ℝ)),
      ∀ w : Fin (n + 1) → NonnegativePath,
        sheetMelonMeetingReadout n w a = false →
        ∃ (p : Path n (n + 1) ⟨(airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩
          ((a.val.1 : ℝ) - (a.val.2.2.2 : ℝ)⁻¹),
          rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (a.val.2.1 : ℝ)), hg₁⟩)
          (q : Path n (n + 1) ⟨(airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩
          ((a.val.1 : ℝ) + (a.val.2.2.2 : ℝ)⁻¹),
          rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (a.val.2.2.1 : ℝ)), hg₂⟩),
          HasJumpTimes p (greatestOptimizer (sheetMelonRows w) _) ∧
          HasJumpTimes q (greatestOptimizer (sheetMelonRows w) _) ∧ AdjacentDisjoint p q := by
  -- The readout is literal completed-graph membership on guarded windows.
  filter_upwards [eventually_sheetMelonMeetingReadout a] with n hn
  obtain ⟨hg₁, hg₂, ha, hb, hread⟩ := hn
  refine ⟨hg₁, hg₂, ?_⟩
  intro w hw
  have hnot : w ∉ sheetMelonMeetingAt
      ⟨(airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩
        ((a.val.1 : ℝ) - (a.val.2.2.2 : ℝ)⁻¹),
        rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (a.val.2.1 : ℝ)), hg₁⟩
      ⟨(airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩
        ((a.val.1 : ℝ) + (a.val.2.2.2 : ℝ)⁻¹),
        rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (a.val.2.2.1 : ℝ)), hg₂⟩ ha hb := by
    intro hm
    have ht := (hread w).2 hm
    rw [hw] at ht
    contradiction
  -- Positive scale orders the two starts and preserves the terminal order.
  have hstart : airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩
      ((a.val.1 : ℝ) - (a.val.2.2.2 : ℝ)⁻¹) ≤
      airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩
      ((a.val.1 : ℝ) + (a.val.2.2.2 : ℝ)⁻¹) := by
    unfold airySheetPhysicalStart
    have hm : (0 : ℝ) ≤ (a.val.2.2.2 : ℝ)⁻¹ := by positivity
    have hs : 0 ≤ ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) hs
  have hend : rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (a.val.2.1 : ℝ) ≤
      rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (a.val.2.2.1 : ℝ) := by
    have hyz : (a.val.2.1 : ℝ) < (a.val.2.2.1 : ℝ) := by exact_mod_cast a.property.2.1
    exact (rescaledMelonTime_strictMono ⟨n + 1, Nat.succ_pos n⟩ hyz).le
  exact not_meeting_implies_adjacentDisjoint w _ _ hstart hend hnot


local notation "jointLaw(" law ")" => (fun n : ℕ =>
  ProbabilityMeasure.map law (sheetBrownianJointReadout n))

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

private theorem continuous_sheetMeetingCoordinate (a : SheetMeetingIndex) :
    Continuous (fun q : SheetJointSpace => q.2.2.2 a) :=
  (continuous_apply a).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))

private theorem eventually_sheetMeeting_failure_le_closeProb
    (β : ProbabilityMeasure SheetBrownianEnvironment) (a : SheetMeetingIndex) :
    ∀ᶠ k : ℕ in atTop, (jointLaw(β) (k + 1)).toMeasure {q | q.2.2.2 a = false} ≤
      closeProb(β, (a.val.1 : ℝ), (a.val.2.1 : ℝ), (a.val.2.2.1 : ℝ), (a.val.2.2.2 : ℝ)⁻¹, k) := by
  -- The close-path probability at k uses k+2 rows, the readout at k+1.
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (eventually_false_meeting_has_disjoint_paths a)] with k hk
  obtain ⟨hg₁, hg₂, hpaths⟩ := hk
  let x : ℝ := a.val.1
  let y : ℝ := a.val.2.1
  let z : ℝ := a.val.2.2.1
  let ε : ℝ := (a.val.2.2.2 : ℝ)⁻¹
  let h : ℝ := 2 * ((k + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)
  let N : ℕ+ := ⟨k + 1 + 1, Nat.succ_pos (k + 1)⟩
  -- Match the guarded windows using the same physical scale.
  have hstart (u : ℝ) : airySheetPhysicalStart N u = u * h := by
    change 2 * u * ((k + 2 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) = u * h
    dsimp [h]
    simp only [mul_assoc, mul_comm (2 : ℝ) u, neg_div]
  have hend (u : ℝ) : rescaledMelonTime N u = 1 + u * h := by
    change 1 + 2 * u * ((k + 2 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) = 1 + u * h
    dsimp [h]
    simp only [mul_assoc, mul_comm (2 : ℝ) u, neg_div]
  have ha : (x - ε) * h ≤ 1 + y * h := by
    rw [← hstart, ← hend]
    exact hg₁
  have hb : (x + ε) * h ≤ 1 + z * h := by
    rw [← hstart, ← hend]
    exact hg₂
  have hε : 0 < ε := by
    dsimp [ε]
    exact inv_pos.mpr (by exact_mod_cast a.property.2.2.1)
  have hεx : ε < x := by
    have hcast : (((a.val.2.2.2 : ℚ)⁻¹ : ℚ) : ℝ) < (a.val.1 : ℝ) :=
      (Rat.cast_lt (K := ℝ)).2 a.property.2.2.2
    simpa only [Rat.cast_inv, Rat.cast_natCast] using hcast
  have hyz : y < z := by
    dsimp only [y, z]
    exact_mod_cast a.property.2.1
  change (jointLaw(β) (k + 1)).toMeasure {q | q.2.2.2 a = false} ≤
    closeProb(β, x, y, z, ε, k)
  dsimp only
  rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left hε, dite_eq_left hεx, dite_eq_left hyz]
  have hmeas : MeasurableSet {q : SheetJointSpace | q.2.2.2 a = false} :=
    (measurableSet_singleton false).preimage (continuous_sheetMeetingCoordinate a).measurable
  -- Pull the failure event back through the joint law of the same environment.
  rw [ProbabilityMeasure.map_apply' β
    (measurable_sheetBrownianJointReadout (k + 1)).aemeasurable hmeas]
  unfold melonCloseDisjointProbability
  dsimp only
  apply measure_mono
  intro B hfailure
  let A : TimeInterval := ⟨((x - ε) * h, 1 + y * h), ha⟩
  let D : TimeInterval := ⟨((x + ε) * h, 1 + z * h), hb⟩
  change ∃ (p : Path (k + 1) (k + 2) A) (q : Path (k + 1) (k + 2) D),
    HasJumpTimes p (greatestOptimizer (sheetMelonRows (sheetBrownianMelon (k + 1) B)) A) ∧
    HasJumpTimes q (greatestOptimizer (sheetMelonRows (sheetBrownianMelon (k + 1) B)) D) ∧
    AdjacentDisjoint p q
  have hA : (⟨(airySheetPhysicalStart N (x - ε), rescaledMelonTime N y), hg₁⟩ :
      TimeInterval) = A := Subtype.ext (Prod.ext (hstart _) (hend _))
  have hD : (⟨(airySheetPhysicalStart N (x + ε), rescaledMelonTime N z), hg₂⟩ :
      TimeInterval) = D := Subtype.ext (Prod.ext (hstart _) (hend _))
  -- Both greatest optimizers are computed from the same reversed Pitman rows.
  rw [← hA, ← hD]
  exact hpaths (sheetBrownianMelon (k + 1) B) hfailure


section BrownianEnvironment

variable (β : ProbabilityMeasure SheetBrownianEnvironment)
variable (hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j)
  β.toMeasure)
variable (hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)

include hB hind in
/-- DOV `L:close-not-dj` supplies the disjointness bound through
`brownian_melon_close_path_iterated_probability_limit` from
DL-PROVE-DOV-ACTUAL-CLOSE-PATH-LIMIT. The lemma
`eventually_sheetMeeting_failure_le_closeProb` transfers this bound to failure
of the completed-graph readout via `not_adjacentDisjoint_implies_greatestOptimizerMeeting`.
The resulting estimate at one admissible reciprocal spacing is the finite-size
input to the Lean counterpart of `E:cvge`. -/
theorem sheetMelonMeetingReadout_eventually_small_failure_of_deps
    (h_brownian_melon_close_path_iterated_probability_limit :
      ∀ (β : ProbabilityMeasure SheetBrownianEnvironment)
        (_hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j)
          β.toMeasure)
        (_hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)
        (x : ℝ) (_hx : 0 < x) (y z : ℝ) (_hyz : y < z),
        Tendsto (fun ε : ℝ => Filter.limsup (fun n : ℕ =>
          closeProb(β, x, y, z, ε, n)) atTop) (𝓝[>] 0) (𝓝 0))
    (x : {x : ℚ // 0 < x}) (y z : ℚ) (hyz : y < z) (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ a : SheetMeetingIndex, a.val.1 = x.val ∧ a.val.2.1 = y ∧ a.val.2.2.1 = z ∧
      ∀ᶠ n : ℕ in atTop, (jointLaw(β) n).toMeasure {q | q.2.2.2 a = false} ≤ η := by
  -- Sample the one-sided spacing limit along positive reciprocals.
  have hxR : 0 < (x.val : ℝ) := by exact_mod_cast x.property
  have hyzR : (y : ℝ) < (z : ℝ) := by exact_mod_cast hyz
  have hclose := h_brownian_melon_close_path_iterated_probability_limit β hB hind _ hxR _ _ hyzR
  let ε (j : ℕ) : ℝ := ((j + 1 : ℕ) : ℝ)⁻¹
  have hε₀ : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hεpos (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε₀, Eventually.of_forall hεpos⟩
  have hsmall := (hclose.comp hεlim).eventually (eventually_lt_nhds hη)
  obtain ⟨j, hj, hjx⟩ := (hsmall.and (hε₀.eventually (eventually_lt_nhds hxR))).exists
  have hjxQ : ((j + 1 : ℕ) : ℚ)⁻¹ < x.val := by
    apply (Rat.cast_lt (K := ℝ)).mp
    simpa only [Rat.cast_inv, Rat.cast_natCast] using hjx
  let a : SheetMeetingIndex :=
    ⟨(x.val, y, z, j + 1), x.property, hyz, Nat.succ_pos j, hjxQ⟩
  refine ⟨a, rfl, rfl, rfl, ?_⟩
  -- With this spacing fixed, take the large-size tail and transfer the bound.
  have hj' : Filter.limsup (fun k : ℕ =>
      closeProb(β, (a.val.1 : ℝ), (a.val.2.1 : ℝ), (a.val.2.2.1 : ℝ), (a.val.2.2.2 : ℝ)⁻¹, k))
      atTop < η := hj
  have hshift : ∀ᶠ k : ℕ in atTop,
      (jointLaw(β) (k + 1)).toMeasure {q | q.2.2.2 a = false} ≤ η := by
    filter_upwards [eventually_sheetMeeting_failure_le_closeProb β a,
      eventually_lt_of_limsup_lt hj'] with k hfail hk
    exact hfail.trans hk.le
  rw [eventually_atTop] at hshift ⊢
  obtain ⟨K, hK⟩ := hshift
  refine ⟨K + 1, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ k => exact hK k (by omega)

include hB hind in
/-- Property 4 before DOV `L:sheet-lem`: on the lifted trajectory, one admissible
spacing per rational triple gives eventual completed-graph meeting by
`eventually_meeting_of_coupled_indicators`. The small-failure estimate uses
`brownian_melon_close_path_iterated_probability_limit`
from DL-PROVE-DOV-ACTUAL-CLOSE-PATH-LIMIT through
`sheetMelonMeetingReadout_eventually_small_failure_of_deps`. -/
theorem ae_sheet_melon_eventually_meeting_of_deps
    (h_brownian_melon_close_path_iterated_probability_limit :
      ∀ (β : ProbabilityMeasure SheetBrownianEnvironment)
        (_hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j)
          β.toMeasure)
        (_hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)
        (x : ℝ) (_hx : 0 < x) (y z : ℝ) (_hyz : y < z),
        Tendsto (fun ε : ℝ => Filter.limsup (fun n : ℕ =>
          closeProb(β, x, y, z, ε, n)) atTop) (𝓝[>] 0) (𝓝 0))
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (Γ : ProbabilityMeasure ((ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment)))
    (hβ : ∀ n, Γ.map (fun u => u.2 n) = β)
    (hΓ : ∀ᵐ u ∂Γ.toMeasure,
      (∀ n, sheetBrownianJointReadout (d n) (u.2 n) = u.1 (n + 1)) ∧
      Tendsto (fun n => u.1 (n + 1)) atTop (𝓝 (u.1 0))) :
    ∀ᵐ u ∂Γ.toMeasure, ∀ (x : {x : ℚ // 0 < x}) (y z : ℚ), y < z →
      ∃ a : SheetMeetingIndex, a.val.1 = x.val ∧ a.val.2.1 = y ∧ a.val.2.2.1 = z ∧
        ∀ᶠ n : ℕ in atTop, (sheetBrownianJointReadout (d n) (u.2 n)).2.2.2 a = true := by
  classical
  -- The rational triples form a countable family of almost-sure assertions.
  refine ae_all_iff.2 fun x => ae_all_iff.2 fun y => ae_all_iff.2 fun z => ?_
  by_cases hnot : ¬ y < z
  · exact Eventually.of_forall fun _ hyz => (hnot hyz).elim
  have hyz : y < z := not_not.mp hnot
  let A := {a : SheetMeetingIndex // a.val.1 = x.val ∧ a.val.2.1 = y ∧ a.val.2.2.1 = z}
  have hsmall := sheetMelonMeetingReadout_eventually_small_failure_of_deps β hB hind
    h_brownian_melon_close_path_iterated_probability_limit x y z hyz
  obtain ⟨a, hax, hay, haz, _⟩ := hsmall 1 (by norm_num)
  have : Nonempty A := ⟨⟨a, hax, hay, haz⟩⟩
  obtain ⟨label, hlabel⟩ := exists_surjective_nat A
  let I (n j : ℕ) (u : (ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment)) : Bool :=
    (sheetBrownianJointReadout (d n) (u.2 n)).2.2.2 (label j).val
  let J (j : ℕ) (u : (ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment)) : Bool :=
    (u.1 0).2.2.2 (label j).val
  have hlim (j : ℕ) : ∀ᵐ u ∂Γ.toMeasure, Tendsto (fun n => I n j u) atTop (𝓝 (J j u)) := by
    -- Project the exact successor-row convergence to the selected Boolean coordinate.
    filter_upwards [hΓ] with u hu
    have hcoord := ((continuous_sheetMeetingCoordinate (label j).val).tendsto (u.1 0)).comp hu.2
    refine hcoord.congr' (Eventually.of_forall fun n => ?_)
    change (u.1 (n + 1)).2.2.2 (label j).val = I n j u
    rw [← hu.1 n]
  have hfail (η : ℝ≥0∞) (hη : 0 < η) :
      ∃ j, ∀ᶠ n in atTop, Γ.toMeasure {u | I n j u = false} ≤ η := by
    obtain ⟨b, hbx, hby, hbz, hb⟩ := hsmall η hη
    obtain ⟨j, hj⟩ := hlabel ⟨b, hbx, hby, hbz⟩
    have hjb : (label j).val = b := congrArg Subtype.val hj
    refine ⟨j, ?_⟩
    filter_upwards [hd.eventually hb] with n hn
    -- Pull back twice: first the joint readout, then the environment row of Γ.
    let E : Set SheetJointSpace := {q | q.2.2.2 b = false}
    have hE : MeasurableSet E :=
      (measurableSet_singleton false).preimage (continuous_sheetMeetingCoordinate b).measurable
    have hread := (measurable_sheetBrownianJointReadout (d n)).aemeasurable (μ := β.toMeasure)
    have henv : Measurable (fun u : (ℕ → SheetJointSpace) × (ℕ → SheetBrownianEnvironment) =>
        u.2 n) := (measurable_pi_apply n).comp measurable_snd
    calc
      Γ.toMeasure {u | I n j u = false} =
          (Γ.map (fun u => u.2 n)).toMeasure (sheetBrownianJointReadout (d n) ⁻¹' E) := by
        rw [ProbabilityMeasure.map_apply' Γ henv.aemeasurable
          (hE.preimage (measurable_sheetBrownianJointReadout (d n)))]
        simp only [I, hjb]
        rfl
      _ = (jointLaw(β) (d n)).toMeasure E := by
        rw [hβ n, ProbabilityMeasure.map_apply' β hread hE]
      _ ≤ η := hn
  -- Continuity from below and discrete coordinate convergence choose one label.
  filter_upwards [eventually_meeting_of_coupled_indicators Γ.toMeasure I J hlim hfail] with u hu
  intro _
  obtain ⟨j, hj⟩ := hu
  obtain ⟨hxj, hyj, hzj⟩ := (label j).property
  exact ⟨(label j).val, hxj, hyj, hzj, hj⟩

end BrownianEnvironment

end PathLaws.DL
