/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.MollifierLimitsAux
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # First meeting aux -/

@[expose] public section

/-!
# The measurable first-meeting partition

R: `sw_Bk`, `sw_start`, `sw_red`. The strict first-meeting events form a
partition outside their null boundary hyperplanes. This includes the
zero-jump case, where only the no-meeting event occurs.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open scoped Function
open MeasureTheory.Measure

namespace PathLaws.StationaryOCY

/-- The source's strict first-meeting event B_k, in tail coordinates;
R, `sw_Bk`. The first path starts to the left in applications. -/
def firstMeetingEvent (m : ℕ) (y x : ℝ) (k : Fin m) : Set (JumpTimes m × JumpTimes m) :=
  {z | (∀ j : Fin m, j < k → y + jump z.1 j.succ < x + jump z.2 j.castSucc) ∧
    x + jump z.2 k.castSucc < y + jump z.1 k.succ}

/-- The source's event B_infinity of no meeting before the terminal level;
R, `sw_Bk`. -/
def noMeetingEvent (m : ℕ) (y x : ℝ) : Set (JumpTimes m × JumpTimes m) :=
  {z | ∀ j : Fin m, y + jump z.1 j.succ < x + jump z.2 j.castSucc}

/-- Each jump coordinate is measurable; Z, `eq:H`, R, `sw_Bk`. -/
theorem measurable_jump {m : ℕ} (j : Fin (m + 1)) : Measurable (fun γ : JumpTimes m => jump γ j)
  := by
  unfold jump
  split <;> fun_prop

/-- The first-meeting events are measurable; R, `sw_Bk`. -/
theorem measurableSet_firstMeetingEvent (m : ℕ) (y x : ℝ) (k : Fin m) :
    MeasurableSet (firstMeetingEvent m y x k) := by
  change MeasurableSet
    ({z : JumpTimes m × JumpTimes m |
      ∀ j : Fin m, j < k → y + jump z.1 j.succ < x + jump z.2 j.castSucc} ∩
      {z | x + jump z.2 k.castSucc < y + jump z.1 k.succ})
  apply MeasurableSet.inter
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_const.add ((measurable_jump j.succ).comp measurable_fst))
        (measurable_const.add ((measurable_jump j.castSucc).comp measurable_snd))
  · exact measurableSet_lt
      (measurable_const.add ((measurable_jump k.castSucc).comp measurable_snd))
      (measurable_const.add ((measurable_jump k.succ).comp measurable_fst))

/-- The no-meeting event is measurable, including an empty tail;
R, `sw_Bk`. -/
theorem measurableSet_noMeetingEvent (m : ℕ) (y x : ℝ) :
    MeasurableSet (noMeetingEvent m y x) := by
  unfold noMeetingEvent
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j =>
    measurableSet_lt (measurable_const.add ((measurable_jump j.succ).comp measurable_fst))
      (measurable_const.add ((measurable_jump j.castSucc).comp measurable_snd))

/-- Two distinct first-meeting events are disjoint; R, `sw_Bk`. -/
theorem firstMeetingEvent_pairwise_disjoint (m : ℕ) (y x : ℝ) :
    Pairwise (Disjoint on firstMeetingEvent m y x) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_gt hi.2) (hj.1 i h)
  · exact (not_lt_of_gt hj.2) (hi.1 j h)

/-- No first-meeting event intersects the no-meeting event; R, `sw_Bk`. -/
theorem firstMeetingEvent_disjoint_noMeeting (m : ℕ) (y x : ℝ) (k : Fin m) :
    Disjoint (firstMeetingEvent m y x k) (noMeetingEvent m y x) := by
  apply Set.disjoint_left.mpr
  intro z hk hn
  exact (not_lt_of_gt hk.2) (hn k)

/-- Off the equality hyperplanes, a pair has a first meeting or never meets;
R, `sw_Bk`. The least failed pre-meeting inequality selects the level. -/
theorem firstMeetingEvent_or_noMeeting {m : ℕ} (y x : ℝ)
    (z : JumpTimes m × JumpTimes m)
    (hne : ∀ j : Fin m, y + jump z.1 j.succ ≠ x + jump z.2 j.castSucc) :
    (∃ k : Fin m, z ∈ firstMeetingEvent m y x k) ∨ z ∈ noMeetingEvent m y x := by
  classical
  by_cases hn : z ∈ noMeetingEvent m y x
  · exact Or.inr hn
  · have hex : ∃ k : Fin m, ¬ y + jump z.1 k.succ < x + jump z.2 k.castSucc := by
      simpa only [noMeetingEvent, mem_ofPred_eq, not_forall] using hn
    obtain ⟨k, hk, hmin⟩ := wellFounded_lt.has_min {k : Fin m |
      ¬ y + jump z.1 k.succ < x + jump z.2 k.castSucc} hex
    refine Or.inl ⟨k, ?_⟩
    exact ⟨fun j hj => by_contra fun h => hmin j h hj,
      lt_of_le_of_ne (le_of_not_gt hk) (hne k).symm⟩

/-- Quenched laws are absolutely continuous with respect to jump-coordinate
Lebesgue measure, even for an empty tail; R, `sw_Bk`, boundary-null argument. -/
theorem Q_absolutelyContinuous_volume {β : PositiveReal} {n : ℕ} (M : Model β n)
    (x : ℝ) (k : Fin (n + 1)) : Q M x k ≪ volume := by
  apply (withDensity_absolutelyContinuous _ _).trans
  rw [reference_density_all]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

/-- A coordinate of a quenched jump tail has no atoms; R, `sw_Bk`. -/
theorem ae_Q_coordinate_ne {β : PositiveReal} {n : ℕ} (M : Model β n)
    (x : ℝ) (k : Fin (n + 1)) (j : Fin (n - k.val)) (a : ℝ) :
    ∀ᵐ γ ∂Q M x k, γ j ≠ a := by
  apply (Q_absolutelyContinuous_volume M x k).ae_le
  exact Measure.ae_eval_ne (fun _ : Fin (n - k.val) => (volume : Measure ℝ)) j a

/-- The meeting boundary hyperplanes have zero quenched product mass;
R, `sw_Bk`. This is the source's reason for discarding equality events. -/
theorem ae_Q_pair_no_meeting_boundary {β : PositiveReal} {n : ℕ} (M : Model β n)
    (y x : ℝ) (k : Fin (n + 1)) :
    ∀ᵐ z ∂(Q M y k).prod (Q M x k), ∀ j : Fin (n - k.val),
      y + jump z.1 j.succ ≠ x + jump z.2 j.castSucc := by
  have : IsProbabilityMeasure (Q M y k) := (Q_probability M y k).2
  have : IsProbabilityMeasure (Q M x k) := (Q_probability M x k).2
  apply eventually_all.mpr
  intro j
  have hm : MeasurableSet {z : JumpTimes (n - k.val) × JumpTimes (n - k.val) |
      y + jump z.1 j.succ ≠ x + jump z.2 j.castSucc} :=
    (measurableSet_eq_fun
      (measurable_const.add ((measurable_jump j.succ).comp measurable_fst))
      (measurable_const.add ((measurable_jump j.castSucc).comp measurable_snd))).compl
  apply (ae_prod_iff_ae_ae hm).mpr
  apply (ae_ae_comm hm).mpr
  exact Eventually.of_forall fun γ => (ae_Q_coordinate_ne M y k j (x + jump γ j.castSucc - y)).mono
    (fun η hη heq => hη (by rw [jump_succ] at heq; linarith only [heq]))

/-- The finite first-meeting partition, with none denoting no meeting;
R, `sw_Bk`. -/
def firstMeetingPiece (m : ℕ) (y x : ℝ) : Option (Fin m) → Set (JumpTimes m × JumpTimes m)
  | none => noMeetingEvent m y x
  | some k => firstMeetingEvent m y x k

/-- All pieces of the finite meeting partition are measurable; R, `sw_Bk`. -/
theorem measurableSet_firstMeetingPiece (m : ℕ) (y x : ℝ) (k : Option (Fin m)) :
    MeasurableSet (firstMeetingPiece m y x k) := by
  cases k with
  | none => exact measurableSet_noMeetingEvent m y x
  | some k => exact measurableSet_firstMeetingEvent m y x k

/-- The finite meeting partition has pairwise disjoint pieces; R, `sw_Bk`. -/
theorem firstMeetingPiece_pairwise_disjoint (m : ℕ) (y x : ℝ) :
    Pairwise (Disjoint on firstMeetingPiece m y x) := by
  intro i j hij
  cases i with
  | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact (firstMeetingEvent_disjoint_noMeeting m y x j).symm
  | some i =>
      cases j with
      | none => exact firstMeetingEvent_disjoint_noMeeting m y x i
      | some j => exact firstMeetingEvent_pairwise_disjoint m y x (fun h => hij (congrArg some h))

/-- The meeting pieces cover quenched product space up to a null set;
R, `sw_Bk`, `sw_start`. -/
theorem ae_mem_firstMeetingPiece_iUnion {β : PositiveReal} {n : ℕ} (M : Model β n)
    (y x : ℝ) (k : Fin (n + 1)) :
    (⋃ j, firstMeetingPiece (n - k.val) y x j) =ᵐ[(Q M y k).prod (Q M x k)] univ := by
  filter_upwards [ae_Q_pair_no_meeting_boundary M y x k] with z hz
  simp only [mem_univ, iff_true, mem_iUnion]
  rcases firstMeetingEvent_or_noMeeting y x z hz with ⟨j, hj⟩ | hn
  · exact ⟨some j, hj⟩
  · exact ⟨none, hn⟩

/-- Any integrable quenched observable splits over first-meeting levels
and the no-meeting piece; R, `sw_start`. -/
theorem integral_first_meeting_partition {β : PositiveReal} {n : ℕ} (M : Model β n)
    (y x : ℝ) (k : Fin (n + 1))
    (f : JumpTimes (n - k.val) × JumpTimes (n - k.val) → ℝ)
    (hf : Integrable f ((Q M y k).prod (Q M x k))) :
    (∀ j, IntegrableOn f (firstMeetingPiece (n - k.val) y x j) ((Q M y k).prod (Q M x k))) ∧
      (∫ z, f z ∂(Q M y k).prod (Q M x k)) =
        ∑ j : Option (Fin (n - k.val)), ∫ z in firstMeetingPiece (n - k.val) y x j,
          f z ∂(Q M y k).prod (Q M x k) := by
  refine ⟨fun _ => hf.integrableOn, ?_⟩
  have ht := integral_iUnion_fintype (measurableSet_firstMeetingPiece (n - k.val) y x)
    (firstMeetingPiece_pairwise_disjoint (n - k.val) y x) (fun _ => hf.integrableOn)
  rw [setIntegral_congr_set (ae_mem_firstMeetingPiece_iUnion M y x k), setIntegral_univ] at ht
  exact ht

/-- All jump times lie in the closed ordered simplex under Q; R, `sw_red`. -/
theorem ae_Q_closedSimplex {β : PositiveReal} {n : ℕ} (M : Model β n)
    (x : ℝ) (k : Fin (n + 1)) : ∀ᵐ γ ∂Q M x k, γ ∈ closedSimplex (n - k.val) :=
  (withDensity_absolutelyContinuous _ _).ae_le (reference_ae_closedSimplex β _)

/-- Four signs cancel for two spatially separated intervals; R, `sw_red`. -/
theorem fourSign_eq_zero_of_separated {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) : fourSign a b c d = 0 := by
  have hbd : b < d := hbc.trans_le hcd
  have hac : a < c := hab.trans_lt hbc
  have had : a < d := hab.trans_lt hbd
  unfold fourSign
  rw [Real.sign_of_neg (sub_neg.mpr hbd), Real.sign_of_neg (sub_neg.mpr had),
    Real.sign_of_neg (sub_neg.mpr hbc), Real.sign_of_neg (sub_neg.mpr hac)]
  norm_num

/-- Before the first meeting, every bulk four-sign term vanishes;
R, `sw_red`. -/
theorem fourSign_before_first_meeting {m : ℕ} (y x : ℝ)
    (z : JumpTimes m × JumpTimes m) (hη : z.1 ∈ closedSimplex m)
    (hγ : z.2 ∈ closedSimplex m) (k i : Fin m)
    (hk : z ∈ firstMeetingEvent m y x k) (hi : i < k) :
    fourSign (y + jump z.1 i.castSucc) (y + jump z.1 i.succ)
      (x + jump z.2 i.castSucc) (x + jump z.2 i.succ) = 0 :=
  fourSign_eq_zero_of_separated (add_le_add le_rfl (hη (Fin.castSucc_le_succ i)))
    (hk.1 i hi) (add_le_add le_rfl (hγ (Fin.castSucc_le_succ i)))

/-- No-meeting trajectories give zero at every bulk level; R, `sw_red`. -/
theorem fourSign_no_meeting {m : ℕ} (y x : ℝ)
    (z : JumpTimes m × JumpTimes m) (hη : z.1 ∈ closedSimplex m)
    (hγ : z.2 ∈ closedSimplex m) (hn : z ∈ noMeetingEvent m y x) (i : Fin m) :
    fourSign (y + jump z.1 i.castSucc) (y + jump z.1 i.succ)
      (x + jump z.2 i.castSucc) (x + jump z.2 i.succ) = 0 :=
  fourSign_eq_zero_of_separated (add_le_add le_rfl (hη (Fin.castSucc_le_succ i)))
    (hn i) (add_le_add le_rfl (hγ (Fin.castSucc_le_succ i)))

/-- At a first meeting, the four-sign kernel is the terminal entrance sign
minus one; R, `sw_kmem`. -/
theorem fourSign_at_first_meeting {m : ℕ} (y x : ℝ) (hyx : y < x)
    (z : JumpTimes m × JumpTimes m) (hγ : z.2 ∈ closedSimplex m) (k : Fin m)
    (hk : z ∈ firstMeetingEvent m y x k) :
    fourSign (y + jump z.1 k.castSucc) (y + jump z.1 k.succ)
      (x + jump z.2 k.castSucc) (x + jump z.2 k.succ) =
        Real.sign (y + jump z.1 k.succ - (x + jump z.2 k.succ)) - 1 := by
  have hleft : y + jump z.1 k.castSucc < x + jump z.2 k.castSucc := by
    by_cases hz : k.val = 0
    · have he : k.castSucc = 0 := Fin.ext hz
      simpa only [he, jump_zero, add_zero] using hyx
    · let j : Fin m := ⟨k.val - 1, by omega⟩
      have hj : j < k := by dsimp only [j]; exact Fin.mk_lt_mk.mpr (by omega)
      have he : j.succ = k.castSucc := Fin.ext (by
        change k.val - 1 + 1 = k.val
        omega)
      have hle : j.castSucc ≤ k.castSucc := by
        change k.val - 1 ≤ k.val
        omega
      have hp : y + jump z.1 k.castSucc < x + jump z.2 j.castSucc := by
        simpa only [he] using hk.1 j hj
      exact hp.trans_le (add_le_add le_rfl (hγ hle))
  have hright := hleft.trans_le (add_le_add le_rfl (hγ (Fin.castSucc_le_succ k)))
  unfold fourSign
  rw [Real.sign_of_neg (sub_neg.mpr hright), Real.sign_of_pos (sub_pos.mpr hk.2),
    Real.sign_of_neg (sub_neg.mpr hleft)]
  ring

/-- On the no-meeting piece the terminal sign is minus one, including the
empty tail; R, `quen_t`, the no-meeting part of its proof. -/
theorem terminal_sign_no_meeting {m : ℕ} (y x : ℝ) (hyx : y < x)
    (z : JumpTimes m × JumpTimes m) (hγ : z.2 ∈ closedSimplex m)
    (hn : z ∈ noMeetingEvent m y x) :
    Real.sign (y + jump z.1 (Fin.last m) - (x + jump z.2 (Fin.last m))) = -1 := by
  apply Real.sign_of_neg
  apply sub_neg.mpr
  cases m with
  | zero => simpa only [show (Fin.last 0) = 0 from rfl, jump_zero, add_zero] using hyx
  | succ m =>
      exact (hn (Fin.last m)).trans_le
        (add_le_add le_rfl (hγ (Fin.le_last (Fin.last m).castSucc)))

/-- The all-level quenched law as a measurable kernel of its start;
Z, `eq:Q`, R, `sw_cond`. No completion or arbitrary exceptional values are used. -/
noncomputable def quenchedKernel {β : PositiveReal} {n : ℕ} (M : Model β n)
    (k : Fin (n + 1)) : Kernel ℝ (JumpTimes (n - k.val)) where
  toFun x := Q M x k
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hz : Measurable (fun x : ℝ => Z M x k) :=
      (measurable_Z_F k).1.comp (measurable_const.prodMk measurable_id)
    have hh : Continuous (fun z : ℝ × JumpTimes (n - k.val) => H M.val z.1 k z.2) :=
      (continuous_H_joint k).comp
        (show Continuous (fun z : ℝ × JumpTimes (n - k.val) => ((M.val, z.1), z.2)) by fun_prop)
    have hd : Measurable (fun z : ℝ × JumpTimes (n - k.val) => ENNReal.ofReal
        (normalization β (n - k.val) * weight β M.val z.1 k z.2 / Z M z.1 k)) :=
      (measurable_const.mul ((hh.measurable.const_mul β.val).exp) |>.div (hz.comp
        measurable_fst)).ennreal_ofReal
    simp_rw [Q, withDensity_apply _ hs]
    exact hd.lintegral_prod_right

instance quenchedKernel_isMarkovKernel {β : PositiveReal} {n : ℕ} (M : Model β n)
    (k : Fin (n + 1)) : IsMarkovKernel (quenchedKernel M k) where
  isProbabilityMeasure x := (Q_probability M x k).2

/-- The actual first-jump marginal, with the upper quenched partition in
its entrance density; R, `sw_cond`, `sw_prime`. -/
noncomputable def firstJumpLaw {β : PositiveReal} {n : ℕ} (M : Model β (n + 1))
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) (x : ℝ) : Measure ℝ :=
  (StationaryOneLevel.reference β 0).withDensity (fun t => ENNReal.ofReal
    (β.val⁻¹ * Real.exp (β.val * (M.val 0 (x + t) - M.val 0 x)) *
      Z (upperModel M A hA hb) (x + t) 0 / Z M x 0))

/-- First-jump conditioning is equality with the entrance-law/quenched-tail
composition-product; R, `sw_cond`, `sw_prime`. This upgrades event
conditioning to a measurable probability kernel. -/
theorem first_jump_compProd {β : PositiveReal} {n : ℕ} (M : Model β (n + 1))
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) (x : ℝ) :
    (Q M x 0).map (firstJumpEquiv n).symm =
      (firstJumpLaw M A hA hb x) ⊗ₘ
        (quenchedKernel (upperModel M A hA hb) 0).comap (fun t => x + t) (by fun_prop) := by
  let U := upperModel M A hA hb
  let a := fun t => ENNReal.ofReal
    (β.val⁻¹ * Real.exp (β.val * (M.val 0 (x + t) - M.val 0 x)) * Z U (x + t) 0 / Z M x 0)
  have hz : Measurable (fun t : ℝ => Z U (x + t) 0) :=
    (measurable_Z_F (0 : Fin (n + 1))).1.comp (measurable_const.prodMk (measurable_const.add
      measurable_id))
  have ha : Measurable a := by
    have hc := (M.val 0).continuous.measurable
    dsimp only [a]
    fun_prop
  have : SigmaFinite (StationaryOneLevel.reference β 0) := by
    change SigmaFinite (((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun t => ENNReal.ofReal (β.val * Real.exp (-β.val * t))))
    infer_instance
  have : SFinite (firstJumpLaw M A hA hb x) := by unfold firstJumpLaw; infer_instance
  ext s hs
  calc
    _ = (Q M x 0) ((firstJumpEquiv n).symm ⁻¹' s) :=
      Measure.map_apply (firstJumpEquiv n).symm.measurable hs
    _ = ∫⁻ t, a t * (Q U (x + t) 0) {η | (t, η) ∈ s} ∂StationaryOneLevel.reference β 0 :=
      (first_jump_disintegration M A hA hb x s hs).2
    _ = ∫⁻ t, (Q U (x + t) 0) {η | (t, η) ∈ s}
        ∂(StationaryOneLevel.reference β 0).withDensity a := by
      have hm := Kernel.measurable_kernel_prodMk_left
        (κ := (quenchedKernel U 0).comap (fun t : ℝ => x + t) (by fun_prop)) hs
      exact (lintegral_withDensity_eq_lintegral_mul _ ha hm).symm
    _ = _ := (Measure.compProd_apply (μ := firstJumpLaw M A hA hb x)
      (κ := (quenchedKernel U 0).comap (fun t : ℝ => x + t) (by fun_prop)) hs).symm

/-- The entrance law has mass one and is the genuine first-jump marginal;
R, `sw_cond`, `sw_prime`. -/
theorem firstJumpLaw_probability {β : PositiveReal} {n : ℕ} (M : Model β (n + 1))
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) (x : ℝ) :
    IsProbabilityMeasure (firstJumpLaw M A hA hb x) := by
  have hp : IsProbabilityMeasure (Q M x 0) := (Q_probability M x 0).2
  have he := congrArg (fun μ : Measure (ℝ × JumpTimes n) => μ univ)
    (first_jump_compProd M A hA hb x)
  have : SFinite (firstJumpLaw M A hA hb x) := by
    unfold firstJumpLaw
    have : SigmaFinite (StationaryOneLevel.reference β 0) := by
      change SigmaFinite (((volume : Measure ℝ).restrict (Ioi 0)).withDensity
        (fun t => ENNReal.ofReal (β.val * Real.exp (-β.val * t))))
      infer_instance
    infer_instance
  have hleft : ((Q M x 0).map (firstJumpEquiv n).symm) univ = 1 := by
    calc
      _ = (Q M x 0) univ := Measure.map_apply (firstJumpEquiv n).symm.measurable MeasurableSet.univ
      _ = 1 := measure_univ
  constructor
  exact (Measure.compProd_apply_univ).symm.trans (he.symm.trans hleft)

/-- Signed bounded observables disintegrate at the first jump, retaining
integrability of the sections and the outer signed integral;
R, `sw_cond`, `sw_prime`. This is the Fubini version of event disintegration. -/
theorem first_jump_signed_disintegration {β : PositiveReal} {n : ℕ}
    (M : Model β (n + 1)) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) (x : ℝ)
    (f : ℝ × JumpTimes n → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ z, |f z| ≤ C) :
    (∀ t, Integrable (fun η => f (t, η)) (Q (upperModel M A hA hb) (x + t) 0)) ∧
      Integrable (fun t => ∫ η, f (t, η) ∂Q (upperModel M A hA hb) (x + t) 0)
        (firstJumpLaw M A hA hb x) ∧
      Integrable (fun γ => f ((firstJumpEquiv n).symm γ)) (Q M x 0) ∧
      (∫ γ, f ((firstJumpEquiv n).symm γ) ∂Q M x 0) =
        ∫ t, (∫ η, f (t, η) ∂Q (upperModel M A hA hb) (x + t) 0)
          ∂firstJumpLaw M A hA hb x := by
  let U := upperModel M A hA hb
  let ν := firstJumpLaw M A hA hb x
  let κ : Kernel ℝ (JumpTimes n) := (quenchedKernel U 0).comap (fun t : ℝ => x + t) (by fun_prop)
  have : IsMarkovKernel κ := ⟨fun t => (Q_probability U (x + t) 0).2⟩
  have : IsProbabilityMeasure ν := firstJumpLaw_probability M A hA hb x
  have hjoin : Integrable f (ν ⊗ₘ κ) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)
  have houter : Integrable (fun t => ∫ η, f (t, η) ∂κ t) ν := by
    change Integrable f (((Kernel.const Unit ν) ⊗ₖ Kernel.prodMkLeft Unit κ) ()) at hjoin
    exact hjoin.integral_compProd
  have hsec t : Integrable (fun η => f (t, η)) (Q U (x + t) 0) := by
    let qt : Measure (JumpTimes n) := Q U (x + t) 0
    have : IsProbabilityMeasure qt := (Q_probability U (x + t) 0).2
    exact (integrable_const (μ := qt) C).mono'
      (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun η => hC (t, η))
  let qx : Measure (JumpTimes (n + 1)) := Q M x 0
  have : IsProbabilityMeasure qx := (Q_probability M x 0).2
  have hi : Integrable (fun γ => f ((firstJumpEquiv n).symm γ)) qx :=
    (integrable_const (μ := qx) C).mono'
      (hf.comp (firstJumpEquiv n).symm.measurable).aestronglyMeasurable
      (Eventually.of_forall fun γ => hC ((firstJumpEquiv n).symm γ))
  refine ⟨hsec, houter, hi, ?_⟩
  calc
    _ = ∫ z, f z ∂(Q M x 0).map (firstJumpEquiv n).symm :=
      ((firstJumpEquiv n).symm.measurableEmbedding.integral_map f).symm
    _ = ∫ z, f z ∂ν ⊗ₘ κ := congrArg (fun μ => ∫ z, f z ∂μ) (first_jump_compProd M A hA hb x)
    _ = _ := Measure.integral_compProd hjoin


/-- Peeling one jump from each replica leaves independent upper quenched tails at the two new
starts; R, `sw_cond`, `sw_prime`. -/
theorem pair_first_jump_signed_disintegration {β : PositiveReal} {n : ℕ}
    (M : Model β (n + 1)) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) (y x : ℝ)
    (f : JumpTimes (n + 1) × JumpTimes (n + 1) → ℝ)
    (hf : Measurable f) (C : ℝ) (hC : ∀ z, |f z| ≤ C) :
    Integrable f ((Q M y 0).prod (Q M x 0)) ∧
      (∀ t s, Integrable (fun z => f (firstJumpEquiv n (t,z.1), firstJumpEquiv n (s,z.2)))
        ((Q (upperModel M A hA hb) (y + t) 0).prod (Q (upperModel M A hA hb) (x + s) 0))) ∧
      (∀ t, Integrable (fun s => ∫ z, f (firstJumpEquiv n (t,z.1), firstJumpEquiv n (s,z.2))
        ∂(Q (upperModel M A hA hb) (y + t) 0).prod (Q (upperModel M A hA hb) (x + s) 0))
        (firstJumpLaw M A hA hb x)) ∧
      Integrable (fun t => ∫ s, ∫ z, f (firstJumpEquiv n (t,z.1), firstJumpEquiv n (s,z.2))
        ∂(Q (upperModel M A hA hb) (y + t) 0).prod (Q (upperModel M A hA hb) (x + s) 0)
        ∂firstJumpLaw M A hA hb x) (firstJumpLaw M A hA hb y) ∧
      (∫ z, f z ∂(Q M y 0).prod (Q M x 0)) =
        ∫ t, ∫ s, ∫ z, f (firstJumpEquiv n (t,z.1), firstJumpEquiv n (s,z.2))
          ∂(Q (upperModel M A hA hb) (y + t) 0).prod (Q (upperModel M A hA hb) (x + s) 0)
          ∂firstJumpLaw M A hA hb x ∂firstJumpLaw M A hA hb y := by
  let U := upperModel M A hA hb
  let qy : Measure (JumpTimes (n + 1)) := Q M y 0
  let qx : Measure (JumpTimes (n + 1)) := Q M x 0
  have : IsProbabilityMeasure qy := (Q_probability M y 0).2
  have : IsProbabilityMeasure qx := (Q_probability M x 0).2
  let μ := firstJumpLaw M A hA hb y
  let ν := firstJumpLaw M A hA hb x
  let κ : Kernel ℝ (JumpTimes n) := (quenchedKernel U 0).comap (fun t => y + t) (by fun_prop)
  let η : Kernel ℝ (JumpTimes n) := (quenchedKernel U 0).comap (fun t => x+t) (by fun_prop)
  have : IsProbabilityMeasure μ := firstJumpLaw_probability M A hA hb y
  have : IsProbabilityMeasure ν := firstJumpLaw_probability M A hA hb x
  have : IsMarkovKernel κ := ⟨fun t => (Q_probability U (y + t) 0).2⟩
  have : IsMarkovKernel η := ⟨fun t => (Q_probability U (x + t) 0).2⟩
  let e := (firstJumpEquiv n).prodCongr (firstJumpEquiv n)
  let g := fun z : (ℝ × JumpTimes n) × (ℝ × JumpTimes n) => f (e z)
  have hg : Measurable g := hf.comp e.measurable
  have ht := integral_bounded_compProd_pair μ ν κ η g hg C (fun z => hC (e z))
  have he : (qy.prod qx).map e.symm = (μ ⊗ₘ κ).prod (ν ⊗ₘ η) := by
    calc
      _ = (qy.map (firstJumpEquiv n).symm).prod (qx.map (firstJumpEquiv n).symm) :=
        (Measure.map_prod_map qy qx (firstJumpEquiv n).symm.measurable (firstJumpEquiv
          n).symm.measurable).symm
      _ = _ := congrArg₂ Measure.prod (first_jump_compProd M A hA hb y) (first_jump_compProd M A hA
        hb x)
  have hi : Integrable f (qy.prod qx) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)
  refine ⟨hi, ht.2.1, ht.2.2.1, ht.2.2.2.1, ?_⟩
  calc
    _ = ∫ z, g (e.symm z) ∂(Q M y 0).prod (Q M x 0) := by
      apply integral_congr_ae (Eventually.of_forall fun z => ?_)
      exact (congrArg f (e.apply_symm_apply z)).symm
    _ = ∫ z, g z ∂((Q M y 0).prod (Q M x 0)).map e.symm :=
      (e.symm.measurableEmbedding.integral_map g).symm
    _ = ∫ z, g z ∂(μ ⊗ₘ κ).prod (ν ⊗ₘ η) := congrArg (fun ρ => ∫ z, g z ∂ρ) he
    _ = _ := ht.2.2.2.2

/-- Reconstructing a jump adds the first increment to the rebased tail; R, `sw_prime`. -/
theorem jump_firstJumpEquiv {n : ℕ} (t : ℝ) (γ : JumpTimes n) (j : Fin (n + 1)) :
    jump (firstJumpEquiv n (t, γ)) j.succ = t + jump γ j := by
  rw [jump_succ]
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [firstJumpEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Fin.cons_zero, jump_zero,
    add_zero]
  · simp only [firstJumpEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Fin.cons_succ, jump_succ,
    add_comm]

/-- A positive-length pre-meeting prefix peels to the preceding upper meeting event; R, `sw_Bk`,
`sw_prime`. -/
theorem firstMeetingEvent_peel {n : ℕ} (y x t s : ℝ) (η γ : JumpTimes n) (k : Fin n) :
    (firstJumpEquiv n (t,η),firstJumpEquiv n (s,γ)) ∈ firstMeetingEvent (n + 1) y x k.succ ↔
      y + t < x ∧ (η,γ) ∈ firstMeetingEvent n (y + t) (x + s) k := by
  constructor
  · intro h
    have hzero := h.1 0 (Fin.succ_pos k)
    refine ⟨?_, ⟨fun j hj => ?_, ?_⟩⟩
    · simpa only [show (⟨0, by omega⟩ : Fin (n + 1)).castSucc = 0 from rfl,
        jump_zero, jump_firstJumpEquiv, show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl,
        Fin.castSucc_zero, jump_zero, add_zero] using hzero
    · have hh := h.1 j.succ (Fin.succ_lt_succ_iff.mpr hj)
      simpa only [← Fin.succ_castSucc, jump_firstJumpEquiv, add_assoc] using hh
    · simpa only [← Fin.succ_castSucc, jump_firstJumpEquiv, add_assoc] using h.2
  · rintro ⟨hzero,h⟩
    refine ⟨fun j hj => ?_, ?_⟩
    · revert hj
      refine Fin.cases ?_ (fun i hi => ?_) j
      · intro _
        simpa only [Fin.castSucc_zero, jump_zero, jump_firstJumpEquiv, jump_zero, add_zero] using
          hzero
      · have hh := h.1 i (Fin.succ_lt_succ_iff.mp hi)
        simpa only [← Fin.succ_castSucc, jump_firstJumpEquiv, add_assoc] using hh
    · simpa only [← Fin.succ_castSucc, jump_firstJumpEquiv, add_assoc] using h.2

/-- Absolute future jump positions after r prefix jumps; R, `sw_prime`, `sw_postp`. -/
def tailPositions (n r : ℕ) (x : ℝ) (γ : JumpTimes (n + r + 1)) : JumpTimes (n + 1) :=
  fun i => x + γ ⟨r + i.val, by omega⟩

/-- Peeling the first jump preserves absolute future positions; R, `sw_prime`. -/
theorem tailPositions_peel (n r : ℕ) (x t : ℝ) (γ : JumpTimes (n + r + 1)) :
    tailPositions n (r + 1) x (firstJumpEquiv (n + r + 1) (t, γ)) =
      tailPositions n r (x + t) γ := by
  funext i
  have he : (⟨r + 1 + i.val, by omega⟩ : Fin (n + (r + 1) + 1)) =
      (⟨r + i.val, by omega⟩ : Fin (n + r + 1)).succ := by
    apply Fin.ext
    change r + 1 + i.val = r + i.val + 1
    omega
  change x + (firstJumpEquiv (n + r + 1) (t, γ)) ⟨r + 1 + i.val, by omega⟩ = _
  rw [he]
  change x + (γ ⟨r + i.val, by omega⟩ + t) = (x + t) + γ ⟨r + i.val, by omega⟩
  ring

/-- Every first increment under the entrance law is positive; R, `sw_prime`. -/
theorem ae_firstJumpLaw_pos {β : PositiveReal} {n : ℕ} (M : Model β (n + 1))
    (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) (x : ℝ) :
    ∀ᵐ t ∂firstJumpLaw M A hA hb x, 0 < t := by
  unfold firstJumpLaw
  apply (withDensity_absolutelyContinuous _ _).ae_le
  change ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 0)).withDensity
    (fun t => ENNReal.ofReal (β.val * Real.exp (-β.val*t))), 0 < t
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

/-- Absolute future positions are measurable in the jump tail; R, `sw_prime`. -/
theorem measurable_tailPositions (n r : ℕ) (x : ℝ) : Measurable (tailPositions n r x) := by
  unfold tailPositions
  fun_prop

/-- A future coordinate is the corresponding absolute jump position;
R, `sw_prime`, `sw_postp`. -/
theorem tailPositions_jump (n r : ℕ) (x : ℝ) (γ : JumpTimes (n + r + 1))
    (i : Fin (n + r + 1)) (hi : r ≤ i.val) :
    tailPositions n r x γ ⟨i.val - r, by omega⟩ = x + jump γ i.succ := by
  rw [jump_succ]
  change x + γ ⟨r + (i.val - r), by omega⟩ = x + γ i
  congr 1
  exact congrArg γ (Fin.ext (by change r + (i.val - r) = i.val; omega))

/-- The last future coordinate is the terminal absolute position;
R, `quen_t`, `sw_post0`. -/
theorem tailPositions_last (n r : ℕ) (x : ℝ) (γ : JumpTimes (n + r + 1)) :
    tailPositions n r x γ (Fin.last n) = x + jump γ (Fin.last (n + r + 1)) := by
  have hh := tailPositions_jump n r x γ (Fin.last (n + r)) (by simp only [Fin.val_last]; omega)
  calc
    _ = tailPositions n r x γ ⟨(Fin.last (n + r)).val - r, by omega⟩ := by
      apply congrArg (fun i => tailPositions n r x γ i)
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    _ = x + jump γ (Fin.last (n + r)).succ := hh
    _ = _ := rfl

/-- The event of a meeting before the terminal level, oriented by the
starting points; R, `quen_b`, `sw_Bk`. Reversing starts exchanges replicas. -/
noncomputable def meetingEvent (m : ℕ) (y x : ℝ) : Set (JumpTimes m × JumpTimes m) :=
  if y < x then ⋃ j, firstMeetingEvent m y x j
  else Prod.swap ⁻¹' ⋃ j, firstMeetingEvent m x y j

/-- The meeting event is measurable; R, `sw_Bk`. -/
theorem measurableSet_meetingEvent (m : ℕ) (y x : ℝ) : MeasurableSet (meetingEvent m y x) := by
  unfold meetingEvent
  split
  · exact MeasurableSet.iUnion (measurableSet_firstMeetingEvent m y x)
  · exact (MeasurableSet.iUnion (measurableSet_firstMeetingEvent m x y)).preimage measurable_swap

/-- The first-meeting level contributes its residual sign integral minus
the event mass. The subsequent local exchange cancels the residual sign;
R, `sw_kmem`. -/
theorem integral_fourSign_at_first_meeting {β : PositiveReal} {n : ℕ}
    (M : Model β n) (y x : ℝ) (hyx : y < x) (k : Fin (n + 1)) (j : Fin (n - k.val)) :
    let μ := (Q M y k).prod (Q M x k)
    IntegrableOn (fun z => fourSign (y + jump z.1 j.castSucc) (y + jump z.1 j.succ)
      (x + jump z.2 j.castSucc) (x + jump z.2 j.succ)) (firstMeetingEvent (n - k.val) y x j) μ ∧
    IntegrableOn (fun z => Real.sign (y + jump z.1 j.succ - (x + jump z.2 j.succ)))
      (firstMeetingEvent (n - k.val) y x j) μ ∧
    (∫ z in firstMeetingEvent (n - k.val) y x j,
      fourSign (y + jump z.1 j.castSucc) (y + jump z.1 j.succ)
        (x + jump z.2 j.castSucc) (x + jump z.2 j.succ) ∂μ) =
      (∫ z in firstMeetingEvent (n - k.val) y x j,
        Real.sign (y + jump z.1 j.succ - (x + jump z.2 j.succ)) ∂μ) -
      (μ (firstMeetingEvent (n - k.val) y x j)).toReal := by
  intro μ
  have : IsProbabilityMeasure (Q M y k) := (Q_probability M y k).2
  have : IsProbabilityMeasure (Q M x k) := (Q_probability M x k).2
  have hm : Measurable (fun z : JumpTimes (n - k.val) × JumpTimes (n - k.val) =>
      Real.sign (y + jump z.1 j.succ - (x + jump z.2 j.succ))) :=
    measurable_real_sign.comp ((measurable_const.add ((measurable_jump j.succ).comp
      measurable_fst)).sub
      (measurable_const.add ((measurable_jump j.succ).comp measurable_snd)))
  have hi : IntegrableOn (fun z => Real.sign (y + jump z.1 j.succ - (x + jump z.2 j.succ)))
      (firstMeetingEvent (n - k.val) y x j) μ :=
    (integrable_const (μ := μ) (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun z => abs_real_sign_le_one _) |>.integrableOn
  have he : (fun z => fourSign (y + jump z.1 j.castSucc) (y + jump z.1 j.succ)
      (x + jump z.2 j.castSucc) (x + jump z.2 j.succ)) =ᵐ[μ.restrict (firstMeetingEvent (n - k.val)
        y x j)]
      (fun z => Real.sign (y + jump z.1 j.succ - (x + jump z.2 j.succ)) - 1) := by
    filter_upwards [(quasiMeasurePreserving_snd.ae (ae_Q_closedSimplex M x k)).filter_mono
      (ae_mono Measure.restrict_le_self), ae_restrict_mem (measurableSet_firstMeetingEvent _ y x j)]
        with z hz hj
    exact fourSign_at_first_meeting y x hyx z hz j hj
  refine ⟨(hi.sub (integrable_const 1)).congr he.symm, hi, ?_⟩
  rw [integral_congr_ae he, integral_sub hi (integrable_const 1), setIntegral_const,
    smul_eq_mul, mul_one, measureReal_def]

end PathLaws.StationaryOCY
