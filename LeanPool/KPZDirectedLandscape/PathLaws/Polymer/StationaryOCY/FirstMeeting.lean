/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.FirstMeetingAux

/-! # First meeting -/

@[expose] public section

/-!
# First-meeting decomposition of the quenched sign integrals

R: `sw_start`, `sw_red`, `sw_kmem`, `quen_b`, `quen_t`.
Signed prefix disintegration lifts the local exchange to every meeting
piece. Summation proves the bulk, terminal and combined quenched identities.
-/

open MeasureTheory ProbabilityTheory Set Filter
open MeasureTheory.Measure
open scoped NNReal ENNReal Topology Function

namespace PathLaws.StationaryOCY

/-- The sum of bulk four-sign kernels; R, `quen_b`, `sw_start`. -/
noncomputable def bulkSign (m : ℕ) (y x : ℝ) (z : JumpTimes m × JumpTimes m) : ℝ :=
  ∑ i : Fin m, fourSign (y + jump z.1 i.castSucc) (y + jump z.1 i.succ)
    (x + jump z.2 i.castSucc) (x + jump z.2 i.succ)

/-- The terminal two-path sign; R, `quen_t`. -/
noncomputable def terminalSign (m : ℕ) (y x : ℝ) (z : JumpTimes m × JumpTimes m) : ℝ :=
  Real.sign (y + jump z.1 (Fin.last m) - (x + jump z.2 (Fin.last m)))

/-- Every spatial four-sign kernel is measurable; R, `sw_start`. -/
theorem measurable_fourSign_jumps (m : ℕ) (y x : ℝ) (i : Fin m) :
    Measurable (fun z : JumpTimes m × JumpTimes m =>
      fourSign (y + jump z.1 i.castSucc) (y + jump z.1 i.succ)
        (x + jump z.2 i.castSucc) (x + jump z.2 i.succ)) := by
  have hm (a b : Fin (m + 1)) : Measurable (fun z : JumpTimes m × JumpTimes m =>
      y + jump z.1 a - (x + jump z.2 b)) :=
    (measurable_const.add ((measurable_jump a).comp measurable_fst)).sub
      (measurable_const.add ((measurable_jump b).comp measurable_snd))
  exact (((measurable_real_sign.comp (hm i.succ i.succ)).sub
    (measurable_real_sign.comp (hm i.castSucc i.succ))).sub
    (measurable_real_sign.comp (hm i.succ i.castSucc))).add
    (measurable_real_sign.comp (hm i.castSucc i.castSucc))

/-- The bulk sign sum is measurable; R, `sw_start`. -/
theorem measurable_bulkSign (m : ℕ) (y x : ℝ) : Measurable (bulkSign m y x) :=
  Finset.measurable_sum _ (fun i _ => measurable_fourSign_jumps m y x i)

/-- The terminal sign is measurable; R, `quen_t`. -/
theorem measurable_terminalSign (m : ℕ) (y x : ℝ) : Measurable (terminalSign m y x) :=
  measurable_real_sign.comp
    ((measurable_const.add ((measurable_jump (Fin.last m)).comp measurable_fst)).sub
      (measurable_const.add ((measurable_jump (Fin.last m)).comp measurable_snd)))

/-- The bulk sign sum is bounded by four times the number of levels;
R, `sw_start`. -/
theorem abs_bulkSign_le (m : ℕ) (y x : ℝ) (z : JumpTimes m × JumpTimes m) :
    |bulkSign m y x z| ≤ 4 * m := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin m, (4 : ℝ) := Finset.sum_le_sum fun _ _ => abs_fourSign_le_four _ _ _ _
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Both observables in the quenched identities are integrable without
annealed moment assumptions; R, `quen_b`, `quen_t`. -/
theorem integrable_quenched_signs {β : PositiveReal} {n : ℕ} (M : Model β n)
    (y x : ℝ) (k : Fin (n + 1)) :
    Integrable (bulkSign (n - k.val) y x) ((Q M y k).prod (Q M x k)) ∧
      Integrable (terminalSign (n - k.val) y x) ((Q M y k).prod (Q M x k)) := by
  have : IsProbabilityMeasure (Q M y k) := (Q_probability M y k).2
  have : IsProbabilityMeasure (Q M x k) := (Q_probability M x k).2
  exact ⟨(integrable_const (4 * (n - k.val : ℕ) : ℝ)).mono'
    (measurable_bulkSign _ y x).aestronglyMeasurable
    (Eventually.of_forall fun z => abs_bulkSign_le _ y x z),
    (integrable_const (1 : ℝ)).mono' (measurable_terminalSign _ y x).aestronglyMeasurable
      (Eventually.of_forall fun z => abs_real_sign_le_one _)⟩

/-- The quenched meeting masses and no-meeting mass sum to one;
R, `sw_start`. -/
theorem first_meeting_mass_partition {β : PositiveReal} {n : ℕ} (M : Model β n)
    (y x : ℝ) (k : Fin (n + 1)) :
    (∑ j : Option (Fin (n - k.val)),
      (((Q M y k).prod (Q M x k)) (firstMeetingPiece (n - k.val) y x j)).toReal) = 1 := by
  have : IsProbabilityMeasure (Q M y k) := (Q_probability M y k).2
  have : IsProbabilityMeasure (Q M x k) := (Q_probability M x k).2
  have ht := (integral_first_meeting_partition M y x k (fun _ => 1) (integrable_const 1)).2
  simpa only [integral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, measure_univ, ENNReal.toReal_one] using
      ht.symm

/-- The bulk contribution on the no-meeting event vanishes;
R, `sw_red`. Integrability follows from the bounded sign kernel. -/
theorem integral_bulkSign_no_meeting {β : PositiveReal} {n : ℕ} (M : Model β n)
    (y x : ℝ) (k : Fin (n + 1)) :
    IntegrableOn (bulkSign (n - k.val) y x) (noMeetingEvent (n - k.val) y x)
      ((Q M y k).prod (Q M x k)) ∧
      (∫ z in noMeetingEvent (n - k.val) y x, bulkSign (n - k.val) y x z
        ∂(Q M y k).prod (Q M x k)) = 0 := by
  have : IsProbabilityMeasure (Q M y k) := (Q_probability M y k).2
  have : IsProbabilityMeasure (Q M x k) := (Q_probability M x k).2
  refine ⟨(integrable_quenched_signs M y x k).1.integrableOn, ?_⟩
  apply integral_eq_zero_of_ae
  have hs := (quasiMeasurePreserving_fst.ae (ae_Q_closedSimplex M y k)).and
    (quasiMeasurePreserving_snd.ae (ae_Q_closedSimplex M x k))
  filter_upwards [hs.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem (measurableSet_noMeetingEvent _ y x)] with z hz hn
  exact Finset.sum_eq_zero fun i _ => fourSign_no_meeting y x z hz.1 hz.2 hn i

/-- The terminal contribution on the no-meeting event is minus its mass
when the first path starts to the left; R, `quen_t`. -/
theorem integral_terminalSign_no_meeting {β : PositiveReal} {n : ℕ} (M : Model β n)
    (y x : ℝ) (hyx : y < x) (k : Fin (n + 1)) :
    IntegrableOn (terminalSign (n - k.val) y x) (noMeetingEvent (n - k.val) y x)
      ((Q M y k).prod (Q M x k)) ∧
      (∫ z in noMeetingEvent (n - k.val) y x, terminalSign (n - k.val) y x z
        ∂(Q M y k).prod (Q M x k)) =
          -((((Q M y k).prod (Q M x k)) (noMeetingEvent (n - k.val) y x)).toReal) := by
  have : IsProbabilityMeasure (Q M y k) := (Q_probability M y k).2
  have : IsProbabilityMeasure (Q M x k) := (Q_probability M x k).2
  refine ⟨(integrable_quenched_signs M y x k).2.integrableOn, ?_⟩
  calc
    _ = ∫ _z in noMeetingEvent (n - k.val) y x, (-1 : ℝ) ∂(Q M y k).prod (Q M x k) := by
      apply integral_congr_ae
      have hs := (quasiMeasurePreserving_fst.ae (ae_Q_closedSimplex M y k)).and
        (quasiMeasurePreserving_snd.ae (ae_Q_closedSimplex M x k))
      filter_upwards [hs.filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem (measurableSet_noMeetingEvent _ y x)] with z hz hn
      exact terminal_sign_no_meeting y x hyx z hz.2 hn
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_neg_one, measureReal_def]

/-- Before a first meeting the integrated bulk terms vanish separately;
R, `sw_red`. -/
theorem integral_fourSign_before_first_meeting {β : PositiveReal} {n : ℕ}
    (M : Model β n) (y x : ℝ) (k : Fin (n + 1)) (j i : Fin (n - k.val)) (hij : i < j) :
    IntegrableOn (fun z => fourSign (y + jump z.1 i.castSucc) (y + jump z.1 i.succ)
      (x + jump z.2 i.castSucc) (x + jump z.2 i.succ)) (firstMeetingEvent (n - k.val) y x j)
      ((Q M y k).prod (Q M x k)) ∧
    (∫ z in firstMeetingEvent (n - k.val) y x j,
      fourSign (y + jump z.1 i.castSucc) (y + jump z.1 i.succ)
        (x + jump z.2 i.castSucc) (x + jump z.2 i.succ) ∂(Q M y k).prod (Q M x k)) = 0 := by
  have : IsProbabilityMeasure (Q M y k) := (Q_probability M y k).2
  have : IsProbabilityMeasure (Q M x k) := (Q_probability M x k).2
  have hi := (integrable_const (μ := (Q M y k).prod (Q M x k)) (4 : ℝ)).mono'
    (measurable_fourSign_jumps _ y x i).aestronglyMeasurable
    (Eventually.of_forall fun z => abs_fourSign_le_four _ _ _ _)
  refine ⟨hi.integrableOn, integral_eq_zero_of_ae ?_⟩
  have hs := (quasiMeasurePreserving_fst.ae (ae_Q_closedSimplex M y k)).and
    (quasiMeasurePreserving_snd.ae (ae_Q_closedSimplex M x k))
  filter_upwards [hs.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem (measurableSet_firstMeetingEvent _ y x j)] with z hz hj
  exact fourSign_before_first_meeting y x z hz.1 hz.2 j i hj hij

/-- Summing the measurable partition removes the no-meeting contribution
and every pre-meeting level, exactly the source's reduced bulk sum;
R, `sw_start`, `sw_red`. -/
theorem integral_bulkSign_first_meeting_sum {β : PositiveReal} {n : ℕ}
    (M : Model β n) (y x : ℝ) (k : Fin (n + 1)) :
    Integrable (bulkSign (n - k.val) y x) ((Q M y k).prod (Q M x k)) ∧
      (∀ j i : Fin (n - k.val), IntegrableOn (fun z =>
        fourSign (y + jump z.1 i.castSucc) (y + jump z.1 i.succ)
          (x + jump z.2 i.castSucc) (x + jump z.2 i.succ))
        (firstMeetingEvent (n - k.val) y x j) ((Q M y k).prod (Q M x k))) ∧
      (∫ z, bulkSign (n - k.val) y x z ∂(Q M y k).prod (Q M x k)) =
        ∑ j : Fin (n - k.val), ∑ i ∈ Finset.univ.filter (fun i => j ≤ i),
          ∫ z in firstMeetingEvent (n - k.val) y x j,
            fourSign (y + jump z.1 i.castSucc) (y + jump z.1 i.succ)
              (x + jump z.2 i.castSucc) (x + jump z.2 i.succ) ∂(Q M y k).prod (Q M x k) := by
  classical
  let μ := (Q M y k).prod (Q M x k)
  have : IsProbabilityMeasure (Q M y k) := (Q_probability M y k).2
  have : IsProbabilityMeasure (Q M x k) := (Q_probability M x k).2
  have hi := (integrable_quenched_signs M y x k).1
  have hf (i : Fin (n - k.val)) : Integrable (fun z =>
      fourSign (y + jump z.1 i.castSucc) (y + jump z.1 i.succ)
        (x + jump z.2 i.castSucc) (x + jump z.2 i.succ)) μ :=
    (integrable_const (μ := μ) (4 : ℝ)).mono' (measurable_fourSign_jumps _ y x
      i).aestronglyMeasurable
      (Eventually.of_forall fun z => abs_fourSign_le_four _ _ _ _)
  refine ⟨hi, fun _ i => (hf i).integrableOn, ?_⟩
  rw [(integral_first_meeting_partition M y x k _ hi).2, Fintype.sum_option]
  change (∫ z in noMeetingEvent (n - k.val) y x, bulkSign (n - k.val) y x z ∂μ) +
    (∑ j : Fin (n - k.val), ∫ z in firstMeetingEvent (n - k.val) y x j,
      bulkSign (n - k.val) y x z ∂μ) = _
  rw [(integral_bulkSign_no_meeting M y x k).2, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  change (∫ z in firstMeetingEvent (n - k.val) y x j,
    ∑ i : Fin (n - k.val), fourSign (y + jump z.1 i.castSucc) (y + jump z.1 i.succ)
      (x + jump z.2 i.castSucc) (x + jump z.2 i.succ) ∂μ) = _
  rw [integral_finsetSum _ (fun i _ => (hf i).integrableOn), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hji : j ≤ i
  · rw [ite_eq_left hji]
  · rw [ite_eq_right hji]
    exact (integral_fourSign_before_first_meeting M y x k j i (lt_of_not_ge hji)).2

/-- At level zero the meeting event is precisely the entrance restriction
used in the local memoryless switch; R, `sw_Bk`, `sw_mem`. -/
theorem firstMeetingEvent_zero {m : ℕ} (y x : ℝ) (hm : 0 < m) :
    firstMeetingEvent m y x ⟨0, hm⟩ =
      {η : JumpTimes m | x - y < η ⟨0, hm⟩} ×ˢ univ := by
  ext z
  constructor
  · intro hz
    have hh := hz.2
    rw [show (⟨0, hm⟩ : Fin m).castSucc = 0 from rfl, jump_zero, add_zero, jump_succ] at hh
    change x - y < z.1 ⟨0, hm⟩ ∧ z.2 ∈ univ
    exact ⟨by linarith only [hh], mem_univ _⟩
  · intro hz
    change (∀ j : Fin m, j < ⟨0, hm⟩ → y + jump z.1 j.succ < x + jump z.2 j.castSucc) ∧
      x + jump z.2 (⟨0, hm⟩ : Fin m).castSucc < y + jump z.1 (⟨0, hm⟩ : Fin m).succ
    refine ⟨fun j hj => (not_lt_of_ge (Fin.mk_le_mk.mpr (Nat.zero_le j.val)) hj).elim, ?_⟩
    change x + jump z.2 0 < y + jump z.1 (⟨0, hm⟩ : Fin m).succ
    rw [jump_zero, add_zero, jump_succ]
    have hh : x - y < z.1 ⟨0, hm⟩ := hz.1
    linarith only [hh]

/-- The local tail exchange cancels every bounded antisymmetric observable
on the actual level-zero first-meeting event, after rebasing the earlier
tail. This is the conditional identity used at a general prefix;
R, `sw_postp`, `sw_kmem`. -/
theorem integral_first_meeting_zero_antisymmetric {β : PositiveReal} {n : ℕ}
    (M : Model β n) (y x : ℝ) (hyx : y < x) (k : Fin (n + 1)) (hm : 0 < n - k.val)
    (f : JumpTimes (n - k.val) × JumpTimes (n - k.val) → ℝ)
    (hf : Measurable f) (C : ℝ) (hC : ∀ z, |f z| ≤ C) (hanti : ∀ z, f z.swap = -f z) :
    IntegrableOn (fun z => f ((fun i => z.1 i - (x - y)), z.2))
      (firstMeetingEvent (n - k.val) y x ⟨0, hm⟩) ((Q M y k).prod (Q M x k)) ∧
      (∫ z in firstMeetingEvent (n - k.val) y x ⟨0, hm⟩,
        f ((fun i => z.1 i - (x - y)), z.2) ∂(Q M y k).prod (Q M x k)) = 0 := by
  let σ := ((Q M y k).restrict {η | x - y < η ⟨0, hm⟩}).prod (Q M x k)
  let shift := fun z : JumpTimes (n - k.val) × JumpTimes (n - k.val) =>
    ((fun i => z.1 i - (x - y)), z.2)
  have hshift : Measurable shift := by dsimp only [shift]; fun_prop
  have : IsProbabilityMeasure (Q M y k) := (Q_probability M y k).2
  have : IsProbabilityMeasure (Q M x k) := (Q_probability M x k).2
  have : IsFiniteMeasure σ := by dsimp only [σ]; infer_instance
  have hi : Integrable f (σ.map shift) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)
  have he : ((Q M y k).prod (Q M x k)).restrict
      (firstMeetingEvent (n - k.val) y x ⟨0, hm⟩) = σ := by
    rw [firstMeetingEvent_zero y x hm, ← Measure.restrict_prod_eq_prod_univ]
  have him : Integrable (fun z => f (shift z)) σ :=
    (integrable_map_measure hf.aestronglyMeasurable hshift.aemeasurable).mp hi
  constructor
  · change Integrable (fun z => f (shift z)) (((Q M y k).prod (Q M x k)).restrict
      (firstMeetingEvent (n - k.val) y x ⟨0, hm⟩))
    rw [he]
    exact him
  rw [he]
  calc
    _ = ∫ z, f z ∂σ.map shift := (integral_map hshift.aemeasurable hi.aestronglyMeasurable).symm
    _ = 0 := first_meeting_antisymmetric_integral M y x hyx k hm f hi hanti


/-- Every bounded antisymmetric future observable cancels on its first-meeting
piece, after any finite prefix. Both replica disintegrations are iterated
with their actual new spatial starts; R, `sw_cond`, `sw_prime`, `sw_postp`. -/
theorem integral_first_meeting_suffix_antisymmetric {β : PositiveReal} (n r : ℕ)
    (M : Model β (n + r + 1)) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (y x : ℝ) (hyx : y < x)
    (f : JumpTimes (n + 1) × JumpTimes (n + 1) → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ z, |f z| ≤ C) (hanti : ∀ z, f z.swap = -f z) :
    IntegrableOn (fun z => f (tailPositions n r y z.1, tailPositions n r x z.2))
      (firstMeetingEvent (n + r + 1) y x ⟨r,by omega⟩) ((Q M y 0).prod (Q M x 0)) ∧
    (∫ z in firstMeetingEvent (n + r + 1) y x ⟨r,by omega⟩,
      f (tailPositions n r y z.1,tailPositions n r x z.2) ∂(Q M y 0).prod (Q M x 0)) = 0 := by
  have hCn : 0 ≤ C := (abs_nonneg (f (fun _ => 0,fun _ => 0))).trans (hC _)
  induction r generalizing y x with
  | zero =>
      -- At the meeting entrance the memoryless switch gives exchange symmetry.
      let g := fun z : JumpTimes (n + 1) × JumpTimes (n + 1) =>
        f ((fun i => x+z.1 i),(fun i => x+z.2 i))
      have hg : Measurable g := hf.comp (by fun_prop)
      have hga z : g z.swap = -g z := hanti ((fun i => x+z.1 i),(fun i => x+z.2 i))
      have ht := integral_first_meeting_zero_antisymmetric M y x hyx 0
        (by change 0 < n + 1; omega) g hg C (fun z => hC _) hga
      have he (z : JumpTimes (n + 1) × JumpTimes (n + 1)) :
          g ((fun i => z.1 i-(x-y)),z.2) = f (tailPositions n 0 y z.1,tailPositions n 0 x z.2) := by
        apply congrArg f
        apply Prod.ext <;> funext i <;> dsimp only [g,tailPositions]
        · simp only [Nat.zero_add]
          ring
        · simp only [Nat.zero_add]
      simp only [Fin.val_zero,Nat.sub_zero,Nat.add_zero,he] at ht
      exact ht
  | succ r ih =>
      -- Peel both first jumps; the pre-meeting inequality orders the new starts.
      let E := firstMeetingEvent (n+(r+1)+1) y x (⟨r+1,by omega⟩)
      let g := E.indicator (fun z => f (tailPositions n (r+1) y z.1,tailPositions n (r+1) x z.2))
      let ρ : Measure (JumpTimes (n+(r+1)+1) × JumpTimes (n+(r+1)+1)) := (Q M y 0).prod (Q M x 0)
      have hg : Measurable g :=
        (hf.comp ((measurable_tailPositions n (r+1) y).comp measurable_fst |>.prodMk
          ((measurable_tailPositions n (r+1) x).comp measurable_snd))).indicator
          (measurableSet_firstMeetingEvent _ y x _)
      have hgb z : |g z| ≤ C := by
        by_cases hz : z ∈ E
        · simpa only [g,indicator_of_mem hz] using hC (tailPositions n (r+1) y z.1,tailPositions n
          (r+1) x z.2)
        · simpa only [g,indicator_of_notMem hz,abs_zero] using hCn
      have ht := pair_first_jump_signed_disintegration M A hA hb y x g hg C hgb
      have hi : IntegrableOn (fun z => f (tailPositions n (r+1) y z.1,tailPositions n (r+1) x z.2))
        E
          ((Q M y 0).prod (Q M x 0)) := (integrable_indicator_iff (measurableSet_firstMeetingEvent _
            y x _)).mp ht.1
      refine ⟨hi, ?_⟩
      change (∫ z in E, f (tailPositions n (r+1) y z.1,tailPositions n (r+1) x z.2) ∂ρ) = 0
      rw [← integral_indicator (measurableSet_firstMeetingEvent _ y x _)]
      change (∫ z, g z ∂ρ) = 0
      refine ht.2.2.2.2.trans ?_
      apply integral_eq_zero_of_ae
      exact Eventually.of_forall fun t => by
        apply integral_eq_zero_of_ae
        filter_upwards [ae_firstJumpLaw_pos M A hA hb x] with s hs
        let τ : Measure (JumpTimes (n + r + 1) × JumpTimes (n + r + 1)) :=
          (Q (upperModel M A hA hb) (y+t) 0).prod (Q (upperModel M A hA hb) (x+s) 0)
        change (∫ z, g (firstJumpEquiv (n + r + 1) (t, z.1),
          firstJumpEquiv (n + r + 1) (s, z.2)) ∂τ) = 0
        by_cases hpre : y+t < x
        · have horder : y+t < x+s := hpre.trans (lt_add_of_pos_right x hs)
          have he (z : JumpTimes (n + r + 1) × JumpTimes (n + r + 1)) :
              g (firstJumpEquiv (n + r + 1) (t,z.1),firstJumpEquiv (n + r + 1) (s,z.2)) =
              (firstMeetingEvent (n + r + 1) (y+t) (x+s) ⟨r,by omega⟩).indicator
                (fun z => f (tailPositions n r (y+t) z.1,tailPositions n r (x+s) z.2)) z := by
            have hev : (firstJumpEquiv (n + r + 1) (t,z.1),firstJumpEquiv (n + r + 1) (s,z.2)) ∈ E ↔
                z ∈ firstMeetingEvent (n + r + 1) (y+t) (x+s) ⟨r,by omega⟩ := by
              exact (firstMeetingEvent_peel y x t s z.1 z.2 ⟨r,by omega⟩).trans (and_iff_right hpre)
            dsimp only [g]
            by_cases hz : z ∈ firstMeetingEvent (n + r + 1) (y+t) (x+s) ⟨r,by omega⟩
            · rw [indicator_of_mem (hev.mpr hz),indicator_of_mem
              hz,tailPositions_peel,tailPositions_peel]
            · rw [indicator_of_notMem (fun hh => hz (hev.mp hh)),indicator_of_notMem hz]
          simp_rw [he]
          rw [integral_indicator (measurableSet_firstMeetingEvent _ (y+t) (x+s) _)]
          exact (ih (upperModel M A hA hb) (fun i u => hb i.succ u) (y+t) (x+s) horder).2
        · apply integral_eq_zero_of_ae
          exact Eventually.of_forall fun z => by
            change g (firstJumpEquiv (n + r + 1) (t,z.1),firstJumpEquiv (n + r + 1) (s,z.2)) = 0
            apply indicator_of_notMem
            exact fun hh => hpre ((firstMeetingEvent_peel y x t s z.1 z.2 ⟨r,by omega⟩).mp hh).1


/-- Every same-level future sign cancels on a first-meeting piece; R, `sw_kmem`, `sw_post0`. -/
theorem integral_first_meeting_sign {β : PositiveReal} {m : ℕ} (M : Model β m)
    (A : ℝ) (hA : 0 ≤ A) (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (y x : ℝ) (hyx : y < x) (j i : Fin m) (hji : j ≤ i) :
    IntegrableOn (fun z => Real.sign (y+jump z.1 i.succ-(x+jump z.2 i.succ)))
      (firstMeetingEvent m y x j) ((Q M y 0).prod (Q M x 0)) ∧
    (∫ z in firstMeetingEvent m y x j,
      Real.sign (y+jump z.1 i.succ-(x+jump z.2 i.succ)) ∂(Q M y 0).prod (Q M x 0)) = 0 := by
  rcases j with ⟨r,hr⟩
  obtain ⟨n,hm⟩ : ∃ n, m=n+r+1 := ⟨m-r-1,by omega⟩
  subst m
  have hri : r ≤ i.val := hji
  let p : Fin (n + 1) := ⟨i.val-r,by omega⟩
  let f := fun z : JumpTimes (n + 1) × JumpTimes (n + 1) => Real.sign (z.1 p-z.2 p)
  have hf : Measurable f := measurable_real_sign.comp (by fun_prop)
  have ha z : f z.swap = -f z := by dsimp only [f,Prod.swap]; rw [← neg_sub,Real.sign_neg]
  have ht := integral_first_meeting_suffix_antisymmetric n r M A hA hb y x hyx f hf 1
    (fun z => abs_real_sign_le_one _) ha
  have he (z : JumpTimes (n + r + 1) × JumpTimes (n + r + 1)) :
      f (tailPositions n r y z.1,tailPositions n r x z.2) =
      Real.sign (y+jump z.1 i.succ-(x+jump z.2 i.succ)) := by
    change Real.sign (tailPositions n r y z.1 p-tailPositions n r x z.2 p) = _
    rw [tailPositions_jump n r y z.1 i hri,tailPositions_jump n r x z.2 i hri]
  refine ⟨ht.1.congr (Eventually.of_forall he), ?_⟩
  exact (integral_congr_ae (Eventually.of_forall fun z => (he z).symm)).trans ht.2

/-- Every bulk four-sign term strictly after first meeting cancels; R, `sw_postp`, `sw_post0`. -/
theorem integral_fourSign_after_first_meeting {β : PositiveReal} {m : ℕ} (M : Model β m)
    (A : ℝ) (hA : 0 ≤ A) (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (y x : ℝ) (hyx : y < x) (j i : Fin m) (hji : j < i) :
    IntegrableOn (fun z => fourSign (y+jump z.1 i.castSucc) (y+jump z.1 i.succ)
      (x+jump z.2 i.castSucc) (x+jump z.2 i.succ)) (firstMeetingEvent m y x j)
      ((Q M y 0).prod (Q M x 0)) ∧
    (∫ z in firstMeetingEvent m y x j,
      fourSign (y+jump z.1 i.castSucc) (y+jump z.1 i.succ)
        (x+jump z.2 i.castSucc) (x+jump z.2 i.succ) ∂(Q M y 0).prod (Q M x 0)) = 0 := by
  rcases j with ⟨r,hr⟩
  obtain ⟨n,hm⟩ : ∃ n, m=n+r+1 := ⟨m-r-1,by omega⟩
  subst m
  have hri : r < i.val := hji
  let a : Fin (n + r + 1) := ⟨i.val-1,by omega⟩
  have hai : a.succ=i.castSucc := Fin.ext (by change i.val-1+1=i.val; omega)
  have hra : r ≤ a.val := by change r ≤ i.val-1; omega
  let p : Fin (n + 1) := ⟨a.val-r,by dsimp only [a]; omega⟩
  let q : Fin (n + 1) := ⟨i.val-r,by omega⟩
  let f := fun z : JumpTimes (n + 1) × JumpTimes (n + 1) => fourSign (z.1 p) (z.1 q) (z.2 p) (z.2 q)
  have hf : Measurable f := by
    unfold f fourSign
    exact (((measurable_real_sign.comp (by fun_prop)).sub (measurable_real_sign.comp (by
      fun_prop))).sub
      (measurable_real_sign.comp (by fun_prop))).add (measurable_real_sign.comp (by fun_prop))
  have ht := integral_first_meeting_suffix_antisymmetric n r M A hA hb y x hyx f hf 4
    (fun z => abs_fourSign_le_four _ _ _ _) (fun z => fourSign_antisymm _ _ _ _)
  have he (z : JumpTimes (n + r + 1) × JumpTimes (n + r + 1)) :
      f (tailPositions n r y z.1,tailPositions n r x z.2) =
      fourSign (y+jump z.1 i.castSucc) (y+jump z.1 i.succ)
        (x+jump z.2 i.castSucc) (x+jump z.2 i.succ) := by
    change fourSign (tailPositions n r y z.1 p) (tailPositions n r y z.1 q)
      (tailPositions n r x z.2 p) (tailPositions n r x z.2 q) = _
    rw [tailPositions_jump n r y z.1 a hra,tailPositions_jump n r x z.2 a hra,
      tailPositions_jump n r y z.1 i hri.le,tailPositions_jump n r x z.2 i hri.le,hai]
  refine ⟨ht.1.congr (Eventually.of_forall he), ?_⟩
  exact (integral_congr_ae (Eventually.of_forall fun z => (he z).symm)).trans ht.2


/-- Summing the first-meeting cancellations gives the bulk and terminal
identities for left-to-right starts; R, `quen_b`, `quen_t`. -/
theorem quenched_signs_of_lt {β : PositiveReal} {m : ℕ} (M : Model β m)
    (A : ℝ) (hA : 0 ≤ A) (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (y x : ℝ) (hyx : y < x) :
    let μ : Measure (JumpTimes m × JumpTimes m) := (Q M y 0).prod (Q M x 0)
    Integrable (bulkSign m y x) μ ∧ Integrable (terminalSign m y x) μ ∧
      (∫ z, bulkSign m y x z ∂μ) = -(μ (meetingEvent m y x)).toReal ∧
      (∫ z, terminalSign m y x z ∂μ) = -(μ (meetingEvent m y x)ᶜ).toReal := by
  intro μ
  have hI := integrable_quenched_signs M y x 0
  have : IsProbabilityMeasure μ := by
    let qy : Measure (JumpTimes m) := Q M y 0
    let qx : Measure (JumpTimes m) := Q M x 0
    have : IsProbabilityMeasure qy := (Q_probability M y 0).2
    have : IsProbabilityMeasure qx := (Q_probability M x 0).2
    change IsProbabilityMeasure (qy.prod qx); infer_instance
  have hmass : (μ (meetingEvent m y x)).toReal = ∑ j : Fin m, (μ (firstMeetingEvent m y x j)).toReal
    := by
    rw [meetingEvent,ite_eq_left hyx,measure_iUnion (firstMeetingEvent_pairwise_disjoint m y x)
      (measurableSet_firstMeetingEvent m y x),tsum_fintype,ENNReal.toReal_sum (fun _ _
        => measure_ne_top _ _)]
  have hc (j : Fin m) : (∫ z in firstMeetingEvent m y x j,
      fourSign (y+jump z.1 j.castSucc) (y+jump z.1 j.succ)
        (x+jump z.2 j.castSucc) (x+jump z.2 j.succ) ∂μ) = -(μ (firstMeetingEvent m y x j)).toReal
          := by
    have he := (integral_fourSign_at_first_meeting M y x hyx 0 j).2.2
    have hz := (integral_first_meeting_sign M A hA hb y x hyx j j le_rfl).2
    change (∫ z in firstMeetingEvent m y x j,
      Real.sign (y+jump z.1 j.succ-(x+jump z.2 j.succ)) ∂μ) = 0 at hz
    refine he.trans ?_
    change (∫ z in firstMeetingEvent m y x j,
      Real.sign (y+jump z.1 j.succ-(x+jump z.2 j.succ)) ∂μ) - (μ (firstMeetingEvent m y x j)).toReal
        = _
    rw [hz,zero_sub]
  have hB : (∫ z, bulkSign m y x z ∂μ) = -(μ (meetingEvent m y x)).toReal := by
    have hr := (integral_bulkSign_first_meeting_sum M y x 0).2.2
    change (∫ z, bulkSign m y x z ∂μ) =
      ∑ j : Fin m, ∑ i ∈ Finset.univ.filter (fun i => j ≤ i),
        ∫ z in firstMeetingEvent m y x j, fourSign (y+jump z.1 i.castSucc) (y+jump z.1 i.succ)
          (x+jump z.2 i.castSucc) (x+jump z.2 i.succ) ∂μ at hr
    calc
      _ = _ := hr
      _ = ∑ j : Fin m, -(μ (firstMeetingEvent m y x j)).toReal := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_eq_single j]
        · exact hc j
        · intro i hi hij
          have hji : j < i := lt_of_le_of_ne (Finset.mem_filter.mp hi).2 hij.symm
          exact (integral_fourSign_after_first_meeting M A hA hb y x hyx j i hji).2
        · intro hj
          exact (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩)).elim
      _ = _ := by rw [Finset.sum_neg_distrib,←hmass]
  have hT (j : Fin m) : (∫ z in firstMeetingEvent m y x j, terminalSign m y x z ∂μ) = 0 := by
    have hj := j.isLt
    let i : Fin m := ⟨m-1,by omega⟩
    have hji : j ≤ i := Fin.mk_le_mk.mpr (by omega)
    have he : i.succ=Fin.last m := Fin.ext (by change m-1+1=m; omega)
    have hz := (integral_first_meeting_sign M A hA hb y x hyx j i hji).2
    simp only [he] at hz
    exact hz
  have hN : noMeetingEvent m y x =ᵐ[μ] (meetingEvent m y x)ᶜ := by
    have hz : ∀ᵐ z ∂μ, ∀ j : Fin m, y+jump z.1 j.succ ≠ x+jump z.2 j.castSucc :=
      ae_Q_pair_no_meeting_boundary M y x 0
    filter_upwards [hz] with z hz
    rw [meetingEvent, ite_eq_left hyx]
    constructor
    · intro hn he
      obtain ⟨j,hj⟩ := mem_iUnion.mp he
      exact Set.disjoint_left.mp (firstMeetingEvent_disjoint_noMeeting m y x j) hj hn
    · intro hn
      exact (firstMeetingEvent_or_noMeeting y x z hz).resolve_left
        (fun ⟨j,hj⟩ => hn (mem_iUnion.mpr ⟨j,hj⟩))
  refine ⟨hI.1,hI.2,hB,?_⟩
  have hp := (integral_first_meeting_partition M y x 0 (terminalSign m y x) hI.2).2
  simp only [Fintype.sum_option,firstMeetingPiece] at hp
  have hn := (integral_terminalSign_no_meeting M y x hyx 0).2
  change (∫ z in noMeetingEvent m y x, terminalSign m y x z ∂μ) = -(μ (noMeetingEvent m y x)).toReal
    at hn
  change (∫ z, terminalSign m y x z ∂μ) =
    (∫ z in noMeetingEvent m y x, terminalSign m y x z ∂μ) +
    ∑ j : Fin m, ∫ z in firstMeetingEvent m y x j, terminalSign m y x z ∂μ at hp
  exact hp.trans (by rw [Finset.sum_eq_zero (fun j _ => hT j),add_zero,hn,measure_congr hN])


/-- Both quenched identities for either order of distinct starts, using
replica exchange for the reversed order; R, `quen_b`, `quen_t`. -/
theorem quenched_signs {β : PositiveReal} {m : ℕ} (M : Model β m)
    (A : ℝ) (hA : 0 ≤ A) (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (y x : ℝ) (hne : y ≠ x) :
    let μ : Measure (JumpTimes m × JumpTimes m) := (Q M y 0).prod (Q M x 0)
    Integrable (bulkSign m y x) μ ∧ Integrable (terminalSign m y x) μ ∧
      (∫ z, bulkSign m y x z ∂μ) = Real.sign (y-x)*(μ (meetingEvent m y x)).toReal ∧
      (∫ z, terminalSign m y x z ∂μ) = Real.sign (y-x)*(μ (meetingEvent m y x)ᶜ).toReal := by
  intro μ
  by_cases hyx : y < x
  · have ht := quenched_signs_of_lt M A hA hb y x hyx
    simpa only [Real.sign_of_neg (sub_neg.mpr hyx),neg_one_mul] using ht
  · have hxy : x < y := lt_of_le_of_ne (le_of_not_gt hyx) hne.symm
    let qy : Measure (JumpTimes m) := Q M y 0
    let qx : Measure (JumpTimes m) := Q M x 0
    have : IsProbabilityMeasure qy := (Q_probability M y 0).2
    have : IsProbabilityMeasure qx := (Q_probability M x 0).2
    let ν := qx.prod qy
    have ht := quenched_signs_of_lt M A hA hb x y hxy
    have hmap : μ.map Prod.swap = ν := Measure.prod_swap (μ := qy) (ν := qx)
    have hm (s : Set (JumpTimes m × JumpTimes m)) (hs : MeasurableSet s) :
        μ (Prod.swap ⁻¹' s) = ν s :=
      (Measure.map_apply measurable_swap hs).symm.trans (congrArg (fun ρ => ρ s) hmap)
    have hE : μ (meetingEvent m y x) = ν (meetingEvent m x y) := by
      simpa only [meetingEvent,ite_eq_right hyx,ite_eq_left hxy] using
        hm (⋃ j, firstMeetingEvent m x y j) (MeasurableSet.iUnion (measurableSet_firstMeetingEvent m
          x y))
    have hEc : μ (meetingEvent m y x)ᶜ = ν (meetingEvent m x y)ᶜ := by
      simpa only [meetingEvent,ite_eq_right hyx,ite_eq_left hxy,preimage_compl] using
        hm (⋃ j, firstMeetingEvent m x y j)ᶜ (MeasurableSet.iUnion (measurableSet_firstMeetingEvent
          m x y)).compl
    have hB (z : JumpTimes m × JumpTimes m) : bulkSign m y x z.swap = -bulkSign m x y z := by
      unfold bulkSign
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => fourSign_antisymm _ _ _ _)
    have hT (z : JumpTimes m × JumpTimes m) : terminalSign m y x z.swap = -terminalSign m x y z
      := by
      change Real.sign (y+jump z.2 (Fin.last m)-(x+jump z.1 (Fin.last m))) = _
      rw [← neg_sub,Real.sign_neg]; rfl
    have hIB : (∫ z, bulkSign m y x z ∂μ) = -(∫ z, bulkSign m x y z ∂ν) :=
      (integral_prod_swap (μ := qy) (ν := qx) _).symm.trans
        ((integral_congr_ae (Eventually.of_forall hB)).trans (integral_neg _))
    have hIT : (∫ z, terminalSign m y x z ∂μ) = -(∫ z, terminalSign m x y z ∂ν) :=
      (integral_prod_swap (μ := qy) (ν := qx) _).symm.trans
        ((integral_congr_ae (Eventually.of_forall hT)).trans (integral_neg _))
    have hI := integrable_quenched_signs M y x 0
    refine ⟨hI.1,hI.2,?_,?_⟩
    · rw [Real.sign_of_pos (sub_pos.mpr hxy),one_mul]
      exact hIB.trans ((congrArg Neg.neg ht.2.2.1).trans ((neg_neg _).trans (congrArg ENNReal.toReal
        hE.symm)))
    · rw [Real.sign_of_pos (sub_pos.mpr hxy),one_mul]
      exact hIT.trans ((congrArg Neg.neg ht.2.2.2).trans ((neg_neg _).trans (congrArg ENNReal.toReal
        hEc.symm)))

/-- The quenched bulk first-meeting identity; R, `quen_b`. -/
theorem quen_b {β : PositiveReal} {m : ℕ} (M : Model β m) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) (y x : ℝ) (hne : y ≠ x) :
    let μ : Measure (JumpTimes m × JumpTimes m) := (Q M y 0).prod (Q M x 0)
    Integrable (bulkSign m y x) μ ∧
      (∫ z, bulkSign m y x z ∂μ) = Real.sign (y-x)*(μ (meetingEvent m y x)).toReal := by
  exact ⟨(quenched_signs M A hA hb y x hne).1,(quenched_signs M A hA hb y x hne).2.2.1⟩

/-- The quenched terminal no-meeting identity; R, `quen_t`. -/
theorem quen_t {β : PositiveReal} {m : ℕ} (M : Model β m) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) (y x : ℝ) (hne : y ≠ x) :
    let μ : Measure (JumpTimes m × JumpTimes m) := (Q M y 0).prod (Q M x 0)
    Integrable (terminalSign m y x) μ ∧
      (∫ z, terminalSign m y x z ∂μ) = Real.sign (y-x)*(μ (meetingEvent m y x)ᶜ).toReal := by
  exact ⟨(quenched_signs M A hA hb y x hne).2.1,(quenched_signs M A hA hb y x hne).2.2.2⟩

/-- Adding bulk and terminal contributions gives the quenched constant identity; R, `quen_c`. -/
theorem quen_c {β : PositiveReal} {m : ℕ} (M : Model β m) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) (y x : ℝ) (hne : y ≠ x) :
    let μ : Measure (JumpTimes m × JumpTimes m) := (Q M y 0).prod (Q M x 0)
    Integrable (fun z => bulkSign m y x z + terminalSign m y x z) μ ∧
      (∫ z, bulkSign m y x z + terminalSign m y x z ∂μ) = Real.sign (y-x) := by
  intro μ
  have hB := quen_b M A hA hb y x hne
  have hT := quen_t M A hA hb y x hne
  let qy : Measure (JumpTimes m) := Q M y 0
  let qx : Measure (JumpTimes m) := Q M x 0
  have : IsProbabilityMeasure qy := (Q_probability M y 0).2
  have : IsProbabilityMeasure qx := (Q_probability M x 0).2
  have : IsProbabilityMeasure μ := by change IsProbabilityMeasure (qy.prod qx); infer_instance
  have hs : (μ (meetingEvent m y x)).toReal + (μ (meetingEvent m y x)ᶜ).toReal = 1 :=
    probReal_add_probReal_compl (measurableSet_meetingEvent m y x)
  refine ⟨hB.1.add hT.1, ?_⟩
  rw [integral_add hB.1 hT.1,hB.2,hT.2,←mul_add,hs,mul_one]

end PathLaws.StationaryOCY
