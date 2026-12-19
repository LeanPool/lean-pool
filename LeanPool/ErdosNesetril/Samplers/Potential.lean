/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Samplers.BinProcess
public import LeanPool.ErdosNesetril.Rounding.Reindex
public import Mathlib.Order.WithBot
public import LeanPool.ErdosNesetril.Stability.ExtendPattern
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.List.Sort
public import LeanPool.ErdosNesetril.Extension.OddThreePartition

/-! Comparing the expected potential drop to the sum of single-edge losses
in Section 4.3. -/

@[expose] public section

/- EN.Samplers.SlotPotential -/
section


namespace EN.Samplers

open Rounding Rounding.FiniteLaw Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (X : SimpleGraph V)

/-- The loss of a single available flag from a fixed potential. -/
noncomputable def idealSlotLoss (P : Finset V → ℝ) (I : Finset V) (f : V → Bool) : ℝ := by
  classical
  exact ∑ v, if f v = true ∧ available X I v then P I - P (insert v I) else 0

theorem idealSlotLoss_eq_drop {P : Finset V → ℝ} {I : Finset V} {f : V → Bool} {rank : V → ℕ}
    (hf : ¬∃ v w, v ≠ w ∧ f v = true ∧ f w = true) :
    idealSlotLoss X P I f = P I - P (slotUpdate X I f rank) := by
  classical
  by_cases hFlag : ∃ v, f v = true
  · obtain ⟨v, hv⟩ := hFlag
    have hv' (w : V) (h : w ≠ v) : f w = false := by
      cases hw : f w
      · rfl
      · exact (hf ⟨w, v, h, hw, hv⟩).elim
    rw [slotUpdate_of_one_flag X hv hv', idealSlotLoss, sum_eq_single v]
    · by_cases ha : available X I v <;> simp [hv, ha]
    · intro w _ hw
      simp [hv' w hw]
    · simp
  · have hr (w : V) : f w = false := by
      cases hw : f w
      · rfl
      · exact (hFlag ⟨w, hw⟩).elim
    rw [slotUpdate_of_no_flag X I f rank hr]
    simp [idealSlotLoss, hr]

theorem idealSlotLoss_mean (P : Finset V → ℝ) (I : Finset V)
    (r : V → ℝ) (h₀ : ∀ v, 0 ≤ r v) (h₁ : ∀ v, r v ≤ 1) :
    open scoped Classical in
    (flagLaw r h₀ h₁).mean (idealSlotLoss X P I) =
      ∑ v, if available X I v then r v * (P I - P (insert v I)) else 0 := by
  classical
  change (flagLaw r h₀ h₁).mean (fun f => ∑ v,
    if f v = true ∧ available X I v then P I - P (insert v I) else 0) = _
  rw [mean_sum_finset]
  apply sum_congr rfl
  intro v _
  by_cases ha : available X I v
  · have hId (f : V → Bool) :
      (if f v = true ∧ available X I v then P I - P (insert v I) else 0) =
        (P I - P (insert v I)) * eventIndicator (f v = true) := by
      by_cases hf : f v = true <;> simp [eventIndicator, hf, ha]
    simp_rw [hId, mean_smul, ← chance_eq_mean_indicator, flag_chance, ite_eq_left ha, mul_comm]
  · simp [ha]

/-- The expected drop is bounded by the single-edge contributions plus the
cost of the event that at least two flags occur. -/
theorem slot_drop_le (P : Finset V → ℝ) (I : Finset V) (rank : V → ℕ) (W s : ℝ)
    (hP : ∀ J, 0 ≤ P J ∧ P J ≤ W) (hW : 0 ≤ W) (hs : 0 ≤ s)
    (r : V → ℝ) (h₀ : ∀ v, 0 ≤ r v) (h₁ : ∀ v, r v ≤ 1) (hr : ∀ v, r v ≤ s) :
    open scoped Classical in
    (flagLaw r h₀ h₁).mean (fun f => P I - P (slotUpdate X I f rank)) ≤
      (∑ v, if available X I v then r v * (P I - P (insert v I)) else 0) +
        ((Fintype.card V : ℝ) + 1) * W * ((Fintype.card V : ℝ)^2 * s^2) := by
  classical
  let q := flagLaw r h₀ h₁
  let A (f : V → Bool) := ∃ v w, v ≠ w ∧ f v = true ∧ f w = true
  let K := ((Fintype.card V : ℝ) + 1) * W
  have hLower (f : V → Bool) :
      -(Fintype.card V : ℝ) * W ≤ idealSlotLoss X P I f := by
    have hh (v : V) :
        -W ≤ (if f v = true ∧ available X I v then P I - P (insert v I) else 0) := by
      split
      · linarith only [(hP I).1, (hP (insert v I)).2]
      · linarith only [hW]
    simpa [idealSlotLoss, nsmul_eq_mul, neg_mul, mul_neg] using
      sum_le_sum (s := (univ : Finset V)) (fun v _ => hh v)
  have hPoint (f : V → Bool) :
      P I - P (slotUpdate X I f rank) ≤ idealSlotLoss X P I f + K * eventIndicator (A f) := by
    by_cases hf : A f
    · simp only [eventIndicator, ite_eq_left hf, mul_one, K]
      linarith only [hLower f, (hP I).2, (hP (slotUpdate X I f rank)).1]
    · rw [idealSlotLoss_eq_drop X (rank := rank) hf]
      simp [eventIndicator, hf]
  have hMean := q.mean_mono hPoint
  rw [mean_add, mean_smul, ← chance_eq_mean_indicator, idealSlotLoss_mean] at hMean
  exact hMean.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (multiple_flags_le r h₀ h₁ s hs hr) (by unfold K; positivity)) _)

end EN.Samplers
end

/- EN.Samplers.BinIncrements -/
section
/- The upper and lower increment estimates in the finite-slot process. -/

namespace EN.Samplers

open Rounding Rounding.FiniteLaw Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (params : BinParameters V) (X : SimpleGraph V) (rank : V → ℕ)

/-- The coefficients in the potential at the start of slot i. -/
noncomputable def binWeight (i : ℕ) (v : V) : ℝ :=
  dampedWeight (params.weight v) params.scale params.cap (binProbability params X rank i v)

theorem binWeight_nonneg (i : ℕ) (v : V) : 0 ≤ binWeight params X rank i v :=
  dampedWeight_nonneg (params.weight_nonneg v)

theorem binWeight_le (i : ℕ) (v : V) : binWeight params X rank i v ≤ params.weight v :=
  dampedWeight_le (params.weight_nonneg v) params.scale_pos.le params.cap_pos.le (chance_nonneg _ _)

theorem binWeight_mono (v : V) : Antitone fun i => binWeight params X rank i v := by
  intro i j hij
  have hp := binProbability_mono params X rank v hij
  unfold binWeight dampedWeight
  exact mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp params.scale_pos.le) params.cap_pos.le) _) le_rfl)
    (params.weight_nonneg v)

theorem binWeight_zero (v : V) : binWeight params X rank 0 v = params.weight v := by
  simp [binWeight, binProbability_zero, dampedWeight]

/-- The flags in slot i, independent of those in all earlier slots. -/
noncomputable def binFlags (i : ℕ) : FiniteLaw (V → Bool) :=
  let p := binLaw params X rank i
  flagLaw (binRate params p) (binRate_nonneg params p) (binRate_le_one params p)

theorem binLaw_succ (i : ℕ) :
    binLaw params X rank (i + 1) =
      ((binLaw params X rank i).pair (binFlags params X rank i)).map
        (fun s => slotUpdate X s.1 s.2 rank) := rfl

/-- Availability probability immediately before testing the flag of v. -/
noncomputable def binTurn (i : ℕ) (v : V) : ℝ :=
  ((binLaw params X rank i).pair (binFlags params X rank i)).chance
    (fun s => slotTurn X s.1 s.2 rank v)

theorem bin_increment (i : ℕ) (v : V) :
    binProbability params X rank (i + 1) v - binProbability params X rank i v =
      binRate params (binLaw params X rank i) v * binTurn params X rank i v :=
  slot_acceptance_increment X _ rank _ _ _ v

theorem binTurn_bounds (i : ℕ) (v : V) :
    binAvailability params X rank (i + 1) v ≤ binTurn params X rank i v ∧
      binTurn params X rank i v ≤ binAvailability params X rank i v :=
  slotTurn_bounds X _ rank _ v

theorem binAvailability_anti (v : V) : Antitone fun i => binAvailability params X rank i v := by
  apply antitone_nat_of_succ_le
  intro i
  exact (binTurn_bounds params X rank i v).1.trans (binTurn_bounds params X rank i v).2

/-- The discrepancy between the simultaneous-flags expression and the
actual acceptance increment is at most n(h/N)^2 per vertex. -/
theorem bin_increment_error (i : ℕ) (v : V) :
    binRate params (binLaw params X rank i) v * binAvailability params X rank i v -
      (binProbability params X rank (i + 1) v - binProbability params X rank i v)
      ≤ (Fintype.card V : ℝ) * (params.step / params.scale)^2 := by
  let p := binLaw params X rank i
  have hStep : 0 ≤ params.step / params.scale := div_nonneg params.step_nonneg params.scale_pos.le
  have hDiff := slotTurn_loss_le X p rank (binRate params p) (binRate_nonneg params p)
    (binRate_le_one params p) v _ hStep (binRate_le_step_div_scale params p)
  change binAvailability params X rank i v - binTurn params X rank i v ≤ _ at hDiff
  rw [bin_increment, ← mul_sub]
  calc
    _ ≤ binRate params p v * ((Fintype.card V : ℝ) * (params.step / params.scale)) :=
      mul_le_mul_of_nonneg_left hDiff (binRate_nonneg params p v)
    _ ≤ (params.step / params.scale) * ((Fintype.card V : ℝ) * (params.step / params.scale)) :=
      mul_le_mul_of_nonneg_right (binRate_le_step_div_scale params p v) (by positivity)
    _ = _ := by ring

theorem bin_terminal_trial (m : ℕ) (v : V)
    (hp : binProbability params X rank m v ≤ params.cap / (2 * params.scale)) :
    (m : ℝ) * params.step * params.weight v * binAvailability params X rank m v /
      (2 * params.scale * params.upper) ≤ binProbability params X rank m v := by
  have hLower (i : ℕ) (hi : i < m) :
      params.step * params.weight v * binAvailability params X rank m v /
        (2 * params.scale * params.upper) ≤
      binProbability params X rank (i + 1) v - binProbability params X rank i v := by
    have ha := dampedWeight_ge_half (params.weight_nonneg v) params.scale_pos params.cap_pos
      ((binProbability_mono params X rank v hi.le).trans hp)
    change params.weight v / 2 ≤ binWeight params X rank i v at ha
    have hb := (binAvailability_anti params X rank v hi).trans (binTurn_bounds params X rank i v).1
    have hRate : params.step * (params.weight v / 2) / (params.scale * params.upper) ≤
        binRate params (binLaw params X rank i) v :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha params.step_nonneg)
        (mul_nonneg params.scale_pos.le params.upper_pos.le)
    have hRate₀ := div_nonneg (mul_nonneg params.step_nonneg (div_nonneg (params.weight_nonneg
      v) (by norm_num : (0 : ℝ) ≤ 2)))
      (mul_nonneg params.scale_pos.le params.upper_pos.le)
    rw [bin_increment]
    calc
      _ = (params.step * (params.weight v / 2) / (params.scale * params.upper)) *
          binAvailability params X rank m v := by ring
      _ ≤ _ := mul_le_mul hRate hb (chance_nonneg _ _) ((binRate_nonneg params _ v))
  have hSum := sum_le_sum (s := range m) (fun i hi => hLower i (mem_range.mp hi))
  rw [sum_range_sub (fun i => binProbability params X rank i v), binProbability_zero, sub_zero,
    sum_const, card_range, nsmul_eq_mul] at hSum
  convert hSum using 1
  ring

end EN.Samplers
end

/- EN.Samplers.WeightBins -/
section
/- A common finite index set for all bins, and the weight sums over shifts. -/

namespace EN.Samplers

open Finset

/-- All logarithmic bins meeting a fixed bounded interval occur among these
indices, uniformly in the shift. -/
noncomputable def relevantBins (k : ℕ) (q lo hi : ℝ) : Finset ℤ :=
  Icc ⌊lo / q / (k : ℝ) - 2⌋ ⌈hi / q / (k : ℝ)⌉

theorem mem_relevantBins {k : ℕ} (hk : 0 < k) (q lo hi : ℝ) (hq : 0 < q)
    (j : Fin k) (z : ℤ) (w : ℝ) (hw : 0 < w) (hLo : lo ≤ Real.log w)
    (hHi : Real.log w ≤ hi) (hBin : 0 < taperedWeight q j z w) :
    z ∈ relevantBins k q lo hi := by
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨hl, hr⟩ := (taperedWeight_pos_iff q j z hw).mp hBin
  have hj₀ : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hj₁ : (j.val : ℝ) < k := Nat.cast_lt.mpr j.isLt
  have hr' : lo / q < (k : ℝ) * (z : ℝ) + (j.val : ℝ) + ((k : ℝ) - 1) := by
    apply (div_lt_iff₀ hq).mpr
    unfold binRight binLeft at hr
    rw [add_mul]
    exact hLo.trans_lt hr
  have hl' : (k : ℝ) * (z : ℝ) + (j.val : ℝ) < hi / q :=
    (lt_div_iff₀ hq).mpr (hl.trans_le hHi)
  have hZl : lo / q / (k : ℝ) - 2 ≤ (z : ℝ) := by
    have h : lo / q / (k : ℝ) ≤ (z : ℝ) + 2 :=
      (div_le_iff₀ hk₀).mpr (by nlinarith only [hr', hj₁])
    linarith only [h]
  have hZu : (z : ℝ) ≤ hi / q / (k : ℝ) :=
    (le_div_iff₀ hk₀).mpr (by nlinarith only [hl', hj₀])
  apply mem_Icc.mpr
  exact ⟨by simpa using Int.floor_mono hZl, by simpa using Int.ceil_mono hZu⟩

variable {V : Type*} [Fintype V]

/-- The unique positive bin of a vertex in a given shift. -/
noncomputable def vertexBin {k : ℕ} (q : ℝ) (J : Finset ℤ) (j : Fin k) (w : V → ℝ) (v : V) :
    WithBot (↑J : Type) := by
  classical
  exact if h : ∃ z : (↑J : Type), 0 < taperedWeight q j z.val (w v) then
    ↑h.choose else ⊥

omit [Fintype V] in
theorem vertexBin_eq_iff {k : ℕ} (q : ℝ) (hq : 0 ≤ q) (J : Finset ℤ)
    (j : Fin k) (w : V → ℝ) (hw : ∀ v, 0 < w v) (v : V) (z : (↑J : Type)) :
    vertexBin q J j w v = ↑z ↔ 0 < taperedWeight q j z.val (w v) := by
  classical
  unfold vertexBin
  split
  · rename_i h
    constructor
    · intro he
      have hz := WithBot.coe_injective he
      rw [← hz]
      exact h.choose_spec
    · intro hz
      exact congrArg WithBot.some (Subtype.ext
        (taperedWeight_unique_bin q hq j (hw v) h.choose_spec hz))
  · rename_i h
    exact ⟨fun he => (WithBot.coe_ne_bot he.symm).elim, fun hz => (h ⟨z, hz⟩).elim⟩

/-- The total tapered weight of a vertex covers at least k−3 full copies
of that weight, counted across all k shifts. -/
theorem sum_taperedWeight_ge {k : ℕ} (hk : 3 < k) (q : ℝ) (hq : 1 ≤ q)
    (J : Finset ℤ) (w : ℝ) (hw : 0 < w)
    (hJ : ∀ (j : Fin k) z, 0 < taperedWeight q j z w → z ∈ J) :
    ((k - 3 : ℕ) : ℝ) * w ≤ ∑ j : Fin k, ∑ z : (↑J : Type), taperedWeight q j z.val w := by
  classical
  let S : Finset (Fin k) := univ.filter fun j => ∃ z, taperedWeight q j z w = w
  have hCard : (k - 3 : ℕ) ≤ S.card := centered_bin_full_weights hk q hq w hw
  calc
    _ ≤ (S.card : ℝ) * w := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hw.le
    _ = ∑ _j ∈ S, w := by simp [nsmul_eq_mul]
    _ ≤ ∑ j ∈ S, ∑ z : (↑J : Type), taperedWeight q j z.val w := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨z, hz⟩ := (mem_filter.mp hj).2
      let Z : (↑J : Type) := ⟨z, hJ j z (hz.symm ▸ hw)⟩
      exact hz.ge.trans
        (single_le_sum (fun u _ => taperedWeight_nonneg q j u.val hw.le) (mem_univ Z))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
      sum_nonneg fun z _ => taperedWeight_nonneg q j z.val hw.le

theorem sum_bin_support_le {k : ℕ} (q : ℝ) (hq : 0 ≤ q) (J : Finset ℤ)
    (j : Fin k) (w : V → ℝ) (hw : ∀ v, 0 < w v) :
    (∑ z : (↑J : Type), ∑ v ∈ univ.filter (fun v => 0 < taperedWeight q j z.val (w v)), w v) ≤
      ∑ v, w v := by
  classical
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_of_le_one_left (hw v).le
  apply Nat.cast_le_one.mpr
  rw [card_le_one_iff]
  intro a b ha hb
  exact Subtype.ext (taperedWeight_unique_bin q hq j (hw v) (mem_filter.mp ha).2 (mem_filter.mp
    hb).2)

/-- The bin process for a tapered weight profile. -/
noncomputable def windowParameters {k : ℕ} (q : ℝ) (j : Fin k) (z : ℤ)
    (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (N C h : ℝ) (hN : 0 < N) (hC : 0 < C) (hh : 0 ≤ h) (hhN : h ≤ N) (hhC : h ≤ C) :
    BinParameters V where
  weight v := taperedWeight q j z (w v)
  scale := N
  cap := C
  upper := Real.exp (binRight q j z)
  step := h
  weight_nonneg v := taperedWeight_nonneg q j z (hw v).le
  weight_le v := by
    have hv := taperedWeight_nonneg q j z (hw v).le
    rcases hv.eq_or_lt with he | hp
    · rw [← he]
      exact Real.exp_nonneg _
    · exact (taperedWeight_le q j z (hw v).le).trans (taperedWeight_bounds q j z (hw v) hp).1
  scale_pos := hN
  cap_pos := hC
  upper_pos := Real.exp_pos _
  step_nonneg := hh
  step_le_scale := hhN
  step_le_cap := hhC

end EN.Samplers
end

/- EN.Samplers.ClockLaw -/
section
/- The product distribution of first flagged slots in Section 4.3. -/

namespace EN.Rounding.FiniteLaw

open Finset

variable {A : Type*} [Fintype A]

theorem mass_eq_chance (p : FiniteLaw A) (a : A) :
    p.mass a = p.chance (fun x => x = a) := by
  classical
  simp [chance_eq_mean_indicator, mean, eventIndicator, mul_ite]

theorem ext_of_mean {p q : FiniteLaw A} (h : ∀ f, p.mean f = q.mean f) : p = q := by
  have hm : p.mass = q.mass := by
    funext x
    rw [mass_eq_chance, mass_eq_chance]
    exact h _
  cases p
  cases q
  cases hm
  rfl

theorem mean_independent_snoc {m : ℕ} (p : Fin (m + 1) → FiniteLaw A)
    (f : (Fin (m + 1) → A) → ℝ) :
    (independent p).mean f =
      ((independent (fun j : Fin m => p j.castSucc)).pair (p (Fin.last m))).mean
        (fun x => f (Fin.snoc x.1 x.2)) := by
  simp only [mean, independent, pair]
  rw [EN.sum_snoc, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- Viewing an independent array by rows or by columns gives the same law. -/
theorem independent_transpose {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : I → J → FiniteLaw A) (f : (I → J → A) → ℝ) :
    (independent fun i => independent (p i)).mean f =
      (independent fun j => independent fun i => p i j).mean (fun x => f (fun i j => x j i)) := by
  let tr : (I → J → A) ≃ (J → I → A) :=
    ⟨fun x j i => x i j, fun x i j => x j i, fun _ => rfl, fun _ => rfl⟩
  unfold mean
  apply Fintype.sum_equiv tr
  intro x
  congr 1
  change (∏ i, ∏ j, (p i j).mass (x i j)) = ∏ j, ∏ i, (p i j).mass (x i j)
  exact prod_comm

end EN.Rounding.FiniteLaw

namespace EN.Samplers

open Rounding Rounding.FiniteLaw Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (X : SimpleGraph V)
variable (params : BinParameters V) (rank : V → ℕ)

/-- Scan a finite schedule by splitting off its last row. -/
noncomputable def scanSchedule : (m : ℕ) → (Fin m → V → Bool) → Finset V
  | 0, _ => ∅
  | m + 1, f => slotUpdate X (scanSchedule m (fun j => f j.castSucc)) (f (Fin.last m)) rank

theorem scanSlots_eq_scanSchedule (f : ℕ → V → Bool) (m : ℕ) :
    scanSlots X f rank m = scanSchedule X rank m (fun j => f j.val) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [scanSlots, scanSchedule, ih]
    rfl

theorem scheduleLaw_eq_binLaw (m : ℕ) :
    (independent fun i : Fin m => binFlags params X rank i.val).map (scanSchedule X rank m) =
      binLaw params X rank m := by
  induction m with
  | zero =>
    apply ext_of_mean
    intro f
    rw [mean_map]
    change _ = (point (∅ : Finset V)).mean f
    rw [mean_point]
    exact mean_const (independent fun i : Fin 0 => binFlags params X rank i.val) (f ∅)
  | succ m ih =>
    apply ext_of_mean
    intro f
    rw [mean_map, mean_independent_snoc, binLaw_succ, ← ih, mean_map]
    rw [mean_pair_iter _ _ (fun a b => f (scanSchedule X rank (m + 1) (Fin.snoc a b))),
      mean_pair_iter _ _ (fun a b => f (slotUpdate X a b rank)), mean_map]
    congr 1
    funext a
    congr 1
    funext b
    simp [scanSchedule]

/-- Extend a schedule by false flags beyond its last slot. -/
def extendSchedule {m : ℕ} (f : Fin m → V → Bool) (i : ℕ) (v : V) : Bool :=
  if h : i < m then f ⟨i, h⟩ v else false

/-- The first flag of a finite schedule, with none for a vertex that is never flagged. -/
noncomputable def clock {m : ℕ} (f : Fin m → Bool) : Option (Fin m) := by
  classical
  let F := univ.filter fun i => f i = true
  exact if h : F.Nonempty then some (F.min' h) else none

theorem clock_eq_some_iff {m : ℕ} (f : Fin m → Bool) (i : Fin m) :
    clock f = some i ↔ f i = true ∧ ∀ j < i, f j = false := by
  classical
  unfold clock
  dsimp only
  split
  · rename_i h
    simp only [Option.some.injEq]
    constructor
    · intro he
      subst i
      refine ⟨(mem_filter.mp (min'_mem _ h)).2, fun j hj => ?_⟩
      apply Bool.eq_false_iff.mpr
      intro hfj
      exact not_le_of_gt hj (min'_le (univ.filter fun j => f j = true) j (mem_filter.mpr
        ⟨mem_univ _, hfj⟩))
    · rintro ⟨hi, hmin⟩
      refine le_antisymm (min'_le (univ.filter fun j => f j = true) i (mem_filter.mpr ⟨mem_univ
        _, hi⟩)) (le_of_not_gt fun hj => ?_)
      exact Bool.false_ne_true ((hmin _ hj).symm.trans (mem_filter.mp (min'_mem _ h)).2)
  · rename_i h
    exact ⟨(fun he => by cases he), fun hi =>
      (h ⟨i, mem_filter.mpr ⟨mem_univ i, hi.1⟩⟩).elim⟩

theorem clock_isSome_iff {m : ℕ} (f : Fin m → Bool) :
    (clock f).isSome = true ↔ ∃ i, f i = true := by
  classical
  unfold clock
  dsimp only
  split
  · rename_i h
    obtain ⟨i, hi⟩ := h
    exact ⟨fun _ => ⟨i, (mem_filter.mp hi).2⟩, fun _ => rfl⟩
  · rename_i h
    exact ⟨(fun he => by cases he), fun ⟨i, hi⟩ => (h ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩).elim⟩

/-- Independent flags down the time column of one vertex. -/
noncomputable def vertexFlagLaw (m : ℕ) (v : V) : FiniteLaw (Fin m → Bool) :=
  independent fun i =>
    let p := binLaw params X rank i.val
    bernoulli (binRate params p v) (binRate_nonneg params p v) (binRate_le_one params p v)

/-- The law of the first clock at one vertex. -/
noncomputable def vertexClockLaw (m : ℕ) (v : V) : FiniteLaw (Option (Fin m)) :=
  (vertexFlagLaw X params rank m v).map clock

theorem vertexFlag_chance (m : ℕ) (v : V) (i : Fin m) :
    (vertexFlagLaw X params rank m v).chance (fun f => f i = true) =
      binRate params (binLaw params X rank i.val) v := by
  rw [chance_eq_mean_indicator]
  unfold vertexFlagLaw
  rw [coordinate_mean _ i (fun b => eventIndicator (b = true))]
  exact bernoulli_chance _ _ _

theorem vertexClock_mass_le (m : ℕ) (v : V) (i : Fin m) :
    (vertexClockLaw X params rank m v).mass (some i) ≤ params.step / params.scale := by
  rw [mass_eq_chance, vertexClockLaw, chance_map]
  exact ((vertexFlagLaw X params rank m v).chance_mono
    (fun _ h => (clock_eq_some_iff _ _).mp h |>.1)).trans
      ((vertexFlag_chance X params rank m v i).trans_le (binRate_le_step_div_scale params _ _))

theorem vertexClock_activation_le (m : ℕ) (v : V) :
    (vertexClockLaw X params rank m v).chance (fun a => a.isSome = true) ≤
      (m : ℝ) * (params.step / params.scale) := by
  rw [vertexClockLaw, chance_map]
  let q := vertexFlagLaw X params rank m v
  rw [q.chance_congr (B := fun f => ∃ i ∈ (univ : Finset (Fin m)), f i = true)
    (fun f => by simpa using clock_isSome_iff f)]
  refine (q.chance_finite_union_le univ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin m, params.step / params.scale := by
      exact sum_le_sum fun i _ => (vertexFlag_chance X params rank m v i).trans_le
        (binRate_le_step_div_scale params _ _)
    _ = _ := by simp [nsmul_eq_mul]

omit [DecidableEq V] [Fintype V] in
/-- The clock is active exactly when the vertex has at least one flag. -/
theorem clock_active_extend {m : ℕ} (f : Fin m → V → Bool) (v : V) :
    (clock (fun i => f i v)).isSome = true ↔ ∃ i < m, extendSchedule f i v = true := by
  classical
  rw [clock_isSome_iff]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val, i.isLt, by simpa [extendSchedule, i.isLt] using hi⟩
  · rintro ⟨i, hi, hf⟩
    exact ⟨⟨i, hi⟩, by simpa [extendSchedule, hi] using hf⟩

omit [DecidableEq V] [Fintype V] in
theorem firstFlag_eq_clock {m : ℕ} [Finite V] (f : Fin m → V → Bool) (v : V) :
    firstFlag (extendSchedule f) v = ((clock fun i => f i v).map Fin.val).getD 0 := by
  classical
  let _ := Fintype.ofFinite V
  cases ht : clock (fun i => f i v) with
  | none =>
    have hn : ¬∃ i, extendSchedule f i v = true := by
      rintro ⟨i, hi⟩
      by_cases him : i < m
      · have h := (clock_active_extend f v).mpr ⟨i, him, hi⟩
        simp [ht] at h
      · simp [extendSchedule, him] at hi
    simp [firstFlag, hn]
  | some i =>
    simp only [Option.map_some, Option.getD_some]
    obtain ⟨hi, hlo⟩ := (clock_eq_some_iff _ _).mp ht
    have hf : extendSchedule f i.val v = true := by simpa [extendSchedule, i.isLt] using hi
    refine le_antisymm (firstFlag_le hf) (le_of_not_gt fun h => ?_)
    have hh := firstFlag_spec ⟨i.val, hf⟩
    have hm := h.trans i.isLt
    have hh' : f ⟨firstFlag (extendSchedule f) v, hm⟩ v = true := by
      simpa [extendSchedule, hm] using hh
    exact Bool.false_ne_true ((hlo ⟨_, hm⟩ h).symm.trans hh')

theorem clockGreedy_eq_scan {n m : ℕ} (r : V → Fin n) (hr : Function.Injective r)
    (f : Fin m → V → Bool) (v : V) :
    accepted X (fun u => (clock fun i => f i u).isSome = true)
      (timeKey r (fun u => ((clock fun i => f i u).map Fin.val).getD 0)) v ↔
      v ∈ scanSchedule X (fun u => (r u).val) m f := by
  have hs := scanSlots_eq_scanSchedule X (fun u => (r u).val) (extendSchedule f) m
  have he : (fun i : Fin m => extendSchedule f i.val) = f := by
    funext i u
    simp [extendSchedule, i.isLt]
  rw [he] at hs
  rw [← hs, scanSlots_eq_firstFlag X r hr]
  rw [show (fun u => (clock fun i => f i u).isSome = true) =
    (fun u => ∃ i < m, extendSchedule f i u = true) from funext fun u => propext
      (clock_active_extend f u)]
  rw [show (fun u => ((clock fun i => f i u).map Fin.val).getD 0) =
    firstFlag (extendSchedule f) from funext fun u => (firstFlag_eq_clock f u).symm]

/-- Greedy acceptance under the independent clocks has the bin-process marginal. -/
theorem clock_acceptance_probability {n : ℕ} (r : V → Fin n) (hr : Function.Injective r)
    (m : ℕ) (v : V) :
    (independent (vertexClockLaw X params (fun u => (r u).val) m)).chance
      (fun a => accepted X (fun u => (a u).isSome = true)
        (timeKey r (fun u => ((a u).map Fin.val).getD 0)) v) =
      binProbability params X (fun u => (r u).val) m v := by
  let rank (u : V) := (r u).val
  let φ (a : V → Option (Fin m)) := accepted X (fun u => (a u).isSome = true)
    (timeKey r (fun u => ((a u).map Fin.val).getD 0)) v
  let q (i : Fin m) (u : V) :=
    let p := binLaw params X rank i.val
    bernoulli (binRate params p u) (binRate_nonneg params p u) (binRate_le_one params p u)
  change (independent fun u => (independent fun i => q i u).map clock).chance φ =
    binProbability params X rank m v
  rw [← independent_map (fun u => independent fun i => q i u) (fun _ => clock), chance_map,
    chance_eq_mean_indicator]
  rw [← independent_transpose q (fun f => eventIndicator (φ (fun u => clock fun i => f i u)))]
  change (independent fun i : Fin m => binFlags params X rank i.val).chance
    (fun f => φ (fun u => clock fun i => f i u)) = binProbability params X rank m v
  rw [FiniteLaw.chance_congr _ (fun f => clockGreedy_eq_scan X r hr f v)]
  rw [← chance_map (independent fun i : Fin m => binFlags params X rank i.val)
    (scanSchedule X rank m) (fun I => v ∈ I), scheduleLaw_eq_binLaw]
  rfl

end EN.Samplers
end

/- EN.Samplers.ClockContinuity -/
section
/- Continuity of the finite laws in Section 4.3. The flag probabilities
are functions of marginal laws from earlier slots. -/

namespace EN.Rounding.FiniteLaw

open Finset

variable {W A B I : Type*} [TopologicalSpace W] [Fintype A] [Fintype B]
variable (p : W → FiniteLaw A)

theorem continuous_map_mass (hp : ∀ a, Continuous (fun x => (p x).mass a)) (f : A → B) (b : B) :
    Continuous (fun x => ((p x).map f).mass b) := by
  classical
  unfold map
  exact continuous_finsetSum _ (fun a _ => hp a)

theorem continuous_chance (hp : ∀ a, Continuous (fun x => (p x).mass a)) (P : A → Prop) :
    Continuous (fun x => (p x).chance P) := by
  simp only [chance_eq_mean_indicator, mean]
  exact continuous_finsetSum _ (fun a _ => (hp a).mul continuous_const)

theorem continuous_independent_mass [Fintype I] [DecidableEq I]
    (q : W → I → FiniteLaw A) (hq : ∀ i a, Continuous (fun x => (q x i).mass a)) (f : I → A) :
    Continuous (fun x => (independent (q x)).mass f) :=
  continuous_finsetProd _ (fun i _ => hq i (f i))

theorem continuous_bernoulli_mass (p : W → ℝ) (hp : Continuous p)
    (h₀ : ∀ x, 0 ≤ p x) (h₁ : ∀ x, p x ≤ 1) (b : Bool) :
    Continuous (fun x => (bernoulli (p x) (h₀ x) (h₁ x)).mass b) := by
  cases b
  · exact continuous_const.sub hp
  · exact hp

end EN.Rounding.FiniteLaw

namespace EN.Samplers

open Rounding Rounding.FiniteLaw

variable {V W : Type*} [Fintype V] [DecidableEq V] [TopologicalSpace W]
variable (p : W → BinParameters V)

omit [DecidableEq V] in
theorem continuous_binRate (μ : W → FiniteLaw (Finset V))
    (hμ : ∀ I, Continuous (fun x => (μ x).mass I))
    (ha : ∀ v, Continuous (fun x => (p x).weight v))
    (hN : Continuous (fun x => (p x).scale)) (hC : Continuous (fun x => (p x).cap))
    (hU : Continuous (fun x => (p x).upper)) (hh : Continuous (fun x => (p x).step)) (v : V) :
    Continuous (fun x => binRate (p x) (μ x) v) := by
  classical
  unfold binRate dampedWeight
  have hAcc := continuous_chance μ hμ (fun I => v ∈ I)
  have hMax : Continuous
      (fun x => max (1 - (p x).scale * (μ x).chance (fun I => v ∈ I) / (p x).cap) 0) :=
    (continuous_const.sub ((hN.mul hAcc).div hC (fun x => (p x).cap_pos.ne'))).sup continuous_const
  exact (hh.mul ((ha v).mul hMax)).div (hN.mul hU) (fun x =>
    mul_ne_zero (p x).scale_pos.ne' (p x).upper_pos.ne')

/-- The law of the accepted set varies continuously as the parameters vary. -/
theorem continuous_binLaw_mass (X : SimpleGraph V) (rank : V → ℕ)
    (ha : ∀ v, Continuous (fun x => (p x).weight v))
    (hN : Continuous (fun x => (p x).scale)) (hC : Continuous (fun x => (p x).cap))
    (hU : Continuous (fun x => (p x).upper)) (hh : Continuous (fun x => (p x).step))
    (i : ℕ) (I : Finset V) :
    Continuous (fun x => (binLaw (p x) X rank i).mass I) := by
  induction i generalizing I with
  | zero => exact continuous_const
  | succ i ih =>
    simp only [binLaw_succ]
    refine continuous_map_mass _ (fun z => ?_) _ _
    unfold FiniteLaw.pair
    refine (ih z.1).mul ?_
    unfold binFlags flagLaw
    refine continuous_independent_mass _ (fun v b => ?_) z.2
    exact continuous_bernoulli_mass _ (continuous_binRate p _ ih ha hN hC hU hh v) _ _ b

theorem continuous_vertexClockLaw_mass (X : SimpleGraph V) (rank : V → ℕ)
    (ha : ∀ v, Continuous (fun x => (p x).weight v))
    (hN : Continuous (fun x => (p x).scale)) (hC : Continuous (fun x => (p x).cap))
    (hU : Continuous (fun x => (p x).upper)) (hh : Continuous (fun x => (p x).step))
    (m : ℕ) (v : V) (a : Option (Fin m)) :
    Continuous (fun x => (vertexClockLaw X (p x) rank m v).mass a) := by
  unfold vertexClockLaw vertexFlagLaw
  refine continuous_map_mass _ (fun f => continuous_independent_mass _ (fun i b => ?_) f) _ _
  exact continuous_bernoulli_mass _
    (continuous_binRate p _ (fun I => continuous_binLaw_mass p X rank ha hN hC hU hh _ I)
      ha hN hC hU hh v) _ _ b

end EN.Samplers
end

/- EN.Samplers.DescendingTail -/
section
/- The decreasing-path probability in Section 4.4. -/

namespace EN.Samplers

open Rounding Rounding.FiniteLaw Finset

theorem antitone_clock_tuple_card (m k : ℕ) :
    Fintype.card {a : Fin k → Fin m // Antitone a} ≤ (m + k - 1).choose k := by
  classical
  let toSym (a : {a : Fin k → Fin m // Antitone a}) : Sym (Fin m) k :=
    ⟨List.ofFn a.val, by simp⟩
  have hinj : Function.Injective toSym := by
    intro a b h
    apply Subtype.ext
    apply List.ofFn_injective
    have hp : List.Perm (List.ofFn a.val) (List.ofFn b.val) :=
      Multiset.coe_eq_coe.mp (congrArg Sym.toMultiset h)
    exact hp.eq_of_sortedGE a.property.sortedGE_ofFn b.property.sortedGE_ofFn
  exact (Fintype.card_le_of_injective toSym hinj).trans_eq (by rw [Sym.card_sym_eq_choose]; simp)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Prescribing a finite slot at each distinct vertex of a path costs the
product of the corresponding masses. -/
theorem chance_assigned_clocks {m k : ℕ} (q : V → FiniteLaw (Option (Fin m)))
    (f : Fin k → V) (hf : Function.Injective f) (a : Fin k → Fin m) :
    (independent q).chance (fun z => ∀ i, z (f i) = some (a i)) =
      ∏ i, (q (f i)).mass (some (a i)) := by
  classical
  let S := (univ : Finset (Fin k)).map ⟨f, hf⟩
  let P (v : V) (x : Option (Fin m)) := ∃ i, f i = v ∧ x = some (a i)
  rw [FiniteLaw.chance_congr _ (B := fun z => ∀ v ∈ S, P v (z v)) ?_,
    chance_coordinate_intersection, show S = _ from rfl, prod_map]
  · apply prod_congr rfl
    intro i _
    rw [mass_eq_chance]
    apply (q (f i)).chance_congr
    intro x
    exact ⟨fun ⟨j, hj, he⟩ => by simpa [hf hj] using he, fun he => ⟨i, rfl, he⟩⟩
  · intro z
    constructor
    · intro h v hv
      obtain ⟨i, _, rfl⟩ := mem_map.mp hv
      exact ⟨i, rfl, h i⟩
    · intro h i
      obtain ⟨j, hj, h'⟩ := h (f i) (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
      simpa [hf hj] using h'

theorem chance_antitone_clocks {m k : ℕ} (q : V → FiniteLaw (Option (Fin m)))
    (f : Fin k → V) (hf : Function.Injective f) (s : ℝ) (hs : 0 ≤ s)
    (hMass : ∀ v a, (q v).mass (some a) ≤ s) :
    (independent q).chance (fun z => ∃ a : Fin k → Fin m, Antitone a ∧ ∀ i, z (f i) = some (a i)) ≤
      ((m + k - 1).choose k : ℝ) * s^k := by
  classical
  let M := {a : Fin k → Fin m // Antitone a}
  let A (a : M) (z : V → Option (Fin m)) := ∀ i, z (f i) = some (a.val i)
  rw [FiniteLaw.chance_congr _ (B := fun z => ∃ a ∈ (univ : Finset M), A a z) ?_]
  · refine ((independent q).chance_finite_union_le univ A).trans ?_
    calc
      _ ≤ ∑ _a : M, s^k := by
        refine sum_le_sum fun a _ => ?_
        rw [show (independent q).chance (A a) = _ from chance_assigned_clocks q f hf a.val]
        calc
          (∏ i, (q (f i)).mass (some (a.val i))) ≤ ∏ _i : Fin k, s :=
            Finset.prod_le_prod₀ (fun i _ => (q (f i)).nonneg _) (fun i _ => hMass _ _)
          _ = _ := by simp
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, card_univ]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast antitone_clock_tuple_card m k)
          (pow_nonneg hs k)
  · intro z
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨⟨a, ha⟩, mem_univ _, h⟩
    · rintro ⟨a, _, h⟩
      exact ⟨a.val, a.property, h⟩

variable (X : SimpleGraph V) [DecidableRel X.Adj]

omit [DecidableEq V] [DecidableRel X.Adj] [Fintype V] in
theorem descending_walk {P : V → Prop} {key : V → ℕ} {v : V} {L : ℕ}
    (h : descending X P key v L) :
    ∃ u, ∃ p : X.Walk v u, p.length = L ∧
      (∀ w ∈ p.support, P w ∧ key w ≤ key v) ∧
      p.support.Pairwise (fun w z => key z < key w) := by
  classical
  induction L generalizing v with
  | zero =>
    exact ⟨v, .nil, rfl, by simpa [descending] using h, by simp⟩
  | succ L ih =>
    obtain ⟨hv, w, hadj, hlt, hw⟩ := h
    obtain ⟨u, p, hp, hmem, hpair⟩ := ih hw
    refine ⟨u, .cons hadj p, by simp [hp], ?_, ?_⟩
    · intro z hz
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨hv, le_rfl⟩
      · exact ⟨(hmem z hz).1, (hmem z hz).2.trans hlt.le⟩
    · rw [SimpleGraph.Walk.support_cons, List.pairwise_cons]
      exact ⟨fun z hz => (hmem z hz).2.trans_lt hlt, hpair⟩

/-- Any decreasing walk of length L is a path. Its first-clock slots form
an antitone tuple. -/
theorem chance_descending_le {m n : ℕ} (r : V → Fin n) (q : V → FiniteLaw (Option (Fin m)))
    (P : V → Prop) (s : ℝ) (hs : 0 ≤ s) (hMass : ∀ v a, (q v).mass (some a) ≤ s)
    (d L : ℕ) (hdeg : ∀ v, X.degree v ≤ d) (v : V) :
    (independent q).chance (fun a => descending X (fun u => (a u).isSome = true ∧ P u)
      (timeKey r (fun u => ((a u).map Fin.val).getD 0)) v L) ≤
        (d : ℝ)^L * (((m + L).choose (L + 1) : ℝ) * s^(L + 1)) := by
  classical
  let F (u : V) := (X.finsetWalkLength L v u).filter fun p => p.support.Nodup
  let W := univ.sigma F
  let E (p : (u : V) × X.Walk v u) (a : V → Option (Fin m)) :=
    ∃ hLen : p.2.support.length = L + 1,
    ∃ t : Fin (L + 1) → Fin m, Antitone t ∧
      ∀ i, a (p.2.support.get (Fin.cast hLen.symm i)) = some (t i)
  have hWitness (a : V → Option (Fin m)) (h : descending X (fun u => (a u).isSome = true ∧ P u)
      (timeKey r (fun u => ((a u).map Fin.val).getD 0)) v L) : ∃ p ∈ W, E p a := by
    let t (u : V) := ((a u).map Fin.val).getD 0
    obtain ⟨u, p, hp, hmem, hpair⟩ := descending_walk X h
    have hnodup : p.support.Nodup := by
      rw [List.nodup_iff_pairwise_ne]
      apply hpair.imp
      intro w z hlt he
      exact (ne_of_lt hlt) (congrArg (timeKey r t) he.symm)
    have hLen : p.support.length = L + 1 := p.length_support.trans (congrArg (· + 1) hp)
    let f (i : Fin (L + 1)) := p.support.get (Fin.cast hLen.symm i)
    have hsome (i : Fin (L + 1)) : ∃ c, a (f i) = some c := by
      have ha := (hmem (f i) (List.get_mem _ _)).1.1
      cases he : a (f i) with
      | none => simp [he] at ha
      | some c => exact ⟨c, rfl⟩
    choose c hc using hsome
    refine ⟨⟨u, p⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr
      ⟨SimpleGraph.mem_finsetWalkLength_iff.mpr hp, hnodup⟩⟩, hLen, c, ?_, hc⟩
    intro i j hij
    rcases lt_or_eq_of_le hij with hij | rfl
    · have hh : timeKey r t (f j) < timeKey r t (f i) :=
        (List.pairwise_iff_get.mp hpair) _ _ hij
      have hle := ((timeKey_lt_iff r t (f j) (f i)).mp hh).elim le_of_lt (fun h => h.1.le)
      simpa only [t, hc, Option.map_some, Option.getD_some, Fin.le_def] using hle
    · exact le_rfl
  have hWalk (p : (u : V) × X.Walk v u) (hp : p ∈ W) :
      (independent q).chance (E p) ≤ (((m + L).choose (L + 1) : ℝ) * s^(L + 1)) := by
    obtain ⟨hp₁, hp₂⟩ := mem_filter.mp (mem_sigma.mp hp).2
    have hLen : p.2.support.length = L + 1 := p.2.length_support.trans
      (congrArg (· + 1) (SimpleGraph.mem_finsetWalkLength_iff.mp hp₁))
    let f (i : Fin (L + 1)) := p.2.support.get (Fin.cast hLen.symm i)
    have hf : Function.Injective f :=
      fun i j h => Fin.cast_injective _ (hp₂.get_inj_iff.mp h)
    have he (a : V → Option (Fin m)) : E p a ↔
        ∃ t : Fin (L + 1) → Fin m, Antitone t ∧ ∀ i, a (f i) = some (t i) :=
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨hLen, h⟩⟩
    rw [FiniteLaw.chance_congr _ he]
    simpa only [show m + (L + 1) - 1 = m + L by omega] using
      chance_antitone_clocks q f hf s hs hMass
  have hCard : W.card ≤ d^L := by
    rw [card_sigma]
    exact (sum_le_sum fun u _ => card_filter_le _ _).trans (walks_from_card_le X d hdeg v L)
  refine ((independent q).chance_mono hWitness).trans
    (((independent q).chance_finite_union_le W E).trans ?_)
  calc
    _ ≤ ∑ _p ∈ W, (((m + L).choose (L + 1) : ℝ) * s^(L + 1)) :=
      sum_le_sum hWalk
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)

end EN.Samplers
end

/- EN.Samplers.ShiftClocks -/
section
/- Turning independent first-clock laws into the local rule of one shift. -/

namespace EN.Rounding.FiniteLaw

open Finset

variable {M : Type*} [Fintype M]

/-- The total probability carried by the finite marks. -/
noncomputable def activeMass (p : FiniteLaw (Option M)) : ℝ :=
  ∑ a, p.mass (some a)

theorem activeMass_nonneg (p : FiniteLaw (Option M)) : 0 ≤ p.activeMass :=
  sum_nonneg fun a _ => p.nonneg (some a)

theorem activeMass_le_one (p : FiniteLaw (Option M)) : p.activeMass ≤ 1 := by
  have hp := p.total
  rw [Fintype.sum_option] at hp
  exact le_trans (le_add_of_nonneg_left (p.nonneg none)) hp.le

theorem activeMass_eq_chance (p : FiniteLaw (Option M)) :
    p.activeMass = p.chance (fun x => x.isSome = true) := by
  simp [chance_eq_mean_indicator, mean, Fintype.sum_option, eventIndicator, activeMass]

/-- The conditional law given a finite mark. If activation has probability
zero, the code uses the default mark. -/
noncomputable def conditionActive [Inhabited M] (p : FiniteLaw (Option M)) : FiniteLaw M := by
  classical
  exact if h : 0 < p.activeMass then
    ⟨fun a => p.mass (some a) / p.activeMass,
      fun a => div_nonneg (p.nonneg _) h.le,
      by rw [← Finset.sum_div, ← activeMass, div_self h.ne']⟩
    else point default

theorem activate_conditionActive [Inhabited M] (p : FiniteLaw (Option M)) :
    p.conditionActive.activate p.activeMass p.activeMass_nonneg p.activeMass_le_one = p := by
  have hmass (a : Option M) :
      (p.conditionActive.activate p.activeMass p.activeMass_nonneg p.activeMass_le_one).mass a =
        p.mass a := by
    cases a with
    | none =>
      have ht := p.total
      rw [Fintype.sum_option] at ht
      change 1 - p.activeMass = p.mass none
      unfold activeMass
      linarith only [ht]
    | some a =>
      change p.activeMass * p.conditionActive.mass a = p.mass (some a)
      unfold conditionActive
      split
      · rename_i h
        field_simp [h.ne']
      · rename_i h
        have h₀ := le_antisymm (le_of_not_gt h) p.activeMass_nonneg
        have hn : p.mass (some a) = 0 := le_antisymm
          ((single_le_sum (fun z _ => p.nonneg (some z)) (mem_univ a)).trans_eq h₀) (p.nonneg _)
        rw [h₀, zero_mul, hn]
  apply ext_of_mean
  simp only [mean, hmass, forall_const]

end EN.Rounding.FiniteLaw

namespace EN.Samplers

open Rounding Rounding.FiniteLaw Finset

variable {V Z : Type*} [Fintype V] [DecidableEq V] [LinearOrder Z]
variable (X : SimpleGraph V) [DecidableRel X.Adj]
variable {n m : ℕ}

/-- The priority key determined by a vertex's clock and fixed rank. -/
def clockKey (r : V → Fin n) (a : V → Option (Fin m)) : V → ℕ :=
  timeKey r fun u => ((a u).map Fin.val).getD 0

/-- Acceptance within a vertex's bin under a fixed clock sample. -/
def shiftAccepted (bin : V → WithBot Z) (r : V → Fin n) (a : V → Option (Fin m)) (v : V) : Prop :=
  accepted X (fun u => (a u).isSome = true ∧ bin u ≠ ⊥ ∧ bin u = bin v) (clockKey r a) v

/-- Goodness before removing vertices adjacent to a higher bin. -/
def shiftGood (bin : V → WithBot Z) (r : V → Fin n) (a : V → Option (Fin m)) (L : ℕ) (v : V) :
  Prop :=
  good X (fun u => (a u).isSome = true ∧ bin u ≠ ⊥ ∧ bin u = bin v) (clockKey r a) v L

/-- The local rule obtained by decomposing each clock into an activation
and a conditional finite mark. -/
noncomputable def shiftClockRule [Inhabited (Fin m)] (L : ℕ) (bin : V → WithBot Z)
    (r : V → Fin n) (hr : Function.Injective r) (q : V → FiniteLaw (Option (Fin m))) :
    LocalRule X (Fin m) (L + 1) :=
  shiftRule X L bin (fun v (t : Fin m) => n * t.val + (r v).val)
    (fun a => timeKey_injective hr (fun v => (a v).val))
    (fun v => (q v).activeMass) (fun v => (q v).activeMass_nonneg)
    (fun v => (q v).activeMass_le_one) (fun v => (q v).conditionActive)

theorem shiftClockRule_draw [Inhabited (Fin m)] (L : ℕ) (bin : V → WithBot Z)
    (r : V → Fin n) (hr : Function.Injective r) (q : V → FiniteLaw (Option (Fin m))) :
    (shiftClockRule X L bin r hr q).draw = independent q := by
  unfold LocalRule.draw shiftClockRule shiftRule
  simp only [activate_conditionActive]

theorem shiftClockRule_output_iff [Inhabited (Fin m)] (hdefault : (default : Fin m).val = 0)
    (L : ℕ) (bin : V → WithBot Z) (r : V → Fin n) (hr : Function.Injective r)
    (q : V → FiniteLaw (Option (Fin m))) (a : V → Option (Fin m)) (v : V) :
    v ∈ (shiftClockRule X L bin r hr q).output univ a ↔
      shiftGood X bin r a L v ∧ ∀ u, X.Adj v u → bin v < bin u → ¬shiftGood X bin r a L u := by
  change v ∈ shiftOutput X (LocalRule.active univ a) bin
    (fun u => n * ((a u).getD default).val + (r u).val) L ↔ _
  have hkey (u : V) : ((a u).getD default).val = ((a u).map Fin.val).getD 0 := by
    cases a u <;> simp [hdefault]
  simp only [hkey]
  rw [mem_shiftOutput_iff]
  have hBin (u : V) : inBin (LocalRule.active univ a) bin u =
      (fun w => (a w).isSome = true ∧ bin w ≠ ⊥ ∧ bin w = bin u) := by
    funext w
    simp [inBin, LocalRule.active]
  simp_rw [hBin]
  change (v ∈ LocalRule.active univ a ∧ shiftGood X bin r a L v ∧ _) ↔ _
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hA := (accepted_iff X _ _ v).mp h.1.1 |>.1.1
  simp [LocalRule.active, hA]

end EN.Samplers
end

/- EN.Samplers.ShiftEvents -/
section
/- Probability estimates for the events that can remove an accepted vertex. -/

namespace EN.Samplers

open Rounding Rounding.FiniteLaw Finset

variable {V Z : Type*} [Fintype V] [DecidableEq V] [LinearOrder Z]
variable (X : SimpleGraph V) [DecidableRel X.Adj]
variable {n m : ℕ}

omit [DecidableEq V] [DecidableRel X.Adj] [Fintype V] in
/-- Greedy acceptance only uses the order of the eligible vertices. -/
theorem accepted_congr_eligible {P : V → Prop} {key key' : V → ℕ}
    (hkey : ∀ u, P u → key u = key' u) (v : V) :
    accepted X P key v ↔ accepted X P key' v := by
  classical
  induction v using (measure key).wf.induction with
  | h v ih =>
    rw [accepted_iff, accepted_iff]
    apply and_congr_right
    intro hv
    constructor
    · intro ha u hadj hlt hu
      have hp := (accepted_iff X _ _ u).mp hu |>.1
      have hlt' : key u < key v := by rwa [hkey u hp, hkey v hv]
      exact ha u hadj hlt' ((ih u hlt').mpr hu)
    · intro ha u hadj hlt hu
      have hp := (accepted_iff X _ _ u).mp hu |>.1
      have hlt' : key' u < key' v := by rwa [← hkey u hp, ← hkey v hv]
      exact ha u hadj hlt' ((ih u hlt).mp hu)

omit [DecidableEq V] [DecidableRel X.Adj] in
theorem shiftAccepted_determinedBy (bin : V → WithBot Z) (r : V → Fin n) (v : V) :
    determinedBy (univ.filter fun u => bin u = bin v)
      (fun a : V → Option (Fin m) => shiftAccepted X bin r a v) := by
  classical
  intro a b h
  have he (u : V) (hu : bin u = bin v) : a u = b u := h u (mem_filter.mpr ⟨mem_univ _, hu⟩)
  have hElig : (fun u => (a u).isSome = true ∧ bin u ≠ ⊥ ∧ bin u = bin v) =
      (fun u => (b u).isSome = true ∧ bin u ≠ ⊥ ∧ bin u = bin v) := by
    funext u
    by_cases hu : bin u = bin v
    · simp [he u hu]
    · simp [hu]
  apply propext
  change accepted X (fun u => (a u).isSome = true ∧ bin u ≠ ⊥ ∧ bin u = bin v)
    (clockKey r a) v ↔ accepted X (fun u => (b u).isSome = true ∧ bin u ≠ ⊥ ∧ bin u = bin v)
    (clockKey r b) v
  rw [hElig]
  exact accepted_congr_eligible X (fun u hu => by simp only [clockKey, timeKey, he u hu.2.2]) v

omit [DecidableRel X.Adj] in
theorem shiftAccepted_chance_independent (bin : V → WithBot Z) (r : V → Fin n)
    (q : V → FiniteLaw (Option (Fin m))) {u v : V} (h : bin u ≠ bin v) :
    (independent q).chance (fun a => shiftAccepted X bin r a u ∧ shiftAccepted X bin r a v) =
      (independent q).chance (fun a => shiftAccepted X bin r a u) *
        (independent q).chance (fun a => shiftAccepted X bin r a v) := by
  classical
  let F (u : V) := univ.filter fun w => bin w = bin u
  let A (u : V) (a : V → Option (Fin m)) := eventIndicator (shiftAccepted X bin r a u)
  have hDis : Disjoint (F u) (F v) := by
    rw [Finset.disjoint_left]
    exact fun w hu hv => h ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)
  have hA (u : V) : determinedBy (F u) (A u) :=
    fun a b h => congrArg eventIndicator (shiftAccepted_determinedBy X bin r u a b h)
  have he (a : V → Option (Fin m)) :
      eventIndicator (shiftAccepted X bin r a u ∧ shiftAccepted X bin r a v) = A u a * A v a := by
    by_cases ha : shiftAccepted X bin r a u <;> simp [eventIndicator, A, ha]
  simp only [chance_eq_mean_indicator, he]
  exact independent_disjoint q _ _ (A u) (A v) (hA u) (hA v) hDis

omit [DecidableEq V] in
/-- The lower-weight neighbours can charge their expected loss to the
higher-weight vertex whose acceptance blocked them. -/
theorem shift_pair_charge_le (bin : V → WithBot Z) (p w : V → ℝ) (d : ℕ)
    (C N M : ℝ) (hC : 0 ≤ C) (hN : 0 < N) (hM : 0 < M)
    (hdeg : ∀ v, X.degree v ≤ d) (hp : ∀ v, 0 ≤ p v)
    (hcap : ∀ v, p v ≤ C / N) (hw : ∀ v, 0 ≤ w v)
    (hsep : ∀ u v, bin v < bin u → p v ≠ 0 → M * w v ≤ w u) :
    (∑ v, ∑ u ∈ X.neighborFinset v with bin v < bin u, w v * (p v * p u)) ≤
      ((d : ℝ) * C / (N * M)) * ∑ u, w u * p u := by
  classical
  have hflip : (∑ v, ∑ u ∈ X.neighborFinset v with bin v < bin u, w v * (p v * p u)) =
      ∑ u, ∑ v ∈ X.neighborFinset u with bin v < bin u, w v * (p v * p u) := by
    simp only [SimpleGraph.neighborFinset_eq_filter, filter_filter, sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
      if_congr (and_congr ⟨fun h => h.symm, fun h => h.symm⟩ Iff.rfl) rfl rfl
  rw [hflip, mul_sum]
  refine sum_le_sum fun u _ => ?_
  let S := (X.neighborFinset u).filter fun v => bin v < bin u
  let B := (C / (N * M)) * (w u * p u)
  have hC₀ := div_nonneg hC (mul_nonneg hN.le hM.le)
  have hB : 0 ≤ B := mul_nonneg hC₀ (mul_nonneg (hw u) (hp u))
  have hCard : (S.card : ℝ) ≤ d := by
    have h := (card_filter_le (X.neighborFinset u) (fun v => bin v < bin u)).trans (hdeg u)
    exact_mod_cast h
  calc
    _ ≤ ∑ _v ∈ S, B := by
      refine sum_le_sum fun v hv => ?_
      by_cases h : p v = 0
      · simpa [h] using hB
      · have hW := (le_div_iff₀ hM).mpr
          (by simpa only [mul_comm M] using hsep u v (mem_filter.mp hv).2 h)
        have hP := mul_le_mul hW (hcap v) (hp v) (div_nonneg (hw u) hM.le)
        calc
          w v * (p v * p u) = (w v * p v) * p u := by ring
          _ ≤ (w u / M * (C / N)) * p u := mul_le_mul_of_nonneg_right hP (hp u)
          _ = B := by unfold B; ring
    _ = (S.card : ℝ) * B := by simp [nsmul_eq_mul]
    _ ≤ (d : ℝ) * B := mul_le_mul_of_nonneg_right hCard hB
    _ = _ := by unfold B; ring

/-- The weighted gain in Section 4.4 from capped bin-acceptance
probabilities and the mass bound on each clock slot. -/
theorem shift_clock_gain [Inhabited (Fin m)] (hdefault : (default : Fin m).val = 0)
    (L : ℕ) (bin : V → WithBot Z) (r : V → Fin n) (hr : Function.Injective r)
    (q : V → FiniteLaw (Option (Fin m))) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (d : ℕ) (hdeg : ∀ v, X.degree v ≤ d) (s C N M : ℝ)
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hN : 0 < N) (hM : 0 < M)
    (hMass : ∀ v a, (q v).mass (some a) ≤ s) :
    let p (v : V) := (independent q).chance (fun a => shiftAccepted X bin r a v)
    (∀ v, p v ≤ C / N) →
    (∀ u v, bin v < bin u → p v ≠ 0 → M * w v ≤ w u) →
    (1 - (d : ℝ) * C / (N * M)) * (∑ v, w v * p v) -
      ((d : ℝ)^L * (((m + L).choose (L + 1) : ℝ) * s^(L + 1))) * (∑ v, w v) ≤
      ∑ v, w v * (shiftClockRule X L bin r hr q).outputProbability univ v := by
  classical
  dsimp only
  intro hcap hsep
  let μ := independent q
  let p (v : V) := μ.chance (fun a => shiftAccepted X bin r a v)
  let E := (d : ℝ)^L * (((m + L).choose (L + 1) : ℝ) * s^(L + 1))
  let S (v : V) := (X.neighborFinset v).filter fun u => bin v < bin u
  let Rule := shiftClockRule X L bin r hr q
  have hOut (v : V) : p v ≤ Rule.outputProbability univ v + E +
      ∑ u ∈ S v, p v * p u := by
    let A (a : V → Option (Fin m)) := v ∈ Rule.output univ a
    let B (a : V → Option (Fin m)) := descending X
      (fun u => (a u).isSome = true ∧ bin u ≠ ⊥ ∧ bin u = bin v) (clockKey r a) v L
    let C (a : V → Option (Fin m)) := ∃ u ∈ S v, shiftAccepted X bin r a v ∧ shiftAccepted X bin
      r a u
    have he (a : V → Option (Fin m)) : shiftAccepted X bin r a v → A a ∨ B a ∨ C a := by
      intro h
      by_cases hb : B a
      · exact Or.inr (Or.inl hb)
      · have hGood : shiftGood X bin r a L v := ⟨h, hb⟩
        by_cases hc : ∃ u ∈ S v, shiftGood X bin r a L u
        · obtain ⟨u, hu, hg⟩ := hc
          exact Or.inr (Or.inr ⟨u, hu, h, hg.1⟩)
        · left
          exact (shiftClockRule_output_iff X hdefault L bin r hr q a v).mpr
            ⟨hGood, fun u hadj hlt hgu => hc ⟨u, mem_filter.mpr
              ⟨(X.mem_neighborFinset v u).mpr hadj, hlt⟩, hgu⟩⟩
    have hB : μ.chance B ≤ E :=
      chance_descending_le X r q (fun u => bin u ≠ ⊥ ∧ bin u = bin v) s hs hMass d L hdeg v
    have hC' : μ.chance C ≤ ∑ u ∈ S v, p v * p u := by
      refine (μ.chance_finite_union_le (S v)
        (fun u a => shiftAccepted X bin r a v ∧ shiftAccepted X bin r a u)).trans_eq ?_
      exact sum_congr rfl fun u hu => shiftAccepted_chance_independent X bin r q
        (ne_of_lt (mem_filter.mp hu).2)
    have hA : μ.chance A = Rule.outputProbability univ v := by
      unfold LocalRule.outputProbability Rule
      rw [shiftClockRule_draw]
    have hOr := (μ.chance_or_le A (fun a => B a ∨ C a)).trans
      (add_le_add_right (μ.chance_or_le B C) _)
    have hAll := (μ.chance_mono he).trans hOr
    change p v ≤ _ at hAll
    linarith only [hAll, hA, hB, hC']
  have hAll (v : V) : w v * p v ≤ w v * Rule.outputProbability univ v + w v * E +
      ∑ u ∈ S v, w v * (p v * p u) := by
    simpa only [mul_add, mul_sum] using mul_le_mul_of_nonneg_left (hOut v) (hw v)
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun v _ => hAll v)
  simp only [sum_add_distrib, ← sum_mul] at hsum
  have hCharge := shift_pair_charge_le X bin p w d C N M hC hN hM hdeg
    (fun v => chance_nonneg _ _) hcap hw hsep
  change (1 - (d : ℝ) * C / (N * M)) * (∑ v, w v * p v) - E * (∑ v, w v) ≤
    ∑ v, w v * Rule.outputProbability univ v
  change (∑ v, ∑ u ∈ S v, w v * (p v * p u)) ≤ _ at hCharge
  ring_nf at hsum hCharge ⊢
  linarith only [hsum, hCharge]

end EN.Samplers
end

/- EN.Samplers.Deletion -/
section
/- Availability and the vertex-induced deletion graphs of Section 4.3. -/

namespace EN.Samplers

open Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertices left after deleting the neighbourhoods of all accepted edges. -/
def survivingVertices (I : Finset (Edge G)) : Set V :=
  {v | ∀ e ∈ I, v ∉ deletionSet G e}

theorem edge_mem_surviving_iff_available (I : Finset (Edge G)) (f : Edge G) :
    (∀ v ∈ f.val, v ∈ survivingVertices G I) ↔ available (conflictGraph G) I f := by
  have heSelf (e : Edge G) : e ∈ closedConflictSet G e := by
    obtain ⟨⟨x, y⟩, he⟩ := e
    exact (mem_closedConflictSet _ _).mpr
      ⟨x, Sym2.mem_mk_left _ _, y, Sym2.mem_mk_right _ _, G.mem_edgeSet.mp he⟩
  have heClosed (e : Edge G) : f ∈ closedConflictSet G e ↔ f = e ∨ Conflict G f e := by
    constructor
    · intro h
      by_cases heq : f = e
      · exact Or.inl heq
      · obtain ⟨x, hx, y, hy, hadj⟩ := (mem_closedConflictSet _ _).mp h
        exact Or.inr ⟨heq, y, hy, x, hx, Or.inr hadj.symm⟩
    · rintro (rfl | h)
      · exact heSelf _
      · exact (mem_closedConflictSet_comm _ _).mp (closedConflict_of_conflict G h)
  have h : (∀ v ∈ f.val, v ∈ survivingVertices G I) ↔
      ∀ e ∈ I, f ∉ closedConflictSet G e := by
    simp only [survivingVertices, Set.mem_ofPred_eq, closedConflictSet, mem_filter, mem_univ,
      true_and, Finset.Nonempty, mem_inter, Sym2.mem_toFinset, not_exists, not_and]
    constructor
    · exact fun h e he v hv => h v hv e he
    · exact fun h v hv e he => h e he v hv
  rw [h]
  simp_rw [heClosed, not_or]
  constructor
  · exact fun h => ⟨fun hf => (h _ hf).1 rfl, fun e he => (h e he).2⟩
  · exact fun h e he => ⟨fun hEq => h.1 (hEq.symm ▸ he), h.2 e he⟩

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem survives_mappedEdge {S : Set V} (f : Edge (G.induce S)) :
    ∀ v ∈ ((SimpleGraph.Embedding.induce (G := G) S).mapEdgeSet f).val, v ∈ S := by
  classical
  intro v hv
  change v ∈ f.val.map Subtype.val at hv
  obtain ⟨w, _, rfl⟩ := Sym2.mem_map.mp hv
  exact w.property

theorem survivingVertices_insert {I : Finset (Edge G)} (e : Edge G) :
    survivingVertices G (insert e I) = {v ∈ survivingVertices G I | v ∉ deletionSet G e} := by
  ext v
  simp only [survivingVertices, Set.mem_ofPred_eq, mem_insert]
  constructor
  · exact fun h => ⟨fun f hf => h f (Or.inr hf), h e (Or.inl rfl)⟩
  · rintro ⟨h, he⟩ f (rfl | hf)
    · exact he
    · exact h f hf

theorem mem_deletionSet_of_induce_iff (S : Set V) [Fintype S]
    [DecidableEq S] [DecidableRel (G.induce S).Adj]
    (e : Edge (G.induce S)) (v : S) :
    v ∈ deletionSet (G.induce S) e ↔
      v.val ∈ deletionSet G ((SimpleGraph.Embedding.induce (G := G) S).mapEdgeSet e) := by
  have hv : ∀ u : V,
      u ∈ ((SimpleGraph.Embedding.induce (G := G) S).mapEdgeSet e).val ↔
        ∃ w ∈ e.val, w.val = u := fun u => Sym2.mem_map
  simp only [deletionSet, mem_biUnion, Sym2.mem_toFinset, SimpleGraph.mem_neighborFinset, hv]
  constructor
  · rintro ⟨w, hw, hAdj⟩
    exact ⟨w.val, ⟨w, hw, rfl⟩, hAdj⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, hAdj⟩
    exact ⟨w, hw, hAdj⟩

/-- Deleting the neighbourhood of an available edge after earlier deletions
is the same induced graph as deleting all neighbourhoods together. -/
def induceAfterInsertIso {I : Finset (Edge G)}
    [Fintype (survivingVertices G I)] [DecidableEq (survivingVertices G I)]
    [DecidableRel (G.induce (survivingVertices G I)).Adj]
    (e : Edge (G.induce (survivingVertices G I))) :
    let S := survivingVertices G I
    let J := G.induce S
    let ι := SimpleGraph.Embedding.induce (G := G) S
    J.induce {v | v ∉ deletionSet J e} ≃g G.induce (survivingVertices G (insert (ι.mapEdgeSet e) I))
      := by
  classical
  dsimp only
  let S := survivingVertices G I
  let J := G.induce S
  let f := (SimpleGraph.Embedding.induce (G := G) S).mapEdgeSet e
  let S' := survivingVertices G (insert f I)
  have hEq (v : S) : v ∈ deletionSet J e ↔ v.val ∈ deletionSet G f :=
    mem_deletionSet_of_induce_iff G S e v
  have hmem (v : V) : v ∈ S' ↔ v ∈ S ∧ v ∉ deletionSet G f := by
    change v ∈ survivingVertices G (insert f I) ↔ _
    rw [survivingVertices_insert]
    rfl
  refine ⟨⟨fun v => ⟨v.val.val, (hmem _).mpr
    ⟨v.val.property, fun h => v.property ((hEq v.val).mpr h)⟩⟩,
    fun v => ⟨⟨v.val, ((hmem _).mp v.property).1⟩,
      fun h => ((hmem _).mp v.property).2 ((hEq _).mp h)⟩,
    fun _ => Subtype.ext (Subtype.ext rfl), fun _ => Subtype.ext rfl⟩, ?_⟩
  intro x y
  rfl

end EN.Samplers
end

/- EN.Samplers.Potential -/
section
/- The deletion potential on the surviving graph in Section 4.3. -/

namespace EN

open Finset

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Relabelling an induced graph preserves its deletion potential. -/
theorem potential_iso (ι : G ≃g H) (D : ℕ) (w : Edge H → ℝ) :
    potential G D (fun e => w (ι.mapEdgeSet e)) = potential H D w := by
  unfold potential
  apply Fintype.sum_equiv ι.mapEdgeSet
  intro e
  congr 2
  obtain ⟨⟨x, y⟩, hxy⟩ := e
  change edgeSlack G D ⟨s(x, y), hxy⟩ =
    edgeSlack H D ⟨s(ι x, ι y), _⟩
  rw [edgeSlack_mk D (G.mem_edgeSet.mp hxy), edgeSlack_mk D (ι.map_adj_iff.mpr
    (G.mem_edgeSet.mp hxy)), ι.degree_eq, ι.degree_eq]

omit [DecidableEq V] in
theorem induced_maxDegree_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] (D : ℕ) (hD : G.maxDegree ≤ D) :
    (G.induce S).maxDegree ≤ D :=
  (G.induce S).maxDegree_le_of_forall_degree_le D fun v =>
    (degree_le_of_embedding (SimpleGraph.Embedding.induce (G := G) S) v).trans
      ((G.degree_le_maxDegree v.val).trans hD)

namespace Samplers

open Extension

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Potential of the induced graph remaining after accepting I, with weights
restricted from the host edges. -/
noncomputable def binPotential (D : ℕ) (I : Finset (Edge G)) (w : Edge G → ℝ) : ℝ := by
  classical
  let S := survivingVertices G I
  let ι := SimpleGraph.Embedding.induce (G := G) S
  exact potential (G.induce S) D (fun e => w (ι.mapEdgeSet e))

open Classical in
theorem binPotential_drop (D : ℕ) (I : Finset (Edge G)) (w : Edge G → ℝ)
    (e : Edge (G.induce (survivingVertices G I))) :
    let S := survivingVertices G I
    let J := G.induce S
    let ι := SimpleGraph.Embedding.induce (G := G) S
    binPotential G D I w - binPotential G D (insert (ι.mapEdgeSet e) I) w =
      loss J D (fun f => w (ι.mapEdgeSet f)) e := by
  classical
  dsimp only
  unfold binPotential loss
  congr 1
  rw [← potential_iso (induceAfterInsertIso G e)]
  congr 1
  funext f
  congr 1
  apply Subtype.ext
  change (f.val.map (induceAfterInsertIso G e)).map Subtype.val =
    (f.val.map Subtype.val).map Subtype.val
  rw [Sym2.map_map, Sym2.map_map]
  rfl

/-- The edges of the remaining induced graph are exactly the available
edges of the conflict graph. -/
noncomputable def availableEdgeEquiv (I : Finset (Edge G)) :
    Edge (G.induce (survivingVertices G I)) ≃
      {e : Edge G // available (conflictGraph G) I e} := by
  let ι := SimpleGraph.Embedding.induce (G := G) (survivingVertices G I)
  refine Equiv.ofBijective (fun e => ⟨ι.mapEdgeSet e,
    (edge_mem_surviving_iff_available G I _).mp (survives_mappedEdge G e)⟩) ?_
  constructor
  · intro e f h
    exact ι.mapEdgeSet.injective (congrArg Subtype.val h)
  · intro e
    obtain ⟨f, hf⟩ := exists_induced_edge_lift G _ e.val
      ((edge_mem_surviving_iff_available G I _).mpr e.property)
    exact ⟨f, Subtype.ext hf⟩

/-- The coefficient of a host edge's weight in the surviving potential. -/
noncomputable def binCoefficient (D : ℕ) (I : Finset (Edge G)) (e : Edge G) : ℝ := by
  classical
  let J := G.induce (survivingVertices G I)
  exact if he : available (conflictGraph G) I e then
    Φ (edgeSlack J D ((availableEdgeEquiv G I).symm ⟨e, he⟩)) else 0

open Classical in
theorem binCoefficient_bounds (D : ℕ) (I : Finset (Edge G)) (hD : G.maxDegree ≤ D) (e : Edge G) :
    (if available (conflictGraph G) I e then 2 else 0) ≤ binCoefficient G D I e ∧
      binCoefficient G D I e ≤ (if available (conflictGraph G) I e then 12 else 0) := by
  classical
  unfold binCoefficient
  split
  · rename_i he
    simp only [he]
    obtain ⟨h₀, h₂⟩ := edgeSlack_bounds (induced_maxDegree_le G (survivingVertices G I) D hD)
      ((availableEdgeEquiv G I).symm ⟨e, he⟩)
    have hl := Φ_mono_nonneg (x := 0) le_rfl h₀
    have hu := Φ_mono_nonneg h₀ h₂
    norm_num [Φ] at hl hu ⊢
    exact ⟨hl, hu⟩
  · rename_i he
    simp [he]

theorem binPotential_eq_sum (D : ℕ) (I : Finset (Edge G)) (w : Edge G → ℝ) :
    binPotential G D I w = ∑ e, w e * binCoefficient G D I e := by
  classical
  let J := G.induce (survivingVertices G I)
  let ι := SimpleGraph.Embedding.induce (G := G) (survivingVertices G I)
  let E := availableEdgeEquiv G I
  calc
    binPotential G D I w = ∑ e : Edge J, w (ι.mapEdgeSet e) * Φ (edgeSlack J D e) := rfl
    _ = ∑ e : {e : Edge G // available (conflictGraph G) I e},
        w e.val * binCoefficient G D I e.val := by
      apply Fintype.sum_equiv E
      intro e
      have he : (E e).val = ι.mapEdgeSet e := rfl
      have hA : available (conflictGraph G) I (E e).val := (E e).property
      unfold binCoefficient
      rw [dite_eq_left hA]
      change w (ι.mapEdgeSet e) * Φ (edgeSlack J D e) =
        w (E e).val * Φ (edgeSlack J D (E.symm (E e)))
      rw [E.symm_apply_apply, he]
    _ = _ := by
      rw [← Finset.sum_subtype (univ.filter fun e => available (conflictGraph G) I e)
        (fun e => by simp) (fun e => w e * binCoefficient G D I e), sum_filter]
      apply sum_congr rfl
      intro e _
      by_cases he : available (conflictGraph G) I e <;> simp [binCoefficient, he]

open Classical in
theorem binPotential_bounds (D : ℕ) (I : Finset (Edge G)) (hD : G.maxDegree ≤ D)
    (w : Edge G → ℝ) (hw : ∀ e, 0 ≤ w e) :
    2 * (∑ e, if available (conflictGraph G) I e then w e else 0) ≤ binPotential G D I w ∧
      binPotential G D I w ≤ 12 * ∑ e, if available (conflictGraph G) I e then w e else 0 := by
  classical
  rw [binPotential_eq_sum, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine sum_le_sum fun e _ => ?_
    have h := mul_le_mul_of_nonneg_left (binCoefficient_bounds G D I hD e).1 (hw e)
    by_cases he : available (conflictGraph G) I e <;> simpa [he, mul_comm] using h
  · refine sum_le_sum fun e _ => ?_
    have h := mul_le_mul_of_nonneg_left (binCoefficient_bounds G D I hD e).2 (hw e)
    by_cases he : available (conflictGraph G) I e <;> simpa [he, mul_comm] using h

theorem binPotential_nonneg (D : ℕ) (I : Finset (Edge G)) (hD : G.maxDegree ≤ D)
    (w : Edge G → ℝ) (hw : ∀ e, 0 ≤ w e) :
    0 ≤ binPotential G D I w :=
  le_trans (by
    classical
    exact mul_nonneg (by norm_num) (sum_nonneg fun e _ => by split <;> simp [hw e]))
    (binPotential_bounds G D I hD w hw).1

theorem binPotential_le_sum (D : ℕ) (I : Finset (Edge G)) (hD : G.maxDegree ≤ D)
    (w : Edge G → ℝ) (hw : ∀ e, 0 ≤ w e) :
    binPotential G D I w ≤ 12 * ∑ e, w e := by
  classical
  refine (binPotential_bounds G D I hD w hw).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact sum_le_sum fun e _ => by split <;> simp [hw e]

theorem binPotential_change_le (D : ℕ) (I : Finset (Edge G)) (hD : G.maxDegree ≤ D)
    (w z : Edge G → ℝ) (hwz : ∀ e, z e ≤ w e) :
    binPotential G D I w - binPotential G D I z ≤ 12 * (∑ e, (w e - z e)) := by
  classical
  rw [binPotential_eq_sum, binPotential_eq_sum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← sub_mul, mul_comm (12 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hwz e))
  exact (binCoefficient_bounds G D I hD e).2.trans (by split <;> norm_num)

/-- The weighted deletion-loss bound in Section 4.1, for the full host edge set. -/
def WeightedLossBound (D : ℕ) (Λ : ℝ) : Prop := by
  classical
  exact ∀ S : Set V, let J := G.induce S
    ∀ w : Edge J → ℝ, (∀ e, 0 ≤ w e) →
      (∑ e, w e * loss J D w e) ≤ Λ * (D : ℝ)^2 * W₂ J w

open Classical in
theorem binPotential_weighted_drop_le (D : ℕ) (Λ : ℝ) (hLoss : WeightedLossBound G D Λ)
    (I : Finset (Edge G)) (w : Edge G → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (∑ e, if available (conflictGraph G) I e then
      w e * (binPotential G D I w - binPotential G D (insert e I) w) else 0) ≤
      Λ * (D : ℝ)^2 * ∑ e, if available (conflictGraph G) I e then w e ^ 2 else 0 := by
  classical
  let S := survivingVertices G I
  let J := G.induce S
  let ι := SimpleGraph.Embedding.induce (G := G) S
  let E := availableEdgeEquiv G I
  let w' (e : Edge J) := w (ι.mapEdgeSet e)
  have hEq (e : Edge J) : (E e).val = ι.mapEdgeSet e := rfl
  have hsum (g : Edge G → ℝ) :
      (∑ e, if available (conflictGraph G) I e then g e else 0) = ∑ e : Edge J, g (ι.mapEdgeSet e)
        := by
    rw [← sum_filter, Finset.sum_subtype (p := available (conflictGraph G) I) _ (fun e => by
      simp) g]
    apply Fintype.sum_equiv E.symm
    intro e
    change g e.val = g (ι.mapEdgeSet (E.symm e))
    rw [← hEq, E.apply_symm_apply]
  rw [hsum, hsum]
  have heq (e : Edge J) : binPotential G D I w - binPotential G D (insert (ι.mapEdgeSet e) I) w =
      loss J D w' e := binPotential_drop G D I w e
  simp_rw [heq]
  exact hLoss S w' (fun e => hw (ι.mapEdgeSet e))

end Samplers
end EN
end
