/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Bins.Dense
public import LeanPool.OrdinaryChowla.Entropy.Slot
public import LeanPool.OrdinaryChowla.Entropy.StageBins
public import LeanPool.OrdinaryChowla.Sample.Ranges
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Disjoint slots on the deterministic schedule

The slots are sampled once for each site. A stage is a row of consecutive
sites and a block consists of all rows before a given cut. The growth of
the schedule pays for the product of the upper endpoints.
-/

@[expose] public section
noncomputable section

/-! ## Slots of prescribed mass with deterministic cutoffs

Accumulate dyadic bands. The increments of the double logarithm
telescope, so the upper cutoff can be fixed before any bin is chosen.
-/

section

open Finset Chowla.Entropy
namespace Chowla.Bins

variable {n Y : ℕ} {A B Z v : ℝ} {s t : Slot}

theorem Admissible.weaken {a z : ℝ} (h : Admissible n A Z s)
    (ha : a ≤ A) (hz : Z ≤ z) : Admissible n a z s :=
  ⟨fun i => ha.trans (h.lo i), fun i p hp => (h.hi i p hp).trans_le hz,
    h.narrow, h.size, h.cap⟩

theorem Admissible.disjoint (hs : Admissible n A B s) (ht : Admissible n B Z t)
    (i : s.Label) (j : t.Label) : Disjoint (s.bin i).S (t.bin j).S :=
  disjoint_left.mpr fun p hp hq =>
    (hs.hi i p hp).not_ge ((ht.lo j).trans ((t.bin j).lo p hq))

theorem Admissible.append (hs : Admissible n A B s) (ht : Admissible n B Z t)
    (hab : A ≤ B) (hbz : B ≤ Z) :
    ∃ u : Slot, u.V = s.V + t.V ∧ Admissible n A Z u := by
  let b : s.Label ⊕ t.Label → Bin := Sum.elim s.bin t.bin
  have hd (i j : s.Label ⊕ t.Label) (hne : i ≠ j) : Disjoint (b i).S (b j).S := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact s.disj i j (fun e => hne (congrArg _ e))
      | inr j => exact hs.disjoint ht i j
    | inr i =>
      cases j with
      | inl j => exact (hs.disjoint ht j i).symm
      | inr j => exact t.disj i j (fun e => hne (congrArg _ e))
  have hf (i : s.Label ⊕ t.Label) : Fits n A Z (b i) := by
    cases i with
    | inl i => exact (hs.weaken le_rfl hbz).fits i
    | inr i => exact (ht.weaken hab le_rfl).fits i
  have he : (∑ i, (b i).mass) = s.V + t.V := by
    rw [Fintype.sum_sum_type]
    rfl
  obtain ⟨u, hu, hf⟩ := pack b hd hf (he.symm ▸ add_pos s.V_pos t.V_pos)
  exact ⟨u, hu.trans he, hf⟩

/-- Stop accumulating bins once the requested mass is reached. -/
theorem Admissible.trim (hs : Admissible n A Z s) (hv : 0 < v) (h : v ≤ s.V) :
    ∃ t : Slot, v ≤ t.V ∧ t.V ≤ v + 1 ∧ Admissible n A Z t := by
  have aux (I : Finset s.Label) (hI : v ≤ ∑ i ∈ I, (s.bin i).mass) :
      ∃ J : Finset s.Label, v ≤ ∑ i ∈ J, (s.bin i).mass ∧
        (∑ i ∈ J, (s.bin i).mass) ≤ v + 1 := by
    induction I using Finset.induction_on with
    | empty => rw [sum_empty] at hI; exact (hv.not_ge hI).elim
    | @insert i I hi ih =>
      by_cases h' : v ≤ ∑ j ∈ I, (s.bin j).mass
      · exact ih h'
      refine ⟨insert i I, hI, ?_⟩
      rw [sum_insert hi]
      linarith only [h', (s.bin i).mass_le_one]
  obtain ⟨J, hlo, hhi⟩ := aux univ h
  let b : ↥J → Bin := fun i => s.bin i.val
  have he : (∑ i, (b i).mass) = ∑ i ∈ J, (s.bin i).mass :=
    sum_coe_sort J (fun i => (s.bin i).mass)
  obtain ⟨t, ht, hf⟩ := pack b
    (fun i j h => s.disj _ _ fun he => h (Subtype.ext he)) (fun i => hs.fits i.val)
    (hv.trans_le (hlo.trans_eq he.symm))
  rw [← he, ← ht] at hlo hhi
  exact ⟨t, hlo, hhi, hf⟩

private theorem log_increment (d : Shell.Large n Y) :
    Real.log (Real.log (2 * (Y : ℝ))) - Real.log (Real.log Y) ≤
      32 * (1 / (32 * Real.log Y)) := by
  have hY := Shell.pos d
  have hlog : 0 < Real.log Y := by linarith only [Shell.log_lower d]
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [Real.log_mul (by norm_num) hY.ne', ← Real.log_div (by positivity) hlog.ne']
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  field_simp
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Total mass on consecutive complete dyadic bands. -/
theorem accumulated (d : Shell.Large n Y) (k : ℕ) :
    ∃ s : Slot, Real.log (Real.log ((Y : ℝ) * 2 ^ (k + 1))) - Real.log (Real.log Y) ≤
      32 * s.V ∧ Admissible n Y ((Y : ℝ) * 2 ^ (k + 1)) s := by
  induction k with
  | zero =>
    obtain ⟨s, hm, hs⟩ := Shell.exists_slot d
    rw [pow_one, mul_comm (Y : ℝ)]
    exact ⟨s, (log_increment d).trans (mul_le_mul_of_nonneg_left hm (by norm_num)), hs⟩
  | succ k ih =>
    obtain ⟨s, hms, hs⟩ := ih
    let D := Y * 2 ^ (k + 1)
    have hYD : Y ≤ D := Nat.le_mul_of_pos_right _ (by positivity)
    have hYD' : (Y : ℝ) ≤ D := by exact_mod_cast hYD
    have hD : (D : ℝ) = (Y : ℝ) * 2 ^ (k + 1) := by unfold D; push_cast; rfl
    have d' : Shell.Large n D := ⟨d.hn, d.hY.trans hYD, d.hnY.trans hYD'⟩
    obtain ⟨t, hmt, ht⟩ := Shell.exists_slot d'
    rw [← hD] at hms hs
    obtain ⟨u, hu, hf⟩ := hs.append ht hYD' (by linarith only [Shell.pos d'])
    have he : (Y : ℝ) * 2 ^ (k + 1 + 1) = 2 * (D : ℝ) := by
      rw [pow_succ _ (k + 1), ← mul_assoc, ← hD, mul_comm]
    rw [he]
    refine ⟨u, ?_, hf⟩
    rw [hu]
    linarith only [hms, hmt, log_increment d']

private theorem ceiling_cost (hA : 200 ^ 4 ≤ A) (hv : 1 ≤ v) :
    2 * (⌈A⌉₊ : ℝ) ^ Real.exp (32 * v) ≤ A ^ Real.exp (34 * v) := by
  have hA0 : 0 < A := by linarith
  have hA2 : 2 ≤ A := by linarith
  have hB0 : 0 < (⌈A⌉₊ : ℝ) := hA0.trans_le (Nat.le_ceil A)
  have hB : (⌈A⌉₊ : ℝ) ≤ A ^ 2 := by
    nlinarith only [hA2, Nat.ceil_lt_add_one hA0.le]
  have hlB := Real.log_le_log hB0 hB
  rw [Real.log_pow, Nat.cast_ofNat] at hlB
  have hlA : 0 < Real.log A := Real.log_pos (by linarith)
  have he1 : 1 ≤ Real.exp (32 * v) := Real.one_le_exp (by linarith)
  have he2 : 3 ≤ Real.exp (2 * v) := by linarith only [hv, Real.add_one_le_exp (2 * v)]
  rw [Real.le_rpow_iff_log_le (by positivity) hA0,
    Real.log_mul (by norm_num) (by positivity), Real.log_rpow hB0,
    show 34 * v = 32 * v + 2 * v by ring, Real.exp_add]
  calc
    _ ≤ Real.exp (32 * v) * Real.log A + Real.exp (32 * v) * (2 * Real.log A) :=
      add_le_add ((Real.log_le_log (by norm_num) hA2).trans
        (le_mul_of_one_le_left hlA.le he1))
        (mul_le_mul_of_nonneg_left hlB (Real.exp_pos _).le)
    _ = Real.exp (32 * v) * 3 * Real.log A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he2 (Real.exp_pos _).le) hlA.le

/-- Construct a slot of prescribed mass. All primes lie below the indicated
deterministic cutoff, and every bin has a narrow range and a small cap. -/
theorem exists_slot_bounded (hn : 2 ≤ n) (hA : 200 ^ 4 ≤ A)
    (hnA : 4096 * (n : ℝ) ^ 4 ≤ A) (hv : 1 ≤ v) :
    ∃ s : Slot, v ≤ s.V ∧ s.V ≤ v + 1 ∧ Admissible n A (A ^ Real.exp (34 * v)) s := by
  let B := ⌈A⌉₊
  have hAB : A ≤ B := Nat.le_ceil _
  have hB : 200 ^ 4 ≤ B := by exact_mod_cast hA.trans hAB
  have d : Shell.Large n B := ⟨hn, hB, hnA.trans hAB⟩
  have hB0 := Shell.pos d
  have hB1 : 1 ≤ (B : ℝ) := by linarith
  have hlog : 0 < Real.log B := by linarith only [Shell.log_lower d]
  let T := (B : ℝ) ^ Real.exp (32 * v)
  have hBT : (B : ℝ) ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB1
      (Real.one_le_exp (by linarith : 0 ≤ 32 * v))
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div hB0).mpr hBT)
    (by norm_num : (1 : ℝ) < 2)
  have hlo : T ≤ (B : ℝ) * 2 ^ (k + 1) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hB0).mp hk').le
  have hhi : (B : ℝ) * 2 ^ (k + 1) ≤ A ^ Real.exp (34 * v) := by
    apply le_trans _ (ceiling_cost hA hv)
    calc
      _ = 2 * (2 ^ k * (B : ℝ)) := by rw [pow_succ]; ring
      _ ≤ 2 * T := mul_le_mul_of_nonneg_left ((le_div_iff₀ hB0).mp hk) (by norm_num)
  obtain ⟨s, hm, hs⟩ := accumulated d k
  have hlogT : Real.log T = Real.exp (32 * v) * Real.log B := Real.log_rpow hB0 _
  have hT : 0 < Real.log T := hlogT.symm ▸ mul_pos (Real.exp_pos _) hlog
  have hmax := Real.log_le_log hT (Real.log_le_log (hB0.trans_le hBT) hlo)
  rw [hlogT, Real.log_mul (Real.exp_pos _).ne' hlog.ne', Real.log_exp] at hmax
  exact (hs.weaken hAB hhi).trim (by linarith only [hv]) (by linarith only [hm, hmax])

theorem exists_slot (hn : 2 ≤ n) (hA : 200 ^ 4 ≤ A)
    (hnA : 4096 * (n : ℝ) ^ 4 ≤ A) (hv : 1 ≤ v) :
    ∃ s : Slot, v ≤ s.V ∧ Admissible n A (A ^ Real.exp (34 * v)) s := by
  obtain ⟨s, hlo, _, hs⟩ := exists_slot_bounded hn hA hnA hv
  exact ⟨s, hlo, hs⟩

end Chowla.Bins

end

open Finset Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen)
namespace Chowla.Bins

/-- A schedule of admissible prime bins with a bound on their combined volume. -/
structure Supply (Q : ℕ) where
  ranges : Ranges Q
  /-- Prime bin assigned to each position of the schedule. -/
  site : ℕ → Slot
  volume : ∀ t, v Q t ≤ (site t).V
  volume_le : ∀ t, (site t).V ≤ v Q t + 1
  adm : ∀ t, Admissible (n Q) ((X Q t) ^ 4) (((X Q t) ^ 4) ^ Real.exp (34 * v Q t)) (site t)

namespace Supply

variable {Q : ℕ}

theorem «exists» (h : Ranges Q) : Nonempty (Supply Q) := by
  have hl (t : ℕ) : X Q 0 ≤ (X Q t) ^ 4 := (X_mono Q (Nat.zero_le t)).trans
    (le_self_pow₀ (X_gt_one Q t).le (by decide))
  let slots (t : ℕ) := exists_slot_bounded h.hn
    (h.large.trans (hl t)) (h.wide.trans (hl t)) (h.hv t)
  exact ⟨⟨h, fun t => (slots t).choose, fun t => (slots t).choose_spec.1,
    fun t => (slots t).choose_spec.2.1, fun t => (slots t).choose_spec.2.2⟩⟩

variable (s : Supply Q)

/-- The `i`th bin in the block starting at `j * k Q`. -/
abbrev stage (j : ℕ) (i : Fin (k Q)) : Slot := s.site (j * k Q + i.val)
/-- The scheduled bin indexed by a block and a position within that block. -/
abbrev block (r : ℕ) (ji : Fin r × Fin (k Q)) : Slot := s.stage ji.1.val ji.2

theorem site_X (t : ℕ) (a : (s.site t).Label) :
    X Q t * ((s.site t).bin a).x ≤ X Q (t + 1) := by
  obtain ⟨p, hp⟩ := card_pos.mp ((s.site t).bin a).m_pos
  exact (mul_le_mul_of_nonneg_left ((((s.site t).bin a).lo p hp).trans
    ((s.adm t).hi a p hp).le) (X_pos ..).le).trans (s.ranges.next t)

theorem site_lower (t : ℕ) : ∀ p ∈ (s.site t).S, X Q t < (p : ℝ) := by
  intro p hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hp
  exact (lt_self_pow₀ (X_gt_one Q t) (by decide : 1 < 4)).trans_le
    (((s.adm t).lo a).trans (((s.site t).bin a).lo p ha))

theorem site_upper (t : ℕ) : ∀ p ∈ (s.site t).S, (p : ℝ) < X Q (t + 1) := by
  intro p hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hp
  exact ((s.adm t).hi a p ha).trans_le
    ((le_mul_of_one_le_left (by have := X_pos Q t; positivity)
      (X_gt_one Q t).le).trans (s.ranges.next t))

theorem site_separate : StageBins.Separate s.site := by
  have disj (i j : ℕ) (h : i < j) : Disjoint (s.site i).S (s.site j).S := by
    refine disjoint_left.mpr fun p hi hj => ?_
    exact (s.site_lower j p hj).not_ge ((s.site_upper i p hi).le.trans (X_mono Q h))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact disj i j h
  · exact (disj j i h).symm

theorem stage_separate (j : ℕ) : StageBins.Separate (s.stage j) := by
  intro i i' h
  exact s.site_separate (show j * k Q + i.val ≠ j * k Q + i'.val from
    fun he => h (Fin.ext (Nat.add_left_cancel he)))

theorem stage_lower (j : ℕ) : ∀ p ∈ StageBins.S (s.stage j), X Q (j * k Q) < (p : ℝ) := by
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  exact (X_mono Q (Nat.le_add_right _ i.val)).trans_lt (s.site_lower _ p hi)

theorem stage_upper (j : ℕ) :
    ∀ p ∈ StageBins.S (s.stage j), (p : ℝ) < X Q ((j + 1) * k Q) := by
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  apply (s.site_upper (j * k Q + i.val) p hi).trans_le
  apply X_mono
  rw [Nat.succ_mul, Nat.add_assoc]
  exact Nat.add_le_add_left i.isLt _

theorem stage_coprime (j : ℕ) {M : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ M → (p : ℝ) ≤ X Q (j * k Q)) :
    (StageBins.q (s.stage j)).Coprime M := by
  refine Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_left fun a _ =>
    Nat.Coprime.prod_left fun p hp => ?_
  have hmem : p ∈ StageBins.S (s.stage j) :=
    mem_biUnion.mpr ⟨i, mem_univ _, (s.stage j i).bin_subset a hp⟩
  have hprime := StageBins.prime _ hmem
  exact hprime.coprime_iff_not_dvd.mpr fun hd =>
    (s.stage_lower j p hmem).not_ge (h p hprime hd)

theorem block_separate (r : ℕ) : StageBins.Separate (s.block r) := by
  have disj (i j : Fin r × Fin (k Q)) (h : i.1.val < j.1.val) :
      Disjoint (s.block r i).S (s.block r j).S := by
    refine disjoint_left.mpr fun p hi hj => ?_
    have hlo := s.stage_lower j.1.val p (mem_biUnion.mpr ⟨j.2, mem_univ _, hj⟩)
    have hhi := s.stage_upper i.1.val p (mem_biUnion.mpr ⟨i.2, mem_univ _, hi⟩)
    exact hlo.not_ge (hhi.le.trans (X_mono Q (Nat.mul_le_mul_right _ h)))
  rintro ⟨i, x⟩ ⟨j, y⟩ hij
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact disj (i, x) (j, y) h
  · have he : i = j := Fin.ext h
    subst j
    exact s.stage_separate i.val (show x ≠ y by rintro rfl; exact hij rfl)
  · exact (disj (j, y) (i, x) h).symm

theorem block_lower (r : ℕ) : ∀ p ∈ StageBins.S (s.block r), 2 * Q < p := by
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  have hl := s.stage_lower i.1.val p (mem_biUnion.mpr ⟨i.2, mem_univ _, hi⟩)
  have hQ : (2 : ℝ) ≤ Q := by exact_mod_cast s.ranges.hQ
  have h : 2 * (Q : ℝ) < (p : ℝ) :=
    (le_self_pow₀ (by linarith : 1 ≤ 2 * (Q : ℝ)) (by decide : (2 : ℕ) ≠ 0)).trans_lt
      ((s.ranges.base.trans (X_mono Q (Nat.zero_le _))).trans_lt hl)
  exact_mod_cast h

/-- A consecutive family of one-step growth bounds telescopes. -/
private theorem chain (Y : ℕ → ℝ) {r : ℕ} (f : Fin r → ℝ)
    (hf : ∀ i, 0 ≤ f i) (h : ∀ i, Y i.val * f i ≤ Y (i.val + 1)) :
    Y 0 * ∏ i, f i ≤ Y r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (ih (fun i => f i.castSucc) (fun i => hf i.castSucc) (fun i => h i.castSucc))
        (hf _)).trans (h (Fin.last r))

theorem stage_X (j : ℕ) (a : Label (s.stage j)) :
    X Q (j * k Q) * Fixed.X (chosen (s.stage j) a) ≤ X Q ((j + 1) * k Q) := by
  rw [Nat.succ_mul]
  exact chain (fun i => X Q (j * k Q + i))
    (fun i => (chosen (s.stage j) a i).x)
    (fun i => (chosen (s.stage j) a i).x_pos.le) (fun i => s.site_X _ (a i))

theorem block_X (r : ℕ) (a : Label (s.block r)) :
    X Q 0 * Fixed.X (chosen (s.block r) a) ≤ X Q (r * k Q) := by
  rw [Fixed.X, Fintype.prod_prod_type]
  have h := chain (fun j => X Q (j * k Q))
    (fun j : Fin r => Fixed.X (chosen (s.stage j.val) (fun i => a (j, i))))
    (fun _ => (Fixed.X_pos _).le) (fun j => s.stage_X j.val (fun i => a (j, i)))
  rw [zero_mul] at h
  exact h

theorem stage_x_le (j : ℕ) (a : Label (s.stage j)) (i : Fin (k Q)) :
    (chosen (s.stage j) a i).x ≤ Fixed.X (chosen (s.stage j) a) := by
  let b := chosen (s.stage j) a
  rw [Fixed.X, ← mul_prod_erase _ _ (mem_univ i)]
  exact le_mul_of_one_le_right (b i).x_pos.le (one_le_prod₀ fun j _ => (b j).hx)

theorem stage_cap (j : ℕ) (hj : j < m Q) (a : Label (s.stage j)) :
    Fixed.cap (chosen (s.stage j) a) ≤ R Q j := by
  let b := chosen (s.stage j) a
  have hu : Fixed.X b ≤ X Q ((j + 1) * k Q) :=
    (le_mul_of_one_le_left (Fixed.X_pos b).le (X_gt_one Q (j * k Q)).le).trans (s.stage_X j a)
  calc
    _ ≤ ∏ _ : Fin (k Q), Chowla.Sample.Schedule.cmp Q j := by
      refine prod_le_prod₀ (fun i _ => (b i).cap_pos.le) (fun i _ => ?_)
      exact ((s.adm _).cap (a i)).trans
        ((mul_le_mul_of_nonneg_left (Real.log_le_log (b i).x_pos
          ((s.stage_x_le j a i).trans hu)) (by positivity)).trans (s.ranges.cap j hj))
    _ = R Q j := by rw [prod_const, card_univ, Fintype.card_fin]; rfl

theorem stage_v (Q j : ℕ) (i : Fin (k Q)) :
    v Q (j * k Q + i.val) = v Q (j * k Q) := by
  unfold v
  by_cases hj : j < h Q
  · have hu : j * k Q + i.val < h Q * k Q := by
      calc
        _ < j * k Q + k Q := Nat.add_lt_add_left i.isLt _
        _ = (j + 1) * k Q := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ hj
    rw [ite_eq_left hu, ite_eq_left ((Nat.le_add_right _ _).trans_lt hu)]
  · have hl := Nat.mul_le_mul_right (k Q) (not_lt.mp hj)
    rw [ite_eq_right (not_lt.mpr (hl.trans (Nat.le_add_right _ _))),
      ite_eq_right (not_lt.mpr hl)]

theorem stage_budget (j : ℕ) :
    StageBins.budget (s.stage j) ≤ 8 * k Q / v Q (j * k Q) := by
  have hv : 0 < v Q (j * k Q) := zero_lt_one.trans_le (s.ranges.hv _)
  calc
    _ ≤ ∑ _ : Fin (k Q), 8 / v Q (j * k Q) := by
      refine sum_le_sum fun i _ => div_le_div_of_nonneg_left (by norm_num) hv ?_
      rw [← stage_v Q j i]
      exact s.volume _
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Supply
end Chowla.Bins
