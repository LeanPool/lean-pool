/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteEntropy
public import Mathlib.Data.Finset.Card

/-!
# Entropy controlled by a code-measurable bad event

A finite joint law is decoded from its second coordinate off a bad set.  On each
bad code word only a bounded number of first-coordinate values may occur.  The
resulting entropy bound is the finite decoder estimate used in Kamae (1973),
statement (4.9) and Lemmas 4.2–4.3, pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

private theorem negMulLog_add_le
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  by_cases ha_zero : a = 0
  · subst a
    simp
  by_cases hb_zero : b = 0
  · subst b
    simp
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha_zero)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb_zero)
  have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
  have hlog_a : Real.log a ≤ Real.log (a + b) :=
    (Real.log_le_log_iff ha_pos hab_pos).2 (le_add_of_nonneg_right hb)
  have hlog_b : Real.log b ≤ Real.log (a + b) :=
    (Real.log_le_log_iff hb_pos hab_pos).2 (le_add_of_nonneg_left ha)
  have hmul_a : -a * Real.log (a + b) ≤ -a * Real.log a :=
    mul_le_mul_of_nonpos_left hlog_a (neg_nonpos.mpr ha)
  have hmul_b : -b * Real.log (a + b) ≤ -b * Real.log b :=
    mul_le_mul_of_nonpos_left hlog_b (neg_nonpos.mpr hb)
  unfold Real.negMulLog
  calc
    -(a + b) * Real.log (a + b) =
        -a * Real.log (a + b) + -b * Real.log (a + b) := by ring
    _ ≤ -a * Real.log a + -b * Real.log b := add_le_add hmul_a hmul_b

private theorem negMulLog_sum_le_sum
    {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i) :
    Real.negMulLog (∑ i ∈ s, a i) ≤
      ∑ i ∈ s, Real.negMulLog (a i) := by
  classical
  revert h0
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simp
  | @insert i s hi ih =>
      intro h0
      have hai : 0 ≤ a i := h0 i (Finset.mem_insert_self i s)
      have hs0 : 0 ≤ ∑ j ∈ s, a j :=
        Finset.sum_nonneg fun j hj => h0 j (Finset.mem_insert_of_mem hj)
      have ih' := ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      calc
        Real.negMulLog (a i + ∑ j ∈ s, a j) ≤
            Real.negMulLog (a i) + Real.negMulLog (∑ j ∈ s, a j) :=
          negMulLog_add_le hai hs0
        _ ≤ Real.negMulLog (a i) +
            ∑ j ∈ s, Real.negMulLog (a j) :=
          add_le_add_right ih' _

private theorem finiteLawEntropy_fst_le_joint
    {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X × Y → ℝ) (h0 : ∀ z, 0 ≤ p z) :
    finiteLawEntropy (finiteFstMarginal p) ≤ finiteLawEntropy p := by
  classical
  unfold finiteLawEntropy finiteFstMarginal
  calc
    (∑ x : X, Real.negMulLog (∑ y : Y, p (x, y))) ≤
        ∑ x : X, ∑ y : Y, Real.negMulLog (p (x, y)) := by
      apply Finset.sum_le_sum
      intro x _
      exact negMulLog_sum_le_sum Finset.univ (fun y : Y => p (x, y))
        (fun y _ => h0 (x, y))
    _ = ∑ z : X × Y, Real.negMulLog (p z) := by
      rw [Fintype.sum_prod_type]

private theorem finiteEntropy_sum_le_total_add_log_card
    {X : Type*} [Fintype X]
    (a : X → ℝ) (h0 : ∀ x, 0 ≤ a x)
    (K : ℕ) (hK : 0 < K)
    (hsupport :
      ((Finset.univ.filter fun x : X => 0 < a x).card ≤ K)) :
    (∑ x : X, Real.negMulLog (a x)) ≤
      Real.negMulLog (∑ x : X, a x) +
        (∑ x : X, a x) * Real.log (K : ℝ) := by
  classical
  let S : Finset X := Finset.univ.filter fun x : X => 0 < a x
  let q : ℝ := ∑ x : X, a x
  change (∑ x : X, Real.negMulLog (a x)) ≤
    Real.negMulLog q + q * Real.log (K : ℝ)
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    exact Finset.sum_nonneg fun x _ => h0 x
  by_cases hq_zero : q = 0
  · have hsum_zero : ∑ x : X, a x = 0 := by
      simpa [q] using hq_zero
    have hterm_zero :
        ∀ x ∈ (Finset.univ : Finset X), a x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun x (_ : x ∈ (Finset.univ : Finset X)) => h0 x)).mp hsum_zero
    have ha_zero : ∀ x : X, a x = 0 :=
      fun x => hterm_zero x (Finset.mem_univ x)
    simp [hq_zero, ha_zero]
  · have hq_pos : 0 < q := lt_of_le_of_ne hq_nonneg (Ne.symm hq_zero)
    have hK_real : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
    let v : ℝ := q / (K : ℝ)
    have hv_pos : 0 < v := div_pos hq_pos hK_real
    have hS_card : S.card ≤ K := by
      simpa [S] using hsupport
    have hzero_of_not_mem {x : X} (hx : x ∉ S) : a x = 0 := by
      have hnot_pos : ¬ 0 < a x := by
        intro hx_pos
        apply hx
        simp [S, hx_pos]
      exact le_antisymm (le_of_not_gt hnot_pos) (h0 x)
    have hsum_support : ∑ x ∈ S, a x = q := by
      dsimp [q]
      apply Finset.sum_subset (Finset.subset_univ S)
      intro x _ hx
      exact hzero_of_not_mem hx
    have hentropy_support :
        (∑ x : X, Real.negMulLog (a x)) =
          ∑ x ∈ S, Real.negMulLog (a x) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro x _ hx
      simp [hzero_of_not_mem hx]
    have hpoint (x : X) (_hx : x ∈ S) :
        Real.negMulLog (a x) ≤
          -a x * Real.log v - a x + v := by
      have hgap := Agafonov.gibbsGap_nonneg
        (h0 x) hv_pos.le (fun _ => hv_pos)
      unfold Real.negMulLog
      nlinarith [hgap]
    have hsum_bound :
        (∑ x ∈ S, Real.negMulLog (a x)) ≤
          -q * Real.log v - q + (S.card : ℝ) * v := by
      calc
        (∑ x ∈ S, Real.negMulLog (a x)) ≤
            ∑ x ∈ S, (-a x * Real.log v - a x + v) := by
          exact Finset.sum_le_sum fun x hx => hpoint x hx
        _ = -q * Real.log v - q + (S.card : ℝ) * v := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [← Finset.sum_mul, Finset.sum_neg_distrib]
          simp only [Finset.sum_const, nsmul_eq_mul]
          rw [hsum_support]
    have hcard_cast : (S.card : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast hS_card
    have hcard_term : (S.card : ℝ) * v ≤ q := by
      calc
        (S.card : ℝ) * v ≤ (K : ℝ) * v :=
          mul_le_mul_of_nonneg_right hcard_cast hv_pos.le
        _ = q := by
          dsimp [v]
          field_simp [ne_of_gt hK_real]
    calc
      (∑ x : X, Real.negMulLog (a x)) =
          ∑ x ∈ S, Real.negMulLog (a x) := hentropy_support
      _ ≤ -q * Real.log v - q + (S.card : ℝ) * v := hsum_bound
      _ ≤ -q * Real.log v := by linarith
      _ = Real.negMulLog q + q * Real.log (K : ℝ) := by
        have hlog_v :
            Real.log v = Real.log q - Real.log (K : ℝ) := by
          dsimp [v]
          rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt hK_real)]
        rw [hlog_v]
        unfold Real.negMulLog
        ring

/-- If a bad event is determined by the code coordinate, deterministic decoding
outside it and a `K`-point conditional support inside it bound the source entropy
by code entropy plus bad mass times `log K`.  This is the corrected finite
decoder estimate in Kamae (1973), statement (4.9) and Lemmas 4.2–4.3,
pp. 142–147. -/
theorem finiteLawEntropy_le_code_add_bad
    {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X × Y → ℝ) (h0 : ∀ z, 0 ≤ p z)
    (_h1 : ∑ z, p z = 1)
    (bad : Y → Bool) (decode : Y → X)
    (K : ℕ) (hK : 0 < K)
    (hgood : ∀ x y, bad y = false → 0 < p (x, y) → x = decode y)
    (hbad : ∀ y, bad y = true →
      ((Finset.univ.filter fun x : X => 0 < p (x, y)).card ≤ K)) :
    finiteLawEntropy (finiteFstMarginal p) ≤
      finiteLawEntropy (finiteSndMarginal p) +
        (∑ y : Y, if bad y then finiteSndMarginal p y else 0) *
          Real.log (K : ℝ) := by
  classical
  let q : Y → ℝ := finiteSndMarginal p
  have hfiber (y : Y) :
      (∑ x : X, Real.negMulLog (p (x, y))) ≤
        Real.negMulLog (q y) +
          (if bad y then q y * Real.log (K : ℝ) else 0) := by
    cases hby : bad y with
    | false =>
        let S : Finset X :=
          Finset.univ.filter fun x : X => 0 < p (x, y)
        have hsub : S ⊆ {decode y} := by
          intro x hx
          have hx' : x ∈ Finset.univ.filter fun z : X => 0 < p (z, y) := by
            simpa [S] using hx
          have hx_pos : 0 < p (x, y) := (Finset.mem_filter.mp hx').2
          exact Finset.mem_singleton.mpr (hgood x y hby hx_pos)
        have hcard :
            ((Finset.univ.filter fun x : X => 0 < p (x, y)).card ≤ 1) := by
          have hcard' := Finset.card_le_card hsub
          simpa [S] using hcard'
        have hbound := finiteEntropy_sum_le_total_add_log_card
          (fun x : X => p (x, y)) (fun x => h0 (x, y))
          1 Nat.zero_lt_one hcard
        simpa [q, finiteSndMarginal, hby] using hbound
    | true =>
        have hbound := finiteEntropy_sum_le_total_add_log_card
          (fun x : X => p (x, y)) (fun x => h0 (x, y))
          K hK (hbad y hby)
        simpa [q, finiteSndMarginal, hby] using hbound
  have hjoint :
      finiteLawEntropy p ≤ finiteLawEntropy q +
        (∑ y : Y, if bad y then q y else 0) * Real.log (K : ℝ) := by
    unfold finiteLawEntropy
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc
      (∑ y : Y, ∑ x : X, Real.negMulLog (p (x, y))) ≤
          ∑ y : Y, (Real.negMulLog (q y) +
            if bad y then q y * Real.log (K : ℝ) else 0) := by
        exact Finset.sum_le_sum fun y _ => hfiber y
      _ = (∑ y : Y, Real.negMulLog (q y)) +
          (∑ y : Y, if bad y then q y else 0) * Real.log (K : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
        simp only [ite_mul, zero_mul]
  have hfst :
      finiteLawEntropy (finiteFstMarginal p) ≤ finiteLawEntropy p :=
    finiteLawEntropy_fst_le_joint p h0
  exact hfst.trans (by simpa [q] using hjoint)

end

end Agafonov.Kamae1973
