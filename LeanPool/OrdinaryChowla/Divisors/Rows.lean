/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Divisors.Concentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rows -/

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

variable {S T A : Finset ℕ} {D d m Q j l E : ℕ} {t U V Z : ℝ}

lemma bdd_fail (P : ℕ → Prop) [DecidablePred P] :
    Bdd fun _ n => if P n then (0 : ℝ) else 1 := by
  refine ⟨1, fun _ _ => ?_⟩
  dsimp only
  split <;> simp

lemma card_le_mass (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2 * Q) :
    (A.card : ℝ) ≤ 2 * Q * mass A := by
  unfold mass
  rw [mul_sum]
  calc
    _ = ∑ _d ∈ A, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      rw [← div_eq_mul_inv, le_div_iff₀
        (Nat.cast_pos.mpr (hQ.trans_le (hA d hd).1)), one_mul]
      exact_mod_cast (hA d hd).2.le

lemma shift_cap {a : ℕ → ℤ} (hE : ∀ d ∈ A, E ∣ d)
    (ha : ∀ d ∈ A, (↑(d / E : ℕ) : ℤ) ∣ a d) (z : ℤ) :
    (∑ d ∈ A, if (d : ℤ) ∣ z - a d then (1 : ℝ) else 0) ≤ wPlus A E z := by
  apply sum_le_sum
  intro d hd
  split
  · rename_i hz
    have hv : (↑(d / E : ℕ) : ℤ) ∣ d := Int.natCast_dvd_natCast.mpr
      (Nat.div_dvd_of_dvd (hE d hd))
    have hw := dvd_add (hv.trans hz) (ha d hd)
    rw [sub_add_cancel] at hw
    rw [ite_eq_left hw]
  · split <;> simp

lemma Separated.shift_hits (hs : Separated D m S T) (ht : Tagged D m S T d)
    {a : ℤ} (ha : (↑(d / D : ℕ) : ℤ) ∣ a) : ∀ p ∈ hits S d, (p : ℤ) ∣ a := by
  intro p hp
  obtain ⟨hps, hpd⟩ := mem_hits_nat.mp hp
  obtain ⟨hp', -, hpd', -⟩ := hs.small p hps
  have hn := Nat.not_dvd_of_pos_of_lt hs.pos hpd'
  have hpdD : p ∣ D * (d / D) := (Nat.mul_div_cancel' ht.full).symm ▸ hpd
  exact (Int.natCast_dvd_natCast.mpr ((hp'.dvd_mul.mp hpdD).resolve_left hn)).trans ha

/-- Uniform finite conditions on the tagged family. -/
structure Bounds (A S T : Finset ℕ) (Q D m j l : ℕ) (t Z U V : ℝ) : Prop where
  qpos : 0 < Q
  span : ∀ d ∈ A, Q ≤ d ∧ d < 2 * Q
  tagged : ∀ d ∈ A, Tagged D m S T d
  sep : Separated D m S T
  mpos : 0 < m
  tpos : 0 < t
  zpos : 0 < Z
  ulo : 0 ≤ U
  jlo : (j : ℝ) + 1 + t ≤ mass S
  lhi : mass S + t ≤ l
  vhi : ((m + l : ℕ) : ℝ) ^ l * Z * 16 ≤ V

lemma Bounds.sum_low (u : Cut) (b : ℕ) (h : Bounds A S T Q D m j l t Z U V)
    {a : ℕ → ℤ} (hE : ∀ d ∈ A, E ∣ d)
    (he : ∀ d ∈ A, (↑(d / E : ℕ) : ℤ) ∣ a d)
    (ha : ∀ d ∈ A, (↑(d / D : ℕ) : ℤ) ∣ a d) :
    (∑ d ∈ A, I u b (fun _ n => if U ≤ wPlus A E ((d : ℤ) * n + a d) then (0 : ℝ) else 1))
      ≤ 2 * b * Q * (mass A * (mass S / t ^ 2) + U * elementary S m * (mass S / m) ^ j) := by
  let P (z : ℤ) := ((m + j : ℕ) : ℝ) ≤ w S z ∧ wPlus A E z < U
  let F : ℕ → Obs := fun d _ n => if P ((d : ℤ) * n + a d) then 1 else 0
  have hl : (∑ d ∈ A, I u b (F d)) ≤ U * ((2 * Q * b : ℕ) : ℝ) * elementary S (m + j) :=
    sum_rare u b A S (fun d hd => ⟨h.qpos.trans_le (h.span d hd).1, (h.span d hd).2⟩)
      (fun p hp => (h.sep.small p hp).1) (m + j) a P h.ulo (fun _ hp => hp.1)
      (fun z hp => (shift_cap hE he z).trans hp.2.le)
  calc
    _ ≤ ∑ d ∈ A, (b * mass S / t ^ 2 + I u b (F d)) := by
      apply sum_le_sum
      intro d hd
      have hsub := h.sep.I_intervalBad u b (h.tagged d hd) h.mpos h.tpos h.jlo h.lhi
        (h.sep.shift_hits (h.tagged d hd) (ha d hd))
      apply le_trans _ (add_le_add hsub (le_refl (I u b (F d))))
      rw [← I_add u b (bdd_fail _) (show Bdd (F d) from bdd_flag _)]
      apply I_mono u b (bdd_fail _) ((bdd_fail _).add (show Bdd (F d) from bdd_flag _))
      intro X n
      dsimp only [F, P]
      split_ifs <;> grind
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      have hs0 := mass_nonneg S
      have hu := h.ulo
      have hcard := card_le_mass h.qpos h.span
      refine (add_le_add (mul_le_mul_of_nonneg_right hcard
        (show 0 ≤ (b : ℝ) * mass S / t ^ 2 by positivity)) (hl.trans
        (mul_le_mul_of_nonneg_left (elementary_bound_add S h.mpos j) (by positivity)))).trans ?_
      push_cast
      exact le_of_eq (by ring)

lemma Separated.I_tag_mean (u : Cut) (b : ℕ) (hs : Separated D m S T)
    (ht : Tagged D m S T d) :
    I u b (fun _ n => w T ((d : ℤ) * n)) ≤ (b : ℝ) * (1 + mass T) := by
  have h1 := hs.hits_card ht
  have hice := I_affine_mean u b (S := T \ hits T d) (d:=d)
    (fun p hp => (hs.large p (mem_sdiff.mp hp).1).1) (fun p hp => off_hits hp) 0
  simp only [add_zero] at hice
  have he (n : ℕ) : w T ((d : ℤ) * n) = 1 + w (T \ hits T d) ((d : ℤ) * n) := by
    simpa only [add_zero, h1.2, Nat.cast_one] using
      (forced_count (S := T) (d := d) (a:=0) (fun _ _ => dvd_zero _) n)
  simp only [he]
  rw [I_add u b (bdd_const _) (bdd_w _ _), I_const, hice, mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mass_sdiff_le _ _) (by positivity))

lemma Bounds.upper (h : Bounds A S T Q D m j l t Z U V) {z : ℤ}
    (hs : w S z ≤ ((m + l : ℕ) : ℝ)) (ht : w T z ≤ Z) : w A z ≤ V := by
  rw [w_hits] at hs
  have hl : #(hits S z) ≤ m + l := by exact_mod_cast hs
  have hc : ((#(hits S z)).choose m : ℝ) ≤ ((m + l : ℕ) : ℝ) ^ l := by
    have he := Nat.choose_symm (show m ≤ m + l by omega)
    rw [Nat.add_sub_cancel_left] at he
    exact_mod_cast (Nat.choose_le_choose m hl).trans (he ▸ Nat.choose_le_pow (m + l) l)
  exact (tagged_count_le A h.tagged z).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul hc ht (w_nonneg _ _) (by positivity)) (by norm_num)).trans h.vhi)

lemma Bounds.I_high (u : Cut) (b : ℕ) (h : Bounds A S T Q D m j l t Z U V) (hd : d ∈ A) :
    I u b (fun _ n => if w A ((d : ℤ) * n) ≤ V then (0 : ℝ) else 1)
      ≤ b * mass S / t ^ 2 + b * (1 + mass T) / Z := by
  have hb := h.sep.I_intervalBad u b (h.tagged d hd) h.mpos h.tpos h.jlo h.lhi (a:=0)
    (fun _ _ => dvd_zero _)
  simp only [add_zero] at hb
  have hZ := h.zpos
  have htag := mul_le_mul_of_nonneg_right (h.sep.I_tag_mean u b (h.tagged d hd))
    (inv_nonneg.mpr hZ.le)
  rw [div_eq_mul_inv (b * (1 + mass T))]
  apply le_trans _ (add_le_add hb htag)
  rw [← I_mul_const u b (bdd_w _ _), ← I_add u b (bdd_fail _)
    ((bdd_w _ _).mul (bdd_const _))]
  apply I_mono u b (bdd_fail _) ((bdd_fail _).add ((bdd_w _ _).mul (bdd_const _)))
  intro X n
  have h0 := mul_nonneg (w_nonneg T ((d : ℤ) * n)) (inv_nonneg.mpr hZ.le)
  split
  · split <;> linarith
  · rename_i hv
    split
    · rename_i hm
      have ht : Z < w T ((d : ℤ) * n) := lt_of_not_ge (fun ht => hv (h.upper hm.2 ht))
      rw [zero_add, ← div_eq_mul_inv, le_div_iff₀ hZ, one_mul]
      exact ht.le
    · exact le_add_of_nonneg_right h0

lemma Bounds.sum_high (u : Cut) (b : ℕ) (h : Bounds A S T Q D m j l t Z U V) :
    (∑ d ∈ A, I u b (fun _ n => if w A ((d : ℤ) * n) ≤ V then (0 : ℝ) else 1))
      ≤ 2 * b * Q * mass A * (mass S / t ^ 2 + (1 + mass T) / Z) := by
  apply (sum_le_sum (s := A) fun d hd => h.I_high u b hd).trans
  rw [sum_const, nsmul_eq_mul]
  have hs := mass_nonneg S
  have ht := mass_nonneg T
  have hz := h.zpos
  exact (mul_le_mul_of_nonneg_right (card_le_mass h.qpos h.span) (by positivity)).trans
    (le_of_eq (by ring))

end Chowla.Divisors
