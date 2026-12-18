/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Gram.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two-band removal on the harmonic ladder

For the large-prime regime the hypotheses only involve net sizes, the
reciprocal masses, the periods and lower bounds on the block length and
the primes. No correlation hypotheses on the arithmetic function enter.
-/

@[expose] public section
noncomputable section

/-! ## Averaging over the two independent periods after clipping -/

section

open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic

variable {H q : ℕ} {P Q : Finset ℕ} {T ρ α t B C : ℝ}
  {W : Waves} {D : Finset Word} {b : ℕ → ℝ}

lemma pm_defect (hρ : 0 ≤ ρ) (ht : 0 ≤ T)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y) ^ 2) ≤ C) :
    periodMean q (fun y => defect ρ T (b y)) ≤ ρ * B + C / T := by
  unfold defect
  rw [pm_add, pm_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hl hρ) ?_
  conv_lhs => simp only [div_eq_mul_inv]
  rw [pm_mul', ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hu ht

lemma pm_error (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hρ : 0 ≤ ρ) (ht : 0 ≤ T)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y) ^ 2) ≤ C) (H : ℕ) :
    periodMean (modulus P * q) (error P H ρ T b) ≤ H * (2 * (ρ * B + C / T)) := by
  let f := fun z => |gap P z|
  let g := fun z => defect ρ T (b z)
  have hf : Periodic f (modulus P) := fun z => congrArg abs (gap_periodic P z)
  have hg : Periodic g q := fun z => congrArg (defect ρ T) (hb z)
  have hp' : Periodic (fun z => f z * g z) (modulus P * q) := by
    have hh : Periodic f (modulus P * q) := by
      simpa only [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] using hf.nsmul q
    have hh' : Periodic g (modulus P * q) := by
      simpa only [nsmul_eq_mul, Nat.cast_id] using hg.nsmul (modulus P)
    exact fun z => congrArg₂ (· * ·) (hh z) (hh' z)
  change periodMean _ (fun z => ∑ v ∈ range H, f (z + v) * g (z + v)) ≤ _
  rw [pm_sum _ _ (fun v z => f (z + v) * g (z + v))]
  have he (v : ℕ) : periodMean (modulus P * q) (fun z => f (z + v) * g (z + v)) =
      periodMean (modulus P) f * periodMean q g :=
    (pm_shift hp' v).trans (pm_independent (modulus_pos hp) hq hc hf hg)
  simp_rw [he]
  rw [sum_const, card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pm_gap_abs hp hs) (pm_defect hρ ht hl hu)
      (pm_nonneg fun _ => defect_nonneg hρ ht _) (by norm_num)) (Nat.cast_nonneg _)

/-- Error in units of the block length. The last two parameters bound
the first absolute moment and the second moment of the other factor. -/
def blockPrice (d : ℕ) (α ρ T t B C : ℝ) :=
  rowPrice d α T t + 2 * (ρ * B + C / T)

lemma pm_main [Nonempty D] (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 ≤ T)
    (ht : 0 < t) (ht' : t * (α * T) ≤ 1) :
    periodMean (modulus P * q) (fun z => main P H D T b z z) ≤
      H * rowPrice D.card α T t := by
  rw [pm_split (modulus_pos hp) hq hc (main P H D T b)
    (main_periodic_left P H D T b) (main_periodic_right P H D T hb)]
  apply le_trans _ (pm_const hq ((H : ℝ) * rowPrice D.card α T t)).le
  refine pm_mono fun y => ?_
  have ha (d : D) (v : ℕ) (hv : v ∈ range H) :
      ‖(trim T (b (y + v)) : ℂ) * conj (d.val v)‖ ≤ T := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hn.bound d.val d.property v hv)).trans
      (abs_trim hT _)
  simpa only [Fintype.card_coe, main] using gap_max hh hp hs hα hsize hT ht ht'
    (fun (d : D) v => (trim T (b (y + v)) : ℂ) * conj (d.val v)) ha

lemma pm_envelope [Nonempty D] (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 ≤ T)
    (ht : 0 < t) (ht' : t * (α * T) ≤ 1)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y) ^ 2) ≤ C) :
    periodMean (modulus P * q) (envelope P H D ρ T b) ≤
      H * blockPrice D.card α ρ T t B C := by
  unfold envelope
  rw [pm_add, blockPrice, mul_add]
  exact add_le_add (pm_main hn hh hp hs hq hc hb hα hsize hT ht ht')
    (pm_error hp hs hq hc hb hn.nonneg hT hl hu H)

/-- Supply a nonnegative periodic sliding envelope on all starts.
This form also allows weighted averages over auxiliary residues. -/
def HasEnvelope (W : Waves) (H : ℕ) (f : Word) (q : ℕ) (u : ℝ) : Prop :=
  ∃ M : ℕ → ℝ, (∀ z, 0 ≤ M z) ∧ Periodic M q ∧ (∀ z, Sliding.Envelope W f z H (M z)) ∧
    periodMean q M ≤ H * u

theorem independent_envelope (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 < T)
    (ht : 0 < t) (ht' : t * (α * T) ≤ 1)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y) ^ 2) ≤ C) :
    HasEnvelope W H (fun n => ((gap P n * b n : ℝ) : ℂ)) (modulus P * q)
      (blockPrice D.card α ρ T t B C) := by
  let _ : Nonempty D := hn.nonempty.to_subtype
  exact ⟨envelope P H D ρ T b, envelope_nonneg P H D hn.nonneg hT.le b,
    envelope_periodic P H D ρ T hb, envelope_bound hn hT P b,
    pm_envelope hn hh hp hs hq hc hb hα hsize hT.le ht ht' hl hu⟩

/-- A pair of disjoint prime bands, as used on the two lower levels. -/
theorem two_envelope (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty) (hd : Disjoint P Q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 < T)
    (ht : 0 < t) (ht' : t * (α * T) ≤ 1) :
    HasEnvelope W H (fun n => ((gap P n * gap Q n : ℝ) : ℂ)) (modulus P * modulus Q)
      (blockPrice D.card α ρ T t 2 (1 / mass Q)) :=
  independent_envelope hn hh hp hs (modulus_pos hq) (coprime_moduli hp hq hd)
    (gap_periodic Q) hα hsize hT ht ht' (pm_gap_abs hq hs') (pm_gap_sq hq hs')

end Chowla.Gram

end

/-! ## Transfer from a complete period to a harmonic window

Count all sliding starts, avoiding a coprimality condition between the
block length and the period. The two subwindows have centers X/2 and
2X and radius three.
-/

section

open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic

variable {H q : ℕ} {W : Waves} {f a : Word} {X u : ℝ}

lemma HasEnvelope.mono {v : ℝ} (he : HasEnvelope W H f q u) (h : u ≤ v) :
    HasEnvelope W H f q v := by
  obtain ⟨M, hm, hp, hb, hv⟩ := he
  exact ⟨M, hm, hp, hb, hv.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))⟩

lemma HasEnvelope.nonneg (he : HasEnvelope W H f q u) (hh : 0 < H) : 0 ≤ u := by
  obtain ⟨M, hm, _, _, hv⟩ := he
  exact nonneg_of_mul_nonneg_right ((pm_nonneg hm).trans hv) (by positivity : 0 < (H : ℝ))

lemma HasEnvelope.use_sliding (he : HasEnvelope W H f q u) (hh : 0 < H) (hq : 0 < q)
    (hX : (q : ℝ) ≤ X / 16) : Sliding.Estimate W f X H (4 * u) := by
  have hu := he.nonneg hh
  obtain ⟨M, hm, hp, hb, hv⟩ := he
  refine ⟨M, hm, fun z _ => hb z, ?_⟩
  intro x hx _
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hx' : 0 ≤ x := by linarith
  have hsub : points x (2 * x) ⊆ range ⌈2 * x⌉₊ :=
    fun n hn => mem_range.mpr ((mem_Ico.mp hn).2)
  calc
    _ ≤ ∑ z ∈ range ⌈2 * x⌉₊, M z :=
      sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hm z)
    _ ≤ (↑⌈2 * x⌉₊ + (q : ℝ)) * periodMean q M := range_bound hq hp hm _
    _ ≤ 4 * x * ((H : ℝ) * u) := by
      have ht := Nat.ceil_lt_add_one (show 0 ≤ 2 * x by positivity)
      exact mul_le_mul (by linarith) hv (pm_nonneg hm) (by positivity)
    _ = _ := by ring

private lemma split_at_center (hx : 0 < X) (ha : InWindow X 4 a) (hz : a 0 = 0) :
    ∃ l r : ℕ, a = cut 0 l a + cut l r a ∧
      InWindow (X / 2) 3 (cut 0 l a) ∧ InWindow (2 * X) 3 (cut l r a) := by
  let l := ⌊X⌋₊
  let r := ⌈X * 16⌉₊
  have hxl : (l : ℝ) ≤ X := Nat.floor_le hx.le
  have hxr : X * 16 ≤ (r : ℝ) := Nat.le_ceil _
  have hle : l ≤ r := by exact_mod_cast (show (l : ℝ) ≤ r by linarith)
  have hw (n : ℕ) (hn : a n ≠ 0) : X ≤ (n : ℝ) * 16 ∧ (n : ℝ) ≤ X * 16 := by
    have h := ha n hn
    norm_num at h
    exact h
  refine ⟨l, r, ?_, ?_, ?_⟩
  · rw [← cut_split (Nat.zero_le _) hle]
    funext n
    by_cases hn : a n = 0
    · simp [cut, hn]
    have hp : 0 < n := Nat.pos_of_ne_zero (fun h => hn (h.symm ▸ hz))
    have hu : n ≤ r := by exact_mod_cast (hw n hn).2.trans hxr
    rw [cut, ite_eq_left ⟨hp, hu⟩]
  · intro n hn
    have h : (0 < n ∧ n ≤ l) ∧ a n ≠ 0 := by
      by_cases h : 0 < n ∧ n ≤ l
      · exact ⟨h, by simpa only [cut, ite_eq_left h] using hn⟩
      · simp [cut, h] at hn
    have hn' : (n : ℝ) ≤ l := by exact_mod_cast h.1.2
    norm_num
    constructor <;> linarith [(hw n h.2).1]
  · intro n hn
    have h : (l < n ∧ n ≤ r) ∧ a n ≠ 0 := by
      by_cases h : l < n ∧ n ≤ r
      · exact ⟨h, by simpa only [cut, ite_eq_left h] using hn⟩
      · simp [cut, h] at hn
    have hn' : X < (n : ℝ) := Nat.lt_of_floor_lt h.1.1
    norm_num
    constructor <;> linarith [(hw n h.2).2]

/-- Explicit loss for harmonic mass over the two subwindows. -/
theorem HasEnvelope.aligned (he : HasEnvelope W (3 * H) f q u) (hh : 0 < H) (hq : 0 < q)
    (hqX : (q : ℝ) ≤ X / 32) (hX : 64 * (H : ℝ) ≤ X)
    (ha : InWindow X 4 a) (hc : W.Aligned H 1 a) :
    ‖ip f a‖ ≤ 3072 * u := by
  have hu := he.nonneg (by positivity)
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  obtain ⟨l, r, heq, h₁, h₂⟩ := split_at_center hx ha hc.at_zero
  have hu₁ := (he.use_sliding (by positivity) hq (X := X / 2) (by linarith)).aligned
    hh (by linarith) (by positivity) (hc.cut_mem 0 l) le_rfl h₁
  have hu₂ := (he.use_sliding (by positivity) hq (X := 2 * X) (by linarith)).aligned
    hh (by linarith) (by positivity) (hc.cut_mem l r) le_rfl h₂
  have heq' : ip f a = ip f (cut 0 l a) + ip f (cut l r a) := by
    rw [ip, ip, ip, ← (ip_summable f h₁.finite).tsum_add (ip_summable f h₂.finite)]
    refine tsum_congr fun n => ?_
    conv_lhs => rw [heq, Pi.add_apply, map_add, mul_add, add_div]
  rw [heq']
  exact (norm_add_le _ _).trans (by linarith only [hu₁, hu₂])

end Chowla.Gram

end

/-! ## Explicit polynomial room for a pair of bands

One scale R bounds the reciprocal masses, the entropy of the dictionary
and the target saving. Both large and small prime regimes are allowed.
-/

section

open Finset Function

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic

variable {H q : ℕ} {P Q : Finset ℕ} {R ρ C : ℝ} {W : Waves} {d : ℕ}
  {D : Finset Word} {b : ℕ → ℝ}

lemma scale_price (hr : 1 ≤ R) (hd : Real.log (4 * (d : ℝ)) ≤ R)
    (hρ : ρ ≤ 2 / R) (hc : C ≤ R) :
    blockPrice d (1 / R ^ 8) ρ (R ^ 2) (R ^ 2) 2 C ≤ 16 / R := by
  have h : 0 < R := zero_lt_one.trans_le hr
  unfold blockPrice rowPrice
  calc
    _ ≤ 2 * R / R ^ 2 + 4 * R ^ 2 * (1 / R ^ 8) * (R ^ 2) ^ 2 + 2 *
      (2 / R * 2 + R / R ^ 2) := by gcongr
    _ = 12 / R + 4 / R ^ 2 := by field_simp; ring
    _ ≤ 16 / R := by
      field_simp
      linarith

lemma scale_row (hr : 1 ≤ R) (hp : ∀ p ∈ P, Nat.Prime p)
    (hm : (mass P)⁻¹ ≤ R) (hl : ∀ p ∈ P, 2 / (p : ℝ) + 1 / (H : ℝ) ≤ 1 / R ^ 9) :
    RowSize P H (1 / R ^ 8) := by
  have h : 0 < R := zero_lt_one.trans_le hr
  apply rowSize_of_reciprocals hp
  intro p hmem
  rw [div_eq_mul_inv _ (mass P)]
  have hn : 0 ≤ mass P := sum_nonneg fun _ _ => by positivity
  refine (mul_le_mul (hl p hmem) hm (inv_nonneg.mpr hn) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

lemma scale_large (hr : 1 ≤ R) (hH : 3 * R ^ 9 ≤ H) (hp : ∀ p ∈ P, H ≤ p) :
    ∀ p ∈ P, 2 / (p : ℝ) + 1 / ((3 * H : ℕ) : ℝ) ≤ 1 / R ^ 9 := by
  have h : 0 < R := zero_lt_one.trans_le hr
  have hh : 0 < (H : ℝ) := lt_of_lt_of_le (by positivity) hH
  intro p hmem
  have hh' : (H : ℝ) ≤ p := by exact_mod_cast hp p hmem
  have h₁ : 2 / (p : ℝ) ≤ 2 / (H : ℝ) := div_le_div_of_nonneg_left (by norm_num) hh hh'
  have h₂ : 1 / ((3 * H : ℕ) : ℝ) ≤ 1 / (H : ℝ) := by
    exact one_div_le_one_div_of_le hh (by push_cast; linarith)
  apply (add_le_add h₁ h₂).trans
  rw [← add_div, div_le_div_iff₀ hh (by positivity)]
  linarith

/-- Existence of a bounded dictionary at the required scale. -/
def SmallNet (W : Waves) (H : ℕ) (R : ℝ) : Prop :=
  ∃ D : Finset Word, ∃ ρ, Net W H D ρ ∧ ρ ≤ 1 / R ∧ Real.log (4 * (D.card : ℝ) ^ 2) ≤ R

lemma SmallNet.products (hn : SmallNet W H R) :
    ∃ D : Finset Word, ∃ ρ, Net (Gram.products W) H D ρ ∧ ρ ≤ 2 / R ∧
      Real.log (4 * (D.card : ℝ)) ≤ R := by
  obtain ⟨D, ρ, h, hρ, hcard⟩ := hn
  obtain ⟨E, he, hn'⟩ := h.products
  refine ⟨E, 2 * ρ, hn', ?_, ?_⟩
  · rw [show 2 / R = 2 * (1 / R) by ring]
    exact mul_le_mul_of_nonneg_left hρ (by norm_num)
  · have hpos : 0 < E.card := card_pos.mpr hn'.nonempty
    exact (Real.log_le_log (by positivity : (0 : ℝ) < 4 * E.card)
      (mul_le_mul_of_nonneg_left (show (E.card : ℝ) ≤ (D.card : ℝ) ^ 2 by exact_mod_cast he)
        (by norm_num))).trans hcard

theorem scale_envelope (hn : Net W H D ρ) (hh : 0 < H)
    (hr : 1 ≤ R) (hρ : ρ ≤ 2 / R) (hcard : Real.log (4 * (D.card : ℝ)) ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : (mass P)⁻¹ ≤ R) (hl : ∀ p ∈ P, 2 / (p : ℝ) + 1 / (H : ℝ) ≤ 1 / R ^ 9)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hb₁ : periodMean q (fun y => |b y|) ≤ 2)
    (hb₂ : periodMean q (fun y => (b y) ^ 2) ≤ R) :
    HasEnvelope W H (fun n => ((gap P n * b n : ℝ) : ℂ)) (modulus P * q) (16 / R) := by
  have h : 0 < R := zero_lt_one.trans_le hr
  have ht : R ^ 2 * (1 / R ^ 8 * R ^ 2) ≤ 1 := by
    rw [show R ^ 2 * (1 / R ^ 8 * R ^ 2) = 1 / R ^ 4 by field_simp]
    exact div_le_self zero_le_one (one_le_pow₀ hr)
  exact (independent_envelope hn hh hp hs hq hc hb (by positivity) (scale_row hr hp hm hl)
    (by positivity) (by positivity) ht hb₁ hb₂).mono (scale_price hr hcard hρ le_rfl)

theorem scale_two (hn : SmallNet W H R) (hh : 0 < H) (hr : 1 ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : (mass P)⁻¹ ≤ R) (hl : ∀ p ∈ P, 2 / (p : ℝ) + 1 / (H : ℝ) ≤ 1 / R ^ 9)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty)
    (hm' : (mass Q)⁻¹ ≤ R) (hd : Disjoint P Q) :
    HasEnvelope (products W) H (fun n => ((gap P n * gap Q n : ℝ) : ℂ))
      (modulus P * modulus Q) (16 / R) := by
  obtain ⟨_, _, hn', hρ, hcard⟩ := hn.products
  apply scale_envelope hn' hh hr hρ hcard hp hs hm hl (modulus_pos hq)
    (coprime_moduli hp hq hd) (gap_periodic Q) (pm_gap_abs hq hs')
  exact (pm_gap_sq hq hs').trans (by rwa [one_div])

/-- The harmonic off-diagonal entry, with only size and dictionary inputs. -/
theorem off_diagonal {X : ℝ} (hn : SmallNet W (3 * H) R) (hh : 0 < H) (hr : 1 ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : (mass P)⁻¹ ≤ R) (hl : ∀ p ∈ P, 2 / (p : ℝ) + 1 / ((3 * H : ℕ) : ℝ) ≤ 1 / R ^ 9)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty)
    (hm' : (mass Q)⁻¹ ≤ R) (hd : Disjoint P Q)
    (hqX : ((modulus P * modulus Q : ℕ) : ℝ) ≤ X / 32) (hX : 64 * (H : ℝ) ≤ X) :
    OffDiagonal W X H P Q (49152 / R) := by
  intro a b ha _ h₁ h₂
  have hx := scale_two hn (by positivity) hr hp hs hm hl hq hs' hm' hd
  have hb := hx.aligned hh (Nat.mul_pos (modulus_pos hp) (modulus_pos hq))
    hqX hX (product_window ha b) (product_aligned h₁ h₂)
  exact hb.trans_eq (by ring)

end Chowla.Gram

end

open Finset

namespace Chowla.Gram
open Erase (modulus)
open Levels Levels.Band Levels.Harmonic

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {P Q : ι → Finset ℕ}
  {W : Waves} {f : Word} {X Y ε R : ℝ} {h k : ℕ}

/-- Common prime and period bounds for the two levels. -/
structure Large (s : Finset ι) (P : ι → Finset ℕ)
    (X Y : ℝ) (h k : ℕ) (R : ℝ) : Prop where
  reciprocal : ∀ i ∈ s, (mass (P i))⁻¹ ≤ R
  period : ∀ i ∈ s, (modulus (P i) : ℝ) ^ 2 ≤ min X Y / 32
  lower : ∀ i ∈ s, ∀ p ∈ P i, max h k ≤ p

/-- Geometric conditions and the two covering-number estimates. -/
structure Windows (W : Waves) (X Y : ℝ) (h k : ℕ) (R : ℝ) : Prop where
  scale : 1 ≤ R
  length : 3 * R ^ 9 ≤ min (h : ℝ) k
  center : 64 * (h : ℝ) ≤ X
  center' : 64 * (k : ℝ) ≤ Y
  net : SmallNet W (3 * h) R
  net' : SmallNet W (3 * k) R

lemma pair_size {a b c : ℝ} (ha : a ^ 2 ≤ c) (hb : b ^ 2 ≤ c) : a * b ≤ c := by
  linarith only [ha, hb, sq_nonneg (a - b)]

private lemma large_off (hp : Bands s P w) (hl : Large s P X Y h k R)
    {H : ℕ} {Z : ℝ} (hh : 0 < H) (hr : 1 ≤ R) (hH : 3 * R ^ 9 ≤ H)
    (hH' : H ≤ max h k) (hz : 64 * (H : ℝ) ≤ Z) (hz' : min X Y ≤ Z)
    (hn : SmallNet W (3 * H) R) :
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W Z H (P i) (P j) (49152 / R) := by
  intro i hi j hj hne
  refine off_diagonal hn hh hr (hp.prime i hi) (hp.nonempty i hi) (hl.reciprocal i hi)
    (scale_large hr hH fun p hm => hH'.trans (hl.lower i hi p hm))
    (hp.prime j hj) (hp.nonempty j hj) (hl.reciprocal j hj) (hp.disjoint hi hj hne) ?_ hz
  rw [Nat.cast_mul]
  exact (pair_size (hl.period i hi) (hl.period j hj)).trans
    (div_le_div_of_nonneg_right hz' (by norm_num))

/-- The simultaneous removal theorem, with explicit constants. -/
theorem four (hw : ∀ i ∈ s, 0 ≤ w i) (he : 0 ≤ ε)
    (hf : ∀ S, Window S 256 → ∑ n ∈ S, ‖f n‖ ^ 2 / (n : ℝ) ≤ 100)
    (hp : Bands s P w) (hq : Bands s Q w) (hc : Windows W X Y h k R)
    (hl : Large s P X Y h k R) (hl' : Large s Q X Y h k R)
    (hb : 4 * (100 * (768 + 49152 / R * ∑ i ∈ s, w i)) < (∑ i ∈ s, w i) * ε ^ 2) :
    ∃ i ∈ s, Removes W f (P i) X h ε ∧ Removes W f (Q i) X h ε ∧
      Removes W f (P i) Y k ε ∧ Removes W f (Q i) Y k ε := by
  have hr := hc.scale
  have hr' : 0 < R := zero_lt_one.trans_le hr
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hc.length
  have hh : 0 < h := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0 : ℝ)<3 * R ^ 9) h₁)
  have hk : 0 < k := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0 : ℝ)<3 * R ^ 9) h₂)
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hc.center
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) hc.center'
  exact four_of_offdiag hw (by positivity) he hx hh hy hk hf hp hq
    (large_off hp hl hh hr h₁ (le_max_left ..) hc.center (min_le_left ..) hc.net)
    (large_off hq hl' hh hr h₁ (le_max_left ..) hc.center (min_le_left ..) hc.net)
    (large_off hp hl hk hr h₂ (le_max_right ..) hc.center' (min_le_right ..) hc.net')
    (large_off hq hl' hk hr h₂ (le_max_right ..) hc.center' (min_le_right ..) hc.net')
    hb

end Chowla.Gram
