/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200FullCode

/-! # Logarithmic block geometry and honest message-bit rate at all large native depths -/

@[expose] public section

namespace C200.Coding
open Finset Real Filter
open scoped Topology
noncomputable section

/-- Computable bit length, avoiding equality tests against a real logarithm. -/
def bitWindow (d : ℕ) :=
  (d + 1).log2 + 1

/-- This computable bit length lies between log₂(d+1) and that value plus one. -/
theorem bw_bracket (d : ℕ) :
    Real.log ((d : ℝ) + 1) ≤ (bitWindow d : ℝ) * Real.log 2 ∧
      (bitWindow d : ℝ) * Real.log 2 ≤ Real.log ((d : ℝ) + 1) + Real.log 2 :=
  by
  have hi := Nat.lt_pow_succ_log_self (b := 2) (by decide) (d + 1)
  have lo := Nat.pow_log_le_self 2 (Nat.succ_ne_zero d)
  have H : (d : ℝ) + 1 ≤ (2 : ℝ) ^ bitWindow d := by
    unfold bitWindow
    rw [Nat.log2_eq_log_two]; exact_mod_cast hi.le
  have G : (2 : ℝ) ^ ((d + 1).log2) ≤ (d : ℝ) + 1 := by
    rw [Nat.log2_eq_log_two]
    exact_mod_cast lo
  have h := Real.log_le_log (by positivity : 0 < (d : ℝ) + 1) H
  have g := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ (d + 1).log2) G
  rw [Real.log_pow] at h g
  exact ⟨h, by unfold bitWindow; push_cast; linarith only [g]⟩

/-- A positive integer constant times the public input's bit length. -/
def geom (M d : ℕ) :=
  bitWindow d * M

/-- The logarithmic window grows without bound, yet is asymptotically a zero
fraction of the specimen, and the number of complete available blocks diverges. -/
theorem window_limits {M : ℕ} (hM : 0 < M) :
    Tendsto (fun d : ℕ => (geom M d : ℝ)) atTop atTop ∧
      Tendsto (fun d : ℕ => (geom M d : ℝ) / (d : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun d : ℕ => ((d / geom M d : ℕ) : ℝ)) atTop atTop :=
  by
  let l := fun d : ℕ => (geom M d : ℝ)
  have Mpos : 0 < (M : ℝ) := by exact_mod_cast hM
  have lpos (d : ℕ) : 0 < l d := by dsimp [l, geom, bitWindow]; positivity
  have log2pos := Real.log_pos (by norm_num : 1 < (2 : ℝ))
  have dn : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have d1 : Tendsto (fun d : ℕ => (d : ℝ) + 1) atTop atTop := dn.atTop_add tendsto_const_nhds
  have up : Tendsto (fun d : ℕ => Real.log ((d : ℝ) + 1) * (M / Real.log 2)) atTop atTop :=
    (Real.tendsto_log_atTop.comp d1).atTop_mul_const (div_pos Mpos log2pos)
  have bounds (d : ℕ) :
    Real.log ((d : ℝ) + 1) * (M / Real.log 2) ≤ l d ∧
      l d ≤ (Real.log ((d : ℝ) + 1) + Real.log 2) * (M / Real.log 2) :=
    by
    obtain ⟨b1, b2⟩ := bw_bracket d
    dsimp [l, geom]; push_cast
    constructor
    · rw [← mul_div_assoc, div_le_iff₀ log2pos];
      nlinarith [mul_le_mul_of_nonneg_right b1 Mpos.le]
    · rw [← mul_div_assoc, le_div_iff₀ log2pos];
      nlinarith [mul_le_mul_of_nonneg_right b2 Mpos.le]
  have lu : Tendsto l atTop atTop := tendsto_atTop_mono (fun d => (bounds d).1) up
  have zz := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp d1
  have frac : Tendsto (fun d : ℕ => ((d : ℝ) + 1) / d) atTop (𝓝 1) :=
    by
    have z :=
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    apply (show Tendsto (fun d : ℕ => (1 : ℝ) + 1 / d) atTop (𝓝 1) by simpa using z).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    have ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  have ll : Tendsto (fun d : ℕ => Real.log ((d : ℝ) + 1) / d) atTop (𝓝 0) :=
    by
    have z :
      Tendsto (fun d : ℕ => Real.log ((d : ℝ) + 1) / ((d : ℝ) + 1) * (((d : ℝ) + 1) / d))
        atTop (𝓝 0) :=
      by simpa using zz.mul frac
    apply z.congr; intro d
    field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]
  have top :
    Tendsto (fun d : ℕ => ((Real.log ((d : ℝ) + 1) + Real.log 2) * (M / Real.log 2)) / d)
      atTop (𝓝 0) :=
    by
    have z :=
      (ll.add (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))).mul_const (M / Real.log 2)
    simp only [add_zero, zero_mul] at z
    apply z.congr; intro d; ring
  have small : Tendsto (fun d : ℕ => l d / d) atTop (𝓝 0) :=
    squeeze_zero (fun d => div_nonneg (lpos d).le (Nat.cast_nonneg d))
      (fun d => div_le_div_of_nonneg_right (bounds d).2 (Nat.cast_nonneg d)) top
  have positive : Tendsto (fun d : ℕ => l d / d) atTop (𝓝[>] 0) :=
    by
    apply tendsto_nhdsWithin_iff.mpr; refine ⟨small, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    exact div_pos (lpos d) (show (0 : ℝ) < (d : ℝ) by exact_mod_cast hd)
  have ratio : Tendsto (fun d : ℕ => (d : ℝ) / l d) atTop atTop := by
    simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp positive
  have t : Tendsto (fun d : ℕ => (d : ℝ) / l d - 1) atTop atTop :=
    ratio.atTop_add (C := -1) tendsto_const_nhds
  have nq (d : ℕ) : (d : ℝ) / l d - 1 ≤ (d / geom M d : ℕ) :=
    by
    have nn := Nat.mod_lt d (show 0 < geom M d by unfold geom bitWindow; positivity)
    have eq := Nat.div_add_mod d (geom M d)
    have eq' : (geom M d : ℝ) * (d / geom M d : ℕ) + (d % geom M d : ℕ) = (d : ℝ) := by
      exact_mod_cast eq
    have rr : ((d % geom M d : ℕ) : ℝ) < l d := by dsimp only [l]; exact_mod_cast nn
    rw [sub_le_iff_le_add, div_le_iff₀ (lpos d)]
    change _ ≤ (_ + 1) * ((geom M d) : ℝ); dsimp [l] at rr; nlinarith
  exact ⟨lu, small, tendsto_atTop_mono nq t⟩

/-- Floor-rounded field degree, outer polynomial degree, and all unused tail
sites give the promised message bits per ORIGINAL site (not per retained site). -/
theorem information_rate {M : ℕ} (hM : 0 < M) {ri ro : ℝ} (hi : 0 ≤ ri) (ho : 0 ≤ ro) :
    Tendsto
      (fun d : ℕ => ((⌊ri * (geom M d)⌋₊ : ℝ) * (⌊ro * (d / geom M d : ℕ)⌋₊ : ℝ)) / (d : ℝ))
      atTop (𝓝 (ri * ro)) :=
  by
  obtain ⟨up, small, nu⟩ := window_limits hM
  let L := geom M
  let n := fun d => d / L d
  have lp (d : ℕ) : 0 < L d := by dsimp [L, geom, bitWindow]; positivity
  have rem : Tendsto (fun d : ℕ => ((d % L d : ℕ) : ℝ) / (d : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun d => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d))
      (fun d =>
        div_le_div_of_nonneg_right
          (show ((d % L d : ℕ) : ℝ) ≤ (L d : ℝ) by exact_mod_cast (Nat.mod_lt d (lp d)).le)
          (Nat.cast_nonneg d))
      small
  have coverage : Tendsto (fun d : ℕ => ((n d : ℝ) * (L d : ℝ)) / (d : ℝ)) atTop (𝓝 1) :=
    by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub rem
    simp only [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    have eq : (L d : ℝ) * (n d : ℝ) + (d % L d : ℕ) = (d : ℝ) := by
      exact_mod_cast Nat.div_add_mod d (L d)
    have ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp; linarith
  have z :=
    (((tendsto_nat_floor_mul_div_atTop hi).comp up).mul
          ((tendsto_nat_floor_mul_div_atTop ho).comp nu)).mul
      coverage
  simp only [mul_one] at z
  apply z.congr'
  filter_upwards [nu.eventually_gt_atTop 0] with d hn
  have ln : (L d : ℝ) ≠ 0 := by exact_mod_cast (lp d).ne'
  have nn : (n d : ℝ) ≠ 0 := ne_of_gt hn
  change
    ((⌊ri * (L d)⌋₊ : ℝ) / (L d)) * ((⌊ro * (n d)⌋₊ : ℝ) / (n d)) * ((n d) * (L d) / d) = _
  field_simp; rfl

/-- Floor-rounded correction budget leaves a positive outer-symbol fraction for
the exponential concentration. No parity assumption on block count is needed. -/
theorem radius_budget {ro : ℝ} (hr : 0 ≤ ro) (hr' : ro ≤ 1) (n : ℕ) :
    let k := ⌊ro * n⌋₊
    let z := (n - k) / 2
    k + 2 * z ≤ n ∧ (1 - ro) / 2 * n ≤ (z + 1 : ℕ) :=
  by
  intro k z
  have kx : (k : ℝ) ≤ ro * n := Nat.floor_le (mul_nonneg hr (Nat.cast_nonneg n))
  have le : k ≤ n := by
    exact_mod_cast
      (kx.trans
          (by nlinarith [mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) :
        (k : ℝ) ≤ n)
  have up : k + 2 * z ≤ n := by dsimp [z]; omega
  have down : n < k + 2 * (z + 1) := by dsimp [z]; omega
  have dn : (n : ℝ) < k + 2 * ((z + 1 : ℕ) : ℝ) := by exact_mod_cast down
  exact ⟨up, by nlinarith⟩

/-- At logarithmic block size the finite field can simultaneously seat all
distinct outer evaluation points and fit the expurgated native codebook. -/
theorem field_room {M : ℕ} {ri : ℝ} (hr : 0 ≤ ri) (room : 1 ≤ ri * M) (d : ℕ) :
    let L := geom M d
    let w := ⌊ri * L⌋₊
    d / L ≤ 2 ^ w ∧ (2 ^ w : ℕ) ≤ Real.exp ((ri * Real.log 2) * L) :=
  by
  intro L w
  have deg : bitWindow d ≤ w := by
    apply Nat.le_floor
    change _ ≤ ri * (bitWindow d * M : ℕ); push_cast
    nlinarith [mul_le_mul_of_nonneg_left room
        (Nat.cast_nonneg (bitWindow d) : 0 ≤ (bitWindow d : ℝ))]
  have dlt : d + 1 < 2 ^ (bitWindow d) := by
    unfold bitWindow; rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have bound := Nat.div_le_self d L
  have db : d ≤ 2 ^ (bitWindow d) := (Nat.lt_trans (Nat.lt_succ_self d) dlt).le
  have mono : 2 ^ (bitWindow d) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) deg
  refine ⟨bound.trans (db.trans mono), ?_⟩
  have ww : (w : ℝ) ≤ ri * L := Nat.floor_le (mul_nonneg hr (Nat.cast_nonneg L))
  push_cast
  rw [← Real.exp_log (by norm_num : 0 < (2 : ℝ)), ← Real.exp_natCast_mul]
  rw [Real.log_exp]; apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right ww (Real.log_pos (by norm_num : 1 < (2 : ℝ))).le]

end
end C200.Coding
