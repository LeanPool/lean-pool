/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdSchedule

/-! # The original v14 exponential digit target from parameter names alone
At fixed finite read pattern and exponent margin an integer multiple of the public
block length suffices. The actual finite numerators are specified, not an existential PMF. -/

@[expose] public section

namespace C200.Coding.Resource
open Finset Filter C200.Physical C200.Entropy.Pulse
open scoped ENNReal Topology
/-- Field-free and history-free output table: residual is added at the actual lattice origin.
-/
def coldRows {R : ℕ} (B : Fin R → ℕ → Box) (b : ℕ) (j : Fin R) (i : Sites b) :=
  (filled (nativeCell (B j b) b b) (2 ^ b) i : ℚ) / (2 : ℚ) ^ b
/-- The submeasure shared between true and finite laws uses only the pre-fill integer ticks.
-/
noncomputable def coldCommon {R : ℕ} (B : Fin R → ℕ → Box) (b : ℕ) (j : Fin R) :=
  epush (fun i => posRat ((digits (nativeCell (B j b) b b) (2 ^ b) i : ℚ) / (2 : ℚ) ^ b)) site
/-- With an explicit table and true shared submeasure, the remaining fields of the
manuscript's native DigitCertificate are propositions, not hints on how to find the table. -/
structure ColdOK {R : ℕ} (u T : Fin R → ℝ) (τ : ℝ) (L : ℕ) (B : Fin R → ℕ → Box) (b : ℕ) :
    Prop where
  norm : ∀ j, ∑ i, coldRows B b j i = 1
  le_true : ∀ j z, coldCommon B b j z ≤ thermalSite (u j) (T j) z
  le_finite : ∀ j z, coldCommon B b j z ≤ epush (fun i => posRat (coldRows B b j i)) site z
  error : 2 * (1 - ((∏ j, ∑' z, coldCommon B b j z) ^ L).toReal) ≤ Real.exp (-τ * L)
private theorem margin_power (τ : ℝ) (R : ℕ) :
    ∃ M : ℕ,
      0 < M ∧
        ∀ᶠ L : ℕ in atTop,
          2 * ((R * L : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M * L) ≤ Real.exp (-τ * L) :=
  by
  obtain ⟨M, hm⟩ := exists_nat_gt (max (0 : ℝ) (τ / (Real.log 2)))
  have mp : 0 < M := by exact_mod_cast (le_max_left ..).trans_lt hm
  have logtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM : τ < (M : ℝ) * Real.log 2 :=
    (div_lt_iff₀ logtwo).mp ((le_max_right ..).trans_lt hm)
  let r := Real.exp (τ - (M : ℝ) * Real.log 2)
  have rp : 0 < r := Real.exp_pos _
  have r1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have tend := tendsto_pow_const_mul_const_pow_of_lt_one 1 rp.le r1
  have tend' : Tendsto (fun L : ℕ => 2 * (R : ℝ) * ((L : ℝ) * r ^ L)) atTop (𝓝 0) := by
    simpa using tend.const_mul (2 * (R : ℝ))
  refine ⟨M, mp, ?_⟩
  filter_upwards [tend'.eventually_le_const zero_lt_one] with L hL
  have expq : (1 / 2 : ℝ) ^ (M * L) = Real.exp (-(M : ℝ) * Real.log 2 * L) :=
    by
    rw [show -(M : ℝ) * Real.log 2 * L = -(((M * L : ℕ) : ℝ) * Real.log 2) by push_cast; ring,
      Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp
  have prod : Real.exp (-(M : ℝ) * Real.log 2 * L) * Real.exp (τ * L) = r ^ L := by
    rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; ring
  rw [expq, show -τ * (L : ℝ) = -(τ * L) by ring, Real.exp_neg, ← one_div,
    le_div_iff₀ (Real.exp_pos _)]
  push_cast
  calc
    _ = 2 * (R : ℝ) * ((L : ℝ) * (Real.exp (-(M : ℝ) * Real.log 2 * L) * Real.exp (τ * L))) :=
      by ring
    _ ≤ _ := by rw [prod]; exact hL
/-- For any fixed finite collection of actual parameter names B, coupling to the true
K-by-L joint native law at its required exponential accuracy takes only 2 M L work bits,
4 M L + 1 possible scalar sites, and integer grid denominator 2^(2 M L). -/
theorem native_linear_cold_certificate {R : ℕ} (u T : Fin R → ℝ) (tp : ∀ j, 0 < T j) (τ : ℝ)
    (B : Fin R → ℕ → Box) (valid : ∀ j b, (B j b).Valid (u j) (T j) ((1 / 2 : ℚ) ^ b)) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ L : ℕ in atTop, ColdOK u T τ L B (2 * (M * L)) :=
  by
  obtain ⟨M, mp, bg⟩ := margin_power τ R
  have grow : Tendsto (fun n : ℕ => M * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ M * n; exact Nat.le_mul_of_pos_left _ mp)
      tendsto_id
  have ok :=
    Filter.eventually_all.mpr
      (fun j : Fin R => (grow.eventually (two_precision_schedule (tp j) (B j) (valid j))))
  refine ⟨M, mp, ?_⟩
  filter_upwards [ok, bg] with L hm hbudget
  let p := M * L; let b := 2 * p
  let cell := fun j => nativeCell (B j b) b b
  have z (j : Fin R) : 0 < (B j b).cold := (hm j).1
  have vals (j i) := nativeCell_valid (valid j b) (z j) b b i
  have hbud : 2 * ((R * L : ℕ) : ℝ) * (((1 / 2 : ℚ) ^ p : ℚ) : ℝ) ≤ Real.exp (-τ * L) := by
    simpa only [p, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hbudget
  let cert :=
    coldCert u T tp τ L b (2 ^ b) (fun j => (hm j).2.1) (fun j => (hm j).2.2.1)
      (by positivity) cell (fun j i => (vals j i).1) (fun j i => (vals j i).2)
      ((1 / 2 : ℚ) ^ p) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      (fun j => (hm j).2.2.2) hbud
  have norm (j) : ∑ i, coldRows B b j i = 1 :=
    by
    have h := cert.norm j
    change (∑ i : Sites b, (filled (cell j) (2 ^ b) i : ℚ) / (↑(2 ^ b : ℕ) : ℚ)) = 1 at h
    simpa only [Nat.cast_pow, Nat.cast_ofNat, cell, coldRows] using h
  have weq (j) : cert.w j = coldCommon B b j := by
    change epush _ site = _
    simp only [coldCommon, cell, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨norm, fun j z' => weq j ▸ cert.wp j z', ?_, ?_⟩
  · intro j z'
    unfold coldCommon
    apply image_le
    intro i
    apply ENNReal.ofReal_le_ofReal
    apply Rat.cast_le.mpr
    dsimp [coldRows, filled]
    gcongr
    omega
  · simpa only [weq] using cert.eps
end C200.Coding.Resource
