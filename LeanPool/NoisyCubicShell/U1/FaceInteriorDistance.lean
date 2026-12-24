/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.FaceLeaves
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Face Interior Distance -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- The maximal dyadic refinement index of the manuscript, with scale at most r/32. -/
def decoderDepth (r : ℕ) : ℕ :=
  Nat.log2 (r / 32)

/-- The characteristic exponent of the three-out-of-four live parity argument. -/
def interiorExponent : ℝ :=
  Real.log 3 / Real.log 2

theorem dyadic_scale_bounds (r : ℕ) (hr : 64 ≤ r) :
    32 * 2 ^ (decoderDepth r) ≤ r ∧ r < 64 * 2 ^ (decoderDepth r) :=
  by
  have hn : r / 32 ≠ 0 := by omega
  have hlow := Nat.log2_self_le hn
  have hup := (Nat.log2_lt (k := (r / 32).log2 + 1) hn).mp (Nat.lt_succ_self _)
  unfold decoderDepth
  rw [pow_succ] at hup
  omega

theorem terminal_box_bound (r s : ℕ) (hs : 0 < s) (hr : 32 * s ≤ r) :
    5 * ((s : ℤ) - 1) + (s : ℤ) * (((((r + 2) / s - 2) + 1) / 2 : ℕ) : ℤ) ≤
      ((3 * r / 4 : ℕ) : ℤ) :=
  by
  let N := (r + 2) / s - 2
  let j := (N + 1) / 2
  have hdev : 2 ≤ (r + 2) / s := (Nat.le_div_iff_mul_le hs).2 (by omega)
  have htop : s * (N + 2) ≤ r + 2 :=
    by
    have e : N + 2 = (r + 2) / s := by unfold N; omega
    rw [e, mul_comm]
    exact Nat.div_mul_le_self _ _
  have hhi : 2 * j ≤ N + 1 := by unfold j; omega
  have hj : (s : ℤ) * (2 * (j : ℤ)) ≤ (s : ℤ) * ((N : ℤ) + 1) := by
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hhi) (Int.natCast_nonneg _)
  have ht : (s : ℤ) * ((N : ℤ) + 2) ≤ r + 2 := by exact_mod_cast htop
  have hr' : 32 * (s : ℤ) ≤ r := by exact_mod_cast hr
  have hfloor : 3 * (r : ℤ) - 3 ≤ 4 * ((3 * r / 4 : ℕ) : ℤ) := by omega
  have hs' : 0 ≤ (s : ℤ) := Int.natCast_nonneg _
  change 5 * ((s : ℤ) - 1) + (s : ℤ) * (j : ℤ) ≤ _
  linarith only [hfloor, hr', hs', hj, ht,
    show (s : ℤ) * (2 * (j : ℤ)) = 2 * ((s : ℤ) * (j : ℤ)) by ring,
    show (s : ℤ) * ((N : ℤ) + 1) = (s : ℤ) * (N : ℤ) + s by ring,
    show (s : ℤ) * ((N : ℤ) + 2) = (s : ℤ) * (N : ℤ) + 2 * s by ring]

theorem interiorExponent_pos : 0 < interiorExponent :=
  by
  unfold interiorExponent
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem dyadic_power_interiorExponent (n : ℕ) :
    (((2 : ℕ) ^ n : ℕ) : ℝ) ^ interiorExponent = (((3 : ℕ) ^ n : ℕ) : ℝ) :=
  by
  have hbase : (2 : ℝ) ^ interiorExponent = 3 :=
    by
    rw [Real.rpow_def_of_pos (by norm_num), interiorExponent]
    have h : (Real.log 2) * (Real.log 3 / Real.log 2) = Real.log 3 := by
      field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    exact (congrArg Real.exp h).trans (Real.exp_log (by norm_num))
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [← Real.rpow_natCast 2 n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (n : ℝ),
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hbase, Real.rpow_natCast]

variable {K : Type*} [Field K] [χ : CharP K 2]

include χ in
/-- The exact geometric interior-distance bound: a changed target bit entails at least
3^⌊log₂(r/32)⌋ distinct altered columns in the square with integer half-side ⌊3r/4⌋. -/
theorem interior_distance_intermediate (x : K) (hx : x ≠ 0) (hz : zVar x ≠ 0)
    (ell : K →+ ZMod 2) (r : ℕ) (hr : 64 ≤ r) (h : ell ((yVar x) ^ r) ≠ 0) :
    ∃ S : Finset (ℤ × ℤ),
      3 ^ (decoderDepth r) ≤ S.card ∧
        (∀ p ∈ S, BoxBound ((3 * r / 4 : ℕ) : ℤ) p ∧ ell (faceLabel x p) ≠ 0) :=
  by
  let n := decoderDepth r
  let s := (2 : ℕ) ^ n
  have ⟨hs, _⟩ := dyadic_scale_bounds r hr
  change 32 * s ≤ r at hs
  have hr' : 2 * 2 ^ n ≤ r + 2 := by change 2 * s ≤ r + 2; omega
  obtain ⟨L⟩ := live_levels x hx hz ell r h n hr'
  obtain ⟨S, hS, hps⟩ := live_leaf_set x hx hz ell n (residualExp r n) L
  refine ⟨S, hS, ?_⟩
  intro p hp
  obtain ⟨hb, hl⟩ := hps p hp
  have hu :
    5 * ((((2 : ℕ) ^ n : ℕ) : ℤ) - 1) +
        (((2 : ℕ) ^ n : ℕ) : ℤ) * (((residualExp r n + 1) / 2 : ℕ) : ℤ) ≤
      ((3 * r / 4 : ℕ) : ℤ) :=
    terminal_box_bound r s (by unfold s; positivity) hs
  refine ⟨?_, hl⟩
  unfold BoxBound at hb ⊢
  exact
    ⟨by linarith [hb.1], by linarith [hb.2.1], by linarith [hb.2.2.1], by linarith [hb.2.2.2]⟩

include χ in
/--
Manuscript v1's interior distance lemma before triangle placement or the thermal-noise argument.
-/
theorem interior_distance (x : K) (hx : x ≠ 0) (hz : zVar x ≠ 0) (ell : K →+ ZMod 2) (r : ℕ)
    (hr : 64 ≤ r) (h : ell ((yVar x) ^ r) ≠ 0) :
    ∃ S : Finset (ℤ × ℤ),
      ((r : ℝ) / 64) ^ interiorExponent ≤ (S.card : ℝ) ∧
        (∀ p ∈ S, BoxBound ((3 * r / 4 : ℕ) : ℤ) p ∧ ell (faceLabel x p) ≠ 0) :=
  by
  obtain ⟨S, hS, hp⟩ := interior_distance_intermediate x hx hz ell r hr h
  refine ⟨S, ?_, hp⟩
  have hk : (r : ℝ) / 64 ≤ (((2 : ℕ) ^ (decoderDepth r) : ℕ) : ℝ) :=
    by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 64)).2
    rw [mul_comm]
    exact_mod_cast (dyadic_scale_bounds r hr).2.le
  refine (Real.rpow_le_rpow (by positivity) hk interiorExponent_pos.le).trans ?_
  rw [dyadic_power_interiorExponent]
  exact_mod_cast hS

/-- The real manuscript's ground-label field specialization of the interior distance lemma. -/
theorem rational_interior_distance (ell : U1.Chi.RF →+ ZMod 2) (r : ℕ) (hr : 64 ≤ r)
    (h : ell ((yVar (RatFunc.X : U1.Chi.RF)) ^ r) ≠ 0) :
    ∃ S : Finset (ℤ × ℤ),
      ((r : ℝ) / 64) ^ interiorExponent ≤ (S.card : ℝ) ∧
        (∀ p ∈ S,
          BoxBound ((3 * r / 4 : ℕ) : ℤ) p ∧ ell (faceLabel (RatFunc.X : U1.Chi.RF) p) ≠ 0) :=
  interior_distance RatFunc.X RatFunc.X_ne_zero rational_zVar_ne ell r hr h

end
end U1.OpenFace
