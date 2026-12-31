/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.
-- Long proofs were split into smaller lemmas.

module

public import LeanPool.YuHalfStability.YuHalf.Profile.IsoHelpers
public import Mathlib.Tactic.IntervalCases

/-!
# `YuHalf.Profile.NewtonOk`: Certified `ok = true` & `invV = true` of `YValLeft` Near the Collar

Proves `YValLeft_ok_invV_near_collar`: for every exact radius-0 ball `p : B` with `p.ok = true`
and `cA1.M - 2 ≤ p.M ≤ cA2.M + 2` (`p.mid ∈ [1/256 - 2·2⁻⁹⁶, 1/4 + 2·2⁻⁹⁶]`),
`(YValLeft p).ok = true` and `B.invV (YValLeft p) = true`.
-/

@[expose] public section

namespace YuHalf.Profile.NewtonOk

open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers

noncomputable section

/-! ## 1. Elementary Bounds on `exp` and Root Range `[47/100, 189/100]` -/

theorem exp_neg_ge_of_le_37_10 {u : ℝ} (hu : u ≤ 37 / 10) :
    (1 / 64 : ℝ) ≤ Real.exp (-u) := by
  have h1 : 1 - u / 32 ≤ Real.exp (-u / 32) := by
    linarith [Real.add_one_le_exp (-u / 32)]
  have hbase : (283 / 320 : ℝ) ≤ 1 - u / 32 := by linarith
  have hpow : (283 / 320 : ℝ) ^ 32 ≤ (Real.exp (-u / 32)) ^ 32 :=
    pow_le_pow_left₀ (by norm_num) (hbase.trans h1) 32
  have hexp : (Real.exp (-u / 32)) ^ 32 = Real.exp (-u) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have hnum : (1 / 64 : ℝ) ≤ (283 / 320 : ℝ) ^ 32 := by norm_num
  exact hnum.trans (hpow.trans_eq hexp)

theorem exp_le_one_add_two_mul {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    Real.exp v ≤ 1 + 2 * v := by
  have h1 : 1 - v ≤ Real.exp (-v) := by linarith [Real.add_one_le_exp (-v)]
  have hpos : 0 < 1 - v := by linarith
  have hmul : 1 ≤ (1 - v) * (1 + 2 * v) := by nlinarith
  have hexp : Real.exp v * Real.exp (-v) = 1 := by rw [← Real.exp_add]; simp
  have hle : Real.exp v * (1 - v) ≤ (1 + 2 * v) * (1 - v) := by
    calc Real.exp v * (1 - v)
        ≤ Real.exp v * Real.exp (-v) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos v).le
      _ = 1 := hexp
      _ ≤ (1 + 2 * v) * (1 - v) := by linarith
  exact le_of_mul_le_mul_right hle hpos

theorem erfInt_two_lt_nine_tenths : erfIntRealAux 2 < 9 / 10 := by
  have hlt : B.lt (erfInt32 B.two) (B.ofRat 9 10) = true := by decide +kernel
  exact B.lt_sound hlt (Bmem_erfInt32_aux Bmem_two) (by simpa using Bmem_ofRat 9 10)

theorem erfInt_47_100_bounds :
    43 / 100 < erfIntRealAux (47 / 100) ∧ erfIntRealAux (47 / 100) < 442 / 1000 := by
  have h1 : B.lt (B.ofRat 43 100) (erfInt32 (B.ofRat 47 100)) = true := by decide +kernel
  have h2 : B.lt (erfInt32 (B.ofRat 47 100)) (B.ofRat 442 1000) = true := by decide +kernel
  exact ⟨B.lt_sound h1 (by simpa using Bmem_ofRat 43 100)
      (Bmem_erfInt32_aux (by simpa using Bmem_ofRat 47 100)),
    B.lt_sound h2 (Bmem_erfInt32_aux (by simpa using Bmem_ofRat 47 100))
      (by simpa using Bmem_ofRat 442 1000)⟩

theorem erfInt_89_100_gt : (69 / 100 : ℝ) < erfIntRealAux (89 / 100) := by
  have hlt : B.lt (B.ofRat 69 100) (erfInt32 (B.ofRat 89 100)) = true := by decide +kernel
  exact B.lt_sound hlt (by simpa using Bmem_ofRat 69 100)
    (Bmem_erfInt32_aux (by simpa using Bmem_ofRat 89 100))

theorem erfInt_191_100_gt : (8794 / 10000 : ℝ) < erfIntRealAux (191 / 100) := by
  have hlt : B.lt (B.ofRat 8794 10000) (erfInt32 (B.ofRat 191 100)) = true := by decide +kernel
  exact B.lt_sound hlt (by simpa using Bmem_ofRat 8794 10000)
    (Bmem_erfInt32_aux (by simpa using Bmem_ofRat 191 100))

theorem e_ext_collar_bounds {c : ℝ}
    (hc0 : 1 / 256 - 2 / 2 ^ 96 ≤ c) (hc1 : c ≤ 1 / 4 + 2 / 2 ^ 96) :
    47 / 100 ≤ eExt c ∧ eExt c ≤ 191 / 100 ∧
    442 / 1000 ≤ (Real.sqrt Real.pi / 2) * (1 - 2 * c) ∧
    (Real.sqrt Real.pi / 2) * (1 - 2 * c) ≤ 8794 / 10000 := by
  have hc_lo : 3 / 1024 ≤ c := by
    have : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
    linarith
  have hc_hi : c ≤ 1021 / 1024 := by
    have : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
    linarith
  have hspec := (e_ext_spec hc_lo hc_hi).2
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d20]
  have hsp_lo : (1772 / 1000 : ℝ) ≤ Real.sqrt Real.pi := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1772 / 1000)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsp_hi : Real.sqrt Real.pi ≤ (1772454 / 1000000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1772454 / 1000000)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have ht_lo : (442 / 1000 : ℝ) ≤ (Real.sqrt Real.pi / 2) * (1 - 2 * c) := by
    have h1m2c : (1 / 2 - 4 / 2 ^ 96 : ℝ) ≤ 1 - 2 * c := by linarith
    have hnn : (0 : ℝ) ≤ 1 / 2 - 4 / 2 ^ 96 := by norm_num
    have h1 : (1772 / 1000 / 2 : ℝ) * (1 / 2 - 4 / 2 ^ 96) ≤
        (Real.sqrt Real.pi / 2) * (1 - 2 * c) :=
      mul_le_mul (by linarith) h1m2c hnn (by positivity)
    have hnum : (442 / 1000 : ℝ) ≤ (1772 / 1000 / 2 : ℝ) * (1 / 2 - 4 / 2 ^ 96) := by norm_num
    exact hnum.trans h1
  have ht_hi : (Real.sqrt Real.pi / 2) * (1 - 2 * c) ≤ (8794 / 10000 : ℝ) := by
    have h1m2c : 1 - 2 * c ≤ (127 / 128 + 4 / 2 ^ 96 : ℝ) := by linarith
    have hnn : (0 : ℝ) ≤ 1 - 2 * c := by
      have : (2 : ℝ) / 2 ^ 96 ≤ 1 / 8 := by norm_num
      linarith
    have h1 : (Real.sqrt Real.pi / 2) * (1 - 2 * c) ≤
        (1772454 / 1000000 / 2 : ℝ) * (127 / 128 + 4 / 2 ^ 96) :=
      mul_le_mul (by linarith) h1m2c hnn (by norm_num)
    have hnum : (1772454 / 1000000 / 2 : ℝ) * (127 / 128 + 4 / 2 ^ 96) ≤ 8794 / 10000 := by
      norm_num
    exact h1.trans hnum
  have herf47 := erfInt_47_100_bounds.2
  have herf191 := erfInt_191_100_gt
  refine ⟨?_, ?_, ht_lo, ht_hi⟩
  · exact erfInt_strictMono.le_iff_le.mp (by linarith)
  · exact erfInt_strictMono.le_iff_le.mp (by linarith)

theorem sub_erfInt_mono {a b : ℝ} (hab : a ≤ b) :
    a - erfIntRealAux a ≤ b - erfIntRealAux b := by
  let g : ℝ → ℝ := fun s => s - erfIntRealAux s
  have hg : ∀ s : ℝ, HasDerivAt g (1 - Real.exp (-(s ^ 2))) s :=
    fun s => (hasDerivAt_id s).sub (erfInt_hasDerivAt s)
  have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hab
    (fun s _ => (hg s).continuousAt.continuousWithinAt)
    (fun s _ _ => ⟨_, hg s, by
      have : Real.exp (-(s ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
      linarith⟩)
  dsimp only [g] at hle
  exact hle

/-! ## 2. Radius & Validity Bounds for `Ball96`, `erfInt32`, and `expNeg32` -/

private theorem nat_shl_eq (x n : ℕ) : Nat.shiftLeft x n = x * 2 ^ n := Nat.shiftLeft_eq x n
private theorem nat_shr_eq (x n : ℕ) : Nat.shiftRight x n = x / 2 ^ n := Nat.shiftRight_eq_div_pow
  x n
private theorem nat_div_eq (x y : ℕ) : Nat.div x y = x / y := rfl

private theorem abs_le_abs_sub_add (m x : ℝ) : |m| ≤ |x - m| + |x| := by
  simpa [abs_sub_comm] using abs_add_le (m - x) x

private theorem abs_one_sub_le (x : ℝ) : |1 - x| ≤ 1 + |x| := by
  calc |1 - x| = |1 + (-x)| := by rw [sub_eq_add_neg]
    _ ≤ |1| + |-x| := abs_add_le 1 (-x)
    _ = 1 + |x| := by rw [abs_one, abs_neg]

private theorem nonneg_of_zero_le {x : B} (hok : x.ok = true) (hlb : 0 ≤ x.lbOf) :
    B.nonneg x = true := by
  have hle := le_true_of_ubOf_le_lbOf B.zero_exact.1 hok (by rw [B.zero_exact.2.2]; exact hlb)
  unfold B.le at hle; unfold B.nonneg
  simp only [B.zero, hok, band, Nat.add_eq, Nat.zero_add] at hle ⊢
  exact hle

private theorem cO_eq : (B.cO : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
private theorem cO2_eq : (B.cO2 : ℝ) = 2 * 2 ^ 192 := by unfold B.cO2; norm_num
private theorem cS_eq : (B.cS : ℝ) = 2 ^ 96 := by unfold B.cS; norm_num
private theorem cC_eq : (B.cC : ℝ) = 2 ^ 192 * 2 ^ 192 + 2 ^ 192 * 2 ^ 96 := by
  unfold B.cC; norm_num

private theorem am_eq_abs_mid (a : B) : (B.am a : ℝ) / 2 ^ 96 = |a.mid| := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  unfold B.am B.mid
  simp only [Nat.add_eq, Nat.sub_eq]
  rcases le_total a.M B.cO with h | h
  · have hR : (a.M : ℝ) ≤ 2 ^ 192 := by rw [← cO_eq]; exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h, cO_eq,
      abs_div, abs_of_pos hS, abs_of_nonpos (by linarith)]
    ring
  · have hR : (2 : ℝ) ^ 192 ≤ a.M := by rw [← cO_eq]; exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h, cO_eq,
      abs_div, abs_of_pos hS, abs_of_nonneg (by linarith)]

theorem B_sub_ok_rad {a b : B}
    (hb : |b.mid| ≤ 1024) (hab : |a.mid - b.mid| ≤ 1024) :
    (B.sub a b).ok = band a.ok b.ok ∧ (B.sub a b).rad = a.rad + b.rad := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hbM : b.M ≤ B.cO2 := by
    have h1 : (b.M : ℝ) - 2 ^ 192 ≤ 1024 * 2 ^ 96 := by
      have := (abs_le.mp hb).2; unfold B.mid at this; exact (div_le_iff₀ hS).mp this
    have h2 : (b.M : ℝ) ≤ (B.cO2 : ℝ) := by
      rw [cO2_eq]
      have hnum : (1024 : ℝ) * 2 ^ 96 ≤ 2 ^ 192 := by norm_num
      linarith
    exact (Nat.cast_le (α := ℝ)).mp h2
  have haM : B.cO ≤ a.M + (B.cO2 - b.M) := by
    have h1 : -1024 * 2 ^ 96 ≤ ((a.M : ℝ) - 2 ^ 192) - ((b.M : ℝ) - 2 ^ 192) := by
      have := (abs_le.mp hab).1; unfold B.mid at this
      have hdiv : -1024 ≤ (((a.M : ℝ) - 2 ^ 192) - ((b.M : ℝ) - 2 ^ 192)) / 2 ^ 96 := by linarith
      have := (le_div_iff₀ hS).mp hdiv; linarith
    have h2 : (B.cO : ℝ) ≤ ((a.M + (B.cO2 - b.M) : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hbM, cO_eq, cO2_eq]
      have hnum : (1024 : ℝ) * 2 ^ 96 ≤ 2 ^ 192 := by norm_num
      linarith
    exact (Nat.cast_le (α := ℝ)).mp h2
  refine ⟨rfl, ?_⟩
  unfold B.sub B.subR B.addR B.negR B.rad
  simp only [Nat.add_eq, Nat.sub_eq, Nat.sub_eq_zero_of_le hbM, Nat.sub_eq_zero_of_le haM,
    Nat.add_zero, Nat.cast_add]
  ring

private theorem B_rad_nonneg (a : B) : 0 ≤ a.rad := by
  unfold B.rad; positivity

private theorem cO_le_add_of_add_le {cO M R : ℕ} (h : cO + R ≤ M) : cO ≤ M + R := by
  omega

private theorem loNat_le_hiNat (a : B) : B.loNat a ≤ B.hiNat a := by
  unfold B.loNat B.hiNat
  simp only [Nat.sub_eq, Nat.add_eq]
  generalize B.cO = cO_n
  omega

private theorem sub_le_add_nat (x y : ℕ) : Nat.sub x y ≤ Nat.add x y := by
  simp only [Nat.sub_eq, Nat.add_eq]; omega

private theorem natMax_mid_le {lo hi mid : ℕ} (hm : mid = (lo + hi + 1) / 2) :
    B.natMax (Nat.sub mid lo) (Nat.sub hi mid) ≤ (hi - lo + 1) / 2 := by
  unfold B.natMax
  cases Nat.blt (Nat.sub mid lo) (Nat.sub hi mid) <;>
    (simp only [bsel_true, bsel_false, Nat.sub_eq]; omega)

private theorem mk_ok (m r : ℕ) (k : Bool) : (B.mk m r k).ok = k := rfl

private theorem mk_rad_zero (m : ℕ) (k : Bool) : (B.mk m 0 k).rad = 0 := by
  change ((0 : ℕ) : ℝ) / 2 ^ 96 = 0
  rw [Nat.cast_zero, zero_div]

private theorem fromNonnegBounds_eq (lo hi : ℕ) (k : Bool) :
    B.fromNonnegBounds lo hi k =
      B.mk (Nat.add B.cO (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1))
        (B.natMax
          (Nat.sub (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1) lo)
          (Nat.sub hi (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1)))
        k := rfl

private theorem fromNonnegBounds_ok (lo hi : ℕ) (k : Bool) :
    (B.fromNonnegBounds lo hi k).ok = k :=
  (congrArg B.ok (fromNonnegBounds_eq lo hi k)).trans (mk_ok _ _ _)

private theorem bsel_ok_same (c : Bool) (x y : B) (k : Bool) (hx : x.ok = k) (hy : y.ok = k) :
    (bsel c x y).ok = k := by
  cases c
  · exact hy
  · exact hx

private theorem mulNonnegR_eq (a b : B) (k : Bool) :
    B.mulNonnegR a b k =
      bsel (bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0))
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1)
          k) := rfl

private theorem mulNonnegR_ok (a b : B) (k : Bool) : (B.mulNonnegR a b k).ok = k :=
  (congrArg B.ok (mulNonnegR_eq a b k)).trans
    (bsel_ok_same _ _ _ k rfl (fromNonnegBounds_ok _ _ k))

private theorem sqR_eq (a : B) (k : Bool) :
    B.sqR a k =
      bsel (Nat.beq (Nat.add (B.am a) a.R) 0)
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (Nat.sub (B.am a) a.R) (Nat.sub (B.am a) a.R)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (B.am a) a.R) (Nat.add (B.am a) a.R)) 96) 1)
          k) := rfl

private theorem sqR_ok (a : B) (k : Bool) : (B.sqR a k).ok = k :=
  (congrArg B.ok (sqR_eq a k)).trans
    (bsel_ok_same _ _ _ k rfl (fromNonnegBounds_ok _ _ k))

private theorem mul_eq_bsel (a b : B) :
    B.mul a b = bsel (band (B.isNonnegRaw a) (B.isNonnegRaw b))
      (B.mulNonnegR a b (band a.ok b.ok)) (B.mulR a b (band a.ok b.ok)) := rfl

theorem B_mul_ok (a b : B) : (B.mul a b).ok = band a.ok b.ok :=
  (congrArg B.ok (mul_eq_bsel a b)).trans
    (bsel_ok_same _ _ _ (band a.ok b.ok) (mulNonnegR_ok a b _) rfl)

theorem B_div_ok (a b : B) : (B.div a b).ok = band a.ok (band b.ok (B.invV b)) :=
  B_mul_ok a (B.inv b)

private theorem shr_bounds_nat (x n : ℕ) :
    ((Nat.shiftRight x n : ℕ) : ℝ) * 2 ^ n ≤ x ∧
    (x : ℝ) ≤ ((Nat.shiftRight x n : ℕ) + 1) * 2 ^ n := by
  rw [nat_shr_eq]
  have h1 : (x / 2 ^ n) * 2 ^ n ≤ x := Nat.div_mul_le_self x (2 ^ n)
  have h2 : x ≤ (x / 2 ^ n) * 2 ^ n + 2 ^ n :=
    (Nat.lt_div_mul_add (a := x) (b := 2 ^ n) (pow_pos (by decide : 0 < 2) n)).le
  constructor
  · have hc := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast at hc; exact hc
  · have hc := (Nat.cast_le (α := ℝ)).mpr h2
    push_cast at hc; linarith

private theorem div_bounds_nat (x d : ℕ) (hd : 0 < d) :
    ((x / d : ℕ) : ℝ) * d ≤ x ∧ (x : ℝ) ≤ ((x / d : ℕ) + 1) * d := by
  have h1 : (x / d) * d ≤ x := Nat.div_mul_le_self x d
  have h2 : x ≤ (x / d) * d + d := (Nat.lt_div_mul_add (a := x) (b := d) hd).le
  constructor
  · have hc := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast at hc; exact hc
  · have hc := (Nat.cast_le (α := ℝ)).mpr h2
    push_cast at hc; linarith

theorem B_mul_ok_rad {a b : B} {A K : ℝ}
    (hA : |a.mid| + a.rad ≤ A) (hK : |b.mid| + b.rad ≤ K)
    (hA8 : A ≤ 8) (hK512 : K ≤ 512) :
    (B.mul a b).ok = band a.ok b.ok ∧
    (B.mul a b).rad ≤ A * b.rad + K * a.rad + 4 / 2 ^ 96 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have ha_rad_nn : 0 ≤ a.rad := B_rad_nonneg a
  have hb_rad_nn : 0 ≤ b.rad := B_rad_nonneg b
  refine ⟨B_mul_ok a b, ?_⟩
  unfold B.mul
  cases hnn : band (B.isNonnegRaw a) (B.isNonnegRaw b)
  · rw [bsel_false]
    unfold B.mulR B.rad
    have hno_uf : Nat.shiftLeft (Nat.add a.M b.M) 192 ≤ Nat.add (Nat.mul a.M b.M) B.cC := by
      simp only [Nat.add_eq, Nat.mul_eq]
      have ha_abs : |(a.M : ℝ) - 2 ^ 192| ≤ 8 * 2 ^ 96 := by
        have h1 : |a.mid| ≤ 8 := by linarith
        unfold B.mid at h1; rw [abs_div, abs_of_pos hS, div_le_iff₀ hS] at h1; exact h1
      have hb_abs' : |(b.M : ℝ) - 2 ^ 192| ≤ 512 * 2 ^ 96 := by
        have h1 : |b.mid| ≤ 512 := by linarith
        unfold B.mid at h1; rw [abs_div, abs_of_pos hS, div_le_iff₀ hS] at h1; exact h1
      have hprod : -4096 * (2 ^ 96 : ℝ) ^ 2 ≤ ((a.M : ℝ) - 2 ^ 192) * ((b.M : ℝ) - 2 ^ 192) := by
        have hle : |((a.M : ℝ) - 2 ^ 192) * ((b.M : ℝ) - 2 ^ 192)| ≤ 4096 * (2 ^ 96 : ℝ) ^ 2 := by
          rw [abs_mul]
          calc |(a.M : ℝ) - 2 ^ 192| * |(b.M : ℝ) - 2 ^ 192|
              ≤ (8 * 2 ^ 96) * (512 * 2 ^ 96) :=
                mul_le_mul ha_abs hb_abs' (abs_nonneg _) (by positivity)
            _ = 4096 * (2 ^ 96) ^ 2 := by ring
        linarith [(abs_le.mp hle).1]
      have hreal : ((Nat.shiftLeft (a.M + b.M) 192 : ℕ) : ℝ) ≤ ((a.M * b.M + B.cC : ℕ) : ℝ) := by
        rw [nat_shl_eq]
        push_cast
        rw [cC_eq]
        have hid : (a.M : ℝ) * b.M + (2 ^ 192 * 2 ^ 192 + 2 ^ 192 * 2 ^ 96) -
            ((a.M : ℝ) + b.M) * 2 ^ 192 =
            ((a.M : ℝ) - 2 ^ 192) * ((b.M : ℝ) - 2 ^ 192) + 2 ^ 192 * 2 ^ 96 := by ring
        have hbig : (4096 : ℝ) * (2 ^ 96) ^ 2 ≤ 2 ^ 192 * 2 ^ 96 := by norm_num
        linarith
      exact (Nat.cast_le (α := ℝ)).mp hreal
    have hsub0 : Nat.sub (Nat.shiftLeft (Nat.add a.M b.M) 192) (Nat.add (Nat.mul a.M b.M) B.cC) = 0
      :=
      Nat.sub_eq_zero_of_le hno_uf
    have hshr0 : Nat.shiftRight 0 96 = 0 := by rw [nat_shr_eq, Nat.zero_div]
    dsimp only []
    rw [hsub0, hshr0]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.add_zero]
    have hdiv : ((Nat.shiftRight (B.am a * b.R + (B.am b + b.R) * a.R) 96 : ℕ) : ℝ) ≤
        ((B.am a * b.R + (B.am b + b.R) * a.R : ℕ) : ℝ) / 2 ^ 96 := by
      rw [le_div_iff₀ hS]
      exact (shr_bounds_nat _ 96).1
    have ham_a : (B.am a : ℝ) / 2 ^ 96 ≤ A := by rw [am_eq_abs_mid]; linarith
    have ham_b : ((B.am b : ℝ) + b.R) / 2 ^ 96 ≤ K := by
      have : ((B.am b : ℝ) + b.R) / 2 ^ 96 = |b.mid| + b.rad := by
        rw [add_div, am_eq_abs_mid]; rfl
      linarith
    have hdiv' : ((Nat.shiftRight (B.am a * b.R + (B.am b + b.R) * a.R) 96 : ℕ) : ℝ) / 2 ^ 96 ≤
        ((B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R) / 2 ^ 96 / 2 ^ 96 := by
      have hcast : ((B.am a * b.R + (B.am b + b.R) * a.R : ℕ) : ℝ) =
          (B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R := by push_cast; ring
      rw [← hcast]
      exact div_le_div_of_nonneg_right hdiv hS.le
    have hnum : ((B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R) / 2 ^ 96 / 2 ^ 96 ≤
        A * ((b.R : ℝ) / 2 ^ 96) + K * ((a.R : ℝ) / 2 ^ 96) := by
      have heq : ((B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R) / 2 ^ 96 / 2 ^ 96 =
          ((B.am a : ℝ) / 2 ^ 96) * ((b.R : ℝ) / 2 ^ 96) +
          (((B.am b : ℝ) + b.R) / 2 ^ 96) * ((a.R : ℝ) / 2 ^ 96) := by ring
      rw [heq]
      exact add_le_add (mul_le_mul_of_nonneg_right ham_a hb_rad_nn)
        (mul_le_mul_of_nonneg_right ham_b ha_rad_nn)
    have h34 : (3 : ℝ) / 2 ^ 96 ≤ 4 / 2 ^ 96 := by norm_num
    rw [Nat.cast_add, Nat.cast_ofNat, add_div]
    linarith
  · rw [bsel_true]
    obtain ⟨hnna, hnnb⟩ := band_eq_true_iff.mp hnn
    have ha_ge : B.cO + a.R ≤ a.M := by
      unfold B.isNonnegRaw at hnna
      cases hblt : Nat.blt a.M (Nat.add B.cO a.R)
      · exact Nat.le_of_not_lt (fun h => by
          change Nat.blt a.M (B.cO + a.R) = false at hblt; rw [Nat.blt_eq.mpr h] at hblt; cases
            hblt)
      · rw [hblt] at hnna; cases hnna
    have hb_ge : B.cO + b.R ≤ b.M := by
      unfold B.isNonnegRaw at hnnb
      cases hblt : Nat.blt b.M (Nat.add B.cO b.R)
      · exact Nat.le_of_not_lt (fun h => by
          change Nat.blt b.M (B.cO + b.R) = false at hblt; rw [Nat.blt_eq.mpr h] at hblt; cases
            hblt)
      · rw [hblt] at hnnb; cases hnnb
    unfold B.mulNonnegR; dsimp only []
    cases hzero : bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0)
    · rw [bsel_false]
      unfold B.fromNonnegBounds B.rad; dsimp only []
      generalize hlo_def : Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96 = lo
      generalize hhi_def : Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1 = hi
      generalize hmid_def : Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1 = mid
      have hlo_le_hi : lo ≤ hi := by
        rw [← hlo_def, ← hhi_def]
        simp only [nat_shr_eq, Nat.mul_eq, Nat.add_eq]
        exact le_trans (Nat.div_le_div_right (Nat.mul_le_mul (loNat_le_hiNat a) (loNat_le_hiNat
          b))) (Nat.le_succ _)
      have hrad_nat : B.natMax (Nat.sub mid lo) (Nat.sub hi mid) ≤ (hi - lo + 1) / 2 :=
        natMax_mid_le (by rw [← hmid_def, nat_shr_eq]; simp only [Nat.add_eq, pow_one])
      clear hmid_def
      have hrad_real : ((B.natMax (Nat.sub mid lo) (Nat.sub hi mid) : ℕ) : ℝ) ≤
          ((hi : ℝ) - lo + 1) / 2 := by
        have hc := (Nat.cast_le (α := ℝ)).mpr ((Nat.mul_le_mul_right 2 hrad_nat).trans
          (Nat.div_mul_le_self _ 2))
        push_cast at hc
        rw [Nat.cast_sub hlo_le_hi] at hc
        linarith
      have hlo_lb : ((B.loNat a : ℝ) * B.loNat b) / 2 ^ 96 - 1 ≤ lo := by
        rw [← hlo_def]; simp only [Nat.mul_eq]
        have hs := (shr_bounds_nat (Nat.mul (B.loNat a) (B.loNat b)) 96).2
        simp only [Nat.mul_eq, Nat.cast_mul] at hs
        rw [div_sub_one hS.ne', div_le_iff₀ hS]
        linarith
      have hhi_ub : (hi : ℝ) ≤ ((B.hiNat a : ℝ) * B.hiNat b) / 2 ^ 96 + 1 := by
        rw [← hhi_def]; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_one]
        have hs := (shr_bounds_nat (Nat.mul (B.hiNat a) (B.hiNat b)) 96).1
        simp only [Nat.mul_eq, Nat.cast_mul] at hs
        have h1 : ((Nat.shiftRight (B.hiNat a * B.hiNat b) 96 : ℕ) : ℝ) ≤
            ((B.hiNat a : ℝ) * B.hiNat b) / 2 ^ 96 := (le_div_iff₀ hS).mpr hs
        linarith
      clear hlo_def hhi_def
      have hdiff_ab : (B.hiNat a : ℝ) * B.hiNat b - (B.loNat a : ℝ) * B.loNat b =
          2 * a.R * B.hiNat b + 2 * b.R * B.loNat a := by
        have hla : (B.loNat a : ℝ) = (a.M : ℝ) - B.cO - a.R := by
          unfold B.loNat; simp only [Nat.sub_eq, Nat.add_eq]; rw [Nat.cast_sub ha_ge]; push_cast;
            ring
        have hha : (B.hiNat a : ℝ) = (a.M : ℝ) - B.cO + a.R := by
          unfold B.hiNat; simp only [Nat.sub_eq, Nat.add_eq]
          rw [Nat.cast_sub (cO_le_add_of_add_le ha_ge)]; push_cast; ring
        have hlb : (B.loNat b : ℝ) = (b.M : ℝ) - B.cO - b.R := by
          unfold B.loNat; simp only [Nat.sub_eq, Nat.add_eq]; rw [Nat.cast_sub hb_ge]; push_cast;
            ring
        have hhb : (B.hiNat b : ℝ) = (b.M : ℝ) - B.cO + b.R := by
          unfold B.hiNat; simp only [Nat.sub_eq, Nat.add_eq]
          rw [Nat.cast_sub (cO_le_add_of_add_le hb_ge)]; push_cast; ring
        rw [hla, hha, hlb, hhb]; ring
      have hloA_le : (B.loNat a : ℝ) / 2 ^ 96 ≤ A := by
        have hla : (B.loNat a : ℝ) / 2 ^ 96 = a.mid - a.rad := by
          unfold B.loNat B.mid B.rad; simp only [Nat.sub_eq, Nat.add_eq]
          rw [Nat.cast_sub ha_ge, Nat.cast_add, cO_eq]; ring
        linarith [le_abs_self a.mid]
      have hhiB_le : (B.hiNat b : ℝ) / 2 ^ 96 ≤ K := by
        have hhb : (B.hiNat b : ℝ) / 2 ^ 96 = b.mid + b.rad := by
          unfold B.hiNat B.mid B.rad; simp only [Nat.sub_eq, Nat.add_eq]
          rw [Nat.cast_sub (cO_le_add_of_add_le hb_ge), Nat.cast_add, cO_eq]; ring
        linarith [le_abs_self b.mid]
      have hmid_step : ((hi : ℝ) - lo + 1) / 2 ≤ K * a.R + A * b.R + 3 / 2 := by
        have h1 : (hi : ℝ) - lo ≤ ((B.hiNat a : ℝ) * B.hiNat b - (B.loNat a : ℝ) * B.loNat b) / 2 ^
          96 + 2 := by
          linarith [hlo_lb, hhi_ub]
        rw [hdiff_ab] at h1
        have h2 : (2 * (a.R : ℝ) * B.hiNat b + 2 * b.R * B.loNat a) / 2 ^ 96 ≤
            2 * K * a.R + 2 * A * b.R := by
          have heq : (2 * (a.R : ℝ) * B.hiNat b + 2 * b.R * B.loNat a) / 2 ^ 96 =
              2 * a.R * ((B.hiNat b : ℝ) / 2 ^ 96) + 2 * b.R * ((B.loNat a : ℝ) / 2 ^ 96) := by ring
          rw [heq]; nlinarith only [hhiB_le, hloA_le, Nat.cast_nonneg (α := ℝ) a.R, Nat.cast_nonneg
            (α := ℝ) b.R]
        linarith
      have hfin := div_le_div_of_nonneg_right (hrad_real.trans hmid_step) hS.le
      have heq_rhs : (K * (a.R : ℝ) + A * b.R + 3 / 2) / 2 ^ 96 =
          A * b.rad + K * a.rad + (3 / 2) / 2 ^ 96 := by unfold B.rad; ring
      rw [heq_rhs] at hfin
      linarith [show (3 / 2 : ℝ) / 2 ^ 96 ≤ 4 / 2 ^ 96 by norm_num]
    · rw [bsel_true, mk_rad_zero]
      have hA0 : 0 ≤ A := le_trans (by positivity) hA
      have hK0 : 0 ≤ K := le_trans (by positivity) hK
      positivity

theorem B_sq_ok_rad {a : B} {K : ℝ} (hK : |a.mid| + a.rad ≤ K) :
    (B.sq a).ok = a.ok ∧ (B.sq a).rad ≤ 2 * K * a.rad + 2 / 2 ^ 96 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have ha_rad_nn : 0 ≤ a.rad := B_rad_nonneg a
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  refine ⟨sqR_ok a a.ok, ?_⟩
  unfold B.sq B.sqR; dsimp only []
  generalize hloAbs_def : Nat.sub (B.am a) a.R = loAbs
  generalize hhiAbs_def : Nat.add (B.am a) a.R = hiAbs
  cases Nat.beq hiAbs 0
  · rw [bsel_false]; unfold B.fromNonnegBounds B.rad; dsimp only []
    generalize hlo_def : Nat.shiftRight (Nat.mul loAbs loAbs) 96 = lo
    generalize hhi_def : Nat.add (Nat.shiftRight (Nat.mul hiAbs hiAbs) 96) 1 = hi
    generalize hmid_def : Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1 = mid
    have hlo_le_hi : lo ≤ hi := by
      have h1 : loAbs ≤ hiAbs := by rw [← hloAbs_def, ← hhiAbs_def]; exact sub_le_add_nat _ _
      rw [← hlo_def, ← hhi_def]; simp only [nat_shr_eq, Nat.mul_eq, Nat.add_eq]
      exact le_trans (Nat.div_le_div_right (Nat.mul_le_mul h1 h1)) (Nat.le_succ _)
    have hrad_nat : B.natMax (Nat.sub mid lo) (Nat.sub hi mid) ≤ (hi - lo + 1) / 2 :=
      natMax_mid_le (by rw [← hmid_def, nat_shr_eq]; simp only [Nat.add_eq, pow_one])
    clear hmid_def
    have hrad_real : ((B.natMax (Nat.sub mid lo) (Nat.sub hi mid) : ℕ) : ℝ) ≤
        ((hi : ℝ) - lo + 1) / 2 := by
      have hc := (Nat.cast_le (α := ℝ)).mpr ((Nat.mul_le_mul_right 2 hrad_nat).trans
        (Nat.div_mul_le_self _ 2))
      push_cast at hc
      rw [Nat.cast_sub hlo_le_hi] at hc
      linarith
    have hlo_lb : ((loAbs : ℝ) * loAbs) / 2 ^ 96 - 1 ≤ lo := by
      rw [← hlo_def]; simp only [Nat.mul_eq]
      have hs := (shr_bounds_nat (Nat.mul loAbs loAbs) 96).2
      simp only [Nat.mul_eq, Nat.cast_mul] at hs
      rw [div_sub_one hS.ne', div_le_iff₀ hS]
      linarith
    have hhi_ub : (hi : ℝ) ≤ ((hiAbs : ℝ) * hiAbs) / 2 ^ 96 + 1 := by
      rw [← hhi_def]; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_one]
      have hs := (shr_bounds_nat (Nat.mul hiAbs hiAbs) 96).1
      simp only [Nat.mul_eq, Nat.cast_mul] at hs
      have h1 : ((Nat.shiftRight (hiAbs * hiAbs) 96 : ℕ) : ℝ) ≤ ((hiAbs : ℝ) * hiAbs) / 2 ^ 96 :=
        (le_div_iff₀ hS).mpr hs
      linarith
    clear hlo_def hhi_def
    have hsq_diff : (hiAbs : ℝ) * hiAbs - (loAbs : ℝ) * loAbs ≤ 4 * a.R * hiAbs := by
      rcases le_total (B.am a) a.R with hle | hle
      · have h0 : loAbs = 0 := by rw [← hloAbs_def]; exact Nat.sub_eq_zero_of_le hle
        have hhi_le : (hiAbs : ℝ) ≤ 2 * a.R := by
          rw [← hhiAbs_def]; simp only [Nat.add_eq, Nat.cast_add]
          have : (B.am a : ℝ) ≤ a.R := (Nat.cast_le (α := ℝ)).mpr hle
          linarith
        rw [h0, Nat.cast_zero, zero_mul, sub_zero]; nlinarith only [hhi_le, Nat.cast_nonneg (α :=
          ℝ) hiAbs]
      · have hlo_cast : (loAbs : ℝ) = (B.am a : ℝ) - a.R := by
          rw [← hloAbs_def]; simp only [Nat.sub_eq, Nat.cast_sub hle]
        have hhi_cast : (hiAbs : ℝ) = (B.am a : ℝ) + a.R := by
          rw [← hhiAbs_def]; simp only [Nat.add_eq, Nat.cast_add]
        rw [hlo_cast, hhi_cast]; nlinarith only [Nat.cast_nonneg (α := ℝ) a.R]
    have hhi_K : (hiAbs : ℝ) / 2 ^ 96 ≤ K := by
      have : (hiAbs : ℝ) / 2 ^ 96 = |a.mid| + a.rad := by
        rw [← hhiAbs_def]; simp only [Nat.add_eq, Nat.cast_add, add_div, am_eq_abs_mid]; rfl
      linarith
    clear hloAbs_def hhiAbs_def
    have hstep : ((hi : ℝ) - lo + 1) / 2 ≤ 2 * K * a.R + 3 / 2 := by
      have h1 : (hi : ℝ) - lo ≤ ((hiAbs : ℝ) * hiAbs - (loAbs : ℝ) * loAbs) / 2 ^ 96 + 2 := by
        linarith
      have h2 : ((hiAbs : ℝ) * hiAbs - (loAbs : ℝ) * loAbs) / 2 ^ 96 ≤ 4 * K * a.R := by
        calc ((hiAbs : ℝ) * hiAbs - (loAbs : ℝ) * loAbs) / 2 ^ 96
            ≤ (4 * (a.R : ℝ) * hiAbs) / 2 ^ 96 := div_le_div_of_nonneg_right hsq_diff hS.le
          _ = 4 * a.R * ((hiAbs : ℝ) / 2 ^ 96) := by ring
          _ ≤ 4 * K * a.R := by nlinarith only [hhi_K, Nat.cast_nonneg (α := ℝ) a.R]
      linarith
    have hfin := div_le_div_of_nonneg_right (hrad_real.trans hstep) hS.le
    have heq_rhs : (2 * K * (a.R : ℝ) + 3 / 2) / 2 ^ 96 =
        2 * K * a.rad + (3 / 2) / 2 ^ 96 := by unfold B.rad; ring
    rw [heq_rhs] at hfin
    linarith [show (3 / 2 : ℝ) / 2 ^ 96 ≤ 2 / 2 ^ 96 by norm_num]
  · rw [bsel_true, mk_rad_zero]
    positivity

theorem B_hull_rad_zero_ok_rad {a b : B}
    (haR : a.R = 0) (hbR : b.R = 0) (hle : a.M ≤ b.M) :
    (B.hull a b).ok = band a.ok b.ok ∧
    (B.hull a b).rad ≤ (b.mid - a.mid) / 2 + 3 / 2 ^ 96 ∧
    a.mid - 3 / 2 ^ 96 ≤ (B.hull a b).lbOf ∧
    (B.hull a b).ubOf ≤ b.mid + 3 / 2 ^ 96 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hmin : B.natMin (Nat.add a.M b.R) (Nat.add b.M a.R) = a.M := by
    rw [haR, hbR]; simp only [Nat.add_eq, Nat.add_zero]
    unfold B.natMin
    cases hb : Nat.blt a.M b.M
    · rw [bsel_false]
      have : b.M ≤ a.M := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
      omega
    · rfl
  have hmax : B.natMax (Nat.add a.M a.R) (Nat.add b.M b.R) = b.M := by
    rw [haR, hbR]; simp only [Nat.add_eq, Nat.add_zero]
    unfold B.natMax
    cases hb : Nat.blt a.M b.M
    · rw [bsel_false]
      have : b.M ≤ a.M := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
      omega
    · rfl
  have hsh : Nat.add a.R b.R = 0 := by rw [haR, hbR]
  refine ⟨rfl, ?_⟩
  unfold B.hull B.hullR
  rw [hmin, hmax, hsh]
  unfold B.fromShifted B.lbOf B.ubOf B.mid B.rad
  simp only [Nat.add_eq, Nat.sub_eq, Nat.add_zero, Nat.sub_zero, Nat.zero_sub,
    Nat.sub_eq_zero_of_le hle, nat_shr_eq, pow_one]
  have hm1 := Nat.div_mul_le_self (a.M + b.M) 2
  have hm2 := Nat.lt_div_mul_add (a := a.M + b.M) (b := 2) (by omega)
  have hr1 := Nat.div_mul_le_self (b.M - a.M) 2
  have hr2 := Nat.lt_div_mul_add (a := b.M - a.M) (b := 2) (by omega)
  set mQ := (a.M + b.M) / 2
  set rQ := (b.M - a.M) / 2
  have hm1R : (mQ : ℝ) * 2 ≤ (a.M : ℝ) + b.M := by exact_mod_cast hm1
  have hm2R : (a.M : ℝ) + b.M ≤ (mQ : ℝ) * 2 + 1 := by
    have : (a.M + b.M : ℕ) ≤ mQ * 2 + 1 := by omega
    exact_mod_cast this
  have hr1R : (rQ : ℝ) * 2 ≤ (b.M : ℝ) - a.M := by
    rw [← Nat.cast_sub hle]; exact_mod_cast hr1
  have hr2R : (b.M : ℝ) - a.M ≤ (rQ : ℝ) * 2 + 1 := by
    have : b.M - a.M ≤ rQ * 2 + 1 := by omega
    rw [← Nat.cast_sub hle]; exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_ofNat]
    have : ((rQ : ℝ) + 2) / 2 ^ 96 ≤ (((b.M : ℝ) - a.M) / 2 + 2) / 2 ^ 96 :=
      div_le_div_of_nonneg_right (by linarith) hS.le
    linarith [show (((b.M : ℝ) - a.M) / 2 + 2) / 2 ^ 96 =
      (((b.M : ℝ) - 2 ^ 192) / 2 ^ 96 - ((a.M : ℝ) - 2 ^ 192) / 2 ^ 96) / 2 + 2 / 2 ^ 96 by ring,
      show (2 : ℝ) / 2 ^ 96 ≤ 3 / 2 ^ 96 by norm_num]
  · rw [Nat.cast_add, Nat.cast_ofNat]
    have hnum : (a.M : ℝ) - 2 ^ 192 - 3 ≤ ((mQ : ℝ) - 2 ^ 192) - ((rQ : ℝ) + 2) := by linarith
    have := div_le_div_of_nonneg_right hnum hS.le
    linarith [show ((a.M : ℝ) - 2 ^ 192 - 3) / 2 ^ 96 =
      ((a.M : ℝ) - 2 ^ 192) / 2 ^ 96 - 3 / 2 ^ 96 by ring,
      show (((mQ : ℝ) - 2 ^ 192) - ((rQ : ℝ) + 2)) / 2 ^ 96 =
        ((mQ : ℝ) - 2 ^ 192) / 2 ^ 96 - ((rQ : ℝ) + 2) / 2 ^ 96 by ring]
  · rw [Nat.cast_add, Nat.cast_ofNat]
    have hnum : ((mQ : ℝ) - 2 ^ 192) + ((rQ : ℝ) + 2) ≤ (b.M : ℝ) - 2 ^ 192 + 3 := by linarith
    have := div_le_div_of_nonneg_right hnum hS.le
    linarith [show ((b.M : ℝ) - 2 ^ 192 + 3) / 2 ^ 96 =
      ((b.M : ℝ) - 2 ^ 192) / 2 ^ 96 + 3 / 2 ^ 96 by ring,
      show (((mQ : ℝ) - 2 ^ 192) + ((rQ : ℝ) + 2)) / 2 ^ 96 =
        ((mQ : ℝ) - 2 ^ 192) / 2 ^ 96 + ((rQ : ℝ) + 2) / 2 ^ 96 by ring]

/-! ### Bounds on `|expTail|`, `|erfTail|`, `expNeg32`, and `erfInt32` -/

private theorem erf_rat_bound_all (m1 : ℕ) (hm : 1 ≤ m1) :
    (2 * m1 - 1) * 3 ≤ 1 * ((2 * m1 + 1) * m1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m1 = j + 1 := ⟨m1 - 1, by omega⟩
  have hsub : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  rw [hsub]
  rcases j with _ | j
  · norm_num
  · nlinarith

private theorem erf_rat_bound_ge3 (m1 : ℕ) (hm : 3 ≤ m1) :
    (2 * m1 - 1) * 21 ≤ 5 * ((2 * m1 + 1) * m1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m1 = j + 3 := ⟨m1 - 3, by omega⟩
  have hsub : 2 * (j + 3) - 1 = 2 * j + 5 := by omega
  rw [hsub]; nlinarith

theorem abs_expTail_le {u : ℝ} (hu0 : 0 ≤ u) (hu4 : u ≤ 4) :
    ∀ k m : ℕ, |expTail u k m| ≤ 80 := by
  have hge4 : ∀ m k : ℕ, 4 ≤ k → |expTail u k m| ≤ 5 := by
    intro m
    induction m with
    | zero => intro k _; rw [expTail_zero_right]; norm_num
    | succ m ih =>
      intro k hk
      rw [← expTail_step]
      have hk1 : (5 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
      have hinv : ((k : ℝ) + 1)⁻¹ ≤ 1 / 5 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hk1
      have hprod : |u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m| ≤ 4 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg (by positivity)]
        have h1 : u * ((k : ℝ) + 1)⁻¹ ≤ 4 * (1 / 5) :=
          mul_le_mul hu4 hinv (by positivity) (by norm_num)
        have h2 := ih (k + 1) (by omega)
        nlinarith [abs_nonneg (expTail u (k + 1) m)]
      linarith [abs_one_sub_le (u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m)]
  have hk3 : ∀ m : ℕ, |expTail u 3 m| ≤ 6 := by
    intro m; cases m with
    | zero => rw [expTail_zero_right]; norm_num
    | succ m =>
      rw [← expTail_step]; have h2 := hge4 m 4 (by omega)
      have htri := abs_one_sub_le (u * ((3 : ℕ) + 1 : ℝ)⁻¹ * expTail u 4 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hu0] at htri
      have hc : |(((3 : ℕ) : ℝ) + 1)⁻¹| = 1 / 4 := by norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (expTail u 4 m)]
  have hk2 : ∀ m : ℕ, |expTail u 2 m| ≤ 9 := by
    intro m; cases m with
    | zero => rw [expTail_zero_right]; norm_num
    | succ m =>
      rw [← expTail_step]; have h2 := hk3 m
      have htri := abs_one_sub_le (u * ((2 : ℕ) + 1 : ℝ)⁻¹ * expTail u 3 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hu0] at htri
      have hc : |(((2 : ℕ) : ℝ) + 1)⁻¹| = 1 / 3 := by norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (expTail u 3 m)]
  have hk1 : ∀ m : ℕ, |expTail u 1 m| ≤ 19 := by
    intro m; cases m with
    | zero => rw [expTail_zero_right]; norm_num
    | succ m =>
      rw [← expTail_step]; have h2 := hk2 m
      have htri := abs_one_sub_le (u * ((1 : ℕ) + 1 : ℝ)⁻¹ * expTail u 2 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hu0] at htri
      have hc : |(((1 : ℕ) : ℝ) + 1)⁻¹| = 1 / 2 := by norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (expTail u 2 m)]
  have hk0 : ∀ m : ℕ, |expTail u 0 m| ≤ 77 := by
    intro m; cases m with
    | zero => rw [expTail_zero_right]; norm_num
    | succ m =>
      rw [← expTail_step]; have h2 := hk1 m
      have htri := abs_one_sub_le (u * ((0 : ℕ) + 1 : ℝ)⁻¹ * expTail u 1 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hu0] at htri
      have hc : |(((0 : ℕ) : ℝ) + 1)⁻¹| = 1 := by norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (expTail u 1 m)]
  intro k m
  by_cases h4 : 4 ≤ k
  · exact (hge4 m k h4).trans (by norm_num)
  · interval_cases k
    · exact (hk0 m).trans (by norm_num)
    · exact (hk1 m).trans (by norm_num)
    · exact (hk2 m).trans (by norm_num)
    · exact (hk3 m).trans (by norm_num)

theorem abs_erfTail_le {w : ℝ} (hw0 : 0 ≤ w) (hw4 : w ≤ 4) :
    ∀ k m : ℕ, |erfTail w k m| ≤ 40 := by
  have hge2 : ∀ m k : ℕ, 2 ≤ k → |erfTail w k m| ≤ 21 := by
    intro m
    induction m with
    | zero => intro k _; rw [erfTail_zero_right]; norm_num
    | succ m ih =>
      intro k hk
      rw [← erfTail_step]
      set m1 := k + 1
      have hrat : ((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ) ≤ 5 / 21 := by
        have hpos : (0 : ℝ) < (((2 * m1 + 1) * m1 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ hpos (by norm_num)]
        exact_mod_cast erf_rat_bound_ge3 m1 (by omega)
      have hrat_nn : 0 ≤ ((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ) := by positivity
      have h2 := ih (k + 1) (by omega)
      have hprod : |w * (((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ)) * erfTail w (k +
        1) m| ≤ 20 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hrat_nn]
        have h1 : w * (((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ)) ≤ 4 * (5 / 21) :=
          mul_le_mul hw4 hrat hrat_nn (by norm_num)
        nlinarith [abs_nonneg (erfTail w (k + 1) m)]
      linarith [abs_one_sub_le (w * (((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ)) *
        erfTail w (k + 1) m)]
  have hk1 : ∀ m : ℕ, |erfTail w 1 m| ≤ 27 := by
    intro m; cases m with
    | zero => rw [erfTail_zero_right]; norm_num
    | succ m =>
      rw [← erfTail_step]
      have h2 := hge2 m 2 (by omega)
      have htri := abs_one_sub_le
        (w * (((2 * (1 + 1) - 1 : ℕ) : ℝ) / (((2 * (1 + 1) + 1) * (1 + 1) : ℕ) : ℝ)) * erfTail w 2
          m)
      rw [abs_mul, abs_mul, abs_of_nonneg hw0] at htri
      have hc : |(((2 * (1 + 1) - 1 : ℕ) : ℝ) / (((2 * (1 + 1) + 1) * (1 + 1) : ℕ) : ℝ))| = 3 / 10
        := by
        norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (erfTail w 2 m)]
  have hk0 : ∀ m : ℕ, |erfTail w 0 m| ≤ 37 := by
    intro m; cases m with
    | zero => rw [erfTail_zero_right]; norm_num
    | succ m =>
      rw [← erfTail_step]
      have h2 := hk1 m
      have htri := abs_one_sub_le
        (w * (((2 * (0 + 1) - 1 : ℕ) : ℝ) / (((2 * (0 + 1) + 1) * (0 + 1) : ℕ) : ℝ)) * erfTail w 1
          m)
      rw [abs_mul, abs_mul, abs_of_nonneg hw0] at htri
      have hc : |(((2 * (0 + 1) - 1 : ℕ) : ℝ) / (((2 * (0 + 1) + 1) * (0 + 1) : ℕ) : ℝ))| = 1 / 3
        := by
        norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (erfTail w 1 m)]
  intro k m
  by_cases h2 : 2 ≤ k
  · exact (hge2 m k h2).trans (by norm_num)
  · interval_cases k
    · exact (hk0 m).trans (by norm_num)
    · exact (hk1 m).trans (by norm_num)

private theorem invIntB_ok_rad {k : ℕ} (hk : k < 31) :
    (invIntB k).ok = true ∧ (invIntB k).R = 3 := by
  interval_cases k <;> exact ⟨rfl, rfl⟩

private theorem erfRatioB_ok_rad {k : ℕ} (hk : k < 31) :
    (erfRatioB k).ok = true ∧ (erfRatioB k).R = 1 := by
  interval_cases k <;> exact ⟨rfl, rfl⟩

theorem expNeg32_ok_rad {uB : B} {u : ℝ}
    (hok : uB.ok = true) (hu : Bmem uB u)
    (hlb : 0 ≤ uB.lbOf) (hub : uB.ubOf ≤ 4) (hrad : uB.rad ≤ 1 / 2 ^ 30) :
    (expNeg32 uB).ok = true ∧
    (expNeg32 uB).rad ≤ 2 ^ 46 / 2 ^ 96 + 2 ^ 24 * uB.rad + 2 ^ 30 / 2 ^ 96 := by
  have hu_in := (Bin_iff_Icc uB u).mp (hu hok)
  have hu0 : 0 ≤ u := hlb.trans hu_in.1
  have hu4 : u ≤ 4 := hu_in.2.trans hub
  have huB_rad_nn : 0 ≤ uB.rad := by unfold B.rad; positivity
  have huB_abs : |uB.mid| + uB.rad ≤ 5 := by
    have hlb' := hlb; have hub' := hub
    unfold B.lbOf at hlb'; unfold B.ubOf at hub'
    rw [abs_of_nonneg (by linarith)]; linarith
  let eps : ℝ := 5 * uB.rad + 20 / 2 ^ 96
  have heps_nn : 0 ≤ eps := by dsimp only [eps]; positivity
  have heps_le : eps ≤ 1 / 2 ^ 26 := by dsimp only [eps]; norm_num at hrad ⊢; linarith
  have hstep : ∀ (k m : ℕ) (accB : B), k + m = 31 →
      accB.ok = true → Bmem accB (expTail u k m) →
      accB.rad ≤ (5 : ℝ) ^ (4 - min k 4) * (m : ℝ) * (100 * eps) →
      (expNegHorner uB k accB).ok = true ∧
      (expNegHorner uB k accB).rad ≤ 625 * 31 * (100 * eps) := by
    intro k
    induction k with
    | zero =>
      intro m accB hkm ha_ok _ ha_rad
      rw [expNegHorner_zero]
      have hm : m = 31 := by omega
      subst hm
      have hc : (5 : ℝ) ^ (4 - min 0 4) = 625 := by norm_num
      rw [hc, Nat.cast_ofNat] at ha_rad
      exact ⟨ha_ok, ha_rad⟩
    | succ k ih =>
      intro m accB hkm ha_ok hacc ha_rad
      have hk31 : k < 31 := by omega
      have hm31 : (m : ℝ) ≤ 31 := by exact_mod_cast (by omega : m ≤ 31)
      have ha_rad1 : accB.rad ≤ 1 := by
        have hpow : (5 : ℝ) ^ (4 - min (k + 1) 4) ≤ 625 := by
          have : 4 - min (k + 1) 4 ≤ 4 := by omega
          exact (pow_le_pow_right₀ (by norm_num) this).trans_eq (by norm_num)
        have h1 : accB.rad ≤ 625 * 31 * (100 * eps) := by
          calc accB.rad ≤ (5 : ℝ) ^ (4 - min (k + 1) 4) * (m : ℝ) * (100 * eps) := ha_rad
            _ ≤ 625 * 31 * (100 * eps) := by
              nlinarith [mul_le_mul hpow hm31 (Nat.cast_nonneg (α := ℝ) m) (by norm_num)]
        norm_num at heps_le ⊢; linarith
      rw [expNegHorner_succ]
      obtain ⟨hi_ok, hi_R⟩ := invIntB_ok_rad hk31
      have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hinv_mem : Bmem (invIntB k) (((k : ℝ) + 1)⁻¹) := by
        rw [invIntB_eq]
        have hcast : ((Int.ofNat (k + 1) : Int) : ℝ) = (k : ℝ) + 1 := by
          change ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1; push_cast; ring
        rw [← hcast]; exact Bmem_inv (Bmem_ofInt (Int.ofNat (k + 1)))
      have hinv_in : |((k : ℝ) + 1)⁻¹ - (invIntB k).mid| ≤ 3 / 2 ^ 96 := by
        have := hinv_mem hi_ok; unfold Bin B.rad at this; rwa [hi_R, Nat.cast_ofNat] at this
      have hinv_abs : |(invIntB k).mid| + (invIntB k).rad ≤ 2 := by
        have h1 : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by positivity
        have h2 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1_ge1
        have hr : (invIntB k).rad = 3 / 2 ^ 96 := by unfold B.rad; rw [hi_R, Nat.cast_ofNat]
        have htri := abs_le_abs_sub_add (invIntB k).mid (((k : ℝ) + 1)⁻¹)
        rw [abs_of_nonneg h1] at htri
        have h396 : (3 : ℝ) / 2 ^ 96 ≤ 1 / 4 := by norm_num
        linarith
      obtain ⟨hp1_ok, hp1_rad⟩ := B_mul_ok_rad huB_abs hinv_abs (by norm_num) (by norm_num)
      rw [hok, hi_ok] at hp1_ok; simp only [band] at hp1_ok
      have hp1_mem : Bmem (B.mul uB (invIntB k)) (u * ((k : ℝ) + 1)⁻¹) := Bmem_mul hu hinv_mem
      have hp1_rad_eps : (B.mul uB (invIntB k)).rad ≤ eps := by
        have hr : (invIntB k).rad = 3 / 2 ^ 96 := by unfold B.rad; rw [hi_R, Nat.cast_ofNat]
        dsimp only [eps]; rw [hr] at hp1_rad; linarith
      let A : ℝ := if 4 ≤ k then 1 else 5
      have hA_bound : |(B.mul uB (invIntB k)).mid| + (B.mul uB (invIntB k)).rad ≤ A := by
        have hin := hp1_mem hp1_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add (B.mul uB (invIntB k)).mid (u * ((k : ℝ) + 1)⁻¹)
        rw [abs_of_nonneg (mul_nonneg hu0 (by positivity))] at htri
        have heps_10 : eps ≤ 1 / 20 := le_trans heps_le (by norm_num)
        dsimp only [A]; split_ifs with hk4
        · have hk5 : (5 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk4
          have hinv5 : ((k : ℝ) + 1)⁻¹ ≤ 1 / 5 := by
            rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hk5
          have hu_inv : u * ((k : ℝ) + 1)⁻¹ ≤ 4 / 5 := by
            have := mul_le_mul hu4 hinv5 (by positivity) (by norm_num); linarith
          linarith
        · have hinv1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1_ge1
          have hu_inv : u * ((k : ℝ) + 1)⁻¹ ≤ 4 := by
            have := mul_le_mul hu4 hinv1 (by positivity) (by norm_num); linarith
          linarith
      have hacc_val := abs_expTail_le hu0 hu4 (k + 1) m
      have hacc_abs : |accB.mid| + accB.rad ≤ 82 := by
        have hin := hacc ha_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add accB.mid (expTail u (k + 1) m)
        linarith
      obtain ⟨hp2_ok, hp2_rad⟩ := B_mul_ok_rad hA_bound hacc_abs
        (by dsimp only [A]; split_ifs <;> norm_num) (by norm_num)
      rw [hp1_ok, ha_ok] at hp2_ok; simp only [band] at hp2_ok
      have hp2_mem : Bmem (B.mul (B.mul uB (invIntB k)) accB)
          (u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m) := Bmem_mul hp1_mem hacc
      have hp2_rad_le : (B.mul (B.mul uB (invIntB k)) accB).rad ≤ A * accB.rad + 100 * eps := by
        have h4eps : (4 : ℝ) / 2 ^ 96 ≤ 8 * eps := by dsimp only [eps]; linarith [huB_rad_nn]
        linarith [mul_le_mul_of_nonneg_left hp1_rad_eps (by norm_num : (0 : ℝ) ≤ 82)]
      have hp2_mid_le : |(B.mul (B.mul uB (invIntB k)) accB).mid| ≤ 400 := by
        have hin := hp2_mem hp2_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add (B.mul (B.mul uB (invIntB k)) accB).mid
          (u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m)
        have hval : |u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m| ≤ 320 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg (by positivity)]
          have hinv1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1_ge1
          have h1 : u * ((k : ℝ) + 1)⁻¹ ≤ 4 := by
            have := mul_le_mul hu4 hinv1 (by positivity) (by norm_num); linarith
          nlinarith [abs_nonneg (expTail u (k + 1) m)]
        have hA5 : A ≤ 5 := by dsimp only [A]; split_ifs <;> norm_num
        have heps_small : 100 * eps ≤ 1 := by
          have : eps ≤ 1 / 100 := le_trans heps_le (by norm_num)
          linarith
        nlinarith [show 0 ≤ accB.rad by unfold B.rad; positivity]
      have h1_mid : B.one.mid = 1 ∧ B.one.rad = 0 := by
        unfold B.one B.mid B.rad B.cO B.cS; constructor <;> norm_num
      obtain ⟨hsub_ok, hsub_rad⟩ := B_sub_ok_rad (a := B.one)
        (by linarith)
        (by rw [h1_mid.1]; linarith [abs_one_sub_le (B.mul (B.mul uB (invIntB k)) accB).mid])
      rw [B.one_exact.1, hp2_ok] at hsub_ok; simp only [band] at hsub_ok
      rw [h1_mid.2, zero_add] at hsub_rad
      have hsub_mem : Bmem (B.sub B.one (B.mul (B.mul uB (invIntB k)) accB)) (expTail u k (m + 1))
        := by
        rw [← expTail_step]; exact Bmem_sub Bmem_one hp2_mem
      have hsub_inv : (B.sub B.one (B.mul (B.mul uB (invIntB k)) accB)).rad ≤
          (5 : ℝ) ^ (4 - min k 4) * ((m + 1 : ℕ) : ℝ) * (100 * eps) := by
        rw [hsub_rad, Nat.cast_add, Nat.cast_one]
        by_cases hk4 : 4 ≤ k
        · have hm1 : 4 - min (k + 1) 4 = 0 := by omega
          have hm2 : 4 - min k 4 = 0 := by omega
          have hA1 : A = 1 := ite_eq_left hk4
          rw [hm1, pow_zero, one_mul] at ha_rad
          rw [hm2, pow_zero, one_mul]
          rw [hA1, one_mul] at hp2_rad_le
          linarith
        · have hA5 : A = 5 := ite_eq_right hk4
          rw [hA5] at hp2_rad_le
          interval_cases k
          · have c1 : (5 : ℝ) ^ (4 - min (0 + 1) 4) = 125 := by norm_num
            have c2 : (5 : ℝ) ^ (4 - min 0 4) = 625 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
          · have c1 : (5 : ℝ) ^ (4 - min (1 + 1) 4) = 25 := by norm_num
            have c2 : (5 : ℝ) ^ (4 - min 1 4) = 125 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
          · have c1 : (5 : ℝ) ^ (4 - min (2 + 1) 4) = 5 := by norm_num
            have c2 : (5 : ℝ) ^ (4 - min 2 4) = 25 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
          · have c1 : (5 : ℝ) ^ (4 - min (3 + 1) 4) = 1 := by norm_num
            have c2 : (5 : ℝ) ^ (4 - min 3 4) = 5 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
      exact ih (m + 1) _ (by omega) hsub_ok hsub_mem hsub_inv
  have h1_rad : B.one.rad = 0 := by unfold B.one B.rad; simp
  have h1_mem : Bmem B.one (expTail u 31 0) := by rw [expTail_zero_right]; exact Bmem_one
  obtain ⟨hp_ok, hp_rad⟩ := hstep 31 0 B.one rfl B.one_exact.1 h1_mem (by rw [h1_rad]; simp)
  have hnn_ok : B.nonneg uB = true := nonneg_of_zero_le hok hlb
  have hle4_ok : B.le uB B.four = true :=
    le_true_of_ubOf_le_lbOf hok B.four_exact.1 (hub.trans_eq B.four_exact.2.1.symm)
  unfold expNeg32; dsimp only []
  refine ⟨by rw [hnn_ok, hle4_ok, hp_ok]; rfl, ?_⟩
  unfold B.rad at hp_rad ⊢
  simp only [Nat.add_eq, Nat.cast_add]
  have hsh : ((Nat.shiftLeft 1 46 : ℕ) : ℝ) = 2 ^ 46 := by rw [nat_shl_eq]; norm_num
  rw [hsh, add_div]
  dsimp only [eps] at hp_rad
  unfold B.rad at hp_rad
  have h24 : (625 : ℝ) * 31 * (100 * (5 * ((uB.R : ℝ) / 2 ^ 96) + 20 / 2 ^ 96)) ≤
      2 ^ 24 * ((uB.R : ℝ) / 2 ^ 96) + 2 ^ 30 / 2 ^ 96 := by
    have hc1 : (625 : ℝ) * 31 * 500 ≤ 2 ^ 24 := by norm_num
    have hc2 : (625 : ℝ) * 31 * 2000 ≤ 2 ^ 30 := by norm_num
    have hR_nn : 0 ≤ (uB.R : ℝ) / 2 ^ 96 := by positivity
    nlinarith
  linarith

theorem erfInt32_ok_rad {eB : B}
    (hok : eB.ok = true) (hR : eB.R = 0)
    (he_lo : 1 / 4 ≤ eB.mid) (he_hi : eB.mid ≤ 195 / 100) :
    (erfInt32 eB).ok = true ∧ (erfInt32 eB).rad ≤ 3 / 2 ^ 51 := by
  have he_rad : eB.rad = 0 := by unfold B.rad; rw [hR]; simp
  have he_mem : Bmem eB eB.mid := Bmem_mid_of_rad_zero
  have hneq0 : B.exactEq eB B.zero = false := by
    cases heq : B.exactEq eB B.zero
    · rfl
    · exfalso; have := B.exactEq_sound heq he_mem Bmem_zero; linarith
  have hnn_ok : B.nonneg eB = true :=
    nonneg_of_zero_le hok (by unfold B.lbOf; rw [he_rad]; linarith)
  have hle2_ok : B.le eB B.two = true :=
    le_true_of_ubOf_le_lbOf hok B.two_exact.1
      (by unfold B.ubOf; rw [B.two_exact.2.1, he_rad]; linarith)
  obtain ⟨hw_ok, hw_rad⟩ := B_sq_ok_rad (a := eB) (K := 2)
    (by rw [he_rad, abs_of_nonneg (by linarith)]; linarith)
  rw [hok] at hw_ok; rw [he_rad, mul_zero, zero_add] at hw_rad
  generalize hwB_def : B.sq eB = wB at hw_ok hw_rad
  generalize hw_def : eB.mid ^ 2 = w
  have hw0 : 0 ≤ w := by rw [← hw_def]; exact sq_nonneg _
  have hw4 : w ≤ 4 := by rw [← hw_def]; nlinarith
  have hw_mem : Bmem wB w := by rw [← hwB_def, ← hw_def]; exact Bmem_sq he_mem
  clear hw_def
  have hw_abs : |wB.mid| + wB.rad ≤ 5 := by
    have hin := hw_mem hw_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add wB.mid w
    rw [abs_of_nonneg hw0] at htri
    have h296 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 4 := by norm_num
    linarith
  generalize heps_def : ((20 : ℝ) / 2 ^ 96) = eps
  have heps_val : eps = 20 / 2 ^ 96 := heps_def.symm
  clear heps_def
  have heps_nn : 0 ≤ eps := by rw [heps_val]; positivity
  have hstep : ∀ (k m : ℕ) (accB : B), k + m = 31 →
      accB.ok = true → Bmem accB (erfTail w k m) →
      accB.rad ≤ (2 : ℝ) ^ (2 - min k 2) * (m : ℝ) * (60 * eps) →
      (erfIntHorner wB k accB).ok = true ∧
      (erfIntHorner wB k accB).rad ≤ 4 * 31 * (60 * eps) := by
    intro k
    induction k with
    | zero =>
      intro m accB hkm ha_ok _ ha_rad
      rw [erfIntHorner_zero]
      have hm : m = 31 := by omega
      subst hm
      have hc : (2 : ℝ) ^ (2 - min 0 2) = 4 := by norm_num
      rw [hc, Nat.cast_ofNat] at ha_rad
      exact ⟨ha_ok, ha_rad⟩
    | succ k ih =>
      intro m accB hkm ha_ok hacc ha_rad
      have hk31 : k < 31 := by omega
      have hm31 : (m : ℝ) ≤ 31 := by exact_mod_cast (by omega : m ≤ 31)
      have ha_rad1 : accB.rad ≤ 1 := by
        have hpow : (2 : ℝ) ^ (2 - min (k + 1) 2) ≤ 4 := by
          have : 2 - min (k + 1) 2 ≤ 2 := by omega
          exact (pow_le_pow_right₀ (by norm_num) this).trans_eq (by norm_num)
        have h1 : accB.rad ≤ 4 * 31 * (60 * eps) := by
          calc accB.rad ≤ (2 : ℝ) ^ (2 - min (k + 1) 2) * (m : ℝ) * (60 * eps) := ha_rad
            _ ≤ 4 * 31 * (60 * eps) := by
              nlinarith [mul_le_mul hpow hm31 (Nat.cast_nonneg (α := ℝ) m) (by norm_num)]
        have he1 : 4 * 31 * (60 * eps) ≤ 1 := by rw [heps_val]; norm_num
        exact h1.trans he1
      rw [erfIntHorner_succ]
      obtain ⟨hr_ok, hr_R⟩ := erfRatioB_ok_rad hk31
      generalize hrat_def :
        ((2 * (k + 1) - 1 : ℕ) : ℝ) / (((2 * (k + 1) + 1) * (k + 1) : ℕ) : ℝ) = rat
      have hrat_mem : Bmem (erfRatioB k) rat := by
        rw [← hrat_def, erfRatioB_eq]
        simpa [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] using
          Bmem_ofRat (Int.ofNat (2 * (k + 1) - 1)) ((2 * (k + 1) + 1) * (k + 1))
      have hrat_nn : 0 ≤ rat := by rw [← hrat_def]; positivity
      have hrat_le1 : rat ≤ 1 / 3 := by
        rw [← hrat_def, div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast erf_rat_bound_all (k + 1) (by omega)
      have hrat_in : |rat - (erfRatioB k).mid| ≤ 1 / 2 ^ 96 := by
        have := hrat_mem hr_ok; unfold Bin B.rad at this; rwa [hr_R, Nat.cast_one] at this
      have hrat_abs : |(erfRatioB k).mid| + (erfRatioB k).rad ≤ 1 := by
        have hr : (erfRatioB k).rad = 1 / 2 ^ 96 := by unfold B.rad; rw [hr_R]; simp
        have htri := abs_le_abs_sub_add (erfRatioB k).mid rat
        rw [abs_of_nonneg hrat_nn] at htri
        have h196 : (1 : ℝ) / 2 ^ 96 ≤ 1 / 4 := by norm_num
        linarith
      obtain ⟨hp1_ok, hp1_rad⟩ := B_mul_ok_rad hw_abs hrat_abs (by norm_num) (by norm_num)
      rw [hw_ok, hr_ok] at hp1_ok; simp only [band] at hp1_ok
      have hp1_mem : Bmem (B.mul wB (erfRatioB k)) (w * rat) := Bmem_mul hw_mem hrat_mem
      have hp1_rad_eps : (B.mul wB (erfRatioB k)).rad ≤ eps := by
        have hr : (erfRatioB k).rad = 1 / 2 ^ 96 := by unfold B.rad; rw [hr_R]; simp
        rw [heps_val]; rw [hr] at hp1_rad; linarith
      generalize hA_def : (if 2 ≤ k then (1 : ℝ) else 2) = A
      have hA_bound : |(B.mul wB (erfRatioB k)).mid| + (B.mul wB (erfRatioB k)).rad ≤ A := by
        have hin := hp1_mem hp1_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add (B.mul wB (erfRatioB k)).mid (w * rat)
        rw [abs_of_nonneg (mul_nonneg hw0 hrat_nn)] at htri
        have heps_small : eps ≤ 1 / 100 := by rw [heps_val]; norm_num
        rw [← hA_def]; split_ifs with hk2
        · have hrat2 : rat ≤ 5 / 21 := by
            rw [← hrat_def, div_le_div_iff₀ (by positivity) (by norm_num)]
            exact_mod_cast erf_rat_bound_ge3 (k + 1) (by omega)
          have hwr : w * rat ≤ 20 / 21 := by
            have := mul_le_mul hw4 hrat2 hrat_nn (by norm_num); linarith
          linarith
        · have hwr : w * rat ≤ 4 / 3 := by
            have := mul_le_mul hw4 hrat_le1 hrat_nn (by norm_num); linarith
          linarith
      have hacc_val := abs_erfTail_le hw0 hw4 (k + 1) m
      have hacc_abs : |accB.mid| + accB.rad ≤ 42 := by
        have hin := hacc ha_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add accB.mid (erfTail w (k + 1) m)
        linarith
      obtain ⟨hp2_ok, hp2_rad⟩ := B_mul_ok_rad hA_bound hacc_abs
        (by rw [← hA_def]; split_ifs <;> norm_num) (by norm_num)
      rw [hp1_ok, ha_ok] at hp2_ok; simp only [band] at hp2_ok
      have hp2_mem : Bmem (B.mul (B.mul wB (erfRatioB k)) accB)
          (w * rat * erfTail w (k + 1) m) := Bmem_mul hp1_mem hacc
      have hp2_rad_le : (B.mul (B.mul wB (erfRatioB k)) accB).rad ≤ A * accB.rad + 60 * eps := by
        have h4eps : (4 : ℝ) / 2 ^ 96 ≤ 18 * eps := by rw [heps_val]; norm_num
        linarith [mul_le_mul_of_nonneg_left hp1_rad_eps (by norm_num : (0 : ℝ) ≤ 42)]
      have hp2_mid_le : |(B.mul (B.mul wB (erfRatioB k)) accB).mid| ≤ 100 := by
        have hin := hp2_mem hp2_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add (B.mul (B.mul wB (erfRatioB k)) accB).mid
          (w * rat * erfTail w (k + 1) m)
        have hwr : w * rat ≤ 4 / 3 := by
          have := mul_le_mul hw4 hrat_le1 hrat_nn (by norm_num); linarith
        have hval : |w * rat * erfTail w (k + 1) m| ≤ 80 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hrat_nn]
          have := mul_le_mul hwr hacc_val (abs_nonneg _) (by norm_num)
          linarith
        have hA2 : A ≤ 2 := by rw [← hA_def]; split_ifs <;> norm_num
        have he60 : 60 * eps ≤ 1 := by rw [heps_val]; norm_num
        nlinarith [show 0 ≤ accB.rad by unfold B.rad; positivity]
      have h1_mid : B.one.mid = 1 ∧ B.one.rad = 0 := by
        unfold B.one B.mid B.rad B.cO B.cS; constructor <;> norm_num
      obtain ⟨hsub_ok, hsub_rad⟩ := B_sub_ok_rad (a := B.one)
        (by linarith)
        (by rw [h1_mid.1]; linarith [abs_one_sub_le (B.mul (B.mul wB (erfRatioB k)) accB).mid])
      rw [B.one_exact.1, hp2_ok] at hsub_ok; simp only [band] at hsub_ok
      rw [h1_mid.2, zero_add] at hsub_rad
      have hsub_mem : Bmem (B.sub B.one (B.mul (B.mul wB (erfRatioB k)) accB)) (erfTail w k (m +
        1)) := by
        rw [← erfTail_step, hrat_def]; exact Bmem_sub Bmem_one hp2_mem
      have hsub_inv : (B.sub B.one (B.mul (B.mul wB (erfRatioB k)) accB)).rad ≤
          (2 : ℝ) ^ (2 - min k 2) * ((m + 1 : ℕ) : ℝ) * (60 * eps) := by
        rw [hsub_rad, Nat.cast_add, Nat.cast_one]
        by_cases hk2 : 2 ≤ k
        · have hm1' : 2 - min (k + 1) 2 = 0 := by omega
          have hm2' : 2 - min k 2 = 0 := by omega
          have hA1 : A = 1 := by rw [← hA_def]; exact ite_eq_left hk2
          rw [hm1', pow_zero, one_mul] at ha_rad
          rw [hm2', pow_zero, one_mul]
          rw [hA1, one_mul] at hp2_rad_le
          linarith
        · have hA2 : A = 2 := by rw [← hA_def]; exact ite_eq_right hk2
          rw [hA2] at hp2_rad_le
          interval_cases k
          · have c1 : (2 : ℝ) ^ (2 - min (0 + 1) 2) = 2 := by norm_num
            have c2 : (2 : ℝ) ^ (2 - min 0 2) = 4 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
          · have c1 : (2 : ℝ) ^ (2 - min (1 + 1) 2) = 1 := by norm_num
            have c2 : (2 : ℝ) ^ (2 - min 1 2) = 2 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
      exact ih (m + 1) _ (by omega) hsub_ok hsub_mem hsub_inv
  have h1_rad : B.one.rad = 0 := by unfold B.one B.rad; simp
  have h1_mem : Bmem B.one (erfTail w 31 0) := by rw [erfTail_zero_right]; exact Bmem_one
  obtain ⟨hq_ok, hq_rad⟩ := hstep 31 0 B.one rfl B.one_exact.1 h1_mem (by rw [h1_rad]; simp)
  have hq_mem : Bmem (erfIntHorner wB 31 B.one) (erfTail w 0 31) :=
    Bmem_erfIntHorner hw_mem 31 0 h1_mem
  have hq_abs : |(erfIntHorner wB 31 B.one).mid| + (erfIntHorner wB 31 B.one).rad ≤ 42 := by
    have hin := hq_mem hq_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add (erfIntHorner wB 31 B.one).mid (erfTail w 0 31)
    have hv := abs_erfTail_le hw0 hw4 0 31
    have hq1 : (erfIntHorner wB 31 B.one).rad ≤ 1 := by
      refine hq_rad.trans ?_; rw [heps_val]; norm_num
    linarith
  obtain ⟨hpoly_ok, hpoly_rad⟩ := B_mul_ok_rad (a := eB) (A := 2)
    (by rw [he_rad, abs_of_nonneg (by linarith)]; linarith) hq_abs (by norm_num) (by norm_num)
  rw [hok, hq_ok] at hpoly_ok; simp only [band] at hpoly_ok
  rw [he_rad] at hpoly_rad
  unfold erfInt32; dsimp only []
  rw [hneq0, bsel_false, hwB_def]
  clear hwB_def
  refine ⟨by rw [hnn_ok, hle2_ok, hpoly_ok]; rfl, ?_⟩
  unfold B.rad at hpoly_rad hq_rad ⊢
  simp only [Nat.add_eq, Nat.cast_add]
  have hsh : ((Nat.shiftLeft 1 46 : ℕ) : ℝ) = 2 ^ 46 := by rw [nat_shl_eq]; norm_num
  rw [hsh, add_div]
  rw [heps_val] at hq_rad
  have hnum : (2 : ℝ) ^ 46 / 2 ^ 96 + (2 * (4 * 31 * (60 * (20 / 2 ^ 96))) + 4 / 2 ^ 96) ≤
      3 / 2 ^ 51 := by norm_num
  linarith

/-! ## 3. Fixed-Point 60-Bit Horner Loops `expNeg60Loop` and `erfQ60Loop` -/

theorem brecLoop_add {α : Type} (step : Nat → α → α) (a b : Nat) (acc : α) :
    brecLoop step (a + b) acc =
      brecLoop step a (brecLoop (fun k => step (a + k)) b acc) := by
  induction b generalizing acc with
  | zero => simp [brecLoop_zero]
  | succ b ih => rw [Nat.add_succ, brecLoop_succ, brecLoop_succ, ih]

private def exp60StepFn (u60 : Nat) (k : Nat) (acc : Nat) : Nat :=
  Nat.sub (Nat.shiftLeft 1 60)
    (Nat.div (Nat.mul u60 acc) (Nat.shiftLeft (k + 1) 60))

private theorem expNeg60Loop_eq_brecLoop (u60 t acc : Nat) :
    expNeg60Loop u60 t acc = brecLoop (exp60StepFn u60) t acc := by
  have hf : expNeg60Loop._f u60 = brecLoop._f (exp60StepFn u60) := by
    funext x f a; cases x <;> rfl
  delta expNeg60Loop brecLoop; rw [hf]

private def erfQ60StepFn (w60 : Nat) (k : Nat) (acc : Nat) : Nat :=
  let m := k + 1
  let num := 2 * m - 1
  let den := (2 * m + 1) * m
  Nat.sub (Nat.shiftLeft 1 60)
    (Nat.div (Nat.mul (Nat.mul w60 num) acc) (Nat.shiftLeft den 60))

private theorem erfQ60Loop_eq_brecLoop (w60 t acc : Nat) :
    erfQ60Loop w60 t acc = brecLoop (erfQ60StepFn w60) t acc := by
  have hf : erfQ60Loop._f w60 = brecLoop._f (erfQ60StepFn w60) := by
    funext x f a; cases x <;> rfl
  delta erfQ60Loop brecLoop; rw [hf]

private theorem nat_fp60_step {num60 den acc : ℕ} (hden : 0 < den)
    (hbound : ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) ≤ 1) :
    Nat.sub (Nat.shiftLeft 1 60) (Nat.div (Nat.mul num60 acc) (Nat.shiftLeft den 60)) ≤ 2 ^ 60 ∧
    |(Nat.sub (Nat.shiftLeft 1 60) (Nat.div (Nat.mul num60 acc) (Nat.shiftLeft den 60)) : ℝ) / 2 ^
      60 -
      (1 - ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 := by
  set out := Nat.sub (Nat.shiftLeft 1 60) (Nat.div (Nat.mul num60 acc) (Nat.shiftLeft den 60))
  have hs60 : Nat.shiftLeft 1 60 = 2 ^ 60 := by rw [nat_shl_eq, Nat.one_mul]
  have hd60 : Nat.shiftLeft den 60 = den * 2 ^ 60 := nat_shl_eq den 60
  have hd_pos : 0 < den * 2 ^ 60 := Nat.mul_pos hden (by positivity)
  have hdR_pos : (0 : ℝ) < (den : ℝ) * 2 ^ 60 := by
    have : ((den * 2 ^ 60 : ℕ) : ℝ) = (den : ℝ) * 2 ^ 60 := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← this]; exact_mod_cast hd_pos
  have hS60 : (0 : ℝ) < 2 ^ 60 := by positivity
  set q := (num60 * acc) / (den * 2 ^ 60)
  have hq1 := Nat.div_mul_le_self (num60 * acc) (den * 2 ^ 60)
  have hq2 := Nat.lt_div_mul_add (a := num60 * acc) (b := den * 2 ^ 60) hd_pos
  have hq1R : (q : ℝ) * ((den : ℝ) * 2 ^ 60) ≤ (num60 : ℝ) * acc := by
    have hcast : ((q * (den * 2 ^ 60) : ℕ) : ℝ) ≤ ((num60 * acc : ℕ) : ℝ) := by exact_mod_cast hq1
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] at hcast
  have hq2R : (num60 : ℝ) * acc < ((q : ℝ) + 1) * ((den : ℝ) * 2 ^ 60) := by
    have hcast : ((num60 * acc : ℕ) : ℝ) < ((q * (den * 2 ^ 60) + den * 2 ^ 60 : ℕ) : ℝ) := by
      exact_mod_cast hq2
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat] at hcast
    linarith
  have hprod_le : (num60 : ℝ) * acc ≤ ((den : ℝ) * 2 ^ 60) * 2 ^ 60 := by
    have : ((num60 : ℝ) * acc) / (((den : ℝ) * 2 ^ 60) * 2 ^ 60) =
        ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) := by ring
    rw [← this, div_le_one (by positivity)] at hbound
    exact hbound
  have hq_le : q ≤ 2 ^ 60 := by
    have h1 : (q : ℝ) * ((den : ℝ) * 2 ^ 60) ≤ (2 ^ 60 : ℝ) * ((den : ℝ) * 2 ^ 60) := by linarith
    have h2 : (q : ℝ) ≤ ((2 ^ 60 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact le_of_mul_le_mul_right h1 hdR_pos
    exact_mod_cast h2
  have hout_eq : out = 2 ^ 60 - q := by
    dsimp only [out, q]
    rw [hs60, hd60, Nat.mul_eq, nat_div_eq, Nat.sub_eq]
  refine ⟨by rw [hout_eq]; exact Nat.sub_le _ _, ?_⟩
  rw [hout_eq, Nat.cast_sub hq_le, Nat.cast_pow, Nat.cast_ofNat]
  have hq_div_le : (q : ℝ) / 2 ^ 60 ≤ ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60)
    := by
    rw [show ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) =
      ((num60 : ℝ) * acc) / (((den : ℝ) * 2 ^ 60) * 2 ^ 60) by ring]
    rw [div_le_div_iff₀ hS60 (mul_pos hdR_pos hS60)]
    linarith
  have hq_div_ge : ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) - 1 / 2 ^ 60 ≤
      (q : ℝ) / 2 ^ 60 := by
    rw [show ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) - 1 / 2 ^ 60 =
      (((num60 : ℝ) * acc) - (den : ℝ) * 2 ^ 60) / (((den : ℝ) * 2 ^ 60) * 2 ^ 60) by field_simp]
    rw [div_le_div_iff₀ (mul_pos hdR_pos hS60) hS60]
    linarith
  rw [show ((2 : ℝ) ^ 60 - q) / 2 ^ 60 = 1 - (q : ℝ) / 2 ^ 60 by ring]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem pow_div_factorial_anti {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 4)
    {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b) :
    w ^ b / (b.factorial : ℝ) ≤ w ^ a / (a.factorial : ℝ) := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm' : a ≤ m := hm
    refine le_trans ?_ ih
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm1 : (4 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ m + 1)
    have h1 : w / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (hw.trans hm1)
    have heq : (w ^ m * w) / (((m : ℝ) + 1) * (m.factorial : ℝ)) =
        (w ^ m / (m.factorial : ℝ)) * (w / ((m : ℝ) + 1)) := by
      rw [div_mul_div_comm, mul_comm (m.factorial : ℝ)]
    rw [heq]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _)

private theorem fp_horner_err_step {a' c a t E E' C : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ C)
    (hstep : |a' - (1 - c * a)| ≤ 1 / 2 ^ 60)
    (herr : |a - t| ≤ E)
    (hbound : 1 / 2 ^ 60 + C * E ≤ E') :
    |a' - (1 - c * t)| ≤ E' := by
  have hid : a' - (1 - c * t) = (a' - (1 - c * a)) + (-(c * (a - t))) := by ring
  rw [hid]
  have htri := abs_add_le (a' - (1 - c * a)) (-(c * (a - t)))
  rw [abs_neg, abs_mul, abs_of_nonneg hc0] at htri
  have hmul : c * |a - t| ≤ C * E := mul_le_mul hc herr (abs_nonneg _) (hc0.trans hc)
  linarith

private theorem fp_cond_of_tail_prod {c a t E P : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 4) (ht : c * t ≤ P) (herr : |a - t| ≤ E)
    (hPE : P + 4 * E ≤ 1) : c * a ≤ 1 := by
  have h1 : a ≤ t + E := by linarith [(abs_le.mp herr).2]
  have h2 : c * a ≤ c * (t + E) := mul_le_mul_of_nonneg_left h1 hc0
  have h3 : c * E ≤ 4 * E := mul_le_mul_of_nonneg_right hc (le_trans (abs_nonneg _) herr)
  linarith

theorem expNeg60Loop_approx {w60 n : ℕ} (hn : 12 ≤ n)
    (hw : (w60 : ℝ) / 2 ^ 60 ≤ 37 / 10) :
    |(expNeg60Loop w60 n (Nat.shiftLeft 1 60) : ℝ) / 2 ^ 60 -
      expPartSum (n + 1) ((w60 : ℝ) / 2 ^ 60)| ≤ 150 / 2 ^ 60 := by
  generalize hs60_def : Nat.shiftLeft 1 60 = s60
  generalize hw_def : ((w60 : ℝ) / 2 ^ 60) = w at hw ⊢
  have hw0 : 0 ≤ w := by rw [← hw_def]; positivity
  obtain ⟨m0, rfl⟩ : ∃ m0, n = 3 + m0 := ⟨n - 3, by omega⟩
  have hm0 : 9 ≤ m0 := by omega
  rw [expNeg60Loop_eq_brecLoop, brecLoop_add]
  have hhi : ∀ (j m : ℕ) (acc : ℕ),
      acc ≤ 2 ^ 60 → |(acc : ℝ) / 2 ^ 60 - expTail w (3 + j) m| ≤ 15 / 2 ^ 60 →
      brecLoop (fun k => exp60StepFn w60 (3 + k)) j acc ≤ 2 ^ 60 ∧
      |((brecLoop (fun k => exp60StepFn w60 (3 + k)) j acc : ℕ) : ℝ) / 2 ^ 60 -
        expTail w 3 (j + m)| ≤ 15 / 2 ^ 60 := by
    intro j
    induction j with
    | zero =>
      intro m acc hacc herr
      simpa [brecLoop_zero] using ⟨hacc, herr⟩
    | succ j ih =>
      intro m acc hacc herr
      rw [brecLoop_succ]
      have hk4 : (4 : ℝ) ≤ (3 + j : ℕ) + 1 := by
        have : 4 ≤ (3 + j) + 1 := by omega
        exact_mod_cast this
      have hr_eq : (w60 : ℝ) / (((3 + j + 1 : ℕ) : ℝ) * 2 ^ 60) =
          w * (((3 + j : ℕ) + 1 : ℝ)⁻¹) := by
        rw [← hw_def, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv, ← div_eq_mul_inv]
        ring
      have hr_le : w * (((3 + j : ℕ) + 1 : ℝ)⁻¹) ≤ 37 / 40 := by
        have h1 : (((3 + j : ℕ) + 1 : ℝ)⁻¹) ≤ 1 / 4 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hk4
        calc w * (((3 + j : ℕ) + 1 : ℝ)⁻¹) ≤ (37 / 10) * (1 / 4) :=
            mul_le_mul hw h1 (by positivity) (by norm_num)
          _ = 37 / 40 := by ring
      have ha_le1 : (acc : ℝ) / 2 ^ 60 ≤ 1 :=
        (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast
          hacc)
      have ha_nn : 0 ≤ (acc : ℝ) / 2 ^ 60 := by positivity
      obtain ⟨hstep_le, hstep_err⟩ := nat_fp60_step (num60 := w60) (den := 3 + j + 1) (acc := acc)
        (by omega) (by
          rw [hr_eq]
          calc (w * (((3 + j : ℕ) + 1 : ℝ)⁻¹)) * ((acc : ℝ) / 2 ^ 60)
              ≤ (37 / 40) * 1 := mul_le_mul hr_le ha_le1 ha_nn (by norm_num)
            _ ≤ 1 := by norm_num)
      rw [hr_eq] at hstep_err
      have herr_next : |(exp60StepFn w60 (3 + j) acc : ℝ) / 2 ^ 60 - expTail w (3 + j) (m + 1)| ≤
          15 / 2 ^ 60 := by
        rw [← expTail_step]
        exact fp_horner_err_step (mul_nonneg hw0 (by positivity)) hr_le
          hstep_err herr (by norm_num)
      have hres := ih (m + 1) _ hstep_le herr_next
      rwa [show j + (m + 1) = j + 1 + m by omega] at hres
  have hs60_val : s60 = 2 ^ 60 := by rw [← hs60_def, nat_shl_eq, Nat.one_mul]
  have hs60_eq : (s60 : ℝ) / 2 ^ 60 = 1 := by
    rw [hs60_val, Nat.cast_pow, Nat.cast_ofNat]
    exact div_self (by positivity : (2 : ℝ) ^ 60 ≠ 0)
  obtain ⟨hacc3_le, hacc3_err⟩ := hhi m0 0 s60 (by rw [hs60_val])
    (by rw [hs60_eq, expTail_zero_right, sub_self, abs_zero]; positivity)
  clear hhi
  rw [Nat.add_zero] at hacc3_err
  generalize hacc3_def : brecLoop (fun k => exp60StepFn w60 (3 + k)) m0 s60 = acc3 at *
  -- Truncation bound on expPartSum (4 + m0) w = expTail w 0 (3 + m0):
  have hrem : |Real.exp (-w) - expTail w 0 (3 + m0)| ≤ 1 / 200 := by
    rw [expTail_zero_left]
    have h1 := abs_exp_neg_sub_expPartSum_le (3 + m0 + 1) hw0
    have h2 := pow_div_factorial_anti hw0 (by linarith) (a := 13) (b := 3 + m0 + 1)
      (by omega) (by omega)
    have h3 : w ^ 13 / (Nat.factorial 13 : ℝ) ≤ (37 / 10) ^ 13 / (Nat.factorial 13 : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hw0 hw 13) (by positivity)
    have h4 : (37 / 10 : ℝ) ^ 13 / (Nat.factorial 13 : ℝ) ≤ 1 / 200 := by norm_num [Nat.factorial]
    exact h1.trans (h2.trans (h3.trans h4))
  have hexp_lb : (1 / 64 : ℝ) ≤ Real.exp (-w) := exp_neg_ge_of_le_37_10 hw
  have ht0_lb : 1 / 100 ≤ expTail w 0 (3 + m0) := by linarith [(abs_le.mp hrem).2]
  have ht0_step := expTail_step w 0 (2 + m0)
  have ht1_step := expTail_step w 1 (1 + m0)
  have ht2_step := expTail_step w 2 m0
  have hc0_inv : (((0 : ℕ) + 1 : ℝ)⁻¹) = 1 := by norm_num
  have hc1_inv : (((1 : ℕ) + 1 : ℝ)⁻¹) = 1 / 2 := by norm_num
  have hc2_inv : (((2 : ℕ) + 1 : ℝ)⁻¹) = 1 / 3 := by norm_num
  rw [hc0_inv, mul_one, show 0 + 1 = 1 by rfl, show 2 + m0 + 1 = 3 + m0 by omega] at ht0_step
  rw [hc1_inv, show 1 + 1 = 2 by rfl, show 1 + m0 + 1 = 2 + m0 by omega] at ht1_step
  rw [hc2_inv, show 2 + 1 = 3 by rfl, show m0 + 1 = 1 + m0 by omega] at ht2_step
  -- Step k = 2:
  have ha3_le1 : (acc3 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast
      hacc3_le)
  have hk2_cond : ((w60 : ℝ) / (((3 : ℕ) : ℝ) * 2 ^ 60)) * ((acc3 : ℝ) / 2 ^ 60) ≤ 1 := by
    rw [Nat.cast_ofNat, show (w60 : ℝ) / ((3 : ℝ) * 2 ^ 60) = w * (1 / 3) by rw [← hw_def]; ring]
    rcases le_total w (29 / 10) with hw29 | hw29
    · calc (w * (1 / 3)) * ((acc3 : ℝ) / 2 ^ 60)
          ≤ (29 / 30) * 1 := mul_le_mul (by linarith) ha3_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have ht1_ub : expTail w 1 (2 + m0) ≤ 99 / 290 := by
        have h1 : w * expTail w 1 (2 + m0) ≤ 99 / 100 := by linarith [ht0_step, ht0_lb]
        by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hw29, hlt]
      have ht2_lb : 13 / 37 ≤ expTail w 2 (1 + m0) := by
        have h1 : 65 / 100 ≤ w * (1 / 2) * expTail w 2 (1 + m0) := by linarith [ht1_step, ht1_ub]
        have hnn : 0 ≤ expTail w 2 (1 + m0) := by
          by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hw29, hlt]
        nlinarith only [h1, hw, hnn]
      have ht3_prod : (w * (1 / 3)) * expTail w 3 m0 ≤ 24 / 37 := by linarith [ht2_step, ht2_lb]
      exact fp_cond_of_tail_prod (by linarith) (by linarith) ht3_prod hacc3_err (by norm_num)
  obtain ⟨hacc2_le, hacc2_step⟩ := nat_fp60_step (num60 := w60) (den := 3) (acc := acc3) (by omega)
    hk2_cond
  change exp60StepFn w60 2 acc3 ≤ 2 ^ 60 at hacc2_le
  change |(exp60StepFn w60 2 acc3 : ℝ) / 2 ^ 60 - (1 - ((w60 : ℝ) / (((3 : ℕ) : ℝ) * 2 ^ 60)) *
    ((acc3 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc2_step
  generalize hacc2_def : exp60StepFn w60 2 acc3 = acc2 at *
  have hacc2_err : |(acc2 : ℝ) / 2 ^ 60 - expTail w 2 (1 + m0)| ≤ 20 / 2 ^ 60 := by
    rw [← ht2_step]
    rw [Nat.cast_ofNat, show (w60 : ℝ) / ((3 : ℝ) * 2 ^ 60) = w * (1 / 3) by rw [← hw_def]; ring]
      at hacc2_step
    exact fp_horner_err_step (by linarith) (C := 37 / 30) (by linarith)
      hacc2_step hacc3_err (by norm_num)
  -- Step k = 1:
  have ha2_le1 : (acc2 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast
      hacc2_le)
  have hk1_cond : ((w60 : ℝ) / (((2 : ℕ) : ℝ) * 2 ^ 60)) * ((acc2 : ℝ) / 2 ^ 60) ≤ 1 := by
    rw [Nat.cast_ofNat, show (w60 : ℝ) / ((2 : ℝ) * 2 ^ 60) = w * (1 / 2) by rw [← hw_def]; ring]
    rcases le_total w (19 / 10) with hw19 | hw19
    · calc (w * (1 / 2)) * ((acc2 : ℝ) / 2 ^ 60)
          ≤ (19 / 20) * 1 := mul_le_mul (by linarith) ha2_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have hexp_ub : Real.exp (-w) ≤ 10 / 29 := by
        have h1 : (29 / 10 : ℝ) ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
        have hmul : Real.exp (-w) * Real.exp w = 1 := by rw [← Real.exp_add]; simp
        have hpos := Real.exp_pos (-w)
        nlinarith only [h1, hmul, hpos]
      have ht0_ub : expTail w 0 (3 + m0) ≤ 36 / 100 := by linarith [(abs_le.mp hrem).1]
      have ht1_lb : 64 / 370 ≤ expTail w 1 (2 + m0) := by
        have h1 : 64 / 100 ≤ w * expTail w 1 (2 + m0) := by linarith [ht0_step, ht0_ub]
        have hnn : 0 ≤ expTail w 1 (2 + m0) := by
          by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hw19, hlt]
        nlinarith only [h1, hw, hnn]
      have ht2_prod : (w * (1 / 2)) * expTail w 2 (1 + m0) ≤ 306 / 370 := by linarith [ht1_step,
        ht1_lb]
      exact fp_cond_of_tail_prod (by linarith) (by linarith) ht2_prod hacc2_err (by norm_num)
  obtain ⟨hacc1_le, hacc1_step⟩ := nat_fp60_step (num60 := w60) (den := 2) (acc := acc2) (by omega)
    hk1_cond
  change exp60StepFn w60 1 acc2 ≤ 2 ^ 60 at hacc1_le
  change |(exp60StepFn w60 1 acc2 : ℝ) / 2 ^ 60 - (1 - ((w60 : ℝ) / (((2 : ℕ) : ℝ) * 2 ^ 60)) *
    ((acc2 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc1_step
  generalize hacc1_def : exp60StepFn w60 1 acc2 = acc1 at *
  have hacc1_err : |(acc1 : ℝ) / 2 ^ 60 - expTail w 1 (2 + m0)| ≤ 38 / 2 ^ 60 := by
    rw [← ht1_step]
    rw [Nat.cast_ofNat, show (w60 : ℝ) / ((2 : ℝ) * 2 ^ 60) = w * (1 / 2) by rw [← hw_def]; ring]
      at hacc1_step
    exact fp_horner_err_step (by linarith) (C := 37 / 20) (by linarith)
      hacc1_step hacc2_err (by norm_num)
  -- Step k = 0:
  have ha1_le1 : (acc1 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast
      hacc1_le)
  have hk0_cond : ((w60 : ℝ) / (((1 : ℕ) : ℝ) * 2 ^ 60)) * ((acc1 : ℝ) / 2 ^ 60) ≤ 1 := by
    rw [Nat.cast_one, show (w60 : ℝ) / (1 * 2 ^ 60) = w by rw [← hw_def]; ring]
    rcases le_total w (9 / 10) with hw9 | hw9
    · calc w * ((acc1 : ℝ) / 2 ^ 60)
          ≤ (9 / 10) * 1 := mul_le_mul hw9 ha1_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have ht1_prod : w * expTail w 1 (2 + m0) ≤ 99 / 100 := by linarith [ht0_step, ht0_lb]
      exact fp_cond_of_tail_prod hw0 (by linarith) ht1_prod hacc1_err (by norm_num)
  obtain ⟨_, hacc0_step⟩ := nat_fp60_step (num60 := w60) (den := 1) (acc := acc1) (by omega)
    hk0_cond
  change |(exp60StepFn w60 0 acc1 : ℝ) / 2 ^ 60 - (1 - ((w60 : ℝ) / (((1 : ℕ) : ℝ) * 2 ^ 60)) *
    ((acc1 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc0_step
  have h3_unroll : brecLoop (exp60StepFn w60) 3 acc3 = exp60StepFn w60 0 acc1 := by
    rw [brecLoop_succ, brecLoop_succ, brecLoop_succ, brecLoop_zero, hacc2_def, hacc1_def]
  rw [h3_unroll, ← expTail_zero_left w (3 + m0), ← ht0_step]
  generalize exp60StepFn w60 0 acc1 = acc0 at hacc0_step ⊢
  rw [Nat.cast_one, show (w60 : ℝ) / (1 * 2 ^ 60) = w by rw [← hw_def]; ring] at hacc0_step
  exact fp_horner_err_step hw0 hw hacc0_step hacc1_err (by norm_num)

theorem erfQ60Loop_approx {w60 n : ℕ} (hn : 12 ≤ n)
    (hw : (w60 : ℝ) / 2 ^ 60 ≤ 37 / 10) :
    erfQ60Loop w60 n (Nat.shiftLeft 1 60) ≤ 2 ^ 60 ∧
    |(erfQ60Loop w60 n (Nat.shiftLeft 1 60) : ℝ) / 2 ^ 60 -
      erfTail ((w60 : ℝ) / 2 ^ 60) 0 n| ≤ 20 / 2 ^ 60 := by
  generalize hs60_def : Nat.shiftLeft 1 60 = s60
  generalize hw_def : ((w60 : ℝ) / 2 ^ 60) = w at hw ⊢
  have hw0 : 0 ≤ w := by rw [← hw_def]; positivity
  obtain ⟨m1, rfl⟩ : ∃ m1, n = 2 + m1 := ⟨n - 2, by omega⟩
  have hm1_ge : 10 ≤ m1 := by omega
  rw [erfQ60Loop_eq_brecLoop, brecLoop_add]
  have hhi : ∀ (j m : ℕ) (acc : ℕ),
      acc ≤ 2 ^ 60 → |(acc : ℝ) / 2 ^ 60 - erfTail w (2 + j) m| ≤ 10 / 2 ^ 60 →
      brecLoop (fun k => erfQ60StepFn w60 (2 + k)) j acc ≤ 2 ^ 60 ∧
      |((brecLoop (fun k => erfQ60StepFn w60 (2 + k)) j acc : ℕ) : ℝ) / 2 ^ 60 -
        erfTail w 2 (j + m)| ≤ 10 / 2 ^ 60 := by
    intro j
    induction j with
    | zero => intro m acc hacc herr; simpa [brecLoop_zero] using ⟨hacc, herr⟩
    | succ j ih =>
      intro m acc hacc herr
      rw [brecLoop_succ]
      set mk := 2 + j + 1
      let rat := ((2 * mk - 1 : ℕ) : ℝ) / (((2 * mk + 1) * mk : ℕ) : ℝ)
      have hrat_nn : 0 ≤ rat := by positivity
      have hrat_le : rat ≤ 5 / 21 := by
        dsimp only [rat]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast erf_rat_bound_ge3 mk (by omega)
      have hr_eq : ((w60 * (2 * mk - 1) : ℕ) : ℝ) / ((((2 * mk + 1) * mk : ℕ) : ℝ) * 2 ^ 60) =
          w * rat := by
        rw [← hw_def]; dsimp only [rat]
        rw [Nat.cast_mul, div_eq_mul_inv, mul_inv]
        ring
      have hwr_le : w * rat ≤ 37 / 42 := by
        calc w * rat ≤ (37 / 10) * (5 / 21) := mul_le_mul hw hrat_le hrat_nn (by norm_num)
          _ = 37 / 42 := by ring
      have ha_le1 : (acc : ℝ) / 2 ^ 60 ≤ 1 :=
        (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast
          hacc)
      have ha_nn : 0 ≤ (acc : ℝ) / 2 ^ 60 := by positivity
      obtain ⟨hstep_le, hstep_err⟩ := nat_fp60_step
        (num60 := w60 * (2 * mk - 1)) (den := (2 * mk + 1) * mk) (acc := acc)
        (by positivity) (by
          rw [hr_eq]
          calc (w * rat) * ((acc : ℝ) / 2 ^ 60)
              ≤ (37 / 42) * 1 := mul_le_mul hwr_le ha_le1 ha_nn (by norm_num)
            _ ≤ 1 := by norm_num)
      rw [hr_eq] at hstep_err
      change erfQ60StepFn w60 (2 + j) acc ≤ 2 ^ 60 at hstep_le
      change |(erfQ60StepFn w60 (2 + j) acc : ℝ) / 2 ^ 60 - (1 - w * rat * ((acc : ℝ) / 2 ^ 60))| ≤
        1 / 2 ^ 60 at hstep_err
      have herr_next : |(erfQ60StepFn w60 (2 + j) acc : ℝ) / 2 ^ 60 - erfTail w (2 + j) (m + 1)| ≤
          10 / 2 ^ 60 := by
        rw [← erfTail_step]
        change |(erfQ60StepFn w60 (2 + j) acc : ℝ) / 2 ^ 60 - (1 - w * rat * erfTail w (2 + (j +
          1)) m)| ≤ 10 / 2 ^ 60
        exact fp_horner_err_step (mul_nonneg hw0 hrat_nn) hwr_le hstep_err herr (by norm_num)
      have hres := ih (m + 1) _ hstep_le herr_next
      rwa [show j + (m + 1) = j + 1 + m by omega] at hres
  have hs60_val : s60 = 2 ^ 60 := by rw [← hs60_def, nat_shl_eq, Nat.one_mul]
  have hs60_eq : (s60 : ℝ) / 2 ^ 60 = 1 := by
    rw [hs60_val, Nat.cast_pow, Nat.cast_ofNat]
    exact div_self (by positivity : (2 : ℝ) ^ 60 ≠ 0)
  obtain ⟨hacc2_le, hacc2_err⟩ := hhi m1 0 s60 (by rw [hs60_val])
    (by rw [hs60_eq, erfTail_zero_right, sub_self, abs_zero]; positivity)
  clear hhi
  rw [Nat.add_zero] at hacc2_err
  generalize hacc2_def : brecLoop (fun k => erfQ60StepFn w60 (2 + k)) m1 s60 = acc2 at *
  generalize hew_def : Real.sqrt w = ew
  have hew0 : 0 ≤ ew := by rw [← hew_def]; exact Real.sqrt_nonneg w
  have hew2 : ew ≤ 2 := by
    rw [← hew_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hew_sq : ew ^ 2 = w := by rw [← hew_def]; exact Real.sq_sqrt hw0
  have hrem : |erfIntRealAux ew - ew * erfTail w 0 (2 + m1)| ≤ 1 / 40 := by
    rw [← hew_sq, erfTail_zero_left]
    have h1 := abs_erfInt_sub_erfPartSum_le (2 + m1 + 1) hew0 hew2
    have hle2 : ew * (4 : ℝ) ^ (2 + m1 + 1) / ((2 + m1 + 1).factorial : ℝ) ≤
        2 * ((4 : ℝ) ^ (2 + m1 + 1) / ((2 + m1 + 1).factorial : ℝ)) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hew2 (by positivity)
    have h2 := pow_div_factorial_anti (by norm_num) (le_rfl) (a := 13) (b := 2 + m1 + 1)
      (by omega) (by omega)
    have h3 : 2 * ((4 : ℝ) ^ 13 / (Nat.factorial 13 : ℝ)) ≤ 1 / 40 := by norm_num [Nat.factorial]
    exact h1.trans (hle2.trans (by linarith))
  have ht0_step := erfTail_step w 0 (1 + m1)
  have ht1_step := erfTail_step w 1 m1
  dsimp only [] at ht0_step ht1_step
  have hr0 : ((2 * (0 + 1) - 1 : ℕ) : ℝ) / (((2 * (0 + 1) + 1) * (0 + 1) : ℕ) : ℝ) = 1 / 3 := by
    norm_num
  have hr1 : ((2 * (1 + 1) - 1 : ℕ) : ℝ) / (((2 * (1 + 1) + 1) * (1 + 1) : ℕ) : ℝ) = 3 / 10 := by
    norm_num
  rw [hr0, show 0 + 1 = 1 by rfl, show 1 + m1 + 1 = 2 + m1 by omega] at ht0_step
  rw [hr1, show 1 + 1 = 2 by rfl, show m1 + 1 = 1 + m1 by omega] at ht1_step
  -- Step k = 1:
  have ha2_le1 : (acc2 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast
      hacc2_le)
  have hk1_cond : (((w60 * 3 : ℕ) : ℝ) / (((10 : ℕ) : ℝ) * 2 ^ 60)) * ((acc2 : ℝ) / 2 ^ 60) ≤ 1 :=
    by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
      show (w60 : ℝ) * 3 / ((10 : ℝ) * 2 ^ 60) = w * (3 / 10) by rw [← hw_def]; ring]
    rcases le_total w (32 / 10) with hw32 | hw32
    · calc (w * (3 / 10)) * ((acc2 : ℝ) / 2 ^ 60)
          ≤ (96 / 100) * 1 := mul_le_mul (by linarith) ha2_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have hew_ge : 17 / 10 ≤ ew := by
        rw [← hew_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      have herf_ub : erfIntRealAux ew ≤ 9 / 10 :=
        (erfInt_strictMono.monotone hew2).trans erfInt_two_lt_nine_tenths.le
      have ht0_ub : erfTail w 0 (2 + m1) ≤ 37 / 68 := by
        have h1 : ew * erfTail w 0 (2 + m1) ≤ 37 / 40 := by linarith [(abs_le.mp hrem).1]
        by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hew_ge, hlt]
      have ht1_lb : 27 / 74 ≤ erfTail w 1 (1 + m1) := by
        have h1 : 31 / 68 ≤ w * (1 / 3) * erfTail w 1 (1 + m1) := by linarith [ht0_step, ht0_ub]
        have hnn : 0 ≤ erfTail w 1 (1 + m1) := by
          by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hw32, hlt]
        nlinarith only [h1, hw, hnn]
      have ht2_prod : (w * (3 / 10)) * erfTail w 2 m1 ≤ 47 / 74 := by linarith [ht1_step, ht1_lb]
      exact fp_cond_of_tail_prod (by linarith) (by linarith) ht2_prod hacc2_err (by norm_num)
  obtain ⟨hacc1_le, hacc1_step⟩ := nat_fp60_step (num60 := w60 * 3) (den := 10) (acc := acc2) (by
    omega) hk1_cond
  change erfQ60StepFn w60 1 acc2 ≤ 2 ^ 60 at hacc1_le
  change |(erfQ60StepFn w60 1 acc2 : ℝ) / 2 ^ 60 - (1 - (((w60 * 3 : ℕ) : ℝ) / (((10 : ℕ) : ℝ) * 2
    ^ 60)) * ((acc2 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc1_step
  generalize hacc1_def : erfQ60StepFn w60 1 acc2 = acc1 at *
  have hacc1_err : |(acc1 : ℝ) / 2 ^ 60 - erfTail w 1 (1 + m1)| ≤ 13 / 2 ^ 60 := by
    rw [← ht1_step]
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
      show (w60 : ℝ) * 3 / ((10 : ℝ) * 2 ^ 60) = w * (3 / 10) by rw [← hw_def]; ring] at hacc1_step
    exact fp_horner_err_step (by linarith) (C := 111 / 100) (by linarith)
      hacc1_step hacc2_err (by norm_num)
  -- Step k = 0:
  have ha1_le1 : (acc1 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast
      hacc1_le)
  have hk0_cond : (((w60 * 1 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) * 2 ^ 60)) * ((acc1 : ℝ) / 2 ^ 60) ≤ 1 := by
    rw [Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      show (w60 : ℝ) * 1 / ((3 : ℝ) * 2 ^ 60) = w * (1 / 3) by rw [← hw_def]; ring]
    rcases le_total w (29 / 10) with hw29 | hw29
    · calc (w * (1 / 3)) * ((acc1 : ℝ) / 2 ^ 60)
          ≤ (29 / 30) * 1 := mul_le_mul (by linarith) ha1_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have hew_ge : 47 / 100 ≤ ew := by
        rw [← hew_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 47 / 100)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      have herf_lb : 2 / 5 ≤ erfIntRealAux ew :=
        (by norm_num : (2 / 5 : ℝ) ≤ 43 / 100).trans
          (erfInt_47_100_bounds.1.le.trans (erfInt_strictMono.monotone hew_ge))
      have ht0_lb : 3 / 16 ≤ erfTail w 0 (2 + m1) := by
        have h1 : 15 / 40 ≤ ew * erfTail w 0 (2 + m1) := by linarith [(abs_le.mp hrem).2]
        have hnn : 0 ≤ erfTail w 0 (2 + m1) := by
          by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hew_ge, hlt]
        nlinarith only [h1, hew2, hnn]
      have ht1_prod : (w * (1 / 3)) * erfTail w 1 (1 + m1) ≤ 13 / 16 := by linarith [ht0_step,
        ht0_lb]
      exact fp_cond_of_tail_prod (by linarith) (by linarith) ht1_prod hacc1_err (by norm_num)
  obtain ⟨hacc0_le, hacc0_step⟩ := nat_fp60_step (num60 := w60 * 1) (den := 3) (acc := acc1) (by
    omega) hk0_cond
  change erfQ60StepFn w60 0 acc1 ≤ 2 ^ 60 at hacc0_le
  change |(erfQ60StepFn w60 0 acc1 : ℝ) / 2 ^ 60 - (1 - (((w60 * 1 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) * 2 ^
    60)) * ((acc1 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc0_step
  have h2_unroll : brecLoop (erfQ60StepFn w60) 2 acc2 = erfQ60StepFn w60 0 acc1 := by
    rw [brecLoop_succ, brecLoop_succ, brecLoop_zero, hacc1_def]
  rw [h2_unroll]
  generalize erfQ60StepFn w60 0 acc1 = acc0 at hacc0_le hacc0_step ⊢
  refine ⟨hacc0_le, ?_⟩
  rw [← ht0_step]
  rw [Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
    show (w60 : ℝ) * 1 / ((3 : ℝ) * 2 ^ 60) = w * (1 / 3) by rw [← hw_def]; ring] at hacc0_step
  exact fp_horner_err_step (by linarith) (C := 37 / 30) (by linarith)
    hacc0_step hacc1_err (by norm_num)

/-! ## 4. Exact Newton Contraction & `newtonStep60` Error Analysis -/

/-- One real Newton iteration for the Gaussian integral inversion problem. -/
noncomputable def exactNewton (eStar x : ℝ) : ℝ :=
  x + (erfIntRealAux eStar - erfIntRealAux x) / Real.exp (-(x ^ 2))

/-- Real primitive of the polynomial used to enclose the Gaussian integral. -/
noncomputable def polyQPrim (a u : ℝ) : ℝ :=
  (2 * a) * u ^ 2 +
  ((1 / 3 : ℝ) - 2 * a ^ 2) * u ^ 3 +
  ((-3 / 4 : ℝ) * a + a ^ 3) * u ^ 4 +
  ((-3 / 40 : ℝ) + (3 / 5 : ℝ) * a ^ 2 - (1 / 5 : ℝ) * a ^ 4) * u ^ 5 +
  ((1 / 8 : ℝ) * a - (1 / 6 : ℝ) * a ^ 3) * u ^ 6 +
  ((1 / 112 : ℝ) - (3 / 56 : ℝ) * a ^ 2) * u ^ 7 +
  ((-1 / 128 : ℝ) * a) * u ^ 8 +
  ((-1 / 2304 : ℝ)) * u ^ 9

private theorem hasDerivAt_polyQPrim (a u : ℝ) :
    HasDerivAt (polyQPrim a) (1 - (1 - a * u - u ^ 2 / 4) ^ 4) u := by
  unfold polyQPrim
  have p2 := (hasDerivAt_pow 2 u).const_mul (2 * a)
  have p3 := (hasDerivAt_pow 3 u).const_mul ((1 / 3 : ℝ) - 2 * a ^ 2)
  have p4 := (hasDerivAt_pow 4 u).const_mul ((-3 / 4 : ℝ) * a + a ^ 3)
  have p5 := (hasDerivAt_pow 5 u).const_mul ((-3 / 40 : ℝ) + (3 / 5 : ℝ) * a ^ 2 - (1 / 5 : ℝ) * a
    ^ 4)
  have p6 := (hasDerivAt_pow 6 u).const_mul ((1 / 8 : ℝ) * a - (1 / 6 : ℝ) * a ^ 3)
  have p7 := (hasDerivAt_pow 7 u).const_mul ((1 / 112 : ℝ) - (3 / 56 : ℝ) * a ^ 2)
  have p8 := (hasDerivAt_pow 8 u).const_mul ((-1 / 128 : ℝ) * a)
  have p9 := (hasDerivAt_pow 9 u).const_mul (-1 / 2304 : ℝ)
  exact (((((((p2.add p3).add p4).add p5).add p6).add p7).add p8).add p9).congr_deriv (by ring)

theorem exactNewton_le {eStar x : ℝ} (he0 : 0 ≤ eStar) (hx0 : 0 ≤ x) :
    exactNewton eStar x ≤ eStar := by
  let F : ℝ → ℝ := fun s => s - x - (erfIntRealAux s - erfIntRealAux x) * Real.exp (x ^ 2)
  have hFx : F x = 0 := by simp [F]
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (1 - Real.exp (x ^ 2 - s ^ 2)) s := by
    intro s
    have h1 := ((erfInt_hasDerivAt s).sub_const (erfIntRealAux x)).mul_const (Real.exp (x ^ 2))
    refine ((hasDerivAt_id s).sub_const x |>.sub h1).congr_deriv ?_
    rw [← Real.exp_add]; congr 2; ring
  have hF_nn : 0 ≤ F eStar := by
    rcases le_total x eStar with hle | hle
    · have h := le_of_hasDerivAt_nonneg_off_finset ∅ hle
        (fun s _ => (hF_deriv s).continuousAt.continuousWithinAt)
        (fun s hs _ => ⟨_, hF_deriv s, by
          have : x ^ 2 - s ^ 2 ≤ 0 := by nlinarith only [hs.1, hx0]
          linarith [Real.exp_le_one_iff.mpr this]⟩)
      linarith [hFx]
    · let nF : ℝ → ℝ := fun s => -F s
      have hnF : ∀ s : ℝ, HasDerivAt nF (Real.exp (x ^ 2 - s ^ 2) - 1) s :=
        fun s => (hF_deriv s).neg.congr_deriv (by ring)
      have h := le_of_hasDerivAt_nonneg_off_finset ∅ hle
        (fun s _ => (hnF s).continuousAt.continuousWithinAt)
        (fun s hs _ => ⟨_, hnF s, by
          have : 0 ≤ x ^ 2 - s ^ 2 := by nlinarith only [hs.1, hs.2, he0]
          linarith [Real.one_le_exp this]⟩)
      dsimp only [nF] at h; linarith [hFx]
  dsimp only [F] at hF_nn
  unfold exactNewton
  rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  linarith

theorem exactNewton_quad_left {eStar x : ℝ}
    (_hx0 : 0 ≤ x) (hxe : x ≤ eStar) (he2 : eStar ≤ 2) :
    eStar - exactNewton eStar x ≤ 2 * (eStar - x) ^ 2 := by
  let G : ℝ → ℝ := fun s => 2 * (s - x) ^ 2 -
    (s - x - (erfIntRealAux s - erfIntRealAux x) * Real.exp (x ^ 2))
  have hGx : G x = 0 := by simp [G]
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (4 * (s - x) - (1 - Real.exp (x ^ 2 - s ^ 2))) s := by
    intro s
    have hq : HasDerivAt (fun z => 2 * (z - x) ^ 2) (4 * (s - x)) s :=
      (((hasDerivAt_id s).sub_const x).pow 2 |>.const_mul 2).congr_deriv (by dsimp; ring)
    have hf : HasDerivAt (fun z => z - x - (erfIntRealAux z - erfIntRealAux x) * Real.exp (x ^
      2))
        (1 - Real.exp (x ^ 2 - s ^ 2)) s := by
      have h1 := ((erfInt_hasDerivAt s).sub_const (erfIntRealAux x)).mul_const (Real.exp (x ^ 2))
      refine ((hasDerivAt_id s).sub_const x |>.sub h1).congr_deriv ?_
      rw [← Real.exp_add]; congr 2; ring
    exact hq.sub hf
  have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hxe
    (fun s _ => (hG_deriv s).continuousAt.continuousWithinAt)
    (fun s hs _ => ⟨_, hG_deriv s, by
      have hexp : 1 + (x ^ 2 - s ^ 2) ≤ Real.exp (x ^ 2 - s ^ 2) := by
        linarith [Real.add_one_le_exp (x ^ 2 - s ^ 2)]
      have hsx : s ^ 2 - x ^ 2 ≤ 4 * (s - x) := by nlinarith only [hs.1, hs.2, he2]
      linarith⟩)
  dsimp only [G] at hGx hle
  unfold exactNewton
  rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  linarith

theorem exactNewton_quad_right {eStar x : ℝ}
    (he0 : 0 ≤ eStar) (hex : eStar ≤ x) (hx2 : x ≤ 2) (hdiff : x - eStar ≤ 1 / 10) :
    eStar - exactNewton eStar x ≤ 4 * (x - eStar) ^ 2 := by
  let G : ℝ → ℝ := fun s =>
    (s - x - (erfIntRealAux s - erfIntRealAux x) * Real.exp (x ^ 2)) - 4 * (x - s) ^ 2
  have hGx : G x = 0 := by simp [G]
  have hG_deriv : ∀ s : ℝ, HasDerivAt G ((1 - Real.exp (x ^ 2 - s ^ 2)) + 8 * (x - s)) s := by
    intro s
    have hq : HasDerivAt (fun z => 4 * (x - z) ^ 2) (-8 * (x - s)) s :=
      (((hasDerivAt_const s x).sub (hasDerivAt_id s)).pow 2 |>.const_mul 4).congr_deriv (by
        dsimp
        ring)
    have hf : HasDerivAt (fun z => z - x - (erfIntRealAux z - erfIntRealAux x) * Real.exp (x ^
      2))
        (1 - Real.exp (x ^ 2 - s ^ 2)) s := by
      have h1 := ((erfInt_hasDerivAt s).sub_const (erfIntRealAux x)).mul_const (Real.exp (x ^ 2))
      refine ((hasDerivAt_id s).sub_const x |>.sub h1).congr_deriv ?_
      rw [← Real.exp_add]; congr 2; ring
    exact (hf.sub hq).congr_deriv (by ring)
  have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hex
    (fun s _ => (hG_deriv s).continuousAt.continuousWithinAt)
    (fun s hs _ => ⟨_, hG_deriv s, by
      have hv0 : 0 ≤ x ^ 2 - s ^ 2 := by nlinarith only [hs.1, hs.2, he0]
      have hv4 : x ^ 2 - s ^ 2 ≤ 4 * (x - s) := by nlinarith only [hs.1, hs.2, he0, hx2]
      have hv_half : x ^ 2 - s ^ 2 ≤ 1 / 2 := by linarith [hs.1]
      have hexp := exp_le_one_add_two_mul hv0 hv_half
      linarith⟩)
  dsimp only [G] at hGx hle
  unfold exactNewton
  rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  linarith

theorem exactNewton_poly_left {eStar x W D : ℝ}
    (hx0 : 0 ≤ x) (hxW : x ≤ W) (hxe : x ≤ eStar)
    (hd : eStar - x ≤ D) (hWD : (W / 2) * D + D ^ 2 / 4 ≤ 1) :
    eStar - exactNewton eStar x ≤ polyQPrim (W / 2) D := by
  have hW0 : 0 ≤ W := hx0.trans hxW
  have ha_nn : 0 ≤ W / 2 := by linarith
  have hd0 : 0 ≤ eStar - x := sub_nonneg.mpr hxe
  let G : ℝ → ℝ := fun u => polyQPrim (W / 2) u -
    (u - (erfIntRealAux (x + u) - erfIntRealAux x) * Real.exp (x ^ 2))
  have hG0 : G 0 = 0 := by simp [G, polyQPrim]
  have hG_deriv : ∀ u : ℝ, HasDerivAt G
      ((1 - (1 - (W / 2) * u - u ^ 2 / 4) ^ 4) - (1 - Real.exp (x ^ 2 - (x + u) ^ 2))) u := by
    intro u
    have h1 := ((erfInt_hasDerivAt (x + u)).comp u ((hasDerivAt_id u).const_add x) |>.sub_const
      (erfIntRealAux x)).mul_const (Real.exp (x ^ 2))
    have hf : HasDerivAt (fun z => z - (erfIntRealAux (x + z) - erfIntRealAux x) * Real.exp (x
      ^ 2))
        (1 - Real.exp (x ^ 2 - (x + u) ^ 2)) u := by
      refine ((hasDerivAt_id u).sub h1).congr_deriv ?_
      rw [mul_one, ← Real.exp_add]; congr 2; ring
    exact (hasDerivAt_polyQPrim (W / 2) u).sub hf
  have hGd := le_of_hasDerivAt_nonneg_off_finset ∅ hd0
    (fun u _ => (hG_deriv u).continuousAt.continuousWithinAt)
    (fun u hu _ => ⟨_, hG_deriv u, by
      have hu0 : 0 ≤ u := hu.1.le
      have huD : u ≤ D := hu.2.le.trans hd
      have hv_le : (x + u) ^ 2 - x ^ 2 ≤ 4 * ((W / 2) * u + u ^ 2 / 4) := by nlinarith
      have hbase_nn : 0 ≤ 1 - (W / 2) * u - u ^ 2 / 4 := by nlinarith
      have hexp1 : 1 - ((x + u) ^ 2 - x ^ 2) / 4 ≤ Real.exp (-((x + u) ^ 2 - x ^ 2) / 4) := by
        linarith [Real.add_one_le_exp (-((x + u) ^ 2 - x ^ 2) / 4)]
      have hbase_le : 1 - (W / 2) * u - u ^ 2 / 4 ≤ Real.exp (-((x + u) ^ 2 - x ^ 2) / 4) := by
        linarith
      have hpow := pow_le_pow_left₀ hbase_nn hbase_le 4
      have hexp4 : (Real.exp (-((x + u) ^ 2 - x ^ 2) / 4)) ^ 4 = Real.exp (x ^ 2 - (x + u) ^ 2) :=
        by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      linarith [hpow.trans_eq hexp4]⟩)
  have hmono := le_of_hasDerivAt_nonneg_off_finset ∅ hd
    (fun u _ => (hasDerivAt_polyQPrim (W / 2) u).continuousAt.continuousWithinAt)
    (fun u hu _ => ⟨_, hasDerivAt_polyQPrim (W / 2) u, by
      have hu0 : 0 ≤ u := hd0.trans hu.1.le
      have huD : u ≤ D := hu.2.le
      have hp_nn : 0 ≤ (W / 2) * u + u ^ 2 / 4 := by nlinarith
      have hp_le1 : (W / 2) * u + u ^ 2 / 4 ≤ 1 := by nlinarith
      have hpow : (1 - (W / 2) * u - u ^ 2 / 4) ^ 4 ≤ 1 ^ 4 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 4
      linarith⟩)
  dsimp only [G] at hG0 hGd
  have hxd : x + (eStar - x) = eStar := by ring
  rw [hxd] at hGd
  unfold exactNewton
  rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  linarith

theorem exactNewton_ge_43_100 {eStar x U : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (hx0 : 0 ≤ x) (hx2 : x ≤ 2)
    (hU_bound : x ≤ eStar + U) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10) :
    43 / 100 ≤ exactNewton eStar x := by
  rcases le_total x (47 / 100) with hx47 | hx47
  · have herf_x_le : erfIntRealAux x ≤ erfIntRealAux eStar :=
      erfInt_strictMono.monotone (hx47.trans he_lo)
    have herf47_le : erfIntRealAux (47 / 100) ≤ erfIntRealAux eStar :=
      erfInt_strictMono.monotone he_lo
    have hsub0 : erfIntRealAux x ≤ x := by
      have h := sub_erfInt_mono hx0
      rw [erfInt_zero, sub_zero] at h
      linarith
    have hexp_ge1 : 1 ≤ Real.exp (x ^ 2) := Real.one_le_exp (sq_nonneg x)
    have hdiv_ge : erfIntRealAux eStar - erfIntRealAux x ≤
        (erfIntRealAux eStar - erfIntRealAux x) / Real.exp (-(x ^ 2)) := by
      rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
      exact le_mul_of_one_le_right (by linarith) hexp_ge1
    unfold exactNewton
    linarith [erfInt_47_100_bounds.1]
  · rcases le_total x eStar with hxe | hex
    · unfold exactNewton
      have : 0 ≤ (erfIntRealAux eStar - erfIntRealAux x) / Real.exp (-(x ^ 2)) :=
        div_nonneg (sub_nonneg.mpr (erfInt_strictMono.monotone hxe)) (Real.exp_pos _).le
      linarith
    · have h1 := exactNewton_quad_right (by linarith) hex hx2 (by linarith)
      have h2 : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith

/-! ### `newtonStep60` Error & Step Contraction -/

/-- Bounds for the rounded Taylor evaluation of the exponential derivative. -/
private theorem expDerivativeRoundBounds {n dLoop : ℕ} {x w Wx : ℝ}
    (hn : 12 ≤ n) (hx0 : 0 ≤ x) (hx_hi : x ≤ Wx) (hW_le : Wx ^ 2 ≤ 37 / 10)
    (hw0 : 0 ≤ w) (hw_Wx : w ≤ Wx ^ 2)
    (hw_bounds : 0 ≤ x ^ 2 - w ∧ x ^ 2 - w ≤ 1 / 2 ^ 60)
    (hexp_loop : |(dLoop : ℝ) / 2 ^ 60 - expPartSum (n + 1) w| ≤ 150 / 2 ^ 60) :
    (|(dLoop : ℝ) / 2 ^ 60 - Real.exp (-(x ^ 2))| ≤
      (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60) ∧
    (1 / 64 : ℝ) ≤ (dLoop : ℝ) / 2 ^ 60 ∧ 1 ≤ dLoop := by
  have hS60 : (0 : ℝ) < 2 ^ 60 := by positivity
  have hexp_trunc : |Real.exp (-w) - expPartSum (n + 1) w| ≤
      (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
    (abs_exp_neg_sub_expPartSum_le (n + 1) hw0).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hw0 hw_Wx (n + 1)) (by positivity))
  have hexp_shift : |Real.exp (-w) - Real.exp (-(x ^ 2))| ≤ 1 / 2 ^ 60 := by
    have h1 : Real.exp (-(x ^ 2)) = Real.exp (-w) * Real.exp (-(x ^ 2 - w)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : 1 - (x ^ 2 - w) ≤ Real.exp (-(x ^ 2 - w)) := by
      linarith [Real.add_one_le_exp (-(x ^ 2 - w))]
    have h3 : Real.exp (-(x ^ 2 - w)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hw_bounds.1])
    have h4 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [h1]
    exact abs_le.mpr ⟨by nlinarith only [h2, h3, h4, hw_bounds.1, hw_bounds.2, Real.exp_pos (-w)],
      by nlinarith only [h2, h3, h4, hw_bounds.1, hw_bounds.2, Real.exp_pos (-w)]⟩
  have hrem_d_small : (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ 392 / 100000 := by
    have h1 := pow_div_factorial_anti (by positivity) (hW_le.trans (by norm_num))
      (a := 13) (b := n + 1) (by omega) (by omega)
    have h2 : (Wx ^ 2) ^ 13 / (Nat.factorial 13 : ℝ) ≤ (37 / 10) ^ 13 / (Nat.factorial 13 : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hW_le 13) (by positivity)
    exact h1.trans (h2.trans (by norm_num [Nat.factorial]))
  have hexp_x_lb : (196 / 10000 : ℝ) ≤ Real.exp (-(x ^ 2)) := by
    have hx_sq : x ^ 2 ≤ 37 / 10 := (pow_le_pow_left₀ hx0 hx_hi 2).trans hW_le
    have h1 : 1 - x ^ 2 / 32 ≤ Real.exp (-(x ^ 2) / 32) := by
      linarith [Real.add_one_le_exp (-(x ^ 2) / 32)]
    have hpow := pow_le_pow_left₀ (by norm_num)
      ((by linarith : (283 / 320 : ℝ) ≤ 1 - x ^ 2 / 32).trans h1) 32
    have hexp : (Real.exp (-(x ^ 2) / 32)) ^ 32 = Real.exp (-(x ^ 2)) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    exact (by norm_num : (196 / 10000 : ℝ) ≤ (283 / 320 : ℝ) ^ 32).trans (hpow.trans_eq hexp)
  have hd_err_raw : |(dLoop : ℝ) / 2 ^ 60 - Real.exp (-(x ^ 2))| ≤
      (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60 := by
    have h1 := abs_sub_le ((dLoop : ℝ) / 2 ^ 60) (expPartSum (n + 1) w) (Real.exp (-w))
    have h2 := abs_sub_le ((dLoop : ℝ) / 2 ^ 60) (Real.exp (-w)) (Real.exp (-(x ^ 2)))
    rw [abs_sub_comm (Real.exp (-w))] at hexp_trunc
    have hexp_loop' : |(dLoop : ℝ) / 2 ^ 60 - expPartSum (n + 1) w| ≤ 150 / 2 ^ 60 := hexp_loop
    linarith
  have hd_lb : (1 / 64 : ℝ) ≤ (dLoop : ℝ) / 2 ^ 60 := by
    have h1 := (abs_le.mp hd_err_raw).1
    have hc : (152 : ℝ) / 2 ^ 60 ≤ 1 / 100000 := by norm_num
    linarith
  have hd_ge1 : 1 ≤ dLoop := by
    have hpos : (0 : ℝ) < (dLoop : ℝ) / 2 ^ 60 := lt_of_lt_of_le (by norm_num) hd_lb
    have hpos' : ((0 : ℕ) : ℝ) < dLoop := by
      rw [Nat.cast_zero]
      rcases le_or_gt (dLoop : ℝ) 0 with h | h
      · exfalso; linarith [div_nonpos_of_nonpos_of_nonneg h hS60.le]
      · exact h
    have : 0 < dLoop := (Nat.cast_lt (α := ℝ)).mp hpos'
    omega
  exact ⟨hd_err_raw, hd_lb, hd_ge1⟩

/-- Error of the rounded Taylor evaluation of the Gaussian integral. -/
private theorem erfValueRoundError {fx60 qLoop n : ℕ} {x w Wx : ℝ}
    (hx_lo : 2 / 5 ≤ x) (hx0 : 0 ≤ x) (hx2 : x ≤ 2)
    (hw0 : 0 ≤ w) (hw_Wx : w ≤ Wx ^ 2)
    (hw_bounds : 0 ≤ x ^ 2 - w ∧ x ^ 2 - w ≤ 1 / 2 ^ 60)
    (hq_le : qLoop ≤ 2 ^ 60)
    (hq_loop : |(qLoop : ℝ) / 2 ^ 60 - erfTail w 0 n| ≤ 20 / 2 ^ 60)
    (hfx_shift : |(fx60 : ℝ) / 2 ^ 60 - x * ((qLoop : ℝ) / 2 ^ 60)| ≤ 1 / 2 ^ 60) :
    |(fx60 : ℝ) / 2 ^ 60 - erfIntRealAux x| ≤
      2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 178 / 2 ^ 60 := by
  have hS60 : (0 : ℝ) < 2 ^ 60 := by positivity
  generalize hew_def : Real.sqrt w = ew
  have hew0 : 0 ≤ ew := by rw [← hew_def]; exact Real.sqrt_nonneg w
  have hew_sq : ew ^ 2 = w := by rw [← hew_def]; exact Real.sq_sqrt hw0
  have hew_le_x : ew ≤ x := by
    rw [← hew_def, ← Real.sqrt_sq hx0]; exact Real.sqrt_le_sqrt (by linarith [hw_bounds.1])
  clear hew_def
  have hx_sub_ew : x - ew ≤ 3 / 2 ^ 60 := by
    have hid : (x - ew) * (x + ew) = x ^ 2 - w := by rw [← hew_sq]; ring
    have hsum : 2 / 5 ≤ x + ew := by linarith
    have hprod_le : (x - ew) * (2 / 5) ≤ (x - ew) * (x + ew) :=
      mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hew_le_x)
    linarith [hw_bounds.2, hid, hprod_le]
  have hq_loop' : |(qLoop : ℝ) / 2 ^ 60 - erfTail w 0 n| ≤ 20 / 2 ^ 60 := hq_loop
  have htail_abs : |erfTail w 0 n| ≤ 2 := by
    have hq_cast := (Nat.cast_le (α := ℝ)).mpr hq_le
    rw [Nat.cast_pow, Nat.cast_ofNat] at hq_cast
    have hq1 : (qLoop : ℝ) / 2 ^ 60 ≤ 1 := (div_le_one hS60).mpr hq_cast
    have hq0 : 0 ≤ (qLoop : ℝ) / 2 ^ 60 := by positivity
    have h1 := (abs_le.mp hq_loop').1; have h2 := (abs_le.mp hq_loop').2
    have hc : (20 : ℝ) / 2 ^ 60 ≤ 1 := by norm_num
    exact abs_le.mpr ⟨by linarith only [hq0, hq1, h1, h2, hc], by linarith only [hq0, hq1, h1, h2,
      hc]⟩
  have herf_ew_x : |erfIntRealAux x - erfIntRealAux ew| ≤ 3 / 2 ^ 60 := by
    let H : ℝ → ℝ := fun s => (s - ew) - (erfIntRealAux s - erfIntRealAux ew)
    have hHd : ∀ s : ℝ, HasDerivAt H (1 - Real.exp (-(s ^ 2))) s :=
      fun s => ((hasDerivAt_id s).sub_const ew).sub ((erfInt_hasDerivAt s).sub_const _)
    have h1 := le_of_hasDerivAt_nonneg_off_finset ∅ hew_le_x
      (fun s _ => (hHd s).continuousAt.continuousWithinAt)
      (fun s _ _ => ⟨_, hHd s, by
        have hsq_np : -(s ^ 2) ≤ 0 := neg_nonpos.mpr (sq_nonneg s)
        linarith [Real.exp_le_one_iff.mpr hsq_np]⟩)
    dsimp only [H] at h1
    have h2 := erfInt_strictMono.monotone hew_le_x
    exact abs_le.mpr ⟨by linarith only [h1, h2, hx_sub_ew], by linarith only [h1, h2, hx_sub_ew]⟩
  have herf_trunc : |erfIntRealAux ew - erfPartSum (n + 1) ew| ≤
      2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    let E : ℝ → ℝ := fun s => erfIntRealAux s - erfPartSum (n + 1) s
    have hE0 : E 0 = 0 := by simp [E, erfInt_zero, erfPartSum]
    have hEd : ∀ s : ℝ, HasDerivAt E (Real.exp (-(s ^ 2)) - expPartSum (n + 1) (s ^ 2)) s :=
      fun s => (erfInt_hasDerivAt s).sub (hasDerivAt_erfPartSum (n + 1) s)
    let C := (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ)
    have hbnd : ∀ s ∈ Set.Ioo 0 ew, |Real.exp (-(s ^ 2)) - expPartSum (n + 1) (s ^ 2)| ≤ C := by
      intro s hs
      have hs2 : s ^ 2 ≤ Wx ^ 2 := by
        have : s ^ 2 ≤ ew ^ 2 := pow_le_pow_left₀ hs.1.le hs.2.le 2
        exact (hew_sq ▸ this).trans hw_Wx
      exact (abs_exp_neg_sub_expPartSum_le (n + 1) (sq_nonneg s)).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg s) hs2 (n + 1)) (by positivity))
    have hp := le_of_hasDerivAt_nonneg_off_finset ∅ hew0
      (fun s _ => (((hasDerivAt_id s).const_mul C).sub (hEd s)).continuousAt.continuousWithinAt)
      (fun s hs _ => ⟨_, ((hasDerivAt_id s).const_mul C).sub (hEd s),
        by linarith [(abs_le.mp (hbnd s hs)).2]⟩)
    have hm := le_of_hasDerivAt_nonneg_off_finset ∅ hew0
      (fun s _ => (((hasDerivAt_id s).const_mul C).add (hEd s)).continuousAt.continuousWithinAt)
      (fun s hs _ => ⟨_, ((hasDerivAt_id s).const_mul C).add (hEd s),
        by linarith [(abs_le.mp (hbnd s hs)).1]⟩)
    change C * 0 - E 0 ≤ C * ew - E ew at hp
    change C * 0 + E 0 ≤ C * ew + E ew at hm
    rw [hE0] at hp hm
    dsimp only [E] at hp hm
    have hCew : C * ew ≤ 2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      dsimp only [C]
      calc (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) * ew
          ≤ (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left (hew_le_x.trans hx2) (by positivity)
        _ = 2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by ring
    exact abs_le.mpr ⟨by linarith only [hp, hm, hCew], by linarith only [hp, hm, hCew]⟩
  have hfx_err : |(fx60 : ℝ) / 2 ^ 60 - erfIntRealAux x| ≤
      2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 178 / 2 ^ 60 := by
    have hew_tail : ew * erfTail w 0 n = erfPartSum (n + 1) ew := by
      rw [← hew_sq, erfTail_zero_left]
    have hx_q : |x * ((qLoop : ℝ) / 2 ^ 60) - x * erfTail w 0 n| ≤ 40 / 2 ^ 60 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hx0]
      exact (mul_le_mul hx2 hq_loop' (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    have hxe_tail : |x * erfTail w 0 n - ew * erfTail w 0 n| ≤ 6 / 2 ^ 60 := by
      rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hew_le_x)]
      exact (mul_le_mul hx_sub_ew htail_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h1 := abs_sub_le ((fx60 : ℝ) / 2 ^ 60) (x * ((qLoop : ℝ) / 2 ^ 60)) (x * erfTail w 0 n)
    have h2 := abs_sub_le ((fx60 : ℝ) / 2 ^ 60) (x * erfTail w 0 n) (ew * erfTail w 0 n)
    have h3 := abs_sub_le ((fx60 : ℝ) / 2 ^ 60) (erfPartSum (n + 1) ew) (erfIntRealAux ew)
    have h4 := abs_sub_le ((fx60 : ℝ) / 2 ^ 60) (erfIntRealAux ew) (erfIntRealAux x)
    rw [hew_tail] at h2 hxe_tail
    rw [abs_sub_comm (erfIntRealAux ew)] at herf_trunc
    rw [abs_sub_comm (erfIntRealAux x)] at herf_ew_x
    linarith only [hfx_shift, hx_q, hxe_tail, herf_trunc, herf_ew_x, h1, h2, h3, h4]
  exact hfx_err

/-- The exact Newton correction is controlled by the one-sided errors in its input. -/
private theorem exactCorrectionBound {eStar x D U : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (hx2 : x ≤ 2)
    (hD_bound : eStar - D ≤ x) (hU_bound : x ≤ eStar + U)
    (hD0 : 0 ≤ D) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hexact_le : exactNewton eStar x ≤ eStar) :
    |(erfIntRealAux eStar - erfIntRealAux x) / Real.exp (-(x ^ 2))| ≤ D + 2 * U := by
  let tStar := erfIntRealAux eStar
  have hstep_abs : |(tStar - erfIntRealAux x) / Real.exp (-(x ^ 2))| ≤ D + 2 * U := by
    have heq : (tStar - erfIntRealAux x) / Real.exp (-(x ^ 2)) = exactNewton eStar x - x := by
      unfold exactNewton; ring
    rw [heq]
    rcases le_total x eStar with hxe | hex
    · have hge : x ≤ exactNewton eStar x := by
        unfold exactNewton
        have : 0 ≤ tStar - erfIntRealAux x := sub_nonneg.mpr (erfInt_strictMono.monotone hxe)
        exact le_add_of_nonneg_right (div_nonneg this (Real.exp_pos _).le)
      exact abs_le.mpr ⟨by linarith only [hge, hD0, hU0], by linarith only [hexact_le, hD_bound,
        hU0]⟩
    · have h4U : 4 * U ^ 2 ≤ U := by nlinarith only [hU0, hU_hi]
      have hmax_le : eStar - x - U ≤ exactNewton eStar x - x := by
        have h1 := exactNewton_quad_right (by linarith only [he_lo]) hex hx2 (by linarith only
          [hU_bound, hU_hi])
        have h2 : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith only [hex]) (by linarith
          only [hU_bound]) 2
        linarith only [h1, h2, h4U]
      exact abs_le.mpr ⟨by linarith only [hmax_le, hU_bound, hD0], by linarith only [hexact_le,
        hex, hD0, hU0]⟩
  exact hstep_abs

/-- Error from truncating the signed fixed-point Newton increment. -/
private theorem roundNewtonIncrement {t60 fx60 dfx60 x60 raw : ℕ} {eStar P : ℝ}
    (hdfx_pos : 0 < dfx60)
    (hraw_def : bsel (Nat.blt t60 fx60)
      (Nat.sub x60 (Nat.div (Nat.shiftLeft (Nat.sub fx60 t60) 60) dfx60))
      (Nat.add x60 (Nat.div (Nat.shiftLeft (Nat.sub t60 fx60) 60) dfx60)) = raw)
    (hexact_ge43 : 43 / 100 ≤ exactNewton eStar ((x60 : ℝ) / 2 ^ 60))
    (hP_small : P ≤ 1 / 50)
    (hquotient : |(((t60 : ℝ) - fx60) / 2 ^ 60) / ((dfx60 : ℝ) / 2 ^ 60) -
      (exactNewton eStar ((x60 : ℝ) / 2 ^ 60) - (x60 : ℝ) / 2 ^ 60)| ≤ P - 2 / 2 ^ 60) :
    |(raw : ℝ) / 2 ^ 60 -
      ((x60 : ℝ) / 2 ^ 60 + (((t60 : ℝ) - fx60) / 2 ^ 60) / ((dfx60 : ℝ) / 2 ^ 60))| ≤
      1 / 2 ^ 60 := by
  let x := (x60 : ℝ) / 2 ^ 60
  let numApprox := ((t60 : ℝ) - fx60) / 2 ^ 60
  let denApprox := (dfx60 : ℝ) / 2 ^ 60
  change (43 / 100 : ℝ) ≤ exactNewton eStar x at hexact_ge43
  have hS60 : (0 : ℝ) < 2 ^ 60 := by positivity
  have hraw_err : |(raw : ℝ) / 2 ^ 60 - (x + numApprox / denApprox)| ≤ 1 / 2 ^ 60 := by
    rw [← hraw_def]
    have hdr : (0 : ℝ) < dfx60 := by
      have := (Nat.cast_lt (α := ℝ)).mpr hdfx_pos
      rwa [Nat.cast_zero] at this
    cases hblt : Nat.blt t60 fx60
    · rw [bsel_false]
      have hle_tf : fx60 ≤ t60 := Nat.le_of_not_lt (fun h => by
        rw [Nat.blt_eq.mpr h] at hblt
        cases hblt)
      simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]
      generalize hq_def : (Nat.shiftLeft (t60 - fx60) 60) / dfx60 = q
      obtain ⟨hq1_raw, hq2_raw⟩ := div_bounds_nat (Nat.shiftLeft (t60 - fx60) 60) dfx60 hdfx_pos
      rw [hq_def] at hq1_raw hq2_raw
      have hsh_cast : ((Nat.shiftLeft (t60 - fx60) 60 : ℕ) : ℝ) = ((t60 : ℝ) - fx60) * 2 ^ 60 := by
        rw [nat_shl_eq, Nat.cast_mul, Nat.cast_sub hle_tf, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsh_cast] at hq1_raw hq2_raw
      clear hq_def hsh_cast
      have hnd : numApprox / denApprox = ((t60 : ℝ) - fx60) / dfx60 := by
        dsimp only [numApprox, denApprox]; field_simp [hS60.ne']
      rw [Nat.cast_add, show ((x60 : ℝ) + q) / 2 ^ 60 - (x + numApprox / denApprox) =
        (q : ℝ) / 2 ^ 60 - ((t60 : ℝ) - fx60) / dfx60 by rw [hnd]; dsimp only [x]; ring]
      have hlo : -(1 / 2 ^ 60) ≤ (q : ℝ) / 2 ^ 60 - ((t60 : ℝ) - fx60) / dfx60 := by
        have h1 : ((t60 : ℝ) - fx60) / dfx60 ≤ ((q : ℝ) + 1) / 2 ^ 60 := by
          rw [div_le_div_iff₀ hdr hS60]; linarith only [hq2_raw]
        rw [add_div] at h1; linarith only [h1]
      have hhi : (q : ℝ) / 2 ^ 60 - ((t60 : ℝ) - fx60) / dfx60 ≤ 0 := by
        rw [sub_nonpos, div_le_div_iff₀ hS60 hdr]; linarith only [hq1_raw]
      exact abs_le.mpr ⟨hlo, by linarith only [hhi]⟩
    · rw [bsel_true]
      have hlt_tf : t60 < fx60 := Eq.mp Nat.blt_eq hblt
      simp only [Nat.sub_eq, nat_div_eq]
      generalize hq_def : (Nat.shiftLeft (fx60 - t60) 60) / dfx60 = q
      obtain ⟨hq1_raw, hq2_raw⟩ := div_bounds_nat (Nat.shiftLeft (fx60 - t60) 60) dfx60 hdfx_pos
      rw [hq_def] at hq1_raw hq2_raw
      have hsh_cast : ((Nat.shiftLeft (fx60 - t60) 60 : ℕ) : ℝ) = ((fx60 : ℝ) - t60) * 2 ^ 60 := by
        rw [nat_shl_eq, Nat.cast_mul, Nat.cast_sub hlt_tf.le, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsh_cast] at hq1_raw hq2_raw
      clear hq_def hsh_cast
      have hnd : numApprox / denApprox = -(((fx60 : ℝ) - t60) / dfx60) := by
        dsimp only [numApprox, denApprox]; field_simp [hS60.ne']; ring
      have hq_div_le : (q : ℝ) / 2 ^ 60 ≤ ((fx60 : ℝ) - t60) / dfx60 := by
        rw [div_le_div_iff₀ hS60 hdr]; linarith only [hq1_raw]
      have hq_le_x60 : q ≤ x60 := by
        have h1 := (abs_le.mp hquotient).1
        change -(P - 2 / 2 ^ 60) ≤ numApprox / denApprox - (exactNewton eStar x - x) at h1
        rw [hnd] at h1
        have hlt_x : (q : ℝ) / 2 ^ 60 < (x60 : ℝ) / 2 ^ 60 := by
          have hx_def : x = (x60 : ℝ) / 2 ^ 60 := rfl
          have hc : (0 : ℝ) ≤ 2 / 2 ^ 60 := by positivity
          linarith only [hq_div_le, h1, hexact_ge43, hP_small, hx_def, hc]
        have hlt_nat : (q : ℝ) < x60 := (div_lt_div_iff_of_pos_right hS60).mp hlt_x
        exact ((Nat.cast_lt (α := ℝ)).mp hlt_nat).le
      rw [Nat.cast_sub hq_le_x60]
      rw [show ((x60 : ℝ) - q) / 2 ^ 60 - (x + numApprox / denApprox) =
        ((fx60 : ℝ) - t60) / dfx60 - (q : ℝ) / 2 ^ 60 by rw [hnd]; dsimp only [x]; ring]
      have hhi : ((fx60 : ℝ) - t60) / dfx60 - (q : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 60 := by
        have h1 : ((fx60 : ℝ) - t60) / dfx60 ≤ ((q : ℝ) + 1) / 2 ^ 60 := by
          rw [div_le_div_iff₀ hdr hS60]; linarith only [hq2_raw]
        rw [add_div] at h1; linarith only [h1]
      exact abs_le.mpr ⟨by linarith only [hq_div_le], hhi⟩
  exact hraw_err

theorem newtonStep60_err {t60 x60 n : ℕ} {eStar Wx D U P : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfIntRealAux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (_hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50) :
    2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P := by
  let x := (x60 : ℝ) / 2 ^ 60
  change 2 / 5 ≤ x at hx_lo
  change x ≤ Wx at hx_hi
  change eStar - D ≤ x at hD_bound
  change x ≤ eStar + U at hU_bound
  let tStar := erfIntRealAux eStar
  have hS60 : (0 : ℝ) < 2 ^ 60 := by positivity
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x ≤ 2 := by linarith
  have hW_le : Wx ^ 2 ≤ 37 / 10 := by nlinarith only [hx_lo, hx_hi, hWx]
  unfold newtonStep60
  dsimp only []
  generalize hw60_def : Nat.shiftRight (Nat.mul x60 x60) 60 = w60
  let w := (w60 : ℝ) / 2 ^ 60
  have hw_bounds : 0 ≤ x ^ 2 - w ∧ x ^ 2 - w ≤ 1 / 2 ^ 60 := by
    obtain ⟨h1R, h2R⟩ := shr_bounds_nat (Nat.mul x60 x60) 60
    rw [hw60_def] at h1R h2R
    simp only [Nat.mul_eq, Nat.cast_mul] at h1R h2R
    have hsq : x ^ 2 = ((x60 : ℝ) * x60) / (2 ^ 60 * 2 ^ 60) := by dsimp only [x]; ring
    dsimp only [w]
    constructor
    · rw [hsq, sub_nonneg, div_le_div_iff₀ hS60 (mul_pos hS60 hS60)]; linarith
    · rw [hsq]
      have : ((x60 : ℝ) * x60) / (2 ^ 60 * 2 ^ 60) - (w60 : ℝ) / 2 ^ 60 =
          ((x60 : ℝ) * x60 - (w60 : ℝ) * 2 ^ 60) / (2 ^ 60 * 2 ^ 60) := by ring
      rw [this, div_le_div_iff₀ (mul_pos hS60 hS60) hS60]; linarith
  clear hw60_def
  have hw0 : 0 ≤ w := by dsimp only [w]; positivity
  have hw_Wx : w ≤ Wx ^ 2 := by
    have : x ^ 2 ≤ Wx ^ 2 := pow_le_pow_left₀ hx0 hx_hi 2
    linarith [hw_bounds.1]
  have hw_37 : w ≤ 37 / 10 := hw_Wx.trans hW_le
  -- Bound dfx60 / 2^60 vs exp(-x^2):
  have hexp_loop := expNeg60Loop_approx (w60 := w60) hn hw_37
  obtain ⟨hq_le, hq_loop⟩ := erfQ60Loop_approx (w60 := w60) hn hw_37
  generalize hdLoop_def : expNeg60Loop w60 n (Nat.shiftLeft 1 60) = dLoop at hexp_loop ⊢
  generalize hqLoop_def : erfQ60Loop w60 n (Nat.shiftLeft 1 60) = qLoop at hq_le hq_loop ⊢
  clear hdLoop_def hqLoop_def
  obtain ⟨hd_err_raw, hd_lb, hd_ge1⟩ :=
    expDerivativeRoundBounds hn hx0 hx_hi hW_le hw0 hw_Wx hw_bounds hexp_loop
  generalize hdfx60_def : B.natMax 1 dLoop = dfx60
  have hdfx_eq : dfx60 = dLoop := by
    rw [← hdfx60_def]
    unfold B.natMax
    cases hb : Nat.blt 1 dLoop
    · rw [bsel_false]
      have : dLoop ≤ 1 := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
      omega
    · rfl
  clear hdfx60_def
  -- Bound fx60 / 2^60 vs erfInt_real_aux x:
  generalize hfx60_def : Nat.shiftRight (Nat.mul x60 qLoop) 60 = fx60
  have hfx_shift : |(fx60 : ℝ) / 2 ^ 60 - x * ((qLoop : ℝ) / 2 ^ 60)| ≤ 1 / 2 ^ 60 := by
    obtain ⟨h1R, h2R⟩ := shr_bounds_nat (Nat.mul x60 qLoop) 60
    rw [hfx60_def] at h1R h2R
    simp only [Nat.mul_eq, Nat.cast_mul] at h1R h2R
    have hp : x * ((qLoop : ℝ) / 2 ^ 60) = ((x60 : ℝ) * qLoop) / (2 ^ 60 * 2 ^ 60) := by
      dsimp only [x]; ring
    rw [hp]
    have hlo : 0 ≤ ((x60 : ℝ) * qLoop) / (2 ^ 60 * 2 ^ 60) - (fx60 : ℝ) / 2 ^ 60 := by
      rw [sub_nonneg, div_le_div_iff₀ hS60 (mul_pos hS60 hS60)]; linarith
    have hhi : ((x60 : ℝ) * qLoop) / (2 ^ 60 * 2 ^ 60) - (fx60 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 60 := by
      rw [show ((x60 : ℝ) * qLoop) / (2 ^ 60 * 2 ^ 60) - (fx60 : ℝ) / 2 ^ 60 =
        ((x60 : ℝ) * qLoop - (fx60 : ℝ) * 2 ^ 60) / (2 ^ 60 * 2 ^ 60) by ring,
        div_le_div_iff₀ (mul_pos hS60 hS60) hS60]
      linarith
    exact abs_le.mpr ⟨by linarith only [hlo, hhi], by linarith only [hlo, hhi]⟩
  clear hfx60_def
  have hfx_err := erfValueRoundError hx_lo hx0 hx2 hw0 hw_Wx hw_bounds hq_le hq_loop hfx_shift
  -- Bound |exactNewton eStar x - x|:
  have hexact_le : exactNewton eStar x ≤ eStar := exactNewton_le (by linarith only [he_lo]) hx0
  have hexact_ge : eStar - max (2 * D ^ 2) (4 * U ^ 2) ≤ exactNewton eStar x := by
    rcases le_total x eStar with hxe | hex
    · have h1 := exactNewton_quad_left hx0 hxe (by linarith only [he_hi])
      have h2 : (eStar - x) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith only [hxe]) (by linarith
        only [hD_bound]) 2
      linarith only [h1, h2, le_max_left (2 * D ^ 2) (4 * U ^ 2)]
    · have h1 := exactNewton_quad_right (by linarith only [he_lo]) hex hx2 (by linarith only
      [hU_bound, hU_hi])
      have h2 : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith only [hex]) (by linarith
        only [hU_bound]) 2
      linarith only [h1, h2, le_max_right (2 * D ^ 2) (4 * U ^ 2)]
  have hstep_abs := exactCorrectionBound he_lo hx2 hD_bound hU_bound hD0 hU0 hU_hi hexact_le
  -- Perturbation of quotient ((t60 - fx60) / dfx60):
  let numApprox := ((t60 : ℝ) - fx60) / 2 ^ 60
  let numExact := tStar - erfIntRealAux x
  let denApprox := (dfx60 : ℝ) / 2 ^ 60
  let denExact := Real.exp (-(x ^ 2))
  have hden_pos : 0 < denApprox := by dsimp only [denApprox]; rw [hdfx_eq]; linarith only [hd_lb]
  have hnum_err : |numApprox - numExact| ≤
      2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 := by
    have hid : numApprox - numExact =
        ((t60 : ℝ) / 2 ^ 60 - tStar) - ((fx60 : ℝ) / 2 ^ 60 - erfIntRealAux x) := by
      dsimp only [numApprox, numExact]; ring
    rw [hid]
    exact (abs_sub _ _).trans (by dsimp only [tStar]; linarith only [ht_err, hfx_err])
  have hquot_err : |numApprox / denApprox - numExact / denExact| ≤ P - 2 / 2 ^ 60 := by
    have hid : numApprox / denApprox - numExact / denExact =
        (numApprox - numExact) / denApprox +
        (numExact / denExact) * ((denExact - denApprox) / denApprox) := by
      have hd1 : denApprox ≠ 0 := hden_pos.ne'
      have hd2 : denExact ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hd1, hd2]; ring
    rw [hid]
    have htri := abs_add_le ((numApprox - numExact) / denApprox)
      ((numExact / denExact) * ((denExact - denApprox) / denApprox))
    rw [abs_div (numApprox - numExact) denApprox, abs_mul,
      abs_div (denExact - denApprox) denApprox, abs_of_pos hden_pos] at htri
    have hinv64 : (denApprox)⁻¹ ≤ 64 := by
      have h1 : (1 / 64 : ℝ) ≤ denApprox := by dsimp only [denApprox]; rwa [hdfx_eq]
      rw [inv_eq_one_div]; exact (one_div_le_one_div_of_le (by norm_num) h1).trans_eq (by norm_num)
    have ht1 : |numApprox - numExact| / denApprox ≤
        64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60) := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul hinv64 hnum_err (abs_nonneg _) (by norm_num)
    have hden_err : |denExact - denApprox| ≤
        (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60 := by
      dsimp only [denApprox, denExact]; rw [hdfx_eq, abs_sub_comm]; exact hd_err_raw
    have ht2 : |numExact / denExact| * (|denExact - denApprox| / denApprox) ≤
        64 * ((D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) := by
      have hd_div : |denExact - denApprox| / denApprox ≤
          64 * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60) := by
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul hinv64 hden_err (abs_nonneg _) (by norm_num)
      calc |numExact / denExact| * (|denExact - denApprox| / denApprox)
          ≤ (D + 2 * U) * (64 * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) :=
            mul_le_mul hstep_abs hd_div (by positivity) (by linarith only [hD0, hU0])
        _ = 64 * ((D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) :=
          by ring
    linarith only [htri, ht1, ht2, hP]
  -- Relate raw / 2^60 to x + numApprox / denApprox:
  have hdfx_pos : 0 < dfx60 := by rw [hdfx_eq]; omega
  generalize htwo60_def : Nat.shiftLeft 2 60 = two60
  generalize hraw_def :
    bsel (Nat.blt t60 fx60)
      (Nat.sub x60 (Nat.div (Nat.shiftLeft (Nat.sub fx60 t60) 60) dfx60))
      (Nat.add x60 (Nat.div (Nat.shiftLeft (Nat.sub t60 fx60) 60) dfx60)) = raw
  have hexact_ge43 := exactNewton_ge_43_100 he_lo hx0 hx2 hU_bound hU0 hU_hi
  have hstep_eq : numExact / denExact = exactNewton eStar x - x := by
    dsimp only [numExact, denExact, tStar]; unfold exactNewton; ring
  have hraw_err : |(raw : ℝ) / 2 ^ 60 - (x + numApprox / denApprox)| ≤ 1 / 2 ^ 60 := by
    rw [hstep_eq] at hquot_err
    exact roundNewtonIncrement hdfx_pos hraw_def hexact_ge43 hP_small hquot_err
  clear hraw_def
  have hne_eq : x + numExact / denExact = exactNewton eStar x := by rw [hstep_eq]; ring
  have hraw_exact : |(raw : ℝ) / 2 ^ 60 - exactNewton eStar x| ≤ P - 1 / 2 ^ 60 := by
    have htri := abs_sub_le ((raw : ℝ) / 2 ^ 60) (x + numApprox / denApprox) (x + numExact /
      denExact)
    have hsub : (x + numApprox / denApprox) - (x + numExact / denExact) =
        numApprox / denApprox - numExact / denExact := by ring
    rw [hsub, hne_eq] at htri
    linarith only [htri, hraw_err, hquot_err]
  have hraw_le_two60 : raw ≤ two60 := by
    have hub : (raw : ℝ) / 2 ^ 60 < 2 := by
      have h1 := (abs_le.mp hraw_exact).2
      have hc : (0 : ℝ) ≤ 1 / 2 ^ 60 := by positivity
      linarith only [h1, hexact_le, he_hi, hP_small, hc]
    have ht : (two60 : ℝ) = 2 * 2 ^ 60 := by
      rw [← htwo60_def, nat_shl_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hlt_R : (raw : ℝ) < two60 := by rw [ht]; linarith [(div_lt_iff₀ hS60).mp hub]
    exact ((Nat.cast_lt (α := ℝ)).mp hlt_R).le
  clear htwo60_def
  have hmin_raw : B.natMin two60 raw = raw := by
    unfold B.natMin
    cases hb : Nat.blt two60 raw
    · rfl
    · have : two60 < raw := Eq.mp Nat.blt_eq hb; omega
  rw [hmin_raw]
  have hc_pos : (0 : ℝ) ≤ 1 / 2 ^ 60 := by positivity
  refine ⟨?_, hraw_exact.trans (by linarith only [hc_pos])⟩
  have hlo := (abs_le.mp hraw_exact).1
  linarith only [hlo, hexact_ge43, hP_small, hc_pos]

private theorem newtonStep60_contract_split {t60 x60 n : ℕ} {eStar Wx D U P D_split D' : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfIntRealAux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50)
    (_hDs_lo : 0 ≤ D_split) (_hDs_hi : D_split ≤ D) (_hDs_191 : D_split ≤ 191 / 100)
    (hWD1 : (Wx / 2) * D_split + D_split ^ 2 / 4 ≤ 1)
    (hWD2 : ((191 / 100 - D_split) / 2) * D + D ^ 2 / 4 ≤ 1)
    (hD'_poly1 : polyQPrim (Wx / 2) D_split + P ≤ D')
    (hD'_poly2 : polyQPrim ((191 / 100 - D_split) / 2) D + P ≤ D')
    (hD'_quad : 4 * U ^ 2 + P ≤ D') :
    2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    eStar - D' ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ≤ eStar + P ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P := by
  obtain ⟨hlo, herr⟩ := newtonStep60_err he_lo he_hi ht_err hn hx_lo hx_hi hWx
    hD_bound hU_bound hD0 hD_hi hU0 hU_hi hP hP_small
  generalize hx'_def : (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 = x' at hlo herr ⊢
  clear hx'_def
  let x := (x60 : ℝ) / 2 ^ 60
  change 2 / 5 ≤ x at hx_lo
  change x ≤ Wx at hx_hi
  change eStar - D ≤ x at hD_bound
  change x ≤ eStar + U at hU_bound
  change |x' - exactNewton eStar x| ≤ P at herr
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x ≤ 2 := by linarith
  have hex_le := exactNewton_le (eStar := eStar) (x := x) (by linarith) hx0
  have h1 := (abs_le.mp herr).1
  have h2 := (abs_le.mp herr).2
  refine ⟨hlo, ?_, by linarith, herr⟩
  rcases le_total x eStar with hxe | hex
  · rcases le_total (eStar - x) D_split with hds | hds
    · have hp := exactNewton_poly_left hx0 hx_hi hxe hds hWD1
      linarith
    · have hx_sub : x ≤ 191 / 100 - D_split := by linarith
      have hp := exactNewton_poly_left hx0 hx_sub hxe (by linarith) hWD2
      linarith
  · have hq := exactNewton_quad_right (by linarith) hex hx2 (by linarith)
    have hsq : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith

private theorem newtonStep60_contract_quad {t60 x60 n : ℕ} {eStar Wx D U P D' : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfIntRealAux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50)
    (hD'_left : 2 * D ^ 2 + P ≤ D') (hD'_quad : 4 * U ^ 2 + P ≤ D') :
    2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    eStar - D' ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ≤ eStar + P ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P := by
  obtain ⟨hlo, herr⟩ := newtonStep60_err he_lo he_hi ht_err hn hx_lo hx_hi hWx
    hD_bound hU_bound hD0 hD_hi hU0 hU_hi hP hP_small
  generalize hx'_def : (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 = x' at hlo herr ⊢
  clear hx'_def
  let x := (x60 : ℝ) / 2 ^ 60
  change 2 / 5 ≤ x at hx_lo
  change x ≤ Wx at hx_hi
  change eStar - D ≤ x at hD_bound
  change x ≤ eStar + U at hU_bound
  change |x' - exactNewton eStar x| ≤ P at herr
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x ≤ 2 := by linarith
  have hex_le := exactNewton_le (eStar := eStar) (x := x) (by linarith) hx0
  have h1 := (abs_le.mp herr).1
  have h2 := (abs_le.mp herr).2
  refine ⟨hlo, ?_, by linarith, herr⟩
  rcases le_total x eStar with hxe | hex
  · have hp := exactNewton_quad_left hx0 hxe (by linarith)
    have hsq : (eStar - x) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  · have hq := exactNewton_quad_right (by linarith) hex hx2 (by linarith)
    have hsq : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith

/-! ## 5. 8-Step Accuracy of `newtonErfGuess96` & `YValLeft_ok_invV_near_collar` -/

/-- Rounding the target ball to 60-bit fixed point changes the value by at most two ulps. -/
private theorem roundNewtonTarget {tB : B} {eStar : ℝ} (htB_R : tB.R = 0)
    (htStar_lo : 442 / 1000 ≤ erfIntRealAux eStar)
    (htStar_hi : erfIntRealAux eStar ≤ 8794 / 10000)
    (htB_err : |tB.mid - erfIntRealAux eStar| ≤ 1 / 2 ^ 64) :
    |(B.natMin (Nat.shiftLeft 2 60) (Nat.shiftRight (B.loNat tB) 36) : ℝ) / 2 ^ 60 -
      erfIntRealAux eStar| ≤ 2 / 2 ^ 60 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hS60 : (0 : ℝ) < 2 ^ 60 := by positivity
  have htB_mid_lo : 441 / 1000 ≤ tB.mid := by
    have h1 := (abs_le.mp htB_err).1
    have hc : (1 : ℝ) / 2 ^ 64 ≤ 1 / 1000 := by norm_num
    linarith
  have htB_mid_hi : tB.mid ≤ 881 / 1000 := by
    have h1 := (abs_le.mp htB_err).2
    have hc : (1 : ℝ) / 2 ^ 64 ≤ 1 / 1000 := by norm_num
    linarith
  have hcO_le : B.cO ≤ tB.M := by
    have h1 : 0 ≤ ((tB.M : ℝ) - 2 ^ 192) / 2 ^ 96 := by unfold B.mid at htB_mid_lo; linarith
    have h2 : (B.cO : ℝ) ≤ tB.M := by
      rw [cO_eq]; linarith [(le_div_iff₀ hS).mp h1]
    exact (Nat.cast_le (α := ℝ)).mp h2
  have hloNat_mid : (B.loNat tB : ℝ) / 2 ^ 96 = tB.mid := by
    unfold B.loNat B.mid
    rw [htB_R, Nat.add_eq, Nat.add_zero, Nat.sub_eq, Nat.cast_sub hcO_le, cO_eq]
  generalize hq60_def : Nat.shiftRight (B.loNat tB) 36 = q60
  have hq60_approx : 0 ≤ tB.mid - (q60 : ℝ) / 2 ^ 60 ∧ tB.mid - (q60 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 60 :=
    by
    obtain ⟨h1R, h2R⟩ := shr_bounds_nat (B.loNat tB) 36
    rw [hq60_def] at h1R h2R
    rw [← hloNat_mid, show (2 : ℝ) ^ 96 = 2 ^ 36 * 2 ^ 60 by norm_num]
    constructor
    · rw [sub_nonneg, div_le_div_iff₀ hS60 (by positivity)]; linarith
    · rw [show (B.loNat tB : ℝ) / (2 ^ 36 * 2 ^ 60) - (q60 : ℝ) / 2 ^ 60 =
        ((B.loNat tB : ℝ) - (q60 : ℝ) * 2 ^ 36) / (2 ^ 36 * 2 ^ 60) by ring,
        div_le_div_iff₀ (by positivity) hS60]
      linarith
  clear hq60_def
  have hq60_lt_two60 : q60 ≤ Nat.shiftLeft 2 60 := by
    have h1 : (q60 : ℝ) / 2 ^ 60 < 2 := by linarith [hq60_approx.1]
    have h2 : ((Nat.shiftLeft 2 60 : ℕ) : ℝ) = 2 * 2 ^ 60 := by
      rw [nat_shl_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h3 : (q60 : ℝ) < Nat.shiftLeft 2 60 := by rw [h2]; linarith [(div_lt_iff₀ hS60).mp h1]
    exact ((Nat.cast_lt (α := ℝ)).mp h3).le
  generalize ht60_def : B.natMin (Nat.shiftLeft 2 60) q60 = t60
  have ht60_eq : t60 = q60 := by
    rw [← ht60_def]
    unfold B.natMin
    cases hb : Nat.blt (Nat.shiftLeft 2 60) q60
    · rfl
    · have : Nat.shiftLeft 2 60 < q60 := Eq.mp Nat.blt_eq hb; omega
  clear ht60_def
  have ht_err : |(t60 : ℝ) / 2 ^ 60 - erfIntRealAux eStar| ≤ 2 / 2 ^ 60 := by
    rw [ht60_eq]
    have h1 := abs_sub_le ((q60 : ℝ) / 2 ^ 60) tB.mid (erfIntRealAux eStar)
    have h2 : |(q60 : ℝ) / 2 ^ 60 - tB.mid| ≤ 1 / 2 ^ 60 :=
      abs_le.mpr ⟨by linarith [hq60_approx.2], by linarith [hq60_approx.1]⟩
    have hc : (1 : ℝ) / 2 ^ 64 ≤ 1 / 2 ^ 60 := by norm_num
    linarith
  exact ht_err

theorem newtonErfGuess96_acc {tB : B} {eStar : ℝ}
    (htB_R : tB.R = 0)
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (htStar_lo : 442 / 1000 ≤ erfIntRealAux eStar)
    (htStar_hi : erfIntRealAux eStar ≤ 8794 / 10000)
    (htB_err : |tB.mid - erfIntRealAux eStar| ≤ 1 / 2 ^ 64) :
    |(newtonErfGuess96 tB : ℝ) / 2 ^ 96 - eStar| ≤ 3 / 2 ^ 45 := by
  unfold newtonErfGuess96
  dsimp only []
  have ht_err := roundNewtonTarget htB_R htStar_lo htStar_hi htB_err
  generalize ht60_def : B.natMin (Nat.shiftLeft 2 60) (Nat.shiftRight (B.loNat tB) 36) =
    t60 at ht_err ⊢
  clear ht60_def
  -- Initial iterate x0 = t60 / 2^60 bounds:
  have hx0_lo : 2 / 5 ≤ (t60 : ℝ) / 2 ^ 60 := by
    have h1 := (abs_le.mp ht_err).1
    have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 1000 := by norm_num
    linarith
  have hx0_hi : (t60 : ℝ) / 2 ^ 60 ≤ 89 / 100 := by
    have h1 := (abs_le.mp ht_err).2
    have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 1000 := by norm_num
    linarith
  have hx0_U : (t60 : ℝ) / 2 ^ 60 ≤ eStar + 0 := by
    have hsub := sub_erfInt_mono he_lo
    have h47 := erfInt_47_100_bounds.2
    have herr := (abs_le.mp ht_err).2
    have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 1000 := by norm_num
    linarith
  have hx0_D : eStar - 104 / 100 ≤ (t60 : ℝ) / 2 ^ 60 := by
    have hsub := sub_erfInt_mono he_hi
    have h191 := erfInt_191_100_gt
    have herr := (abs_le.mp ht_err).1
    have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 10000 := by norm_num
    linarith
  -- Step 1: n = 12, Wx = 89/100, D = 104/100, U = 0, Ds = 104/100 -> D1 = 70/100, U1 = 1/10^6
  have hstep1 := newtonStep60_contract_split
    (t60 := t60) (x60 := t60) (n := 12)
    (Wx := 89 / 100) (D := 104 / 100) (U := 0) (P := 1 / 10 ^ 6)
    (D_split := 104 / 100) (D' := 70 / 100)
    he_lo he_hi ht_err (by omega) hx0_lo hx0_hi (by norm_num) hx0_D hx0_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx1_def : newtonStep60 t60 t60 12 = x1 at hstep1 ⊢
  clear hx1_def
  obtain ⟨hx1_lo, hx1_D, hx1_U, hx1_err⟩ := hstep1
  have hx1_Wx : (x1 : ℝ) / 2 ^ 60 ≤ 29 / 20 := by
    let x0 := (t60 : ℝ) / 2 ^ 60
    have hx0_le_e : x0 ≤ eStar := by dsimp only [x0]; linarith
    have hnum_ub : erfIntRealAux eStar - erfIntRealAux x0 ≤ 21 / 100 := by
      have hsub := sub_erfInt_mono hx0_hi
      have h89 := erfInt_89_100_gt
      have herr := (abs_le.mp ht_err).1
      have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 100 := by norm_num
      dsimp only [x0]; linarith
    have hden_lb : (2 / 5 : ℝ) ≤ Real.exp (-(x0 ^ 2)) := by
      have hx0_sq : x0 ^ 2 ≤ 4 / 5 := by dsimp only [x0]; nlinarith [hx0_lo, hx0_hi]
      have h1 : 1 - x0 ^ 2 / 4 ≤ Real.exp (-(x0 ^ 2) / 4) := by
        linarith [Real.add_one_le_exp (-(x0 ^ 2) / 4)]
      have hpow := pow_le_pow_left₀ (by norm_num) ((by linarith : (4 / 5 : ℝ) ≤ 1 - x0 ^ 2 /
        4).trans h1) 4
      have hexp : (Real.exp (-(x0 ^ 2) / 4)) ^ 4 = Real.exp (-(x0 ^ 2)) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      exact (by norm_num : (2 / 5 : ℝ) ≤ (4 / 5 : ℝ) ^ 4).trans (hpow.trans_eq hexp)
    have hex_ub : exactNewton eStar x0 ≤ 283 / 200 := by
      unfold exactNewton
      have hdiv : (erfIntRealAux eStar - erfIntRealAux x0) / Real.exp (-(x0 ^ 2)) ≤
          (21 / 100) / (2 / 5) := by
        rw [div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
        nlinarith [Real.exp_pos (-(x0 ^ 2))]
      dsimp only [x0] at hdiv ⊢; linarith [hx0_hi]
    have herr1 := (abs_le.mp hx1_err).2
    have hc : (1 : ℝ) / 10 ^ 6 ≤ 1 / 100 := by norm_num
    dsimp only [x0] at hex_ub
    linarith
  -- Step 2: n = 12, Wx = 29/20, D = 70/100, U = 1/10^6, Ds = 55/100 -> D2 = 45/100, U2 = 1/1000
  have hstep2 := newtonStep60_contract_split
    (t60 := t60) (x60 := x1) (n := 12)
    (Wx := 29 / 20) (D := 70 / 100) (U := 1 / 10 ^ 6) (P := 1 / 1000)
    (D_split := 55 / 100) (D' := 45 / 100)
    he_lo he_hi ht_err (by omega) hx1_lo hx1_Wx (by norm_num) hx1_D hx1_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx2_def : newtonStep60 t60 x1 12 = x2 at hstep2 ⊢
  clear hx2_def
  obtain ⟨hx2_lo, hx2_D, hx2_U, _⟩ := hstep2
  -- Step 3: n = 16, Wx = 192/100, D = 45/100, U = 1/1000, Ds = 35/100 -> D3 = 24/100, U3 = 21/10000
  have hstep3 := newtonStep60_contract_split
    (t60 := t60) (x60 := x2) (n := 16)
    (Wx := 192 / 100) (D := 45 / 100) (U := 1 / 1000) (P := 21 / 10000)
    (D_split := 35 / 100) (D' := 24 / 100)
    he_lo he_hi ht_err (by omega) hx2_lo (by linarith) (le_rfl) hx2_D hx2_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx3_def : newtonStep60 t60 x2 16 = x3 at hstep3 ⊢
  clear hx3_def
  obtain ⟨hx3_lo, hx3_D, hx3_U, _⟩ := hstep3
  -- Step 4: n = 20, Wx = 192/100, D = 24/100, U = 21/10000, Ds = 19/100 -> D4 = 84/1000, U4 =
  -- 3/10^6
  have hstep4 := newtonStep60_contract_split
    (t60 := t60) (x60 := x3) (n := 20)
    (Wx := 192 / 100) (D := 24 / 100) (U := 21 / 10000) (P := 3 / 10 ^ 6)
    (D_split := 19 / 100) (D' := 84 / 1000)
    he_lo he_hi ht_err (by omega) hx3_lo (by linarith) (le_rfl) hx3_D hx3_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx4_def : newtonStep60 t60 x3 20 = x4 at hstep4 ⊢
  clear hx4_def
  obtain ⟨hx4_lo, hx4_D, hx4_U, _⟩ := hstep4
  have hx4_Wx : (x4 : ℝ) / 2 ^ 60 ≤ 192 / 100 := by
    have hc : (3 : ℝ) / 10 ^ 6 ≤ 1 / 100 := by norm_num
    linarith
  -- Step 5: n = 24, Wx = 192/100, D = 84/1000, U = 3/10^6, Ds = 70/1000 -> D5 = 122/10000, U5 =
  -- 2/10^9
  have hstep5 := newtonStep60_contract_split
    (t60 := t60) (x60 := x4) (n := 24)
    (Wx := 192 / 100) (D := 84 / 1000) (U := 3 / 10 ^ 6) (P := 2 / 10 ^ 9)
    (D_split := 70 / 1000) (D' := 122 / 10000)
    he_lo he_hi ht_err (by omega) hx4_lo hx4_Wx (le_rfl) hx4_D hx4_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx5_def : newtonStep60 t60 x4 24 = x5 at hstep5 ⊢
  clear hx5_def
  obtain ⟨hx5_lo, hx5_D, hx5_U, _⟩ := hstep5
  have hx5_Wx : (x5 : ℝ) / 2 ^ 60 ≤ 192 / 100 := by
    have hc : (2 : ℝ) / 10 ^ 9 ≤ 1 / 100 := by norm_num
    linarith
  -- Step 6: n = 28, Wx = 192/100, D = 122/10000, U = 2/10^9 -> D6 = 30/100000, U6 = 5/10^13
  have hstep6 := newtonStep60_contract_quad
    (t60 := t60) (x60 := x5) (n := 28)
    (Wx := 192 / 100) (D := 122 / 10000) (U := 2 / 10 ^ 9) (P := 5 / 10 ^ 13) (D' := 30 / 100000)
    he_lo he_hi ht_err (by omega) hx5_lo hx5_Wx (le_rfl) hx5_D hx5_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num)
  generalize hx6_def : newtonStep60 t60 x5 28 = x6 at hstep6 ⊢
  clear hx6_def
  obtain ⟨hx6_lo, hx6_D, hx6_U, _⟩ := hstep6
  have hx6_Wx : (x6 : ℝ) / 2 ^ 60 ≤ 192 / 100 := by
    have hc : (5 : ℝ) / 10 ^ 13 ≤ 1 / 100 := by norm_num
    linarith
  -- Step 7: n = 30, Wx = 192/100, D = 30/100000, U = 5/10^13 -> D7 = 181/10^9, U7 = 2/10^14
  have hstep7 := newtonStep60_contract_quad
    (t60 := t60) (x60 := x6) (n := 30)
    (Wx := 192 / 100) (D := 30 / 100000) (U := 5 / 10 ^ 13) (P := 2 / 10 ^ 14) (D' := 181 / 10 ^ 9)
    he_lo he_hi ht_err (by omega) hx6_lo hx6_Wx (le_rfl) hx6_D hx6_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num)
  generalize hx7_def : newtonStep60 t60 x6 30 = x7 at hstep7 ⊢
  clear hx7_def
  obtain ⟨hx7_lo, hx7_D, hx7_U, _⟩ := hstep7
  have hx7_Wx : (x7 : ℝ) / 2 ^ 60 ≤ 192 / 100 := by
    have hc : (2 : ℝ) / 10 ^ 14 ≤ 1 / 100 := by norm_num
    linarith
  -- Step 8: n = 31, Wx = 192/100, D = 181/10^9, U = 2/10^14 -> D8 = 3/2^45, P8 = 11/10^15
  have hstep8 := newtonStep60_contract_quad
    (t60 := t60) (x60 := x7) (n := 31)
    (Wx := 192 / 100) (D := 181 / 10 ^ 9) (U := 2 / 10 ^ 14) (P := 11 / 10 ^ 15) (D' := 3 / 2 ^ 45)
    he_lo he_hi ht_err (by omega) hx7_lo hx7_Wx (le_rfl) hx7_D hx7_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num)
  generalize hx8_def : newtonStep60 t60 x7 31 = x8 at hstep8 ⊢
  clear hx8_def
  obtain ⟨_, hx8_D, hx8_U, _⟩ := hstep8
  have hsh8 : ((Nat.shiftLeft x8 36 : ℕ) : ℝ) / 2 ^ 96 = (x8 : ℝ) / 2 ^ 60 := by
    rw [nat_shl_eq, Nat.cast_mul]; push_cast; ring
  rw [hsh8]
  have hc8 : (11 : ℝ) / 10 ^ 15 ≤ 3 / 2 ^ 45 := by norm_num
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def halfSqrtPiB : B := B.div B.fastSqrtPi B.two

private theorem halfSqrtPiB_props :
    halfSqrtPiB.ok = true ∧
    Nat.blt halfSqrtPiB.R (Nat.shiftLeft 1 26) = true ∧
    B.le B.zero halfSqrtPiB = true ∧
    B.le halfSqrtPiB B.one = true := by
  decide +kernel

private theorem erfInt_diff_ge_div_52 {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 192 / 100) :
    (b - a) / 52 ≤ erfIntRealAux b - erfIntRealAux a := by
  let g : ℝ → ℝ := fun s => erfIntRealAux s - s / 52
  have hg : ∀ s : ℝ, HasDerivAt g (Real.exp (-(s ^ 2)) - 1 / 52) s :=
    fun s => (erfInt_hasDerivAt s).sub ((hasDerivAt_id s).div_const 52)
  have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hab
    (fun s _ => (hg s).continuousAt.continuousWithinAt)
    (fun s hs _ => ⟨_, hg s, by
      have hs_sq : s ^ 2 ≤ 37 / 10 := by nlinarith [ha, hs.1, hs.2, hb]
      have h1 : 1 - s ^ 2 / 32 ≤ Real.exp (-(s ^ 2) / 32) := by
        linarith [Real.add_one_le_exp (-(s ^ 2) / 32)]
      have hpow := pow_le_pow_left₀ (by norm_num)
        ((by linarith : (283 / 320 : ℝ) ≤ 1 - s ^ 2 / 32).trans h1) 32
      have hexp : (Real.exp (-(s ^ 2) / 32)) ^ 32 = Real.exp (-(s ^ 2)) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      have hlb := (by norm_num : (1 / 52 : ℝ) ≤ (283 / 320 : ℝ) ^ 32).trans (hpow.trans_eq hexp)
      linarith⟩)
  dsimp only [g] at hle
  linarith

theorem B_max_rad_zero {a b : B} (haR : a.R = 0) (hbR : b.R = 0) :
    (B.max a b).ok = band a.ok b.ok ∧
    (B.max a b).R = 2 ∧
    (B.max a b).mid = max a.mid b.mid := by
  have hsh : Nat.add a.R b.R = 0 := by rw [haR, hbR]
  have hm1 : B.natMax (Nat.add a.M b.R) (Nat.add b.M a.R) = B.natMax a.M b.M := by
    rw [haR, hbR]; rfl
  have hm2 : B.natMax (Nat.add a.M a.R) (Nat.add b.M b.R) = B.natMax a.M b.M := by
    rw [haR, hbR]; rfl
  unfold B.max B.maxR
  rw [hm1, hm2, hsh]
  unfold B.fromShifted B.mid
  generalize hm_def : B.natMax a.M b.M = m
  have hdiv : (m + m) / 2 = m := by omega
  simp only [Nat.add_eq, Nat.sub_eq, Nat.add_zero, Nat.sub_zero, Nat.zero_sub,
    Nat.sub_self, nat_shr_eq, pow_one, hdiv, Nat.zero_div]
  refine ⟨trivial, trivial, ?_⟩
  rw [← hm_def]
  unfold B.natMax
  cases hb : Nat.blt a.M b.M
  · have hle : b.M ≤ a.M := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
    have hleR : (b.M : ℝ) ≤ a.M := by exact_mod_cast hle
    rw [bsel_false, max_eq_left (div_le_div_of_nonneg_right (by linarith) (by positivity))]
  · have hlt : a.M < b.M := Eq.mp Nat.blt_eq hb
    have hleR : (a.M : ℝ) ≤ b.M := by exact_mod_cast hlt.le
    rw [bsel_true, max_eq_right (div_le_div_of_nonneg_right (by linarith) (by positivity))]

theorem B_min_rad_zero {a b : B} (haR : a.R = 0) (hbR : b.R = 0) :
    (B.min a b).ok = band a.ok b.ok ∧
    (B.min a b).R = 2 ∧
    (B.min a b).mid = min a.mid b.mid := by
  have hsh : Nat.add a.R b.R = 0 := by rw [haR, hbR]
  have hm1 : B.natMin (Nat.add a.M b.R) (Nat.add b.M a.R) = B.natMin a.M b.M := by
    rw [haR, hbR]; rfl
  have hm2 : B.natMin (Nat.add a.M a.R) (Nat.add b.M b.R) = B.natMin a.M b.M := by
    rw [haR, hbR]; rfl
  unfold B.min B.minR
  rw [hm1, hm2, hsh]
  unfold B.fromShifted B.mid
  generalize hm_def : B.natMin a.M b.M = m
  have hdiv : (m + m) / 2 = m := by omega
  simp only [Nat.add_eq, Nat.sub_eq, Nat.add_zero, Nat.sub_zero, Nat.zero_sub,
    Nat.sub_self, nat_shr_eq, pow_one, hdiv, Nat.zero_div]
  refine ⟨trivial, trivial, ?_⟩
  rw [← hm_def]
  unfold B.natMin
  cases hb : Nat.blt a.M b.M
  · have hle : b.M ≤ a.M := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
    have hleR : (b.M : ℝ) ≤ a.M := by exact_mod_cast hle
    rw [bsel_false, min_eq_right (div_le_div_of_nonneg_right (by linarith) (by positivity))]
  · have hlt : a.M < b.M := Eq.mp Nat.blt_eq hb
    have hleR : (a.M : ℝ) ≤ b.M := by exact_mod_cast hlt.le
    rw [bsel_true, min_eq_left (div_le_div_of_nonneg_right (by linarith) (by positivity))]

private theorem erfcinv2cStep_eq_narrow {T : B} {g1 g2 pad mLo mHi : ℕ} {eLo eHi : B}
    (hT_ok : T.ok = true)
    (hnarrow : Nat.blt (Nat.shiftLeft 1 50) T.R = false)
    (hpad : Nat.shiftLeft 1 54 = pad)
    (hmLo : B.natMax B.cO (Nat.sub (Nat.add B.cO g1) pad) = mLo)
    (hmHi : B.natMin (Nat.add B.cO (Nat.shiftLeft B.cS 1)) (Nat.add (Nat.add B.cO g1) pad) = mHi)
    (heLo : (⟨mLo, 0, true⟩ : B) = eLo)
    (heHi : (⟨mHi, 0, true⟩ : B) = eHi) :
    erfcinv2cStep T g1 g2 =
      B.hull ⟨mLo, 0, erfcinv2cOk T eLo eHi⟩ ⟨mHi, 0, erfcinv2cOk T eLo eHi⟩ := by
  unfold erfcinv2cStep
  generalize erfcinv2cOk T = okFn
  generalize B.cO = cO_n at hmLo hmHi ⊢
  generalize B.cS = cS_n at hmHi ⊢
  dsimp only []
  rw [hnarrow, bsel_false, bsel_true, hT_ok, hpad, hmLo, hmHi, heLo, heHi]

private theorem natMax_cO_sub_pad_aux {cO_n g1 pad : ℕ} (hle : pad ≤ g1) :
    B.natMax cO_n (Nat.sub (Nat.add cO_n g1) pad) = cO_n + g1 - pad := by
  unfold B.natMax; simp only [Nat.add_eq, Nat.sub_eq]
  cases hb : Nat.blt cO_n (cO_n + g1 - pad)
  · rw [bsel_false]
    have : cO_n + g1 - pad ≤ cO_n := Nat.le_of_not_lt (fun h => by
      rw [Nat.blt_eq.mpr h] at hb
      cases hb)
    omega
  · rfl

private theorem natMin_cO_twoS_add_pad_aux {cO_n cS_n g1 pad : ℕ} (hle : g1 + pad ≤ 2 * cS_n) :
    B.natMin (Nat.add cO_n (Nat.shiftLeft cS_n 1)) (Nat.add (Nat.add cO_n g1) pad) =
      cO_n + g1 + pad := by
  have hsh2 : Nat.shiftLeft cS_n 1 = 2 * cS_n := by rw [nat_shl_eq]; ring
  simp only [Nat.add_eq, hsh2]
  unfold B.natMin
  cases hb : Nat.blt (cO_n + 2 * cS_n) (cO_n + g1 + pad)
  · rfl
  · have : cO_n + 2 * cS_n < cO_n + g1 + pad := Eq.mp Nat.blt_eq hb; omega

private theorem hull_mk_eq_of_ok {mLo mHi : ℕ} {eLo eHi : B} {k : Bool}
    (hk : k = true) (heLo : (⟨mLo, 0, true⟩ : B) = eLo) (heHi : (⟨mHi, 0, true⟩ : B) = eHi) :
    B.hull ⟨mLo, 0, k⟩ ⟨mHi, 0, k⟩ = B.hull eLo eHi := by
  subst hk; subst heLo; subst heHi; rfl

private theorem collar_target_ok_rad {p : B}
    (hp_ok : p.ok = true) (hp_R : p.R = 0)
    (hp_lo : 1 / 256 - 2 / 2 ^ 96 ≤ p.mid)
    (hp_hi : p.mid ≤ 1 / 4 + 2 / 2 ^ 96) :
    (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).ok = true ∧
    (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).rad ≤ 1 / 2 ^ 68 ∧
    Bmem (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p)))
      ((Real.sqrt Real.pi / 2) * (1 - 2 * p.mid)) := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hc_296 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
  have hp_rad : p.rad = 0 := by unfold B.rad; rw [hp_R]; simp
  have hp_mem : Bmem p p.mid := Bmem_mid_of_rad_zero
  have hc_lo3 : 3 / 1024 ≤ p.mid := by linarith
  have hc_hi2 : p.mid ≤ 1 / 2 := by linarith
  have hk_ok : halfSqrtPiB.ok = true := halfSqrtPiB_props.1
  have hk_blt : Nat.blt halfSqrtPiB.R (Nat.shiftLeft 1 26) = true := halfSqrtPiB_props.2.1
  have hmem_k : Bmem halfSqrtPiB (Real.sqrt Real.pi / 2) := by
    unfold halfSqrtPiB; rw [B.fastSqrtPi_eq]; exact Bmem_div Bmem_sqrtPi Bmem_two
  have hk_rad : halfSqrtPiB.rad ≤ 1 / 2 ^ 70 := by
    have hlt := Eq.mp Nat.blt_eq hk_blt
    have hR : (halfSqrtPiB.R : ℝ) ≤ 2 ^ 26 := by
      have hc := (Nat.cast_le (α := ℝ)).mpr hlt.le
      rw [nat_shl_eq] at hc; push_cast at hc; linarith
    unfold B.rad
    calc (halfSqrtPiB.R : ℝ) / 2 ^ 96 ≤ 2 ^ 26 / 2 ^ 96 := div_le_div_of_nonneg_right hR hS.le
      _ = 1 / 2 ^ 70 := by norm_num
  have hk_abs : |halfSqrtPiB.mid| + halfSqrtPiB.rad ≤ 2 := by
    have hin := hmem_k hk_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add halfSqrtPiB.mid (Real.sqrt Real.pi / 2)
    have habs : |Real.sqrt Real.pi / 2| = Real.sqrt Real.pi / 2 := abs_of_nonneg (by positivity)
    rw [habs] at htri
    have hsp : Real.sqrt Real.pi / 2 ≤ 1 := by
      have hpi4 : Real.pi ≤ 2 ^ 2 := by linarith [Real.pi_lt_d20]
      have hsp2 : Real.sqrt Real.pi ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt hpi4
      linarith
    have hc_kr : (1 : ℝ) / 2 ^ 70 ≤ 1 / 4 := by norm_num
    linarith
  have h2_mid : B.two.mid = 2 ∧ B.two.rad = 0 := by
    have hlb := B.two_exact.2.1; have hub := B.two_exact.2.2
    unfold B.lbOf at hlb; unfold B.ubOf at hub
    constructor <;> linarith
  have hp_abs : |p.mid| + p.rad ≤ 1 := by
    rw [hp_rad, abs_of_nonneg (by linarith)]; linarith
  obtain ⟨hp2_ok, hp2_rad⟩ := B_mul_ok_rad (a := B.two) (b := p) (A := 2) (K := 1)
    (by rw [h2_mid.1, h2_mid.2]; norm_num) hp_abs (by norm_num) (by norm_num)
  rw [B.two_exact.1, hp_ok] at hp2_ok; simp only [band] at hp2_ok
  rw [hp_rad, h2_mid.2] at hp2_rad
  have hp2_rad' : (B.mul B.two p).rad ≤ 4 / 2 ^ 96 := by linarith
  have hp2_mem : Bmem (B.mul B.two p) (2 * p.mid) := Bmem_mul Bmem_two hp_mem
  have hp2_mid_le : |(B.mul B.two p).mid| ≤ 2 := by
    have hin := hp2_mem hp2_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add (B.mul B.two p).mid (2 * p.mid)
    have habs : |2 * p.mid| = 2 * p.mid := abs_of_nonneg (by linarith)
    rw [habs] at htri
    have hc4 : (4 : ℝ) / 2 ^ 96 ≤ 1 / 4 := by norm_num
    linarith
  have h1_mid : B.one.mid = 1 ∧ B.one.rad = 0 := by
    have hlb := B.one_exact.2.1; have hub := B.one_exact.2.2
    unfold B.lbOf at hlb; unfold B.ubOf at hub
    constructor <;> linarith
  obtain ⟨hs_ok, hs_rad⟩ := B_sub_ok_rad (a := B.one) (b := B.mul B.two p)
    (by linarith) (by rw [h1_mid.1]; linarith [abs_one_sub_le (B.mul B.two p).mid])
  rw [B.one_exact.1, hp2_ok] at hs_ok; simp only [band] at hs_ok
  rw [h1_mid.2, zero_add] at hs_rad
  have hs_mem : Bmem (B.sub B.one (B.mul B.two p)) (1 - 2 * p.mid) := Bmem_sub Bmem_one hp2_mem
  have hs_abs : |(B.sub B.one (B.mul B.two p)).mid| + (B.sub B.one (B.mul B.two p)).rad ≤ 2 := by
    have hin := hs_mem hs_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add (B.sub B.one (B.mul B.two p)).mid (1 - 2 * p.mid)
    have habs : |1 - 2 * p.mid| = 1 - 2 * p.mid := abs_of_nonneg (by linarith)
    rw [habs] at htri
    have hc4 : (4 : ℝ) / 2 ^ 96 ≤ 1 / 8 := by norm_num
    linarith
  obtain ⟨hT_ok, hT_rad_raw⟩ := B_mul_ok_rad (a := halfSqrtPiB) (b := B.sub B.one (B.mul B.two p))
    hk_abs hs_abs (by norm_num) (by norm_num)
  rw [hk_ok, hs_ok] at hT_ok; simp only [band] at hT_ok
  have hT_rad : (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).rad ≤ 1 / 2 ^ 68 := by
    rw [hs_rad] at hT_rad_raw
    have hc : 2 * ((4 : ℝ) / 2 ^ 96) + 2 * (1 / 2 ^ 70) + 4 / 2 ^ 96 ≤ 1 / 2 ^ 68 := by norm_num
    linarith only [hT_rad_raw, hp2_rad', hk_rad, hc]
  exact ⟨hT_ok, hT_rad, Bmem_mul hmem_k hs_mem⟩

private theorem collar_tLo_narrow_acc {T : B} {eStar tStar : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_lo : 442 / 1000 ≤ tStar) (ht_hi : tStar ≤ 8794 / 10000)
    (ht_spec : erfIntRealAux eStar = tStar)
    (hT_ok : T.ok = true) (hT_rad : T.rad ≤ 1 / 2 ^ 68) (hT_mem : Bmem T tStar) :
    Nat.blt (Nat.shiftLeft 1 50) T.R = false ∧
    T.lowerBall.ok = true ∧ T.lowerBall.R = 0 ∧ T.lowerBall.mid = T.mid - T.rad ∧
    T.upperBall.ok = true ∧ T.upperBall.R = 0 ∧ T.upperBall.mid = T.mid + T.rad ∧
    |(newtonErfGuess96 T.lowerBall : ℝ) / 2 ^ 96 - eStar| ≤ 3 / 2 ^ 45 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hT_in : |tStar - T.mid| ≤ T.rad := hT_mem hT_ok
  have hT_narrow : Nat.blt (Nat.shiftLeft 1 50) T.R = false := by
    have hR : (T.R : ℝ) ≤ 2 ^ 28 := by
      have : (T.R : ℝ) / 2 ^ 96 ≤ 2 ^ 28 / 2 ^ 96 := by
        unfold B.rad at hT_rad; exact hT_rad.trans (by norm_num)
      exact (div_le_div_iff_of_pos_right hS).mp this
    have hlt50_R : (T.R : ℝ) < ((Nat.shiftLeft 1 50 : ℕ) : ℝ) := by
      rw [nat_shl_eq, Nat.cast_mul, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
      have : (2 : ℝ) ^ 28 < 1 * 2 ^ 50 := by norm_num
      linarith
    have hlt50 : T.R < Nat.shiftLeft 1 50 := (Nat.cast_lt (α := ℝ)).mp hlt50_R
    cases hb : Nat.blt (Nat.shiftLeft 1 50) T.R
    · rfl
    · exfalso; exact lt_asymm hlt50 (Eq.mp Nat.blt_eq hb)
  have hTR_le_TM : T.R ≤ T.M := by
    have hc_tr : (1 : ℝ) / 2 ^ 68 ≤ 1 / 10 := by norm_num
    have hmid_pos : 0 ≤ T.mid - T.rad := by linarith [(abs_le.mp hT_in).2]
    unfold B.mid B.rad at hmid_pos
    have : 0 ≤ ((T.M : ℝ) - 2 ^ 192 - T.R) / 2 ^ 96 := by linarith
    have hnum := (le_div_iff₀ hS).mp this
    have hc_192 : (0 : ℝ) ≤ 2 ^ 192 := by positivity
    have hR : (T.R : ℝ) ≤ T.M := by linarith
    exact (Nat.cast_le (α := ℝ)).mp hR
  have htLo_R : T.lowerBall.R = 0 := Nat.sub_eq_zero_of_le hTR_le_TM
  have htLo_mid : T.lowerBall.mid = T.mid - T.rad := by
    unfold B.lowerBall B.mid B.rad
    simp only [Nat.sub_eq, Nat.cast_sub hTR_le_TM]; ring
  have htHi_mid : T.upperBall.mid = T.mid + T.rad := by
    unfold B.upperBall B.mid B.rad
    simp only [Nat.add_eq, Nat.cast_add]; ring
  have htLo_err : |T.lowerBall.mid - erfIntRealAux eStar| ≤ 1 / 2 ^ 64 := by
    rw [htLo_mid, ht_spec]
    have h1 := (abs_le.mp hT_in).1; have h2 := (abs_le.mp hT_in).2
    have hr0 : 0 ≤ T.rad := B_rad_nonneg T
    have hc_64 : 2 * ((1 : ℝ) / 2 ^ 68) ≤ 1 / 2 ^ 64 := by norm_num
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hg1_acc := newtonErfGuess96_acc htLo_R he_lo he_hi
    (ht_spec.symm ▸ ht_lo) (ht_spec.symm ▸ ht_hi) htLo_err
  exact ⟨hT_narrow, hT_ok, htLo_R, htLo_mid, hT_ok, rfl, htHi_mid, hg1_acc⟩

private theorem erfcinv2cStep_collar_ok_rad {T : B} {g1 g2 : ℕ} {eStar tStar : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_spec : erfIntRealAux eStar = tStar)
    (hT_ok : T.ok = true) (hT_rad : T.rad ≤ 1 / 2 ^ 68) (hT_in : |tStar - T.mid| ≤ T.rad)
    (hT_narrow : Nat.blt (Nat.shiftLeft 1 50) T.R = false)
    (htLo_ok : T.lowerBall.ok = true) (htLo_R : T.lowerBall.R = 0)
    (htLo_mid : T.lowerBall.mid = T.mid - T.rad)
    (htHi_ok : T.upperBall.ok = true) (htHi_R : T.upperBall.R = 0)
    (htHi_mid : T.upperBall.mid = T.mid + T.rad)
    (hg1_acc : |(g1 : ℝ) / 2 ^ 96 - eStar| ≤ 3 / 2 ^ 45) :
    (erfcinv2cStep T g1 g2).ok = true ∧
    (erfcinv2cStep T g1 g2).rad ≤ 1 / 2 ^ 41 ∧
    |(erfcinv2cStep T g1 g2).mid| + (erfcinv2cStep T g1 g2).rad ≤ 2 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  generalize hpad_def : Nat.shiftLeft 1 54 = pad
  generalize hmLo_def : B.natMax B.cO (Nat.sub (Nat.add B.cO g1) pad) = mLo
  generalize hmHi_def : B.natMin (Nat.add B.cO (Nat.shiftLeft B.cS 1)) (Nat.add (Nat.add B.cO g1)
    pad) = mHi
  generalize heLo_def : (⟨mLo, 0, true⟩ : B) = eLo
  generalize heHi_def : (⟨mHi, 0, true⟩ : B) = eHi
  have hstep_eq : erfcinv2cStep T g1 g2 =
      B.hull ⟨mLo, 0, erfcinv2cOk T eLo eHi⟩ ⟨mHi, 0, erfcinv2cOk T eLo eHi⟩ :=
    erfcinv2cStep_eq_narrow hT_ok hT_narrow hpad_def hmLo_def hmHi_def heLo_def heHi_def
  have heLo_ok : eLo.ok = true := by rw [← heLo_def]
  have heHi_ok : eHi.ok = true := by rw [← heHi_def]
  have heLo_R : eLo.R = 0 := by rw [← heLo_def]
  have heHi_R : eHi.R = 0 := by rw [← heHi_def]
  have heLo_M : eLo.M = mLo := by rw [← heLo_def]
  have heHi_M : eHi.M = mHi := by rw [← heHi_def]
  have hpad_R : (pad : ℝ) / 2 ^ 96 = 8 / 2 ^ 45 := by
    rw [← hpad_def, nat_shl_eq, Nat.cast_mul, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]; norm_num
  have hpad_le_g1 : pad ≤ g1 := by
    have h1 : (pad : ℝ) / 2 ^ 96 ≤ (g1 : ℝ) / 2 ^ 96 := by
      rw [hpad_R]
      have hlo := (abs_le.mp hg1_acc).1
      have hc : (11 : ℝ) / 2 ^ 45 ≤ 47 / 100 := by norm_num
      linarith
    exact (Nat.cast_le (α := ℝ)).mp ((div_le_div_iff_of_pos_right hS).mp h1)
  have hg1_pad_le : g1 + pad ≤ 2 * B.cS := by
    have h1 : ((g1 : ℝ) + pad) / 2 ^ 96 ≤ 2 := by
      rw [add_div, hpad_R]
      have hhi := (abs_le.mp hg1_acc).2
      have hc : (11 : ℝ) / 2 ^ 45 ≤ 9 / 100 := by norm_num
      linarith
    have h2 : ((g1 + pad : ℕ) : ℝ) ≤ ((2 * B.cS : ℕ) : ℝ) := by
      push_cast; rw [cS_eq]; linarith [(div_le_iff₀ hS).mp h1]
    exact (Nat.cast_le (α := ℝ)).mp h2
  have hmLo_eq : mLo = B.cO + g1 - pad :=
    hmLo_def.symm.trans (natMax_cO_sub_pad_aux hpad_le_g1)
  have hmHi_eq : mHi = B.cO + g1 + pad :=
    hmHi_def.symm.trans (natMin_cO_twoS_add_pad_aux hg1_pad_le)
  clear hmLo_def hmHi_def hg1_pad_le
  have heLo_mid : eLo.mid = (g1 : ℝ) / 2 ^ 96 - 8 / 2 ^ 45 := by
    unfold B.mid; rw [heLo_M, hmLo_eq]
    have hle : pad ≤ B.cO + g1 := Nat.le_trans hpad_le_g1 (Nat.le_add_left g1 B.cO)
    rw [Nat.cast_sub hle, Nat.cast_add, cO_eq, ← hpad_R]; ring
  have heHi_mid : eHi.mid = (g1 : ℝ) / 2 ^ 96 + 8 / 2 ^ 45 := by
    unfold B.mid; rw [heHi_M, hmHi_eq, Nat.cast_add, Nat.cast_add, cO_eq, ← hpad_R]; ring
  have heLo_bounds : 1 / 4 ≤ eLo.mid ∧ eLo.mid ≤ eStar - 5 / 2 ^ 45 := by
    rw [heLo_mid]
    have h1 := (abs_le.mp hg1_acc).1; have h2 := (abs_le.mp hg1_acc).2
    have hc : (11 : ℝ) / 2 ^ 45 ≤ 22 / 100 := by norm_num
    exact ⟨by linarith, by linarith⟩
  have heHi_bounds : eStar + 5 / 2 ^ 45 ≤ eHi.mid ∧ eHi.mid ≤ 192 / 100 := by
    rw [heHi_mid]
    have h1 := (abs_le.mp hg1_acc).1; have h2 := (abs_le.mp hg1_acc).2
    have hc : (11 : ℝ) / 2 ^ 45 ≤ 1 / 100 := by norm_num
    exact ⟨by linarith, by linarith⟩
  have hc_545 : (0 : ℝ) ≤ 5 / 2 ^ 45 := by positivity
  have heLo_rad : eLo.rad = 0 := by unfold B.rad; rw [heLo_R]; simp
  have heHi_rad : eHi.rad = 0 := by unfold B.rad; rw [heHi_R]; simp
  have hchk1 : B.nonneg eLo = true :=
    nonneg_of_zero_le heLo_ok (by unfold B.lbOf; rw [heLo_rad]; linarith [heLo_bounds.1])
  have hchk2 : B.le eLo eHi = true :=
    le_true_of_ubOf_le_lbOf heLo_ok heHi_ok (by
      unfold B.ubOf B.lbOf; rw [heLo_rad, heHi_rad]
      linarith [hc_545, heLo_bounds.2, heHi_bounds.1])
  have hchk3 : B.le eHi B.two = true :=
    le_true_of_ubOf_le_lbOf heHi_ok B.two_exact.1
      (by unfold B.ubOf; rw [B.two_exact.2.1, heHi_rad]; linarith [heHi_bounds.2])
  obtain ⟨herfLo_ok, herfLo_rad⟩ := erfInt32_ok_rad (eB := eLo) heLo_ok heLo_R
    heLo_bounds.1 (by linarith [hc_545, heLo_bounds.2])
  obtain ⟨herfHi_ok, herfHi_rad⟩ := erfInt32_ok_rad (eB := eHi) heHi_ok heHi_R
    (by linarith [hc_545, heHi_bounds.1]) (by linarith [heHi_bounds.2])
  have hchk4 : B.le (erfInt32 eLo) T.lowerBall = true := by
    refine le_true_of_ubOf_le_lbOf herfLo_ok htLo_ok ?_
    have hin := (Bmem_erfInt32_aux (eB := eLo) Bmem_mid_of_rad_zero) herfLo_ok
    unfold Bin at hin
    have hgap := erfInt_diff_ge_div_52 (a := eLo.mid) (b := eStar)
      (by linarith [heLo_bounds.1]) (by linarith [hc_545, heLo_bounds.2]) (by linarith)
    have hgap5 : (5 / 2 ^ 45 : ℝ) / 52 ≤ (eStar - eLo.mid) / 52 :=
      div_le_div_of_nonneg_right (by linarith [heLo_bounds.2]) (by norm_num)
    have htLo_rad : T.lowerBall.rad = 0 := by unfold B.rad; rw [htLo_R]; simp
    unfold B.ubOf B.lbOf
    rw [htLo_rad, htLo_mid]
    have h1 := (abs_le.mp hin).1; have h2 := (abs_le.mp hT_in).2
    have hc_gap : 2 * ((3 : ℝ) / 2 ^ 51) + 1 / 2 ^ 68 ≤ (5 / 2 ^ 45) / 52 := by norm_num
    linarith only [h1, h2, herfLo_rad, hT_rad, hgap, hgap5, hc_gap, ht_spec]
  have hchk5 : B.le T.upperBall (erfInt32 eHi) = true := by
    refine le_true_of_ubOf_le_lbOf htHi_ok herfHi_ok ?_
    have hin := (Bmem_erfInt32_aux (eB := eHi) Bmem_mid_of_rad_zero) herfHi_ok
    unfold Bin at hin
    have hgap := erfInt_diff_ge_div_52 (a := eStar) (b := eHi.mid)
      (by linarith) (by linarith [hc_545, heHi_bounds.1]) heHi_bounds.2
    have hgap5 : (5 / 2 ^ 45 : ℝ) / 52 ≤ (eHi.mid - eStar) / 52 :=
      div_le_div_of_nonneg_right (by linarith [heHi_bounds.1]) (by norm_num)
    have htHi_rad : T.upperBall.rad = 0 := by unfold B.rad; rw [htHi_R]; simp
    unfold B.ubOf B.lbOf
    rw [htHi_rad, htHi_mid]
    have h1 := (abs_le.mp hin).2; have h2 := (abs_le.mp hT_in).1
    have hc_gap : 2 * ((3 : ℝ) / 2 ^ 51) + 1 / 2 ^ 68 ≤ (5 / 2 ^ 45) / 52 := by norm_num
    linarith only [h1, h2, herfHi_rad, hT_rad, hgap, hgap5, hc_gap, ht_spec]
  have hokBracket : erfcinv2cOk T eLo eHi = true :=
    band_eq_true_iff.mpr ⟨band_eq_true_iff.mpr ⟨hchk1, hchk2⟩,
      band_eq_true_iff.mpr ⟨hchk3, band_eq_true_iff.mpr ⟨hchk4, hchk5⟩⟩⟩
  have hmLo_le_mHi : eLo.M ≤ eHi.M := by
    rw [heLo_M, heHi_M, hmLo_eq, hmHi_eq]
    exact (Nat.sub_le (B.cO + g1) pad).trans (Nat.le_add_right (B.cO + g1) pad)
  have heB_eq : erfcinv2cStep T g1 g2 = B.hull eLo eHi :=
    hstep_eq.trans (hull_mk_eq_of_ok hokBracket heLo_def heHi_def)
  obtain ⟨heB_ok, heB_rad, heB_lb, heB_ub⟩ :=
    B_hull_rad_zero_ok_rad (a := eLo) (b := eHi) heLo_R heHi_R hmLo_le_mHi
  rw [heLo_ok, heHi_ok] at heB_ok; simp only [band] at heB_ok
  generalize heB_def : erfcinv2cStep T g1 g2 = eB at heB_eq ⊢
  clear heB_def hstep_eq hokBracket
  rw [← heB_eq] at heB_ok heB_rad heB_lb heB_ub
  have heB_rad_41 : eB.rad ≤ 1 / 2 ^ 41 := by
    rw [heLo_mid, heHi_mid] at heB_rad
    have hdiff : ((g1 : ℝ) / 2 ^ 96 + 8 / 2 ^ 45 - ((g1 : ℝ) / 2 ^ 96 - 8 / 2 ^ 45)) / 2 = 8 / 2 ^
      45 := by ring
    rw [hdiff] at heB_rad
    have hc : (8 : ℝ) / 2 ^ 45 + 3 / 2 ^ 96 ≤ 1 / 2 ^ 41 := by norm_num
    linarith only [heB_rad, hc]
  have heB_abs2 : |eB.mid| + eB.rad ≤ 2 := by
    unfold B.lbOf at heB_lb
    unfold B.ubOf at heB_ub
    have hc3 : (3 : ℝ) / 2 ^ 96 ≤ 1 / 100 := by norm_num
    have heB_rad_nn : 0 ≤ eB.rad := B_rad_nonneg eB
    rw [abs_of_nonneg (by linarith only [heLo_bounds.1, heB_lb, hc3, heB_rad_nn])]
    linarith only [heHi_bounds.2, heB_ub, hc3]
  exact ⟨heB_ok, heB_rad_41, heB_abs2⟩

theorem YValLeft_ok_invV_near_collar {p : B}
    (hp_ok : p.ok = true) (hp_R : p.R = 0)
    (hp_lo : 1 / 256 - 2 / 2 ^ 96 ≤ p.mid)
    (hp_hi : p.mid ≤ 1 / 4 + 2 / 2 ^ 96) :
    (YValLeft p).ok = true ∧ B.invV (YValLeft p) = true := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hc_296 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
  have hp_mem : Bmem p p.mid := Bmem_mid_of_rad_zero
  have hc_lo3 : 3 / 1024 ≤ p.mid := by linarith
  have hc_hi2 : p.mid ≤ 1 / 2 := by linarith
  have hneq_half : B.exactEq p B.half = false := by
    cases heq : B.exactEq p B.half
    · rfl
    · exfalso; have := B.exactEq_sound heq hp_mem Bmem_half; linarith
  obtain ⟨he_lo, he_hi, ht_lo, ht_hi⟩ := e_ext_collar_bounds hp_lo hp_hi
  have ht_spec : erfIntRealAux (eExt p.mid) = (Real.sqrt Real.pi / 2) * (1 - 2 * p.mid) :=
    (e_ext_spec hc_lo3 (by linarith)).2
  generalize heStar_def : eExt p.mid = eStar at he_lo he_hi ht_spec
  generalize htStar_def : (Real.sqrt Real.pi / 2) * (1 - 2 * p.mid) = tStar at ht_lo ht_hi ht_spec
  obtain ⟨hT_ok, hT_rad, hT_mem_raw⟩ := collar_target_ok_rad hp_ok hp_R hp_lo hp_hi
  rw [htStar_def] at hT_mem_raw
  have hy_eq_raw : YValLeft p =
      expNeg32 (B.sq (erfcinv2cStep (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p)))
        (newtonErfGuess96 (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).lowerBall)
        (newtonErfGuess96 (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).upperBall))) := by
    unfold YValLeft
    rw [hneq_half, bsel_false, erfcinv2c_eq_step, hneq_half, bsel_false]
    rfl
  generalize hT_def : B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p)) = T
    at hT_ok hT_rad hT_mem_raw hy_eq_raw
  clear hT_def
  obtain ⟨hT_narrow, htLo_ok, htLo_R, htLo_mid, htHi_ok, htHi_R, htHi_mid, hg1_acc⟩ :=
    collar_tLo_narrow_acc he_lo he_hi ht_lo ht_hi ht_spec hT_ok hT_rad hT_mem_raw
  generalize hg1_def : newtonErfGuess96 T.lowerBall = g1 at hg1_acc hy_eq_raw
  generalize hg2_def : newtonErfGuess96 T.upperBall = g2 at hy_eq_raw
  clear hg1_def hg2_def
  obtain ⟨heB_ok, heB_rad_41, heB_abs2⟩ :=
    erfcinv2cStep_collar_ok_rad (g1 := g1) (g2 := g2) he_lo he_hi ht_spec
      hT_ok hT_rad (hT_mem_raw hT_ok) hT_narrow htLo_ok htLo_R htLo_mid htHi_ok htHi_R htHi_mid
        hg1_acc
  have heB_mem_raw : Bmem (erfcinv2cStep T g1 g2) eStar := by
    rw [← heStar_def]
    exact Bmem_erfcinv2cStep g1 g2 (htStar_def ▸ hT_mem_raw) hc_lo3 hc_hi2
  generalize heB_def : erfcinv2cStep T g1 g2 = eB
    at heB_ok heB_rad_41 heB_abs2 heB_mem_raw hy_eq_raw
  clear heB_def
  obtain ⟨hu_ok, hu_rad⟩ := B_sq_ok_rad (a := eB) (K := 2) heB_abs2
  rw [heB_ok] at hu_ok
  have hu_mem : Bmem (B.sq eB) (eStar ^ 2) := Bmem_sq heB_mem_raw
  generalize huB_def : B.sq eB = uB at hu_ok hu_rad hu_mem hy_eq_raw
  clear huB_def
  have hu_rad_38 : uB.rad ≤ 1 / 2 ^ 38 := by
    have hc : 4 * ((1 : ℝ) / 2 ^ 41) + 4 / 2 ^ 96 ≤ 1 / 2 ^ 38 := by norm_num
    linarith only [hu_rad, heB_rad_41, hc]
  have hu_in := hu_mem hu_ok; unfold Bin at hu_in
  have heStar_sq_lo : 1 / 5 ≤ eStar ^ 2 := by nlinarith only [he_lo]
  have heStar_sq_hi : eStar ^ 2 ≤ 37 / 10 := by nlinarith only [he_lo, he_hi]
  have hc_u38 : 2 * ((1 : ℝ) / 2 ^ 38) ≤ 1 / 10 := by norm_num
  have hu_lb : 0 ≤ uB.lbOf := by
    unfold B.lbOf; have h := (abs_le.mp hu_in).2; linarith only [h, heStar_sq_lo, hu_rad_38, hc_u38]
  have hu_ub : uB.ubOf ≤ 4 := by
    unfold B.ubOf; have h := (abs_le.mp hu_in).1; linarith only [h, heStar_sq_hi, hu_rad_38, hc_u38]
  obtain ⟨hexp_ok, hexp_rad⟩ := expNeg32_ok_rad hu_ok hu_mem hu_lb hu_ub
    (hu_rad_38.trans (by norm_num))
  rw [← hy_eq_raw] at hexp_ok hexp_rad
  have hy_mem : Bmem (YValLeft p) (YExt p.mid) := YValLeft_ext_sound hp_mem hc_lo3 hc_hi2
  generalize hyB_def : YValLeft p = yB at hexp_ok hexp_rad hy_mem ⊢
  clear hyB_def hy_eq_raw
  refine ⟨hexp_ok, ?_⟩
  have hy_rad : yB.rad ≤ 1 / 2 ^ 13 := by
    have hc : (2 : ℝ) ^ 46 / 2 ^ 96 + 2 ^ 24 * (1 / 2 ^ 38) + 2 ^ 30 / 2 ^ 96 ≤ 1 / 2 ^ 13 := by
      norm_num
    linarith only [hexp_rad, hu_rad_38, hc]
  have hy_in := hy_mem hexp_ok; unfold Bin at hy_in
  have hy_val_lb : 1 / 64 ≤ YExt p.mid := by
    unfold YExt; rw [heStar_def]; exact exp_neg_ge_of_le_37_10 heStar_sq_hi
  have hc13 : (1 : ℝ) / 2 ^ 13 ≤ 1 / 256 := by norm_num
  have hmid_pos : 1 / 128 ≤ yB.mid := by
    have h := (abs_le.mp hy_in).2; linarith only [h, hy_val_lb, hy_rad, hc13]
  have hy_rad_lt : yB.rad < |yB.mid| := by
    rw [abs_of_nonneg (by linarith only [hmid_pos])]
    linarith only [hy_rad, hc13, hmid_pos]
  rw [← am_eq_abs_mid] at hy_rad_lt
  unfold B.rad at hy_rad_lt
  have hlt_R : (yB.R : ℝ) < B.am yB :=
    (div_lt_div_iff_of_pos_right hS).mp hy_rad_lt
  have hlt_nat : yB.R < B.am yB := (Nat.cast_lt (α := ℝ)).mp hlt_R
  exact Nat.blt_eq.mpr hlt_nat

end

end YuHalf.Profile.NewtonOk
