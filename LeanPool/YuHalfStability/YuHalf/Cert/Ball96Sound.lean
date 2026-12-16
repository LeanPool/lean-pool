/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Cert.Pair.Arithmetic
public import LeanPool.YuHalfStability.YuHalf.Cert.Ball96
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# `YuHalf.Cert.Ball96Sound`: Real Semantics & Soundness of 96-Bit Fixed-Point Ball Arithmetic

Connects the pure-core `YuHalf.Cert.B` arithmetic (`Init` only) to `ℝ`, `Real.sqrt`, and `Real.pi`.

* Midpoint `B.mid a = (a.M - 2^192) / 2^96`, radius `B.rad a = a.R / 2^96`,
  endpoints `B.lbOf a = a.mid - a.rad` and `B.ubOf a = a.mid + a.rad`.
* Raw membership `Bin a x :↔ |x - a.mid| ≤ a.rad` (`↔ a.lbOf ≤ x ∧ x ≤ a.ubOf`).
* Checked membership `Bmem a x :↔ (a.ok = true → Bin a x)`.
-/

@[expose] public section

namespace YuHalf.Cert

open QStab.Cert.Pair (natsub_cast shl_cast shr_bounds div_bounds mul_err inv_err)

/-! ## Real Semantics -/

/-- Midpoint `m = (M - 2^192) / 2^96`. -/
noncomputable def B.mid (a : B) : ℝ := ((a.M : ℝ) - 2 ^ 192) / 2 ^ 96

/-- Radius `r = R / 2^96`. -/
noncomputable def B.rad (a : B) : ℝ := (a.R : ℝ) / 2 ^ 96

/-- Lower endpoint `m - r`. -/
noncomputable def B.lbOf (a : B) : ℝ := a.mid - a.rad

/-- Upper endpoint `m + r`. -/
noncomputable def B.ubOf (a : B) : ℝ := a.mid + a.rad

/-- Raw membership (without inspecting `a.ok`). -/
def Bin (a : B) (x : ℝ) : Prop := |x - a.mid| ≤ a.rad

/-- Conditional membership (`a.ok = false` imposes no constraint). -/
def Bmem (a : B) (x : ℝ) : Prop := a.ok = true → Bin a x

/-! ## Elementary Bool & Interval Equivalences -/

theorem band_eq_true_iff {x y : Bool} : band x y = true ↔ x = true ∧ y = true := by
  cases x <;> cases y <;> simp [band]

theorem bor_eq_true_iff {x y : Bool} : bor x y = true ↔ x = true ∨ y = true := by
  cases x <;> cases y <;> simp [bor]

theorem bsel_true {α : Type} (t e : α) : bsel true t e = t := rfl

theorem bsel_false {α : Type} (t e : α) : bsel false t e = e := rfl

theorem Bin_iff_Icc (a : B) (x : ℝ) : Bin a x ↔ a.lbOf ≤ x ∧ x ≤ a.ubOf := by
  unfold Bin B.lbOf B.ubOf
  rw [abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem Bmem_iff_Icc (a : B) (x : ℝ) :
    Bmem a x ↔ (a.ok = true → a.lbOf ≤ x ∧ x ≤ a.ubOf) := by
  simp only [Bmem, Bin_iff_Icc]

theorem Bmem_of_Bin {a : B} {x : ℝ} (h : Bin a x) : Bmem a x := fun _ => h

theorem Bin_iff_scaled (a : B) (x : ℝ) :
    Bin a x ↔ |x * 2 ^ 96 - ((a.M : ℝ) - 2 ^ 192)| ≤ (a.R : ℝ) := by
  unfold Bin B.mid B.rad
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have e : x * 2 ^ 96 - ((a.M : ℝ) - 2 ^ 192) =
      (x - ((a.M : ℝ) - 2 ^ 192) / 2 ^ 96) * 2 ^ 96 := by field_simp
  rw [e, abs_mul, abs_of_pos hS, le_div_iff₀ hS]

/-! ## Exact & Rational Constants -/

theorem B.zero_exact : B.zero.ok = true ∧ B.zero.lbOf = 0 ∧ B.zero.ubOf = 0 := by
  unfold B.zero B.lbOf B.ubOf B.mid B.rad B.cO
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num

theorem Bin_zero : Bin B.zero 0 := by
  rw [Bin_iff_Icc, B.zero_exact.2.1, B.zero_exact.2.2]; exact ⟨le_rfl, le_rfl⟩

theorem Bmem_zero : Bmem B.zero 0 := Bmem_of_Bin Bin_zero

theorem B.one_exact : B.one.ok = true ∧ B.one.lbOf = 1 ∧ B.one.ubOf = 1 := by
  unfold B.one B.lbOf B.ubOf B.mid B.rad B.cO B.cS
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num

theorem Bmem_one : Bmem B.one 1 := by
  rw [Bmem_iff_Icc, B.one_exact.2.1, B.one_exact.2.2]; exact fun _ => ⟨le_rfl, le_rfl⟩

theorem B.two_exact : B.two.ok = true ∧ B.two.lbOf = 2 ∧ B.two.ubOf = 2 := by
  have hM : B.two.M = 2 ^ 192 + 2 * 2 ^ 96 := rfl
  have hR : B.two.R = 0 := rfl
  unfold B.lbOf B.ubOf B.mid B.rad
  rw [hM, hR]
  refine ⟨rfl, ?_, ?_⟩ <;> push_cast <;> norm_num

theorem Bmem_two : Bmem B.two 2 := by
  rw [Bmem_iff_Icc, B.two_exact.2.1, B.two_exact.2.2]; exact fun _ => ⟨le_rfl, le_rfl⟩

theorem B.three_exact : B.three.ok = true ∧ B.three.lbOf = 3 ∧ B.three.ubOf = 3 := by
  unfold B.three B.lbOf B.ubOf B.mid B.rad B.cO B.cS
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num

theorem Bmem_three : Bmem B.three 3 := by
  rw [Bmem_iff_Icc, B.three_exact.2.1, B.three_exact.2.2]; exact fun _ => ⟨le_rfl, le_rfl⟩

theorem B.four_exact : B.four.ok = true ∧ B.four.lbOf = 4 ∧ B.four.ubOf = 4 := by
  have hM : B.four.M = 2 ^ 192 + 4 * 2 ^ 96 := rfl
  have hR : B.four.R = 0 := rfl
  unfold B.lbOf B.ubOf B.mid B.rad
  rw [hM, hR]
  refine ⟨rfl, ?_, ?_⟩ <;> push_cast <;> norm_num

theorem Bmem_four : Bmem B.four 4 := by
  rw [Bmem_iff_Icc, B.four_exact.2.1, B.four_exact.2.2]; exact fun _ => ⟨le_rfl, le_rfl⟩

theorem B.five_exact : B.five.ok = true ∧ B.five.lbOf = 5 ∧ B.five.ubOf = 5 := by
  unfold B.five B.lbOf B.ubOf B.mid B.rad B.cO B.cS
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num

theorem Bmem_five : Bmem B.five 5 := by
  rw [Bmem_iff_Icc, B.five_exact.2.1, B.five_exact.2.2]; exact fun _ => ⟨le_rfl, le_rfl⟩

theorem B.six_exact : B.six.ok = true ∧ B.six.lbOf = 6 ∧ B.six.ubOf = 6 := by
  unfold B.six B.lbOf B.ubOf B.mid B.rad B.cO B.cS
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num

theorem Bmem_six : Bmem B.six 6 := by
  rw [Bmem_iff_Icc, B.six_exact.2.1, B.six_exact.2.2]; exact fun _ => ⟨le_rfl, le_rfl⟩

theorem B.eight_exact : B.eight.ok = true ∧ B.eight.lbOf = 8 ∧ B.eight.ubOf = 8 := by
  have hM : B.eight.M = 2 ^ 192 + 8 * 2 ^ 96 := rfl
  have hR : B.eight.R = 0 := rfl
  unfold B.lbOf B.ubOf B.mid B.rad
  rw [hM, hR]
  refine ⟨rfl, ?_, ?_⟩ <;> push_cast <;> norm_num

theorem Bmem_eight : Bmem B.eight 8 := by
  rw [Bmem_iff_Icc, B.eight_exact.2.1, B.eight_exact.2.2]; exact fun _ => ⟨le_rfl, le_rfl⟩

theorem B.half_exact : B.half.ok = true ∧ B.half.lbOf = 1 / 2 ∧ B.half.ubOf = 1 / 2 := by
  have hM : B.half.M = 2 ^ 192 + 2 ^ 95 := rfl
  have hR : B.half.R = 0 := rfl
  unfold B.lbOf B.ubOf B.mid B.rad
  rw [hM, hR]
  refine ⟨rfl, ?_, ?_⟩ <;> push_cast <;> norm_num

theorem Bmem_half : Bmem B.half (1 / 2) := by
  rw [Bmem_iff_Icc, B.half_exact.2.1, B.half_exact.2.2]; exact fun _ => ⟨le_rfl, le_rfl⟩

theorem B.ofRat_ok (n : Int) (d : Nat) : (B.ofRat n d).ok = true := by
  cases n <;> rfl

private theorem cS_cast96 : ((B.cS : ℕ) : ℝ) = 2 ^ 96 := by unfold B.cS; norm_num

private theorem cO_cast96 : ((B.cO : ℕ) : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num

private theorem cO2_cast96 : ((B.cO2 : ℕ) : ℝ) = 2 * 2 ^ 192 := by unfold B.cO2; norm_num

private theorem cC_cast96 : ((B.cC : ℕ) : ℝ) = 2 ^ 192 * 2 ^ 192 + 2 ^ 192 * 2 ^ 96 := by
  unfold B.cC; norm_num

private theorem am_cast96 (a : B) : (B.am a : ℝ) = |(a.M : ℝ) - 2 ^ 192| := by
  unfold B.am
  change ((a.M - B.cO + (B.cO - a.M) : ℕ) : ℝ) = _
  rcases le_total a.M B.cO with h | h
  · have h' : (a.M : ℝ) ≤ 2 ^ 192 := by rw [← cO_cast96]; exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_sub h, abs_of_nonpos (by linarith),
      cO_cast96]
    push_cast; ring
  · have h' : (2 : ℝ) ^ 192 ≤ a.M := by rw [← cO_cast96]; exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_sub h, abs_of_nonneg (by linarith),
      cO_cast96]
    push_cast; ring

private theorem natMin_eq_min (x y : ℕ) : B.natMin x y = min x y := by
  unfold B.natMin
  cases h : Nat.blt x y
  · have hle : y ≤ x := Nat.le_of_not_lt fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; cases h
    exact (min_eq_right hle).symm
  · have hlt : x < y := Eq.mp Nat.blt_eq h
    exact (min_eq_left hlt.le).symm

private theorem natMax_eq_max (x y : ℕ) : B.natMax x y = max x y := by
  unfold B.natMax
  cases h : Nat.blt x y
  · have hle : y ≤ x := Nat.le_of_not_lt fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; cases h
    exact (max_eq_left hle).symm
  · have hlt : x < y := Eq.mp Nat.blt_eq h
    exact (max_eq_right hlt.le).symm

private theorem frac_le_bsel96 {x d q r : ℕ} (hd : 0 < d) (hdm : d * q + r = x) (hr : r < d) :
    |(x : ℝ) / d - q| ≤ ((bsel (Nat.beq r 0) 0 1 : ℕ) : ℝ) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hdm' : (d : ℝ) * q + r = x := by exact_mod_cast hdm
  have hr' : (r : ℝ) < d := by exact_mod_cast hr
  have e : (x : ℝ) / d - q = (r : ℝ) / d := by
    rw [← hdm']; field_simp; ring
  rw [e, abs_of_nonneg (by positivity)]
  cases hb : Nat.beq r 0
  · rw [show bsel false (0 : ℕ) 1 = 1 from rfl, div_le_iff₀ hdr]; push_cast; linarith
  · have h0 : r = 0 := Nat.eq_of_beq_eq_true hb
    rw [h0]; simp

private theorem Bin_of_M_eq_cO {a : B} (hM : a.M = B.cO) : Bin a 0 := by
  unfold Bin B.mid B.rad
  rw [hM, cO_cast96]
  simp only [sub_self, zero_div, abs_zero]
  positivity

private theorem Bin_ofRat_nat96 (k d : ℕ) : Bin (B.ofRat (Int.ofNat k) d) ((k : ℝ) / d) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 : Nat.div (Nat.shiftLeft k 96) 0 = 0 := Nat.div_zero _
    have hM : (B.ofRat (Int.ofNat k) 0).M = B.cO := by
      change Nat.add B.cO (Nat.div (Nat.shiftLeft k 96) 0) = B.cO
      rw [h0]; rfl
    have hv : (k : ℝ) / ((0 : ℕ) : ℝ) = 0 := by rw [Nat.cast_zero, div_zero]
    rw [hv]; exact Bin_of_M_eq_cO hM
  rw [Bin_iff_scaled]
  simp only [B.ofRat]
  have hk : ((Nat.shiftLeft k 96 : ℕ) : ℝ) = (k : ℝ) * 2 ^ 96 := shl_cast k 96
  have hdm : d * Nat.div (Nat.shiftLeft k 96) d + Nat.mod (Nat.shiftLeft k 96) d =
      Nat.shiftLeft k 96 := Nat.div_add_mod _ _
  have hmod : Nat.mod (Nat.shiftLeft k 96) d < d := Nat.mod_lt _ hd
  generalize Nat.div (Nat.shiftLeft k 96) d = q at *
  generalize Nat.mod (Nat.shiftLeft k 96) d = r at *
  generalize Nat.shiftLeft k 96 = x at *
  have h := frac_le_bsel96 hd hdm hmod
  simp only [Nat.add_eq]
  push_cast
  rw [cO_cast96]
  have e : (k : ℝ) / d * 2 ^ 96 - (2 ^ 192 + (q : ℝ) - 2 ^ 192) = (x : ℝ) / d - q := by
    rw [hk]; ring
  rw [e]; exact h

private theorem Bin_ofRat_neg96 (k d : ℕ) :
    Bin (B.ofRat (Int.negSucc k) d) (-((k : ℝ) + 1) / d) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 : Nat.div (Nat.shiftLeft (Nat.add k 1) 96) 0 = 0 := Nat.div_zero _
    have hM : (B.ofRat (Int.negSucc k) 0).M = B.cO := by
      change Nat.sub B.cO (Nat.div (Nat.shiftLeft (Nat.add k 1) 96) 0) = B.cO
      rw [h0]; rfl
    have hv : -((k : ℝ) + 1) / ((0 : ℕ) : ℝ) = 0 := by rw [Nat.cast_zero, div_zero]
    rw [hv]; exact Bin_of_M_eq_cO hM
  rw [Bin_iff_scaled]
  simp only [B.ofRat]
  have hk : ((Nat.shiftLeft (Nat.add k 1) 96 : ℕ) : ℝ) = ((k : ℝ) + 1) * 2 ^ 96 := by
    rw [shl_cast]; push_cast; ring
  have hdm : d * Nat.div (Nat.shiftLeft (Nat.add k 1) 96) d +
      Nat.mod (Nat.shiftLeft (Nat.add k 1) 96) d =
      Nat.shiftLeft (Nat.add k 1) 96 := Nat.div_add_mod _ _
  have hmod : Nat.mod (Nat.shiftLeft (Nat.add k 1) 96) d < d := Nat.mod_lt _ hd
  generalize Nat.div (Nat.shiftLeft (Nat.add k 1) 96) d = q at *
  generalize Nat.mod (Nat.shiftLeft (Nat.add k 1) 96) d = r at *
  generalize Nat.shiftLeft (Nat.add k 1) 96 = x at *
  have h := frac_le_bsel96 hd hdm hmod
  simp only [Nat.sub_eq, Nat.add_eq]
  rw [natsub_cast, cO_cast96]
  push_cast
  have hres : (0 : ℝ) ≤ ((q - B.cO : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : -((k : ℝ) + 1) / d * 2 ^ 96 - (2 ^ 192 - q + ((q - B.cO : ℕ) : ℝ) - 2 ^ 192) =
      -((x : ℝ) / d - q) - ((q - B.cO : ℕ) : ℝ) := by
    rw [hk]; ring
  rw [e]
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem Bmem_ofRat (n : Int) (d : Nat) : Bmem (B.ofRat n d) ((n : ℝ) / (d : ℝ)) := by
  intro _
  rcases n with k | k
  · have h := Bin_ofRat_nat96 k d
    have e : ((Int.ofNat k : ℤ) : ℝ) = (k : ℝ) := by simp
    rw [e]; exact h
  · have h := Bin_ofRat_neg96 k d
    have e : ((Int.negSucc k : ℤ) : ℝ) = -((k : ℝ) + 1) := by simp [Int.cast_negSucc]
    rw [e]; exact h

theorem Bmem_ofInt (n : Int) : Bmem (B.ofInt n) (n : ℝ) := by
  simpa [B.ofInt] using Bmem_ofRat n 1

theorem Bmem_ofDyadic (n : Int) (e : Nat) : Bmem (B.ofDyadic n e) ((n : ℝ) / 2 ^ e) := by
  unfold B.ofDyadic
  have hd : ((Nat.shiftLeft 1 e : ℕ) : ℝ) = 2 ^ e := by
    rw [shl_cast]; ring
  rw [← hd]
  exact Bmem_ofRat n (Nat.shiftLeft 1 e)

/-! ## Interval & Endpoint Constructors (`fromShifted`, `fromNonnegBounds`, `hull`, `midPt`, ...) -/

private theorem Bin_iff_shifted (a : B) (x : ℝ) :
    Bin a x ↔ (a.M : ℝ) - a.R ≤ x * 2 ^ 96 + 2 ^ 192 ∧ x * 2 ^ 96 + 2 ^ 192 ≤ (a.M : ℝ) + a.R := by
  rw [Bin_iff_scaled, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private theorem lbOf_shifted (a : B) : a.lbOf * 2 ^ 96 + 2 ^ 192 = (a.M : ℝ) - a.R := by
  unfold B.lbOf B.mid B.rad; field_simp; ring

private theorem ubOf_shifted (a : B) : a.ubOf * 2 ^ 96 + 2 ^ 192 = (a.M : ℝ) + a.R := by
  unfold B.ubOf B.mid B.rad; field_simp; ring

theorem Bin_fromShifted {loShift hiExact shift : Nat} {x : ℝ} (k : Bool)
    (hlo : (loShift : ℝ) - shift ≤ x * 2 ^ 96 + 2 ^ 192)
    (hhi : x * 2 ^ 96 + 2 ^ 192 ≤ hiExact) :
    Bin (B.fromShifted loShift hiExact shift k) x := by
  rw [Bin_iff_scaled]
  unfold B.fromShifted
  simp only [Nat.add_eq, Nat.sub_eq]
  obtain ⟨m1, m2⟩ := shr_bounds (loShift + hiExact - shift) 1
  obtain ⟨r1, r2⟩ := shr_bounds (hiExact + shift - loShift) 1
  have hs1 := natsub_cast (loShift + hiExact) shift
  have hs2 := natsub_cast (hiExact + shift) loShift
  generalize Nat.shiftRight (loShift + hiExact - shift) 1 = M' at m1 m2 ⊢
  generalize Nat.shiftRight (hiExact + shift - loShift) 1 = R' at r1 r2 ⊢
  generalize shift - (loShift + hiExact) = v1 at hs1 ⊢
  generalize loShift - (hiExact + shift) = v2 at hs2 ⊢
  push_cast at hs1 hs2 m1 m2 r1 r2 ⊢
  have hv1 : (0 : ℝ) ≤ v1 := Nat.cast_nonneg _
  have hv2 : (0 : ℝ) ≤ v2 := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

theorem Bin_fromNonnegBounds {lo hi : Nat} {x : ℝ} (k : Bool)
    (hlo : (lo : ℝ) / 2 ^ 96 ≤ x) (hhi : x ≤ (hi : ℝ) / 2 ^ 96) :
    Bin (B.fromNonnegBounds lo hi k) x := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hlo' : (lo : ℝ) ≤ x * 2 ^ 96 := (div_le_iff₀ hS).mp hlo
  have hhi' : x * 2 ^ 96 ≤ (hi : ℝ) := (le_div_iff₀ hS).mp hhi
  rw [Bin_iff_scaled]
  unfold B.fromNonnegBounds
  simp only [Nat.add_eq, Nat.sub_eq, natMax_eq_max]
  generalize Nat.shiftRight (lo + hi + 1) 1 = mid
  have h1 : mid ≤ lo + max (mid - lo) (hi - mid) := by omega
  have h2 : hi ≤ mid + max (mid - lo) (hi - mid) := by omega
  generalize max (mid - lo) (hi - mid) = rad at h1 h2 ⊢
  have h1' : (mid : ℝ) ≤ lo + rad := by exact_mod_cast h1
  have h2' : (hi : ℝ) ≤ mid + rad := by exact_mod_cast h2
  push_cast
  rw [cO_cast96, abs_le]
  constructor <;> linarith

theorem Bmem_hull {a b : B} {x y z : ℝ} (ha : Bmem a x) (hb : Bmem b y)
    (hz : min x y ≤ z ∧ z ≤ max x y) :
    Bmem (B.hull a b) z := by
  intro hok
  obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hok
  have hxa := (Bin_iff_shifted a x).mp (ha ha_ok)
  have hyb := (Bin_iff_shifted b y).mp (hb hb_ok)
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  unfold B.hull B.hullR
  apply Bin_fromShifted
  · simp only [Nat.add_eq, natMin_eq_min, Nat.cast_min, Nat.cast_add]
    rcases le_total (a.M + b.R) (b.M + a.R) with hmin | hmin
    · have hm : min ((a.M : ℝ) + b.R) ((b.M : ℝ) + a.R) = (a.M : ℝ) + b.R :=
        min_eq_left (by exact_mod_cast hmin)
      rw [hm]
      rcases le_total x y with hxy | hxy
      · have hxz : x ≤ z := by have h := hz.1; rwa [min_eq_left hxy] at h
        have : x * 2 ^ 96 ≤ z * 2 ^ 96 := mul_le_mul_of_nonneg_right hxz hS.le
        linarith
      · have hyz : y ≤ z := by have h := hz.1; rwa [min_eq_right hxy] at h
        have : y * 2 ^ 96 ≤ z * 2 ^ 96 := mul_le_mul_of_nonneg_right hyz hS.le
        have hmin' : (a.M : ℝ) + b.R ≤ b.M + a.R := by exact_mod_cast hmin
        linarith
    · have hm : min ((a.M : ℝ) + b.R) ((b.M : ℝ) + a.R) = (b.M : ℝ) + a.R :=
        min_eq_right (by exact_mod_cast hmin)
      rw [hm]
      rcases le_total x y with hxy | hxy
      · have hxz : x ≤ z := by have h := hz.1; rwa [min_eq_left hxy] at h
        have : x * 2 ^ 96 ≤ z * 2 ^ 96 := mul_le_mul_of_nonneg_right hxz hS.le
        have hmin' : (b.M : ℝ) + a.R ≤ a.M + b.R := by exact_mod_cast hmin
        linarith
      · have hyz : y ≤ z := by have h := hz.1; rwa [min_eq_right hxy] at h
        have : y * 2 ^ 96 ≤ z * 2 ^ 96 := mul_le_mul_of_nonneg_right hyz hS.le
        linarith
  · simp only [Nat.add_eq, natMax_eq_max, Nat.cast_max, Nat.cast_add]
    rcases le_total x y with hxy | hxy
    · have hzy : z ≤ y := by have h := hz.2; rwa [max_eq_right hxy] at h
      have : z * 2 ^ 96 ≤ y * 2 ^ 96 := mul_le_mul_of_nonneg_right hzy hS.le
      have hmb : (b.M : ℝ) + b.R ≤ max ((a.M : ℝ) + a.R) ((b.M : ℝ) + b.R) := le_max_right _ _
      linarith
    · have hzx : z ≤ x := by have h := hz.2; rwa [max_eq_left hxy] at h
      have : z * 2 ^ 96 ≤ x * 2 ^ 96 := mul_le_mul_of_nonneg_right hzx hS.le
      have hma : (a.M : ℝ) + a.R ≤ max ((a.M : ℝ) + a.R) ((b.M : ℝ) + b.R) := le_max_left _ _
      linarith

theorem Bmem_hull_left {a b : B} {x : ℝ} (ha : Bmem a x) (hb_ok : b.ok = true → ∃ y, Bin b y) :
    Bmem (B.hull a b) x := by
  intro hok
  obtain ⟨_, hbok⟩ := band_eq_true_iff.mp hok
  obtain ⟨y, hy⟩ := hb_ok hbok
  exact Bmem_hull ha (Bmem_of_Bin hy) ⟨min_le_left x y, le_max_left x y⟩ hok

theorem Bmem_hull_Icc {a b : B} {z : ℝ} (hz1 : a.lbOf ≤ z) (hz2 : z ≤ b.ubOf) :
    Bmem (B.hull a b) z := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have h1 : (a.M : ℝ) - a.R ≤ z * 2 ^ 96 + 2 ^ 192 := by
    have := mul_le_mul_of_nonneg_right hz1 hS.le
    linarith [lbOf_shifted a]
  have h2 : z * 2 ^ 96 + 2 ^ 192 ≤ (b.M : ℝ) + b.R := by
    have := mul_le_mul_of_nonneg_right hz2 hS.le
    linarith [ubOf_shifted b]
  refine Bmem_of_Bin ?_
  unfold B.hull B.hullR
  apply Bin_fromShifted
  · simp only [Nat.add_eq, natMin_eq_min, Nat.cast_min, Nat.cast_add]
    have hm : min ((a.M : ℝ) + b.R) ((b.M : ℝ) + a.R) ≤ (a.M : ℝ) + b.R := min_le_left _ _
    linarith
  · simp only [Nat.add_eq, natMax_eq_max, Nat.cast_max, Nat.cast_add]
    have hm : (b.M : ℝ) + b.R ≤ max ((a.M : ℝ) + a.R) ((b.M : ℝ) + b.R) := le_max_right _ _
    linarith

theorem Bmem_max {a b : B} {x y : ℝ} (ha : Bmem a x) (hb : Bmem b y) :
    Bmem (B.max a b) (max x y) := by
  intro hok
  obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hok
  have hxa := (Bin_iff_shifted a x).mp (ha ha_ok)
  have hyb := (Bin_iff_shifted b y).mp (hb hb_ok)
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  unfold B.max B.maxR
  apply Bin_fromShifted
  · simp only [Nat.add_eq, natMax_eq_max, Nat.cast_max, Nat.cast_add]
    have hx_le : x * 2 ^ 96 ≤ max x y * 2 ^ 96 :=
      mul_le_mul_of_nonneg_right (le_max_left x y) hS.le
    have hy_le : y * 2 ^ 96 ≤ max x y * 2 ^ 96 :=
      mul_le_mul_of_nonneg_right (le_max_right x y) hS.le
    rcases le_total (a.M + b.R) (b.M + a.R) with hm | hm
    · rw [max_eq_right (by exact_mod_cast hm)]; linarith
    · rw [max_eq_left (by exact_mod_cast hm)]; linarith
  · simp only [Nat.add_eq, natMax_eq_max, Nat.cast_max, Nat.cast_add]
    rcases le_total x y with hxy | hxy
    · rw [max_eq_right hxy]
      have hm : (b.M : ℝ) + b.R ≤ max ((a.M : ℝ) + a.R) ((b.M : ℝ) + b.R) := le_max_right _ _
      linarith
    · rw [max_eq_left hxy]
      have hm : (a.M : ℝ) + a.R ≤ max ((a.M : ℝ) + a.R) ((b.M : ℝ) + b.R) := le_max_left _ _
      linarith

theorem Bmem_min {a b : B} {x y : ℝ} (ha : Bmem a x) (hb : Bmem b y) :
    Bmem (B.min a b) (min x y) := by
  intro hok
  obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hok
  have hxa := (Bin_iff_shifted a x).mp (ha ha_ok)
  have hyb := (Bin_iff_shifted b y).mp (hb hb_ok)
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  unfold B.min B.minR
  apply Bin_fromShifted
  · simp only [Nat.add_eq, natMin_eq_min, Nat.cast_min, Nat.cast_add]
    rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy]
      have hm : min ((a.M : ℝ) + b.R) ((b.M : ℝ) + a.R) ≤ (a.M : ℝ) + b.R := min_le_left _ _
      linarith
    · rw [min_eq_right hxy]
      have hm : min ((a.M : ℝ) + b.R) ((b.M : ℝ) + a.R) ≤ (b.M : ℝ) + a.R := min_le_right _ _
      linarith
  · simp only [Nat.add_eq, natMin_eq_min, Nat.cast_min, Nat.cast_add]
    have hx_ge : min x y * 2 ^ 96 ≤ x * 2 ^ 96 :=
      mul_le_mul_of_nonneg_right (min_le_left x y) hS.le
    have hy_ge : min x y * 2 ^ 96 ≤ y * 2 ^ 96 :=
      mul_le_mul_of_nonneg_right (min_le_right x y) hS.le
    rcases le_total (a.M + a.R) (b.M + b.R) with hm | hm
    · have hm' : min ((a.M : ℝ) + a.R) ((b.M : ℝ) + b.R) = (a.M : ℝ) + a.R :=
        min_eq_left (by exact_mod_cast hm)
      rw [hm']; linarith
    · have hm' : min ((a.M : ℝ) + a.R) ((b.M : ℝ) + b.R) = (b.M : ℝ) + b.R :=
        min_eq_right (by exact_mod_cast hm)
      rw [hm']; linarith

private theorem Bin_interR {a b : B} {x : ℝ} (k : Bool) (ha : Bin a x) (hb : Bin b x) :
    Bin (B.interR a b k) x := by
  have hxa := (Bin_iff_shifted a x).mp ha
  have hxb := (Bin_iff_shifted b x).mp hb
  unfold B.interR
  apply Bin_fromShifted
  · simp only [Nat.add_eq, natMax_eq_max, Nat.cast_max, Nat.cast_add]
    rcases le_total (a.M + b.R) (b.M + a.R) with hm | hm
    · rw [max_eq_right (by exact_mod_cast hm)]; linarith
    · rw [max_eq_left (by exact_mod_cast hm)]; linarith
  · simp only [Nat.add_eq, natMin_eq_min, Nat.cast_min, Nat.cast_add]
    rcases le_total (a.M + a.R) (b.M + b.R) with hm | hm
    · rw [min_eq_left (by exact_mod_cast hm)]; linarith
    · rw [min_eq_right (by exact_mod_cast hm)]; linarith

theorem Bmem_inter {a b : B} {x : ℝ} (ha : Bmem a x) (hb : Bmem b x) :
    Bmem (B.inter a b) x := by
  intro hok
  obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hok
  exact Bin_interR _ (ha ha_ok) (hb hb_ok)

theorem Bmem_interOpt {a b : B} {x : ℝ} (ha : Bmem a x) (hb : Bmem b x) :
    Bmem (B.interOpt a b) x := by
  unfold B.interOpt
  cases hb_ok : b.ok
  · exact ha
  · intro ha_ok
    exact Bin_interR _ (ha ha_ok) (hb hb_ok)

theorem B.upperBall_spec (a : B) :
    (a.upperBall).ok = a.ok ∧ (a.upperBall).lbOf = a.ubOf ∧ (a.upperBall).ubOf = a.ubOf := by
  unfold B.upperBall B.lbOf B.ubOf B.mid B.rad
  refine ⟨rfl, ?_, ?_⟩ <;> (simp only [Nat.add_eq]; push_cast; ring)

theorem Bmem_upperBall_ubOf (a : B) : Bmem a.upperBall a.ubOf := by
  rw [Bmem_iff_Icc, (B.upperBall_spec a).2.1, (B.upperBall_spec a).2.2]
  exact fun _ => ⟨le_rfl, le_rfl⟩

theorem B.lowerBall_spec (a : B) :
    (a.lowerBall).ok = a.ok ∧ (a.lowerBall).lbOf = a.lbOf ∧ Bin a.lowerBall a.lbOf := by
  have hlb : (a.lowerBall).lbOf = a.lbOf := by
    unfold B.lowerBall B.lbOf B.mid B.rad
    simp only [Nat.sub_eq]
    rw [natsub_cast a.M a.R]
    ring
  refine ⟨rfl, hlb, ?_⟩
  rw [Bin_iff_Icc, hlb]
  refine ⟨le_rfl, ?_⟩
  rw [← hlb]
  unfold B.lbOf B.ubOf B.rad
  have hrad : (0 : ℝ) ≤ ((a.lowerBall).R : ℝ) / 2 ^ 96 := by positivity
  linarith

theorem Bmem_lowerBall_lbOf (a : B) : Bmem a.lowerBall a.lbOf :=
  Bmem_of_Bin (B.lowerBall_spec a).2.2

private theorem mk_ok (m r : ℕ) (k : Bool) : (B.mk m r k).ok = k := rfl

private theorem mk_mid (m r : ℕ) (k : Bool) :
    (B.mk m r k).mid = ((m : ℝ) - 2 ^ 192) / 2 ^ 96 := rfl

private theorem mk_rad (m r : ℕ) (k : Bool) :
    (B.mk m r k).rad = (r : ℝ) / 2 ^ 96 := rfl

private theorem mk_rad_zero (m : ℕ) (k : Bool) : (B.mk m 0 k).rad = 0 := by
  rw [mk_rad, Nat.cast_zero, zero_div]

private theorem absMax_eq (a : B) :
    a.absMax = B.mk (Nat.add B.cO (Nat.add (B.am a) a.R)) 0 a.ok := rfl

private theorem absMax_mid_aux (X R : ℕ) (k : Bool) :
    (B.mk (Nat.add B.cO (Nat.add X R)) 0 k).mid = ((X : ℝ) + (R : ℝ)) / 2 ^ 96 := by
  rw [mk_mid]
  simp only [Nat.add_eq]
  push_cast
  rw [cO_cast96]
  ring

theorem B.absMax_spec {a : B} {x : ℝ} (hx : Bin a x) :
    (a.absMax).ok = a.ok ∧ (a.absMax).rad = 0 ∧ 0 ≤ (a.absMax).mid ∧ |x| ≤ (a.absMax).mid := by
  have hmid : (a.absMax).mid = (|(a.M : ℝ) - 2 ^ 192| + (a.R : ℝ)) / 2 ^ 96 := by
    rw [(congrArg B.mid (absMax_eq a)).trans (absMax_mid_aux (B.am a) a.R a.ok), am_cast96]
  refine ⟨(congrArg B.ok (absMax_eq a)).trans (mk_ok _ _ _),
    (congrArg B.rad (absMax_eq a)).trans (mk_rad_zero _ _), ?_, ?_⟩
  · rw [hmid]; positivity
  · rw [hmid]
    have hS : (0 : ℝ) < 2 ^ 96 := by positivity
    rw [le_div_iff₀ hS]
    have hxa := (Bin_iff_scaled a x).mp hx
    have h1 : |x * 2 ^ 96| ≤ |(a.M : ℝ) - 2 ^ 192| + (a.R : ℝ) := by
      have htri := abs_sub_abs_le_abs_sub (x * 2 ^ 96) ((a.M : ℝ) - 2 ^ 192)
      linarith only [hxa, htri]
    rwa [abs_mul, abs_of_pos hS] at h1

private theorem lower01_eq (a : B) :
    a.lower01 = B.mk (Nat.add B.cO (B.natMin B.cS (B.loNat a))) 0 a.ok := rfl

private theorem upper01_eq (a : B) :
    a.upper01 = B.mk (Nat.add B.cO (B.natMin B.cS (B.hiNat a))) 0 a.ok := rfl

private theorem clamp01_mid (X : ℕ) (k : Bool) :
    (B.mk (Nat.add B.cO (B.natMin B.cS X)) 0 k).mid =
      Min.min ((2 : ℝ) ^ 96) (X : ℝ) / 2 ^ 96 := by
  rw [mk_mid]
  simp only [Nat.add_eq, natMin_eq_min]
  push_cast
  rw [cO_cast96, cS_cast96]
  ring

theorem B.lower01_upper01_spec {a : B} {x : ℝ} (hx : Bin a x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (a.lower01).ok = a.ok ∧ (a.upper01).ok = a.ok ∧
    (a.lower01).rad = 0 ∧ (a.upper01).rad = 0 ∧
    0 ≤ (a.lower01).mid ∧ (a.lower01).mid ≤ x ∧
    x ≤ (a.upper01).mid ∧ (a.upper01).mid ≤ 1 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hlo_mid : (a.lower01).mid = Min.min ((2 : ℝ) ^ 96) (B.loNat a : ℝ) / 2 ^ 96 :=
    (congrArg B.mid (lower01_eq a)).trans (clamp01_mid (B.loNat a) a.ok)
  have hhi_mid : (a.upper01).mid = Min.min ((2 : ℝ) ^ 96) (B.hiNat a : ℝ) / 2 ^ 96 :=
    (congrArg B.mid (upper01_eq a)).trans (clamp01_mid (B.hiNat a) a.ok)
  have hxa := (Bin_iff_scaled a x).mp hx
  have hxa1 := (abs_le.mp hxa).1
  have hxa2 := (abs_le.mp hxa).2
  refine ⟨(congrArg B.ok (lower01_eq a)).trans (mk_ok _ _ _),
    (congrArg B.ok (upper01_eq a)).trans (mk_ok _ _ _),
    (congrArg B.rad (lower01_eq a)).trans (mk_rad_zero _ _),
    (congrArg B.rad (upper01_eq a)).trans (mk_rad_zero _ _),
    ?_, ?_, ?_, ?_⟩
  · rw [hlo_mid]; exact div_nonneg (le_min hS.le (Nat.cast_nonneg _)) hS.le
  · rw [hlo_mid, div_le_iff₀ hS]
    have hlo_le : (B.loNat a : ℝ) ≤ x * 2 ^ 96 := by
      unfold B.loNat
      simp only [Nat.sub_eq, Nat.add_eq]
      rcases le_total a.M (B.cO + a.R) with hle | hle
      · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; positivity
      · rw [Nat.cast_sub hle]; push_cast; rw [cO_cast96]; linarith only [hxa1]
    exact le_trans (min_le_right _ _) hlo_le
  · rw [hhi_mid, le_div_iff₀ hS]
    have hhi_ge : x * 2 ^ 96 ≤ (B.hiNat a : ℝ) := by
      unfold B.hiNat
      simp only [Nat.sub_eq, Nat.add_eq]
      rw [natsub_cast (a.M + a.R) B.cO, cO_cast96]
      push_cast
      have hnn : (0 : ℝ) ≤ ((B.cO - (a.M + a.R) : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith only [hxa2, hnn]
    exact le_min (by linarith only [hx1, hS]) hhi_ge
  · rw [hhi_mid, div_le_one hS]
    exact min_le_left _ _

/-- Exact midpoint split: `(B.midPt a b)` has radius `0`, so `lbOf = ubOf = mid`, partitioning
any `[a.lbOf, b.ubOf]` cleanly into `[a.lbOf, m.ubOf] ∪ [m.lbOf, b.ubOf]` without gaps. -/
theorem B.midPt_spec (a b : B) :
    (B.midPt a b).ok = band a.ok b.ok ∧
    (B.midPt a b).rad = 0 ∧
    (B.midPt a b).lbOf = (B.midPt a b).mid ∧
    (B.midPt a b).ubOf = (B.midPt a b).mid := by
  unfold B.midPt B.lbOf B.ubOf B.rad
  refine ⟨rfl, by norm_num, ?_, ?_⟩ <;> simp

theorem B.midPt_split {a b : B} {x : ℝ} (hlo : a.lbOf ≤ x) (hhi : x ≤ b.ubOf) :
    (a.lbOf ≤ x ∧ x ≤ (B.midPt a b).ubOf) ∨ ((B.midPt a b).lbOf ≤ x ∧ x ≤ b.ubOf) := by
  rw [(B.midPt_spec a b).2.2.1, (B.midPt_spec a b).2.2.2]
  rcases le_total x (B.midPt a b).mid with h | h
  · exact Or.inl ⟨hlo, h⟩
  · exact Or.inr ⟨h, hhi⟩

/-! ## Checked Field & Square-Root Operations -/

private theorem Bin_addR96 {a b : B} {x y : ℝ} (k : Bool) (ha : Bin a x) (hb : Bin b y) :
    Bin (B.addR a b k) (x + y) := by
  rw [Bin_iff_scaled] at *
  change |(x + y) * 2 ^ 96 - (((a.M + b.M - B.cO : ℕ) : ℝ) - 2 ^ 192)| ≤
    ((a.R + b.R + (B.cO - (a.M + b.M)) : ℕ) : ℝ)
  rw [natsub_cast, cO_cast96]
  push_cast
  have hr : (0 : ℝ) ≤ ((B.cO - (a.M + b.M) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le] at *
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

private theorem Bin_negR96 {a : B} {x : ℝ} (k : Bool) (ha : Bin a x) : Bin (B.negR a k) (-x) := by
  rw [Bin_iff_scaled] at *
  change |(-x) * 2 ^ 96 - (((B.cO2 - a.M : ℕ) : ℝ) - 2 ^ 192)| ≤ ((a.R + (a.M - B.cO2) : ℕ) : ℝ)
  rw [natsub_cast, cO2_cast96]
  push_cast
  have hr : (0 : ℝ) ≤ ((a.M - B.cO2 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le] at *
  constructor <;> linarith [ha.1, ha.2]

private theorem Bin_mulR96 {a b : B} {x y : ℝ} (k : Bool) (ha : Bin a x) (hb : Bin b y) :
    Bin (B.mulR a b k) (x * y) := by
  rw [Bin_iff_scaled] at *
  have hm := mul_err ha hb
  rw [← am_cast96, ← am_cast96] at hm
  change |x * y * 2 ^ 96 - (((Nat.shiftRight (a.M * b.M + B.cC - Nat.shiftLeft (a.M + b.M) 192) 96
    : ℕ) :
      ℝ) - 2 ^ 192)| ≤ (((Nat.shiftRight (B.am a * b.R + (B.am b + b.R) * a.R) 96 + 3 +
        Nat.shiftRight (Nat.shiftLeft (a.M + b.M) 192 - (a.M * b.M + B.cC)) 96 : ℕ) : ℝ))
  have hQ := shl_cast (a.M + b.M) 192
  push_cast at hQ
  generalize hPd : a.M * b.M + B.cC = P at *
  generalize hQd : Nat.shiftLeft (a.M + b.M) 192 = Q at *
  have hP : (P : ℝ) = (a.M : ℝ) * b.M + (2 ^ 192 * 2 ^ 192 + 2 ^ 192 * 2 ^ 96) := by
    rw [← hPd]; push_cast; rw [cC_cast96]
  generalize hTd : B.am a * b.R + (B.am b + b.R) * a.R = T at *
  have hT : (T : ℝ) = (B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R := by
    rw [← hTd]; push_cast; ring
  obtain ⟨f1, f2⟩ := shr_bounds (P - Q) 96
  obtain ⟨f3, f4⟩ := shr_bounds (Q - P) 96
  obtain ⟨f5, f6⟩ := shr_bounds T 96
  have hPQ := natsub_cast P Q
  generalize Nat.shiftRight (P - Q) 96 = M' at *
  generalize Nat.shiftRight (Q - P) 96 = V' at *
  generalize Nat.shiftRight T 96 = T' at *
  push_cast
  set A := (a.M : ℝ) - 2 ^ 192
  set Bb := (b.M : ℝ) - 2 ^ 192
  have hAB : A * Bb = (P : ℝ) - Q - 2 ^ 192 * 2 ^ 96 := by
    rw [hP, hQ]; simp only [A, Bb]; ring
  have key : x * y * 2 ^ 96 = (x * 2 ^ 96) * (y * 2 ^ 96) / 2 ^ 96 := by field_simp
  rw [key]
  have hm' : |(x * 2 ^ 96) * (y * 2 ^ 96) - A * Bb| ≤ (T : ℝ) := by rw [hT]; exact hm
  rw [abs_le] at hm' ⊢
  have hV : (0 : ℝ) ≤ ((Q - P : ℕ) : ℝ) := Nat.cast_nonneg _
  have hV' : (0 : ℝ) ≤ (V' : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith [hm'.1, hm'.2]

private theorem isNonnegRaw_bounds {a : B} {x : ℝ} (hnn : B.isNonnegRaw a = true) (ha : Bin a x) :
    0 ≤ (B.loNat a : ℝ) ∧ (B.loNat a : ℝ) ≤ x * 2 ^ 96 ∧ x * 2 ^ 96 ≤ (B.hiNat a : ℝ) := by
  have hge : B.cO + a.R ≤ a.M := by
    unfold B.isNonnegRaw at hnn
    cases hblt : Nat.blt a.M (Nat.add B.cO a.R)
    · exact Nat.le_of_not_lt fun hlt => by
        change Nat.blt a.M (B.cO + a.R) = false at hblt
        rw [Nat.blt_eq.mpr hlt] at hblt; cases hblt
    · rw [hblt] at hnn; cases hnn
  have hlo : (B.loNat a : ℝ) = (a.M : ℝ) - 2 ^ 192 - a.R := by
    unfold B.loNat
    simp only [Nat.sub_eq, Nat.add_eq]
    rw [Nat.cast_sub hge, Nat.cast_add, cO_cast96]; ring
  have hhi : (B.hiNat a : ℝ) = (a.M : ℝ) + a.R - 2 ^ 192 := by
    unfold B.hiNat
    simp only [Nat.sub_eq, Nat.add_eq]
    rw [Nat.cast_sub (by omega), Nat.cast_add, cO_cast96]
  have hxa := abs_le.mp ((Bin_iff_scaled a x).mp ha)
  exact ⟨ Nat.cast_nonneg _, by linarith [hxa.1], by linarith [hxa.2] ⟩

private theorem Bin_mulNonnegR96 {a b : B} {x y : ℝ} (k : Bool)
    (hnnA : B.isNonnegRaw a = true) (hnnB : B.isNonnegRaw b = true)
    (ha : Bin a x) (hb : Bin b y) :
    Bin (B.mulNonnegR a b k) (x * y) := by
  obtain ⟨hA0, hA1, hA2⟩ := isNonnegRaw_bounds hnnA ha
  obtain ⟨hB0, hB1, hB2⟩ := isNonnegRaw_bounds hnnB hb
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  unfold B.mulNonnegR
  dsimp only []
  cases hbor : bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0)
  · rw [bsel_false]
    apply Bin_fromNonnegBounds
    · rw [div_le_iff₀ hS]
      have hm1 : (B.loNat a : ℝ) * B.loNat b ≤ (x * 2 ^ 96) * (y * 2 ^ 96) :=
        mul_le_mul hA1 hB1 hB0 (by linarith)
      obtain ⟨s1, _⟩ := shr_bounds (Nat.mul (B.loNat a) (B.loNat b)) 96
      simp only [Nat.mul_eq, Nat.cast_mul] at s1
      have hm2 : ((Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96 : ℕ) : ℝ) * 2 ^ 96 ≤
          (x * y * 2 ^ 96) * 2 ^ 96 := by
        simp only [Nat.mul_eq]
        calc ((Nat.shiftRight (B.loNat a * B.loNat b) 96 : ℕ) : ℝ) * 2 ^ 96
            ≤ (B.loNat a : ℝ) * B.loNat b := s1
          _ ≤ (x * 2 ^ 96) * (y * 2 ^ 96) := hm1
          _ = (x * y * 2 ^ 96) * 2 ^ 96 := by ring
      exact le_of_mul_le_mul_right hm2 hS
    · rw [le_div_iff₀ hS]
      have hm1 : (x * 2 ^ 96) * (y * 2 ^ 96) ≤ (B.hiNat a : ℝ) * B.hiNat b :=
        mul_le_mul hA2 hB2 (by linarith) (by linarith)
      obtain ⟨_, s2⟩ := shr_bounds (Nat.mul (B.hiNat a) (B.hiNat b)) 96
      simp only [Nat.mul_eq, Nat.cast_mul] at s2
      have hm2 : (x * y * 2 ^ 96) * 2 ^ 96 ≤
          ((Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1 : ℕ) : ℝ) * 2 ^ 96 := by
        simp only [Nat.add_eq, Nat.mul_eq]
        push_cast
        calc (x * y * 2 ^ 96) * 2 ^ 96 = (x * 2 ^ 96) * (y * 2 ^ 96) := by ring
          _ ≤ (B.hiNat a : ℝ) * B.hiNat b := hm1
          _ ≤ ((Nat.shiftRight (B.hiNat a * B.hiNat b) 96 : ℕ) + 1) * 2 ^ 96 := s2.le
      exact le_of_mul_le_mul_right hm2 hS
  · rw [bsel_true]
    rcases bor_eq_true_iff.mp hbor with hza | hzb
    · have h0 : B.hiNat a = 0 := Nat.eq_of_beq_eq_true hza
      rw [h0, Nat.cast_zero] at hA2
      have hx0 : x * 2 ^ 96 = 0 := by linarith
      have : x = 0 := (mul_eq_zero.mp hx0).resolve_right hS.ne'
      rw [this, zero_mul]; exact Bin_of_M_eq_cO rfl
    · have h0 : B.hiNat b = 0 := Nat.eq_of_beq_eq_true hzb
      rw [h0, Nat.cast_zero] at hB2
      have hy0 : y * 2 ^ 96 = 0 := by linarith
      have : y = 0 := (mul_eq_zero.mp hy0).resolve_right hS.ne'
      rw [this, mul_zero]; exact Bin_of_M_eq_cO rfl

theorem Bmem_add {a b : B} {x y : ℝ} (ha : Bmem a x) (hb : Bmem b y) :
    Bmem (B.add a b) (x + y) := by
  intro hok
  obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hok
  exact Bin_addR96 _ (ha ha_ok) (hb hb_ok)

theorem Bmem_neg {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.neg a) (-x) := fun hok => Bin_negR96 _ (ha hok)

theorem Bmem_sub {a b : B} {x y : ℝ} (ha : Bmem a x) (hb : Bmem b y) :
    Bmem (B.sub a b) (x - y) := by
  intro hok
  obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hok
  rw [sub_eq_add_neg]
  exact Bin_addR96 _ (ha ha_ok) (Bin_negR96 true (hb hb_ok))

private theorem bsel_ok (c : Bool) (x y : B) : (bsel c x y).ok = bsel c x.ok y.ok := by
  cases c <;> rfl

private theorem bsel_same {α : Type} (c : Bool) (v : α) : bsel c v v = v := by
  cases c <;> rfl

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

theorem Bmem_mul {a b : B} {x y : ℝ} (ha : Bmem a x) (hb : Bmem b y) :
    Bmem (B.mul a b) (x * y) := by
  unfold B.mul
  dsimp only []
  cases hnn : band (B.isNonnegRaw a) (B.isNonnegRaw b)
  · rw [bsel_false]
    intro hok
    obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hok
    exact Bin_mulR96 _ (ha ha_ok) (hb hb_ok)
  · rw [bsel_true]
    intro hok
    rw [mulNonnegR_ok] at hok
    obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hok
    obtain ⟨hnnA, hnnB⟩ := band_eq_true_iff.mp hnn
    exact Bin_mulNonnegR96 _ hnnA hnnB (ha ha_ok) (hb hb_ok)

private theorem Bin_sqR96 {a : B} {x : ℝ} (k : Bool) (ha : Bin a x) :
    Bin (B.sqR a k) (x ^ 2) := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hxa := (Bin_iff_scaled a x).mp ha
  have habs_hi : |x * 2 ^ 96| ≤ (Nat.add (B.am a) a.R : ℝ) := by
    simp only [Nat.add_eq, Nat.cast_add, am_cast96]
    have := abs_sub_abs_le_abs_sub (x * 2 ^ 96) ((a.M : ℝ) - 2 ^ 192)
    linarith
  have habs_lo : (Nat.sub (B.am a) a.R : ℝ) ≤ |x * 2 ^ 96| := by
    simp only [Nat.sub_eq]
    rcases le_total (B.am a) a.R with hle | hle
    · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; exact abs_nonneg _
    · rw [Nat.cast_sub hle, am_cast96]
      have := abs_sub_abs_le_abs_sub ((a.M : ℝ) - 2 ^ 192) (x * 2 ^ 96)
      rw [abs_sub_comm ((a.M : ℝ) - 2 ^ 192) (x * 2 ^ 96)] at this
      linarith
  unfold B.sqR
  dsimp only []
  cases hb : Nat.beq (Nat.add (B.am a) a.R) 0
  · rw [bsel_false]
    apply Bin_fromNonnegBounds
    · rw [div_le_iff₀ hS]
      have h0 : (0 : ℝ) ≤ (Nat.sub (B.am a) a.R : ℝ) := Nat.cast_nonneg _
      have hm1 : (Nat.sub (B.am a) a.R : ℝ) * (Nat.sub (B.am a) a.R : ℝ) ≤
          |x * 2 ^ 96| * |x * 2 ^ 96| :=
        mul_le_mul habs_lo habs_lo h0 (abs_nonneg _)
      obtain ⟨s1, _⟩ := shr_bounds (Nat.mul (Nat.sub (B.am a) a.R) (Nat.sub (B.am a) a.R)) 96
      simp only [Nat.mul_eq, Nat.cast_mul] at s1
      have hm2 :
          ((Nat.shiftRight (Nat.mul (Nat.sub (B.am a) a.R) (Nat.sub (B.am a) a.R)) 96 : ℕ) : ℝ) *
            2 ^ 96 ≤ (x ^ 2 * 2 ^ 96) * 2 ^ 96 := by
        simp only [Nat.mul_eq]
        calc ((Nat.shiftRight ((B.am a - a.R) * (B.am a - a.R)) 96 : ℕ) : ℝ) * 2 ^ 96
            ≤ (Nat.sub (B.am a) a.R : ℝ) * (Nat.sub (B.am a) a.R : ℝ) := s1
          _ ≤ |x * 2 ^ 96| * |x * 2 ^ 96| := hm1
          _ = (x ^ 2 * 2 ^ 96) * 2 ^ 96 := by rw [← sq, sq_abs]; ring
      exact le_of_mul_le_mul_right hm2 hS
    · rw [le_div_iff₀ hS]
      have hm1 : |x * 2 ^ 96| * |x * 2 ^ 96| ≤
          (Nat.add (B.am a) a.R : ℝ) * (Nat.add (B.am a) a.R : ℝ) :=
        mul_le_mul habs_hi habs_hi (abs_nonneg _) (Nat.cast_nonneg _)
      obtain ⟨_, s2⟩ := shr_bounds (Nat.mul (Nat.add (B.am a) a.R) (Nat.add (B.am a) a.R)) 96
      simp only [Nat.mul_eq, Nat.add_eq, Nat.cast_mul, Nat.cast_add] at s2
      have hm2 : (x ^ 2 * 2 ^ 96) * 2 ^ 96 ≤
          ((Nat.add (Nat.shiftRight (Nat.mul (Nat.add (B.am a) a.R) (Nat.add (B.am a) a.R)) 96) 1 :
            ℕ) : ℝ) * 2 ^ 96 := by
        simp only [Nat.add_eq, Nat.mul_eq]
        push_cast
        calc (x ^ 2 * 2 ^ 96) * 2 ^ 96 = |x * 2 ^ 96| * |x * 2 ^ 96| := by rw [← sq, sq_abs]; ring
          _ ≤ ((B.am a : ℝ) + a.R) * ((B.am a : ℝ) + a.R) := by simpa [Nat.add_eq] using hm1
          _ ≤ ((Nat.shiftRight ((B.am a + a.R) * (B.am a + a.R)) 96 : ℕ) + 1) * 2 ^ 96 := s2.le
      exact le_of_mul_le_mul_right hm2 hS
  · rw [bsel_true]
    have h0 : Nat.add (B.am a) a.R = 0 := Nat.eq_of_beq_eq_true hb
    rw [h0, Nat.cast_zero] at habs_hi
    have hx0 : x * 2 ^ 96 = 0 := abs_nonpos_iff.mp habs_hi
    have : x = 0 := (mul_eq_zero.mp hx0).resolve_right hS.ne'
    rw [this, sq, zero_mul]; exact Bin_of_M_eq_cO rfl

private theorem sqR_ok (a : B) (k : Bool) : (B.sqR a k).ok = k :=
  (bsel_ok _ _ _).trans (bsel_same _ k)

theorem Bmem_sq {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.sq a) (x ^ 2) := by
  intro hok
  rw [B.sq, sqR_ok] at hok
  exact Bin_sqR96 _ (ha hok)

theorem ne_zero_of_invV {a : B} {x : ℝ} (hv : B.invV a = true) (ha : Bin a x) : x ≠ 0 := by
  rw [Bin_iff_scaled] at ha
  have hlt : a.R < B.am a := Eq.mp Nat.blt_eq hv
  have hlt' : (a.R : ℝ) < |(a.M : ℝ) - 2 ^ 192| := by rw [← am_cast96]; exact_mod_cast hlt
  intro hx
  rw [hx, zero_mul, zero_sub, abs_neg] at ha
  linarith

private theorem Bin_invR96 {a : B} {x : ℝ} (k : Bool) (hv : B.invV a = true) (ha : Bin a x) :
    Bin (B.invR a k) x⁻¹ := by
  have hne := ne_zero_of_invV hv ha
  rw [Bin_iff_scaled] at *
  have hlt : a.R < B.am a := Eq.mp Nat.blt_eq hv
  have hlt' : (a.R : ℝ) < |(a.M : ℝ) - 2 ^ 192| := by rw [← am_cast96]; exact_mod_cast hlt
  have hRR : a.R * a.R ≤ B.am a * B.am a := Nat.mul_le_mul hlt.le hlt.le
  have hDcast : ((B.invD a : ℕ) : ℝ) = ((a.M : ℝ) - 2 ^ 192) ^ 2 - (a.R : ℝ) ^ 2 := by
    change ((B.am a * B.am a - a.R * a.R : ℕ) : ℝ) = _
    rw [Nat.cast_sub hRR]
    push_cast
    rw [am_cast96]
    have : |(a.M : ℝ) - 2 ^ 192| * |(a.M : ℝ) - 2 ^ 192| = ((a.M : ℝ) - 2 ^ 192) ^ 2 := by
      rw [← sq, sq_abs]
    rw [this]; ring
  have hDpos : 0 < B.invD a := by
    change 0 < B.am a * B.am a - a.R * a.R
    have : a.R * a.R < B.am a * B.am a := Nat.mul_self_lt_mul_self hlt
    omega
  have hpn : ((a.M - B.cO : ℕ) : ℝ) - ((B.cO - a.M : ℕ) : ℝ) = (a.M : ℝ) - 2 ^ 192 := by
    rw [natsub_cast a.M B.cO, cO_cast96]; ring
  change |x⁻¹ * 2 ^ 96 - (((B.cO + Nat.shiftLeft (a.M - B.cO) 192 / B.invD a -
      Nat.shiftLeft (B.cO - a.M) 192 / B.invD a : ℕ) : ℝ) - 2 ^ 192)| ≤
    ((Nat.shiftLeft a.R 192 / B.invD a + 3 +
      (Nat.shiftLeft (B.cO - a.M) 192 / B.invD a - (B.cO + Nat.shiftLeft (a.M - B.cO) 192 / B.invD
        a)) :
        ℕ) : ℝ)
  generalize hDd : B.invD a = D at *
  have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
  obtain ⟨q1, q2⟩ := div_bounds (Nat.shiftLeft (a.M - B.cO) 192) D hDpos
  obtain ⟨q3, q4⟩ := div_bounds (Nat.shiftLeft (B.cO - a.M) 192) D hDpos
  obtain ⟨q5, q6⟩ := div_bounds (Nat.shiftLeft a.R 192) D hDpos
  rw [shl_cast] at q1 q2 q3 q4 q5 q6
  have hres :=
    natsub_cast (B.cO + Nat.shiftLeft (a.M - B.cO) 192 / D) (Nat.shiftLeft (B.cO - a.M) 192 / D)
  generalize Nat.shiftLeft (a.M - B.cO) 192 / D = pq at *
  generalize Nat.shiftLeft (B.cO - a.M) 192 / D = nq at *
  generalize Nat.shiftLeft a.R 192 / D = rq at *
  generalize hp : a.M - B.cO = pn at *
  generalize hn : B.cO - a.M = nn at *
  rw [hres]
  push_cast
  rw [cO_cast96]
  set A := (a.M : ℝ) - 2 ^ 192
  set X := x * 2 ^ 96
  have hR0 : (0 : ℝ) ≤ a.R := Nat.cast_nonneg _
  have hinv := inv_err ha hR0 hlt'
  rw [← hDcast] at hinv
  have hxinv : x⁻¹ * 2 ^ 96 = 2 ^ 192 * X⁻¹ := by
    simp only [X]; field_simp
  rw [hxinv]
  have hO : (0 : ℝ) < 2 ^ 192 := by positivity
  have hinvO : |2 ^ 192 * X⁻¹ - A * 2 ^ 192 / D| ≤ (a.R : ℝ) * 2 ^ 192 / D := by
    have e1 : 2 ^ 192 * X⁻¹ - A * 2 ^ 192 / D = 2 ^ 192 * (X⁻¹ - A / D) := by ring
    rw [e1, abs_mul, abs_of_pos hO]
    calc 2 ^ 192 * |X⁻¹ - A / D| ≤ 2 ^ 192 * ((a.R : ℝ) / D) :=
          mul_le_mul_of_nonneg_left hinv hO.le
      _ = (a.R : ℝ) * 2 ^ 192 / D := by ring
  have hq1 : (pq : ℝ) ≤ (pn : ℝ) * 2 ^ 192 / D := by rw [le_div_iff₀ hDr]; exact q1
  have hq2 : (pn : ℝ) * 2 ^ 192 / D < pq + 1 := by rw [div_lt_iff₀ hDr]; exact q2
  have hq3 : (nq : ℝ) ≤ (nn : ℝ) * 2 ^ 192 / D := by rw [le_div_iff₀ hDr]; exact q3
  have hq4 : (nn : ℝ) * 2 ^ 192 / D < nq + 1 := by rw [div_lt_iff₀ hDr]; exact q4
  have hq6 : (a.R : ℝ) * 2 ^ 192 / D < rq + 1 := by rw [div_lt_iff₀ hDr]; exact q6
  have hc : A * 2 ^ 192 / D = (pn : ℝ) * 2 ^ 192 / D - (nn : ℝ) * 2 ^ 192 / D := by
    rw [← hpn]; ring
  rw [hc] at hinvO
  rw [abs_le] at hinvO ⊢
  have hres0 : (0 : ℝ) ≤ ((nq - (B.cO + pq) : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith [hinvO.1, hinvO.2]

theorem Bmem_inv {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.inv a) x⁻¹ := by
  intro hok
  obtain ⟨ha_ok, hv⟩ := band_eq_true_iff.mp hok
  exact Bin_invR96 _ hv (ha ha_ok)

theorem Bmem_div {a b : B} {x y : ℝ} (ha : Bmem a x) (hb : Bmem b y) :
    Bmem (B.div a b) (x / y) := by
  rw [div_eq_mul_inv]
  exact Bmem_mul ha (Bmem_inv hb)

theorem pos_of_sqrtV {a : B} {x : ℝ} (hv : B.sqrtV a = true) (ha : Bin a x) : 0 < x := by
  rw [Bin_iff_scaled] at ha
  have hv1 := (band_eq_true_iff.mp hv).1
  have hlt : a.R < a.M - B.cO := Eq.mp Nat.blt_eq hv1
  have hMO : B.cO ≤ a.M := by omega
  have hp : ((a.M - B.cO : ℕ) : ℝ) = (a.M : ℝ) - 2 ^ 192 := by rw [Nat.cast_sub hMO, cO_cast96]
  have hlt' : (a.R : ℝ) < (a.M : ℝ) - 2 ^ 192 := by rw [← hp]; exact_mod_cast hlt
  have h := (abs_le.mp ha).1
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have : 0 < x * 2 ^ 96 := by linarith
  exact (mul_pos_iff_of_pos_right hS).mp this

private theorem sqrtE_gt96 {s N : ℕ} (hs : 0 < s) :
    |Real.sqrt N - s| < (B.sqrtE s N : ℝ) := by
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hE : |(s : ℝ) ^ 2 - N| / s < (B.sqrtE s N : ℝ) := by
    change |(s : ℝ) ^ 2 - N| / s < ((((s * s - N) + (N - s * s)) / s + 1 : ℕ) : ℝ)
    have hsum : (((s * s - N) + (N - s * s) : ℕ) : ℝ) = |(s : ℝ) ^ 2 - N| := by
      rcases le_total (s * s) N with h | h
      · have h' : (s : ℝ) ^ 2 ≤ N := by rw [sq]; exact_mod_cast h
        rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]
        push_cast; ring
      · have h' : (N : ℝ) ≤ (s : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h
        rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]
        push_cast; ring
    obtain ⟨_, d2⟩ := div_bounds ((s * s - N) + (N - s * s)) s hs
    rw [hsum] at d2
    push_cast
    rw [div_lt_iff₀ hsr]
    linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hw0 := Real.sqrt_nonneg (N : ℝ)
  have hw2 := Real.sq_sqrt hN0
  have h1 : |Real.sqrt N - s| * (Real.sqrt N + s) = |(s : ℝ) ^ 2 - N| := by
    have hid : (s : ℝ) ^ 2 - N = -((Real.sqrt N - s) * (Real.sqrt N + s)) := by
      linear_combination hw2
    rw [hid, abs_neg, abs_mul, abs_of_pos (add_pos_of_nonneg_of_pos hw0 hsr)]
  have h2 : |Real.sqrt N - s| * s ≤ |Real.sqrt N - s| * (Real.sqrt N + s) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h3 : |Real.sqrt N - s| ≤ |(s : ℝ) ^ 2 - N| / s := by
    rw [le_div_iff₀ hsr]; linarith
  linarith

private theorem sqrtLoNat_le {X : ℕ} (hv : B.sqrtPtV X = true) :
    (B.sqrtLoNat X : ℝ) ≤ Real.sqrt ((X : ℝ) * 2 ^ 96) := by
  unfold B.sqrtPtV at hv
  unfold B.sqrtLoNat
  dsimp only []
  generalize B.newton (Nat.shiftLeft X 96) = s at hv ⊢
  have hN : ((Nat.shiftLeft X 96 : ℕ) : ℝ) = (X : ℝ) * 2 ^ 96 := shl_cast X 96
  generalize Nat.shiftLeft X 96 = N at hN ⊢
  cases hb : Nat.beq X 0
  · rw [hb, bsel_false] at hv
    rw [bsel_false]
    have hs : 0 < s := Eq.mp Nat.blt_eq hv
    have herr := sqrtE_gt96 (N := N) hs
    rw [← hN]
    simp only [Nat.sub_eq]
    rcases le_total s (B.sqrtE s N) with hse | hse
    · rw [Nat.sub_eq_zero_of_le hse, Nat.cast_zero]
      exact Real.sqrt_nonneg _
    · rw [Nat.cast_sub hse]
      linarith [(abs_lt.mp herr).1]
  · rw [bsel_true, Nat.cast_zero]
    exact Real.sqrt_nonneg _

private theorem le_sqrtHiNat {X : ℕ} (hv : B.sqrtPtV X = true) :
    Real.sqrt ((X : ℝ) * 2 ^ 96) ≤ (B.sqrtHiNat X : ℝ) := by
  unfold B.sqrtPtV at hv
  unfold B.sqrtHiNat
  dsimp only []
  generalize B.newton (Nat.shiftLeft X 96) = s at hv ⊢
  have hN : ((Nat.shiftLeft X 96 : ℕ) : ℝ) = (X : ℝ) * 2 ^ 96 := shl_cast X 96
  generalize Nat.shiftLeft X 96 = N at hN ⊢
  cases hb : Nat.beq X 0
  · rw [hb, bsel_false] at hv
    rw [bsel_false]
    have hs : 0 < s := Eq.mp Nat.blt_eq hv
    have herr := sqrtE_gt96 (N := N) hs
    rw [← hN]
    simp only [Nat.add_eq]
    push_cast
    linarith [(abs_lt.mp herr).2]
  · have hX0 : X = 0 := Nat.eq_of_beq_eq_true hb
    rw [bsel_true, hX0]
    simp

private theorem sqrt_div_two_pow96 (X : ℕ) :
    Real.sqrt ((X : ℝ) / 2 ^ 96) = Real.sqrt ((X : ℝ) * 2 ^ 96) / 2 ^ 96 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  rw [eq_div_iff hS.ne']
  have he : (X : ℝ) * 2 ^ 96 = ((X : ℝ) / 2 ^ 96) * (2 ^ 96 * 2 ^ 96) := by field_simp
  rw [he, Real.sqrt_mul (by positivity), Real.sqrt_mul_self hS.le]

private theorem Bin_sqrtNonnegR96 {a : B} {x : ℝ} (k : Bool)
    (hv : B.sqrtNonnegV a = true) (ha : Bin a x) :
    Bin (B.sqrtNonnegR a k) (Real.sqrt x) := by
  obtain ⟨hv_lo, hv_hi⟩ := band_eq_true_iff.mp hv
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hxa := abs_le.mp ((Bin_iff_scaled a x).mp ha)
  unfold B.sqrtNonnegR
  apply Bin_fromNonnegBounds
  · rcases le_total a.M (B.cO + a.R) with hle | hle
    · have hlo0 : B.loNat a = 0 := Nat.sub_eq_zero_of_le hle
      rw [hlo0]
      have h0 : B.sqrtLoNat 0 = 0 := rfl
      rw [h0, Nat.cast_zero, zero_div]
      exact Real.sqrt_nonneg x
    · have hlo_cast : (B.loNat a : ℝ) = (a.M : ℝ) - 2 ^ 192 - a.R := by
        unfold B.loNat
        simp only [Nat.sub_eq, Nat.add_eq]
        rw [Nat.cast_sub hle, Nat.cast_add, cO_cast96]; ring
      have hx_lo : (B.loNat a : ℝ) / 2 ^ 96 ≤ x := by
        rw [div_le_iff₀ hS, hlo_cast]; linarith [hxa.1]
      calc (B.sqrtLoNat (B.loNat a) : ℝ) / 2 ^ 96
          ≤ Real.sqrt ((B.loNat a : ℝ) * 2 ^ 96) / 2 ^ 96 :=
            div_le_div_of_nonneg_right (sqrtLoNat_le hv_lo) hS.le
        _ = Real.sqrt ((B.loNat a : ℝ) / 2 ^ 96) := (sqrt_div_two_pow96 _).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx_lo
  · have hhi_ge : x ≤ (B.hiNat a : ℝ) / 2 ^ 96 := by
      rw [le_div_iff₀ hS]
      unfold B.hiNat
      simp only [Nat.sub_eq, Nat.add_eq]
      rw [natsub_cast (a.M + a.R) B.cO, cO_cast96]
      push_cast
      have : (0 : ℝ) ≤ ((B.cO - (a.M + a.R) : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith [hxa.2]
    calc Real.sqrt x ≤ Real.sqrt ((B.hiNat a : ℝ) / 2 ^ 96) := Real.sqrt_le_sqrt hhi_ge
      _ = Real.sqrt ((B.hiNat a : ℝ) * 2 ^ 96) / 2 ^ 96 := sqrt_div_two_pow96 _
      _ ≤ (B.sqrtHiNat (B.hiNat a) : ℝ) / 2 ^ 96 :=
          div_le_div_of_nonneg_right (le_sqrtHiNat hv_hi) hS.le

private theorem sqrtNonnegR_ok (a : B) (k : Bool) : (B.sqrtNonnegR a k).ok = k := rfl

private theorem sqrtR_ok (a : B) (k : Bool) : (B.sqrtR a k).ok = k := rfl

theorem Bmem_sqrtNonneg {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.sqrtNonneg a) (Real.sqrt x) := by
  intro hok
  rw [B.sqrtNonneg, sqrtNonnegR_ok] at hok
  obtain ⟨ha_ok, hv⟩ := band_eq_true_iff.mp hok
  exact Bin_sqrtNonnegR96 _ hv (ha ha_ok)

theorem Bmem_sqrt {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.sqrt a) (Real.sqrt x) := by
  intro hok
  rw [B.sqrt, sqrtR_ok] at hok
  obtain ⟨ha_ok, hv⟩ := band_eq_true_iff.mp hok
  obtain ⟨_, hv_nn⟩ := band_eq_true_iff.mp hv
  exact Bin_sqrtNonnegR96 _ hv_nn (ha ha_ok)

/-! ## `π` and `√π` Enclosures -/

theorem Bmem_pi : Bmem B.pi Real.pi := by
  unfold B.pi
  refine Bmem_hull
    (Bmem_ofRat 314159265358979323846 100000000000000000000)
    (Bmem_ofRat 314159265358979323847 100000000000000000000)
    ⟨?_, ?_⟩
  · refine le_trans (min_le_left _ _) (le_trans ?_ Real.pi_gt_d20.le)
    norm_num
  · refine le_trans (le_trans Real.pi_lt_d20.le ?_) (le_max_right _ _)
    norm_num

theorem Bmem_sqrtPi : Bmem B.sqrtPi (Real.sqrt Real.pi) :=
  Bmem_sqrt Bmem_pi

/-! ## Certified Comparisons -/

theorem B.pos_sound {a : B} {x : ℝ} (h : B.pos a = true) (hx : Bmem a x) : 0 < x := by
  obtain ⟨hok, hlt⟩ := band_eq_true_iff.mp h
  have ha := (Bin_iff_scaled a x).mp (hx hok)
  have hlt' : B.cO + a.R < a.M := Eq.mp Nat.blt_eq hlt
  have hO : ((B.cO : ℕ) : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
  have hlt'' : (2 : ℝ) ^ 192 + a.R < a.M := by rw [← hO]; exact_mod_cast hlt'
  have h1 := (abs_le.mp ha).1
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  exact (mul_pos_iff_of_pos_right hS).mp (by linarith)

theorem B.nonneg_sound {a : B} {x : ℝ} (h : B.nonneg a = true) (hx : Bmem a x) : 0 ≤ x := by
  obtain ⟨hok, hge⟩ := band_eq_true_iff.mp h
  have ha := (Bin_iff_scaled a x).mp (hx hok)
  have hge' : B.cO + a.R ≤ a.M := by
    cases hblt : Nat.blt a.M (Nat.add B.cO a.R)
    · exact Nat.le_of_not_lt (fun hlt => by
        change Nat.blt a.M (B.cO + a.R) = false at hblt
        rw [Nat.blt_eq.mpr hlt] at hblt; cases hblt)
    · rw [hblt] at hge; cases hge
  have hO : ((B.cO : ℕ) : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
  have hge'' : (2 : ℝ) ^ 192 + a.R ≤ a.M := by rw [← hO]; exact_mod_cast hge'
  have h1 := (abs_le.mp ha).1
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  exact nonneg_of_mul_nonneg_left (by linarith) hS

theorem B.lt_sound {a b : B} {x y : ℝ} (h : B.lt a b = true) (hx : Bmem a x) (hy : Bmem b y) :
    x < y := by
  obtain ⟨hab, hlt⟩ := band_eq_true_iff.mp h
  obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hab
  have hxa := (Bin_iff_scaled a x).mp (hx ha_ok)
  have hyb := (Bin_iff_scaled b y).mp (hy hb_ok)
  have hlt' : a.M + (a.R + b.R) < b.M := Eq.mp Nat.blt_eq hlt
  have hlt'' : (a.M : ℝ) + a.R + b.R < b.M := by
    have : (a.M : ℝ) + ((a.R : ℝ) + b.R) < b.M := by exact_mod_cast hlt'
    linarith
  have h1 := (abs_le.mp hxa).2
  have h2 := (abs_le.mp hyb).1
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hmul : x * 2 ^ 96 < y * 2 ^ 96 := by linarith
  exact lt_of_mul_lt_mul_right hmul hS.le

theorem B.le_sound {a b : B} {x y : ℝ} (h : B.le a b = true) (hx : Bmem a x) (hy : Bmem b y) :
    x ≤ y := by
  obtain ⟨hab, hle⟩ := band_eq_true_iff.mp h
  obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hab
  have hxa := (Bin_iff_scaled a x).mp (hx ha_ok)
  have hyb := (Bin_iff_scaled b y).mp (hy hb_ok)
  have hle' : a.M + (a.R + b.R) ≤ b.M := by
    cases hblt : Nat.blt b.M (Nat.add a.M (Nat.add a.R b.R))
    · exact Nat.le_of_not_lt (fun hlt => by
        change Nat.blt b.M (a.M + (a.R + b.R)) = false at hblt
        rw [Nat.blt_eq.mpr hlt] at hblt; cases hblt)
    · rw [hblt] at hle; cases hle
  have hle'' : (a.M : ℝ) + a.R + b.R ≤ b.M := by
    have : (a.M : ℝ) + ((a.R : ℝ) + b.R) ≤ b.M := by exact_mod_cast hle'
    linarith
  have h1 := (abs_le.mp hxa).2
  have h2 := (abs_le.mp hyb).1
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  exact le_of_mul_le_mul_right (by linarith) hS

theorem B.negPred_sound {a : B} {x : ℝ} (h : B.negPred a = true) (hx : Bmem a x) : x < 0 :=
  B.lt_sound h hx Bmem_zero

theorem B.nonpos_sound {a : B} {x : ℝ} (h : B.nonpos a = true) (hx : Bmem a x) : x ≤ 0 :=
  B.le_sound h hx Bmem_zero

theorem B.exactEq_sound {a b : B} {x y : ℝ} (h : B.exactEq a b = true)
    (hx : Bmem a x) (hy : Bmem b y) : x = y := by
  obtain ⟨hab, hrest⟩ := band_eq_true_iff.mp h
  obtain ⟨ha_ok, hb_ok⟩ := band_eq_true_iff.mp hab
  obtain ⟨hRR, hMM⟩ := band_eq_true_iff.mp hrest
  obtain ⟨haR, hbR⟩ := band_eq_true_iff.mp hRR
  have haR0 : a.R = 0 := Nat.eq_of_beq_eq_true haR
  have hbR0 : b.R = 0 := Nat.eq_of_beq_eq_true hbR
  have hM : a.M = b.M := Nat.eq_of_beq_eq_true hMM
  have hxa := hx ha_ok
  have hyb := hy hb_ok
  unfold Bin B.mid B.rad at hxa hyb
  rw [haR0] at hxa
  rw [hbR0, ← hM] at hyb
  simp only [Nat.cast_zero, zero_div, abs_nonpos_iff, sub_eq_zero] at hxa hyb
  exact hxa.trans hyb.symm

@[simp] theorem B.normNat_eq (n : Nat) : B.normNat n = n := by
  cases n <;> rfl

@[simp] theorem B.normB_eq (a : B) : B.normB a = a := by
  cases a
  simp [B.normB]

@[simp] theorem B.withNat_eq {α : Type} (n : Nat) (k : Nat → α) :
    B.withNat n k = k n := by
  cases n <;> rfl

@[simp] theorem B.withStrict_eq {α : Type} (a : B) (k : B → α) :
    B.withStrict a k = k a := by
  rcases a with ⟨_ | m, _ | r, _ | _⟩ <;> rfl

@[simp] theorem B.withStrict2_eq {α : Type} (ab : B × B) (k : B → B → α) :
    B.withStrict2 ab k = k ab.1 ab.2 := by
  rcases ab with ⟨a0, b0⟩
  simp [B.withStrict2]

/-! ## Exact Dyadic Balls -/

/-- A valid dyadic ball with zero radius. -/
def BExact (a : B) : Prop := a.ok = true ∧ a.R = 0

instance (a : B) : Decidable (BExact a) :=
  inferInstanceAs (Decidable (a.ok = true ∧ a.R = 0))

theorem BExact_zero : BExact B.zero := by decide +kernel
theorem BExact_one : BExact B.one := by decide +kernel
theorem BExact_two : BExact B.two := by decide +kernel
theorem BExact_half : BExact B.half := by decide +kernel

namespace BExact

theorem rad_eq {a : B} (h : BExact a) : a.rad = 0 := by
  simp [B.rad, h.2]

theorem lbOf_eq {a : B} (h : BExact a) : a.lbOf = a.mid := by
  simp [B.lbOf, h.rad_eq]

theorem ubOf_eq {a : B} (h : BExact a) : a.ubOf = a.mid := by
  simp [B.ubOf, h.rad_eq]

theorem bin_mid {a : B} (h : BExact a) : Bin a a.mid := by
  rw [Bin_iff_Icc, h.lbOf_eq, h.ubOf_eq]; exact ⟨le_rfl, le_rfl⟩

theorem bmem_mid {a : B} (h : BExact a) : Bmem a a.mid :=
  Bmem_of_Bin h.bin_mid

theorem eq_of_bmem {a : B} {x : ℝ} (h : BExact a) (hx : Bmem a x) : x = a.mid := by
  have hbin := (Bin_iff_Icc a x).mp (hx h.1)
  rw [h.lbOf_eq, h.ubOf_eq] at hbin
  linarith [hbin.1, hbin.2]

theorem mid_le_iff_M_le {a b : B} : a.mid ≤ b.mid ↔ a.M ≤ b.M := by
  unfold B.mid
  have hpos : (0 : ℝ) < 2 ^ 96 := by positivity
  rw [div_le_div_iff_of_pos_right hpos, sub_le_sub_iff_right]
  exact_mod_cast Iff.rfl

theorem midPt {a b : B} (ha : BExact a) (hb : BExact b) : BExact (B.midPt a b) := by
  refine ⟨?_, rfl⟩
  simp [B.midPt, ha.1, hb.1, band]

theorem midPt_bounds {a b : B} (hle : a.mid ≤ b.mid) :
    a.mid ≤ (B.midPt a b).mid ∧ (B.midPt a b).mid ≤ b.mid := by
  have hM : a.M ≤ b.M := mid_le_iff_M_le.mp hle
  have hmM : (B.midPt a b).M = (a.M + b.M) / 2 := by
    simp only [B.midPt, Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow, Nat.add_eq]
  exact ⟨mid_le_iff_M_le.mpr (by omega), mid_le_iff_M_le.mpr (by omega)⟩

theorem lbOf_eq_ubOf {a : B} (ha : BExact a) : a.lbOf = a.ubOf := by
  rw [ha.lbOf_eq, ha.ubOf_eq]

theorem endpoints_of_bmem {a : B} {x : ℝ} (ha : BExact a) (hx : Bmem a x) :
    a.lbOf = x ∧ a.ubOf = x :=
  ⟨ha.lbOf_eq.trans (ha.eq_of_bmem hx).symm, ha.ubOf_eq.trans (ha.eq_of_bmem hx).symm⟩

theorem midPt_endpoint_bounds {a b : B} {u : ℝ} (ha : BExact a) (hb : BExact b)
    (hlo : a.lbOf ≤ u) (hhi : u ≤ b.ubOf) :
    a.lbOf ≤ (a.midPt b).mid ∧ (a.midPt b).mid ≤ b.ubOf := by
  rw [ha.lbOf_eq] at hlo ⊢
  rw [hb.ubOf_eq] at hhi ⊢
  exact midPt_bounds (hlo.trans hhi)

theorem upperBall {a : B} (hok : a.ok = true) : BExact a.upperBall :=
  ⟨hok, rfl⟩

theorem lowerBall_of_ge {a : B} (hok : a.ok = true) (hR : a.R ≤ a.M) :
    BExact a.lowerBall ∧ a.lowerBall.mid = a.lbOf := by
  have hR0 : a.lowerBall.R = 0 := by simp only [B.lowerBall, Nat.sub_eq]; omega
  have hex : BExact a.lowerBall := ⟨hok, hR0⟩
  have hlb := (B.lowerBall_spec a).2.1
  rw [hex.lbOf_eq] at hlb
  exact ⟨hex, hlb⟩

theorem lowerBall_eq {a : B} (ha : BExact a) : a.lowerBall = a := by
  cases a with
  | mk M R ok =>
    have hR : R = 0 := ha.2
    subst hR
    simp only [B.lowerBall, Nat.sub_eq, Nat.sub_zero, Nat.zero_sub]

theorem upperBall_eq {a : B} (ha : BExact a) : a.upperBall = a := by
  cases a with
  | mk M R ok =>
    have hR : R = 0 := ha.2
    subst hR
    rfl

theorem one_sub_exact {v : B} (hv : BExact v) (h0 : 0 ≤ v.mid) (h1 : v.mid ≤ 1) :
    BExact (B.sub B.one v) ∧ (B.sub B.one v).mid = 1 - v.mid := by
  have hv0 : B.cO ≤ v.M := by
    have h0' : B.zero.mid ≤ v.mid := by rwa [← BExact_zero.eq_of_bmem Bmem_zero]
    exact mid_le_iff_M_le.mp h0'
  have hv1 : v.M ≤ B.cO + B.cS := by
    have h1' : v.mid ≤ B.one.mid := by rwa [← BExact_one.eq_of_bmem Bmem_one]
    have hM := mid_le_iff_M_le.mp h1'
    simpa only [B.one, Nat.add_eq] using hM
  have hcO2 : B.cO2 = 2 * B.cO := by unfold B.cO2 B.cO; decide
  have hcS : B.cS < B.cO := by unfold B.cS B.cO; decide
  have hR : (B.sub B.one v).R = 0 := by
    simp only [B.sub, B.subR, B.addR, B.negR, B.one, hv.2, hcO2, Nat.add_eq, Nat.sub_eq]
    omega
  have hok : (B.sub B.one v).ok = true := by
    change band B.one.ok v.ok = true
    simp [B.one, hv.1, band]
  have hex : BExact (B.sub B.one v) := ⟨hok, hR⟩
  have hmem : Bmem (B.sub B.one v) (1 - v.mid) := Bmem_sub Bmem_one hv.bmem_mid
  exact ⟨hex, (hex.eq_of_bmem hmem).symm⟩

end BExact

/-- The real midpoint of the exact ball for zero. -/
theorem B.zero_mid : B.zero.mid = 0 := (BExact_zero.eq_of_bmem Bmem_zero).symm

/-- The real midpoint of the exact ball for one. -/
theorem B.one_mid : B.one.mid = 1 := (BExact_one.eq_of_bmem Bmem_one).symm

/-- The real midpoint of the exact ball for two. -/
theorem B.two_mid : B.two.mid = 2 := (BExact_two.eq_of_bmem Bmem_two).symm

end YuHalf.Cert
