/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Kernel.Check0
public import LeanPool.YuHalfStability.YuHalf.Cert.Check2Eval

/-!
# `YuHalf.Check2.Reg123_Ball`: Ball96 Endpoint, Exact-Box Cover, and Corner-Constant Helpers

Shared pure-ball and interval-enclosure lemmas for Check 2 Regions 1–3c.
-/

@[expose] public section

namespace YuHalf.Check2

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel

/-! ## Auxiliary Mirror Definitions (Defeq to `Regions123.TwoPtIneq` and `Regions123.Box3`) -/

/-- Analytic pair inequality stated with the explicit band parameters. -/
def TwoPtIneqAux (al mu lam p0 p1 d : ℝ) : Prop :=
  0 ≤ DTwoPt p0 p1 d ∧
  mu * (sReal d) ^ 2 * (shTwoPt p0 p1) ^ 2 ≤
    DTwoPt p0 p1 d * (SpairTwoPt al p0 p1 + lam * DTwoPt p0 p1 d)

/-- Membership of three real coordinates in the dyadic box supplied by a certificate. -/
def Box3Aux (x0 y0 x1 y1 x2 y2 : B) (u0 u1 u2 : ℝ) : Prop :=
  (x0.lbOf ≤ u0 ∧ u0 ≤ y0.ubOf) ∧
  (x1.lbOf ≤ u1 ∧ u1 ≤ y1.ubOf) ∧
  (x2.lbOf ≤ u2 ∧ u2 ≤ y2.ubOf)

/-! ## Basic `B.rad`, `lbOf`, `ubOf`, and `.ok` Propagation -/

theorem B.rad_nonneg (a : B) : 0 ≤ a.rad := by
  unfold B.rad; positivity

theorem B.lbOf_le_mid (a : B) : a.lbOf ≤ a.mid := by
  unfold B.lbOf; linarith [B.rad_nonneg a]

theorem B.mid_le_ubOf (a : B) : a.mid ≤ a.ubOf := by
  unfold B.ubOf; linarith [B.rad_nonneg a]

theorem B.lbOf_le_ubOf (a : B) : a.lbOf ≤ a.ubOf :=
  (B.lbOf_le_mid a).trans (B.mid_le_ubOf a)

theorem Bin_lbOf (a : B) : Bin a a.lbOf := by
  rw [Bin_iff_Icc]; exact ⟨le_rfl, B.lbOf_le_ubOf a⟩

theorem Bin_ubOf (a : B) : Bin a a.ubOf := by
  rw [Bin_iff_Icc]; exact ⟨B.lbOf_le_ubOf a, le_rfl⟩

theorem Bmem_lbOf (a : B) : Bmem a a.lbOf := Bmem_of_Bin (Bin_lbOf a)
theorem Bmem_ubOf (a : B) : Bmem a a.ubOf := Bmem_of_Bin (Bin_ubOf a)

theorem B.cO_eq : ((B.cO : ℕ) : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
theorem B.cS_eq : ((B.cS : ℕ) : ℝ) = 2 ^ 96 := by unfold B.cS; norm_num

theorem mul_le_mul_of_nonneg_right_val {a1 a2 b1 b2 : ℝ}
    (ha0 : 0 ≤ a1) (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hb2 : 0 ≤ b2) :
    a1 * b1 ≤ a2 * b2 := by
  rcases le_or_gt 0 b1 with hb1 | hb1
  · exact mul_le_mul ha hb hb1 (ha0.trans ha)
  · exact (mul_nonpos_of_nonneg_of_nonpos ha0 hb1.le).trans (mul_nonneg (ha0.trans ha) hb2)

private theorem mk_ok (m r : ℕ) (k : Bool) : (B.mk m r k).ok = k := rfl

private theorem ok_bsel_eq (c : Bool) {x y : B} {k : Bool} (hx : x.ok = k) (hy : y.ok = k) :
    (bsel c x y).ok = k := by
  cases c
  · exact hy
  · exact hx

private theorem fromNonnegBounds_eq_mk (lo hi : ℕ) (k : Bool) :
    B.fromNonnegBounds lo hi k =
      B.mk (Nat.add B.cO (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1))
        (B.natMax
          (Nat.sub (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1) lo)
          (Nat.sub hi (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1)))
        k := rfl

private theorem fromNonnegBounds_ok_eq (lo hi : ℕ) (k : Bool) :
    (B.fromNonnegBounds lo hi k).ok = k :=
  (congrArg B.ok (fromNonnegBounds_eq_mk lo hi k)).trans (mk_ok _ _ _)

private theorem mulNonnegR_eq_bsel (a b : B) (k : Bool) :
    B.mulNonnegR a b k =
      bsel (bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0))
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1)
          k) := rfl

private theorem mulNonnegR_ok_eq (a b : B) (k : Bool) : (B.mulNonnegR a b k).ok = k :=
  (congrArg B.ok (mulNonnegR_eq_bsel a b k)).trans
    (ok_bsel_eq _ (mk_ok _ _ k) (fromNonnegBounds_ok_eq _ _ k))

private theorem mulR_eq_mk (a b : B) (k : Bool) :
    B.mulR a b k =
      B.mk (Nat.shiftRight (Nat.sub (Nat.add (Nat.mul a.M b.M) B.cC) (Nat.shiftLeft (Nat.add a.M
        b.M) 192)) 96)
        (Nat.add
          (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (B.am a) b.R) (Nat.mul (Nat.add (B.am b) b.R)
            a.R)) 96) 3)
          (Nat.shiftRight (Nat.sub (Nat.shiftLeft (Nat.add a.M b.M) 192) (Nat.add (Nat.mul a.M b.M)
            B.cC)) 96))
        k := rfl

private theorem mulR_ok_eq (a b : B) (k : Bool) : (B.mulR a b k).ok = k :=
  (congrArg B.ok (mulR_eq_mk a b k)).trans (mk_ok _ _ _)

private theorem mul_eq_bsel (a b : B) :
    B.mul a b =
      bsel (band (B.isNonnegRaw a) (B.isNonnegRaw b))
        (B.mulNonnegR a b (band a.ok b.ok))
        (B.mulR a b (band a.ok b.ok)) := rfl

private theorem absMax_eq_mk (a : B) :
    a.absMax = B.mk (Nat.add B.cO (Nat.add (B.am a) a.R)) 0 a.ok := rfl

private theorem add_eq_mk (a b : B) :
    B.add a b =
      B.mk (Nat.sub (Nat.add a.M b.M) B.cO)
        (Nat.add (Nat.add a.R b.R) (Nat.sub B.cO (Nat.add a.M b.M)))
        (band a.ok b.ok) := rfl

private theorem negR_eq_mk (a : B) (k : Bool) :
    B.negR a k = B.mk (Nat.sub B.cO2 a.M) (Nat.add a.R (Nat.sub a.M B.cO2)) k := rfl

private theorem sub_eq_addR (a b : B) :
    B.sub a b =
      B.mk (Nat.sub (Nat.add a.M (B.negR b true).M) B.cO)
        (Nat.add (Nat.add a.R (B.negR b true).R) (Nat.sub B.cO (Nat.add a.M (B.negR b true).M)))
        (band a.ok b.ok) := rfl

private theorem inv_eq_mk (a : B) :
    B.inv a =
      B.mk (Nat.sub (Nat.add B.cO (Nat.div (Nat.shiftLeft (Nat.sub a.M B.cO) 192) (B.invD a)))
          (Nat.div (Nat.shiftLeft (Nat.sub B.cO a.M) 192) (B.invD a)))
        (Nat.add (Nat.add (Nat.div (Nat.shiftLeft a.R 192) (B.invD a)) 3)
          (Nat.sub (Nat.div (Nat.shiftLeft (Nat.sub B.cO a.M) 192) (B.invD a))
            (Nat.add B.cO (Nat.div (Nat.shiftLeft (Nat.sub a.M B.cO) 192) (B.invD a)))))
        (band a.ok (B.invV a)) := rfl

private theorem fromShifted_eq_mk (loShift hiExact shift : ℕ) (k : Bool) :
    B.fromShifted loShift hiExact shift k =
      B.mk (Nat.shiftRight (Nat.sub (Nat.add loShift hiExact) shift) 1)
        (Nat.add
          (Nat.add (Nat.shiftRight (Nat.sub (Nat.add hiExact shift) loShift) 1) 2)
          (Nat.add (Nat.sub shift (Nat.add loShift hiExact))
            (Nat.sub loShift (Nat.add hiExact shift))))
        k := rfl

private theorem fromShifted_ok_eq (loShift hiExact shift : ℕ) (k : Bool) :
    (B.fromShifted loShift hiExact shift k).ok = k :=
  (congrArg B.ok (fromShifted_eq_mk loShift hiExact shift k)).trans (mk_ok _ _ _)

theorem B.ok_add (a b : B) : (B.add a b).ok = band a.ok b.ok :=
  (congrArg B.ok (add_eq_mk a b)).trans (mk_ok _ _ _)
theorem B.ok_neg (a : B) : (B.neg a).ok = a.ok :=
  (congrArg B.ok (negR_eq_mk a a.ok)).trans (mk_ok _ _ _)
theorem B.ok_sub (a b : B) : (B.sub a b).ok = band a.ok b.ok :=
  (congrArg B.ok (sub_eq_addR a b)).trans (mk_ok _ _ _)
private theorem sq_eq_bsel (a : B) :
    B.sq a =
      bsel (Nat.beq (Nat.add (B.am a) a.R) 0)
        ⟨B.cO, 0, a.ok⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (Nat.sub (B.am a) a.R) (Nat.sub (B.am a) a.R)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (B.am a) a.R) (Nat.add (B.am a) a.R)) 96) 1)
          a.ok) := rfl

theorem B.ok_sq (a : B) : (B.sq a).ok = a.ok :=
  (congrArg B.ok (sq_eq_bsel a)).trans (ok_bsel_eq _ (mk_ok _ _ a.ok) (fromNonnegBounds_ok_eq _ _
    a.ok))
theorem B.ok_mul_eq (a b : B) : (B.mul a b).ok = band a.ok b.ok :=
  (congrArg B.ok (mul_eq_bsel a b)).trans (ok_bsel_eq _ (mulNonnegR_ok_eq _ _ _) (mulR_ok_eq _ _ _))
theorem B.ok_inv_eq (a : B) : (B.inv a).ok = band a.ok (B.invV a) :=
  (congrArg B.ok (inv_eq_mk a)).trans (mk_ok _ _ _)
theorem B.ok_sqrt_eq (a : B) : (B.sqrt a).ok = band a.ok (B.sqrtV a) :=
  fromNonnegBounds_ok_eq _ _ _
theorem B.ok_sqrtNonneg_eq (a : B) : (B.sqrtNonneg a).ok = band a.ok (B.sqrtNonnegV a) :=
  fromNonnegBounds_ok_eq _ _ _
theorem B.ok_hull (a b : B) : (B.hull a b).ok = band a.ok b.ok :=
  fromShifted_ok_eq _ _ _ _
theorem B.ok_max (a b : B) : (B.max a b).ok = band a.ok b.ok :=
  fromShifted_ok_eq _ _ _ _
theorem B.ok_min (a b : B) : (B.min a b).ok = band a.ok b.ok :=
  fromShifted_ok_eq _ _ _ _
theorem B.ok_inter (a b : B) : (B.inter a b).ok = band a.ok b.ok :=
  fromShifted_ok_eq _ _ _ _
theorem B.ok_interOpt (a b : B) : (B.interOpt a b).ok = a.ok :=
  ok_bsel_eq _ (fromShifted_ok_eq _ _ _ _) rfl
theorem B.ok_upperBall (a : B) : a.upperBall.ok = a.ok := (B.upperBall_spec a).1
theorem B.ok_lowerBall (a : B) : a.lowerBall.ok = a.ok := (B.lowerBall_spec a).1
theorem B.ok_absMax (a : B) : a.absMax.ok = a.ok :=
  (congrArg B.ok (absMax_eq_mk a)).trans (mk_ok _ _ _)

theorem B.ok_mul {a b : B} (h : (B.mul a b).ok = true) : a.ok = true ∧ b.ok = true := by
  rwa [B.ok_mul_eq, band_eq_true_iff] at h

theorem B.ok_inv {a : B} (h : (B.inv a).ok = true) : a.ok = true ∧ B.invV a = true :=
  band_eq_true_iff.mp h

theorem B.ok_div {a b : B} (h : (B.div a b).ok = true) :
    a.ok = true ∧ b.ok = true ∧ B.invV b = true := by
  obtain ⟨ha, hbi⟩ := B.ok_mul h
  obtain ⟨hb, hv⟩ := B.ok_inv hbi
  exact ⟨ha, hb, hv⟩

theorem B.ok_sqrt {a : B} (h : (B.sqrt a).ok = true) : a.ok = true ∧ B.sqrtV a = true :=
  band_eq_true_iff.mp h

theorem B.ok_sqrtNonneg {a : B} (h : (B.sqrtNonneg a).ok = true) :
    a.ok = true ∧ B.sqrtNonnegV a = true :=
  band_eq_true_iff.mp h

theorem B.ok_pos {a : B} (h : B.pos a = true) : a.ok = true := (band_eq_true_iff.mp h).1
theorem B.ok_nonneg {a : B} (h : B.nonneg a = true) : a.ok = true := (band_eq_true_iff.mp h).1
theorem B.ok_lt {a b : B} (h : B.lt a b = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp (band_eq_true_iff.mp h).1
theorem B.ok_le {a b : B} (h : B.le a b = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp (band_eq_true_iff.mp h).1

/-! ## Nonnegativity of `fromNonnegBounds`, `sq`, and `sqrtNonneg` Lower Endpoints -/

theorem B.lbOf_nonneg_of_cO_add_R_le {a : B} (h : B.cO + a.R ≤ a.M) : 0 ≤ a.lbOf := by
  unfold B.lbOf B.mid B.rad
  have hpos : (0 : ℝ) < 2 ^ 96 := by positivity
  rw [← sub_div]
  apply div_nonneg _ hpos.le
  have hcast : ((B.cO : ℝ) + (a.R : ℝ)) ≤ (a.M : ℝ) := by exact_mod_cast h
  rw [B.cO_eq] at hcast
  linarith

theorem B.fromNonnegBounds_lbOf_nonneg (lo hi : Nat) (k : Bool) :
    0 ≤ (B.fromNonnegBounds lo hi k).lbOf := by
  apply B.lbOf_nonneg_of_cO_add_R_le
  unfold B.fromNonnegBounds B.natMax
  dsimp only
  set mid := Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1
  have hmid : mid = (lo + hi + 1) / 2 := by
    simp only [mid, Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow, Nat.add_eq]
  simp only [Nat.add_eq, Nat.sub_eq]
  cases hblt : Nat.blt (mid - lo) (hi - mid) <;> dsimp [bsel] <;> omega

theorem B.sq_lbOf_nonneg (a : B) : 0 ≤ (B.sq a).lbOf := by
  unfold B.sq B.sqR
  dsimp only
  cases Nat.beq (Nat.add (B.am a) a.R) 0
  · exact B.fromNonnegBounds_lbOf_nonneg _ _ _
  · exact B.lbOf_nonneg_of_cO_add_R_le (by dsimp [bsel]; omega)

theorem B.sqrtNonneg_lbOf_nonneg (a : B) : 0 ≤ (B.sqrtNonneg a).lbOf :=
  B.fromNonnegBounds_lbOf_nonneg _ _ _

theorem B.sqrt_lbOf_nonneg (a : B) : 0 ≤ (B.sqrt a).lbOf :=
  B.fromNonnegBounds_lbOf_nonneg _ _ _

/-! ## Radius-Zero Exact Balls (`BExact`) and Sub-Box Cover Soundness -/

/-- A valid dyadic ball with zero radius. -/
def BExact (a : B) : Prop := a.ok = true ∧ a.R = 0

instance (a : B) : Decidable (BExact a) :=
  inferInstanceAs (Decidable (a.ok = true ∧ a.R = 0))

theorem B.zero_mid : B.zero.mid = 0 := by
  unfold B.zero B.mid; rw [B.cO_eq]; norm_num

theorem B.one_mid : B.one.mid = 1 := by
  unfold B.one B.mid; rw [Nat.add_eq]; push_cast; rw [B.cO_eq, B.cS_eq]; ring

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

theorem upperBall {a : B} (hok : a.ok = true) : BExact a.upperBall :=
  ⟨hok, rfl⟩

theorem lowerBall_of_ge {a : B} (hok : a.ok = true) (hR : a.R ≤ a.M) :
    BExact a.lowerBall ∧ a.lowerBall.mid = a.lbOf := by
  have hR0 : a.lowerBall.R = 0 := by simp only [B.lowerBall, Nat.sub_eq]; omega
  have hex : BExact a.lowerBall := ⟨hok, hR0⟩
  have hlb := (B.lowerBall_spec a).2.1
  rw [hex.lbOf_eq] at hlb
  exact ⟨hex, hlb⟩

theorem one_sub_exact {v : B} (hv : BExact v) (h0 : 0 ≤ v.mid) (h1 : v.mid ≤ 1) :
    BExact (B.sub B.one v) ∧ (B.sub B.one v).mid = 1 - v.mid := by
  have hv0 : B.cO ≤ v.M := by
    have h0' : B.zero.mid ≤ v.mid := by rwa [B.zero_mid]
    exact mid_le_iff_M_le.mp h0'
  have hv1 : v.M ≤ B.cO + B.cS := by
    have h1' : v.mid ≤ B.one.mid := by rwa [B.one_mid]
    have hM := mid_le_iff_M_le.mp h1'
    simpa only [B.one, Nat.add_eq] using hM
  have hcO2 : B.cO2 = 2 * B.cO := by unfold B.cO2 B.cO; decide
  have hcS : B.cS < B.cO := by unfold B.cS B.cO; decide
  have hR : (B.sub B.one v).R = 0 := by
    simp only [B.sub, B.subR, B.addR, B.negR, B.one, hv.2, hcO2, Nat.add_eq, Nat.sub_eq]
    omega
  have hok : (B.sub B.one v).ok = true := by
    rw [B.ok_sub]; simp [B.one, hv.1, band]
  have hex : BExact (B.sub B.one v) := ⟨hok, hR⟩
  have hmem : Bmem (B.sub B.one v) (1 - v.mid) := Bmem_sub Bmem_one hv.bmem_mid
  exact ⟨hex, (hex.eq_of_bmem hmem).symm⟩

end BExact

theorem BExact_zero : BExact B.zero := by decide +kernel
theorem BExact_one : BExact B.one := by decide +kernel
theorem BExact_half : BExact B.half := by decide +kernel
theorem BExact_pMid : BExact pMid := by decide +kernel
theorem BExact_pQuad : BExact pQuad := by decide +kernel
theorem BExact_tQuad : BExact tQuad := by decide +kernel
theorem BExact_t1Corner : BExact t1Corner := by decide +kernel
theorem BExact_delta0 : BExact delta0 := by decide +kernel
theorem BExact_delta1 : BExact delta1 := by decide +kernel
theorem BExact_threeFour : BExact (B.ofRat 3 4) := by decide +kernel
theorem BExact_1024 : BExact (B.ofInt 1024) := by decide +kernel
theorem BExact_oneSubDelta1 : BExact (B.sub B.one delta1) := by decide +kernel

theorem mid_zero : B.zero.mid = 0 := B.zero_mid
theorem mid_one : B.one.mid = 1 := B.one_mid
theorem mid_pMid : pMid.mid = 1 / 2 := (BExact_pMid.eq_of_bmem Bmem_half).symm
theorem mid_pQuad : pQuad.mid = 63 / 64 := by
  have h := BExact_pQuad.eq_of_bmem (Bmem_ofRat 63 64); norm_num at h; exact h.symm
theorem mid_tQuad : tQuad.mid = 1 / 8 := by
  have h := BExact_tQuad.eq_of_bmem (Bmem_ofRat 1 8); norm_num at h; exact h.symm
theorem mid_t1Corner : t1Corner.mid = 1 / 16 := by
  have h := BExact_t1Corner.eq_of_bmem (Bmem_ofRat 1 16); norm_num at h; exact h.symm
theorem mid_delta1 : delta1.mid = 1 / 256 := by
  have h := BExact_delta1.eq_of_bmem (Bmem_ofRat 1 256); norm_num at h; exact h.symm
theorem mid_threeFour : (B.ofRat 3 4).mid = 3 / 4 := by
  have h := BExact_threeFour.eq_of_bmem (Bmem_ofRat 3 4); norm_num at h; exact h.symm
theorem mid_1024 : (B.ofInt 1024).mid = 1024 := by
  have h := BExact_1024.eq_of_bmem (Bmem_ofInt 1024); norm_num at h; exact h.symm
theorem mid_oneSubDelta1 : (B.sub B.one delta1).mid = 255 / 256 := by
  have h := BExact_oneSubDelta1.eq_of_bmem (Bmem_sub Bmem_one (Bmem_ofRat 1 256))
  norm_num at h; exact h.symm

/-- Sub-box invariant for exact radius-0 boxes inside a root box. -/
structure ExactSubBox (a0 b0 a1 b1 a2 b2 x0 y0 x1 y1 x2 y2 : B) (u0 u1 u2 : ℝ) : Prop where
  ex_x0 : BExact x0
  ex_y0 : BExact y0
  ex_x1 : BExact x1
  ex_y1 : BExact y1
  ex_x2 : BExact x2
  ex_y2 : BExact y2
  b0_lo : a0.mid ≤ x0.mid
  u0_lo : x0.mid ≤ u0
  u0_hi : u0 ≤ y0.mid
  b0_hi : y0.mid ≤ b0.mid
  b1_lo : a1.mid ≤ x1.mid
  u1_lo : x1.mid ≤ u1
  u1_hi : u1 ≤ y1.mid
  b1_hi : y1.mid ≤ b1.mid
  b2_lo : a2.mid ≤ x2.mid
  u2_lo : x2.mid ≤ u2
  u2_hi : u2 ≤ y2.mid
  b2_hi : y2.mid ≤ b2.mid

theorem evalC2Tree_sound_exact {leafFn : B → B → B → B → B → B → Nat → Bool}
    {P : ℝ → ℝ → ℝ → Prop}
    {r0 s0 r1 s1 r2 s2 x0 y0 x1 y1 x2 y2 : B} {t : C2Tree}
    (hEval : evalC2Tree leafFn x0 y0 x1 y1 x2 y2 t = true)
    (hLeaf : ∀ x0 y0 x1 y1 x2 y2 tag u0 u1 u2,
      leafFn x0 y0 x1 y1 x2 y2 tag = true →
      ExactSubBox r0 s0 r1 s1 r2 s2 x0 y0 x1 y1 x2 y2 u0 u1 u2 → P u0 u1 u2) :
    ∀ u0 u1 u2, ExactSubBox r0 s0 r1 s1 r2 s2 x0 y0 x1 y1 x2 y2 u0 u1 u2 → P u0 u1 u2 := by
  induction t generalizing x0 y0 x1 y1 x2 y2 with
  | lf tag =>
    intro u0 u1 u2 hSub
    exact hLeaf x0 y0 x1 y1 x2 y2 tag u0 u1 u2 hEval hSub
  | spX l r ihL ihR =>
    simp only [evalC2Tree, band_eq_true_iff] at hEval
    intro u0 u1 u2 hS
    have hmEx := BExact.midPt hS.ex_x0 hS.ex_y0
    have hmB := BExact.midPt_bounds (hS.u0_lo.trans hS.u0_hi)
    rcases le_total u0 (B.midPt x0 y0).mid with hu | hu
    · exact ihL hEval.1 u0 u1 u2
        { hS with ex_y0 := hmEx, u0_hi := hu, b0_hi := hmB.2.trans hS.b0_hi }
    · exact ihR hEval.2 u0 u1 u2
        { hS with ex_x0 := hmEx, b0_lo := hS.b0_lo.trans hmB.1, u0_lo := hu }
  | spY l r ihL ihR =>
    simp only [evalC2Tree, band_eq_true_iff] at hEval
    intro u0 u1 u2 hS
    have hmEx := BExact.midPt hS.ex_x1 hS.ex_y1
    have hmB := BExact.midPt_bounds (hS.u1_lo.trans hS.u1_hi)
    rcases le_total u1 (B.midPt x1 y1).mid with hu | hu
    · exact ihL hEval.1 u0 u1 u2
        { hS with ex_y1 := hmEx, u1_hi := hu, b1_hi := hmB.2.trans hS.b1_hi }
    · exact ihR hEval.2 u0 u1 u2
        { hS with ex_x1 := hmEx, b1_lo := hS.b1_lo.trans hmB.1, u1_lo := hu }
  | spZ l r ihL ihR =>
    simp only [evalC2Tree, band_eq_true_iff] at hEval
    intro u0 u1 u2 hS
    have hmEx := BExact.midPt hS.ex_x2 hS.ex_y2
    have hmB := BExact.midPt_bounds (hS.u2_lo.trans hS.u2_hi)
    rcases le_total u2 (B.midPt x2 y2).mid with hu | hu
    · exact ihL hEval.1 u0 u1 u2
        { hS with ex_y2 := hmEx, u2_hi := hu, b2_hi := hmB.2.trans hS.b2_hi }
    · exact ihR hEval.2 u0 u1 u2
        { hS with ex_x2 := hmEx, b2_lo := hS.b2_lo.trans hmB.1, u2_lo := hu }

theorem C2Cover_sound_exact {leafFn : B → B → B → B → B → B → Nat → Bool}
    {P : ℝ → ℝ → ℝ → Prop}
    {a0 b0 a1 b1 a2 b2 : B}
    (hCov : C2Cover leafFn a0 b0 a1 b1 a2 b2)
    (hEx : BExact a0 ∧ BExact b0 ∧ BExact a1 ∧ BExact b1 ∧ BExact a2 ∧ BExact b2)
    (hLeaf : ∀ x0 y0 x1 y1 x2 y2 tag u0 u1 u2,
      leafFn x0 y0 x1 y1 x2 y2 tag = true →
      ExactSubBox a0 b0 a1 b1 a2 b2 x0 y0 x1 y1 x2 y2 u0 u1 u2 → P u0 u1 u2) :
    ∀ u0 u1 u2,
      (a0.mid ≤ u0 ∧ u0 ≤ b0.mid) →
      (a1.mid ≤ u1 ∧ u1 ≤ b1.mid) →
      (a2.mid ≤ u2 ∧ u2 ≤ b2.mid) →
      P u0 u1 u2 := by
  suffices hGen : ∀ {x0 y0 x1 y1 x2 y2},
      C2Cover leafFn x0 y0 x1 y1 x2 y2 →
      ∀ u0 u1 u2, ExactSubBox a0 b0 a1 b1 a2 b2 x0 y0 x1 y1 x2 y2 u0 u1 u2 → P u0 u1 u2 by
    intro u0 u1 u2 h0 h1 h2
    exact hGen hCov u0 u1 u2
      ⟨hEx.1, hEx.2.1, hEx.2.2.1, hEx.2.2.2.1, hEx.2.2.2.2.1, hEx.2.2.2.2.2,
       le_rfl, h0.1, h0.2, le_rfl, le_rfl, h1.1, h1.2, le_rfl, le_rfl, h2.1, h2.2, le_rfl⟩
  intro x0 y0 x1 y1 x2 y2 hC
  induction hC with
  | tree t hEval => exact evalC2Tree_sound_exact hEval hLeaf
  | spX _ _ ihL ihR =>
    intro u0 u1 u2 hS
    have hmEx := BExact.midPt hS.ex_x0 hS.ex_y0
    have hmB := BExact.midPt_bounds (hS.u0_lo.trans hS.u0_hi)
    rcases le_total u0 (B.midPt _ _).mid with hu | hu
    · exact ihL u0 u1 u2 { hS with ex_y0 := hmEx, u0_hi := hu, b0_hi := hmB.2.trans hS.b0_hi }
    · exact ihR u0 u1 u2 { hS with ex_x0 := hmEx, b0_lo := hS.b0_lo.trans hmB.1, u0_lo := hu }
  | spY _ _ ihL ihR =>
    intro u0 u1 u2 hS
    have hmEx := BExact.midPt hS.ex_x1 hS.ex_y1
    have hmB := BExact.midPt_bounds (hS.u1_lo.trans hS.u1_hi)
    rcases le_total u1 (B.midPt _ _).mid with hu | hu
    · exact ihL u0 u1 u2 { hS with ex_y1 := hmEx, u1_hi := hu, b1_hi := hmB.2.trans hS.b1_hi }
    · exact ihR u0 u1 u2 { hS with ex_x1 := hmEx, b1_lo := hS.b1_lo.trans hmB.1, u1_lo := hu }
  | spZ _ _ ihL ihR =>
    intro u0 u1 u2 hS
    have hmEx := BExact.midPt hS.ex_x2 hS.ex_y2
    have hmB := BExact.midPt_bounds (hS.u2_lo.trans hS.u2_hi)
    rcases le_total u2 (B.midPt _ _).mid with hu | hu
    · exact ihL u0 u1 u2 { hS with ex_y2 := hmEx, u2_hi := hu, b2_hi := hmB.2.trans hS.b2_hi }
    · exact ihR u0 u1 u2 { hS with ex_x2 := hmEx, b2_lo := hS.b2_lo.trans hmB.1, u2_lo := hu }

/-! ## `BandSpec.Valid` Ball Endpoint Properties & `KOdeArb` / `dOverS2Arb` Bounds -/

/-- The exact dyadic point one fixed-point unit below zero. -/
def negUlpB : B := ⟨B.cO - 1, 0, true⟩

theorem RatPair.toB_nonneg_props {p : RatPair} (hp : 0 ≤ p.toR) :
    p.toB.ok = true ∧ p.toB.R ≤ 1 ∧ B.cO ≤ p.toB.M ∧
    BExact p.toB.lowerBall ∧ p.toB.lowerBall.mid = p.toB.lbOf ∧
    p.toB.lbOf ≤ p.toR ∧ p.toR ≤ p.toB.ubOf ∧
    p.toR - 2 / 2 ^ 96 ≤ p.toB.lbOf ∧ p.toB.ubOf ≤ p.toR + 2 / 2 ^ 96 := by
  have hok : p.toB.ok = true := B.ofRat_ok p.num p.den
  have hMR : p.toB.R ≤ 1 ∧ B.cO ≤ p.toB.M := by
    unfold RatPair.toB B.ofRat
    cases hn : p.num with
    | ofNat k =>
      simp only [Nat.add_eq]
      constructor
      · cases Nat.beq (Nat.mod (Nat.shiftLeft k 96) p.den) 0 <;> decide
      · omega
    | negSucc k =>
      have hden0 : p.den = 0 := by
        by_contra hne
        have hpos : (0 : ℝ) < (p.den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
        have hneg : (p.num : ℝ) < 0 := by rw [hn]; exact Int.cast_lt_zero.mpr (Int.negSucc_lt_zero
          k)
        have hdiv : p.toR < 0 := div_neg_of_neg_of_pos hneg hpos
        linarith [hp, hdiv]
      rw [hden0]
      simp only [Nat.sub_eq, Nat.add_eq]
      have hd0 : ((k + 1).shiftLeft 96).div 0 = 0 := Nat.div_zero _
      rw [hd0, Nat.zero_sub, Nat.sub_zero]
      exact ⟨by cases (((k + 1).shiftLeft 96).mod 0).beq 0 <;> decide, le_rfl⟩
  have hcO1 : 1 ≤ B.cO := by unfold B.cO; decide
  obtain ⟨hexL, hmidL⟩ := BExact.lowerBall_of_ge hok (hMR.1.trans (hcO1.trans hMR.2))
  have hbin := (Bin_iff_Icc p.toB p.toR).mp (Bmem_RatPair_toB p hok)
  have hrad : p.toB.rad ≤ 1 / 2 ^ 96 := by
    unfold B.rad
    have hR' : (p.toB.R : ℝ) ≤ 1 := by exact_mod_cast hMR.1
    have hpos : (0 : ℝ) < 2 ^ 96 := by positivity
    exact div_le_div_of_nonneg_right hR' hpos.le
  have hw : p.toB.ubOf - p.toB.lbOf ≤ 2 / 2 ^ 96 := by
    unfold B.ubOf B.lbOf; linarith
  exact ⟨hok, hMR.1, hMR.2, hexL, hmidL, hbin.1, hbin.2, by linarith [hbin.2], by linarith [hbin.1]⟩

theorem BandSpec_dEndpoints {b : BandSpec} (hb : b.Valid) :
    BExact b.dLo.toB.lowerBall ∧
    BExact b.dHi.toB.upperBall ∧
    b.dLo.toB.lowerBall.mid ≤ b.dLoR ∧
    b.dHiR ≤ b.dHi.toB.upperBall.mid ∧
    b.dHi.toB.upperBall.mid < 1 / 16 ∧
    (0 ≤ b.dLo.toB.lowerBall.mid ∨ b.dLo.toB.lowerBall.M = B.cO - 1) := by
  have hLo := RatPair.toB_nonneg_props hb.dLo_nonneg
  have hHi := RatPair.toB_nonneg_props (hb.dLo_nonneg.trans hb.dLo_lt_dHi.le)
  have hexHi : BExact b.dHi.toB.upperBall := BExact.upperBall hHi.1
  have hmidHi : b.dHi.toB.upperBall.mid = b.dHi.toB.ubOf := by
    rw [← hexHi.ubOf_eq, (B.upperBall_spec b.dHi.toB).2.2]
  have h2p : (2 : ℝ) / 2 ^ 96 < 1 / 1000 := by norm_num
  have hHiLt : b.dHi.toB.upperBall.mid < 1 / 16 := by
    rw [hmidHi]
    have h1 := hHi.2.2.2.2.2.2.2.2
    have h2 := hb.dHi_le_max
    unfold BandSpec.dHiR at h2
    linarith
  have hcO1 : 1 ≤ B.cO := by unfold B.cO; decide
  have hLoCases : 0 ≤ b.dLo.toB.lowerBall.mid ∨ b.dLo.toB.lowerBall.M = B.cO - 1 := by
    have hMge : B.cO - 1 ≤ b.dLo.toB.lowerBall.M := by
      simp only [B.lowerBall, Nat.sub_eq]
      have := hLo.2.1; have := hLo.2.2.1; omega
    rcases Nat.eq_or_lt_of_le hMge with heq | hlt
    · exact Or.inr heq.symm
    · left
      have hMge' : B.cO ≤ b.dLo.toB.lowerBall.M := by omega
      have : B.zero.mid ≤ b.dLo.toB.lowerBall.mid := BExact.mid_le_iff_M_le.mpr hMge'
      rwa [mid_zero] at this
  refine ⟨hLo.2.2.2.1, hexHi, ?_, ?_, hHiLt, hLoCases⟩
  · rw [hLo.2.2.2.2.1]; exact hLo.2.2.2.2.2.1
  · rw [hmidHi]; exact hHi.2.2.2.2.2.2.1

theorem BandSpec_dLo_pos_of_ge {b : BandSpec} (hb : b.Valid) (h : 5 / 1000 ≤ b.dLoR) :
    4 / 1000 ≤ b.dLo.toB.lowerBall.mid := by
  have hLo := RatPair.toB_nonneg_props hb.dLo_nonneg
  have h2p : (2 : ℝ) / 2 ^ 96 < 1 / 1000 := by norm_num
  rw [hLo.2.2.2.2.1]
  have h1 := hLo.2.2.2.2.2.2.2.1
  unfold BandSpec.dLoR at h
  linarith

private theorem KOdeArb_negUlp_mem_one : Bmem (KOdeArb negUlpB) 1 := by
  have h1 : B.le (KOdeArb negUlpB).lowerBall B.one = true := by decide +kernel
  have h2 : B.le B.one (KOdeArb negUlpB).upperBall = true := by decide +kernel
  intro _
  rw [Bin_iff_Icc]
  have hlb := B.le_sound h1 (Bmem_lowerBall_lbOf _) Bmem_one
  have hub := B.le_sound h2 Bmem_one (Bmem_upperBall_ubOf _)
  exact ⟨hlb, hub⟩

private theorem dOverS2Arb_negUlp_mem_quarter : Bmem (dOverS2Arb negUlpB) (1 / 4) := by
  have h1 : B.le (dOverS2Arb negUlpB).lowerBall (B.ofRat 1 4) = true := by decide +kernel
  have h2 : B.le (B.ofRat 1 4) (dOverS2Arb negUlpB).upperBall = true := by decide +kernel
  intro _
  rw [Bin_iff_Icc]
  have hq : Bmem (B.ofRat 1 4) (1 / 4) := by simpa using Bmem_ofRat 1 4
  have hlb := B.le_sound h1 (Bmem_lowerBall_lbOf _) hq
  have hub := B.le_sound h2 hq (Bmem_upperBall_ubOf _)
  exact ⟨hlb, hub⟩

theorem KOdeArb_subbox_bound {b : BandSpec} (hb : b.Valid) {dlS : B} {d : ℝ}
    (hdlEx : BExact dlS) (hdlLo : b.dLo.toB.lowerBall.mid ≤ dlS.mid)
    (hdlD : dlS.mid ≤ d) (hd0 : 0 < d) (hd1 : d ≤ 1 / 16) :
    ∃ klo_val : ℝ, Bmem (KOdeArb dlS) klo_val ∧ 1 ≤ klo_val ∧ klo_val ≤ KOdeReal d := by
  have hdE := BandSpec_dEndpoints hb
  rcases hdE.2.2.2.2.2 with hnn | hM
  · have hdl0 : 0 ≤ dlS.mid := hnn.trans hdlLo
    refine ⟨KOdeReal dlS.mid,
      Bmem_KOdeArb hdlEx.bmem_mid hdl0 (hdlD.trans (hd1.trans (by norm_num))),
      KOde_ge_one hdl0 (hdlD.trans hd1), ?_⟩
    rcases hdlD.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (KOde_strictMonoOn ⟨hdl0, hdlD.trans hd1⟩ ⟨hd0.le, hd1⟩ hlt).le
  · have hcO1 : 1 ≤ B.cO := by unfold B.cO; decide
    have hMge : B.cO - 1 ≤ dlS.M := by
      rw [← hM]; exact BExact.mid_le_iff_M_le.mp hdlLo
    rcases Nat.eq_or_lt_of_le hMge with heq | hlt
    · have hdlEq : dlS = negUlpB := by
        cases dlS; simp only [BExact] at hdlEx
        unfold negUlpB; congr 1
        · exact heq.symm
        · exact hdlEx.2
        · exact hdlEx.1
      rw [hdlEq]
      exact ⟨1, KOdeArb_negUlp_mem_one, le_rfl, KOde_ge_one hd0.le hd1⟩
    · have hdl0 : 0 ≤ dlS.mid := by
        have hM' : B.cO ≤ dlS.M := by omega
        have := (BExact.mid_le_iff_M_le (a := B.zero)).mpr hM'
        rwa [mid_zero] at this
      refine ⟨KOdeReal dlS.mid,
        Bmem_KOdeArb hdlEx.bmem_mid hdl0 (hdlD.trans (hd1.trans (by norm_num))),
        KOde_ge_one hdl0 (hdlD.trans hd1), ?_⟩
      rcases hdlD.eq_or_lt with heq | hlt'
      · rw [heq]
      · exact (KOde_strictMonoOn ⟨hdl0, hdlD.trans hd1⟩ ⟨hd0.le, hd1⟩ hlt').le

theorem dOverS2Arb_subbox_bound {b : BandSpec} (hb : b.Valid) {dlS : B} {d : ℝ}
    (hdlEx : BExact dlS) (hdlLo : b.dLo.toB.lowerBall.mid ≤ dlS.mid)
    (hdlD : dlS.mid ≤ d) (hd0 : 0 < d) (hd1 : d ≤ 1 / 16) :
    ∃ ds2_val : ℝ, Bmem (dOverS2Arb dlS) ds2_val ∧ 1 / 4 ≤ ds2_val ∧ ds2_val ≤ dOverS2Real d := by
  have hd0_val : dOverS2Real 0 = 1 / 4 := by unfold dOverS2Real; norm_num
  have hd_ge_q : ∀ x, 0 ≤ x → x ≤ 1 / 16 → 1 / 4 ≤ dOverS2Real x := by
    intro x hx0 hx1
    rw [← hd0_val]
    rcases hx0.eq_or_lt with rfl | hpos
    · exact le_rfl
    · exact (dOverS2_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hpos).le
  have hdE := BandSpec_dEndpoints hb
  rcases hdE.2.2.2.2.2 with hnn | hM
  · have hdl0 : 0 ≤ dlS.mid := hnn.trans hdlLo
    refine ⟨dOverS2Real dlS.mid,
      Bmem_dOverS2Arb hdlEx.bmem_mid hdl0 (hdlD.trans (hd1.trans (by norm_num))),
      hd_ge_q dlS.mid hdl0 (hdlD.trans hd1), ?_⟩
    rcases hdlD.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (dOverS2_strictMonoOn ⟨hdl0, hdlD.trans hd1⟩ ⟨hd0.le, hd1⟩ hlt).le
  · have hcO1 : 1 ≤ B.cO := by unfold B.cO; decide
    have hMge : B.cO - 1 ≤ dlS.M := by
      rw [← hM]; exact BExact.mid_le_iff_M_le.mp hdlLo
    rcases Nat.eq_or_lt_of_le hMge with heq | hlt
    · have hdlEq : dlS = negUlpB := by
        cases dlS; simp only [BExact] at hdlEx
        unfold negUlpB; congr 1
        · exact heq.symm
        · exact hdlEx.2
        · exact hdlEx.1
      rw [hdlEq]
      exact ⟨1 / 4, dOverS2Arb_negUlp_mem_quarter, le_rfl, hd_ge_q d hd0.le hd1⟩
    · have hdl0 : 0 ≤ dlS.mid := by
        have hM' : B.cO ≤ dlS.M := by omega
        have := (BExact.mid_le_iff_M_le (a := B.zero)).mpr hM'
        rwa [mid_zero] at this
      refine ⟨dOverS2Real dlS.mid,
        Bmem_dOverS2Arb hdlEx.bmem_mid hdl0 (hdlD.trans (hd1.trans (by norm_num))),
        hd_ge_q dlS.mid hdl0 (hdlD.trans hd1), ?_⟩
      rcases hdlD.eq_or_lt with heq | hlt'
      · rw [heq]
      · exact (dOverS2_strictMonoOn ⟨hdl0, hdlD.trans hd1⟩ ⟨hd0.le, hd1⟩ hlt').le

theorem dl_one_sub_dl_le_d_one_sub_d {dl d : ℝ} (hdlD : dl ≤ d) (_hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    dl * (1 - dl) ≤ d * (1 - d) := by
  nlinarith

/-! ## Certified Properties of Precomputed Corner Dictionaries (`fastCD0`, `fastCT0Small`,
`fastCHalf`) -/

private theorem CornerConstsSound_extract {cc : CornerConsts} {tMax : ℝ}
    (hS : CornerConstsSound cc tMax)
    (hok : cc.w0Lo.ok = true ∧ cc.w0Hi.ok = true ∧ cc.phi1Hi.ok = true ∧
           cc.psiHi.ok = true ∧ cc.cgHi.ok = true ∧ cc.cqLo.ok = true) :
    (∀ t ∈ Set.Icc 0 tMax, cc.w0Lo.lbOf ≤ w0Kern t) ∧
    (∀ t ∈ Set.Icc 0 tMax, w0Kern t ≤ cc.w0Hi.ubOf) ∧
    (∀ t ∈ Set.Icc 0 tMax, phi1Kern t ≤ cc.phi1Hi.ubOf) ∧
    (∀ t ∈ Set.Icc 0 tMax, psiKern t ≤ cc.psiHi.ubOf) ∧
    (∀ t ∈ Set.Icc 0 tMax, cgKern t ≤ cc.cgHi.ubOf) ∧
    (∀ t ∈ Set.Icc 0 tMax, cc.cqLo.lbOf ≤ cqKern t) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
          fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨v, hv, hle⟩ := hS.w0Lo_bound t ht
    exact ((Bin_iff_Icc _ _).mp (hv hok.1)).1.trans hle
  · obtain ⟨v, hv, hle⟩ := hS.w0Hi_bound t ht
    exact hle.trans ((Bin_iff_Icc _ _).mp (hv hok.2.1)).2
  · obtain ⟨v, hv, hle⟩ := hS.phi1Hi_bound t ht
    exact hle.trans ((Bin_iff_Icc _ _).mp (hv hok.2.2.1)).2
  · obtain ⟨v, hv, hle⟩ := hS.psiHi_bound t ht
    exact hle.trans ((Bin_iff_Icc _ _).mp (hv hok.2.2.2.1)).2
  · obtain ⟨v, hv, hle⟩ := hS.cgHi_bound t ht
    exact hle.trans ((Bin_iff_Icc _ _).mp (hv hok.2.2.2.2.1)).2
  · obtain ⟨v, hv, hle⟩ := hS.cqLo_bound t ht
    exact ((Bin_iff_Icc _ _).mp (hv hok.2.2.2.2.2)).1.trans hle

theorem fastCD0_props :
    0 < fastCD0.w0Lo.lbOf ∧
    0 < fastCD0.phi1Hi.ubOf ∧
    0 < fastCD0.psiHi.ubOf ∧
    0 < fastCD0.cgHi.ubOf ∧
    0 < 4 * cLReal - (1 / 16) * fastCD0.psiHi.ubOf ∧
    fastCD0.cgHi.ubOf * (1 / 8) < 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), fastCD0.w0Lo.lbOf ≤ w0Kern t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), w0Kern t ≤ fastCD0.w0Hi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), phi1Kern t ≤ fastCD0.phi1Hi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), psiKern t ≤ fastCD0.psiHi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), cgKern t ≤ fastCD0.cgHi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 16), fastCD0.cqLo.lbOf ≤ cqKern t) := by
  have hS : CornerConstsSound fastCD0 (1 / 16) := by
    rw [fastCD0_eq]
    exact precomputeCornerConsts_sound (by simpa [t1Corner] using Bmem_ofRat 1 16)
      (by norm_num) (by norm_num) (by decide)
  have hok : fastCD0.w0Lo.ok = true ∧ fastCD0.w0Hi.ok = true ∧ fastCD0.phi1Hi.ok = true ∧
      fastCD0.psiHi.ok = true ∧ fastCD0.cgHi.ok = true ∧ fastCD0.cqLo.ok = true := by decide +kernel
  have hE := CornerConstsSound_extract hS hok
  have hp1 : B.pos fastCD0.w0Lo = true := by decide +kernel
  have hp2 : B.pos fastCD0.phi1Hi = true := by decide +kernel
  have hp3 : B.pos fastCD0.psiHi = true := by decide +kernel
  have hp4 : B.pos fastCD0.cgHi = true := by decide +kernel
  have hp5 : B.pos (B.sub fourL (B.mul t1Corner fastCD0.psiHi)) = true := by decide +kernel
  have hp6 : B.lt (B.mul fastCD0.cgHi (B.ofRat 1 8)) B.one = true := by decide +kernel
  refine ⟨B.pos_sound hp1 (Bmem_lbOf _),
    B.pos_sound hp2 (Bmem_ubOf _),
    B.pos_sound hp3 (Bmem_ubOf _),
    B.pos_sound hp4 (Bmem_ubOf _),
    B.pos_sound hp5 (Bmem_sub (Bmem_mul Bmem_four Bmem_cL)
      (Bmem_mul (by simpa [t1Corner] using Bmem_ofRat 1 16) (Bmem_ubOf _))),
    B.lt_sound hp6 (Bmem_mul (Bmem_ubOf _) (by simpa using Bmem_ofRat 1 8)) Bmem_one,
    hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2⟩

theorem fastCT0Small_props :
    0 < fastCT0Small.w0Hi.ubOf ∧
    0 < fastCT0Small.cgHi.ubOf ∧
    0 < fastCT0Small.cqLo.lbOf ∧
    0 < 1 - fastCT0Small.cgHi.ubOf * (1 / 64) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 64), w0Kern t ≤ fastCT0Small.w0Hi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 64), cgKern t ≤ fastCT0Small.cgHi.ubOf) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 64), fastCT0Small.cqLo.lbOf ≤ cqKern t) := by
  have hS : CornerConstsSound fastCT0Small (1 / 64) := by
    rw [fastCT0Small_eq]
    exact precomputeCornerConsts_sound (by simpa using Bmem_ofRat 1 64)
      (by norm_num) (by norm_num) (by decide)
  have hok : fastCT0Small.w0Lo.ok = true ∧ fastCT0Small.w0Hi.ok = true ∧ fastCT0Small.phi1Hi.ok =
    true ∧
      fastCT0Small.psiHi.ok = true ∧ fastCT0Small.cgHi.ok = true ∧ fastCT0Small.cqLo.ok = true :=
        by decide +kernel
  have hE := CornerConstsSound_extract hS hok
  have hp1 : B.pos fastCT0Small.w0Hi = true := by decide +kernel
  have hp2 : B.pos fastCT0Small.cgHi = true := by decide +kernel
  have hp3 : B.pos fastCT0Small.cqLo = true := by decide +kernel
  have hp4 : B.pos (B.sub B.one (B.mul fastCT0Small.cgHi (B.ofRat 1 64))) = true := by
    decide +kernel
  refine ⟨B.pos_sound hp1 (Bmem_ubOf _),
    B.pos_sound hp2 (Bmem_ubOf _),
    B.pos_sound hp3 (Bmem_lbOf _),
    B.pos_sound hp4 (Bmem_sub Bmem_one (Bmem_mul (Bmem_ubOf _) (by simpa using Bmem_ofRat 1 64))),
    hE.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2⟩

theorem fastCHalf_props :
    0 < fastCHalf.w0Hi.ubOf ∧
    (∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ 1 / 2 → w0Kern t ≤ fastCHalf.w0Hi.ubOf) := by
  set tMaxB := (B.add (B.div B.one (B.sqrt B.two)) (B.ofRat 1 1000)).upperBall
  have htMaxOk : tMaxB.ok = true := by decide +kernel
  have htMaxLt : B.lt tMaxB (B.ofRat 3 4) = true := by decide +kernel
  have htMaxPos : B.pos tMaxB = true := by decide +kernel
  have hmemT : Bmem tMaxB tMaxB.ubOf := Bmem_ubOf tMaxB
  have ht0 : 0 < tMaxB.ubOf := B.pos_sound htMaxPos hmemT
  have ht1 : tMaxB.ubOf ≤ 3 / 4 :=
    (B.lt_sound htMaxLt hmemT (by simpa using Bmem_ofRat 3 4)).le
  have hS : CornerConstsSound fastCHalf tMaxB.ubOf := by
    rw [fastCHalf_eq]
    exact precomputeCornerConsts_sound hmemT ht0 ht1 (by decide)
  have hok : fastCHalf.w0Lo.ok = true ∧ fastCHalf.w0Hi.ok = true ∧ fastCHalf.phi1Hi.ok = true ∧
      fastCHalf.psiHi.ok = true ∧ fastCHalf.cgHi.ok = true ∧ fastCHalf.cqLo.ok = true := by
        decide +kernel
  have hE := CornerConstsSound_extract hS hok
  have hp1 : B.pos fastCHalf.w0Hi = true := by decide +kernel
  have hHalfLt : 1 / Real.sqrt 2 ≤ tMaxB.ubOf := by
    set innerB := B.add (B.div B.one (B.sqrt B.two)) (B.ofRat 1 1000)
    have hokI : innerB.ok = true := htMaxOk
    have hmemI : Bmem innerB (1 / Real.sqrt 2 + (1 : ℝ) / 1000) :=
      Bmem_add (Bmem_div Bmem_one (Bmem_sqrt Bmem_two)) (by simpa using Bmem_ofRat 1 1000)
    have hbin := (Bin_iff_Icc innerB _).mp (hmemI hokI)
    have heq : tMaxB.ubOf = innerB.ubOf := (B.upperBall_spec innerB).2.2
    linarith [hbin.2]
  refine ⟨B.pos_sound hp1 (Bmem_ubOf _), fun t ht_nn hsq => ?_⟩
  apply hE.2.1 t ⟨ht_nn, ?_⟩
  have ht_le : t ≤ Real.sqrt (1 / 2) := by
    rw [← Real.sqrt_sq ht_nn]; exact Real.sqrt_le_sqrt hsq
  have hsqrt_eq : Real.sqrt (1 / 2) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  linarith

end YuHalf.Check2
