/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.SmallConvex

/-! # Small Scalar Core -/

@[expose] public section

namespace Fdf

private theorem smallLookupNat (r α e k : ℕ)
    (hcert : smallRFast r = true) (hα : 1 ≤ α) (hαr : α ≤ r / 2)
    (he : e < α * (r - α)) (hel : smallElo r α ≤ e)
    (hlo : smallLo r α e ≤ k) (hhi : k ≤ e / 2) :
    4 * smallD r α e ≤ smallDA r α e ∧
      min (smallHCap r α e) (smallHPoly r α e k) ≤ max 0 (smallQMin r α e k) := by
  have h := hcert
  unfold smallRFast at h
  have hmem : α - 1 ∈ List.range (r / 2) := List.mem_range.mpr (by omega)
  have heq : α - 1 + 1 = α := by omega
  have hrow := (List.all_eq_true.mp h) (α - 1) hmem
  dsimp only at hrow
  rw [heq] at hrow
  have hem : e - smallElo r α ∈ List.range (α * (r - α) - smallElo r α) :=
    List.mem_range.mpr (by omega)
  have hc := (List.all_eq_true.mp hrow) (e - smallElo r α) hem
  have heqE : smallElo r α + (e - smallElo r α) = e := by omega
  rw [heqE] at hc
  have hN : smallLo r α e ≤ e / 2 := le_trans hlo hhi
  simp only [smallCellFast, ite_eq_left hN, Bool.and_eq_true] at hc
  have hd : 0 ≤ smallD r α e := by
    unfold smallD
    apply Int.ediv_nonneg
    · have hq : ((r - α : ℕ) : ℤ) = (r : ℤ) - α := by omega
      rw [← hq, ← Int.natCast_mul]
      omega
    · omega
  have hDA : 0 ≤ smallDA r α e := by unfold smallDA; omega
  have hDB : 0 ≤ smallDB r α e := by unfold smallDB; omega
  exact ⟨of_decide_eq_true hc.1,
    smallPieceSound r α e (smallLo r α e) k (e / 2 : ℕ) hDA hDB (by omega) (by omega) hc.2⟩

private theorem smallLookup (r α e k : ℤ) (hr : 2 ≤ r)
    (hcert : smallRFast r.toNat = true)
    (hα : 0 < α) (hαr : 2 * α ≤ r) (he0 : 0 ≤ e) (he : e < α * (r - α))
    (hk0 : 0 ≤ k) (hke : 2 * k ≤ e)
    (hcut : smallBase r - r * α * (r - α) < (r - 2) * e + (3 * r - 2) * k) :
    4 * smallD r α e ≤ smallDA r α e ∧
      min (smallHCap r α e) (smallHPoly r α e k) ≤ max 0 (smallQMin r α e k) := by
  let rn := r.toNat
  let an := α.toNat
  let en := e.toNat
  let kn := k.toNat
  have hrz : (rn : ℤ) = r := Int.toNat_of_nonneg (by omega)
  have haz : (an : ℤ) = α := Int.toNat_of_nonneg (by omega)
  have hez : (en : ℤ) = e := Int.toNat_of_nonneg he0
  have hkz : (kn : ℤ) = k := Int.toNat_of_nonneg hk0
  have hraz : ((rn - an : ℕ) : ℤ) = r - α := by omega
  have hea : en < an * (rn - an) := by
    apply Int.ofNat_lt.mp
    rw [Int.natCast_mul, haz, hez, hraz]
    exact he
  have hdiv : (smallBase r - r * α * (r - α) + 1 - (r - 2) * e + 3 * r - 3) / (3 * r - 2) ≤ k := by
    apply (Int.ediv_le_iff_le_mul (by omega : 0 < 3 * r - 2)).2
    nlinarith only [hcut]
  have hlo : smallLo rn an en ≤ kn := by
    unfold smallLo
    rw [hrz, haz, hez]
    omega
  have hel : smallElo rn an ≤ en := by
    unfold smallElo
    rw [hrz, haz]
    have hh1 := mul_le_mul_of_nonneg_left hke (show 0 ≤ 3 * r - 2 by omega)
    have hx1 : smallBase r - r * α * (r - α) + 1 ≤ (r - 2) * e + (3 * r - 2) * k := by omega
    have hh2 : (2 * (smallBase r - r * α * (r - α) + 1) + 5 * r - 7) / (5 * r - 6) ≤ e := by
      apply (Int.ediv_le_iff_le_mul (by omega : 0 < 5 * r - 6)).2
      nlinarith only [hh1, hx1]
    omega
  have hh := smallLookupNat rn an en kn hcert (by omega)
    (by omega) hea hel hlo (by omega)
  simpa only [hrz, haz, hez, hkz] using hh

private theorem smallScalarOrdered
    (r α β a b m e DA DB Pa2 Pb2 H3 Q : ℤ)
    (hr : 2 ≤ r) (hcert : smallRFast r.toNat = true) (hα : 0 < α) (hαβ : α ≤ β)
    (hrab : α + β = r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (he : a + b + m = e) (he' : e < α * β)
    (hDA : DA = β + (α * β - e) / (r - 1)) (hDB : DB = α + (α * β - e) / (r - 1))
    (hPa : DA * Pa2 ≤ 2 * (DA ^ 2 * a + a ^ 2)) (hPb : DB * Pb2 ≤ 2 * (DB ^ 2 * b + b ^ 2))
    (hH0 : H3 ≤ 3 * (r * α * β - r * e - 2 * r * m))
    (hH1 : 2 * H3 ≤ 6 * (r * α * β - 2 * r * e - 2 * r * m + 2 * (DA + DB) * m) + 3 * (Pa2 + Pb2))
    (hQ0 : 0 ≤ Q)
    (hQ1 : Q ≥ smallBase r - 2 * (r - 1) * e - (3 * r - 2) * min a b)
    (hQA : a ≤ b → 2 * Q ≥ 2 * (smallBase r - 2 * (r - 1) * e - (r + β - 2) * a) - Pa2)
    (hQB : b ≤ a → 2 * Q ≥ 2 * (smallBase r - 2 * (r - 1) * e - (r + α - 2) * b) - Pb2) :
    3 * Q ≥ H3 := by
  by_contra! hbad
  let k := min a b
  have hk0 : 0 ≤ k := le_min ha hb
  have hka : k ≤ a := min_le_left _ _
  have hkb : k ≤ b := min_le_right _ _
  have hcut : smallBase r - r * α * (r - α) < (r - 2) * e + (3 * r - 2) * k := by
    have hn : 0 ≤ r * m := mul_nonneg (by omega) hm
    change smallBase r - 2 * (r - 1) * e - (3 * r - 2) * k ≤ Q at hQ1
    rw [show r - α = β by omega]
    nlinarith only [hQ1, hH0, hbad, hn]
  obtain ⟨hDlarge, hcheck⟩ := smallLookup r α e k hr hcert hα (by omega)
    (by omega) (by simpa only [show r - α = β by omega] using he') hk0 (by omega) hcut
  let d := smallD r α e
  let L := DA * DB
  let ss (z : ℤ) : ℤ := DA * L * z + DB * z ^ 2
  let tt (z : ℤ) : ℤ := DB * L * z + DA * z ^ 2
  let Z := smallBase r - 2 * (r - 1) * e - (r + β - 2) * k
  have hd : d = (α * β - e) / (r - 1) := by
    simp only [d, smallD, show r - α = β by omega]
  have hd0 : 0 ≤ d := by rw [hd]; exact Int.ediv_nonneg (by omega) (by omega)
  have hv : DA = β + d := by omega
  have hu : DB = α + d := by omega
  have hvpos : 0 < DA := by omega
  have hupos : 0 < DB := by omega
  have hL : 0 < L := mul_pos hvpos hupos
  have hvu : 0 ≤ DA - DB := by omega
  have hpL : α * β ≤ L := by
    dsimp [L]
    rw [hv, hu]
    nlinarith only [mul_nonneg hα.le hd0, mul_nonneg (show 0 ≤ β by omega) hd0,
      sq_nonneg d]
  have hda : DA = smallDA r α e := by
    simp only [smallDA, show r - α = β by omega]
    exact hv
  have hdb : DB = smallDB r α e := by exact hu
  rw [← hda] at hDlarge
  have hD : 4 * d ≤ DA := hDlarge
  have hpA : L * Pa2 ≤ 2 * ss a := by
    dsimp [L, ss]
    have hh := mul_le_mul_of_nonneg_left hPa hupos.le
    nlinarith only [hh]
  have hpB : L * Pb2 ≤ 2 * tt b := by
    dsimp [L, tt]
    have hh := mul_le_mul_of_nonneg_left hPb hvpos.le
    nlinarith only [hh]
  have hswap : ss a + tt b ≤ ss (e - k - m) + tt k := by
    by_cases hab : a ≤ b
    · rw [show k = a by exact min_eq_left hab, show e - a - m = b by omega]
      have hh := mul_nonneg (mul_nonneg hvu (sub_nonneg.mpr hab))
        (show 0 ≤ L - a - b by omega)
      dsimp [ss, tt]
      nlinarith only [hh]
    · have hba : b ≤ a := by omega
      rw [show k = b by exact min_eq_right hba, show e - b - m = a by omega]
  have htake : ss (e - k - m) + 4 * d * m * L ≤ ss (e - k) := by
    have hcoef : 0 ≤ (DA - 4 * d) * m * L :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hD) hm) hL.le
    have hsq : 0 ≤ DB * m * (2 * (e - k) - m) :=
      mul_nonneg (mul_nonneg hupos.le hm) (by omega)
    dsimp [ss]
    nlinarith only [hcoef, hsq]
  have hHA : L * H3 ≤ 3 * (L * (r * α * β - r * e)) := by
    have hh := mul_le_mul_of_nonneg_left hH0 hL.le
    have hn := mul_nonneg (mul_nonneg (show 0 ≤ r by omega) hm) hL.le
    nlinarith only [hh, hn]
  have hHB : L * H3 ≤ 3 * (L * (r * α * β - 2 * r * e) + ss (e - k) + tt k) := by
    have hh := mul_le_mul_of_nonneg_left hH1 hL.le
    have hf : DA + DB = r + 2 * d := by omega
    rw [hf] at hh
    nlinarith only [hh, hpA, hpB, hswap, htake]
  have htt : tt k ≤ ss k := by
    have hh := mul_nonneg (mul_nonneg hvu hk0) (show 0 ≤ L - k by omega)
    dsimp [tt, ss]
    nlinarith only [hh]
  have hQQ : L * Z - ss k ≤ L * Q := by
    dsimp [Z]
    by_cases hab: a ≤ b
    · rw [show k = a by exact min_eq_left hab]
      have hh := mul_le_mul_of_nonneg_left (hQA hab) hL.le
      nlinarith only [hh, hpA]
    · have hba : b ≤ a := by omega
      rw [show k = b by exact min_eq_right hba] at htt ⊢
      have hh := mul_le_mul_of_nonneg_left (hQB hba) hL.le
      have hc := mul_nonneg (mul_nonneg (sub_nonneg.mpr hαβ) hb) hL.le
      nlinarith only [hh, hpB, htt, hc]
  have hmin : min (L * (r * α * β - r * e)) (L * (r * α * β - 2 * r * e) + ss (e - k) + tt k)
      ≤ max 0 (L * Z - ss k) := by
    simpa only [smallHCap, smallHPoly, smallQMin, smallPoly, smallDen, smallS, smallT,
      ← hda, ← hdb, show r - α = β by omega, show 2 * r - α - 2 = r + β - 2 by omega, L, ss, tt,
        Z, add_assoc]
      using hcheck
  have hfinal : L * H3 ≤ 3 * (L * Q) := by
    have hh : max 0 (L * Z - ss k) ≤ L * Q :=
      max_le (mul_nonneg hL.le hQ0) hQQ
    rcases le_total (L * (r * α * β - r * e)) (L * (r * α * β - 2 * r * e) + ss (e - k)
      + tt k) with heq | heq
    · rw [min_eq_left heq] at hmin
      linarith only [hmin.trans hh, hHA]
    · rw [min_eq_right heq] at hmin
      linarith only [hmin.trans hh, hHB]
  have hpos := mul_pos hL (sub_pos.mpr hbad)
  nlinarith only [hfinal, hpos]

theorem smallScalarCore
    (r α β a b m e DA DB Pa2 Pb2 H3 Q : ℤ)
    (hr : 2 ≤ r) (hcert : smallRFast r.toNat = true) (hα : 0 < α) (hβ : 0 < β)
    (hrab : α + β = r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (he : a + b + m = e) (he' : e < α * β)
    (hDA : DA = β + (α * β - e) / (r - 1)) (hDB : DB = α + (α * β - e) / (r - 1))
    (hPa : DA * Pa2 ≤ 2 * (DA ^ 2 * a + a ^ 2)) (hPb : DB * Pb2 ≤ 2 * (DB ^ 2 * b + b ^ 2))
    (hH0 : H3 ≤ 3 * (r * α * β - r * e - 2 * r * m))
    (hH1 : 2 * H3 ≤ 6 * (r * α * β - 2 * r * e - 2 * r * m + 2 * (DA + DB) * m) + 3 * (Pa2 + Pb2))
    (hQ0 : 0 ≤ Q)
    (hQ1 : Q ≥ smallBase r - 2 * (r - 1) * e - (3 * r - 2) * min a b)
    (hQA : a ≤ b → 2 * Q ≥ 2 * (smallBase r - 2 * (r - 1) * e - (r + β - 2) * a) - Pa2)
    (hQB : b ≤ a → 2 * Q ≥ 2 * (smallBase r - 2 * (r - 1) * e - (r + α - 2) * b) - Pb2) :
    3 * Q ≥ H3 := by
  rcases le_total α β with h | h
  · exact smallScalarOrdered r α β a b m e DA DB Pa2 Pb2 H3 Q
      hr hcert hα h hrab ha hb hm he he' hDA hDB hPa hPb hH0 hH1 hQ0 hQ1 hQA hQB
  · apply smallScalarOrdered r β α b a m e DB DA Pb2 Pa2 H3 Q
      hr hcert hβ h (by omega) hb ha hm (by omega) _ _ _ hPb hPa _ _ hQ0 _ hQB hQA
    · simpa only [mul_comm β α] using he'
    · simpa only [mul_comm β α] using hDB
    · simpa only [mul_comm β α] using hDA
    · simpa only [mul_assoc, mul_comm β α] using hH0
    · simpa only [mul_assoc, mul_comm β α, add_comm DA DB, add_comm Pa2 Pb2] using hH1
    · simpa only [min_comm b a] using hQ1

end Fdf
