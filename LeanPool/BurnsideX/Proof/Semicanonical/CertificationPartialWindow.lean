/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMatchedTablePeriodicity

/-! # Ordinary scans in partially matched periodic windows -/

@[expose] public section

namespace BurnsideX.Proof

open ART

section ActualPartialWindow

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)

include hSigned hTables in
/-- The actual two-left-cut orientation exclusion only needs the sum
of the two floors to clear the common complement and drift budgets. -/
theorem high_rows_own_eq_at_same_right_bit_of_sum
    (i j : Fin N) (hi : 0 < i.val) (hj : 0 < j.val)
    (l o l' o' z : Bool) (θ θ' : ℚ)
    (hmatch : cost i false false z = cost j false false z)
    (hHigh : θ < cost i l o z)
    (hHigh' : θ' < cost j l' o' z)
    (hPay : (n : ℚ) + 92 ≤ θ + θ') : o = o' := by
  have h31 : (31 : ℚ) + 31 = 62 := (Nat.cast_add 31 31).symm
  have h92 : (30 : ℚ) + 62 = 92 := (Nat.cast_add 30 62).symm
  have excludes (u v : Fin N) (hu : 0 < u.val) (hv : 0 < v.val)
      (x y : Bool) (α β : ℚ)
      (hm : cost u false false z = cost v false false z)
      (hF : α < cost u x false z) (hT : β < cost v y true z)
      (hpay : (n : ℚ) + 92 ≤ α + β) : False := by
    have hleft := cost_lt_other_left_add_thirty_one hSigned hTables u hu x false false z
    rw [hm] at hleft
    have hother := cost_lt_other_left_add_thirty_one hSigned hTables v hv false y false z
    have hmove : cost u x false z < cost v y false z + 62 := calc
      _ < cost v false false z + 31 := hleft
      _ < (cost v y false z + 31) + 31 := add_lt_add_of_lt_of_le hother le_rfl
      _ = _ := by rw [add_assoc, h31]
    rw [← h92] at hpay
    exact partial_table_high_pair_exclusion hF hT hmove.le
      (hTables.complement_budget v y z).2 hpay
  cases o <;> cases o'
  · rfl
  · exact (excludes i j hi hj l l' θ θ' hmatch hHigh hHigh' hPay).elim
  · exact (excludes j i hj hi l' l θ' θ hmatch.symm hHigh' hHigh
      (hPay.trans_eq (add_comm θ θ'))).elim
  · rfl

include hSigned hTables in
/-- In the partial period-one window, the next two fully matched rows
already have the same own bit. If both starting thresholds are low,
the binary non-repetition property makes the following threshold high.
Use the high row at that third position to avoid paying for two left cuts. -/
theorem period_one_partial_initial_own_of_two_low
    (i j : Fin N) (hi : 0 < i.val) (l b₀ b₁ : Bool) (low : ℚ)
    (hmatch : ∀ z, cost i false false z = cost j false false z)
    (h₀ : low < cost i l b₀ (!b₁))
    (h₁ : low < cost j b₀ b₁ (!b₁))
    (h₂ : low + 31 < cost j b₁ b₁ (!b₁))
    (hPay : (n : ℚ) + 61 ≤ low + low) : b₀ = b₁ := by
  have h61 : (30 : ℚ) + 31 = 61 := (Nat.cast_add 30 31).symm
  rw [← h61] at hPay
  cases b₀ <;> cases b₁
  · rfl
  · have hmove := cost_lt_other_left_add_thirty_one hSigned hTables i hi l false false false
    rw [hmatch false] at hmove
    exact (partial_table_high_pair_exclusion
      (by simpa only [Bool.not_true] using h₀)
      (by simpa only [Bool.not_true] using h₁)
      hmove.le (hTables.complement_budget j false false).2 hPay).elim
  · have hmove := cost_lt_other_left_add_thirty_one hSigned hTables i hi false l false true
    rw [hmatch true] at hmove
    have hpay' : (n : ℚ) + (30 + 31) ≤ (low + 31) + low :=
      hPay.trans (add_le_add (le_add_of_nonneg_right (Nat.cast_nonneg 31)) le_rfl)
    exact (partial_table_high_pair_exclusion
      (by simpa only [Bool.not_false] using h₂)
      (by simpa only [Bool.not_false] using h₀)
      hmove.le (hTables.complement_budget i l true).2 hpay').elim
  · rfl

end ActualPartialWindow

section
variable {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    {a t : ℕ} {ha : a + 1 < N} {own : Bool} {threshold : ℕ → ℚ}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}


local notation "seq" => rankCertificationSequence
local notation "low" => ((n / 2 : ℕ) : ℚ) + 46
local notation "θ" => integralScanThreshold n seq
variable (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
  a t ha own (integralScanThreshold n (rankCertificationSequence)) g mask W)

/-- The absolute label at an offset strictly before the endpoint of an integral scan. -/
def integralScanIndex {a t N : ℕ} (hend : a + t < N) (q : ℕ) (hq : q < t) : Fin N :=
  ⟨a+q,(Nat.add_lt_add_left hq a).trans hend⟩
local notation "idx" => integralScanIndex hScan.end_bound


include hTables in
private theorem integral_high_corner (q : ℕ) (h1 : 1 ≤ q) (hq : q < t) :
    θ q < cost (idx q hq) (g (a+q-1)) (g (a+q)) (!(g (a+q+1))) := by
  have hcross := (hScan.rows q h1 hq).2
  have htoggle := rank_certification_measure_after_next_choice_toggle hTables g
    (idx q hq) ⟨a + q + 1, (Nat.succ_le_of_lt (Nat.add_lt_add_left hq a)).trans_lt
      hScan.end_bound⟩ rfl
  rw [← hScan.mask_eq] at htoggle
  exact hcross.trans_eq htoggle

include hTables in
private theorem integral_full_row_own
    (hn : 30 ≤ n) (q q' : ℕ) (h1 : 1 ≤ q) (h1' : 1 ≤ q') (hq : q < t) (hq' : q' < t)
    (hrow : ∀ l o z, cost (idx q hq) l o z = cost (idx q' hq') l o z) :
    g (a+q) = g (a+q') :=
  scan_own_eq_of_matching_tables hTables hScan q q' h1 hq h1' hq' hrow hn
    (integral_scan_floor n seq q) (integral_scan_floor n seq q')

include hSigned hTables in
private theorem integral_partial_own_of_high_bit
    (hn : 30 ≤ n) (b p : ℕ) (hb : 1 ≤ b) (hEnd : b + p + 1 < t)
    (hCol : ∀ z, cost (idx b ((Nat.le_add_right b p).trans_lt ((Nat.lt_succ_self _).trans hEnd)))
        false false z =
       cost (idx (b + p) ((Nat.lt_succ_self _).trans hEnd)) false false z)
    (hRow : ∀ l o z, cost (idx (b + 1) ((Nat.add_le_add_right (Nat.le_add_right _ p) _).trans_lt
        hEnd)) l o z =
       cost (idx (b + p + 1) hEnd) l o z)
    (hBit : seq b = true ∨ seq (b + p) = true) : g (a + b) = g (a + (b + p)) := by
  have hbp := (Nat.lt_succ_self _).trans hEnd
  have hbt := (Nat.le_add_right b p).trans_lt hbp
  have hb₁ : b+1<t := (Nat.add_le_add_right (Nat.le_add_right b p) 1).trans_lt hEnd
  have hb' := hb.trans (Nat.le_add_right b p)
  have hNext := integral_full_row_own hTables hScan hn (b+1) (b+p+1)
    (hb.trans (Nat.le_succ b)) (hb'.trans (Nat.le_succ (b+p))) hb₁ hEnd hRow
  have hNext' : g (a+b+1) = g (a+(b+p)+1) := by simpa only [Nat.add_assoc] using hNext
  have hi := integral_high_corner hTables hScan b hb hbt
  rw [hNext'] at hi
  have hj := integral_high_corner hTables hScan (b+p) hb' hbp
  have hBudget : (n : ℚ)+92 ≤ θ b + θ (b+p) := by
    have hbase := (natural_half_partial_table_reserves n).2
    rcases hBit with hBit | hBit
    · rw [add_comm low (low+31)] at hbase
      exact hbase.trans (add_le_add (show low+31≤θ b by simp only
          [integralScanThreshold,hBit,ite_true,le_refl])
        (integral_scan_floor n seq (b+p)))
    · exact hbase.trans (add_le_add (integral_scan_floor n seq b)
        (show low+31≤θ (b+p) by simp only [integralScanThreshold,hBit,ite_true,le_refl]))
  exact high_rows_own_eq_at_same_right_bit_of_sum hSigned hTables _ _
    ((Nat.zero_lt_of_lt hb).trans_le (Nat.le_add_left b a))
    ((Nat.zero_lt_of_lt hb').trans_le (Nat.le_add_left (b+p) a))
    _ _ _ _ _ _ _ (hCol _) hi hj hBudget

include hSigned hTables in
/-- A partially matched period-one window cannot continue under the
integer-valued ordinary scan: two low thresholds force the third high. -/
theorem no_integral_scan_of_partial_period_one
    (hn : 30 ≤ n) (b : ℕ) (hb : 1 ≤ b) (hend : b + 3 < t)
    (hCol : ∀ z, cost (idx b ((Nat.le_add_right b 3).trans_lt hend)) false false z =
      cost (idx (b + 1) ((Nat.add_le_add_left (Nat.le_add_right 1 2) b).trans_lt hend))
          false false z)
    (hRows : ∀ q, b + 1 ≤ q → q ≤ b + 2 → ∀ hq : q < t, ∀ hq' : q + 1 < t, ∀ l o z,
      cost (idx q hq) l o z = cost (idx (q+1) hq') l o z) : False := by
  have hbt := (Nat.le_add_right b 3).trans_lt hend
  have hb₁ : b+1<t := (Nat.add_le_add_left (Nat.le_add_right 1 2) b).trans_lt hend
  have hb₂ : b+2<t := (Nat.lt_succ_self _).trans hend
  have hx : b+1≤b+2 := Nat.add_le_add_left (Nat.le_succ 1) b
  have hg (q : ℕ) (hlo : b+1≤q) (hhi : q≤b+2) (hq : q<t) (hq' : q+1<t) :
      g (a+q) = g (a+(q+1)) := by
    have hq1 := (hb.trans (Nat.le_succ b)).trans hlo
    exact integral_full_row_own hTables hScan hn q (q+1) hq1
      (hq1.trans (Nat.le_succ q)) hq hq' (hRows q hlo hhi hq hq')
  have h₁ := hg (b+1) le_rfl hx hb₁ hb₂
  have h₂ := hg (b+2) hx le_rfl hb₂ hend
  have hinit : g (a+b) = g (a+(b+1)) := by
    by_cases hBit : seq b = true ∨ seq (b+1) = true
    · exact integral_partial_own_of_high_bit hSigned hTables hScan hn b 1 hb hb₂ hCol
        (hRows (b+1) le_rfl hx hb₁ hb₂) hBit
    · have hLow₀ : seq b = false := Bool.eq_false_of_not_eq_true (fun h => hBit (Or.inl h))
      have hLow₁ : seq (b+1) = false := Bool.eq_false_of_not_eq_true (fun h => hBit (Or.inr h))
      have hseq := rankCertificationSequence_spec exists_overlapFree_binary
      have hHigh := overlap_free_after_two_low seq hseq b hLow₀ hLow₁
      have h0 := integral_high_corner hTables hScan b hb hbt
      have h1 := integral_high_corner hTables hScan (b+1) (hb.trans (Nat.le_succ b)) hb₁
      have h2 := integral_high_corner hTables hScan (b+2)
        (hb.trans ((Nat.le_succ b).trans hx)) hb₂
      simp only [integralScanThreshold,hLow₀,Bool.false_eq_true,ite_false,add_zero] at h0
      simp only [integralScanThreshold,hLow₁,Bool.false_eq_true,ite_false,add_zero] at h1
      simp only [integralScanThreshold,hHigh,ite_true] at h2
      have hf : a+(b+1)-1=a+b := by rw [←Nat.add_assoc, Nat.add_sub_cancel]
      have hf' : a+(b+2)-1=a+(b+1) := by
        change a+((b+1)+1)-1=a+(b+1)
        rw [←Nat.add_assoc, Nat.add_sub_cancel]
      have hs₀ : a+b+1=a+(b+1) := Nat.add_assoc _ _ _
      have hs₁ : a+(b+1)+1=a+(b+2) := Nat.add_assoc _ _ _
      have hs₂ : a+(b+2)+1=a+(b+3) := Nat.add_assoc _ _ _
      rw [hs₀] at h0
      rw [hf,hs₁,←h₁] at h1
      rw [hf',hs₂,←h₂,←h₁,←hRows (b+1) le_rfl hx hb₁ hb₂] at h2
      exact period_one_partial_initial_own_of_two_low hSigned hTables _ _
        (Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hb) (Nat.le_add_left b a))
        _ _ _ low hCol h0 h1 h2 (natural_half_partial_table_reserves n).1
  have hFirst : g (a+(b+1)-1) = g (a+((b+1)+1)-1) := by
    simp only [← Nat.add_assoc, Nat.add_sub_cancel]
    exact hinit
  apply no_periodic_scan_of_matching_tables hSigned hTables hn (le_refl _) hScan (b+1) 1
    (hb.trans (Nat.le_succ b)) (Nat.succ_pos 0) hend hFirst
  intro q hq hq' l o z
  exact hRows q hq hq' (hq'.trans_lt hb₂) ((Nat.add_le_add_right hq' 1).trans_lt hend) l o z

include hSigned hTables in
/-- For a long label period only complete rows are needed. Move the first
comparison one row to the right; the first complete row fixes its left bit. -/
theorem no_integral_scan_of_shifted_full_rows
    (hn : 30 ≤ n) (b p : ℕ) (hb : 1 ≤ b) (hp : 0 < p) (hEnd : b + 2 + 2 * p < t)
    (hRows : ∀ q, b + 1 ≤ q → q ≤ b + 2 + p → ∀ hq : q < t, ∀ hq' : q + p < t, ∀ l o z,
      cost (idx q hq) l o z = cost (idx (q+p) hq') l o z) : False := by
  have hb₁ : b+1<t := ((Nat.le_succ (b+1)).trans (Nat.le_add_right (b+2) (2*p))).trans_lt hEnd
  have hb₁p : b+1+p<t := ((Nat.add_le_add_right (Nat.le_succ (b+1)) p).trans
    (Nat.add_le_add_left ((Nat.le_add_right p p).trans_eq (Nat.two_mul p).symm) (b+2))).trans_lt
        hEnd
  have hu := integral_full_row_own hTables hScan hn (b+1) (b+1+p)
    (hb.trans (Nat.le_succ b)) (hb.trans ((Nat.le_succ b).trans (Nat.le_add_right _ _)))
    hb₁ hb₁p (hRows (b+1) le_rfl ((Nat.le_succ (b+1)).trans (Nat.le_add_right _ _)) hb₁ hb₁p)
  have hInit : g (a+(b+2)-1) = g (a+((b+2)+p)-1) := by
    calc
      _ = g (a+(b+1)) := by
        change g (a+((b+1)+1)-1) = _
        rw [← Nat.add_assoc, Nat.add_sub_cancel]
      _ = g (a+(b+1+p)) := hu
      _ = _ := by
        have hIndex : a+(b+2+p)-1=a+(b+1+p) := by
          rw [show b+2+p=(b+1+p)+1 from Nat.add_right_comm (b+1) 1 p,
            ← Nat.add_assoc a (b+1+p) 1, Nat.add_sub_cancel]
        exact congrArg g hIndex.symm
  apply no_periodic_scan_of_matching_tables hSigned hTables hn (le_refl _) hScan (b+2) p
    (hb.trans (Nat.le_add_right _ _)) hp hEnd hInit
  intro q hlo hhi l o z
  have hqp : q+p<t := ((Nat.add_le_add_right hhi p).trans_eq
    (by rw [Nat.add_assoc, ← Nat.two_mul])).trans_lt hEnd
  exact hRows q ((Nat.le_succ (b+1)).trans hlo) hhi
    ((Nat.le_add_right q p).trans_lt hqp) hqp l o z

include hSigned hTables in
/-- For period two the smaller available physical window still suffices.
If both partial rows use low thresholds, the next full pair forces a
third low threshold on the same stride, which overlap-freeness excludes. -/
theorem no_integral_scan_of_partial_period_two
    (hn : 30 ≤ n) (b : ℕ) (hb : 1 ≤ b) (hend : b + 6 < t)
    (hCol : ∀ z, cost (idx b ((Nat.le_add_right b 6).trans_lt hend)) false false z =
       cost (idx (b + 2) ((Nat.add_le_add_left (Nat.le_add_right 2 4) b).trans_lt hend)) false false
           z)
    (hRows : ∀ q, b + 1 ≤ q → q ≤ b + 3 → ∀ hq : q < t, ∀ hq' : q + 2 < t, ∀ l o z,
      cost (idx q hq) l o z = cost (idx (q+2) hq') l o z) : False := by
  have room (i : ℕ) (hi : i≤6) : b+i<t := (Nat.add_le_add_left hi b).trans_lt hend
  have hlo (i : ℕ) : 1≤b+i := hb.trans (Nat.le_add_right b i)
  have h13 : b+1≤b+3 := Nat.add_le_add_left (Nat.le_add_right 1 2) b
  have h23 : b+2≤b+3 := Nat.le_succ (b+2)
  by_cases hBit : seq b = true ∨ seq (b+2) = true
  · have hInit := integral_partial_own_of_high_bit hSigned hTables hScan hn b 2 hb
      (room 3 (Nat.le_add_right 3 3)) hCol (hRows (b+1) le_rfl h13
        (room 1 (Nat.le_add_right 1 5)) (room 3 (Nat.le_add_right 3 3))) hBit
    have hFirst : g (a+(b+1)-1)=g (a+((b+1)+2)-1) := by
      rw [Nat.add_right_comm b 1 2]
      simp only [← Nat.add_assoc,Nat.add_sub_cancel]
      simpa only [Nat.add_assoc] using hInit
    apply no_periodic_scan_of_matching_tables hSigned hTables hn (le_refl _) hScan (b+1) 2
      (hlo 1) (Nat.succ_pos 1) (room 5 (Nat.le_succ 5)) hFirst
    intro q hq hq' l o z
    exact hRows q hq hq' (hq'.trans_lt (room 3 (Nat.le_add_right 3 3)))
      ((Nat.add_le_add_right hq' 2).trans_lt (room 5 (Nat.le_succ 5))) l o z
  · have hLow₀ : seq b = false := Bool.eq_false_of_not_eq_true (fun h => hBit (Or.inl h))
    have hLow₂ : seq (b+2) = false := Bool.eq_false_of_not_eq_true (fun h => hBit (Or.inr h))
    have u1 := integral_full_row_own hTables hScan hn (b+1) (b+3) (hlo 1) (hlo 3)
      (room 1 (Nat.le_add_right 1 5)) (room 3 (Nat.le_add_right 3 3)) (hRows (b+1) le_rfl h13 _ _)
    have u2 := integral_full_row_own hTables hScan hn (b+2) (b+4) (hlo 2) (hlo 4)
      (room 2 (Nat.le_add_right 2 4)) (room 4 (Nat.le_add_right 4 2)) (hRows (b+2)
        (Nat.le_succ (b+1)) h23 _ _)
    have eq1 : a+(b+2)-1=a+(b+1) := by
      change a+((b+1)+1)-1=a+(b+1)
      rw [←Nat.add_assoc, Nat.add_sub_cancel]
    have eq3 : a+(b+4)-1=a+(b+3) := by
      change a+((b+3)+1)-1=a+(b+3)
      rw [←Nat.add_assoc, Nat.add_sub_cancel]
    have hm := (rank_certification_scan_next_eq_of_equal_right_corners hTables hScan
      (b+2) (b+4) (hlo 2) (room 2 (Nat.le_add_right 2 4)) (hlo 4) (room 4 (Nat.le_add_right 4 2))
      (fun z => by
        rw [eq1,eq3,←u1,←u2]
        exact hRows (b+2) (Nat.le_succ (b+1)) h23
          (room 2 (Nat.le_add_right 2 4)) (room 4 (Nat.le_add_right 4 2)) _ _ z)).2
    let values := fun q => if h : q<t then
      ((signedOcc mask (idx q h)).2.1.length : ℚ) / lengths (idx q h) else 0
    have hv (q : ℕ) (_h₁ : 1≤q) (hq : q<t) :
        values q = ((signedOcc mask (idx q hq)).2.1.length : ℚ) / lengths (idx q hq) :=
      dite_eq_left hq
    have hval : values (b+2)=values (b+4) := by
      rw [hv (b+2) (hlo 2) (room 2 (Nat.le_add_right 2 4)),
        hv (b+4) (hlo 4) (room 4 (Nat.le_add_right 4 2))]
      exact hm
    have band₁ := rank_certification_scan_interior_value_band hSigned hTables hScan values hv
      (b+2) (hlo 2) (room 2 (Nat.le_add_right 2 4))
    have band₂ := rank_certification_scan_interior_value_band hSigned hTables hScan values hv
      (b+4) (hlo 4) (room 4 (Nat.le_add_right 4 2))
    rw [← hval] at band₂
    have hsame := threshold_bit_eq_of_common_halfopen_band low 31 (values (b+2))
      (seq (b+2)) (seq (b+4)) band₁.1 band₁.2 band₂.1 band₂.2
    have hseq := rankCertificationSequence_spec exists_overlapFree_binary
    exact overlap_free_no_three_at_stride_two seq hseq b (hLow₀.trans hLow₂.symm) hsame


include hSigned hTables hScan in
theorem integral_scan_false_of_absolute_full_or_partial_rows
    (hn : 30 ≤ n) (base p : ℕ) (hp : 2 ≤ p) (hbase : a < base)
    (hEnd : base + 3 * p < a + t)
    (hCol : ∀ (hu : base < N) (hv : base + p < N) z,
      cost ⟨base, hu⟩ false false z = cost ⟨base + p, hv⟩ false false z)
    (hRows : ∀ q, base + 1 ≤ q → q ≤ base + p + 1 + (if 3 ≤ p then 1 else 0) →
      ∀ (hu : q < N) (hv : q + p < N) l o z,
        cost ⟨q, hu⟩ l o z = cost ⟨q + p, hv⟩ l o z) : False := by
  let b := base-a
  have hb : 1≤b := Nat.succ_le_of_lt (Nat.sub_pos_of_lt hbase)
  have hEq : a+b=base := Nat.add_sub_of_le hbase.le
  have hRoom : b+3*p<t := by
    apply Nat.lt_of_add_lt_add_left (n := a)
    rw [←Nat.add_assoc,hEq]
    exact hEnd
  by_cases he : 3≤p
  · have hPlain (q : ℕ) (hlo : b+1≤q) (hhi : q≤b+2+p) (hq : q<t) (hq' : q+p<t) (l o z : Bool) :
        cost (idx q hq) l o z=cost (idx (q+p) hq') l o z := by
      have hLow : base+1≤a+q := by
        rw [←hEq,Nat.add_assoc]
        exact Nat.add_le_add_left hlo a
      have hHigh : a+q≤base+p+1+(if 3≤p then 1 else 0) := by
        have hEndPos : a+(b+2+p) = base+p+1+(if 3≤p then 1 else 0) := by
          rw [ite_eq_left he, Nat.add_right_comm b 2 p]
          change a+(b+p+(1+1))=(base+p+1)+1
          rw [← Nat.add_assoc (b+p) 1 1, ← Nat.add_assoc a (b+p+1) 1,
            ← Nat.add_assoc a (b+p) 1, ←Nat.add_assoc a b p, hEq]
        exact (Nat.add_le_add_left hhi a).trans_eq hEndPos
      exact (by
        simpa only [integralScanIndex,Nat.add_assoc] using
          hRows (a+q) hLow hHigh (idx q hq).isLt
          (show a+q+p<N by rw [Nat.add_assoc]; exact (idx (q+p) hq').isLt) l o z)
    have hSpan : b+2+2*p≤b+3*p := by
      rw [Nat.add_assoc,show 3*p=2*p+p from Nat.succ_mul 2 p,Nat.add_comm (2*p)]
      exact Nat.add_le_add_left (Nat.add_le_add_right hp _) b
    exact no_integral_scan_of_shifted_full_rows hSigned hTables hScan hn b p hb
      (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp) (hSpan.trans_lt hRoom) hPlain
  · have hp2 : p=2 := le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge he)) hp
    subst p
    apply no_integral_scan_of_partial_period_two hSigned hTables hScan hn b hb hRoom
    · intro z
      have eq : a+(b+2)=base+2 := (Nat.add_assoc a b 2).symm.trans (congrArg (·+2) hEq)
      simp only [integralScanIndex, hEq,eq]
      exact hCol (((Nat.le_add_right base 6).trans_lt hEnd).trans hScan.end_bound)
        (((Nat.add_le_add_left (Nat.le_add_right 2 4) base).trans_lt hEnd).trans hScan.end_bound) z
    · intro q hlo hhi hq hq' l o z
      have hu : base+1≤a+q := by
        rw [←hEq,Nat.add_assoc]
        exact Nat.add_le_add_left hlo a
      have hv : a+q≤base+2+1+(if 3≤(2:ℕ) then 1 else 0) := by
        rw [ite_eq_right (Nat.not_succ_le_self 2),Nat.add_zero,←hEq,Nat.add_assoc a b]
        exact Nat.add_le_add_left hhi a
      simpa only [integralScanIndex,Nat.add_assoc] using
        hRows (a+q) hu hv (idx q hq).isLt
          (show a+q+2<N by rw [Nat.add_assoc]; exact (idx (q+2) hq').isLt) l o z

include hSigned hTables hScan in
theorem integral_scan_false_of_absolute_period_one_rows
    (hn : 30 ≤ n) (base : ℕ) (hbase : a < base) (hEnd : base + 3 < a + t)
    (hCol : ∀ (hu : base < N) (hv : base + 1 < N) z,
      cost ⟨base, hu⟩ false false z = cost ⟨base + 1, hv⟩ false false z)
    (hRows : ∀ q, base + 1 ≤ q → q ≤ base + 2 → ∀ (hu : q < N) (hv : q + 1 < N) l o z,
      cost ⟨q, hu⟩ l o z = cost ⟨q + 1, hv⟩ l o z) : False := by
  let b := base-a
  have hb : 1≤b := Nat.succ_le_of_lt (Nat.sub_pos_of_lt hbase)
  have hEq : a+b=base := Nat.add_sub_of_le hbase.le
  have hRoom : b+3<t := by
    apply Nat.lt_of_add_lt_add_left (n := a)
    rw [←Nat.add_assoc,hEq]
    exact hEnd
  apply no_integral_scan_of_partial_period_one hSigned hTables hScan hn b hb hRoom
  · intro z
    have eq : a+(b+1)=base+1 := (Nat.add_assoc a b 1).symm.trans (congrArg (·+1) hEq)
    simp only [integralScanIndex, hEq,eq]
    exact hCol (((Nat.le_add_right base 3).trans_lt hEnd).trans hScan.end_bound)
      (((Nat.add_le_add_left (Nat.le_add_right 1 2) base).trans_lt hEnd).trans hScan.end_bound) z
  · intro q hlo hhi hq hq' l o z
    have hu : base+1≤a+q := by
      rw [←hEq,Nat.add_assoc]
      exact Nat.add_le_add_left hlo a
    have hv : a+q≤base+2 := by
      rw [←hEq,Nat.add_assoc]
      exact Nat.add_le_add_left hhi a
    simpa only [integralScanIndex,Nat.add_assoc] using
      hRows (a+q) hu hv (idx q hq).isLt
        (show a+q+1<N by rw [Nat.add_assoc]; exact (idx (q+1) hq').isLt) l o z


end
end BurnsideX.Proof
