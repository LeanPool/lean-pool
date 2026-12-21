/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Reverse.Defs
public import LeanPool.KPZDirectedLandscape.TASEP.Reverse.Endpoints
import LeanPool.KPZDirectedLandscape.TASEP.QPower.Extended

/-! The descending bridge partitions at the first strict hit, including time zero. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem reverse_hitPay_zero_below (lower : ℤ) (bs p : List ℤ)
    (hb : ∀ b ∈ bs, lower ≤ b) (hp : ∀ w ∈ p, w ≤ lower) :
    reverseHitPay bs p = 0 := by
  induction bs generalizing p with
  | nil => exact reverse_hitPay_nil p
  | cons b bs ih =>
    cases p with
    | nil => rfl
    | cons w p =>
      have hw := (hp w (List.mem_cons_self ..)).trans (hb b (List.mem_cons_self ..))
      rw [reverse_hitPay_cons, ite_eq_right (not_lt.mpr hw)]
      exact ih p (fun c hc => hb c (List.mem_cons_of_mem _ hc))
        (fun v hv => hp v (List.mem_cons_of_mem _ hv))

open Classical in
private theorem reverse_downPay_hit_eq_zero_below {lower x : ℤ} (z : ℤ) (bs : List ℤ)
    (hb : ∀ b ∈ bs, lower ≤ b) (hx : x ≤ lower) :
    reverseDownPay z bs.length x (reverseHitPay bs) = 0 := by
  rw [← reverse_downPay_zero z bs.length x]
  apply reverse_downPay_ext
  intro p _ hle
  exact reverse_hitPay_zero_below lower bs p hb (fun w hw => (hle w hw).trans hx)

open Classical in
/-- The first hit leaves a free bridge to the endpoint, on the wedge where the extended
kernel agrees with the geometric kernel. -/
theorem reverse_downPay_eq_strictHitSum (lower z x : ℤ) (bs : List ℤ)
    (hz : z ≤ lower) (hb : ∀ b ∈ bs, lower ≤ b) :
    reverseDownPay z bs.length x (reverseHitPay bs) =
      strictHitSum lower (fun m w => qBar m w z) bs x := by
  induction bs generalizing x with
  | nil => simp [reverseDownPay, reverse_hitPay_nil, strictHitSum]
  | cons b bs ih =>
    have hbl := hb b (List.mem_cons_self ..)
    have ht (w : ℤ) (hw : w ∈ bs) := hb w (List.mem_cons_of_mem _ hw)
    rw [strictHitSum]
    by_cases h : b < x
    · rw [ite_eq_left h]
      let m : ℕ+ := ⟨bs.length + 1, Nat.succ_pos _⟩
      change _ = qBar m x z
      rw [qBar_eq_qPower m (hz.trans_lt (hbl.trans_lt h))]
      change reverseDownPay z (bs.length + 1) x (reverseHitPay (b :: bs)) =
        qPower (bs.length + 1) x z
      rw [← reverse_downPay_one, reverseDownPay, reverseDownPay]
      simp_rw [reverse_hitPay_cons b x bs, ite_eq_left h]
    · rw [ite_eq_right h, List.length_cons, reverseDownPay]
      have hsub : Finset.Ioo lower x ⊆ Finset.Ico z x := by
        intro w hw
        obtain ⟨hl, hr⟩ := Finset.mem_Ioo.mp hw
        exact Finset.mem_Ico.mpr ⟨hz.trans hl.le, hr⟩
      simp_rw [reverse_hitPay_cons b x bs, ite_eq_right h]
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro w _hw
        rw [ih w ht]
      · intro w hw hnot
        have hwl : w ≤ lower := by
          have hr := (Finset.mem_Ico.mp hw).2
          rw [Finset.mem_Ioo] at hnot
          omega
        rw [reverse_downPay_hit_eq_zero_below z bs ht hwl, mul_zero]

end KPZDirectedLandscape.TASEP
