/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Pure-Kernel Zero-Mathlib Farkas, Contact-Kill & S2 Helper Soundness for `CheckerS7AKernel`
  (`Kepler.Graphs.StaticCert.SoundS7AKernelFarkas`).

  Split from `SoundS7AKernel.lean` to stay under the 2,000 LOC module limit.
  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.SoundS7AKernel

@[expose] public section

namespace Kepler.Graphs.StaticCert

/-! ### §1a Verified 16-Bit Stride Math Tables & `TblS7A` Invariant -/

private theorem sqV0FastS7A_chk :
    (List.range 8).all (fun t => (List.range 5).all (fun q =>
      Nat.beq (sqV0FastS7A t q) (squanderVertexFastS7K t q))) = true := by
  decide +kernel

theorem sqV0FastS7A_eq (t q : Nat) : sqV0FastS7A t q = squanderVertexFastS7K t q := by
  by_cases ht : t < 8
  · by_cases hq : q < 5
    · have := List.all_eq_true.mp (List.all_eq_true.mp sqV0FastS7A_chk t (List.mem_range.mpr ht)) q (List.mem_range.mpr hq)
      exact Nat.eq_of_beq_eq_true this
    · have hq5 : Nat.ble q 4 = false := by cases h : Nat.ble q 4; rfl; exfalso; have := Nat.ble_eq.mp h; omega
      have h8 : 8 ≤ t + q ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
      unfold sqV0FastS7A squanderVertexFastS7K; rw [hq5]
      have ht_le : Nat.ble t 7 = true := Nat.ble_eq.mpr (by omega)
      rw [ht_le]
      rcases h8 with hge | rfl | rfl | rfl
      · rw [show Nat.add t q = t + q from rfl, Nat.ble_eq.mpr hge]
      · have hc : (List.range 8).all (fun t => Nat.beq (squanderVertexFastS7K t 5) 15410) = true := by decide +kernel
        exact (Nat.eq_of_beq_eq_true (List.all_eq_true.mp hc t (List.mem_range.mpr ht))).symm
      · have hc : (List.range 8).all (fun t => Nat.beq (squanderVertexFastS7K t 6) 15410) = true := by decide +kernel
        exact (Nat.eq_of_beq_eq_true (List.all_eq_true.mp hc t (List.mem_range.mpr ht))).symm
      · have hc : (List.range 8).all (fun t => Nat.beq (squanderVertexFastS7K t 7) 15410) = true := by decide +kernel
        exact (Nat.eq_of_beq_eq_true (List.all_eq_true.mp hc t (List.mem_range.mpr ht))).symm
  · have ht8 : Nat.ble t 7 = false := by cases h : Nat.ble t 7; rfl; exfalso; have := Nat.ble_eq.mp h; omega
    have h8 : Nat.ble 8 (Nat.add t q) = true := Nat.ble_eq.mpr (by change 8 ≤ t + q; omega)
    unfold sqV0FastS7A squanderVertexFastS7K; rw [ht8, h8]

private theorem tqOpenFastS7A_chk :
    (List.range 4).all (fun q => (List.range 8).all (fun md =>
      Nat.beq (tqOpenFastS7A q md) (minVWeightTQFastS7K q md))) = true := by
  decide +kernel

theorem tqOpenFastS7A_eq (q md : Nat) (hq4 : q ≠ 4) : tqOpenFastS7A q md = minVWeightTQFastS7K q md := by
  by_cases hq : q < 4
  · by_cases hmd : md < 8
    · exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp (List.all_eq_true.mp tqOpenFastS7A_chk q (List.mem_range.mpr hq)) md (List.mem_range.mpr hmd))
    · have hmd7 : Nat.ble md 7 = false := by cases h : Nat.ble md 7; rfl; exfalso; have := Nat.ble_eq.mp h; omega
      have hmd8 : Nat.ble 8 md = true := Nat.ble_eq.mpr (by omega)
      have hq3 : Nat.ble q 3 = true := Nat.ble_eq.mpr (by omega)
      have hq5 : Nat.ble 5 q = false := by cases h : Nat.ble 5 q; rfl; exfalso; have := Nat.ble_eq.mp h; omega
      unfold tqOpenFastS7A minVWeightTQFastS7K; rw [hq3, hmd7, hq5, hmd8]
  · have hq3 : Nat.ble q 3 = false := by cases h : Nat.ble q 3; rfl; exfalso; have := Nat.ble_eq.mp h; omega
    have hq5 : Nat.ble 5 q = true := Nat.ble_eq.mpr (by omega)
    unfold tqOpenFastS7A minVWeightTQFastS7K; rw [hq3, hq5]

private theorem sqExactRFastS7A_chk :
    (List.range 7).all (fun t => (List.range 4).all (fun q => (List.range 4).all (fun r5 =>
      (List.range 3).all (fun r6 =>
        if r5 + r6 = 0 then true
        else Nat.beq (sqExactRFastS7A t q r5 r6 (r5 + r6) (t + q + (r5 + r6))) (squanderVertexS7ExactK t q r5 r6))))) = true := by
  decide +kernel

theorem sqExactRFastS7A_eq (t q r5 r6 : Nat) (hr : r5 + r6 ≠ 0) :
    sqExactRFastS7A t q r5 r6 (r5 + r6) (t + q + (r5 + r6)) = squanderVertexS7ExactK t q r5 r6 := by
  have hr_ne : Bool.casesOn (Nat.beq r5 0) false (Nat.beq r6 0) = false := by
    cases h5 : Nat.beq r5 0; rfl; cases h6 : Nat.beq r6 0; rfl
    have := Nat.eq_of_beq_eq_true h5; have := Nat.eq_of_beq_eq_true h6; omega
  unfold squanderVertexS7ExactK; rw [hr_ne]; dsimp only
  by_cases hdeg : 3 ≤ t + q + (r5 + r6) ∧ t + q + (r5 + r6) ≤ 6
  · by_cases hq3 : q ≤ 3
    · by_cases hr3 : r5 + r6 ≤ 3
      · by_cases hr6 : r6 ≤ 2
        · have ht7 : t < 7 := by omega
          have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp sqExactRFastS7A_chk
            t (List.mem_range.mpr ht7)) q (List.mem_range.mpr (by omega))) r5 (List.mem_range.mpr (by omega))) r6 (List.mem_range.mpr (by omega))
          have hnz : (r5 + r6 = 0) = False := eq_false hr
          simp only [hnz, ↓reduceIte] at this
          have h := Nat.eq_of_beq_eq_true this; unfold squanderVertexS7ExactK at h; rw [hr_ne] at h; exact h
        · have hnr6 : Nat.ble r6 2 = false := by cases h : Nat.ble r6 2; rfl; exfalso; have := Nat.ble_eq.mp h; omega
          have hr60 : Nat.beq r6 0 = false := by cases h : Nat.beq r6 0; rfl; have := Nat.eq_of_beq_eq_true h; omega
          have hr61 : Nat.beq r6 1 = false := by cases h : Nat.beq r6 1; rfl; have := Nat.eq_of_beq_eq_true h; omega
          have hr62 : Nat.beq r6 2 = false := by cases h : Nat.beq r6 2; rfl; have := Nat.eq_of_beq_eq_true h; omega
          have ht5 : Nat.beq t 5 = false := by cases h : Nat.beq t 5; rfl; have := Nat.eq_of_beq_eq_true h; omega
          have h3 : Nat.ble 3 (t + q + (r5 + r6)) = true := Nat.ble_eq.mpr hdeg.1
          have h6 : Nat.ble (t + q + (r5 + r6)) 6 = true := Nat.ble_eq.mpr hdeg.2
          unfold sqExactRFastS7A
          simp only [show Nat.add _ _ = _ + _ from rfl, h3, h6]
          cases hd6 : Nat.beq (t + q + (r5 + r6)) 6 <;> simp [hnr6, hr60, hr61, hr62, ht5] <;>
            (cases q.ble 3 <;> cases (r5 + r6).ble 3 <;> rfl)
      · unfold sqExactRFastS7A; dsimp only
        have h3 : Nat.ble 3 (t + q + (r5 + r6)) = true := Nat.ble_eq.mpr hdeg.1
        have h6 : Nat.ble (t + q + (r5 + r6)) 6 = true := Nat.ble_eq.mpr hdeg.2
        have hnr3 : Nat.ble (r5 + r6) 3 = false := by cases h : Nat.ble (r5 + r6) 3; rfl; exfalso; have := Nat.ble_eq.mp h; omega
        have hq_b : Nat.ble q 3 = true := Nat.ble_eq.mpr hq3
        by_cases h6e : t + q + (r5 + r6) = 6
        · have h5ne : Nat.beq t 5 = false := by cases h : Nat.beq t 5; rfl; exfalso; have := Nat.eq_of_beq_eq_true h; omega
          simp [h6e, h5ne]; rfl
        · have hd6 : Nat.beq (t + q + (r5 + r6)) 6 = false := by cases h : Nat.beq (t + q + (r5 + r6)) 6; rfl; exfalso; exact h6e (Nat.eq_of_beq_eq_true h)
          simp only [show Nat.add _ _ = _ + _ from rfl, h3, h6, hd6, hq_b, hnr3]
          cases hr60 : Nat.beq r6 0
          · cases hr61 : Nat.beq r6 1
            · cases hr62 : Nat.beq r6 2
              · rfl
              · have : r6 = 2 := Nat.eq_of_beq_eq_true hr62
                have : Nat.beq r5 0 = false := by cases h : Nat.beq r5 0; rfl; have := Nat.eq_of_beq_eq_true h; omega
                simp [this]
            · have : r6 = 1 := Nat.eq_of_beq_eq_true hr61
              have h50 : Nat.beq r5 0 = false := by cases h : Nat.beq r5 0; rfl; have := Nat.eq_of_beq_eq_true h; omega
              have h51 : Nat.beq r5 1 = false := by cases h : Nat.beq r5 1; rfl; have := Nat.eq_of_beq_eq_true h; omega
              simp [h50, h51]
          · have : r6 = 0 := Nat.eq_of_beq_eq_true hr60
            have h50 : Nat.beq r5 0 = false := by cases h : Nat.beq r5 0; rfl; have := Nat.eq_of_beq_eq_true h; omega
            have h51 : Nat.beq r5 1 = false := by cases h : Nat.beq r5 1; rfl; have := Nat.eq_of_beq_eq_true h; omega
            have h52 : Nat.beq r5 2 = false := by cases h : Nat.beq r5 2; rfl; have := Nat.eq_of_beq_eq_true h; omega
            have h53 : Nat.beq r5 3 = false := by cases h : Nat.beq r5 3; rfl; have := Nat.eq_of_beq_eq_true h; omega
            simp [h51, h52, h53]
    · unfold sqExactRFastS7A
      have h3 : Nat.ble 3 (t + q + (r5 + r6)) = true := Nat.ble_eq.mpr hdeg.1
      have h6 : Nat.ble (t + q + (r5 + r6)) 6 = true := Nat.ble_eq.mpr hdeg.2
      have hnq3 : Nat.ble q 3 = false := by cases h : Nat.ble q 3; rfl; exfalso; have := Nat.ble_eq.mp h; omega
      have hq0 : Nat.beq q 0 = false := by cases h : Nat.beq q 0; rfl; have := Nat.eq_of_beq_eq_true h; omega
      have hq1 : Nat.beq q 1 = false := by cases h : Nat.beq q 1; rfl; have := Nat.eq_of_beq_eq_true h; omega
      have hq2 : Nat.beq q 2 = false := by cases h : Nat.beq q 2; rfl; have := Nat.eq_of_beq_eq_true h; omega
      have hq3' : Nat.beq q 3 = false := by cases h : Nat.beq q 3; rfl; have := Nat.eq_of_beq_eq_true h; omega
      have ht5 : Nat.beq t 5 = false := by cases h : Nat.beq t 5; rfl; have := Nat.eq_of_beq_eq_true h; omega
      simp only [show Nat.add _ _ = _ + _ from rfl, h3, h6]
      cases hd6 : Nat.beq (t + q + (r5 + r6)) 6
      · simp only [hnq3]
        cases hr60 : Nat.beq r6 0
        · cases hr61 : Nat.beq r6 1
          · cases hr62 : Nat.beq r6 2
            · rfl
            · have hr6v : r6 = 2 := Nat.eq_of_beq_eq_true hr62
              have hr50 : r5 = 0 := by omega
              simp [hr50, hq1]
          · have hr6v : r6 = 1 := Nat.eq_of_beq_eq_true hr61
            rcases (by omega : r5 = 0 ∨ r5 = 1) with rfl | rfl <;> (simp [hq0, hq1, hq2, hq3']; try rfl)
        · have hr6v : r6 = 0 := Nat.eq_of_beq_eq_true hr60
          rcases (by omega : r5 = 1 ∨ r5 = 2) with rfl | rfl <;> (simp [hq0, hq1, hq2, hq3']; try rfl)
      · simp [ht5]
  · unfold sqExactRFastS7A
    have hok' : Nat.ble 3 (t + q + (r5 + r6)) = false ∨ Nat.ble (t + q + (r5 + r6)) 6 = false := by
      cases h1 : Nat.ble 3 (t + q + (r5 + r6)); exact Or.inl rfl
      cases h2 : Nat.ble (t + q + (r5 + r6)) 6; exact Or.inr rfl
      exfalso; exact hdeg ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2⟩
    rcases hok' with h1 | h2
    · simp [h1]
    · simp [h2]
      cases Nat.ble 3 (t + q + (r5 + r6)) <;> rfl

private theorem minVOpenRFastS7A_chk :
    (List.range 2).all (fun eb => (List.range 2).all (fun tb => (List.range 4).all (fun q =>
      (List.range 4).all (fun r5 => (List.range 3).all (fun r6 => (List.range 7).all (fun md =>
        if r5 + r6 = 0 then true
        else Nat.beq (minVOpenRFastS7A (eb + 3) tb q r5 r6 (r5 + r6) md) (minVWeightS7OpenK (eb + 3) tb q r5 r6 md))))))) = true := by
  decide +kernel

theorem minVOpenRFastS7A_eq (eff t q r5 r6 md : Nat) (hr : r5 + r6 ≠ 0) (hmd : md ≤ 6) :
    minVOpenRFastS7A eff t q r5 r6 (r5 + r6) md = minVWeightS7OpenK eff t q r5 r6 md := by
  by_cases hq3 : q ≤ 3
  · by_cases hr3 : r5 + r6 ≤ 3
    · by_cases hr6 : r6 ≤ 2
      · have heff_red : Nat.ble 4 eff = Nat.ble 4 ((if eff ≤ 3 then 0 else 1) + 3) := by
          by_cases h : eff ≤ 3
          · simp only [h, ↓reduceIte]; cases hb : Nat.ble 4 eff; rfl; exfalso; have := Nat.ble_eq.mp hb; omega
          · simp only [h, ↓reduceIte]; exact Nat.ble_eq.mpr (by omega)
        have ht_red : Nat.beq t 0 = Nat.beq (if t = 0 then 0 else 1) 0 := by
          cases t <;> rfl
        have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
          minVOpenRFastS7A_chk (if eff ≤ 3 then 0 else 1) (List.mem_range.mpr (by split <;> omega)))
          (if t = 0 then 0 else 1) (List.mem_range.mpr (by split <;> omega)))
          q (List.mem_range.mpr (by omega))) r5 (List.mem_range.mpr (by omega))) r6 (List.mem_range.mpr (by omega)))
          md (List.mem_range.mpr (by omega))
        have hnz : (r5 + r6 = 0) = False := eq_false hr
        simp only [hnz, ↓reduceIte] at hchk
        have hl : minVOpenRFastS7A eff t q r5 r6 (r5 + r6) md = minVOpenRFastS7A ((if eff ≤ 3 then 0 else 1) + 3) (if t = 0 then 0 else 1) q r5 r6 (r5 + r6) md := by
          unfold minVOpenRFastS7A; rw [heff_red, ht_red]
        have hr_eq : minVWeightS7OpenK eff t q r5 r6 md = minVWeightS7OpenK ((if eff ≤ 3 then 0 else 1) + 3) (if t = 0 then 0 else 1) q r5 r6 md := by
          unfold minVWeightS7OpenK
          cases r6 with
          | succ r6' =>
            have h6f : Nat.beq (r6' + 1) 0 = false := rfl
            simp only [h6f, heff_red, ht_red]
          | zero => cases r5 with
            | zero => exact absurd rfl hr
            | succ r5' =>
              have h6t : Nat.beq 0 0 = true := rfl
              have h5f : Nat.beq (r5' + 1) 0 = false := rfl
              simp only [h6t, h5f, heff_red, ht_red]
        rw [hl, hr_eq]; exact Nat.eq_of_beq_eq_true hchk
      · have hnr6 : Nat.ble r6 2 = false := by cases h : Nat.ble r6 2; rfl; exfalso; have := Nat.ble_eq.mp h; omega
        have hr60 : Nat.beq r6 0 = false := by cases h : Nat.beq r6 0; rfl; have := Nat.eq_of_beq_eq_true h; omega
        have hr61 : Nat.beq r6 1 = false := by cases h : Nat.beq r6 1; rfl; have := Nat.eq_of_beq_eq_true h; omega
        have hr62 : Nat.beq r6 2 = false := by cases h : Nat.beq r6 2; rfl; have := Nat.eq_of_beq_eq_true h; omega
        unfold minVOpenRFastS7A minVWeightS7OpenK; simp only [hnr6, hr60, hr61, hr62]
        cases q.ble 3 <;> cases (r5 + r6).ble 3 <;> rfl
    · have hnr3 : Nat.ble (r5 + r6) 3 = false := by cases h : Nat.ble (r5 + r6) 3; rfl; exfalso; have := Nat.ble_eq.mp h; omega
      have hq_b : Nat.ble q 3 = true := Nat.ble_eq.mpr hq3
      unfold minVOpenRFastS7A minVWeightS7OpenK; rw [hq_b, hnr3]
      cases hr60 : Nat.beq r6 0
      · cases hr61 : Nat.beq r6 1
        · cases hr62 : Nat.beq r6 2; rfl
          have : r6 = 2 := Nat.eq_of_beq_eq_true hr62
          have : Nat.beq r5 0 = false := by cases h : Nat.beq r5 0; rfl; have := Nat.eq_of_beq_eq_true h; omega
          simp [this]
        · have : r6 = 1 := Nat.eq_of_beq_eq_true hr61
          have h50 : Nat.beq r5 0 = false := by cases h : Nat.beq r5 0; rfl; have := Nat.eq_of_beq_eq_true h; omega
          have h51 : Nat.beq r5 1 = false := by cases h : Nat.beq r5 1; rfl; have := Nat.eq_of_beq_eq_true h; omega
          simp [h50, h51]
      · have : r6 = 0 := Nat.eq_of_beq_eq_true hr60
        have h50 : Nat.beq r5 0 = false := by cases h : Nat.beq r5 0; rfl; have := Nat.eq_of_beq_eq_true h; omega
        have h51 : Nat.beq r5 1 = false := by cases h : Nat.beq r5 1; rfl; have := Nat.eq_of_beq_eq_true h; omega
        have h52 : Nat.beq r5 2 = false := by cases h : Nat.beq r5 2; rfl; have := Nat.eq_of_beq_eq_true h; omega
        have h53 : Nat.beq r5 3 = false := by cases h : Nat.beq r5 3; rfl; have := Nat.eq_of_beq_eq_true h; omega
        simp [h50, h51, h52, h53]
  · have hnq3 : Nat.ble q 3 = false := by cases h : Nat.ble q 3; rfl; exfalso; have := Nat.ble_eq.mp h; omega
    have hq0 : Nat.beq q 0 = false := by cases h : Nat.beq q 0; rfl; have := Nat.eq_of_beq_eq_true h; omega
    have hq1 : Nat.beq q 1 = false := by cases h : Nat.beq q 1; rfl; have := Nat.eq_of_beq_eq_true h; omega
    have hq2 : Nat.beq q 2 = false := by cases h : Nat.beq q 2; rfl; have := Nat.eq_of_beq_eq_true h; omega
    have hq3' : Nat.beq q 3 = false := by cases h : Nat.beq q 3; rfl; have := Nat.eq_of_beq_eq_true h; omega
    unfold minVOpenRFastS7A minVWeightS7OpenK; rw [hnq3]
    cases hr60 : Nat.beq r6 0
    · cases hr61 : Nat.beq r6 1
      · cases hr62 : Nat.beq r6 2; rfl; simp only [hq0]; cases r5.beq 0 <;> rfl
      · simp only [hq0, hq1, hq2, hq3']; cases r5.beq 0 <;> cases r5.beq 1 <;> rfl
    · simp only [hq0, hq1, hq2, hq3']
      cases hr50 : Nat.beq r5 0
      · cases hr51 : Nat.beq r5 1
        · cases hr52 : Nat.beq r5 2
          · cases hr53 : Nat.beq r5 3 <;> simp
          · simp
        · simp
      · have hr5v : r5 = 0 := Nat.eq_of_beq_eq_true hr50; have hr6v : r6 = 0 := Nat.eq_of_beq_eq_true hr60; omega

theorem squanderVertexS7ExactFastK_eq (t q r5 r6 : Nat) :
    squanderVertexS7ExactFastK t q r5 r6 = squanderVertexS7ExactK t q r5 r6 := by
  unfold squanderVertexS7ExactFastK; dsimp only
  cases hr0 : Nat.beq (Nat.add r5 r6) 0
  · simp only
    exact sqExactRFastS7A_eq t q r5 r6 (fun h => by rw [show Nat.add r5 r6 = r5 + r6 from rfl, h] at hr0; cases hr0)
  · have hz : r5 + r6 = 0 := Nat.eq_of_beq_eq_true hr0
    have h5 : r5 = 0 := by omega
    have h6 : r6 = 0 := by omega
    subst h5; subst h6; simp only [sqV0FastS7A_eq]
    rw [squanderVertexFastS7K_eq, ← squanderVertexFastK_eq]
    unfold squanderVertexS7ExactK; rfl

theorem minVertexWeightS7FastK_eq (eff t q r5 r6 hOcc : Nat) :
    minVertexWeightS7FastK eff t q r5 r6 hOcc = minVertexWeightS7K eff t q r5 r6 hOcc := by
  unfold minVertexWeightS7FastK minVertexWeightS7K; dsimp only
  cases h7 : Nat.ble (Nat.add (Nat.add (Nat.add t q) (Nat.add r5 r6)) hOcc) 7
  · have h8t : Nat.ble 8 (Nat.add (Nat.add (Nat.add t q) (Nat.add r5 r6)) hOcc) = true :=
      Nat.ble_eq.mpr (by
        have hgt : ¬ (t + q + (r5 + r6) + hOcc ≤ 7) := fun hl => by
          have := Nat.ble_eq.mpr hl; rw [show Nat.add (Nat.add (Nat.add t q) (Nat.add r5 r6)) hOcc = t + q + (r5 + r6) + hOcc from rfl] at h7; rw [this] at h7; cases h7
        change 8 ≤ t + q + (r5 + r6) + hOcc; omega)
    rw [h8t]
  · have h7le : t + q + (r5 + r6) + hOcc ≤ 7 := Nat.ble_eq.mp h7
    have h8f : Nat.ble 8 (Nat.add (Nat.add (Nat.add t q) (Nat.add r5 r6)) hOcc) = false := by
      cases hb : Nat.ble 8 (Nat.add (Nat.add (Nat.add t q) (Nat.add r5 r6)) hOcc); rfl
      exfalso; have := Nat.ble_eq.mp hb; change 8 ≤ t + q + (r5 + r6) + hOcc at this; omega
    rw [h8f]; dsimp only
    cases hr : Nat.beq (Nat.add r5 r6) 0
    · dsimp only
      have hr_ne : r5 + r6 ≠ 0 := fun h => by rw [show Nat.add r5 r6 = r5 + r6 from rfl, h] at hr; cases hr
      cases h6 : Nat.ble (Nat.add (Nat.add (Nat.add t q) (Nat.add r5 r6)) hOcc) 6
      · have h7ge : Nat.ble 7 (Nat.add (Nat.add (Nat.add t q) (Nat.add r5 r6)) hOcc) = true :=
          Nat.ble_eq.mpr (by
            have hgt : ¬ (t + q + (r5 + r6) + hOcc ≤ 6) := fun hl => by
              have hb := Nat.ble_eq.mpr hl; rw [show Nat.add (Nat.add (Nat.add t q) (Nat.add r5 r6)) hOcc = t + q + (r5 + r6) + hOcc from rfl] at h6; rw [hb] at h6; cases h6
            change 7 ≤ t + q + (r5 + r6) + hOcc; omega)
        rw [h7ge]
      · have h6le : t + q + (r5 + r6) + hOcc ≤ 6 := Nat.ble_eq.mp h6
        have h7f : Nat.ble 7 (Nat.add (Nat.add (Nat.add t q) (Nat.add r5 r6)) hOcc) = false := by
          cases hb : Nat.ble 7 (Nat.add (Nat.add (Nat.add t q) (Nat.add r5 r6)) hOcc); rfl
          exfalso; have := Nat.ble_eq.mp hb; change 7 ≤ t + q + (r5 + r6) + hOcc at this; omega
        rw [h7f]; dsimp only
        cases hh : Nat.beq hOcc 0
        · exact minVOpenRFastS7A_eq eff t q r5 r6 _ hr_ne h6le
        · have hh0 : hOcc = 0 := Nat.eq_of_beq_eq_true hh
          subst hh0; rw [show Nat.add (Nat.add (Nat.add t q) (Nat.add r5 r6)) 0 = t + q + (r5 + r6) from rfl]
          exact sqExactRFastS7A_eq t q r5 r6 hr_ne
    · dsimp only
      have hrz : r5 + r6 = 0 := Nat.eq_of_beq_eq_true hr
      have h5 : r5 = 0 := by omega
      have h6 : r6 = 0 := by omega
      subst h5; subst h6
      cases hh : Nat.beq hOcc 0
      · dsimp only
        cases hq4 : Nat.beq q 4
        · exact tqOpenFastS7A_eq q _ (fun he => by rw [he] at hq4; cases hq4)
        · cases ht0 : Nat.beq t 0; rfl
          cases hmd5 : Nat.beq (Nat.add (Nat.add (Nat.add t q) (Nat.add 0 0)) hOcc) 5; rfl
          cases he5 : Nat.ble 5 eff <;> rfl
      · exact sqV0FastS7A_eq t q

theorem checkPruneKnownPfsqS7FastK_eq (eff fsq t q r5 r6 hOcc pfsq : Nat) :
    checkPruneKnownPfsqS7FastK eff fsq t q r5 r6 hOcc pfsq = checkPruneKnownPfsqS7K eff fsq t q r5 r6 hOcc pfsq := by
  unfold checkPruneKnownPfsqS7FastK checkPruneKnownPfsqS7K
  rw [minVertexWeightS7FastK_eq]

/-- Relate the optimized S7A table to the certificate specification's state map. -/
def TblInvS7A (t : TblS7A) (m : StaticCertMap) : Prop :=
  ∀ s, tblS7AGet t s = m.get s

/-- Depth-indexed well-formedness for the four-way certificate map. -/
def Map4Wf : Nat → Map4S7A → Prop
  | 0, .leaf _ => True
  | 0, .empty => True
  | _ + 1, .empty => True
  | j + 1, .node c0 c1 c2 c3 => Map4Wf j c0 ∧ Map4Wf j c1 ∧ Map4Wf j c2 ∧ Map4Wf j c3
  | _, _ => False

private noncomputable def m4Read : Nat → Map4S7A → Nat → Option PeelState
  | 0, .leaf x, _ => some x
  | 0, _, _ => none
  | j + 1, .node c0 c1 c2 c3, y =>
    let d := Nat.land (Nat.shiftRight y (Nat.shiftLeft j 1)) 3
    m4Read j (Bool.rec (Bool.rec (Bool.rec c3 c2 (Nat.beq d 2)) c1 (Nat.beq d 1)) c0 (Nat.beq d 0)) y
  | _ + 1, _, _ => none

private theorem m4Read_empty (k y : Nat) : m4Read k .empty y = none := by
  cases k <;> rfl

private theorem m4SetAux_succ_empty (j s : Nat) (v : PeelState) :
    let d := Nat.land (Nat.shiftRight s (Nat.shiftLeft j 1)) 3
    m4SetAux (j + 1) .empty s v =
      Bool.rec (Bool.rec (Bool.rec (.node .empty .empty .empty (m4SetAux j .empty s v))
        (.node .empty .empty (m4SetAux j .empty s v) .empty) (Nat.beq d 2))
        (.node .empty (m4SetAux j .empty s v) .empty .empty) (Nat.beq d 1))
        (.node (m4SetAux j .empty s v) .empty .empty .empty) (Nat.beq d 0) := rfl

private theorem m4SetAux_succ_node (j s : Nat) (c0 c1 c2 c3 : Map4S7A) (v : PeelState) :
    let d := Nat.land (Nat.shiftRight s (Nat.shiftLeft j 1)) 3
    m4SetAux (j + 1) (.node c0 c1 c2 c3) s v =
      Bool.rec (Bool.rec (Bool.rec (.node c0 c1 c2 (m4SetAux j c3 s v))
        (.node c0 c1 (m4SetAux j c2 s v) c3) (Nat.beq d 2))
        (.node c0 (m4SetAux j c1 s v) c2 c3) (Nat.beq d 1))
        (.node (m4SetAux j c0 s v) c1 c2 c3) (Nat.beq d 0) := rfl

private theorem m4Read_m4Set_mod (k : Nat) : ∀ (m : Map4S7A) (s s' : Nat) (v : PeelState),
    Map4Wf k m →
    Map4Wf k (m4SetAux k m s v) ∧
    (m4Read k (m4SetAux k m s v) s' = if s' % 4 ^ k = s % 4 ^ k then some v else m4Read k m s') := by
  induction k with
  | zero =>
    intro m s s' v _
    exact ⟨trivial, by simp [Nat.pow_zero, Nat.mod_one, m4SetAux, m4Read]⟩
  | succ j ih =>
    intro m s s' v hwf
    have hp : 0 < 4 ^ j := Nat.pow_pos (by decide)
    have hdj : ∀ x, Nat.land (Nat.shiftRight x (Nat.shiftLeft j 1)) 3 = (x / 4 ^ j) % 4 := fun x => by
      rw [nat_shiftLeft_eq, land_3_eq_mod4, shiftRight_eq_div_shift, show 2 ^ 1 = 2 from rfl, nat_shiftLeft_eq, Nat.one_mul]
      have : 2 ^ (j * 2) = 4 ^ j := by rw [Nat.mul_comm, Nat.pow_mul]
      rw [this]; rfl
    have hmod_split : (s' % 4 ^ (j + 1) = s % 4 ^ (j + 1)) ↔
        ((s' / 4 ^ j) % 4 = (s / 4 ^ j) % 4 ∧ s' % 4 ^ j = s % 4 ^ j) := by
      have hpow : 4 ^ (j + 1) = 4 ^ j * 4 := Nat.pow_succ 4 j
      constructor
      · intro h
        have h1 : (s' % 4 ^ (j + 1)) % 4 ^ j = (s % 4 ^ (j + 1)) % 4 ^ j := congrArg (· % 4 ^ j) h
        have h2 : (s' % 4 ^ (j + 1)) / 4 ^ j = (s % 4 ^ (j + 1)) / 4 ^ j := congrArg (· / 4 ^ j) h
        rw [hpow, Nat.mod_mul_right_mod, Nat.mod_mul_right_mod] at h1
        rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self] at h2
        exact ⟨h2, h1⟩
      · rintro ⟨hd, hm⟩
        have hdecomp : ∀ x, x % (4 ^ j * 4) = 4 ^ j * ((x / 4 ^ j) % 4) + x % 4 ^ j := fun x => by
          rw [Nat.mod_mul, Nat.add_comm]
        rw [hpow, hdecomp s', hdecomp s, hd, hm]
    have hd_lt : ∀ x, (x / 4 ^ j) % 4 < 4 := fun x => Nat.mod_lt _ (by decide)
    cases m with
    | leaf _ => exact False.elim hwf
    | empty =>
      have hwfe : Map4Wf j .empty := by cases j <;> trivial
      have hih := ih .empty s s' v hwfe
      rw [m4SetAux_succ_empty]
      simp only [hdj, m4Read_empty]
      generalize hds : (s / 4 ^ j) % 4 = ds
      generalize hds' : (s' / 4 ^ j) % 4 = ds'
      have h1 : ds < 4 := hds ▸ hd_lt s
      have h2 : ds' < 4 := hds' ▸ hd_lt s'
      have hdj' : ∀ x, (x >>> (j <<< 1) &&& 3) = (x / 4 ^ j) % 4 := hdj
      have hb : Nat.beq 0 0 = true ∧ Nat.beq 1 0 = false ∧ Nat.beq 2 0 = false ∧ Nat.beq 3 0 = false ∧
          Nat.beq 1 1 = true ∧ Nat.beq 0 1 = false ∧ Nat.beq 2 1 = false ∧ Nat.beq 3 1 = false ∧
          Nat.beq 2 2 = true ∧ Nat.beq 0 2 = false ∧ Nat.beq 1 2 = false ∧ Nat.beq 3 2 = false := by decide
      refine ⟨?_, ?_⟩
      · match ds with
        | 0 | 1 | 2 | 3 => simp [Map4Wf, hwfe, hih.1]
        | n + 4 => omega
      · have heq : (s' % 4 ^ (j + 1) = s % 4 ^ (j + 1)) ↔ (ds' = ds ∧ s' % 4 ^ j = s % 4 ^ j) := by
          rw [hmod_split, hds, hds']
        simp only [heq]
        match ds, ds' with
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 => simp [m4Read, hdj', hds', hih.2, m4Read_empty, hb]
        | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => simp [m4Read, hdj', hds', m4Read_empty, hb]
        | n + 4, _ | _, n + 4 => omega
    | node c0 c1 c2 c3 =>
      rcases hwf with ⟨h0, h1, h2, h3⟩
      rw [m4SetAux_succ_node]
      simp only [hdj]
      generalize hds : (s / 4 ^ j) % 4 = ds
      generalize hds' : (s' / 4 ^ j) % 4 = ds'
      have hd1 : ds < 4 := hds ▸ hd_lt s
      have hd2 : ds' < 4 := hds' ▸ hd_lt s'
      have hdj' : ∀ x, (x >>> (j <<< 1) &&& 3) = (x / 4 ^ j) % 4 := hdj
      have hb : Nat.beq 0 0 = true ∧ Nat.beq 1 0 = false ∧ Nat.beq 2 0 = false ∧ Nat.beq 3 0 = false ∧
          Nat.beq 1 1 = true ∧ Nat.beq 0 1 = false ∧ Nat.beq 2 1 = false ∧ Nat.beq 3 1 = false ∧
          Nat.beq 2 2 = true ∧ Nat.beq 0 2 = false ∧ Nat.beq 1 2 = false ∧ Nat.beq 3 2 = false := by decide
      refine ⟨?_, ?_⟩
      · match ds with
        | 0 => have hi := ih c0 s s' v h0; simp [Map4Wf, hi.1, h1, h2, h3]
        | 1 => have hi := ih c1 s s' v h1; simp [Map4Wf, h0, hi.1, h2, h3]
        | 2 => have hi := ih c2 s s' v h2; simp [Map4Wf, h0, h1, hi.1, h3]
        | 3 => have hi := ih c3 s s' v h3; simp [Map4Wf, h0, h1, h2, hi.1]
        | n + 4 => omega
      · have heq : (s' % 4 ^ (j + 1) = s % 4 ^ (j + 1)) ↔ (ds' = ds ∧ s' % 4 ^ j = s % 4 ^ j) := by
          rw [hmod_split, hds, hds']
        simp only [heq]
        match ds, ds' with
        | 0, 0 => have hi := ih c0 s s' v h0; simp [m4Read, hdj', hds', hb, hi.2]
        | 1, 1 => have hi := ih c1 s s' v h1; simp [m4Read, hdj', hds', hb, hi.2]
        | 2, 2 => have hi := ih c2 s s' v h2; simp [m4Read, hdj', hds', hb, hi.2]
        | 3, 3 => have hi := ih c3 s s' v h3; simp [m4Read, hdj', hds', hb, hi.2]
        | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => simp [m4Read, hdj', hds', hb]
        | n + 4, _ | _, n + 4 => omega

private theorem m4Read_succ (j : Nat) (x : Map4S7A) (s : Nat) :
    m4Read (j + 1) x s = m4Read j (m4Step x (Nat.land (Nat.shiftRight s (Nat.shiftLeft j 1)) 3)) s := by
  cases x <;> simp [m4Read, m4Step, m4Read_empty]

private theorem m4Get_eq_m4Read_wf (m : Map4S7A) (s : Nat) (hs : s < 256) :
    m4Get m s = m4Read 4 m s := by
  have htop : Nat.shiftRight s 6 = Nat.land (Nat.shiftRight s (Nat.shiftLeft 3 1)) 3 := by
    rw [show Nat.shiftLeft 3 1 = 6 from rfl, shiftRight_eq_div_shift s 6, land_3_eq_mod4]
    exact (Nat.mod_eq_of_lt (show s / Nat.shiftLeft 1 6 < 4 by rw [show Nat.shiftLeft 1 6 = 64 from rfl]; omega)).symm
  have hs0 : Nat.land s 3 = Nat.land (Nat.shiftRight s (Nat.shiftLeft 0 1)) 3 := by
    rw [show Nat.shiftLeft 0 1 = 0 from rfl]
    exact congrArg (fun x => Nat.land x 3) (@Nat.shiftRight_zero s).symm
  have hs1 : Nat.land (Nat.shiftRight s 2) 3 = Nat.land (Nat.shiftRight s (Nat.shiftLeft 1 1)) 3 := rfl
  have hs2 : Nat.land (Nat.shiftRight s 4) 3 = Nat.land (Nat.shiftRight s (Nat.shiftLeft 2 1)) 3 := rfl
  rw [m4Read_succ 3, m4Read_succ 2, m4Read_succ 1, m4Read_succ 0]
  unfold m4Get
  rw [htop, hs2, hs1, hs0]
  cases m4Step (m4Step (m4Step (m4Step m (Nat.land (Nat.shiftRight s (Nat.shiftLeft 3 1)) 3))
    (Nat.land (Nat.shiftRight s (Nat.shiftLeft 2 1)) 3))
    (Nat.land (Nat.shiftRight s (Nat.shiftLeft 1 1)) 3))
    (Nat.land (Nat.shiftRight s (Nat.shiftLeft 0 1)) 3) <;> rfl

theorem getAux_setAux_mem (fuel : Nat) : ∀ (m : StaticCertMap) (k k' : Nat) (P Q : PeelState),
    StaticCertMap.getAux fuel (StaticCertMap.setAux fuel m k P) k' = some Q →
    Q = P ∨ StaticCertMap.getAux fuel m k' = some Q := by
  induction fuel with
  | zero => intro m _ _ _ _ h; exact Or.inr h
  | succ f ih =>
    intro m k k' P Q h
    cases m with
    | empty =>
      unfold StaticCertMap.setAux at h
      cases hk : Nat.beq k 0
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
        cases hm : Nat.beq (Nat.mod k 2) 1
        · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
          unfold StaticCertMap.getAux at h
          cases hk' : Nat.beq k' 0
          · simp only [hk', Bool.false_eq_true, ↓reduceIte] at h
            cases hm' : Nat.beq (Nat.mod k' 2) 1
            · simp only [hm', Bool.false_eq_true, ↓reduceIte] at h
              rcases ih .empty (Nat.div (k - 1) 2) (Nat.div (k' - 1) 2) P Q h with rfl | hc
              · exact Or.inl rfl
              · cases f <;> cases hc
            · simp only [hm', ↓reduceIte] at h; cases f <;> cases h
          · simp only [hk', ↓reduceIte] at h; cases h
        · simp only [hm, ↓reduceIte] at h
          unfold StaticCertMap.getAux at h
          cases hk' : Nat.beq k' 0
          · simp only [hk', Bool.false_eq_true, ↓reduceIte] at h
            cases hm' : Nat.beq (Nat.mod k' 2) 1
            · simp only [hm', Bool.false_eq_true, ↓reduceIte] at h; cases f <;> cases h
            · simp only [hm', ↓reduceIte] at h
              rcases ih .empty (Nat.div (k - 1) 2) (Nat.div (k' - 1) 2) P Q h with rfl | hc
              · exact Or.inl rfl
              · cases f <;> cases hc
          · simp only [hk', ↓reduceIte] at h; cases h
      · simp only [hk, ↓reduceIte] at h; unfold StaticCertMap.getAux at h
        cases hk' : Nat.beq k' 0
        · simp only [hk', Bool.false_eq_true, ↓reduceIte] at h
          split at h <;> (cases f <;> cases h)
        · simp only [hk', ↓reduceIte] at h; injection h with hq; exact Or.inl hq.symm
    | node v l r =>
      unfold StaticCertMap.setAux at h
      cases hk : Nat.beq k 0
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
        cases hm : Nat.beq (Nat.mod k 2) 1
        · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
          unfold StaticCertMap.getAux at h ⊢
          cases hk' : Nat.beq k' 0
          · simp only [hk', Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hm' : Nat.beq (Nat.mod k' 2) 1
            · simp only [hm', Bool.false_eq_true, ↓reduceIte] at h ⊢
              exact ih r (Nat.div (k - 1) 2) (Nat.div (k' - 1) 2) P Q h
            · simp only [hm', ↓reduceIte] at h ⊢; exact Or.inr h
          · simp only [hk', ↓reduceIte] at h ⊢; exact Or.inr h
        · simp only [hm, ↓reduceIte] at h
          unfold StaticCertMap.getAux at h ⊢
          cases hk' : Nat.beq k' 0
          · simp only [hk', Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hm' : Nat.beq (Nat.mod k' 2) 1
            · simp only [hm', Bool.false_eq_true, ↓reduceIte] at h ⊢; exact Or.inr h
            · simp only [hm', ↓reduceIte] at h ⊢
              exact ih l (Nat.div (k - 1) 2) (Nat.div (k' - 1) 2) P Q h
          · simp only [hk', ↓reduceIte] at h ⊢; exact Or.inr h
      · simp only [hk, ↓reduceIte] at h; unfold StaticCertMap.getAux at h ⊢
        cases hk' : Nat.beq k' 0
        · simp only [hk', Bool.false_eq_true, ↓reduceIte] at h ⊢; exact Or.inr h
        · simp only [hk', ↓reduceIte] at h ⊢; injection h with hq; exact Or.inl hq.symm

theorem tblS7ASet_wf {t : TblS7A} (hwf : Map4Wf 4 t.low) (slot : Nat) (P : PeelState) :
    Map4Wf 4 (tblS7ASet t slot P).low := by
  unfold tblS7ASet
  cases Nat.beq slot 0
  · cases Nat.ble slot 255
    · exact hwf
    · exact (m4Read_m4Set_mod 4 t.low slot slot P hwf).1
  · exact hwf

theorem tblS7AGet_tblS7ASet_mem {t : TblS7A} (hwf : Map4Wf 4 t.low) (slot s : Nat) (P Q : PeelState)
    (h : tblS7AGet (tblS7ASet t slot P) s = some Q) :
    Q = P ∨ tblS7AGet t s = some Q := by
  unfold tblS7ASet tblS7AGet at h; unfold tblS7AGet
  rw [mapGetAuxK_eq, mapSetAuxK_eq] at h; rw [mapGetAuxK_eq]
  cases hslot0 : Nat.beq slot 0
  · cases hslot255 : Nat.ble slot 255
    · simp only [hslot0, hslot255] at h
      cases hs0 : Nat.beq s 0
      · simp only [hs0] at h ⊢
        cases hs255 : Nat.ble s 255
        · simp only [hs255] at h ⊢
          exact getAux_setAux_mem 20 t.high slot s P Q h
        · simp only [hs255] at h ⊢; exact Or.inr h
      · simp only [hs0] at h ⊢; exact Or.inr h
    · simp only [hslot0, hslot255] at h
      cases hs0 : Nat.beq s 0
      · simp only [hs0] at h ⊢
        cases hs255 : Nat.ble s 255
        · simp only [hs255] at h ⊢; exact Or.inr h
        · simp only [hs255] at h ⊢
          have hsl : s < 256 := Nat.lt_of_le_of_lt (Nat.ble_eq.mp hs255) (by decide)
          rw [m4Get_eq_m4Read_wf _ s hsl, (m4Read_m4Set_mod 4 t.low slot s P hwf).2] at h
          rw [m4Get_eq_m4Read_wf _ s hsl]
          split at h
          · injection h with hq; exact Or.inl hq.symm
          · exact Or.inr h
      · simp only [hs0] at h ⊢; exact Or.inr h
  · simp only [hslot0] at h
    cases hs0 : Nat.beq s 0
    · simp only [hs0] at h ⊢; exact Or.inr h
    · simp only [hs0] at h; injection h with hq; exact Or.inl hq.symm

theorem tblS7AOfList_mem (es : List (Nat × PeelState)) :
    Map4Wf 4 (tblS7AOfList es).low ∧
    ∀ s Q, tblS7AGet (tblS7AOfList es) s = some Q → ∃ e ∈ es, e.2 = Q := by
  induction es with
  | nil =>
    refine ⟨trivial, fun s Q h => ?_⟩
    change tblS7AGet ⟨none, .empty, .empty⟩ s = some Q at h
    unfold tblS7AGet at h
    cases hs0 : Nat.beq s 0
    · simp only [hs0] at h
      cases hs255 : Nat.ble s 255
      · simp only [hs255] at h; rw [mapGetAuxK_eq] at h; cases h
      · simp only [hs255] at h; cases h
    · simp only [hs0] at h; cases h
  | cons e rest ih =>
    unfold tblS7AOfList
    refine ⟨tblS7ASet_wf ih.1 e.1 e.2, fun s Q h => ?_⟩
    rcases tblS7AGet_tblS7ASet_mem ih.1 e.1 s e.2 Q h with rfl | h'
    · exact ⟨e, List.mem_cons_self, rfl⟩
    · obtain ⟨e', he', hq⟩ := ih.2 s Q h'
      exact ⟨e', List.mem_cons_of_mem _ he', hq⟩


private theorem placedFaceSq_bit_eq (vc v : Nat) :
    let x := Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535
    Nat.add (Nat.add (Nat.mul 2058 (Nat.land (Nat.shiftRight x 4) 15))
      (Nat.mul 4819 (Nat.land (Nat.shiftRight x 8) 15)))
      (Nat.mul 7120 (Nat.shiftRight x 12)) = placedFaceSq (getVCGmp vc v) := by
  have hvc := getVCGmp_bit_eq vc v; dsimp only at hvc; rw [← hvc]; rfl

theorem prunePairVS7AFast_imp {maxFace : Nat} {P : PeelState} {nf fsq vc adj fmask u v : Nat}
    (hinv : StateInv P nf fsq vc adj fmask)
    (h : prunePairVS7AFast maxFace P fsq vc fmask u v = true) :
    prunePairVS7 maxFace P u v = true := by
  unfold prunePairVS7AFast at h; unfold prunePairVS7
  by_cases hu : Nat.ble P.nv u = true
  · simp only [hu] at h; cases h
  by_cases hv : Nat.ble P.nv v = true
  · simp only [Bool.eq_false_iff.mpr hu, hv] at h; cases h
  by_cases huv : Nat.beq u v = true
  · simp only [Bool.eq_false_iff.mpr hu, Bool.eq_false_iff.mpr hv, huv] at h; cases h
  have hub := Bool.eq_false_iff.mpr hu; have hvb := Bool.eq_false_iff.mpr hv; have huvb := Bool.eq_false_iff.mpr huv
  simp only [hub, hvb, huvb, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have hu16 : u < 16 := Nat.lt_trans (Nat.lt_of_not_le fun hl => hu (Nat.ble_eq.mpr hl)) hinv.1
  have hv16 : v < 16 := Nat.lt_trans (Nat.lt_of_not_le fun hl => hv (Nat.ble_eq.mpr hl)) hinv.1
  by_cases hfm : fmaskDisjointS7A fmask u v = true
  · simp only [hfm] at h
    have hnb : noListContainsBoth u v P.finals = true := by rw [← hinv.2.2.2.2.2.2.2.2.2.2 u v hu16 hv16]; exact hfm
    have hnb_f : ∀ f ∈ P.finals, ¬(u ∈ f ∧ v ∈ f) := by
      have hmem_nc : ∀ x l, natContains x l = true ↔ x ∈ l := fun x l => by
        induction l with | nil => simp [natContains] | cons y _ ih =>
          unfold natContains; cases hb : Nat.beq x y
          · simp [ih]; exact fun h => by subst h; simp at hb
          · simp [Nat.eq_of_beq_eq_true hb]
      have hgo : ∀ fs, noListContainsBoth u v fs = true → ∀ f ∈ fs, ¬(u ∈ f ∧ v ∈ f) := fun fs => by
        induction fs with | nil => intro _ _ hf; cases hf | cons f _ ihf =>
          intro hnl g hg; unfold noListContainsBoth at hnl
          rcases List.mem_cons.mp hg with rfl | hg'
          · rintro ⟨hu', hv'⟩; rw [(hmem_nc u g).mpr hu', (hmem_nc v g).mpr hv'] at hnl; cases hnl
          · cases hc : natContains u f && natContains v f
            · rw [hc] at hnl; exact ihf hnl g hg'
            · rw [hc] at hnl; cases hnl
      exact hgo P.finals hnb
    rw [pairVScanHolesK_eq] at h
    cases hph : pairVScanHoles u v P.holes 0 0
    · rw [hph] at h; cases h
    · rw [hph] at h; dsimp only at h; rw [pairVScanFinals_eq_of_noBoth u v P.finals hinv.2.2.2.1 hnb_f]; dsimp only
      have hfsq_a : fsq = faceSqSumAux P.finals 0 := hinv.2.2.2.2.1
      have hvcU := getVCGmp_bit_eq vc u; dsimp only at hvcU
      have hvcV := getVCGmp_bit_eq vc v; dsimp only at hvcV
      have hplU := placedFaceSq_bit_eq vc u; dsimp only at hplU
      have hplV := placedFaceSq_bit_eq vc v; dsimp only at hplV
      rw [hfsq_a, effSplitMaxFaceS7K_eq, minVertexWeightS7FastK_eq, minVertexWeightS7FastK_eq, minVertexWeightS7K_eq, minVertexWeightS7K_eq, shiftLeft_4_eq_mul16, shiftLeft_4_eq_mul16, hvcU, hvcV, hplU, hplV, hinv.2.2.2.2.2.2.2.1 u, hinv.2.2.2.2.2.2.2.1 v] at h
      exact h
  · simp only [Bool.eq_false_iff.mpr hfm] at h; cases h

private theorem farkasPassS7A_eq (effMaxF : Nat) (P : PeelState) (vc : Nat) (hnv16 : P.nv < 16)
    (ds : List (Nat × Nat × Nat)) (rhs0 y3 y4 yA y0 y0Sum : Nat)
    (st6 : Nat × Nat × Nat × Nat × Nat × Nat)
    (h : farkasPassS7A effMaxF P vc ds rhs0 y3 y4 yA y0 y0Sum = some st6) :
    sumDualRhsGmpS7 effMaxF P vc ds rhs0 = some st6.1 ∧
    buildDualGmpS7 ds y3 y4 yA = (st6.2.1, st6.2.2.1, st6.2.2.2.1) ∧
    y0BuildSpec ds y0 = st6.2.2.2.2.1 ∧ y0Sum + y0SumSpec ds = st6.2.2.2.2.2 ∧
    (∀ d ∈ ds, d.1 = 0 → d.2.1 < 16) := by
  induction ds generalizing rhs0 y3 y4 yA y0 y0Sum with
  | nil => cases h; exact ⟨rfl, rfl, rfl, by simp [y0SumSpec], fun _ hm => by cases hm⟩
  | cons d rest ih =>
    rcases d with ⟨kind, v, y⟩
    have hfp_step : farkasPassS7A effMaxF P vc ((kind, v, y) :: rest) rhs0 y3 y4 yA y0 y0Sum =
        Bool.rec (let x := Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535
          let t := Nat.land x 15; let q := Nat.land (Nat.shiftRight x 4) 15
          let r5 := Nat.land (Nat.shiftRight x 8) 15; let r6 := Nat.shiftRight x 12
          let h := vCountHolesAuxK v P.holes 0; let dy := Nat.shiftLeft y (Nat.mul 16 v)
          Bool.rec (Bool.rec none (Bool.rec (Bool.rec none
            (farkasPassS7A effMaxF P vc rest (Nat.add rhs0 (Nat.mul y (tqExcessS7K t q r5 r6))) (Nat.add y3 dy) (Nat.add y4 dy) yA y0 y0Sum) (Nat.beq kind 2))
            (farkasPassS7A effMaxF P vc rest (Nat.add rhs0 (Nat.mul y (triExcessS7K t q r5 r6))) (Nat.add y3 dy) y4 yA y0 y0Sum) (Nat.beq kind 1)) (Nat.beq h 0))
            (farkasPassS7A effMaxF P vc rest (Nat.add rhs0 (Nat.mul y (minVertexWeightS7FastK effMaxF t q r5 r6 h))) (Nat.add y3 dy) (Nat.add y4 dy) (Nat.add yA dy) (Nat.add y0 dy) (Nat.add y0Sum y)) (Nat.beq kind 0))
          none (Nat.ble P.nv v) := by
      unfold farkasPassS7A; dsimp only; rw [shiftLeft_4_eq_mul16 v]
    rw [hfp_step] at h; dsimp only at h
    unfold sumDualRhsGmpS7 buildDualGmpS7 y0BuildSpec y0SumSpec
    by_cases hnv : Nat.ble P.nv v = true; simp only [hnv] at h; cases h
    simp only [Bool.eq_false_iff.mpr hnv, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hv16 : v < 16 := Nat.lt_trans (Nat.lt_of_not_le fun hl => hnv (Nat.ble_eq.mpr hl)) hnv16
    rw [vCountHolesAuxK_eq, minVertexWeightS7FastK_eq, minVertexWeightS7K_eq, triExcessS7K_eq, tqExcessS7K_eq] at h
    have hvc := getVCGmp_bit_eq vc v
    have hdy : Nat.shiftLeft y (Nat.mul 16 v) = y * pow16v v := by rw [pow16v_eq_shift, nat_shiftLeft_eq, nat_shiftLeft_eq, Nat.one_mul]
    by_cases hk0 : Nat.beq kind 0 = true
    · simp only [hk0, ↓reduceIte] at h ⊢; rcases ih _ _ _ _ _ _ h with ⟨hr, hb, hy0, hys, hd16⟩
      refine ⟨by rw [← hvc]; exact hr, by rw [← hdy]; exact hb, by rw [← hdy]; exact hy0, by change y0Sum + y + y0SumSpec rest = _ at hys; omega, fun d' hm hk' => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm'; exact hv16; exact hd16 d' hm' hk'
    · have hk0b := Bool.eq_false_iff.mpr hk0; simp only [hk0b, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hh0 : Nat.beq (vCountHolesAux v P.holes 0) 0 = true
      · have hh0c : Nat.beq (vCountHoles P v) 0 = true := hh0
        simp only [hh0] at h; simp only [hh0c, ↓reduceIte]
        have hk0b := Bool.eq_false_iff.mpr hk0
        have hnot0 : (kind = 1 ∨ kind = 2) → (∀ d'' ∈ rest, d''.1 = 0 → d''.2.1 < 16) → ∀ d' ∈ (kind, v, y) :: rest, d'.1 = 0 → d'.2.1 < 16 := by
          intro _ hd16 d' hm hk'; rcases List.mem_cons.mp hm with rfl | hm'; (exfalso; dsimp only at hk'; rw [hk'] at hk0b; cases hk0b); exact hd16 d' hm' hk'
        by_cases hk1 : Nat.beq kind 1 = true
        · simp only [hk1, ↓reduceIte] at h ⊢; rcases ih _ _ _ _ _ _ h with ⟨hr, hb, hy0, hys, hd16⟩
          exact ⟨by rw [← hvc]; exact hr, by rw [← hdy]; exact hb, hy0, hys, hnot0 (Or.inl (Nat.eq_of_beq_eq_true hk1)) hd16⟩
        · simp only [Bool.eq_false_iff.mpr hk1, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hk2 : Nat.beq kind 2 = true
          · simp only [hk2, ↓reduceIte] at h ⊢; rcases ih _ _ _ _ _ _ h with ⟨hr, hb, hy0, hys, hd16⟩
            exact ⟨by rw [← hvc]; exact hr, by rw [← hdy]; exact hb, hy0, hys, hnot0 (Or.inr (Nat.eq_of_beq_eq_true hk2)) hd16⟩
          · simp only [Bool.eq_false_iff.mpr hk2] at h; cases h
      · simp only [Bool.eq_false_iff.mpr hh0] at h; cases h

theorem checkHolesDualY0S7A_imp (D : Nat) (ds : List (Nat × Nat × Nat)) (hs : List (List Nat))
    (h16 : ∀ d ∈ ds, d.1 = 0 → d.2.1 < 16) (hys : y0SumSpec ds < 65536)
    (h : checkHolesDualY0S7A D (y0BuildSpec ds 0) hs = true) :
    checkHolesDualS7 D ds hs = true := by
  have hget : ∀ v, getDual16K (y0BuildSpec ds 0) v = laneY0Spec v ds := fun v => by
    rw [getDual16K_eq]
    have haux := getDual16_y0BuildSpec_aux ds 0 0 h16 (by decide)
      (fun _ => by unfold getDual16; change (0 / _) % 65536 ≤ 0; rw [Nat.zero_div, Nat.zero_mod]; exact Nat.zero_le 0) ((Nat.zero_add _).symm ▸ hys) v
    change getDual16 (y0BuildSpec ds 0) v = getDual16 0 v + laneY0Spec v ds at haux
    have h0 : getDual16 0 v = 0 := by unfold getDual16; change (0 / _) % 65536 = 0; rw [Nat.zero_div, Nat.zero_mod]
    rw [h0, Nat.zero_add] at haux; exact haux
  have hsum : ∀ l acc, holeSumY0S7A (y0BuildSpec ds 0) l acc = acc + (l.map (fun v => laneY0Spec v ds)).sum := fun l => by
    induction l with | nil => intro acc; simp [holeSumY0S7A] | cons x xs ih =>
      intro acc; unfold holeSumY0S7A; dsimp only; rw [hget x]
      change holeSumY0S7A (y0BuildSpec ds 0) xs (acc + laneY0Spec x ds) = _
      rw [ih (acc + laneY0Spec x ds)]; simp [List.map_cons, List.sum_cons, Nat.add_assoc]
  induction hs with
  | nil => rfl
  | cons hole rest ih =>
    unfold checkHolesDualY0S7A at h; dsimp only at h; unfold checkHolesDualS7; dsimp only
    have hcs : List.rec (holeSumY0S7A (y0BuildSpec ds 0) hole 0) (fun a r1 _ => List.rec (holeSumY0S7A (y0BuildSpec ds 0) hole 0) (fun b r2 _ =>
        List.rec (holeSumY0S7A (y0BuildSpec ds 0) hole 0) (fun c r3 _ =>
        List.rec (Nat.add (Nat.add (getDual16K (y0BuildSpec ds 0) a) (getDual16K (y0BuildSpec ds 0) b)) (getDual16K (y0BuildSpec ds 0) c)) (fun d r4 _ =>
        List.rec (Nat.add (Nat.add (getDual16K (y0BuildSpec ds 0) a) (getDual16K (y0BuildSpec ds 0) b)) (Nat.add (getDual16K (y0BuildSpec ds 0) c) (getDual16K (y0BuildSpec ds 0) d))) (fun e r5 _ =>
        List.rec (Nat.add (Nat.add (Nat.add (getDual16K (y0BuildSpec ds 0) a) (getDual16K (y0BuildSpec ds 0) b)) (Nat.add (getDual16K (y0BuildSpec ds 0) c) (getDual16K (y0BuildSpec ds 0) d))) (getDual16K (y0BuildSpec ds 0) e))
          (fun _ _ _ => holeSumY0S7A (y0BuildSpec ds 0) hole 0) r5) r4) r3) r2) r1) hole = (hole.map (fun v => laneY0Spec v ds)).sum := by
      rcases hole with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩ <;> simp [hsum, hget, Nat.add_assoc]
    rw [hcs] at h
    cases hle : Nat.ble (hole.map (fun v => laneY0Spec v ds)).sum D
    · rw [hle] at h; cases h
    · rw [hle] at h; dsimp only at h
      have hle_d := Nat.le_trans (dualSumOnHoleS7_le_laneY0 hole ds) (Nat.ble_eq.mp hle)
      have hblt : Nat.blt D (dualSumOnHoleS7 hole ds 0) = false := by
        cases hb : Nat.blt D (dualSumOnHoleS7 hole ds 0); rfl; exfalso; exact Nat.not_lt.mpr hle_d (Nat.blt_eq.mp hb)
      rw [hblt]; exact ih h

theorem pruneFarkasGmpS7AFast_imp {maxFace : Nat} {P : PeelState} {nf fsq vc adj fmask D : Nat}
    {duals : List (Nat × Nat × Nat)} (hinv : StateInv P nf fsq vc adj fmask)
    (h : pruneFarkasGmpS7AFast maxFace P fsq vc D duals = true) :
    pruneFarkasGmpS7 maxFace P D duals = true := by
  unfold pruneFarkasGmpS7AFast at h; unfold pruneFarkasGmpS7
  by_cases hD : Nat.beq D 0 = true; simp only [hD] at h; cases h
  simp only [Bool.eq_false_iff.mpr hD, Bool.false_eq_true, ↓reduceIte] at h ⊢
  rw [hinv.2.2.2.2.1] at h
  have hsq : faceSqSum P.finals = (scanFinalsGmp P.finals 0 0).1 := (faceSqSum_eq_scanFinalsGmp P.finals 0 0).symm
  rw [hsq, hinv.2.2.2.2.2.2.1, effSplitMaxFaceS7K_eq] at h
  cases hfp : farkasPassS7A (effSplitMaxFaceS7 maxFace (scanFinalsGmp P.finals 0 0).1) P (scanFinalsGmp P.finals 0 0).2 duals 0 0 0 0 0 0
  · rw [hfp] at h; cases h
  · rw [hfp] at h; dsimp only at h; rename_i val
    rcases farkasPassS7A_eq _ P _ hinv.1 duals 0 0 0 0 0 0 _ hfp with ⟨hr, hb, hy0, hys, hd16⟩
    rw [hr, hb]; dsimp only; rw [checkFinalsDualGmpS7K_eq] at h
    cases hcf : checkFinalsDualGmpS7 D val.2.1 val.2.2.1 val.2.2.2.1 P.finals val.1
    · rw [hcf] at h; cases h
    · rw [hcf] at h; dsimp only at h ⊢
      have hb_and : ∀ b c : Bool, Bool.rec false c b = true → b = true ∧ c = true := fun b c hb => by cases b <;> cases c <;> simp_all
      by_cases hbig : Nat.ble 65536 val.2.2.2.2.2 = true
      · simp only [hbig] at h; rcases hb_and _ _ h with ⟨hh, hble⟩; rw [checkHolesDualS7K_eq] at hh; rw [hh]; exact hble
      · simp only [Bool.eq_false_iff.mpr hbig] at h; rcases hb_and _ _ h with ⟨hh, hble⟩
        have hlt : y0SumSpec duals < 65536 := by have := Nat.lt_of_not_le fun hl => hbig (Nat.ble_eq.mpr hl); omega
        rw [← hy0] at hh; rw [checkHolesDualY0S7A_imp D duals P.holes hd16 hlt hh]; exact hble

private theorem dropFast_len_s7a (n : Nat) (l : List Nat) : (dropFast n l).length = l.length - n := by
  induction n generalizing l with | zero => simp [dropFast] | succ n ih => cases l with | nil => simp [dropFast] | cons _ xs => simpa [dropFast] using ih xs

private theorem natGet_dropFast_s7a (n i : Nat) (l : List Nat) : natGet (dropFast n l) i = natGet l (n + i) := by
  induction n generalizing l with
  | zero => exact congrArg (natGet l) (Nat.zero_add i).symm
  | succ n ih => cases l with | nil => simp [dropFast, natGet] | cons _ xs =>
    rw [show n + 1 + i = (n + i) + 1 by omega]; exact ih xs

private theorem getCInfo_buildCInfoList_s7a (nv vc hRestGmp vclExc adjVcl : Nat) (vclOk : Bool)
    (l : List Nat) (i : Nat) (hi : i < l.length) :
    getCInfo (buildCInfoList nv vc hRestGmp vclExc adjVcl vclOk l) i =
      let v := natGet l i
      if Nat.blt v nv then ⟨true, getVCGmp vc v, permBitsGet hRestGmp v, if vclOk && adjBitZero adjVcl v then vclExc else 0⟩
      else ⟨false, ⟨0, 0, 0, 0⟩, 0, 0⟩ := by
  induction l generalizing i with | nil => cases hi | cons x xs ih => cases i with | zero => rfl | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

theorem revAccK_cons_s7a (x : Nat × Nat) (xs acc : List (Nat × Nat)) :
    revAccK (x :: xs) acc = revAccK xs [] ++ (x :: acc) := by
  rw [revAccK_eq, revAccK_eq]; change revAcc xs (x :: acc) = revAcc xs [] ++ (x :: acc)
  have h : ∀ l a b : List (Nat × Nat), revAcc l (a ++ b) = revAcc l a ++ b := fun l => by
    induction l with | nil => intro _ _; rfl | cons y ys ih => intro a b; exact ih (y :: a) b
  simpa using h xs [] (x :: acc)

private theorem specInfo_fst_acc (cs : List (Nat × Nat)) (p a1 a2 : Nat) :
    (specInfo cs p a1).1 = (specInfo cs p a2).1 := by
  induction cs generalizing p a1 a2 with | nil => rfl | cons cp tl ih => exact ih cp.1 _ _

theorem specInfo_append_fst (cs1 cs2 : List (Nat × Nat)) (prev acc : Nat) :
    (specInfo (cs1 ++ cs2) prev acc).1 = (specInfo cs2 (specInfo cs1 prev 0).1 0).1 := by
  induction cs1 generalizing prev acc with
  | nil => exact specInfo_fst_acc cs2 prev acc 0
  | cons cp tl ih =>
    have h := ih cp.1 (acc + cp.2 + 1)
    rw [show (specInfo (cp :: tl) prev 0).1 = (specInfo tl cp.1 (0 + cp.2 + 1)).1 from rfl, specInfo_fst_acc tl cp.1 (0 + cp.2 + 1) 0]
    exact h

theorem specInfo_append_snd (cs1 cs2 : List (Nat × Nat)) (prev acc : Nat) :
    (specInfo (cs1 ++ cs2) prev acc).2 =
      (specInfo cs1 prev acc).2 + (specInfo cs2 (specInfo cs1 prev 0).1 0).2 := by
  have hshift : ∀ (cs : List (Nat × Nat)) p a b, (specInfo cs p (a + b)).2 = a + (specInfo cs p b).2 := fun cs => by
    induction cs with | nil => intro _ _ _; rfl | cons cp tl ih =>
      intro p a b; unfold specInfo; rw [show a + b + cp.2 + 1 = a + (b + cp.2 + 1) by omega]; exact ih cp.1 a _
  induction cs1 generalizing prev acc with
  | nil => change (specInfo cs2 prev acc).2 = acc + (specInfo cs2 prev 0).2; simpa using hshift cs2 prev acc 0
  | cons cp tl ih =>
    change (specInfo (tl ++ cs2) cp.1 (acc + cp.2 + 1)).2 =
      (specInfo tl cp.1 (acc + cp.2 + 1)).2 + (specInfo cs2 (specInfo tl cp.1 (0 + cp.2 + 1)).1 0).2
    rw [ih cp.1 (acc + cp.2 + 1), specInfo_fst_acc tl cp.1 (0 + cp.2 + 1) 0]

private theorem checkContactsKilledS7A_append (cInfos : List CVertInfo) (cs1 : List (Nat × Nat))
    (ci p nextCi : Nat) (nextPZero : Bool) (k fsqk effk prevCi : Nat) :
    checkContactsKilledS7A cInfos nextCi (if nextPZero then 0 else 1) k fsqk effk prevCi (cs1 ++ [(ci, p)]) =
      (checkContactsKilledS7A cInfos ci (if Nat.beq p 0 then 0 else 1) k fsqk effk prevCi cs1 ||
       checkContactsKilledS7A cInfos nextCi (if nextPZero then 0 else 1) k fsqk effk (specInfo cs1 prevCi 0).1 [(ci, p)]) := by
  induction cs1 generalizing prevCi with
  | nil => rfl
  | cons cp tl ih =>
    rcases cp with ⟨a, pa⟩
    have hsf : (specInfo ((a, pa) :: tl) prevCi 0).1 = (specInfo tl a 0).1 := specInfo_fst_acc tl a (0 + pa + 1) 0
    have hro : (if (!(Nat.beq (if Nat.beq p 0 then 0 else 1) 0 && Nat.beq ci (a + 1))) = true then 1 else 0) =
        (if (!(Nat.beq p 0 && Nat.beq ci (a + 1))) = true then 1 else 0) := by cases Nat.beq p 0 <;> rfl
    cases tl with
    | nil =>
      rw [List.cons_append, List.nil_append]
      conv => lhs; unfold checkContactsKilledS7A
      conv => rhs; arg 1; unfold checkContactsKilledS7A
      dsimp only [specInfo]; rw [hro]
      cases (getCInfo cInfos (a - 2)).ok
      · have hnil : checkContactsKilledS7A cInfos ci (if Nat.beq p 0 then 0 else 1) k fsqk effk a [] = false := rfl
        rw [hnil]; rfl
      · have hnil : checkContactsKilledS7A cInfos ci (if Nat.beq p 0 then 0 else 1) k fsqk effk a [] = false := rfl
        rw [hnil]
        cases checkPruneKnownS7 effk (fsqk + (getCInfo cInfos (a - 2)).boost) (addFaceToVCount k (getCInfo cInfos (a - 2)).cnt)
          ((getCInfo cInfos (a - 2)).hRest + (if (!(Nat.beq 0 0 && Nat.beq a (prevCi + 1))) = true then 1 else 0) +
            if (!(Nat.beq p 0 && Nat.beq ci (a + 1))) = true then 1 else 0) <;> simp
    | cons b bs =>
      rw [List.cons_append]
      conv => lhs; unfold checkContactsKilledS7A
      conv => rhs; arg 1; unfold checkContactsKilledS7A
      dsimp only; rw [ih a, hsf]
      cases (getCInfo cInfos (a - 2)).ok
      · rfl
      · cases checkPruneKnownS7 effk (fsqk + (getCInfo cInfos (a - 2)).boost) (addFaceToVCount k (getCInfo cInfos (a - 2)).cnt)
          ((getCInfo cInfos (a - 2)).hRest + (if (!(Nat.beq 0 0 && Nat.beq a (prevCi + 1))) = true then 1 else 0) +
            if (!(Nat.beq b.2 0 && Nat.beq b.1 (a + 1))) = true then 1 else 0) <;> simp [Bool.or_assoc]

theorem placed_add_q (q r5 r6 : Nat) :
    Nat.add (Nat.add (Nat.add (Nat.mul 2058 q) (Nat.mul 4819 r5)) (Nat.mul 7120 r6)) 2058 =
    Nat.add (Nat.add (Nat.mul 2058 (q + 1)) (Nat.mul 4819 r5)) (Nat.mul 7120 r6) := by
  rw [nat_add_eq, nat_add_eq, nat_add_eq, nat_add_eq, nat_add_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq]; omega

theorem placed_add_r5 (q r5 r6 : Nat) :
    Nat.add (Nat.add (Nat.add (Nat.mul 2058 q) (Nat.mul 4819 r5)) (Nat.mul 7120 r6)) 4819 =
    Nat.add (Nat.add (Nat.mul 2058 q) (Nat.mul 4819 (r5 + 1))) (Nat.mul 7120 r6) := by
  rw [nat_add_eq, nat_add_eq, nat_add_eq, nat_add_eq, nat_add_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq]; omega

theorem placed_add_r6 (q r5 r6 : Nat) :
    Nat.add (Nat.add (Nat.add (Nat.mul 2058 q) (Nat.mul 4819 r5)) (Nat.mul 7120 r6)) 7120 =
    Nat.add (Nat.add (Nat.mul 2058 q) (Nat.mul 4819 r5)) (Nat.mul 7120 (r6 + 1)) := by
  rw [nat_add_eq, nat_add_eq, nat_add_eq, nat_add_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq]; omega

private theorem checkPruneKnownPfsqS7K_match (effk fsqB nh t q r5 r6 k : Nat) :
    let pl := Nat.add (Nat.add (Nat.mul 2058 q) (Nat.mul 4819 r5)) (Nat.mul 7120 r6)
    Bool.rec (Bool.rec (Bool.rec
      (checkPruneKnownPfsqS7K effk fsqB t q r5 (Nat.add r6 1) nh (Nat.add pl 7120))
      (checkPruneKnownPfsqS7K effk fsqB t q (Nat.add r5 1) r6 nh (Nat.add pl 4819)) (Nat.beq k 5))
      (checkPruneKnownPfsqS7K effk fsqB t (Nat.add q 1) r5 r6 nh (Nat.add pl 2058)) (Nat.beq k 4))
      (checkPruneKnownPfsqS7K effk fsqB (Nat.add t 1) q r5 r6 nh pl) (Nat.beq k 3) =
      checkPruneKnownS7 effk fsqB (addFaceToVCount k ⟨t, q, r5, r6⟩) nh := by
  intro pl
  match k with
  | 0 | 1 | 2 => dsimp only [addFaceToVCount, pl]; rw [placed_add_r6, ← checkPruneKnownPfsqS7K_eq]; rfl
  | 3 => dsimp only [addFaceToVCount, pl]; rw [← checkPruneKnownPfsqS7K_eq]; rfl
  | 4 => dsimp only [addFaceToVCount, pl]; rw [placed_add_q, ← checkPruneKnownPfsqS7K_eq]; rfl
  | 5 => dsimp only [addFaceToVCount, pl]; rw [placed_add_r5, ← checkPruneKnownPfsqS7K_eq]; rfl
  | k' + 6 =>
    have h3 : Nat.beq (k' + 6) 3 = false := by cases k' <;> rfl
    have h4 : Nat.beq (k' + 6) 4 = false := by cases k' <;> rfl
    have h5 : Nat.beq (k' + 6) 5 = false := by cases k' <;> rfl
    dsimp only [addFaceToVCount, pl]
    rw [h3, h4, h5, placed_add_r6, ← checkPruneKnownPfsqS7K_eq]; rfl

theorem checkContactsKilledS7A_pClose_congr (cInfos : List CVertInfo) (m p1 p2 k fsqk effk : Nat)
    (hp : Nat.beq p1 0 = Nat.beq p2 0) : ∀ prevCi cs,
    checkContactsKilledS7A cInfos m p1 k fsqk effk prevCi cs = checkContactsKilledS7A cInfos m p2 k fsqk effk prevCi cs
  | _, [] => rfl
  | prevCi, (ci, p) :: rest => by
    unfold checkContactsKilledS7A
    cases rest with
    | nil =>
      simp only [hp]
      cases (getCInfo cInfos (ci - 2)).ok <;>
        (try rfl) <;> cases checkPruneKnownS7 effk (fsqk + (getCInfo cInfos (ci - 2)).boost) (addFaceToVCount k (getCInfo cInfos (ci - 2)).cnt) _ <;> rfl
    | cons nxt tl =>
      cases nxt with
      | mk nextCi nextP =>
        simp only [checkContactsKilledS7A_pClose_congr cInfos m p1 p2 k fsqk effk hp ci ((nextCi, nextP) :: tl)]

theorem checkContactsKilledRevS7A_eq (ctx : SplitCtxS7A) (C : List Nat) (fsqk effk k : Nat)
    (contactsRev : List (Nat × Nat)) (nextCi : Nat) (nextPZero : Bool)
    (hinv : StateInv ctx.P ctx.nf ctx.fsq ctx.vc ctx.adj ctx.fmask)
    (hc : ∀ i, cGet4S7A ctx.cBits i = natGet C i) (hm : ctx.m = C.length)
    (hvcl : ctx.vclOk = true → ctx.vcl < 16)
    (hmem : ∀ cp ∈ contactsRev, 2 ≤ cp.1 ∧ cp.1 < ctx.m) :
    checkContactsKilledRevS7A ctx fsqk effk k contactsRev nextCi nextPZero =
      checkContactsKilledS7A (buildCInfoList ctx.P.nv ctx.vc ctx.hRestGmp ctx.vclExc (scanFinalsGmpAdj ctx.vcl ctx.P.finals).2.2 ctx.vclOk (dropFast 2 C))
        nextCi (if nextPZero then 0 else 1) k fsqk effk 1 (revAccK contactsRev []) := by
  induction contactsRev generalizing nextCi nextPZero with
  | nil => rfl
  | cons cp rest ih =>
    rcases cp with ⟨ci, p⟩; have hci := hmem (ci, p) (by simp)
    have hstep : checkContactsKilledRevS7A ctx fsqk effk k ((ci, p) :: rest) nextCi nextPZero =
        (let v := cGet4S7A ctx.cBits ci; let pZero := Nat.beq p 0
         Bool.rec (let prevCi := List.rec 1 (fun nxt _ _ => nxt.1) rest
           let lc := Bool.rec false (Nat.beq ci (Nat.add prevCi 1)) pZero; let rc := Bool.rec false (Nat.beq nextCi (Nat.add ci 1)) nextPZero
           let h0 := permBitsGetS7AK ctx.hRestGmp v
           let newH := Bool.rec (Nat.add (Bool.rec (Nat.add h0 1) h0 lc) 1) (Bool.rec (Nat.add h0 1) h0 lc) rc
           let fsqB := Nat.add fsqk (Bool.rec 0 (Bool.rec 0 ctx.vclExc (fmaskDisjointS7A ctx.fmask ctx.vcl v)) ctx.vclOk)
           let x := Nat.land (Nat.shiftRight ctx.vc (Nat.shiftLeft v 4)) 65535
           let t := Nat.land x 15; let q := Nat.land (Nat.shiftRight x 4) 15; let r5 := Nat.land (Nat.shiftRight x 8) 15; let r6 := Nat.shiftRight x 12
           let pl := Nat.add (Nat.add (Nat.mul 2058 q) (Nat.mul 4819 r5)) (Nat.mul 7120 r6)
           let killed := Bool.rec (Bool.rec (Bool.rec
             (checkPruneKnownPfsqS7FastK effk fsqB t q r5 (Nat.add r6 1) newH (Nat.add pl 7120))
             (checkPruneKnownPfsqS7FastK effk fsqB t q (Nat.add r5 1) r6 newH (Nat.add pl 4819)) (Nat.beq k 5))
             (checkPruneKnownPfsqS7FastK effk fsqB t (Nat.add q 1) r5 r6 newH (Nat.add pl 2058)) (Nat.beq k 4))
             (checkPruneKnownPfsqS7FastK effk fsqB (Nat.add t 1) q r5 r6 newH pl) (Nat.beq k 3)
           Bool.rec (checkContactsKilledRevS7A ctx fsqk effk k rest ci pZero) true killed)
          (checkContactsKilledRevS7A ctx fsqk effk k rest ci pZero) (Nat.ble ctx.P.nv v)) := rfl
    rw [hstep]; dsimp only
    simp only [shiftLeft_4_eq_mul16]
    rw [revAccK_cons_s7a, checkContactsKilledS7A_append, ih ci (Nat.beq p 0) (fun x hx => hmem x (by simp [hx])), hc ci]
    have hinfo := getCInfo_buildCInfoList_s7a ctx.P.nv ctx.vc ctx.hRestGmp ctx.vclExc (scanFinalsGmpAdj ctx.vcl ctx.P.finals).2.2 ctx.vclOk
      (dropFast 2 C) (ci - 2) (by rw [dropFast_len_s7a]; omega)
    rw [natGet_dropFast_s7a, show 2 + (ci - 2) = ci by omega] at hinfo
    have hprev : List.rec 1 (fun nxt _ _ => nxt.1) rest = (specInfo (revAccK rest []) 1 0).1 := by
      cases rest with | nil => rfl | cons nxt tl => rw [revAccK_cons_s7a, specInfo_append_fst]; rfl
    unfold checkContactsKilledS7A; dsimp only; rw [hinfo]; dsimp only
    have hnil : checkContactsKilledS7A (buildCInfoList ctx.P.nv ctx.vc ctx.hRestGmp ctx.vclExc (scanFinalsGmpAdj ctx.vcl ctx.P.finals).2.2 ctx.vclOk (dropFast 2 C))
        nextCi (if nextPZero then 0 else 1) k fsqk effk ci [] = false := rfl
    cases hble : Nat.ble ctx.P.nv (natGet C ci)
    · have hlt : Nat.blt (natGet C ci) ctx.P.nv = true := Nat.blt_eq.mpr (Nat.lt_of_not_le fun hl => by rw [Nat.ble_eq.mpr hl] at hble; cases hble)
      have hv16 : natGet C ci < 16 := Nat.lt_trans (Nat.blt_eq.mp hlt) hinv.1
      rw [← hprev, permBitsGetS7AK_eq]; simp only [hlt]
      have hb_eq : Bool.rec 0 (Bool.rec 0 ctx.vclExc (fmaskDisjointS7A ctx.fmask ctx.vcl (natGet C ci))) ctx.vclOk =
          if (ctx.vclOk && adjBitZero (scanFinalsGmpAdj ctx.vcl ctx.P.finals).2.2 (natGet C ci)) = true then ctx.vclExc else 0 := by
        cases hvok : ctx.vclOk; rfl; rw [(adjBitZero_scanFinalsGmpAdj hinv (hvcl hvok) hv16).2.2]; cases fmaskDisjointS7A ctx.fmask ctx.vcl (natGet C ci) <;> rfl
      have hvc := getVCGmp_bit_eq ctx.vc (natGet C ci); dsimp only at hvc; rw [hb_eq]
      have hnh : ∀ h0 : Nat, Bool.rec (Nat.add (Bool.rec (Nat.add h0 1) h0 (Bool.rec false (Nat.beq ci (Nat.add (List.rec 1 (fun nxt _ _ => nxt.1) rest) 1)) (Nat.beq p 0))) 1)
          (Bool.rec (Nat.add h0 1) h0 (Bool.rec false (Nat.beq ci (Nat.add (List.rec 1 (fun nxt _ _ => nxt.1) rest) 1)) (Nat.beq p 0)))
          (Bool.rec false (Nat.beq nextCi (Nat.add ci 1)) nextPZero) =
          h0 + (if !(Nat.beq p 0 && Nat.beq ci (List.rec 1 (fun nxt _ _ => nxt.1) rest + 1)) = true then 1 else 0) +
               (if !(Nat.beq (if nextPZero then 0 else 1) 0 && Nat.beq nextCi (ci + 1)) = true then 1 else 0) := fun h0 => by
        cases Nat.beq p 0 <;> cases Nat.beq ci (List.rec 1 (fun nxt _ _ => nxt.1) rest + 1) <;> cases nextPZero <;> cases Nat.beq nextCi (ci + 1) <;> rfl
      have hbool_or : ∀ a b : Bool, Bool.rec a true b = (a || if b = true then true else false) := fun a b => by cases a <;> cases b <;> rfl
      let x := Nat.land (Nat.shiftRight ctx.vc (Nat.mul 16 (natGet C ci))) 65535
      simp only [checkPruneKnownPfsqS7FastK_eq]
      rw [← hvc, checkPruneKnownPfsqS7K_match _ _ _ (Nat.land x 15) (Nat.land (Nat.shiftRight x 4) 15) (Nat.land (Nat.shiftRight x 8) 15) (Nat.shiftRight x 12) k, hnh, hnil]
      exact hbool_or _ _
    · have hlt : Nat.blt (natGet C ci) ctx.P.nv = false := by cases hb : Nat.blt (natGet C ci) ctx.P.nv; rfl; exfalso; have := Nat.blt_eq.mp hb; have := Nat.ble_eq.mp hble; omega
      simp only [hlt, Bool.false_eq_true, ↓reduceIte, hnil, Bool.or_false]

/-- Build the four-bit mask for the two closed and two open child cases. -/
noncomputable def kMask4Bits (a0c a0o a1c a1o : Bool) : Nat :=
  Bool.rec (Bool.rec (Nat.lor (Nat.lor (Bool.rec 0 3 a0c) (Bool.rec 0 12 a0o))
    (Nat.lor (Bool.rec 0 10 a1c) (Bool.rec 0 5 a1o))) 15 (Bool.rec false a1o a1c)) 15 (Bool.rec false a0o a0c)

theorem kMask4Bits_lt16 (a0c a0o a1c a1o : Bool) : kMask4Bits a0c a0o a1c a1o < 16 := by
  cases a0c <;> cases a0o <;> cases a1c <;> cases a1o <;> decide

theorem kMask4Bits_eq15 (a0c a0o a1c a1o : Bool) :
    Nat.beq (kMask4Bits a0c a0o a1c a1o) 15 = ((a0c && a0o) || (a1c && a1o)) := by
  cases a0c <;> cases a0o <;> cases a1c <;> cases a1o <;> rfl

theorem kMask4Bits_bit (a0c a0o a1c a1o c0Cl c1Op : Bool) :
    Nat.beq (Nat.land (Nat.shiftRight (kMask4Bits a0c a0o a1c a1o) (Nat.add (Bool.rec 2 0 c0Cl) (Bool.rec 1 0 c1Op))) 1) 1 =
      ((Bool.rec a0c a0o (!c0Cl)) || (Bool.rec a1c a1o c1Op)) := by
  cases a0c <;> cases a0o <;> cases a1c <;> cases a1o <;> cases c0Cl <;> cases c1Op <;> rfl

private theorem nibbleBit_add16 (a b j : Nat) (_ha : a < 16) (hj : j < 4) :
    Nat.land (Nat.shiftRight (a + 16 * b) j) 1 = Nat.land (Nat.shiftRight a j) 1 := by
  rw [land_1_eq_mod2, land_1_eq_mod2, shiftRight_eq_div_shift, shiftRight_eq_div_shift, nat_shiftLeft_eq, Nat.one_mul]
  have hp : 16 = 2 ^ (4 - j) * 2 ^ j := by rw [← Nat.pow_add, show 4 - j + j = 4 by omega]
  have h2 : 2 ∣ 2 ^ (4 - j) := by
    have h1 : 4 - j = 1 + (3 - j) := by omega
    rw [h1, Nat.pow_add, Nat.pow_one]; exact Nat.dvd_mul_right 2 _
  rcases h2 with ⟨q, hq⟩
  rw [hp, Nat.mul_right_comm]
  change ((a + 2 ^ (4 - j) * b * 2 ^ j) / 2 ^ j) % 2 = (a / 2 ^ j) % 2
  rw [Nat.add_mul_div_right a _ (Nat.pow_pos (by decide)), hq, Nat.mul_assoc]
  change (a / 2 ^ j + 2 * (q * b)) % 2 = (a / 2 ^ j) % 2
  rw [Nat.add_mul_mod_self_left]

private theorem testBit_kMask4 (m3 m4 m5 m6 : Nat) (hm3 : m3 < 16) (hm4 : m4 < 16) (hm5 : m5 < 16) (hm6 : m6 < 16)
    (k j : Nat) (hk3 : 3 ≤ k) (hk6 : k ≤ 6) (hj : j < 4) :
    Nat.land (Nat.shiftRight (Nat.add m3 (Nat.add (Nat.shiftLeft m4 4) (Nat.add (Nat.shiftLeft m5 8) (Nat.shiftLeft m6 12)))) (Nat.add (Nat.mul 4 (Nat.sub k 3)) j)) 1 =
      match k with
      | 3 => Nat.land (Nat.shiftRight m3 j) 1
      | 4 => Nat.land (Nat.shiftRight m4 j) 1
      | 5 => Nat.land (Nat.shiftRight m5 j) 1
      | 6 => Nat.land (Nat.shiftRight m6 j) 1
      | _ => Nat.land (Nat.shiftRight m3 j) 1 := by
  have hkm : Nat.add m3 (Nat.add (Nat.shiftLeft m4 4) (Nat.add (Nat.shiftLeft m5 8) (Nat.shiftLeft m6 12))) =
      m3 + 16 * (m4 + 16 * (m5 + 16 * m6)) := by
    rw [nat_shiftLeft_eq, nat_shiftLeft_eq, nat_shiftLeft_eq]; change m3 + (m4 * 16 + (m5 * 256 + m6 * 4096)) = _; omega
  have hshr4 : ∀ x s, Nat.shiftRight (Nat.shiftRight x 4) s = Nat.shiftRight x (4 + s) := fun x s => by
    rw [shiftRight_eq_div_shift, shiftRight_eq_div_shift, shiftRight_eq_div_shift, nat_shiftLeft_eq, nat_shiftLeft_eq, nat_shiftLeft_eq, Nat.one_mul, Nat.one_mul, Nat.one_mul]
    change (x / 2 ^ 4) / 2 ^ s = x / 2 ^ (4 + s); rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hdiv16 : ∀ a b, a < 16 → Nat.shiftRight (a + 16 * b) 4 = b := fun a b ha => by
    rw [shiftRight_eq_div_shift, nat_shiftLeft_eq, Nat.one_mul]; change (a + 16 * b) / 16 = b
    rw [Nat.mul_comm 16 b, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]
  rw [hkm]
  match k with
  | 3 => rw [show Nat.add (Nat.mul 4 (Nat.sub 3 3)) j = j by change 4 * (3 - 3) + j = j; omega]; exact nibbleBit_add16 m3 _ j hm3 hj
  | 4 => rw [show Nat.add (Nat.mul 4 (Nat.sub 4 3)) j = 4 + j by change 4 * (4 - 3) + j = 4 + j; omega, ← hshr4, hdiv16 m3 _ hm3]; exact nibbleBit_add16 m4 _ j hm4 hj
  | 5 => rw [show Nat.add (Nat.mul 4 (Nat.sub 5 3)) j = 4 + (4 + j) by change 4 * (5 - 3) + j = 4 + (4 + j); omega, ← hshr4, hdiv16 m3 _ hm3, ← hshr4, hdiv16 m4 _ hm4]; exact nibbleBit_add16 m5 _ j hm5 hj
  | 6 => rw [show Nat.add (Nat.mul 4 (Nat.sub 6 3)) j = 4 + (4 + (4 + j)) by change 4 * (6 - 3) + j = 4 + (4 + (4 + j)); omega, ← hshr4, hdiv16 m3 _ hm3, ← hshr4, hdiv16 m4 _ hm4, ← hshr4, hdiv16 m5 _ hm5]; exact nibbleBit_add16 m6 0 j hm6 hj
  | 0 | 1 | 2 | _ + 7 => omega

theorem testBit_kMask4_3 (m3 m4 m5 m6 : Nat) (hm3 : m3 < 16) (hm4 : m4 < 16) (hm5 : m5 < 16) (hm6 : m6 < 16) (j : Nat) (hj : j < 4) :
    Nat.land (Nat.shiftRight (Nat.add m3 (Nat.add (Nat.shiftLeft m4 4) (Nat.add (Nat.shiftLeft m5 8) (Nat.shiftLeft m6 12)))) (Nat.add (Nat.mul 4 (Nat.sub 3 3)) j)) 1 = Nat.land (Nat.shiftRight m3 j) 1 :=
  testBit_kMask4 m3 m4 m5 m6 hm3 hm4 hm5 hm6 3 j (by decide) (by decide) hj

theorem testBit_kMask4_4 (m3 m4 m5 m6 : Nat) (hm3 : m3 < 16) (hm4 : m4 < 16) (hm5 : m5 < 16) (hm6 : m6 < 16) (j : Nat) (hj : j < 4) :
    Nat.land (Nat.shiftRight (Nat.add m3 (Nat.add (Nat.shiftLeft m4 4) (Nat.add (Nat.shiftLeft m5 8) (Nat.shiftLeft m6 12)))) (Nat.add (Nat.mul 4 (Nat.sub 4 3)) j)) 1 = Nat.land (Nat.shiftRight m4 j) 1 :=
  testBit_kMask4 m3 m4 m5 m6 hm3 hm4 hm5 hm6 4 j (by decide) (by decide) hj

theorem testBit_kMask4_5 (m3 m4 m5 m6 : Nat) (hm3 : m3 < 16) (hm4 : m4 < 16) (hm5 : m5 < 16) (hm6 : m6 < 16) (j : Nat) (hj : j < 4) :
    Nat.land (Nat.shiftRight (Nat.add m3 (Nat.add (Nat.shiftLeft m4 4) (Nat.add (Nat.shiftLeft m5 8) (Nat.shiftLeft m6 12)))) (Nat.add (Nat.mul 4 (Nat.sub 5 3)) j)) 1 = Nat.land (Nat.shiftRight m5 j) 1 :=
  testBit_kMask4 m3 m4 m5 m6 hm3 hm4 hm5 hm6 5 j (by decide) (by decide) hj

theorem testBit_kMask4_6 (m3 m4 m5 m6 : Nat) (hm3 : m3 < 16) (hm4 : m4 < 16) (hm5 : m5 < 16) (hm6 : m6 < 16) (j : Nat) (hj : j < 4) :
    Nat.land (Nat.shiftRight (Nat.add m3 (Nat.add (Nat.shiftLeft m4 4) (Nat.add (Nat.shiftLeft m5 8) (Nat.shiftLeft m6 12)))) (Nat.add (Nat.mul 4 (Nat.sub 6 3)) j)) 1 = Nat.land (Nat.shiftRight m6 j) 1 :=
  testBit_kMask4 m3 m4 m5 m6 hm3 hm4 hm5 hm6 6 j (by decide) (by decide) hj

theorem outKillFastS7A_eq (maxFace fsqk vc hRestGmp veff veff2 : Nat)
    (vclOk veffOk pairOk : Bool) (vclExc : Nat) (hpair : pairOk = true → veffOk = true) :
    outKillFastS7A maxFace fsqk vc hRestGmp veff veff2 vclOk veffOk pairOk vclExc =
      outKillS7A maxFace fsqk vclOk vclExc
        veffOk (if veffOk then getVCGmp vc veff else ⟨0, 0, 0, 0⟩) (if veffOk then permBitsGet hRestGmp veff else 0)
        (if veffOk then placedFaceSq (getVCGmp vc veff) else 0)
        pairOk (if pairOk then getVCGmp vc (veff2 - 1) else ⟨0, 0, 0, 0⟩) (if pairOk then permBitsGet hRestGmp (veff2 - 1) else 0)
        (if pairOk then placedFaceSq (getVCGmp vc (veff2 - 1)) else 0) 3 := by
  unfold outKillFastS7A outKillS7A squanderTarget; dsimp only
  have hfsq : fsqk + squanderFaceFast 3 = fsqk := by
    have h0 : squanderFaceFast 3 = 0 := by unfold squanderFaceFast; rfl
    rw [h0, Nat.add_zero]
  have hvc1 := getVCGmp_bit_eq vc veff; have hvc2 := getVCGmp_bit_eq vc (veff2 - 1)
  have hpl1 := placedFaceSq_bit_eq vc veff; have hpl2 := placedFaceSq_bit_eq vc (veff2 - 1)
  dsimp only at hvc1 hvc2 hpl1 hpl2
  rw [hfsq, effSplitMaxFaceS7K_eq, minVertexWeightS7K_eq, minVertexWeightS7K_eq, permBitsGetS7AK_eq, permBitsGetS7AK_eq,
    shiftLeft_4_eq_mul16, shiftLeft_4_eq_mul16, show veff2.sub 1 = veff2 - 1 from rfl, hvc1, hvc2, hpl1, hpl2]
  have hfalse : veffOk = false → pairOk = false := fun hv => by cases h : pairOk; rfl; exfalso; rw [hpair h] at hv; cases hv
  cases hvcl : vclOk <;> cases hble_v : Nat.ble 15410 (fsqk + vclExc)
  · cases hve : veffOk; simp [hfalse hve]; simp only [Bool.false_and, Bool.false_or, ↓reduceIte]; cases Nat.ble (15410 + placedFaceSq (getVCGmp vc veff)) (fsqk + minVertexWeightS7 (effSplitMaxFaceS7 maxFace fsqk) (getVCGmp vc veff) (permBitsGet hRestGmp veff)); (cases pairOk <;> rfl); simp
  · cases hve : veffOk; simp [hfalse hve]; simp only [Bool.false_and, Bool.false_or, ↓reduceIte]; cases Nat.ble (15410 + placedFaceSq (getVCGmp vc veff)) (fsqk + minVertexWeightS7 (effSplitMaxFaceS7 maxFace fsqk) (getVCGmp vc veff) (permBitsGet hRestGmp veff)); (cases pairOk <;> rfl); simp
  · cases hve : veffOk; simp [hfalse hve]; simp only [Bool.true_and, Bool.false_or, ↓reduceIte]; cases Nat.ble (15410 + placedFaceSq (getVCGmp vc veff)) (fsqk + minVertexWeightS7 (effSplitMaxFaceS7 maxFace fsqk) (getVCGmp vc veff) (permBitsGet hRestGmp veff)); (cases pairOk <;> rfl); simp
  · rfl

theorem StateInvList_mono_nv {nv1 nv2 : Nat} {fs : List (List Nat)} {nf fsq vc adj fmask : Nat}
    (h : StateInvList nv1 fs nf fsq vc adj fmask) (hnv : nv2 < 16) : StateInvList nv2 fs nf fsq vc adj fmask :=
  ⟨hnv, h.2⟩

private theorem ite3_cons_eq {α : Type} (c1 c2 c3 : Bool) (x : α) (a b : List α) (h : a = b) :
    (if c1 = true then a else if c2 = true then a else if c3 = true then a else x :: a) =
    (if c1 = true then b else if c2 = true then b else if c3 = true then b else x :: b) := by
  subst h; rfl

theorem ite3_cons_append {α : Type} (c1 c2 c3 : Bool) (x : α) (a st b : List α) (h : a ++ st = b) :
    (if c1 = true then a else if c2 = true then a else if c3 = true then a else x :: a) ++ st =
    (if c1 = true then b else if c2 = true then b else if c3 = true then b else x :: b) := by
  cases c1 <;> cases c2 <;> cases c3 <;> simp [h]

theorem pushSpecsPrePrunedS7A_append (maxFace : Nat) (P : PeelState) (C : List Nat) (m : Nat)
    (holesRest : List (List Nat)) (c0 c1 fsqP : Nat) (cInfos : List CVertInfo)
    (k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o
     k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o : Bool)
    (sps1 sps2 : List PeelSpec) (st : List StaticDagFrame) :
    pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsqP cInfos
      k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o (sps1 ++ sps2) st =
    pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsqP cInfos
      k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o sps1
      (pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsqP cInfos
        k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o sps2 st) := by
  induction sps1 with
  | nil => rfl
  | cons sp _ ih =>
    rw [List.cons_append, pushSpecsPrePrunedS7A.eq_2, pushSpecsPrePrunedS7A.eq_2]
    exact ite3_cons_eq _ _ _ _ _ _ ih

theorem closeLoopGmp_acc (adj : Nat) (C : List Nat) (m lastCi count p : Nat) (acc : List PeelSpec) :
    closeLoopGmp adj C m lastCi count p acc = closeLoopGmp adj C m lastCi count p [] ++ acc := by
  induction count generalizing p with
  | zero => rfl
  | succ _ ih =>
    unfold closeLoopGmp; dsimp only; rw [ih (p + 1)]
    split; rfl; rfl

theorem contPLoopGmp_acc (adj : Nat) (C : List Nat) (lastCi nextCi curLen curFresh : Nat)
    (rec : Nat → Nat → Nat → List PeelSpec → List PeelSpec) (count p : Nat) (acc : List PeelSpec) :
    contPLoopGmp adj C lastCi nextCi curLen curFresh rec count p acc =
      contPLoopGmp adj C lastCi nextCi curLen curFresh rec count p [] ++ acc := by
  induction count generalizing p with
  | zero => rfl
  | succ _ ih =>
    unfold contPLoopGmp; dsimp only; rw [ih (p + 1)]
    split; rfl
    have hp : ∀ c xs a b, prependContact c xs (a ++ b) = prependContact c xs a ++ b := fun c xs a b => by
      induction xs with | nil => rfl | cons sp _ ihs => exact congrArg (_ :: ·) ihs
    exact hp _ _ _ _

theorem contCiLoopGmp_acc (adj : Nat) (C : List Nat) (lastCi curLen curFresh maxP2 : Nat)
    (rec : Nat → Nat → Nat → List PeelSpec → List PeelSpec) (count nextCi : Nat) (acc : List PeelSpec) :
    contCiLoopGmp adj C lastCi curLen curFresh maxP2 rec count nextCi acc =
      contCiLoopGmp adj C lastCi curLen curFresh maxP2 rec count nextCi [] ++ acc := by
  induction count generalizing nextCi with
  | zero => rfl
  | succ c ih =>
    unfold contCiLoopGmp; dsimp only; rw [ih (nextCi + 1), contPLoopGmp_acc]
    conv => rhs; arg 1; rw [contPLoopGmp_acc]
    rw [List.append_assoc]

theorem revAccK_mem (xs acc : List (Nat × Nat)) (x : Nat × Nat) : x ∈ revAccK xs acc ↔ x ∈ xs ∨ x ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [revAccK]
  | cons h t ih =>
    change x ∈ revAccK t (h :: acc) ↔ _; rw [ih]; simp only [List.mem_cons]; constructor
    · rintro (hm | rfl | hm); exact Or.inl (Or.inr hm); exact Or.inl (Or.inl rfl); exact Or.inr hm
    · rintro ((rfl | hm) | hm); exact Or.inr (Or.inl rfl); exact Or.inl hm; exact Or.inr (Or.inr hm)

/-! ## §6 S2 Split/Peel Helper Equivalences & `h ≥ 1` Monotonicity -/

theorem applyPeelSpecExtFastS7A_eq (P : PeelState) (Cext : List Nat) (cBits m : Nat)
    (holesRest : List (List Nat)) (c0 c1 : Nat) (contactsRev : List (Nat × Nat)) (pClose : Nat) :
    applyPeelSpecExtFastS7A P Cext cBits m holesRest c0 c1 contactsRev pClose =
      applyPeelSpecExtS7A P Cext cBits m holesRest c0 c1 (revAccK contactsRev []) pClose := by
  have hfr0 : ∀ v, freshRangeK 0 v = [] := fun _ => rfl
  have hafeq : ∀ {α : Type} (xs ys : List α), appendFast xs ys = xs ++ ys := fun xs ys => by
    induction xs with | nil => rfl | cons x xr ih => change x :: appendFast xr ys = x :: (xr ++ ys); exact congrArg (x :: ·) ih
  rcases contactsRev with _ | ⟨⟨ci, p1⟩, _ | ⟨cp2, rest2⟩⟩
  · unfold applyPeelSpecExtFastS7A applyPeelSpecExtS7A; dsimp only [revAccK, applyContactsExtS7A]
    simp only [appendS7AK_eq, hafeq]
    cases hp : Nat.beq pClose 0
    · cases Nat.beq m 2 <;> simp [List.cons_append]
    · have := Nat.eq_of_beq_eq_true hp; subst this; cases Nat.beq m 2 <;> simp [List.append_nil]
  · unfold applyPeelSpecExtFastS7A applyPeelSpecExtS7A; dsimp only [revAccK, applyContactsExtS7A]
    simp only [appendS7AK_eq, hafeq]
    cases hp1 : Nat.beq p1 0 <;> cases hp : Nat.beq pClose 0
    · cases Nat.beq ci 2 <;> cases Nat.beq m (Nat.add ci 1) <;> simp [List.append_assoc, List.cons_append, List.nil_append]
    · have := Nat.eq_of_beq_eq_true hp; subst this
      cases Nat.beq ci 2 <;> cases Nat.beq m (Nat.add ci 1) <;> simp [hfr0, List.cons_append, List.nil_append]
    · have := Nat.eq_of_beq_eq_true hp1; subst this
      cases Nat.beq ci 2 <;> cases Nat.beq m (Nat.add ci 1) <;> simp [List.cons_append, List.nil_append]
    · have := Nat.eq_of_beq_eq_true hp1; subst this; have := Nat.eq_of_beq_eq_true hp; subst this
      cases Nat.beq ci 2 <;> cases Nat.beq m (Nat.add ci 1) <;> simp [hfr0, List.cons_append, List.nil_append]
  · rfl

theorem extractHoleScanS7A_eq (hs : List (List Nat)) (idx : Nat) :
    extractHoleScanS7A hs idx =
      if Nat.blt idx (listLenAux hs 0) then
        let h0 := Option.rec [] (fun h => h) (listGetOpt hs idx)
        let hr := eraseIdxFast hs idx
        some (h0, hr, scanHolesGmp hr 0)
      else none := by
  have hlen_eq : ∀ (l : List (List Nat)), listLenAux l 0 = l.length := fun l => by
    rw [← listLenS7AK_eq]; have : ∀ (xs : List (List Nat)) a, listLenS7AK xs a = a + xs.length := fun xs => by
      induction xs with | nil => intro a; simp [listLenS7AK] | cons _ _ ih => intro a; change listLenS7AK _ (a.add 1) = _; rw [ih]; simp [List.length_cons]; omega
    exact (this l 0).trans (Nat.zero_add _)
  have hsc1 : ∀ (y : List Nat) (z : Nat), scanHole1Gmp y z = z + scanHole1Gmp y 0 := fun y => by
    induction y with
    | nil => intro z; simp [scanHole1Gmp]
    | cons v vr ihv => intro z; unfold scanHole1Gmp; rw [ihv (z + pow4v v), ihv (0 + pow4v v)]; omega
  have hsc_add : ∀ (xs : List (List Nat)) (acc : Nat), scanHolesGmp xs acc = acc + scanHolesGmp xs 0 := fun xs => by
    induction xs with
    | nil => intro acc; simp [scanHolesGmp]
    | cons x xr ihr =>
      intro acc
      rcases x with _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, tl⟩⟩⟩⟩⟩⟩⟩
      · exact ihr acc
      · change scanHolesGmp xr (scanHole1Gmp [u1] acc) = acc + scanHolesGmp xr (scanHole1Gmp [u1] 0)
        rw [ihr, ihr (scanHole1Gmp [u1] 0), hsc1 [u1] acc]; omega
      · change scanHolesGmp xr (scanHole1Gmp [u1, u2] acc) = acc + scanHolesGmp xr (scanHole1Gmp [u1, u2] 0)
        rw [ihr, ihr (scanHole1Gmp [u1, u2] 0), hsc1 [u1, u2] acc]; omega
      · change scanHolesGmp xr (acc + pow4v u1 + pow4v u2 + pow4v u3) = acc + scanHolesGmp xr (0 + pow4v u1 + pow4v u2 + pow4v u3)
        rw [ihr, ihr (0 + pow4v u1 + pow4v u2 + pow4v u3)]; omega
      · change scanHolesGmp xr (acc + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4) = acc + scanHolesGmp xr (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4)
        rw [ihr, ihr (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4)]; omega
      · change scanHolesGmp xr (acc + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5) = acc + scanHolesGmp xr (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5)
        rw [ihr, ihr (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5)]; omega
      · change scanHolesGmp xr (acc + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5 + pow4v u6) = acc + scanHolesGmp xr (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5 + pow4v u6)
        rw [ihr, ihr (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5 + pow4v u6)]; omega
      · change scanHolesGmp xr (scanHole1Gmp (u1 :: u2 :: u3 :: u4 :: u5 :: u6 :: u7 :: tl) acc) = acc + scanHolesGmp xr (scanHole1Gmp (u1 :: u2 :: u3 :: u4 :: u5 :: u6 :: u7 :: tl) 0)
        rw [ihr, ihr (scanHole1Gmp _ 0), hsc1 _ acc]; omega
  have hsc : ∀ (a : List Nat) (l : List (List Nat)),
      scanHolesGmpS7AK [a] (scanHolesGmp l 0) = scanHolesGmp (a :: l) 0 := fun a l => by
    rw [scanHolesGmpS7AK_eq]
    rcases a with _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, tl⟩⟩⟩⟩⟩⟩⟩
    · rfl
    · change scanHole1Gmp [u1] (scanHolesGmp l 0) = scanHolesGmp l (scanHole1Gmp [u1] 0)
      rw [hsc_add l (scanHole1Gmp [u1] 0), hsc1 [u1] (scanHolesGmp l 0)]; omega
    · change scanHole1Gmp [u1, u2] (scanHolesGmp l 0) = scanHolesGmp l (scanHole1Gmp [u1, u2] 0)
      rw [hsc_add l (scanHole1Gmp [u1, u2] 0), hsc1 [u1, u2] (scanHolesGmp l 0)]; omega
    · change scanHolesGmp l 0 + pow4v u1 + pow4v u2 + pow4v u3 = scanHolesGmp l (0 + pow4v u1 + pow4v u2 + pow4v u3)
      rw [hsc_add l (0 + pow4v u1 + pow4v u2 + pow4v u3)]; omega
    · change scanHolesGmp l 0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 = scanHolesGmp l (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4)
      rw [hsc_add l (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4)]; omega
    · change scanHolesGmp l 0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5 = scanHolesGmp l (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5)
      rw [hsc_add l (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5)]; omega
    · change scanHolesGmp l 0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5 + pow4v u6 = scanHolesGmp l (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5 + pow4v u6)
      rw [hsc_add l (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5 + pow4v u6)]; omega
    · change scanHole1Gmp (u1 :: u2 :: u3 :: u4 :: u5 :: u6 :: u7 :: tl) (scanHolesGmp l 0) = scanHolesGmp l (scanHole1Gmp (u1 :: u2 :: u3 :: u4 :: u5 :: u6 :: u7 :: tl) 0)
      rw [hsc_add l (scanHole1Gmp _ 0), hsc1 _ (scanHolesGmp l 0)]; omega
  induction hs generalizing idx with
  | nil =>
    change none = if Nat.blt idx 0 = true then _ else none
    have hb : Nat.blt idx 0 = false := by cases idx <;> rfl
    rw [hb]; rfl
  | cons h rest ih =>
    unfold extractHoleScanS7A; dsimp only
    cases idx with
    | zero =>
      simp only [show Nat.beq 0 0 = true from rfl, scanHolesGmpS7AK_eq]
      have hblt : Nat.blt 0 (listLenAux (h :: rest) 0) = true := by
        rw [hlen_eq]; exact Nat.blt_eq.mpr (by simp)
      rw [hblt]; rfl
    | succ k =>
      simp only [show Nat.beq (k + 1) 0 = false from rfl, show (k + 1).sub 1 = k from rfl]
      have hlen : Nat.blt (k + 1) (listLenAux (h :: rest) 0) = Nat.blt k (listLenAux rest 0) := by
        rw [hlen_eq, hlen_eq]; simp only [List.length_cons]
        cases h1 : Nat.blt (k + 1) (rest.length + 1) <;> cases h2 : Nat.blt k rest.length
        · rfl
        · exfalso; have h2' := Nat.blt_eq.mp h2; rw [Nat.blt_eq.mpr (Nat.succ_lt_succ h2')] at h1; cases h1
        · exfalso; have h1' := Nat.blt_eq.mp h1; rw [Nat.blt_eq.mpr (Nat.lt_of_succ_lt_succ h1')] at h2; cases h2
        · rfl
      rw [hlen]
      change Option.rec (motive := fun _ => Option (List Nat × List (List Nat) × Nat)) none (fun r => some (r.1, h :: r.2.1, scanHolesGmpS7AK [h] r.2.2)) (extractHoleScanS7A rest k) = _
      rw [ih k]
      cases hb : Nat.blt k (listLenAux rest 0)
      · rfl
      · change some (Option.rec (motive := fun _ => List Nat) [] (fun x => x) (listGetOpt rest k), h :: eraseIdxFast rest k,
            scanHolesGmpS7AK [h] (scanHolesGmp (eraseIdxFast rest k) 0)) =
            some (Option.rec (motive := fun _ => List Nat) [] (fun x => x) (listGetOpt rest k), h :: eraseIdxFast rest k,
            scanHolesGmp (h :: eraseIdxFast rest k) 0)
        rw [hsc h (eraseIdxFast rest k)]

theorem bitMemS7A_eq (mask v : Nat) : bitMemS7A mask v = mask.testBit v := by
  unfold bitMemS7A
  rw [shiftRight_eq_div_shift, land_1_eq_mod2, nat_shiftLeft_eq, Nat.one_mul, Nat.testBit_eq_decide_div_mod_eq]
  cases h : (mask / 2 ^ v) % 2 with
  | zero => change Nat.beq ((mask.div (2 ^ v)).mod 2) 1 = _; rw [show (mask.div (2 ^ v)).mod 2 = 0 from h]; rfl
  | succ k =>
    have hlt : (mask / 2 ^ v) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : k = 0 := by omega
    subst hk; change Nat.beq ((mask.div (2 ^ v)).mod 2) 1 = _; rw [show (mask.div (2 ^ v)).mod 2 = 1 from h]; rfl

theorem packC4MaskLenS7A_eq (vs : List Nat) (sh acc cm len : Nat) :
    packC4MaskLenS7A vs sh acc cm len =
      match packC4CheckedS7A vs sh acc with
      | some cBits => some (cBits, vs.foldl (fun m v => Nat.lor m (Nat.shiftLeft 1 v)) cm, len + vs.length)
      | none => none := by
  induction vs generalizing sh acc cm len with
  | nil => simp [packC4MaskLenS7A, packC4CheckedS7A]
  | cons v rest ih =>
    have hs1 : packC4MaskLenS7A (v :: rest) sh acc cm len =
        Bool.rec (packC4MaskLenS7A rest (Nat.add sh 4) (Nat.add acc (Nat.shiftLeft v sh)) (Nat.lor cm (Nat.shiftLeft 1 v)) (Nat.add len 1)) none (Nat.ble 16 v) := rfl
    have hs2 : packC4CheckedS7A (v :: rest) sh acc =
        Bool.rec (packC4CheckedS7A rest (Nat.add sh 4) (Nat.add acc (Nat.shiftLeft v sh))) none (Nat.ble 16 v) := rfl
    rw [hs1, hs2]
    cases hb : Nat.ble 16 v
    · dsimp only; rw [ih]; simp only [List.foldl_cons, List.length_cons]
      cases packC4CheckedS7A rest (Nat.add sh 4) (Nat.add acc (Nat.shiftLeft v sh))
      · rfl
      · dsimp only; congr 1; congr 1; rw [nat_add_eq, Nat.add_assoc, Nat.add_comm 1 rest.length]
    · rfl

theorem foldl_lor_bit_iff (vs : List Nat) (cm v : Nat) :
    (vs.foldl (fun m x => Nat.lor m (Nat.shiftLeft 1 x)) cm).testBit v =
      (cm.testBit v || natContains v vs) := by
  induction vs generalizing cm with
  | nil => simp [natContains]
  | cons x rest ih =>
    have hnc : natContains v (x :: rest) = (Nat.beq v x || natContains v rest) := by
      change (if Nat.beq v x = true then true else natContains v rest) = (Nat.beq v x || natContains v rest)
      cases Nat.beq v x <;> rfl
    rw [List.foldl_cons, ih, testBit_lor_nat, nat_shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, hnc]
    cases hbx : Nat.beq v x with
    | true =>
      have hvx : x = v := (Nat.eq_of_beq_eq_true hbx).symm
      rw [hvx]; simp
    | false =>
      have hne : x ≠ v := fun h => by subst h; simp at hbx
      simp [hne]

theorem outKillHoistedS7A_eq (maxFace fsqk vc hRestGmp veff veff2 : Nat)
    (vclOk veffOk pairOk : Bool) (vclExc : Nat) :
    let veffEx := Bool.rec (motive := fun _ => Nat × Nat × Nat × Nat × Nat × Nat) (0, 0, 0, 0, 0, 0)
      (let xe := Nat.land (Nat.shiftRight vc (Nat.shiftLeft veff 4)) 65535
       (Nat.land xe 15, Nat.land (Nat.shiftRight xe 4) 15, Nat.land (Nat.shiftRight xe 8) 15,
        Nat.shiftRight xe 12, permBitsGetS7AK hRestGmp veff,
        Nat.add (Nat.add (Nat.mul 2058 (Nat.land (Nat.shiftRight xe 4) 15))
          (Nat.mul 4819 (Nat.land (Nat.shiftRight xe 8) 15))) (Nat.mul 7120 (Nat.shiftRight xe 12)))) veffOk
    let u2 := Nat.sub veff2 1
    let pairEx := Bool.rec (motive := fun _ => Nat × Nat × Nat × Nat × Nat × Nat) (0, 0, 0, 0, 0, 0)
      (let x2 := Nat.land (Nat.shiftRight vc (Nat.shiftLeft u2 4)) 65535
       (Nat.land x2 15, Nat.land (Nat.shiftRight x2 4) 15, Nat.land (Nat.shiftRight x2 8) 15,
        Nat.shiftRight x2 12, permBitsGetS7AK hRestGmp u2,
        Nat.add (Nat.add (Nat.mul 2058 (Nat.land (Nat.shiftRight x2 4) 15))
          (Nat.mul 4819 (Nat.land (Nat.shiftRight x2 8) 15))) (Nat.mul 7120 (Nat.shiftRight x2 12)))) pairOk
    outKillHoistedS7A maxFace fsqk vclOk vclExc veffOk
      veffEx.1 veffEx.2.1 veffEx.2.2.1 veffEx.2.2.2.1 veffEx.2.2.2.2.1 veffEx.2.2.2.2.2
      pairOk pairEx.1 pairEx.2.1 pairEx.2.2.1 pairEx.2.2.2.1 pairEx.2.2.2.2.1 pairEx.2.2.2.2.2 =
    outKillFastS7A maxFace fsqk vc hRestGmp veff veff2 vclOk veffOk pairOk vclExc := by
  dsimp only; unfold outKillHoistedS7A outKillFastS7A
  cases vclOk <;> cases veffOk <;> cases pairOk <;> simp only [minVertexWeightS7FastK_eq]

theorem minVertexWeightS7_mono_h (effk : Nat) (c : VCountP) (h : Nat) (hh : 1 ≤ h) :
    minVertexWeightS7 effk c h ≤ minVertexWeightS7 effk c (h + 1) := by
  have hble_m : ∀ {a b : Nat}, Nat.ble a b = false → Nat.ble (a + 1) b = false := fun h => by
    cases hb : Nat.ble _ _
    · rfl
    · exfalso; have h1 := Nat.ble_eq.mp hb
      have h2 : ¬(_ ≤ _) := fun hl => by rw [Nat.ble_eq.mpr hl] at h; cases h
      exact h2 (Nat.le_of_succ_le h1)
  have hstep3 : ∀ (d x y z k1 : Nat), x ≤ y → y ≤ z → z ≤ 15410 →
      (if Nat.ble d k1 = true then x else if Nat.beq d (k1 + 1) = true then y else if Nat.beq d (k1 + 2) = true then z else 15410) ≤
      (if Nat.ble (d + 1) k1 = true then x else if Nat.beq (d + 1) (k1 + 1) = true then y else if Nat.beq (d + 1) (k1 + 2) = true then z else 15410) := by
    intro d x y z k1 hxy hyz hz
    split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
      first | exact Nat.le_refl _ | exact hxy | exact hyz | exact hz | exact Nat.le_trans hxy hyz |
        (exfalso; simp only [Nat.ble_eq, Nat.beq_eq] at *; omega)
  have hstep2 : ∀ (d x y k1 : Nat), x ≤ y → y ≤ 15410 →
      (if Nat.ble d k1 = true then x else if Nat.beq d (k1 + 1) = true then y else 15410) ≤
      (if Nat.ble (d + 1) k1 = true then x else if Nat.beq (d + 1) (k1 + 1) = true then y else 15410) := by
    intro d x y k1 hxy hy
    split <;> split <;> (try split) <;> (try split) <;>
      first | exact Nat.le_refl _ | exact hxy | exact hy | exact Nat.le_trans hxy hy |
        (exfalso; simp only [Nat.ble_eq, Nat.beq_eq] at *; omega)
  have hstep1_ble : ∀ (d x k1 : Nat), x ≤ 15410 →
      (if Nat.ble d k1 = true then x else 15410) ≤ (if Nat.ble (d + 1) k1 = true then x else 15410) := by
    intro d x k1 hx
    split <;> split <;> first | exact Nat.le_refl _ | exact hx | (exfalso; simp only [Nat.ble_eq] at *; omega)
  have hge5_eq5 : ∀ (d x : Nat) (f : Bool), 5 ≤ d → x ≤ 15410 →
      (if (Nat.beq d 5 && f) = true then x else 15410) ≤
      (if (Nat.beq (d + 1) 5 && f) = true then x else 15410) := by
    intro d x f hd hx
    have hne : Nat.beq (d + 1) 5 = false := by
      cases hb : Nat.beq (d + 1) 5; rfl; have := Nat.eq_of_beq_eq_true hb; omega
    simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; split <;> omega
  have htq_mono : ∀ qq d, minVWeightTQFast qq d ≤ minVWeightTQFast qq (d + 1) := by
    intro qq d; unfold minVWeightTQFast
    match qq with
    | 0 =>
      change (if Nat.ble d 5 = true then 395 else if Nat.beq d 6 = true then 6854 else 14493) ≤
        (if Nat.ble (d + 1) 5 = true then 395 else if Nat.beq (d + 1) 6 = true then 6854 else 14493)
      split <;> split <;> (try split) <;> (try split) <;>
        first | exact Nat.le_refl _ | decide | (exfalso; simp only [Nat.ble_eq, Nat.beq_eq] at *; omega)
    | 1 => exact hstep3 d 3106 3655 11354 4 (by decide) (by decide) (by decide)
    | 2 => exact hstep2 d 4116 8165 4 (by decide) (by decide)
    | 3 => exact hstep2 d 6176 12846 4 (by decide) (by decide)
    | _ + 4 => exact Nat.le_refl _
  have htq_le : ∀ qq d, minVWeightTQFast qq d ≤ 15410 := by
    intro qq d; unfold minVWeightTQFast
    match qq with | 0 | 1 | 2 | 3 | _ + 4 => repeat (first | exact Nat.le_refl _ | decide | split)
  have hopen_le : ∀ e tt qq rr5 rr6 d, minVWeightS7Open e tt qq rr5 rr6 d ≤ 15410 := by
    intro e tt qq rr5 rr6 d; unfold minVWeightS7Open
    repeat (first | exact htq_le _ _ | exact Nat.le_refl _ | decide | omega | split)
  have hopen_mono : ∀ e tt qq rr5 rr6 d, qq + rr5 + rr6 + 1 ≤ d →
      minVWeightS7Open e tt qq rr5 rr6 d ≤ minVWeightS7Open e tt qq rr5 rr6 (d + 1) := by
    intro e tt qq rr5 rr6 d hlb
    have ho00 : ∀ q dd, minVWeightS7Open e tt q 0 0 dd =
        if (Nat.beq q 4 && Nat.beq tt 0 && Nat.beq dd 5 && Nat.ble 5 e) = true then 13051 else minVWeightTQFast q dd := fun _ _ => rfl
    have ho10_0 : ∀ dd, minVWeightS7Open e tt 0 1 0 dd = if Nat.ble dd 4 then 4819 else if Nat.beq dd 5 then 5915 else 12160 := fun _ => rfl
    have ho10_1 : ∀ dd, minVWeightS7Open e tt 1 1 0 dd = if Nat.ble dd 4 then 6877 else if Nat.beq dd 5 then 8963 else 15410 := fun _ => rfl
    have ho10_2 : ∀ dd, minVWeightS7Open e tt 2 1 0 dd = if Nat.ble dd 4 then 8935 else if Nat.beq dd 5 then (if Nat.beq tt 0 && Nat.ble 4 e then 13051 else 13466) else 15410 := fun _ => rfl
    have ho10_3 : ∀ dd, minVWeightS7Open e tt 3 1 0 dd = if Nat.beq dd 5 && Nat.ble 4 e then 13051 else 15410 := fun _ => rfl
    have ho10_ge : ∀ q dd, minVWeightS7Open e tt (q + 4) 1 0 dd = 15410 := fun _ _ => rfl
    have ho01_0 : ∀ dd, minVWeightS7Open e tt 0 0 1 dd = if Nat.ble dd 4 then 7120 else if Nat.beq dd 5 then 7655 else 13415 := fun _ => rfl
    have ho01_1 : ∀ dd, minVWeightS7Open e tt 1 0 1 dd = if Nat.ble dd 4 then 9178 else if Nat.beq dd 5 then 10284 else 15410 := fun _ => rfl
    have ho01_2 : ∀ dd, minVWeightS7Open e tt 2 0 1 dd = if Nat.ble dd 4 then 11236 else if Nat.beq dd 5 then 14787 else 15410 := fun _ => rfl
    have ho01_3 : ∀ dd, minVWeightS7Open e tt 3 0 1 dd = if Nat.beq dd 5 && Nat.ble 4 e then 15352 else 15410 := fun _ => rfl
    have ho01_ge : ∀ q dd, minVWeightS7Open e tt (q + 4) 0 1 dd = 15410 := fun _ _ => rfl
    have ho20_0 : ∀ dd, minVWeightS7Open e tt 0 2 0 dd = if Nat.ble dd 3 then 9638 else if Nat.beq dd 4 then 9916 else if Nat.beq dd 5 then 11819 else 15410 := fun _ => rfl
    have ho20_1 : ∀ dd, minVWeightS7Open e tt 1 2 0 dd = if Nat.ble dd 4 then 11696 else if Nat.beq dd 5 then (if Nat.ble 4 e then 13754 else 14392) else 15410 := fun _ => rfl
    have ho20_2 : ∀ dd, minVWeightS7Open e tt 2 2 0 dd = if Nat.beq dd 5 then 13754 else 15410 := fun _ => rfl
    have ho20_ge : ∀ q dd, minVWeightS7Open e tt (q + 3) 2 0 dd = 15410 := fun _ _ => rfl
    have ho11_0 : ∀ dd, minVWeightS7Open e tt 0 1 1 dd = if Nat.ble dd 4 then 11939 else if Nat.beq dd 5 then 12714 else 15410 := fun _ => rfl
    have ho11_1 : ∀ dd, minVWeightS7Open e tt 1 1 1 dd = if Nat.ble dd 4 then 13997 else 15410 := fun _ => rfl
    have ho11_ge : ∀ q dd, minVWeightS7Open e tt (q + 2) 1 1 dd = 15410 := fun _ _ => rfl
    have ho02 : ∀ q dd, minVWeightS7Open e tt q 0 2 dd = if Nat.beq q 0 && Nat.ble dd 5 then 14240 else 15410 := fun _ _ => rfl
    have ho30 : ∀ q dd, minVWeightS7Open e tt q 3 0 dd = if Nat.beq q 0 && Nat.ble dd 4 then 14457 else 15410 := fun _ _ => rfl
    cases rr5 with
    | zero => cases rr6 with
      | zero =>
        rw [ho00 qq d, ho00 qq (d + 1)]
        by_cases hq4 : Nat.beq qq 4 = true
        · have hq : qq = 4 := Nat.eq_of_beq_eq_true hq4; subst hq
          have hne : Nat.beq (d + 1) 5 = false := by cases hb : Nat.beq (d + 1) 5; rfl; have := Nat.eq_of_beq_eq_true hb; omega
          simp only [hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have hgt : minVWeightTQFast 4 (d + 1) = 15410 := rfl
          rw [hgt]; split; decide; exact htq_le 4 d
        · simp only [hq4, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact htq_mono qq d
      | succ rr6 => cases rr6 with
        | zero => cases qq with
          | zero =>
            rw [ho01_0 d, ho01_0 (d + 1)]
            split <;> split <;> (try split) <;> (try split) <;>
              first | exact Nat.le_refl _ | decide | (exfalso; simp only [Nat.ble_eq, Nat.beq_eq] at *; omega)
          | succ qq => cases qq with
            | zero => rw [ho01_1 d, ho01_1 (d + 1)]; exact hstep2 d 9178 10284 4 (by decide) (by decide)
            | succ qq => cases qq with
              | zero => rw [ho01_2 d, ho01_2 (d + 1)]; exact hstep2 d 11236 14787 4 (by decide) (by decide)
              | succ qq => cases qq with
                | zero => rw [ho01_3 d, ho01_3 (d + 1)]; exact hge5_eq5 d 15352 (Nat.ble 4 e) (by omega) (by decide)
                | succ qq => rw [ho01_ge qq d, ho01_ge qq (d + 1)]; exact Nat.le_refl _
        | succ rr6 => cases rr6 with
          | zero =>
            rw [ho02 qq d, ho02 qq (d + 1)]
            cases Nat.beq qq 0
            · simp
            · simp only [Bool.true_and]; exact hstep1_ble d 14240 5 (by decide)
          | succ _ => exact Nat.le_refl _
    | succ rr5 => cases rr5 with
      | zero => cases rr6 with
        | zero => cases qq with
          | zero =>
            rw [ho10_0 d, ho10_0 (d + 1)]
            split <;> split <;> (try split) <;> (try split) <;>
              first | exact Nat.le_refl _ | decide | (exfalso; simp only [Nat.ble_eq, Nat.beq_eq] at *; omega)
          | succ qq => cases qq with
            | zero => rw [ho10_1 d, ho10_1 (d + 1)]; exact hstep2 d 6877 8963 4 (by decide) (by decide)
            | succ qq => cases qq with
              | zero => rw [ho10_2 d, ho10_2 (d + 1)]; exact hstep2 d 8935 (if (Nat.beq tt 0 && Nat.ble 4 e) = true then 13051 else 13466) 4 (by split <;> decide) (by split <;> decide)
              | succ qq => cases qq with
                | zero => rw [ho10_3 d, ho10_3 (d + 1)]; exact hge5_eq5 d 13051 (Nat.ble 4 e) (by omega) (by decide)
                | succ qq => rw [ho10_ge qq d, ho10_ge qq (d + 1)]; exact Nat.le_refl _
        | succ rr6 => cases rr6 with
          | zero => cases qq with
            | zero => rw [ho11_0 d, ho11_0 (d + 1)]; exact hstep2 d 11939 12714 4 (by decide) (by decide)
            | succ qq => cases qq with
              | zero => rw [ho11_1 d, ho11_1 (d + 1)]; exact hstep1_ble d 13997 4 (by decide)
              | succ qq => rw [ho11_ge qq d, ho11_ge qq (d + 1)]; exact Nat.le_refl _
          | succ _ => exact Nat.le_refl _
      | succ rr5 => cases rr5 with
        | zero => cases rr6 with
          | zero => cases qq with
            | zero => rw [ho20_0 d, ho20_0 (d + 1)]; exact hstep3 d 9638 9916 11819 3 (by decide) (by decide) (by decide)
            | succ qq => cases qq with
              | zero => rw [ho20_1 d, ho20_1 (d + 1)]; exact hstep2 d 11696 (if Nat.ble 4 e = true then 13754 else 14392) 4 (by split <;> decide) (by split <;> decide)
              | succ qq => cases qq with
                | zero =>
                  have hne : Nat.beq (d + 1) 5 = false := by cases hb : Nat.beq (d + 1) 5; rfl; have := Nat.eq_of_beq_eq_true hb; omega
                  rw [ho20_2 d, ho20_2 (d + 1), hne]; split <;> decide
                | succ qq => rw [ho20_ge qq d, ho20_ge qq (d + 1)]; exact Nat.le_refl _
          | succ _ => exact Nat.le_refl _
        | succ rr5 => cases rr5 with
          | zero => cases rr6 with
            | zero =>
              rw [ho30 qq d, ho30 qq (d + 1)]
              cases Nat.beq qq 0
              · simp
              · simp only [Bool.true_and]; exact hstep1_ble d 14457 4 (by decide)
            | succ _ => exact Nat.le_refl _
          | succ _ => exact Nat.le_refl _
  unfold minVertexWeightS7; dsimp only
  have hh0 : Nat.beq h 0 = false := by cases h; omega; rfl
  have hh1 : Nat.beq (h + 1) 0 = false := rfl
  simp only [hh0, hh1, Bool.false_eq_true, ↓reduceIte]
  have hd_eq : c.t + c.q + c.r5 + c.r6 + (h + 1) = (c.t + c.q + c.r5 + c.r6 + h) + 1 := by omega
  have hlb : c.q + c.r5 + c.r6 + 1 ≤ c.t + c.q + c.r5 + c.r6 + h := by omega
  rw [hd_eq]
  generalize c.t + c.q + c.r5 + c.r6 + h = d at hlb ⊢
  by_cases h7 : Nat.blt 7 d = true
  · have h7' : Nat.blt 7 (d + 1) = true := Nat.blt_eq.mpr (by have := Nat.blt_eq.mp h7; omega)
    simp only [h7, h7', ↓reduceIte]; exact Nat.le_refl _
  · simp only [h7, Bool.false_eq_true, ↓reduceIte]
    by_cases h7' : Nat.blt 7 (d + 1) = true
    · simp only [h7', ↓reduceIte]; by_cases hr : (Nat.blt 0 (c.r5 + c.r6) && Nat.blt 6 d) = true
      · simp [hr, squanderTarget]
      · simp only [hr, Bool.false_eq_true, ↓reduceIte]; exact hopen_le _ _ _ _ _ _
    · simp only [h7', Bool.false_eq_true, ↓reduceIte]
      by_cases hr : (Nat.blt 0 (c.r5 + c.r6) && Nat.blt 6 d) = true
      · obtain ⟨hr0, h6⟩ := Bool.and_eq_true_iff.mp hr
        have hr' : (Nat.blt 0 (c.r5 + c.r6) && Nat.blt 6 (d + 1)) = true :=
          Bool.and_eq_true_iff.mpr ⟨hr0, Nat.blt_eq.mpr (by have := Nat.blt_eq.mp h6; omega)⟩
        simp only [hr, hr', ↓reduceIte]; exact Nat.le_refl _
      · simp only [hr, Bool.false_eq_true, ↓reduceIte]
        by_cases hr' : (Nat.blt 0 (c.r5 + c.r6) && Nat.blt 6 (d + 1)) = true
        · simp only [hr', ↓reduceIte]; exact hopen_le _ _ _ _ _ _
        · simp only [hr', Bool.false_eq_true, ↓reduceIte]; exact hopen_mono _ _ _ _ _ _ hlb

theorem evalKMaskRowFastS7A_eq (effk fsqk_0 fsqk_1 : Nat) (c0Ok c1Ok : Bool)
    (t0 q0 r50 r60 h0 p0 t1 q1 r51 r61 h1 p1 : Nat) :
    evalKMaskRowFastS7A effk fsqk_0 fsqk_1 c0Ok c1Ok t0 q0 r50 r60 h0 p0 t1 q1 r51 r61 h1 p1 =
      evalKMaskRowS7A effk fsqk_0 fsqk_1 c0Ok c1Ok t0 q0 r50 r60 h0 p0 t1 q1 r51 r61 h1 p1 := by
  have hmono : ∀ fsq tt qq rr5 rr6 hh pp,
      Nat.ble 1 hh = true →
      checkPruneKnownPfsqS7K effk fsq tt qq rr5 rr6 hh pp = true →
      checkPruneKnownPfsqS7K effk fsq tt qq rr5 rr6 (Nat.add hh 1) pp = true := by
    intro fsq tt qq rr5 rr6 hh pp h1 hc
    unfold checkPruneKnownPfsqS7K at hc ⊢
    rw [minVertexWeightS7K_eq] at hc ⊢
    have hle := Nat.ble_eq.mp hc
    have hm := minVertexWeightS7_mono_h effk ⟨tt, qq, rr5, rr6⟩ hh (Nat.ble_eq.mp h1)
    exact Nat.ble_eq.mpr (by simp only [nat_add_eq] at hle ⊢; omega)
  unfold evalKMaskRowFastS7A evalKMaskRowS7A; dsimp only
  rw [checkPruneKnownPfsqS7FastK_eq, checkPruneKnownPfsqS7FastK_eq, checkPruneKnownPfsqS7FastK_eq, checkPruneKnownPfsqS7FastK_eq]
  have ha : ∀ (ok : Bool) (fsq tt qq rr5 rr6 hh pp : Nat),
      Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool)
        (checkPruneKnownPfsqS7K effk fsq tt qq rr5 rr6 (Nat.add hh 1) pp)
        (Bool.rec (motive := fun _ => Bool)
          (checkPruneKnownPfsqS7K effk fsq tt qq rr5 rr6 (Nat.add hh 1) pp) true
          (Bool.rec (motive := fun _ => Bool) false (checkPruneKnownPfsqS7K effk fsq tt qq rr5 rr6 hh pp) ok))
        (Nat.ble 1 hh)) ok =
      Bool.rec (motive := fun _ => Bool) false (checkPruneKnownPfsqS7K effk fsq tt qq rr5 rr6 (Nat.add hh 1) pp) ok := by
    intro ok fsq tt qq rr5 rr6 hh pp
    cases ok; rfl
    cases h1 : Nat.ble 1 hh; rfl
    cases hc : checkPruneKnownPfsqS7K effk fsq tt qq rr5 rr6 hh pp; rfl
    exact (hmono fsq tt qq rr5 rr6 hh pp h1 hc).symm
  rw [ha c0Ok fsqk_0 t0 q0 r50 r60 h0 p0, ha c1Ok fsqk_1 t1 q1 r51 r61 h1 p1]

end Kepler.Graphs.StaticCert
