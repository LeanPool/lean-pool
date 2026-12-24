/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Pure-Kernel Zero-Mathlib Soundness Equivalence Between `CheckerS7Kernel` and `CheckerS7Spec`
  (`Kepler.Graphs.StaticCert.SoundS7Kernel`).

  Proves `checkPackedStaticDagS7K_imp`:
    `checkPackedStaticDagS7K maxFace arch archDepth seeds root ps = true →`
    `checkPackedStaticDagS7Spec maxFace arch archDepth seeds root ps = true`
  with ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.CheckerS7Kernel
public import LeanPool.Kepler.Graphs.StaticCert.SoundKernel

@[expose] public section

namespace Kepler.Graphs.StaticCert

/-! ## §1 Exact S7 Weight & Pruner Equivalences -/

theorem effSplitMaxFaceS7K_eq (maxFace fsq : Nat) :
    effSplitMaxFaceS7K maxFace fsq = effSplitMaxFaceS7 maxFace fsq := by
  unfold effSplitMaxFaceS7K effSplitMaxFaceS7 squanderTarget
  cases h4 : Nat.ble 4 maxFace
  · have hlt : maxFace < 4 := by
      cases Nat.lt_or_ge maxFace 4 with
      | inl h => exact h
      | inr h => rw [Nat.ble_eq.mpr h] at h4; cases h4
    have h5 : Nat.ble 5 maxFace = false := by cases hb : Nat.ble 5 maxFace; rfl; have := Nat.ble_eq.mp hb; omega
    have h6 : Nat.ble 6 maxFace = false := by cases hb : Nat.ble 6 maxFace; rfl; have := Nat.ble_eq.mp hb; omega
    rw [h5, h6]; rfl
  · cases h2058 : Nat.ble 15410 (fsq + 2058)
    · cases h5 : Nat.ble 5 maxFace
      · have hlt : maxFace < 5 := by
          cases Nat.lt_or_ge maxFace 5 with
          | inl h => exact h
          | inr h => rw [Nat.ble_eq.mpr h] at h5; cases h5
        have h6 : Nat.ble 6 maxFace = false := by cases hb : Nat.ble 6 maxFace; rfl; have := Nat.ble_eq.mp hb; omega
        rw [h6]; rfl
      · cases h4819 : Nat.ble 15410 (fsq + 4819)
        · cases h6 : Nat.ble 6 maxFace <;> cases h7120 : Nat.ble 15410 (fsq + 7120) <;> rfl
        · rfl
    · rfl

theorem squanderVertexS7ExactK_eq (t q r5 r6 : Nat) :
    squanderVertexS7ExactK t q r5 r6 = squanderVertexS7Exact t q r5 r6 := by
  cases r5 with
  | zero =>
    cases r6 with
    | zero => exact squanderVertexFastK_eq t q
    | succ r6' =>
      unfold squanderVertexS7ExactK squanderVertexS7Exact
      have h3 : Nat.ble 3 (Nat.add (Nat.add t q) (Nat.add 0 (r6' + 1))) = !(Nat.blt (t + q + (0 + (r6' + 1))) 3) :=
        nat_ble_eq_not_blt _ 3
      have h6 : Nat.ble (Nat.add (Nat.add t q) (Nat.add 0 (r6' + 1))) 6 = !(Nat.blt 6 (t + q + (0 + (r6' + 1)))) :=
        nat_ble_eq_not_blt 6 _
      dsimp only
      rw [h3, h6]
      cases Nat.blt (t + q + (0 + (r6' + 1))) 3
      · cases Nat.blt 6 (t + q + (0 + (r6' + 1)))
        · simp only [Bool.not_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          cases Nat.beq (t + q + (0 + (r6' + 1))) 6
          · simp only [Bool.false_eq_true, ↓reduceIte]
            match r6' with
            | 0 | 1 | _ + 2 =>
              match q with
              | 0 | 1 | 2 | 3 | _ + 4 =>
                match t with
                | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl
          · simp only [↓reduceIte]
            match r6', q, t with
            | 0, 0, 5 | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 0, 3 | 0, 0, 4 | 0, 0, _ + 6
            | 0, _ + 1, 5 | 0, _ + 1, 0 | 0, _ + 1, 1 | 0, _ + 1, 2 | 0, _ + 1, 3 | 0, _ + 1, 4 | 0, _ + 1, _ + 6
            | _ + 1, 0, 5 | _ + 1, _ + 1, 5
            | _ + 1, _, 0 | _ + 1, _, 1 | _ + 1, _, 2 | _ + 1, _, 3 | _ + 1, _, 4 | _ + 1, _, _ + 6 => rfl
        · rfl
      · rfl
  | succ r5' =>
    unfold squanderVertexS7ExactK squanderVertexS7Exact
    have h3 : Nat.ble 3 (Nat.add (Nat.add t q) (Nat.add (r5' + 1) r6)) = !(Nat.blt (t + q + (r5' + 1 + r6)) 3) :=
      nat_ble_eq_not_blt _ 3
    have h6 : Nat.ble (Nat.add (Nat.add t q) (Nat.add (r5' + 1) r6)) 6 = !(Nat.blt 6 (t + q + (r5' + 1 + r6))) :=
      nat_ble_eq_not_blt 6 _
    dsimp only
    rw [h3, h6]
    cases Nat.blt (t + q + (r5' + 1 + r6)) 3
    · cases Nat.blt 6 (t + q + (r5' + 1 + r6))
      · simp only [Bool.not_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        cases Nat.beq (t + q + (r5' + 1 + r6)) 6
        · simp only [Bool.false_eq_true, ↓reduceIte]
          match r6 with
          | 0 | 1 | 2 | _ + 3 =>
            match r5' with
            | 0 | 1 | 2 | _ + 3 =>
              match q with
              | 0 | 1 | 2 | 3 | _ + 4 =>
                match t with
                | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl
        · simp only [↓reduceIte]
          match t with
          | 0 | 1 | 2 | 3 | 4 | _ + 6 => rfl
          | 5 =>
            match q, r5', r6 with
            | 0, 0, 0 | 0, 0, _ + 1 | 0, _ + 1, 0 | 0, _ + 1, _ + 1
            | _ + 1, 0, 0 | _ + 1, 0, _ + 1 | _ + 1, _ + 1, 0 | _ + 1, _ + 1, _ + 1 => rfl
      · rfl
    · rfl

theorem minVWeightS7OpenK_eq (effMaxFace t q r5 r6 minDeg : Nat) :
    minVWeightS7OpenK effMaxFace t q r5 r6 minDeg =
      minVWeightS7Open effMaxFace t q r5 r6 minDeg := by
  unfold minVWeightS7OpenK minVWeightS7Open
  match r6, r5 with
  | 0, 0 =>
    cases hq4 : Nat.beq q 4
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact minVWeightTQFastK_eq q minDeg
    · have hq : q = 4 := Nat.eq_of_beq_eq_true hq4
      subst hq
      cases Nat.beq t 0 <;> cases Nat.beq minDeg 5 <;> cases Nat.ble 5 effMaxFace <;> rfl
  | 0, 1 =>
    match q with
    | 0 => cases Nat.ble minDeg 4 <;> cases Nat.beq minDeg 5 <;> rfl
    | 1 => cases Nat.ble minDeg 4 <;> cases Nat.beq minDeg 5 <;> rfl
    | 2 => cases Nat.ble minDeg 4 <;> cases Nat.beq minDeg 5 <;> cases Nat.beq t 0 <;> cases Nat.ble 4 effMaxFace <;> rfl
    | 3 => cases Nat.beq minDeg 5 <;> cases Nat.ble 4 effMaxFace <;> rfl
    | _ + 4 => rfl
  | 1, 0 =>
    match q with
    | 0 => cases Nat.ble minDeg 4 <;> cases Nat.beq minDeg 5 <;> rfl
    | 1 => cases Nat.ble minDeg 4 <;> cases Nat.beq minDeg 5 <;> rfl
    | 2 => cases Nat.ble minDeg 4 <;> cases Nat.beq minDeg 5 <;> rfl
    | 3 => cases Nat.beq minDeg 5 <;> cases Nat.ble 4 effMaxFace <;> rfl
    | _ + 4 => rfl
  | 0, 2 =>
    match q with
    | 0 => cases Nat.ble minDeg 3 <;> cases Nat.beq minDeg 4 <;> cases Nat.beq minDeg 5 <;> rfl
    | 1 => cases Nat.ble minDeg 4 <;> cases Nat.beq minDeg 5 <;> cases Nat.ble 4 effMaxFace <;> rfl
    | 2 => cases Nat.beq minDeg 5 <;> rfl
    | _ + 3 => rfl
  | 1, 1 =>
    match q with
    | 0 => cases Nat.ble minDeg 4 <;> cases Nat.beq minDeg 5 <;> rfl
    | 1 => cases Nat.ble minDeg 4 <;> rfl
    | _ + 2 => rfl
  | 2, 0 =>
    cases Nat.beq q 0 <;> cases Nat.ble minDeg 5 <;> rfl
  | 0, 3 =>
    cases Nat.beq q 0 <;> cases Nat.ble minDeg 4 <;> rfl
  | 0, _ + 4 => rfl
  | 1, 2 | 1, 3 | 1, _ + 4 => rfl
  | 2, 1 | 2, 2 | 2, 3 | 2, _ + 4 => rfl
  | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 | _ + 3, 3 | _ + 3, _ + 4 => rfl

private theorem squanderVertexFastS7K_tbl :
    (List.range 9).all (fun t => (List.range 9).all (fun q =>
      Nat.beq (squanderVertexFastS7K t q) (squanderVertexFastK t q))) = true := by
  decide +kernel

theorem squanderVertexFastS7K_eq (t q : Nat) :
    squanderVertexFastS7K t q = squanderVertexFast t q := by
  rw [← squanderVertexFastK_eq]
  by_cases h : 8 ≤ t + q
  · unfold squanderVertexFastS7K squanderVertexFastK
    have hble : Nat.ble 8 (Nat.add t q) = true := Nat.ble_eq.mpr h
    rw [hble]
    match q, t with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7
    | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 => omega
    | 0, _ + 8 | 1, _ + 7 | 2, _ + 6 | 3, _ + 5 | 4, _ + 4 | _ + 5, _ => rfl
  · have ht : t < 9 := by omega
    have hq : q < 9 := by omega
    have h1 := List.all_eq_true.mp squanderVertexFastS7K_tbl t (List.mem_range.mpr ht)
    have h2 := List.all_eq_true.mp h1 q (List.mem_range.mpr hq)
    exact Nat.eq_of_beq_eq_true h2

private theorem minVWeightTQFastS7K_tbl :
    (List.range 6).all (fun q => (List.range 8).all (fun md =>
      Nat.beq (minVWeightTQFastS7K q md) (minVWeightTQFastK q md))) = true := by
  decide +kernel

theorem minVWeightTQFastS7K_eq_lt (q minDeg : Nat) (hmd : minDeg < 8) :
    minVWeightTQFastS7K q minDeg = minVWeightTQFast q minDeg := by
  rw [← minVWeightTQFastK_eq]
  by_cases hq : 5 ≤ q
  · unfold minVWeightTQFastS7K minVWeightTQFastK
    have hble : Nat.ble 5 q = true := Nat.ble_eq.mpr hq
    have hq0 : Nat.beq q 0 = false := by cases hb : Nat.beq q 0; rfl; have := Nat.eq_of_beq_eq_true hb; omega
    have hq1 : Nat.beq q 1 = false := by cases hb : Nat.beq q 1; rfl; have := Nat.eq_of_beq_eq_true hb; omega
    have hq2 : Nat.beq q 2 = false := by cases hb : Nat.beq q 2; rfl; have := Nat.eq_of_beq_eq_true hb; omega
    have hq3 : Nat.beq q 3 = false := by cases hb : Nat.beq q 3; rfl; have := Nat.eq_of_beq_eq_true hb; omega
    rw [hble, hq0, hq1, hq2, hq3]
  · have hq' : q < 6 := by omega
    have h1 := List.all_eq_true.mp minVWeightTQFastS7K_tbl q (List.mem_range.mpr hq')
    have h2 := List.all_eq_true.mp h1 minDeg (List.mem_range.mpr hmd)
    exact Nat.eq_of_beq_eq_true h2

theorem minVertexWeightS7K_eq (effMaxFace t q r5 r6 hOcc : Nat) :
    minVertexWeightS7K effMaxFace t q r5 r6 hOcc =
      minVertexWeightS7 effMaxFace ⟨t, q, r5, r6⟩ hOcc := by
  unfold minVertexWeightS7K minVertexWeightS7 squanderTarget
  dsimp only
  have hdeg : t + q + (r5 + r6) = t + q + r5 + r6 := by omega
  have h8 : Nat.ble 8 (Nat.add (Nat.add (Nat.add t q) (Nat.add r5 r6)) hOcc) = Nat.blt 7 (t + q + r5 + r6 + hOcc) := by
    change Nat.ble 8 (t + q + (r5 + r6) + hOcc) = _; rw [hdeg]; exact nat_ble_succ_eq_blt 7 _
  have h7 : Nat.ble 7 (Nat.add (Nat.add (Nat.add t q) (Nat.add r5 r6)) hOcc) = Nat.blt 6 (t + q + r5 + r6 + hOcc) := by
    change Nat.ble 7 (t + q + (r5 + r6) + hOcc) = _; rw [hdeg]; exact nat_ble_succ_eq_blt 6 _
  have hr0 : Nat.beq (r5 + r6) 0 = !(Nat.blt 0 (r5 + r6)) := by
    cases h1 : Nat.beq (r5 + r6) 0 <;> cases h2 : Nat.blt 0 (r5 + r6)
    · exfalso; have hne : r5 + r6 ≠ 0 := fun heq => by rw [heq] at h1; cases h1
      have := Nat.blt_eq.mpr (by omega : 0 < r5 + r6); rw [this] at h2; cases h2
    · rfl
    · rfl
    · exfalso; have := Nat.eq_of_beq_eq_true h1; have := Nat.blt_eq.mp h2; omega
  rw [h8, h7]
  have hradd : Nat.add r5 r6 = r5 + r6 := rfl
  rw [hradd]
  cases hgt7 : Nat.blt 7 (t + q + r5 + r6 + hOcc)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt8 : t + q + r5 + r6 + hOcc < 8 := by
      cases Nat.lt_or_ge (t + q + r5 + r6 + hOcc) 8 with
      | inl h => exact h
      | inr h => have := Nat.blt_eq.mpr (by omega : 7 < t + q + r5 + r6 + hOcc); rw [this] at hgt7; cases hgt7
    cases hr : Nat.beq (r5 + r6) 0
    · have hpos : Nat.blt 0 (r5 + r6) = true := by
        rw [hr0] at hr; cases hb : Nat.blt 0 (r5 + r6); rw [hb] at hr; cases hr; rfl
      simp only [hpos, Bool.true_and]
      cases hgt6 : Nat.blt 6 (t + q + r5 + r6 + hOcc)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hh : Nat.beq hOcc 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hdeg' : Nat.add (Nat.add (Nat.add t q) (r5 + r6)) hOcc = t + q + r5 + r6 + hOcc := by
            change t + q + (r5 + r6) + hOcc = _; omega
          rw [hdeg']
          exact minVWeightS7OpenK_eq effMaxFace t q r5 r6 (t + q + r5 + r6 + hOcc)
        · simp only [↓reduceIte]
          exact squanderVertexS7ExactK_eq t q r5 r6
      · rfl
    · have hzr : r5 + r6 = 0 := Nat.eq_of_beq_eq_true hr
      have hr5 : r5 = 0 := by omega
      have hr6 : r6 = 0 := by omega
      subst hr5; subst hr6
      have hnb : Nat.blt 0 (0 + 0) = false := rfl
      simp only [hnb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases hh : Nat.beq hOcc 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hdeg0 : Nat.add (Nat.add (Nat.add t q) (0 + 0)) hOcc = t + q + 0 + 0 + hOcc := rfl
        rw [hdeg0]
        unfold minVWeightS7Open
        cases hq4 : Nat.beq q 4
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact minVWeightTQFastS7K_eq_lt q _ hlt8
        · have hq : q = 4 := Nat.eq_of_beq_eq_true hq4
          subst hq
          cases Nat.beq t 0 <;> cases Nat.beq (t + 4 + 0 + 0 + hOcc) 5 <;> cases Nat.ble 5 effMaxFace <;> rfl
      · simp only [↓reduceIte]
        exact squanderVertexFastS7K_eq t q
  · rfl

theorem checkPruneKnownPfsqS7K_eq (effMaxF fsq t q r5 r6 hOcc : Nat) :
    checkPruneKnownPfsqS7K effMaxF fsq t q r5 r6 hOcc
      (Nat.add (Nat.add (Nat.mul 2058 q) (Nat.mul 4819 r5)) (Nat.mul 7120 r6)) =
      checkPruneKnownS7 effMaxF fsq ⟨t, q, r5, r6⟩ hOcc := by
  unfold checkPruneKnownPfsqS7K checkPruneKnownS7 placedFaceSq squanderTarget
  dsimp only
  rw [minVertexWeightS7K_eq]; rfl

theorem checkPruneKnownS7K_eq (effMaxF fsq t q r5 r6 hOcc : Nat) :
    checkPruneKnownS7K effMaxF fsq t q r5 r6 hOcc =
      checkPruneKnownS7 effMaxF fsq ⟨t, q, r5, r6⟩ hOcc := by
  exact checkPruneKnownPfsqS7K_eq effMaxF fsq t q r5 r6 hOcc

theorem triExcessS7K_eq (t q r5 r6 : Nat) :
    triExcessS7K t q r5 r6 = triExcessS7 ⟨t, q, r5, r6⟩ := by
  unfold triExcessS7K triExcessS7
  dsimp only
  cases Nat.beq q 0
  · rfl
  · cases Nat.beq (r5 + r6) 1
    · rfl
    · match t with
      | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

theorem tqExcessS7K_eq (t q r5 r6 : Nat) :
    tqExcessS7K t q r5 r6 = tqExcessS7 ⟨t, q, r5, r6⟩ := by
  unfold tqExcessS7K tqExcessS7
  dsimp only
  have hadd : Nat.add r5 r6 = r5 + r6 := rfl
  rw [hadd]
  generalize r5 + r6 = rs
  match t, q, rs with
  | 3, 1, 1 | 2, 2, 1 | 2, 1, 2 => rfl
  | 0, _, 0 | 0, _, 1 | 0, _, 2 | 0, _, _ + 3
  | 1, _, 0 | 1, _, 1 | 1, _, 2 | 1, _, _ + 3
  | 2, 0, 0 | 2, 0, 1 | 2, 0, 2 | 2, 0, _ + 3
  | 2, 1, 0 | 2, 1, 1 | 2, 1, _ + 3
  | 2, 2, 0 | 2, 2, 2 | 2, 2, _ + 3
  | 2, _ + 3, 0 | 2, _ + 3, 1 | 2, _ + 3, 2 | 2, _ + 3, _ + 3
  | 3, 0, 0 | 3, 0, 1 | 3, 0, 2 | 3, 0, _ + 3
  | 3, 1, 0 | 3, 1, 2 | 3, 1, _ + 3
  | 3, _ + 2, 0 | 3, _ + 2, 1 | 3, _ + 2, 2 | 3, _ + 2, _ + 3
  | _ + 4, _, 0 | _ + 4, _, 1 | _ + 4, _, 2 | _ + 4, _, _ + 3 => rfl

theorem pruneSingleVS7K_eq (maxFace : Nat) (P : PeelState) (v : Nat) :
    pruneSingleVS7K maxFace P v = pruneSingleVS7 maxFace P v := by
  unfold pruneSingleVS7K pruneSingleVS7
  cases Nat.ble P.nv v
  · dsimp only
    have hsc := singleVScanFinalsK_eq v P.finals 0 0 0 0 0
    dsimp only at hsc
    rw [← hsc, effSplitMaxFaceS7K_eq, vCountHolesAuxK_eq, checkPruneKnownS7K_eq]
    rfl
  · rfl

theorem prunePairVS7K_eq (maxFace : Nat) (P : PeelState) (u v : Nat) :
    prunePairVS7K maxFace P u v = prunePairVS7 maxFace P u v := by
  unfold prunePairVS7K prunePairVS7
  cases hu : Nat.ble P.nv u
  · cases hv : Nat.ble P.nv v
    · cases huv : Nat.beq u v
      · simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        rw [pairVScanHolesK_eq]
        cases pairVScanHoles u v P.holes 0 0 with
        | none => rfl
        | some pH =>
          have hsc := pairVScanFinalsK_eq u v P.finals 0 0 0 0 0 0 0 0 0
          rw [← hsc]
          cases pairVScanFinalsK u v P.finals 0 0 0 0 0 0 0 0 0 with
          | none => rfl
          | some pF =>
            dsimp only [Option.map, placedFaceSq, squanderTarget]
            rw [effSplitMaxFaceS7K_eq, minVertexWeightS7K_eq, minVertexWeightS7K_eq]; rfl
      · simp
    · simp
  · simp

/-! ## §2 Farkas GMP S7 & Unpackers Equivalences -/

theorem buildDualGmpS7K_eq (ds : List (Nat × Nat × Nat)) (y3 y4 yA : Nat) :
    buildDualGmpS7K ds y3 y4 yA = buildDualGmpS7 ds y3 y4 yA := by
  induction ds generalizing y3 y4 yA with
  | nil => rfl
  | cons d rest ih =>
    rcases d with ⟨kind, v, y⟩
    have hstep : buildDualGmpS7K ((kind, v, y) :: rest) y3 y4 yA =
        (let dy := Nat.shiftLeft y (Nat.mul 16 v)
         Bool.casesOn (Nat.beq kind 0)
           (Bool.casesOn (Nat.beq kind 1)
             (buildDualGmpS7K rest (Nat.add y3 dy) (Nat.add y4 dy) yA)
             (buildDualGmpS7K rest (Nat.add y3 dy) y4 yA))
           (buildDualGmpS7K rest (Nat.add y3 dy) (Nat.add y4 dy) (Nat.add yA dy))) := rfl
    have hstepS : buildDualGmpS7 ((kind, v, y) :: rest) y3 y4 yA =
        (let dy := y * pow16v v
         if Nat.beq kind 0 then buildDualGmpS7 rest (y3 + dy) (y4 + dy) (yA + dy)
         else if Nat.beq kind 1 then buildDualGmpS7 rest (y3 + dy) y4 yA
         else buildDualGmpS7 rest (y3 + dy) (y4 + dy) yA) := rfl
    rw [hstep, hstepS]; dsimp only
    rw [shiftLeft_eq_mul_shift, ← pow16v_eq_shift]
    cases Nat.beq kind 0
    · cases Nat.beq kind 1
      · exact ih _ _ _
      · exact ih _ _ _
    · exact ih _ _ _

theorem checkFinalsDualGmpS7K_eq (D y3 y4 yA : Nat) (fs : List (List Nat)) (acc : Nat) :
    checkFinalsDualGmpS7K D y3 y4 yA fs acc = checkFinalsDualGmpS7 D y3 y4 yA fs acc := by
  induction fs generalizing acc with
  | nil => rfl
  | cons f fs ih =>
    match f with
    | [a, b, c] =>
      have hstep : checkFinalsDualGmpS7K D y3 y4 yA ([a, b, c] :: fs) acc =
          Bool.casesOn (Nat.ble (Nat.add (Nat.add (getDual16K y3 a) (getDual16K y3 b)) (getDual16K y3 c)) D)
            none (checkFinalsDualGmpS7K D y3 y4 yA fs acc) := rfl
      rw [hstep]
      unfold checkFinalsDualGmpS7; dsimp only
      rw [getDual16K_eq, getDual16K_eq, getDual16K_eq, nat_ble_eq_not_blt]
      cases Nat.blt D (getDual16 y3 a + getDual16 y3 b + getDual16 y3 c)
      · exact ih acc
      · rfl
    | [a, b, c, d] =>
      have hstep : checkFinalsDualGmpS7K D y3 y4 yA ([a, b, c, d] :: fs) acc =
          (let cs := Nat.add (Nat.add (getDual16K y4 a) (getDual16K y4 b)) (Nat.add (getDual16K y4 c) (getDual16K y4 d))
           Bool.casesOn (Nat.ble cs D) none (checkFinalsDualGmpS7K D y3 y4 yA fs (Nat.add acc (Nat.mul (Nat.sub D cs) 2058)))) := rfl
      rw [hstep]
      unfold checkFinalsDualGmpS7; dsimp only
      rw [getDual16K_eq, getDual16K_eq, getDual16K_eq, getDual16K_eq]
      have hassoc : Nat.add (Nat.add (getDual16 y4 a) (getDual16 y4 b)) (Nat.add (getDual16 y4 c) (getDual16 y4 d)) =
          getDual16 y4 a + getDual16 y4 b + getDual16 y4 c + getDual16 y4 d := by
        change (getDual16 y4 a + getDual16 y4 b) + (getDual16 y4 c + getDual16 y4 d) = _; omega
      rw [hassoc, nat_ble_eq_not_blt]
      cases Nat.blt D (getDual16 y4 a + getDual16 y4 b + getDual16 y4 c + getDual16 y4 d)
      · exact ih _
      · rfl
    | [a, b, c, d, e] =>
      have hstep : checkFinalsDualGmpS7K D y3 y4 yA ([a, b, c, d, e] :: fs) acc =
          (let cs := Nat.add (Nat.add (Nat.add (getDual16K yA a) (getDual16K yA b)) (Nat.add (getDual16K yA c) (getDual16K yA d))) (getDual16K yA e)
           Bool.casesOn (Nat.ble cs D) none (checkFinalsDualGmpS7K D y3 y4 yA fs (Nat.add acc (Nat.mul (Nat.sub D cs) 4819)))) := rfl
      rw [hstep]
      unfold checkFinalsDualGmpS7; dsimp only
      rw [getDual16K_eq, getDual16K_eq, getDual16K_eq, getDual16K_eq, getDual16K_eq]
      have hassoc : Nat.add (Nat.add (Nat.add (getDual16 yA a) (getDual16 yA b)) (Nat.add (getDual16 yA c) (getDual16 yA d))) (getDual16 yA e) =
          getDual16 yA a + getDual16 yA b + getDual16 yA c + getDual16 yA d + getDual16 yA e := by
        change ((getDual16 yA a + getDual16 yA b) + (getDual16 yA c + getDual16 yA d)) + getDual16 yA e = _; omega
      rw [hassoc, nat_ble_eq_not_blt]
      cases Nat.blt D (getDual16 yA a + getDual16 yA b + getDual16 yA c + getDual16 yA d + getDual16 yA e)
      · exact ih _
      · rfl
    | [a, b, c, d, e, g] =>
      have hstep : checkFinalsDualGmpS7K D y3 y4 yA ([a, b, c, d, e, g] :: fs) acc =
          (let cs := Nat.add (Nat.add (Nat.add (getDual16K yA a) (getDual16K yA b)) (Nat.add (getDual16K yA c) (getDual16K yA d))) (Nat.add (getDual16K yA e) (getDual16K yA g))
           Bool.casesOn (Nat.ble cs D) none (checkFinalsDualGmpS7K D y3 y4 yA fs (Nat.add acc (Nat.mul (Nat.sub D cs) 7120)))) := rfl
      rw [hstep]
      unfold checkFinalsDualGmpS7; dsimp only
      rw [getDual16K_eq, getDual16K_eq, getDual16K_eq, getDual16K_eq, getDual16K_eq, getDual16K_eq]
      have hassoc : Nat.add (Nat.add (Nat.add (getDual16 yA a) (getDual16 yA b)) (Nat.add (getDual16 yA c) (getDual16 yA d))) (Nat.add (getDual16 yA e) (getDual16 yA g)) =
          getDual16 yA a + getDual16 yA b + getDual16 yA c + getDual16 yA d + getDual16 yA e + getDual16 yA g := by
        change ((getDual16 yA a + getDual16 yA b) + (getDual16 yA c + getDual16 yA d)) + (getDual16 yA e + getDual16 yA g) = _; omega
      rw [hassoc, nat_ble_eq_not_blt]
      cases Nat.blt D (getDual16 yA a + getDual16 yA b + getDual16 yA c + getDual16 yA d + getDual16 yA e + getDual16 yA g)
      · exact ih _
      · rfl
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      refine (ih _).trans ?_
      rw [listLenK_eq, squanderFaceFastK_eq]; rfl

theorem dualSumOnHoleS7K_eq (h : List Nat) (ds : List (Nat × Nat × Nat)) (acc : Nat) :
    dualSumOnHoleS7K h ds acc = dualSumOnHoleS7 h ds acc := by
  induction ds generalizing acc with
  | nil => rfl
  | cons d rest ih =>
    rcases d with ⟨kind, v, y⟩
    have hstep : dualSumOnHoleS7K h ((kind, v, y) :: rest) acc =
        Bool.casesOn (Nat.beq kind 0) (dualSumOnHoleS7K h rest acc)
          (Bool.casesOn (natContainsK v h) (dualSumOnHoleS7K h rest acc) (dualSumOnHoleS7K h rest (Nat.add acc y))) := rfl
    have hstepS : dualSumOnHoleS7 h ((kind, v, y) :: rest) acc =
        if Nat.beq kind 0 && natContains v h then dualSumOnHoleS7 h rest (acc + y)
        else dualSumOnHoleS7 h rest acc := rfl
    rw [hstep, hstepS, natContainsK_eq]
    cases Nat.beq kind 0
    · exact ih acc
    · cases natContains v h
      · exact ih acc
      · exact ih (acc + y)

theorem checkHolesDualS7K_eq (D : Nat) (duals : List (Nat × Nat × Nat)) (hs : List (List Nat)) :
    checkHolesDualS7K D duals hs = checkHolesDualS7 D duals hs := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    have hstep : checkHolesDualS7K D duals (h :: hs) =
        Bool.casesOn (Nat.ble (dualSumOnHoleS7K h duals 0) D) false (checkHolesDualS7K D duals hs) := rfl
    rw [hstep]
    unfold checkHolesDualS7; dsimp only
    rw [dualSumOnHoleS7K_eq, nat_ble_eq_not_blt]
    cases Nat.blt D (dualSumOnHoleS7 h duals 0)
    · exact ih
    · rfl

theorem sumDualRhsGmpS7K_eq (effMaxF : Nat) (P : PeelState) (vc : Nat)
    (ds : List (Nat × Nat × Nat)) (acc : Nat) :
    sumDualRhsGmpS7K effMaxF P vc ds acc = sumDualRhsGmpS7 effMaxF P vc ds acc := by
  induction ds generalizing acc with
  | nil => rfl
  | cons d rest ih =>
    rcases d with ⟨kind, v, y⟩
    have hstep : sumDualRhsGmpS7K effMaxF P vc ((kind, v, y) :: rest) acc =
        Bool.casesOn (Nat.ble P.nv v)
          (let x := Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535
           let t := Nat.land x 15
           let q := Nat.land (Nat.shiftRight x 4) 15
           let r5 := Nat.land (Nat.shiftRight x 8) 15
           let r6 := Nat.shiftRight x 12
           let h := vCountHolesAuxK v P.holes 0
           Bool.casesOn (Nat.beq kind 0)
             (Bool.casesOn (Nat.beq h 0) none
               (Bool.casesOn (Nat.beq kind 1)
                 (Bool.casesOn (Nat.beq kind 2) none (sumDualRhsGmpS7K effMaxF P vc rest (Nat.add acc (Nat.mul y (tqExcessS7K t q r5 r6)))))
                 (sumDualRhsGmpS7K effMaxF P vc rest (Nat.add acc (Nat.mul y (triExcessS7K t q r5 r6))))))
             (sumDualRhsGmpS7K effMaxF P vc rest (Nat.add acc (Nat.mul y (minVertexWeightS7K effMaxF t q r5 r6 h)))))
          none := rfl
    have hstepS : sumDualRhsGmpS7 effMaxF P vc ((kind, v, y) :: rest) acc =
        if Nat.ble P.nv v then none
        else
          let c := getVCGmp vc v
          let h := vCountHoles P v
          if Nat.beq kind 0 then
            sumDualRhsGmpS7 effMaxF P vc rest (acc + y * minVertexWeightS7 effMaxF c h)
          else if Nat.beq kind 1 then
            if Nat.beq h 0 then sumDualRhsGmpS7 effMaxF P vc rest (acc + y * triExcessS7 c) else none
          else if Nat.beq kind 2 then
            if Nat.beq h 0 then sumDualRhsGmpS7 effMaxF P vc rest (acc + y * tqExcessS7 c) else none
          else none := rfl
    rw [hstep, hstepS]; dsimp only
    cases Nat.ble P.nv v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [vCountHolesAuxK_eq, minVertexWeightS7K_eq, triExcessS7K_eq, tqExcessS7K_eq]
      have hx : Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535 = Nat.mod (Nat.div vc (pow16v v)) 65536 := by
        rw [pow16v_eq_shift, shiftRight_eq_div_shift, land_65535_eq_mod65536]
      rw [hx]
      have hvc : (⟨Nat.land (Nat.mod (Nat.div vc (pow16v v)) 65536) 15,
          Nat.land (Nat.shiftRight (Nat.mod (Nat.div vc (pow16v v)) 65536) 4) 15,
          Nat.land (Nat.shiftRight (Nat.mod (Nat.div vc (pow16v v)) 65536) 8) 15,
          Nat.shiftRight (Nat.mod (Nat.div vc (pow16v v)) 65536) 12⟩ : VCountP) = getVCGmp vc v := by
        unfold getVCGmp
        rw [land_15_eq_mod16, land_15_eq_mod16, land_15_eq_mod16,
          shiftRight_eq_div_shift, shiftRight_eq_div_shift, shiftRight_eq_div_shift]
        rfl
      rw [hvc]
      have hvh : vCountHolesAux v P.holes 0 = vCountHoles P v := rfl
      rw [hvh]
      cases Nat.beq kind 0
      · cases Nat.beq kind 1
        · cases Nat.beq kind 2
          · cases Nat.beq (vCountHoles P v) 0 <;> rfl
          · cases Nat.beq (vCountHoles P v) 0
            · rfl
            · exact ih _
        · cases Nat.beq (vCountHoles P v) 0
          · rfl
          · exact ih _
      · exact ih _
    · rfl

theorem pruneFarkasGmpS7K_eq (maxFace : Nat) (P : PeelState) (D : Nat) (duals : List (Nat × Nat × Nat)) :
    pruneFarkasGmpS7K maxFace P D duals = pruneFarkasGmpS7 maxFace P D duals := by
  unfold pruneFarkasGmpS7K pruneFarkasGmpS7
  cases Nat.beq D 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [scanFinalsGmpK_eq]
    cases scanFinalsGmp P.finals 0 0 with
    | mk fsq vc =>
      dsimp only
      rw [effSplitMaxFaceS7K_eq, sumDualRhsGmpS7K_eq]
      cases sumDualRhsGmpS7 (effSplitMaxFaceS7 maxFace fsq) P vc duals 0 with
      | none => rfl
      | some rhs0 =>
        dsimp only
        rw [buildDualGmpS7K_eq]
        cases buildDualGmpS7 duals 0 0 0 with
        | mk y3 ys =>
          rcases ys with ⟨y4, yA⟩
          dsimp only
          rw [checkFinalsDualGmpS7K_eq]
          cases checkFinalsDualGmpS7 D y3 y4 yA P.finals rhs0 with
          | none => rfl
          | some rhs =>
            dsimp only
            rw [checkHolesDualS7K_eq]
            cases checkHolesDualS7 D duals P.holes <;> rfl
  · rfl

theorem unpackMaskDualsS7K_eq (fuel v mask : Nat) :
    unpackMaskDualsS7K fuel v mask = unpackMaskDualsS7 v fuel mask := by
  induction fuel generalizing v mask with
  | zero => rfl
  | succ fuel ih =>
    have hstep : unpackMaskDualsS7K (fuel + 1) v mask =
        Bool.casesOn (Nat.beq mask 0)
          (Bool.casesOn (Nat.beq (Nat.land mask 1) 1)
            (unpackMaskDualsS7K fuel (Nat.add v 1) (Nat.shiftRight mask 1))
            ((0, v, 1) :: unpackMaskDualsS7K fuel (Nat.add v 1) (Nat.shiftRight mask 1)))
          [] := rfl
    rw [hstep]
    unfold unpackMaskDualsS7; dsimp only
    rw [land_1_eq_mod2, shiftRight_eq_div_shift]
    cases Nat.beq mask 0
    · cases Nat.beq (Nat.mod mask 2) 1
      · exact ih _ _
      · exact congrArg (List.cons (0, v, 1)) (ih _ _)
    · rfl

theorem unpackSmallDualsS7K_eq (fuel code : Nat) :
    unpackSmallDualsS7K fuel code = unpackSmallDualsS7 fuel code := by
  induction fuel generalizing code with
  | zero => rfl
  | succ fuel ih =>
    have hstep : unpackSmallDualsS7K (fuel + 1) code =
        Bool.casesOn (Nat.beq code 0)
          (let e := Nat.land code 16383
           let vk := Nat.land e 63
           let y := Nat.shiftRight e 6
           (Nat.shiftRight vk 4, Nat.land vk 15, y) :: unpackSmallDualsS7K fuel (Nat.shiftRight code 14))
          [] := rfl
    rw [hstep]
    unfold unpackSmallDualsS7; dsimp only
    rw [land_16383_eq_mod16384, land_63_eq_mod64, land_15_eq_mod16,
      shiftRight_eq_div_shift, shiftRight_eq_div_shift, shiftRight_eq_div_shift]
    cases Nat.beq code 0
    · exact congrArg (List.cons _) (ih _)
    · rfl

theorem unpackLargeDualsS7K_eq (fuel code : Nat) :
    unpackLargeDualsS7K fuel code = unpackLargeDualsS7 fuel code := by
  induction fuel generalizing code with
  | zero => rfl
  | succ fuel ih =>
    have hstep : unpackLargeDualsS7K (fuel + 1) code =
        Bool.casesOn (Nat.beq code 0)
          (let e := Nat.land code 274877906943
           let vk := Nat.land e 63
           let y := Nat.shiftRight e 6
           (Nat.shiftRight vk 4, Nat.land vk 15, y) :: unpackLargeDualsS7K fuel (Nat.shiftRight code 38))
          [] := rfl
    rw [hstep]
    unfold unpackLargeDualsS7; dsimp only
    rw [land_274877906943_eq_mod, land_63_eq_mod64, land_15_eq_mod16,
      shiftRight_eq_div_shift, shiftRight_eq_div_shift, shiftRight_eq_div_shift]
    cases Nat.beq code 0
    · exact congrArg (List.cons _) (ih _)
    · rfl

/-! ## §4 Pure Arithmetic & `CheckerSpec` Helpers Shared With `SoundS7AKernel` -/

theorem mem_appendFast_iff {α : Type} {x : α} {a b : List α} :
    x ∈ appendFast a b ↔ x ∈ a ∨ x ∈ b := by
  induction a with
  | nil => simp [appendFast]
  | cons y ys ih =>
    change x ∈ y :: appendFast ys b ↔ x ∈ y :: ys ∨ x ∈ b
    simp [ih, or_assoc]

theorem appendFast_nil_s7 {α : Type} (xs : List α) : appendFast xs [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

theorem testBit_lor_nat (a b i : Nat) :
    Nat.testBit (Nat.lor a b) i = (Nat.testBit a i || Nat.testBit b i) := by
  change (a ||| b).testBit i = (a.testBit i || b.testBit i)
  exact Nat.testBit_or a b i

theorem lor_assoc_nat (a b c : Nat) : Nat.lor (Nat.lor a b) c = Nat.lor a (Nat.lor b c) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_lor_nat, testBit_lor_nat, testBit_lor_nat, testBit_lor_nat, Bool.or_assoc]

/-- Require distinct vertex indices below sixteen on faces of sizes three through six. -/
def AllFacesValid36 : List (List Nat) → Prop
  | [] => True
  | f :: fs => 3 ≤ f.length ∧ f.length ≤ 6 ∧ (∀ v ∈ f, v < 16) ∧ f.Nodup ∧ AllFacesValid36 fs

theorem allFacesValid36_append {a b : List (List Nat)} :
    AllFacesValid36 (a ++ b) ↔ AllFacesValid36 a ∧ AllFacesValid36 b := by
  induction a with
  | nil => simp [AllFacesValid36]
  | cons x xs ih =>
    change (3 ≤ x.length ∧ x.length ≤ 6 ∧ (∀ v ∈ x, v < 16) ∧ x.Nodup ∧ AllFacesValid36 (xs ++ b)) ↔ _
    rw [ih]; exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩,
      fun ⟨⟨h1, h2, h3, h4, h5⟩, hb⟩ => ⟨h1, h2, h3, h4, h5, hb⟩⟩

private theorem scanFinalsGmp_other_step (f : List Nat) (fs : List (List Nat)) (fsq acc : Nat)
    (hnot : ¬(3 ≤ f.length ∧ f.length ≤ 6)) :
    scanFinalsGmp (f :: fs) fsq acc = scanFinalsGmp fs (fsq + squanderFaceFast (listLenAux f 0)) acc := by
  rcases f with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · exact absurd (show 3 ≤ 3 ∧ 3 ≤ 6 from ⟨by decide, by decide⟩) hnot
  · exact absurd (show 3 ≤ 4 ∧ 4 ≤ 6 from ⟨by decide, by decide⟩) hnot
  · exact absurd (show 3 ≤ 5 ∧ 5 ≤ 6 from ⟨by decide, by decide⟩) hnot
  · exact absurd (show 3 ≤ 6 ∧ 6 ≤ 6 from ⟨by decide, by decide⟩) hnot
  · rfl

theorem scanFinalsGmp_step_add (fs : List (List Nat)) (fsq acc df dv : Nat) :
    scanFinalsGmp fs (fsq + df) (acc + dv) =
      ((scanFinalsGmp fs fsq acc).1 + df, (scanFinalsGmp fs fsq acc).2 + dv) := by
  induction fs generalizing fsq acc with
  | nil => rfl
  | cons f rest ih =>
    by_cases h36 : 3 ≤ f.length ∧ f.length ≤ 6
    · rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩
      · simp at h36
      · simp at h36
      · simp at h36
      · have ha : (acc + dv) + pow16v a + pow16v b + pow16v c = (acc + pow16v a + pow16v b + pow16v c) + dv := by omega
        change scanFinalsGmp rest (fsq + df) ((acc + dv) + pow16v a + pow16v b + pow16v c) = _
        rw [ha, ih]; rfl
      · have hf : (fsq + df) + 2058 = (fsq + 2058) + df := by omega
        have ha : (acc + dv) + 16 * (pow16v a + pow16v b + pow16v c + pow16v d) =
            (acc + 16 * (pow16v a + pow16v b + pow16v c + pow16v d)) + dv := by omega
        change scanFinalsGmp rest ((fsq + df) + 2058) ((acc + dv) + 16 * (pow16v a + pow16v b + pow16v c + pow16v d)) = _
        rw [hf, ha, ih]; rfl
      · have hf : (fsq + df) + 4819 = (fsq + 4819) + df := by omega
        have ha : (acc + dv) + 256 * (pow16v a + pow16v b + pow16v c + pow16v d + pow16v e) =
            (acc + 256 * (pow16v a + pow16v b + pow16v c + pow16v d + pow16v e)) + dv := by omega
        change scanFinalsGmp rest ((fsq + df) + 4819) ((acc + dv) + 256 * (pow16v a + pow16v b + pow16v c + pow16v d + pow16v e)) = _
        rw [hf, ha, ih]; rfl
      · have hf : (fsq + df) + 7120 = (fsq + 7120) + df := by omega
        have ha : (acc + dv) + 4096 * (pow16v a + pow16v b + pow16v c + pow16v d + pow16v e + pow16v g) =
            (acc + 4096 * (pow16v a + pow16v b + pow16v c + pow16v d + pow16v e + pow16v g)) + dv := by omega
        change scanFinalsGmp rest ((fsq + df) + 7120) ((acc + dv) + 4096 * (pow16v a + pow16v b + pow16v c + pow16v d + pow16v e + pow16v g)) = _
        rw [hf, ha, ih]; rfl
      · simp at h36
    · rw [scanFinalsGmp_other_step f rest _ _ h36, scanFinalsGmp_other_step f rest _ _ h36]
      have hf : (fsq + df) + squanderFaceFast (listLenAux f 0) = (fsq + squanderFaceFast (listLenAux f 0)) + df := by omega
      rw [hf, ih]

private theorem faceSqSumAux_other_step (f : List Nat) (fs : List (List Nat)) (acc : Nat)
    (hnot : ¬(3 ≤ f.length ∧ f.length ≤ 6)) :
    faceSqSumAux (f :: fs) acc = faceSqSumAux fs (acc + squanderFaceFast (listLenAux f 0)) := by
  rcases f with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · exact absurd (show 3 ≤ 3 ∧ 3 ≤ 6 from ⟨by decide, by decide⟩) hnot
  · exact absurd (show 3 ≤ 4 ∧ 4 ≤ 6 from ⟨by decide, by decide⟩) hnot
  · exact absurd (show 3 ≤ 5 ∧ 5 ≤ 6 from ⟨by decide, by decide⟩) hnot
  · exact absurd (show 3 ≤ 6 ∧ 6 ≤ 6 from ⟨by decide, by decide⟩) hnot
  · rfl

theorem faceSqSumAux_add (fs : List (List Nat)) (acc d : Nat) :
    faceSqSumAux fs (acc + d) = faceSqSumAux fs acc + d := by
  induction fs generalizing acc with
  | nil => rfl
  | cons f rest ih =>
    by_cases h36 : 3 ≤ f.length ∧ f.length ≤ 6
    · rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d1, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩
      · simp at h36
      · simp at h36
      · simp at h36
      · exact ih acc
      · have h : (acc + d) + 2058 = (acc + 2058) + d := by omega
        change faceSqSumAux rest ((acc + d) + 2058) = _; rw [h, ih]; rfl
      · have h : (acc + d) + 4819 = (acc + 4819) + d := by omega
        change faceSqSumAux rest ((acc + d) + 4819) = _; rw [h, ih]; rfl
      · have h : (acc + d) + 7120 = (acc + 7120) + d := by omega
        change faceSqSumAux rest ((acc + d) + 7120) = _; rw [h, ih]; rfl
      · simp at h36
    · rw [faceSqSumAux_other_step f rest _ h36, faceSqSumAux_other_step f rest _ h36]
      have h : (acc + d) + squanderFaceFast (listLenAux f 0) = (acc + squanderFaceFast (listLenAux f 0)) + d := by omega
      rw [h, ih]

theorem buildAdjGmp_acc_lor (fs : List (List Nat)) (m0 m1 : Nat) :
    buildAdjGmp fs (Nat.lor m0 m1) = Nat.lor m0 (buildAdjGmp fs m1) := by
  induction fs generalizing m0 m1 with
  | nil => rfl
  | cons f rest ih =>
    have hstep : ∀ (x : Nat), buildAdjGmp rest (Nat.lor (Nat.lor m0 m1) x) = Nat.lor m0 (buildAdjGmp rest (Nat.lor m1 x)) := by
      intro x; rw [lor_assoc_nat]; exact ih m0 (Nat.lor m1 x)
    rcases f with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩ <;>
      first | exact hstep _ | exact ih m0 m1

theorem nibble_add_pow2 (vc idx j : Nat) (hidx : idx < 64) (hlt : (vc / 2 ^ (4 * idx)) % 16 < 15) (hv : vc < 2 ^ 256) :
    vc + 2 ^ (4 * idx) < 2 ^ 256 ∧
    ((vc + 2 ^ (4 * idx)) / 2 ^ (4 * j)) % 16 =
      if j = idx then (vc / 2 ^ (4 * idx)) % 16 + 1 else (vc / 2 ^ (4 * j)) % 16 := by
  have h16 : (16 : Nat) = 2 ^ 4 := rfl
  have hp_idx : 2 ^ (4 * (idx + 1)) = 16 * 2 ^ (4 * idx) := by
    rw [show 4 * (idx + 1) = 4 + 4 * idx from by omega, Nat.pow_add, h16]
  have hrem_lt : vc % 2 ^ (4 * (idx + 1)) + 2 ^ (4 * idx) < 2 ^ (4 * (idx + 1)) := by
    have hq : (vc % 2 ^ (4 * (idx + 1))) / 2 ^ (4 * idx) = (vc / 2 ^ (4 * idx)) % 16 := by
      rw [hp_idx, Nat.mul_comm, Nat.mod_mul_right_div_self]
    have hdm := Nat.div_add_mod (vc % 2 ^ (4 * (idx + 1))) (2 ^ (4 * idx))
    have hm := Nat.mod_lt (vc % 2 ^ (4 * (idx + 1))) (Nat.two_pow_pos (4 * idx))
    rw [hq, Nat.mul_comm] at hdm
    have hle : (vc / 2 ^ (4 * idx)) % 16 ≤ 14 := by omega
    have hbound : ((vc / 2 ^ (4 * idx)) % 16) * 2 ^ (4 * idx) ≤ 14 * 2 ^ (4 * idx) := Nat.mul_le_mul_right _ hle
    have hlt_rhs : ((vc / 2 ^ (4 * idx)) % 16) * 2 ^ (4 * idx) + (vc % 2 ^ (4 * (idx + 1))) % 2 ^ (4 * idx) + 2 ^ (4 * idx) <
        16 * 2 ^ (4 * idx) := by omega
    rw [hdm, ← hp_idx] at hlt_rhs
    exact hlt_rhs
  refine ⟨?_, ?_⟩
  · have hsp : vc + 2 ^ (4 * idx) = (vc % 2 ^ (4 * (idx + 1)) + 2 ^ (4 * idx)) + 2 ^ (4 * (idx + 1)) * (vc / 2 ^ (4 * (idx + 1))) := by
      have := Nat.div_add_mod vc (2 ^ (4 * (idx + 1))); omega
    have hq_lt : vc / 2 ^ (4 * (idx + 1)) < 2 ^ (256 - 4 * (idx + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      have : 256 - 4 * (idx + 1) + 4 * (idx + 1) = 256 := by omega
      rw [this]; exact hv
    have h256 : 2 ^ 256 = 2 ^ (4 * (idx + 1)) * 2 ^ (256 - 4 * (idx + 1)) := by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    rw [hsp, h256]
    have hrem_lt' : vc % 2 ^ (4 * idx + 4) + 2 ^ (4 * idx) < 2 ^ (4 * idx + 4) := hrem_lt
    have h1 : vc % 2 ^ (4 * idx + 4) + 2 ^ (4 * idx) + 2 ^ (4 * idx + 4) * (vc / 2 ^ (4 * idx + 4)) <
        2 ^ (4 * idx + 4) * (vc / 2 ^ (4 * idx + 4) + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm _ (2 ^ (4 * idx + 4))]; exact Nat.add_lt_add_right hrem_lt' _
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ hq_lt)
  · cases Nat.lt_trichotomy j idx with
    | inl hji =>
      simp only [show ¬(j = idx) from by omega, ↓reduceIte]
      have hpow : 2 ^ (4 * idx) = 16 * 2 ^ (4 * (idx - j - 1)) * 2 ^ (4 * j) := by
        have hexp : 4 * idx = 4 + 4 * (idx - j - 1) + 4 * j := by omega
        rw [congrArg (2 ^ ·) hexp, Nat.pow_add, Nat.pow_add, h16]
      rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos (4 * j)), Nat.add_mul_mod_self_left]
    | inr hge =>
      rcases hge with rfl | hij
      · simp only [↓reduceIte]
        rw [show vc + 2 ^ (4 * j) = vc + 1 * 2 ^ (4 * j) from by rw [Nat.one_mul],
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos (4 * j)), Nat.add_mod,
          Nat.mod_eq_of_lt (by decide : 1 < 16), Nat.mod_eq_of_lt (by omega)]
      · simp only [show ¬(j = idx) from by omega, ↓reduceIte]
        have hdiv_x1 : (vc + 2 ^ (4 * idx)) / 2 ^ (4 * (idx + 1)) = vc / 2 ^ (4 * (idx + 1)) := by
          have hsp : vc + 2 ^ (4 * idx) = (vc % 2 ^ (4 * (idx + 1)) + 2 ^ (4 * idx)) + 2 ^ (4 * (idx + 1)) * (vc / 2 ^ (4 * (idx + 1))) := by
            have := Nat.div_add_mod vc (2 ^ (4 * (idx + 1))); omega
          rw [hsp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
        have hpow : 2 ^ (4 * j) = 2 ^ (4 * (idx + 1)) * 2 ^ (4 * (j - (idx + 1))) := by
          rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_x1]

/-- Increment the vertex incidence count selected by the face-size code. -/
def addKVCount (k : Nat) (c : VCountP) : VCountP :=
  match k with
  | 0 => ⟨c.t + 1, c.q, c.r5, c.r6⟩
  | 1 => ⟨c.t, c.q + 1, c.r5, c.r6⟩
  | 2 => ⟨c.t, c.q, c.r5 + 1, c.r6⟩
  | _ => ⟨c.t, c.q, c.r5, c.r6 + 1⟩

theorem getVCGmp_nibble (vc w : Nat) :
    getVCGmp vc w =
      ⟨(vc / 2 ^ (4 * (4 * w))) % 16, (vc / 2 ^ (4 * (4 * w + 1))) % 16,
       (vc / 2 ^ (4 * (4 * w + 2))) % 16, (vc / 2 ^ (4 * (4 * w + 3))) % 16⟩ := by
  unfold getVCGmp; dsimp only
  rw [pow16v_eq_shift, nat_shiftLeft_eq, Nat.one_mul]
  have h0 : ((vc / 2 ^ (16 * w)) % 65536) % 16 = (vc / 2 ^ (4 * (4 * w))) % 16 := by
    rw [show (65536 : Nat) = 16 * 4096 from rfl, Nat.mod_mul_right_mod, show 16 * w = 4 * (4 * w) from by omega]
  have h1 : ((vc / 2 ^ (16 * w)) % 65536) / 16 % 16 = (vc / 2 ^ (4 * (4 * w + 1))) % 16 := by
    rw [show (65536 : Nat) = 16 * (16 * 256) from rfl, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod,
      Nat.div_div_eq_div_mul, show 2 ^ (16 * w) * 16 = 2 ^ (4 * (4 * w + 1)) from by
        rw [show 4 * (4 * w + 1) = 16 * w + 4 from by omega, Nat.pow_add]]
  have h2 : ((vc / 2 ^ (16 * w)) % 65536) / 256 % 16 = (vc / 2 ^ (4 * (4 * w + 2))) % 16 := by
    rw [show (65536 : Nat) = 256 * (16 * 16) from rfl, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod,
      Nat.div_div_eq_div_mul, show 2 ^ (16 * w) * 256 = 2 ^ (4 * (4 * w + 2)) from by
        rw [show 4 * (4 * w + 2) = 16 * w + 8 from by omega, Nat.pow_add]]
  have h3 : ((vc / 2 ^ (16 * w)) % 65536) / 4096 = (vc / 2 ^ (4 * (4 * w + 3))) % 16 := by
    rw [show (65536 : Nat) = 4096 * 16 from rfl, Nat.mod_mul_right_div_self,
      Nat.div_div_eq_div_mul, show 2 ^ (16 * w) * 4096 = 2 ^ (4 * (4 * w + 3)) from by
        rw [show 4 * (4 * w + 3) = 16 * w + 12 from by omega, Nat.pow_add]]
  change VCountP.mk ((vc / 2 ^ (16 * w)) % 65536 % 16) ((vc / 2 ^ (16 * w)) % 65536 / 16 % 16)
    ((vc / 2 ^ (16 * w)) % 65536 / 256 % 16) ((vc / 2 ^ (16 * w)) % 65536 / 4096) = _
  rw [h0, h1, h2, h3]

theorem addFaceVerts_vc_ok (vs : List Nat) (k vc : Nat) (hk : k < 4)
    (h16 : ∀ v ∈ vs, v < 16) (hnd : vs.Nodup) (hv : vc < 2 ^ 256)
    (hlt : ∀ v ∈ vs, (vc / 2 ^ (16 * v + 4 * k)) % 16 < 15) :
    let vc' := vc + (vs.map (fun v => 2 ^ (16 * v + 4 * k))).sum
    vc' < 2 ^ 256 ∧
    (∀ w, getVCGmp vc' w = if w ∈ vs then addKVCount k (getVCGmp vc w) else getVCGmp vc w) := by
  induction vs generalizing vc with
  | nil => exact ⟨hv, fun w => by simp⟩
  | cons v rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hv_not, hnd'⟩
    have hv16 : v < 16 := h16 v List.mem_cons_self
    have hvlt : (vc / 2 ^ (4 * (4 * v + k))) % 16 < 15 := by
      rw [show 4 * (4 * v + k) = 16 * v + 4 * k from by omega]
      exact hlt v List.mem_cons_self
    have hstep := fun j => nibble_add_pow2 vc (4 * v + k) j (by omega) hvlt hv
    have hvc1 : vc + 2 ^ (16 * v + 4 * k) < 2 ^ 256 := by
      rw [show 16 * v + 4 * k = 4 * (4 * v + k) from by omega]; exact (hstep 0).1
    have hlt' : ∀ u ∈ rest, ((vc + 2 ^ (16 * v + 4 * k)) / 2 ^ (16 * u + 4 * k)) % 16 < 15 := by
      intro u hu
      have hne : u ≠ v := fun heq => hv_not (heq ▸ hu)
      have hn := (hstep (4 * u + k)).2
      simp only [show ¬(4 * u + k = 4 * v + k) from by omega, ↓reduceIte,
        show 4 * (4 * v + k) = 16 * v + 4 * k from by omega,
        show 4 * (4 * u + k) = 16 * u + 4 * k from by omega] at hn
      rw [hn]; exact hlt u (List.mem_cons_of_mem _ hu)
    have hrec := ih (vc + 2 ^ (16 * v + 4 * k)) (fun u hu => h16 u (List.mem_cons_of_mem _ hu)) hnd' hvc1 hlt'
    dsimp only at hrec ⊢
    have hsum : vc + (2 ^ (16 * v + 4 * k) + (rest.map (fun v => 2 ^ (16 * v + 4 * k))).sum) =
        (vc + 2 ^ (16 * v + 4 * k)) + (rest.map (fun v => 2 ^ (16 * v + 4 * k))).sum := by omega
    rw [List.map_cons, List.sum_cons, hsum]
    refine ⟨hrec.1, fun w => ?_⟩
    rw [hrec.2 w]
    have hvc1_g : getVCGmp (vc + 2 ^ (16 * v + 4 * k)) w =
        if w = v then addKVCount k (getVCGmp vc w) else getVCGmp vc w := by
      rw [getVCGmp_nibble, getVCGmp_nibble, show 16 * v + 4 * k = 4 * (4 * v + k) from by omega]
      by_cases hwv : w = v
      · subst hwv; simp only [↓reduceIte]
        have h0 := (hstep (4 * w)).2; have h1 := (hstep (4 * w + 1)).2
        have h2 := (hstep (4 * w + 2)).2; have h3 := (hstep (4 * w + 3)).2
        match k with
        | 0 =>
          simp only [Nat.add_zero, ↓reduceIte, show ¬(4 * w + 1 = 4 * w) from by omega,
            show ¬(4 * w + 2 = 4 * w) from by omega, show ¬(4 * w + 3 = 4 * w) from by omega] at h0 h1 h2 h3
          simp [addKVCount, h0, h1, h2, h3]
        | 1 =>
          simp only [↓reduceIte, show ¬(4 * w = 4 * w + 1) from by omega,
            show ¬(4 * w + 2 = 4 * w + 1) from by omega, show ¬(4 * w + 3 = 4 * w + 1) from by omega] at h0 h1 h2 h3
          simp [addKVCount, h0, h1, h2, h3]
        | 2 =>
          simp only [↓reduceIte, show ¬(4 * w = 4 * w + 2) from by omega,
            show ¬(4 * w + 1 = 4 * w + 2) from by omega, show ¬(4 * w + 3 = 4 * w + 2) from by omega] at h0 h1 h2 h3
          simp [addKVCount, h0, h1, h2, h3]
        | 3 =>
          simp only [↓reduceIte, show ¬(4 * w = 4 * w + 3) from by omega,
            show ¬(4 * w + 1 = 4 * w + 3) from by omega, show ¬(4 * w + 2 = 4 * w + 3) from by omega] at h0 h1 h2 h3
          simp [addKVCount, h0, h1, h2, h3]
        | _ + 4 => omega
      · simp only [show ¬(w = v) from hwv, ↓reduceIte]
        have h0 := (hstep (4 * w)).2; have h1 := (hstep (4 * w + 1)).2
        have h2 := (hstep (4 * w + 2)).2; have h3 := (hstep (4 * w + 3)).2
        simp only [show ¬(4 * w = 4 * v + k) from by omega, show ¬(4 * w + 1 = 4 * v + k) from by omega,
          show ¬(4 * w + 2 = 4 * v + k) from by omega, show ¬(4 * w + 3 = 4 * v + k) from by omega, ↓reduceIte] at h0 h1 h2 h3
        rw [h0, h1, h2, h3]
    rw [hvc1_g]
    by_cases hwv : w = v
    · subst hwv; simp [hv_not]
    · simp [hwv]

theorem vCountFinalsAux_step_add (v : Nat) (fs : List (List Nat)) (t q r5 r6 dt dq dr5 dr6 : Nat) :
    vCountFinalsAux v fs (t + dt) (q + dq) (r5 + dr5) (r6 + dr6) =
      let c := vCountFinalsAux v fs t q r5 r6
      ⟨c.t + dt, c.q + dq, c.r5 + dr5, c.r6 + dr6⟩ := by
  induction fs generalizing t q r5 r6 with
  | nil => rfl
  | cons f rest ih =>
    have h4 : ∀ (c : Bool) (ft fq fr5 fr6 : Nat),
        (if c = true then vCountFinalsAux v rest (t + dt + ft) (q + dq + fq) (r5 + dr5 + fr5) (r6 + dr6 + fr6)
         else vCountFinalsAux v rest (t + dt) (q + dq) (r5 + dr5) (r6 + dr6)) =
        let res := if c = true then vCountFinalsAux v rest (t + ft) (q + fq) (r5 + fr5) (r6 + fr6)
                   else vCountFinalsAux v rest t q r5 r6
        VCountP.mk (res.t + dt) (res.q + dq) (res.r5 + dr5) (res.r6 + dr6) := by
      intro c ft fq fr5 fr6; cases c
      · exact ih t q r5 r6
      · have h1 := ih (t + ft) (q + fq) (r5 + fr5) (r6 + fr6)
        have ha1 : t + dt + ft = t + ft + dt := by omega
        have ha2 : q + dq + fq = q + fq + dq := by omega
        have ha3 : r5 + dr5 + fr5 = r5 + fr5 + dr5 := by omega
        have ha4 : r6 + dr6 + fr6 = r6 + fr6 + dr6 := by omega
        rw [ha1, ha2, ha3, ha4]; exact h1
    rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | ⟨h, tl⟩⟩⟩⟩⟩⟩⟩
    · exact ih t q r5 r6
    · exact h4 (natContains v [a]) 0 0 0 0
    · exact h4 (natContains v [a, b]) 0 0 0 0
    · exact h4 (Nat.beq v a || Nat.beq v b || Nat.beq v c) 1 0 0 0
    · exact h4 (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d) 0 1 0 0
    · exact h4 (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e) 0 0 1 0
    · exact h4 (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e || Nat.beq v g) 0 0 0 1
    · have hlen : 7 ≤ listLenAux (a :: b :: c :: d :: e :: g :: h :: tl) 0 := by
        have aux : ∀ (l : List Nat) (acc : Nat), acc ≤ listLenAux l acc := by
          intro l; induction l with
          | nil => intro acc; exact Nat.le_refl acc
          | cons _ _ ihl => intro acc; exact Nat.le_trans (Nat.le_succ acc) (ihl (acc + 1))
        exact aux tl 7
      unfold vCountFinalsAux; dsimp only
      have h5 : ∀ (k : Nat), 7 ≤ k →
          (if natContains v (a :: b :: c :: d :: e :: g :: h :: tl) = true then
            match k with
            | 3 => vCountFinalsAux v rest (t + dt + 1) (q + dq) (r5 + dr5) (r6 + dr6)
            | 4 => vCountFinalsAux v rest (t + dt) (q + dq + 1) (r5 + dr5) (r6 + dr6)
            | 5 => vCountFinalsAux v rest (t + dt) (q + dq) (r5 + dr5 + 1) (r6 + dr6)
            | 6 => vCountFinalsAux v rest (t + dt) (q + dq) (r5 + dr5) (r6 + dr6 + 1)
            | _ => vCountFinalsAux v rest (t + dt) (q + dq) (r5 + dr5) (r6 + dr6)
           else vCountFinalsAux v rest (t + dt) (q + dq) (r5 + dr5) (r6 + dr6)) =
          let res :=
            if natContains v (a :: b :: c :: d :: e :: g :: h :: tl) = true then
              match k with
              | 3 => vCountFinalsAux v rest (t + 1) q r5 r6
              | 4 => vCountFinalsAux v rest t (q + 1) r5 r6
              | 5 => vCountFinalsAux v rest t q (r5 + 1) r6
              | 6 => vCountFinalsAux v rest t q r5 (r6 + 1)
              | _ => vCountFinalsAux v rest t q r5 r6
            else vCountFinalsAux v rest t q r5 r6
          VCountP.mk (res.t + dt) (res.q + dq) (res.r5 + dr5) (res.r6 + dr6) := by
        intro k hk7
        rcases k with _ | _ | _ | _ | _ | _ | _ | m
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · exact h4 (natContains v (a :: b :: c :: d :: e :: g :: h :: tl)) 0 0 0 0
      exact h5 _ hlen

theorem testBit_add_two_pow_of_false (mask x y : Nat) (h : Nat.testBit mask x = false) :
    Nat.testBit (mask + 2 ^ x) y = (Nat.testBit mask y || decide (y = x)) := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hm0 : (mask / 2 ^ x) % 2 = 0 := by
    cases hmod : (mask / 2 ^ x) % 2 with
    | zero => rfl
    | succ k =>
      have hlt : (mask / 2 ^ x) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hk : k = 0 := by omega
      subst hk; rw [hmod] at h; cases h
  cases Nat.lt_trichotomy y x with
  | inl hyx =>
    have hne : decide (y = x) = false := decide_eq_false (by omega)
    have hpow : 2 ^ x = 2 * 2 ^ (x - y - 1) * 2 ^ y := by
      have hexp : x = 1 + (x - y - 1) + y := by omega
      have h2 := congrArg (2 ^ ·) hexp
      rw [h2, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    have hdiv : (mask + 2 ^ x) / 2 ^ y = mask / 2 ^ y + 2 * 2 ^ (x - y - 1) := by
      rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos y)]
    rw [hne, Bool.or_false, hdiv, Nat.add_mul_mod_self_left]
  | inr hge =>
    rcases hge with rfl | hxy
    · have hdiv : (mask + 2 ^ y) / 2 ^ y = mask / 2 ^ y + 1 := by
        rw [show mask + 2 ^ y = mask + 1 * 2 ^ y from by rw [Nat.one_mul],
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos y)]
      have hdy : decide (y = y) = true := decide_eq_true rfl
      rw [hdy, Bool.or_true, hdiv, Nat.add_mod, hm0]; rfl
    · have hne : decide (y = x) = false := decide_eq_false (by omega)
      have hrem_lt : mask % 2 ^ (x + 1) < 2 ^ x := by
        have hdm := Nat.div_add_mod mask (2 ^ (x + 1))
        have hq : mask % 2 ^ (x + 1) / 2 ^ x = (mask / 2 ^ x) % 2 := by
          have : 2 ^ (x + 1) = 2 ^ x * 2 := Nat.pow_succ 2 x
          rw [this, Nat.mod_mul_right_div_self]
        rw [hm0] at hq
        have hdm2 := Nat.div_add_mod (mask % 2 ^ (x + 1)) (2 ^ x)
        rw [hq, Nat.mul_zero, Nat.zero_add] at hdm2
        rw [← hdm2]
        exact Nat.mod_lt _ (Nat.two_pow_pos x)
      have hsum_lt : mask % 2 ^ (x + 1) + 2 ^ x < 2 ^ (x + 1) := by
        rw [Nat.pow_succ 2 x] at *; omega
      have hdiv_x1 : (mask + 2 ^ x) / 2 ^ (x + 1) = mask / 2 ^ (x + 1) := by
        have hsp : mask + 2 ^ x = (mask % 2 ^ (x + 1) + 2 ^ x) + 2 ^ (x + 1) * (mask / 2 ^ (x + 1)) := by
          have := Nat.div_add_mod mask (2 ^ (x + 1))
          omega
        rw [hsp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (x + 1)), Nat.div_eq_of_lt hsum_lt, Nat.zero_add]
      have hpow : 2 ^ y = 2 ^ (x + 1) * 2 ^ (y - (x + 1)) := by
        have := congrArg (2 ^ ·) (show y = (x + 1) + (y - (x + 1)) by omega)
        rw [this, Nat.pow_add]
      rw [hne, Bool.or_false, hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_x1]

theorem unpackNibbles4_len (n code : Nat) : (unpackNibbles4 n code).length = n := by
  induction n generalizing code with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) (ih (code / 16))

theorem listLenAux_eq_len {α : Type} (xs : List α) (acc : Nat) :
    listLenAux xs acc = acc + xs.length := by
  induction xs generalizing acc with
  | nil => simp [listLenAux]
  | cons _ _ ih => simp [listLenAux, ih]; omega

theorem natGet_unpackNibbles4 (n code i : Nat) (hcode : code < 2 ^ (4 * n)) :
    natGet (unpackNibbles4 n code) i = permBitsGet code i := by
  induction n generalizing code i with
  | zero =>
    have hc0 : code = 0 := by omega
    subst hc0; unfold unpackNibbles4 natGet permBitsGet
    rw [pow4v_eq_shift, nat_shiftLeft_eq, Nat.one_mul]
    change 0 = (Nat.div 0 (2 ^ (4 * i))).mod 16
    have hz : Nat.div 0 (2 ^ (4 * i)) = 0 := Nat.zero_div _
    rw [hz]
  | succ k ih =>
    cases i with
    | zero =>
      unfold unpackNibbles4 natGet permBitsGet
      rw [pow4v_eq_shift, nat_shiftLeft_eq, Nat.one_mul]
      change code.mod 16 = (code.div (2 ^ (4 * 0))).mod 16
      have hmul : 4 * 0 = 0 := rfl
      have hpow : 2 ^ 0 = 1 := rfl
      have hd1 : code.div 1 = code := Nat.div_one code
      rw [hmul, hpow, hd1]
    | succ i' =>
      have hc' : code / 16 < 2 ^ (4 * k) := by
        rw [Nat.div_lt_iff_lt_mul (by decide), show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]
        have : 4 * k + 4 = 4 * (k + 1) := by omega
        rw [this]; exact hcode
      have h1 := ih (code / 16) i' hc'
      change natGet (unpackNibbles4 k (code / 16)) i' = _
      rw [h1]
      unfold permBitsGet
      rw [pow4v_eq_shift, pow4v_eq_shift, nat_shiftLeft_eq, nat_shiftLeft_eq, Nat.one_mul, Nat.one_mul]
      change ((code / 16) / 2 ^ (4 * i')) % 16 = (code / 2 ^ (4 * (i' + 1))) % 16
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 16 (2 ^ (4 * i'))]
      congr 2; rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]
      exact congrArg (2 ^ ·) (by omega)

theorem checkFacesMapBits_imp_checkFacesMap (n permBits : Nat) (hcode : permBits < 2 ^ (4 * n))
    (fs2 : List (List Nat)) (mir : Bool) (fs1 : List (List Nat)) (idxs : List Nat)
    (h : checkFacesMapBits permBits fs2 mir fs1 idxs = true) :
    checkFacesMap (unpackNibbles4 n permBits) fs2 mir fs1 idxs = true := by
  induction fs1 generalizing idxs with
  | nil => cases idxs with | nil => rfl | cons _ _ => cases h
  | cons f1 rest1 ih =>
    cases idxs with
    | nil => cases h
    | cons idx restIdx =>
      unfold checkFacesMapBits at h
      unfold checkFacesMap
      cases hget : listGetOpt fs2 idx with
      | none => rw [hget] at h; cases h
      | some f2 =>
        rw [hget] at h; dsimp only at h ⊢
        have hmap : mapPermBits permBits f1 = mapNatGet (unpackNibbles4 n permBits) f1 := by
          suffices htail : ∀ (l : List Nat), mapPermBits permBits l = mapNatGet (unpackNibbles4 n permBits) l from htail f1
          intro l
          induction l with
          | nil => rfl
          | cons v vs ihv =>
            match vs with
            | [] =>
              change permBitsGet permBits v :: [] = natGet (unpackNibbles4 n permBits) v :: []
              rw [natGet_unpackNibbles4 n permBits v hcode]
            | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] =>
              simp only [mapPermBits, mapNatGet, natGet_unpackNibbles4 n permBits _ hcode]
            | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
              change permBitsGet permBits v :: mapPermBits permBits _ =
                natGet (unpackNibbles4 n permBits) v :: mapNatGet (unpackNibbles4 n permBits) _
              rw [natGet_unpackNibbles4 n permBits v hcode, ihv]
        rw [hmap] at h
        cases hrot : isRotEqFast (mapNatGet (unpackNibbles4 n permBits) f1) (if mir = true then revFast f2 else f2)
        · rw [hrot] at h; cases h
        · rw [hrot] at h
          rw [isRotEqFast_imp_isRotEq _ _ hrot]
          exact ih restIdx h

theorem faceSqSum_eq_scanFinalsGmp (fs : List (List Nat)) (fsq acc : Nat) :
    (scanFinalsGmp fs fsq acc).1 = faceSqSumAux fs fsq := by
  induction fs generalizing fsq acc with
  | nil => rfl
  | cons f rest ih =>
    rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | ⟨h, tl⟩⟩⟩⟩⟩⟩⟩ <;>
      exact ih _ _

theorem pairVScanFinals_eq_of_noBoth (u v : Nat) (fs : List (List Nat))
    (h36 : AllFacesValid36 fs) (hnb : ∀ f ∈ fs, ¬(u ∈ f ∧ v ∈ f))
    (fsq tu qu r5u r6u tv qv r5v r6v : Nat) :
    pairVScanFinals u v fs fsq tu qu r5u r6u tv qv r5v r6v =
      some (faceSqSumAux fs fsq, vCountFinalsAux u fs tu qu r5u r6u, vCountFinalsAux v fs tv qv r5v r6v) := by
  induction fs generalizing fsq tu qu r5u r6u tv qv r5v r6v with
  | nil => rfl
  | cons f rest ih =>
    rcases h36 with ⟨hlen3, hlen6, _, _, h36'⟩
    have hnb' : ∀ f' ∈ rest, ¬(u ∈ f' ∧ v ∈ f') := fun f' hf' => hnb f' (List.mem_cons_of_mem _ hf')
    have hnot_both : ¬(u ∈ f ∧ v ∈ f) := hnb f List.mem_cons_self
    rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩
    · simp at hlen3
    · simp at hlen3
    · simp at hlen3
    · unfold pairVScanFinals faceSqSumAux vCountFinalsAux; dsimp only
      cases hu : (Nat.beq u a || Nat.beq u b || Nat.beq u c) <;>
        cases hv : (Nat.beq v a || Nat.beq v b || Nat.beq v c)
      · exact ih h36' hnb' _ _ _ _ _ _ _ _ _
      · exact ih h36' hnb' _ _ _ _ _ _ _ _ _
      · exact ih h36' hnb' _ _ _ _ _ _ _ _ _
      · exfalso; apply hnot_both
        simp only [Bool.or_eq_true, Nat.beq_eq] at hu hv
        exact ⟨by rcases hu with ((rfl|rfl)|rfl) <;> simp, by rcases hv with ((rfl|rfl)|rfl) <;> simp⟩
    · unfold pairVScanFinals faceSqSumAux vCountFinalsAux; dsimp only
      cases hu : (Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d) <;>
        cases hv : (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d)
      · exact ih h36' hnb' _ _ _ _ _ _ _ _ _
      · exact ih h36' hnb' _ _ _ _ _ _ _ _ _
      · exact ih h36' hnb' _ _ _ _ _ _ _ _ _
      · exfalso; apply hnot_both
        simp only [Bool.or_eq_true, Nat.beq_eq] at hu hv
        exact ⟨by rcases hu with (((rfl|rfl)|rfl)|rfl) <;> simp, by rcases hv with (((rfl|rfl)|rfl)|rfl) <;> simp⟩
    · unfold pairVScanFinals faceSqSumAux vCountFinalsAux; dsimp only
      cases hu : (Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d || Nat.beq u e) <;>
        cases hv : (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e)
      · exact ih h36' hnb' _ _ _ _ _ _ _ _ _
      · exact ih h36' hnb' _ _ _ _ _ _ _ _ _
      · exact ih h36' hnb' _ _ _ _ _ _ _ _ _
      · exfalso; apply hnot_both
        simp only [Bool.or_eq_true, Nat.beq_eq] at hu hv
        exact ⟨by rcases hu with ((((rfl|rfl)|rfl)|rfl)|rfl) <;> simp, by rcases hv with ((((rfl|rfl)|rfl)|rfl)|rfl) <;> simp⟩
    · unfold pairVScanFinals faceSqSumAux vCountFinalsAux; dsimp only
      cases hu : (Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d || Nat.beq u e || Nat.beq u g) <;>
        cases hv : (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e || Nat.beq v g)
      · exact ih h36' hnb' _ _ _ _ _ _ _ _ _
      · exact ih h36' hnb' _ _ _ _ _ _ _ _ _
      · exact ih h36' hnb' _ _ _ _ _ _ _ _ _
      · exfalso; apply hnot_both
        simp only [Bool.or_eq_true, Nat.beq_eq] at hu hv
        exact ⟨by rcases hu with (((((rfl|rfl)|rfl)|rfl)|rfl)|rfl) <;> simp, by rcases hv with (((((rfl|rfl)|rfl)|rfl)|rfl)|rfl) <;> simp⟩
    · simp at hlen6

/-- Sum the dual coefficients whose row kind is zero. -/
def y0SumSpec : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (kind, _, y) :: rest => if Nat.beq kind 0 then y0SumSpec rest + y else y0SumSpec rest

/-- Sum the kind-zero dual coefficients attached to one vertex. -/
def laneY0Spec (v : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (kind, u, y) :: rest =>
    if Nat.beq kind 0 && Nat.beq u v then laneY0Spec v rest + y else laneY0Spec v rest

/-- Accumulate the kind-zero dual coefficients in the packed vertex-indexed word. -/
def y0BuildSpec : List (Nat × Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (kind, v, y) :: rest, acc =>
    if Nat.beq kind 0 then y0BuildSpec rest (acc + y * pow16v v) else y0BuildSpec rest acc

private theorem getDual16_add_y0 (a y u v : Nat) (hu : u < 16)
    (hlt : (a / 2 ^ (16 * u)) % 65536 + y < 65536) (ha : a < 2 ^ 256) :
    a + y * 2 ^ (16 * u) < 2 ^ 256 ∧
    getDual16 (a + y * 2 ^ (16 * u)) v = if v = u then getDual16 a u + y else getDual16 a v := by
  have hp_u : 2 ^ (16 * (u + 1)) = 65536 * 2 ^ (16 * u) := by
    rw [show 16 * (u + 1) = 16 + 16 * u from by omega, Nat.pow_add]
  have hrem_lt : a % 2 ^ (16 * (u + 1)) + y * 2 ^ (16 * u) < 2 ^ (16 * (u + 1)) := by
    have hq : (a % 2 ^ (16 * (u + 1))) / 2 ^ (16 * u) = (a / 2 ^ (16 * u)) % 65536 := by
      rw [hp_u, Nat.mul_comm, Nat.mod_mul_right_div_self]
    have hdm := Nat.div_add_mod (a % 2 ^ (16 * (u + 1))) (2 ^ (16 * u))
    have hm := Nat.mod_lt (a % 2 ^ (16 * (u + 1))) (Nat.two_pow_pos (16 * u))
    rw [hq, Nat.mul_comm] at hdm
    have hmul : ((a / 2 ^ (16 * u)) % 65536 + y) * 2 ^ (16 * u) ≤ 65535 * 2 ^ (16 * u) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at hmul
    have hlt_rhs : (a / 2 ^ (16 * u)) % 65536 * 2 ^ (16 * u) + a % 2 ^ (16 * (u + 1)) % 2 ^ (16 * u) + y * 2 ^ (16 * u) <
        65536 * 2 ^ (16 * u) := by omega
    rw [hdm, ← hp_u] at hlt_rhs
    exact hlt_rhs
  refine ⟨?_, ?_⟩
  · have hsp : a + y * 2 ^ (16 * u) =
        (a % 2 ^ (16 * (u + 1)) + y * 2 ^ (16 * u)) + 2 ^ (16 * (u + 1)) * (a / 2 ^ (16 * (u + 1))) := by
      have := Nat.div_add_mod a (2 ^ (16 * (u + 1))); omega
    have hq_lt : a / 2 ^ (16 * (u + 1)) < 2 ^ (256 - 16 * (u + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      have : 256 - 16 * (u + 1) + 16 * (u + 1) = 256 := by omega
      rw [this]; exact ha
    have h256 : 2 ^ 256 = 2 ^ (16 * (u + 1)) * 2 ^ (256 - 16 * (u + 1)) := by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    rw [hsp, h256]
    have hrem' : a % 2 ^ (16 * u + 16) + y * 2 ^ (16 * u) < 2 ^ (16 * u + 16) := hrem_lt
    have h1 : a % 2 ^ (16 * u + 16) + y * 2 ^ (16 * u) + 2 ^ (16 * u + 16) * (a / 2 ^ (16 * u + 16)) <
        2 ^ (16 * u + 16) * (a / 2 ^ (16 * u + 16) + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm _ (2 ^ (16 * u + 16))]; exact Nat.add_lt_add_right hrem' _
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ hq_lt)
  · unfold getDual16
    rw [pow16v_eq_shift, pow16v_eq_shift, nat_shiftLeft_eq, nat_shiftLeft_eq, Nat.one_mul, Nat.one_mul]
    change ((a + y * 2 ^ (16 * u)) / 2 ^ (16 * v)) % 65536 =
      if v = u then (a / 2 ^ (16 * u)) % 65536 + y else (a / 2 ^ (16 * v)) % 65536
    cases Nat.lt_trichotomy v u with
    | inl hvu =>
      simp only [show ¬(v = u) from by omega, ↓reduceIte]
      have hpow : 2 ^ (16 * u) = 2 ^ (16 * (u - v - 1)) * 65536 * 2 ^ (16 * v) := by
        have hexp : 16 * u = 16 * (u - v - 1) + 16 + 16 * v := by omega
        rw [congrArg (2 ^ ·) hexp, Nat.pow_add, Nat.pow_add]
      rw [hpow, ← Nat.mul_assoc y, Nat.add_mul_div_right _ _ (Nat.two_pow_pos (16 * v)),
        Nat.mul_comm (2 ^ (16 * (u - v - 1))) 65536, ← Nat.mul_assoc y, Nat.mul_comm y 65536,
        Nat.mul_assoc 65536, Nat.add_mul_mod_self_left]
    | inr hge =>
      rcases hge with rfl | huv
      · simp only [↓reduceIte]
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos (16 * v)),
          Nat.add_mod, Nat.mod_eq_of_lt (by omega : y < 65536), Nat.mod_eq_of_lt hlt]
      · simp only [show ¬(v = u) from by omega, ↓reduceIte]
        have hdiv_u1 : (a + y * 2 ^ (16 * u)) / 2 ^ (16 * (u + 1)) = a / 2 ^ (16 * (u + 1)) := by
          have hsp : a + y * 2 ^ (16 * u) =
              (a % 2 ^ (16 * (u + 1)) + y * 2 ^ (16 * u)) + 2 ^ (16 * (u + 1)) * (a / 2 ^ (16 * (u + 1))) := by
            have := Nat.div_add_mod a (2 ^ (16 * (u + 1))); omega
          rw [hsp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
        have hpow : 2 ^ (16 * v) = 2 ^ (16 * (u + 1)) * 2 ^ (16 * (v - (u + 1))) := by
          rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_u1]

theorem getDual16_y0BuildSpec_aux (ds : List (Nat × Nat × Nat)) (acc accSum : Nat)
    (h16 : ∀ d ∈ ds, d.1 = 0 → d.2.1 < 16)
    (ha : acc < 2 ^ 256) (hacc_le : ∀ w, getDual16 acc w ≤ accSum)
    (hsum : accSum + y0SumSpec ds < 65536) (v : Nat) :
    getDual16 (y0BuildSpec ds acc) v = getDual16 acc v + laneY0Spec v ds := by
  induction ds generalizing acc accSum with
  | nil => rfl
  | cons d rest ih =>
    rcases d with ⟨kind, u, y⟩
    have h16' : ∀ d' ∈ rest, d'.1 = 0 → d'.2.1 < 16 := fun d' hd' => h16 d' (List.mem_cons_of_mem _ hd')
    cases hk : Nat.beq kind 0 with
    | false =>
      have hk0 : Nat.beq kind 0 = false := hk
      have hsum' : accSum + y0SumSpec rest < 65536 := by
        change accSum + (if Nat.beq kind 0 = true then y0SumSpec rest + y else y0SumSpec rest) < 65536 at hsum
        rw [hk0] at hsum; exact hsum
      have hyb : y0BuildSpec ((kind, u, y) :: rest) acc = y0BuildSpec rest acc := by
        rw [show y0BuildSpec ((kind, u, y) :: rest) acc =
            if Nat.beq kind 0 = true then y0BuildSpec rest (acc + y * pow16v u) else y0BuildSpec rest acc from rfl, hk0]
        rfl
      have hlane : laneY0Spec v ((kind, u, y) :: rest) = laneY0Spec v rest := by
        rw [show laneY0Spec v ((kind, u, y) :: rest) =
            if (Nat.beq kind 0 && Nat.beq u v) = true then laneY0Spec v rest + y else laneY0Spec v rest from rfl, hk0]
        rfl
      rw [hyb, hlane]; exact ih acc accSum h16' ha hacc_le hsum'
    | true =>
      have hk0 : kind = 0 := Nat.eq_of_beq_eq_true hk
      subst hk0
      have hu16 : u < 16 := h16 (0, u, y) List.mem_cons_self rfl
      have hy_lt : (acc / 2 ^ (16 * u)) % 65536 + y < 65536 := by
        have hsum' : accSum + (y0SumSpec rest + y) < 65536 := hsum
        have hle := hacc_le u
        unfold getDual16 at hle
        rw [pow16v_eq_shift, nat_shiftLeft_eq, Nat.one_mul] at hle
        change (acc / 2 ^ (16 * u)) % 65536 ≤ accSum at hle
        omega
      have hstep := fun w => getDual16_add_y0 acc y u w hu16 hy_lt ha
      have ha' : acc + y * pow16v u < 2 ^ 256 := by
        rw [pow16v_eq_shift, nat_shiftLeft_eq, Nat.one_mul]; exact (hstep 0).1
      have hacc_le' : ∀ w, getDual16 (acc + y * pow16v u) w ≤ accSum + y := by
        intro w
        rw [show y * pow16v u = y * 2 ^ (16 * u) from by rw [pow16v_eq_shift, nat_shiftLeft_eq, Nat.one_mul]; rfl]
        rw [(hstep w).2]
        have hw := hacc_le w
        have hu_le := hacc_le u
        by_cases hwu : w = u <;> simp [hwu] <;> omega
      have hsum' : (accSum + y) + y0SumSpec rest < 65536 := by
        have : accSum + (y0SumSpec rest + y) < 65536 := hsum; omega
      have ih_rec := ih (acc + y * pow16v u) (accSum + y) h16' ha' hacc_le' hsum'
      have hyb : y0BuildSpec ((0, u, y) :: rest) acc = y0BuildSpec rest (acc + y * pow16v u) := rfl
      have hlane : laneY0Spec v ((0, u, y) :: rest) =
          if Nat.beq u v = true then laneY0Spec v rest + y else laneY0Spec v rest := rfl
      rw [hyb, hlane, ih_rec,
        show y * pow16v u = y * 2 ^ (16 * u) from by rw [pow16v_eq_shift, nat_shiftLeft_eq, Nat.one_mul]; rfl,
        (hstep v).2]
      by_cases hvu : v = u
      · subst hvu; simp [Nat.beq_refl]; omega
      · have hbu : Nat.beq u v = false := by
          cases hb : Nat.beq u v; rfl; exact absurd (Nat.eq_of_beq_eq_true hb).symm hvu
        simp [hvu, hbu]

private theorem laneY0Spec_cons_def (v kind u y : Nat) (rest : List (Nat × Nat × Nat)) :
    laneY0Spec v ((kind, u, y) :: rest) =
      if (Nat.beq kind 0 && Nat.beq u v) = true then laneY0Spec v rest + y else laneY0Spec v rest := rfl

theorem dualSumOnHoleS7_le_laneY0 (h : List Nat) (ds : List (Nat × Nat × Nat)) :
    dualSumOnHoleS7 h ds 0 ≤ (h.map (fun v => laneY0Spec v ds)).sum := by
  have hstep : ∀ acc, dualSumOnHoleS7 h ds acc ≤ acc + (h.map (fun v => laneY0Spec v ds)).sum := by
    induction ds with
    | nil => intro acc; simp [dualSumOnHoleS7, laneY0Spec]
    | cons d rest ih =>
      rcases d with ⟨kind, u, y⟩
      intro acc
      unfold dualSumOnHoleS7
      cases hk : Nat.beq kind 0 with
      | false =>
        have hmap : h.map (fun v => laneY0Spec v ((kind, u, y) :: rest)) = h.map (fun v => laneY0Spec v rest) := by
          apply List.map_congr_left; intro v _; rw [laneY0Spec_cons_def, hk, Bool.false_and]; rfl
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [hmap]; exact ih acc
      | true =>
        have hk0 : kind = 0 := Nat.eq_of_beq_eq_true hk
        subst hk0
        have hle_sum : (h.map (fun v => laneY0Spec v rest)).sum + (if natContains u h = true then y else 0) ≤
            (h.map (fun v => laneY0Spec v ((0, u, y) :: rest))).sum := by
          clear ih
          induction h with
          | nil => simp [natContains]
          | cons w ws ihw =>
            unfold natContains
            cases hwu : Nat.beq u w
            · have hlane_w : laneY0Spec w ((0, u, y) :: rest) = laneY0Spec w rest := by
                rw [laneY0Spec_cons_def]; simp [hwu]
              simp only [List.map_cons, List.sum_cons, hlane_w, Bool.false_eq_true, ↓reduceIte]
              have hadd := Nat.add_le_add_left ihw (laneY0Spec w rest)
              omega
            · have heq := Nat.eq_of_beq_eq_true hwu; subst heq
              have hlane_u : laneY0Spec u ((0, u, y) :: rest) = laneY0Spec u rest + y := by
                rw [laneY0Spec_cons_def]; simp [Nat.beq_refl]
              have hle_rest : (ws.map (fun v => laneY0Spec v rest)).sum ≤
                  (ws.map (fun v => laneY0Spec v ((0, u, y) :: rest))).sum := by
                clear ihw
                induction ws with
                | nil => exact Nat.le_refl 0
                | cons z zs ihz =>
                  simp only [List.map_cons, List.sum_cons]
                  refine Nat.add_le_add ?_ ihz
                  rw [laneY0Spec_cons_def]; cases Nat.beq u z <;> simp
              simp only [List.map_cons, List.sum_cons, hlane_u, ↓reduceIte]
              omega
        cases hnc : natContains u h
        · have ih1 := ih acc; simp only [hnc, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hle_sum ⊢; omega
        · have ih1 := ih (acc + y); simp only [hnc, Bool.true_and, ↓reduceIte] at hle_sum ⊢; omega
  simpa using hstep 0

theorem prependContact_eq (c : Nat × Nat) (sps tail : List PeelSpec) :
    prependContact c sps tail = sps.map (fun sp => ⟨c :: sp.contacts, sp.pClose⟩) ++ tail := by
  induction sps with
  | nil => rfl
  | cons sp rest ih => exact congrArg (PeelSpec.mk (c :: sp.contacts) sp.pClose :: ·) ih

theorem closeLoopGmp_app (adj : Nat) (C : List Nat) (m lastCi count p : Nat) (ta tb : List PeelSpec) :
    closeLoopGmp adj C m lastCi count p (ta ++ tb) = closeLoopGmp adj C m lastCi count p ta ++ tb := by
  induction count generalizing p with
  | zero => rfl
  | succ c ih =>
    unfold closeLoopGmp; rw [ih (p + 1)]
    cases (Nat.beq p 0 && Nat.blt (lastCi + 1) m && hasEdgeGmp adj (natGet C lastCi) (natGet C 0)) <;> rfl

theorem validSpecsGmp_app (maxFace maxVerts nv adj : Nat) (C : List Nat) (m fuel lastCi curLen curFresh : Nat)
    (ta tb : List PeelSpec) :
    validSpecsGmp maxFace maxVerts nv adj C m fuel lastCi curLen curFresh (ta ++ tb) =
      validSpecsGmp maxFace maxVerts nv adj C m fuel lastCi curLen curFresh ta ++ tb := by
  have hmut : ∀ (f : Nat),
      (∀ lc cl cf a b, validSpecsGmp maxFace maxVerts nv adj C m f lc cl cf (a ++ b) =
        validSpecsGmp maxFace maxVerts nv adj C m f lc cl cf a ++ b) := by
    intro f
    induction f with
    | zero => intro _ _ _ _ _; rfl
    | succ f' ih =>
      have hp : ∀ lc nc cl cf count p a b,
          contPLoopGmp adj C lc nc cl cf (validSpecsGmp maxFace maxVerts nv adj C m f') count p (a ++ b) =
            contPLoopGmp adj C lc nc cl cf (validSpecsGmp maxFace maxVerts nv adj C m f') count p a ++ b := by
        intro lc nc cl cf count
        induction count with
        | zero => intro _ _ _; rfl
        | succ c ihc =>
          intro p a b
          unfold contPLoopGmp; rw [ihc (p + 1) a b]
          cases (Nat.beq p 0 && Nat.blt (lc + 1) nc && hasEdgeGmp adj (natGet C lc) (natGet C nc))
          · simp only [Bool.false_eq_true, ↓reduceIte, prependContact_eq, List.append_assoc]
          · rfl
      have hci : ∀ lc cl cf mp count nc a b,
          contCiLoopGmp adj C lc cl cf mp (validSpecsGmp maxFace maxVerts nv adj C m f') count nc (a ++ b) =
            contCiLoopGmp adj C lc cl cf mp (validSpecsGmp maxFace maxVerts nv adj C m f') count nc a ++ b := by
        intro lc cl cf mp count
        induction count with
        | zero => intro _ _ _; rfl
        | succ c ihc =>
          intro nc a b
          unfold contCiLoopGmp; rw [ihc (nc + 1) a b, hp lc nc cl cf (mp + 1) 0]
      intro lc cl cf a b
      unfold validSpecsGmp
      have ht1 :
          (if (Nat.ble (cl + 1) maxFace && Nat.ble (nv + cf) maxVerts && Nat.blt (lc + 1) m) = true then
             contCiLoopGmp adj C lc cl cf (natMin (maxFace - (cl + 1)) (maxVerts - (nv + cf)))
               (validSpecsGmp maxFace maxVerts nv adj C m f') (m - (lc + 1)) (lc + 1) (a ++ b)
           else a ++ b) =
          (if (Nat.ble (cl + 1) maxFace && Nat.ble (nv + cf) maxVerts && Nat.blt (lc + 1) m) = true then
             contCiLoopGmp adj C lc cl cf (natMin (maxFace - (cl + 1)) (maxVerts - (nv + cf)))
               (validSpecsGmp maxFace maxVerts nv adj C m f') (m - (lc + 1)) (lc + 1) a
           else a) ++ b := by
        cases (Nat.ble (cl + 1) maxFace && Nat.ble (nv + cf) maxVerts && Nat.blt (lc + 1) m)
        · rfl
        · exact hci lc cl cf _ _ _ a b
      rw [ht1]; dsimp only
      cases (Nat.ble cl maxFace && Nat.ble (nv + cf) maxVerts)
      · rfl
      · cases Nat.ble (if Nat.blt cl 3 then 3 - cl else 0) (natMin (maxFace - cl) (maxVerts - (nv + cf)))
        · rfl
        · exact closeLoopGmp_app adj C m lc _ _ _ b
  exact hmut fuel lastCi curLen curFresh ta tb

private theorem faceSqSumAux_cons_split (f : List Nat) (fs : List (List Nat)) (acc : Nat) :
    faceSqSumAux (f :: fs) acc = faceSqSumAux fs acc + faceSqSumAux [f] 0 := by
  by_cases h36 : 3 ≤ f.length ∧ f.length ≤ 6
  · rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩
    all_goals try (simp at h36; done)
    · exact (Nat.add_zero _).symm
    · change faceSqSumAux fs (acc + 2058) = faceSqSumAux fs acc + 2058
      exact faceSqSumAux_add fs acc 2058
    · change faceSqSumAux fs (acc + 4819) = faceSqSumAux fs acc + 4819
      exact faceSqSumAux_add fs acc 4819
    · change faceSqSumAux fs (acc + 7120) = faceSqSumAux fs acc + 7120
      exact faceSqSumAux_add fs acc 7120
  · rw [faceSqSumAux_other_step f fs acc h36, faceSqSumAux_other_step f [] 0 h36, Nat.zero_add]
    exact faceSqSumAux_add fs acc _

theorem faceSqSum_perm {a b : List (List Nat)} (hp : List.Perm a b) :
    faceSqSum a = faceSqSum b :=
  List.Perm.rec (motive := fun x y _ => faceSqSumAux x 0 = faceSqSumAux y 0)
    rfl
    (fun f {l₁ l₂} _ ih => by rw [faceSqSumAux_cons_split f l₁ 0, faceSqSumAux_cons_split f l₂ 0, ih])
    (fun x y l => by
      rw [faceSqSumAux_cons_split x (y :: l) 0, faceSqSumAux_cons_split y l 0,
        faceSqSumAux_cons_split y (x :: l) 0, faceSqSumAux_cons_split x l 0]; omega)
    (fun _ _ ih1 ih2 => ih1.trans ih2) hp

private theorem scanFinalsGmp_cons_split (f : List Nat) (fs : List (List Nat)) :
    scanFinalsGmp (f :: fs) 0 0 =
      ((scanFinalsGmp fs 0 0).1 + (scanFinalsGmp [f] 0 0).1,
       (scanFinalsGmp fs 0 0).2 + (scanFinalsGmp [f] 0 0).2) := by
  by_cases h36 : 3 ≤ f.length ∧ f.length ≤ 6
  · rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩
    all_goals try (simp at h36; done)
    · rw [scanFinalsGmp.eq_2, scanFinalsGmp.eq_2, scanFinalsGmp.eq_1]
      simpa only [Nat.zero_add] using scanFinalsGmp_step_add fs 0 0 0 (pow16v a + pow16v b + pow16v c)
    · rw [scanFinalsGmp.eq_3, scanFinalsGmp.eq_3, scanFinalsGmp.eq_1]
      simpa only [Nat.zero_add] using scanFinalsGmp_step_add fs 0 0 2058 (16 * (pow16v a + pow16v b + pow16v c + pow16v d))
    · rw [scanFinalsGmp.eq_4, scanFinalsGmp.eq_4, scanFinalsGmp.eq_1]
      simpa only [Nat.zero_add] using scanFinalsGmp_step_add fs 0 0 4819 (256 * (pow16v a + pow16v b + pow16v c + pow16v d + pow16v e))
    · rw [scanFinalsGmp.eq_5, scanFinalsGmp.eq_5, scanFinalsGmp.eq_1]
      simpa only [Nat.zero_add] using scanFinalsGmp_step_add fs 0 0 7120 (4096 * (pow16v a + pow16v b + pow16v c + pow16v d + pow16v e + pow16v g))
  · rw [scanFinalsGmp_other_step f fs 0 0 h36, scanFinalsGmp_other_step f [] 0 0 h36, scanFinalsGmp.eq_1, Nat.zero_add]
    have h := scanFinalsGmp_step_add fs 0 0 (squanderFaceFast (listLenAux f 0)) 0
    rw [Nat.zero_add, Nat.zero_add, Nat.add_zero] at h; exact h

theorem scanFinalsGmp_perm {a b : List (List Nat)} (hp : List.Perm a b) :
    scanFinalsGmp a 0 0 = scanFinalsGmp b 0 0 :=
  List.Perm.rec (motive := fun x y _ => scanFinalsGmp x 0 0 = scanFinalsGmp y 0 0)
    rfl
    (fun f {l₁ l₂} _ ih => by rw [scanFinalsGmp_cons_split f l₁, scanFinalsGmp_cons_split f l₂, ih])
    (fun x y l => by
      rw [scanFinalsGmp_cons_split x (y :: l), scanFinalsGmp_cons_split y l,
        scanFinalsGmp_cons_split y (x :: l), scanFinalsGmp_cons_split x l]
      ext <;> dsimp only <;> omega)
    (fun _ _ ih1 ih2 => ih1.trans ih2) hp

private theorem vCountFinalsAux_cons_split (v : Nat) (f : List Nat) (fs : List (List Nat)) :
    vCountFinalsAux v (f :: fs) 0 0 0 0 =
      let c := vCountFinalsAux v fs 0 0 0 0
      let d := vCountFinalsAux v [f] 0 0 0 0
      ⟨c.t + d.t, c.q + d.q, c.r5 + d.r5, c.r6 + d.r6⟩ := by
  have hz : ∀ (d : VCountP), d = VCountP.mk 0 0 0 0 →
      vCountFinalsAux v fs 0 0 0 0 =
        ⟨(vCountFinalsAux v fs 0 0 0 0).t + d.t, (vCountFinalsAux v fs 0 0 0 0).q + d.q,
         (vCountFinalsAux v fs 0 0 0 0).r5 + d.r5, (vCountFinalsAux v fs 0 0 0 0).r6 + d.r6⟩ := by
    intro d hd; subst hd; cases vCountFinalsAux v fs 0 0 0 0; rfl
  rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | ⟨h, tl⟩⟩⟩⟩⟩⟩⟩
  · have hs : vCountFinalsAux v ([] :: fs) 0 0 0 0 = vCountFinalsAux v fs 0 0 0 0 := by
      rw [vCountFinalsAux.eq_6] <;> try (intro; simp)
      simp [natContains]
    have hd : vCountFinalsAux v [[]] 0 0 0 0 = VCountP.mk 0 0 0 0 := by
      rw [vCountFinalsAux.eq_6] <;> try (intro; simp)
      simp [natContains, vCountFinalsAux]
    rw [hs, hd]; exact hz _ rfl
  · have hs : vCountFinalsAux v ([a] :: fs) 0 0 0 0 = vCountFinalsAux v fs 0 0 0 0 := by
      rw [vCountFinalsAux.eq_6] <;> try (intro; simp)
      cases natContains v [a] <;> rfl
    have hd : vCountFinalsAux v [[a]] 0 0 0 0 = VCountP.mk 0 0 0 0 := by
      rw [vCountFinalsAux.eq_6] <;> try (intro; simp)
      cases natContains v [a] <;> rfl
    rw [hs, hd]; exact hz _ rfl
  · have hs : vCountFinalsAux v ([a, b] :: fs) 0 0 0 0 = vCountFinalsAux v fs 0 0 0 0 := by
      rw [vCountFinalsAux.eq_6] <;> try (intro; simp)
      cases natContains v [a, b] <;> rfl
    have hd : vCountFinalsAux v [[a, b]] 0 0 0 0 = VCountP.mk 0 0 0 0 := by
      rw [vCountFinalsAux.eq_6] <;> try (intro; simp)
      cases natContains v [a, b] <;> rfl
    rw [hs, hd]; exact hz _ rfl
  · cases hb : Nat.beq v a || Nat.beq v b || Nat.beq v c
    · simp only [vCountFinalsAux.eq_2, hb, Bool.false_eq_true, ↓reduceIte, vCountFinalsAux.eq_1]; exact hz _ rfl
    · simp only [vCountFinalsAux.eq_2, hb, ↓reduceIte, vCountFinalsAux.eq_1]
      simpa using vCountFinalsAux_step_add v fs 0 0 0 0 1 0 0 0
  · cases hb : Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d
    · simp only [vCountFinalsAux.eq_3, hb, Bool.false_eq_true, ↓reduceIte, vCountFinalsAux.eq_1]; exact hz _ rfl
    · simp only [vCountFinalsAux.eq_3, hb, ↓reduceIte, vCountFinalsAux.eq_1]
      simpa using vCountFinalsAux_step_add v fs 0 0 0 0 0 1 0 0
  · cases hb : Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e
    · simp only [vCountFinalsAux.eq_4, hb, Bool.false_eq_true, ↓reduceIte, vCountFinalsAux.eq_1]; exact hz _ rfl
    · simp only [vCountFinalsAux.eq_4, hb, ↓reduceIte, vCountFinalsAux.eq_1]
      simpa using vCountFinalsAux_step_add v fs 0 0 0 0 0 0 1 0
  · cases hb : Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e || Nat.beq v g
    · simp only [vCountFinalsAux.eq_5, hb, Bool.false_eq_true, ↓reduceIte, vCountFinalsAux.eq_1]; exact hz _ rfl
    · simp only [vCountFinalsAux.eq_5, hb, ↓reduceIte, vCountFinalsAux.eq_1]
      simpa using vCountFinalsAux_step_add v fs 0 0 0 0 0 0 0 1
  · have hlen : 7 ≤ listLenAux (a :: b :: c :: d :: e :: g :: h :: tl) 0 := by
      have aux : ∀ (l : List Nat) (acc : Nat), acc ≤ listLenAux l acc := fun l => by
        induction l with | nil => exact Nat.le_refl | cons _ _ ih => exact fun acc => Nat.le_trans (Nat.le_succ acc) (ih _)
      exact aux tl 7
    have hk_eq : ∀ (x : List (List Nat)), vCountFinalsAux v ((a :: b :: c :: d :: e :: g :: h :: tl) :: x) 0 0 0 0 =
        vCountFinalsAux v x 0 0 0 0 := fun x => by
      rw [vCountFinalsAux.eq_6] <;> try (intro; simp)
      rcases hk : listLenAux (a :: b :: c :: d :: e :: g :: h :: tl) 0 with _ | _ | _ | _ | _ | _ | _ | _ <;>
        first | (exfalso; omega) | (cases natContains v (a :: b :: c :: d :: e :: g :: h :: tl) <;> rfl)
    rw [hk_eq fs, hk_eq []]; exact hz _ rfl

theorem vCountFinalsAux_perm (v : Nat) {a b : List (List Nat)} (hp : List.Perm a b) :
    vCountFinalsAux v a 0 0 0 0 = vCountFinalsAux v b 0 0 0 0 :=
  List.Perm.rec (motive := fun x y _ => vCountFinalsAux v x 0 0 0 0 = vCountFinalsAux v y 0 0 0 0)
    rfl
    (fun f {l₁ l₂} _ ih => by rw [vCountFinalsAux_cons_split v f l₁, vCountFinalsAux_cons_split v f l₂, ih])
    (fun x y l => by
      rw [vCountFinalsAux_cons_split v x (y :: l), vCountFinalsAux_cons_split v y l,
        vCountFinalsAux_cons_split v y (x :: l), vCountFinalsAux_cons_split v x l]
      dsimp only; congr 1 <;> omega)
    (fun _ _ ih1 ih2 => ih1.trans ih2) hp

theorem zero_lor_nat (a : Nat) : Nat.lor 0 a = a :=
  Nat.eq_of_testBit_eq fun i => by rw [testBit_lor_nat, Nat.zero_testBit, Bool.false_or]

theorem lor_zero_nat (a : Nat) : Nat.lor a 0 = a :=
  Nat.eq_of_testBit_eq fun i => by rw [testBit_lor_nat, Nat.zero_testBit, Bool.or_false]

theorem lor_comm_nat (a b : Nat) : Nat.lor a b = Nat.lor b a :=
  Nat.eq_of_testBit_eq fun i => by rw [testBit_lor_nat, testBit_lor_nat, Bool.or_comm]

theorem buildAdjGmp_acc_zero (fs : List (List Nat)) (m : Nat) :
    buildAdjGmp fs m = Nat.lor m (buildAdjGmp fs 0) := by
  have h := buildAdjGmp_acc_lor fs m 0; rw [lor_zero_nat] at h; exact h

private theorem buildAdjGmp_cons_split (f : List Nat) (fs : List (List Nat)) :
    buildAdjGmp (f :: fs) 0 = Nat.lor (buildAdjGmp [f] 0) (buildAdjGmp fs 0) := by
  rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩
  · exact (zero_lor_nat _).symm
  · exact (zero_lor_nat _).symm
  · exact (zero_lor_nat _).symm
  · change buildAdjGmp fs (Nat.lor 0 _) = Nat.lor (Nat.lor 0 _) (buildAdjGmp fs 0)
    rw [zero_lor_nat]; exact buildAdjGmp_acc_zero fs _
  · change buildAdjGmp fs (Nat.lor 0 _) = Nat.lor (Nat.lor 0 _) (buildAdjGmp fs 0)
    rw [zero_lor_nat]; exact buildAdjGmp_acc_zero fs _
  · change buildAdjGmp fs (Nat.lor 0 _) = Nat.lor (Nat.lor 0 _) (buildAdjGmp fs 0)
    rw [zero_lor_nat]; exact buildAdjGmp_acc_zero fs _
  · change buildAdjGmp fs (Nat.lor 0 _) = Nat.lor (Nat.lor 0 _) (buildAdjGmp fs 0)
    rw [zero_lor_nat]; exact buildAdjGmp_acc_zero fs _
  · exact (zero_lor_nat _).symm

theorem buildAdjGmp_perm {a b : List (List Nat)} (hp : List.Perm a b) :
    buildAdjGmp a 0 = buildAdjGmp b 0 :=
  List.Perm.rec (motive := fun x y _ => buildAdjGmp x 0 = buildAdjGmp y 0)
    rfl
    (fun f {l₁ l₂} _ ih => by rw [buildAdjGmp_cons_split f l₁, buildAdjGmp_cons_split f l₂, ih])
    (fun x y l => by
      rw [buildAdjGmp_cons_split x (y :: l), buildAdjGmp_cons_split y l,
        buildAdjGmp_cons_split y (x :: l), buildAdjGmp_cons_split x l]
      rw [← lor_assoc_nat, ← lor_assoc_nat]
      congr 1; exact lor_comm_nat _ _)
    (fun _ _ ih1 ih2 => ih1.trans ih2) hp

end Kepler.Graphs.StaticCert
