/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.SoundS7AStep
public import LeanPool.Kepler.Graphs.StaticCert.SoundS7AzimMain
public import LeanPool.Kepler.Graphs.StaticCert.SoundS7AzimMirror
public import LeanPool.Kepler.Graphs.StaticCert.SoundS7AzimFast

/-!
# Sound S7A

Complete Pure-Kernel Soundness of the Extended `StaticPeel` S7A Iso-DAG Checker (`maxFace ≤ 6`)
  (`Kepler.Graphs.StaticCert.SoundS7A`).

  Proves `checkPackedStaticDagS7A_sound`, `checkPackedStaticDagS7A_sound_arch`, and
  `certifiedS7_to_certified` for ALL `maxFace ≤ 6` (`Tri`, `Quad`, `Pent`, `Hex`) in
  True Standard Three (`[propext, Classical.choice, Quot.sound]`).
  Reuses `SoundS7AStep` (split out to stay under the 2,000 LOC module limit).
  ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/

@[expose] public section

namespace Kepler.Graphs.StaticCert

open Classical
open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Text.Tame.Static

def AllCertTblS7A (maxFace : ℕ) (arch : List (List (List ℕ))) (tbl : TblS7A) : Prop :=
  Map4Wf 4 tbl.low ∧ ∀ slot Q, tblS7AGet tbl slot = some Q → CertifiedS7Azim maxFace arch Q

private theorem drainCommitsS7A_eq (frames : List DagFrameS7A) (tbl : TblS7A) (hf : FramesInv
  frames) (hwf : Map4Wf 4 tbl.low) :
    let res := drainCommitsS7A frames tbl
    FramesInv res.1 ∧ Map4Wf 4 res.2.low ∧
    mapFrameToSpec res.1 = (drainCommits (mapFrameToSpec frames) .empty).1 := by
  induction frames generalizing tbl with
  | nil => exact ⟨hf, hwf, rfl⟩
  | cons fr rest ih =>
    cases fr with
    | todo _ _ _ _ _ _ | todoSlow _ => exact ⟨hf, hwf, rfl⟩
    | commit slot P =>
      have hd : drainCommitsS7A (DagFrameS7A.commit slot P :: rest) tbl = drainCommitsS7A rest
        (tblS7ASet tbl slot P) := rfl
      have hds : (drainCommits (mapFrameToSpec (DagFrameS7A.commit slot P :: rest)) .empty).1 =
          (drainCommits (mapFrameToSpec rest) .empty).1 := by
        have hgen : ∀ (st : List StaticDagFrame) (m1 m2 : StaticCertMap),
            (drainCommits st m1).1 = (drainCommits st m2).1 := fun st => by
          induction st with
          | nil => intro _ _; rfl
          | cons f fs ihs =>
            intro m1 m2; cases f with | todo _ => rfl | commit _ _ => exact ihs _ _
        simp only [mapFrameToSpec, List.map]
        change (drainCommits (List.map frameToSpec rest) (StaticCertMap.empty.set slot P)).1 =
          (drainCommits (List.map frameToSpec rest) StaticCertMap.empty).1
        exact hgen _ _ _
      dsimp only; rw [hd, hds]
      exact ih (tblS7ASet tbl slot P) (fun f hm => hf f (List.mem_cons_of_mem _ hm)) (tblS7ASet_wf
        hwf slot P)

private theorem drainCommitsS7A_sound {maxFace : ℕ} {arch : List (List (List ℕ))}
    (frames : List DagFrameS7A) (tbl : TblS7A) (htbl : AllCertTblS7A maxFace arch tbl)
    (hrest : AllCertTblS7A maxFace arch (drainCommitsS7A frames tbl).2 →
      StackAllDoneS7Azim maxFace arch (mapFrameToSpec (drainCommitsS7A frames tbl).1)) :
    StackAllDoneS7Azim maxFace arch (mapFrameToSpec frames) := by
  induction frames generalizing tbl with
  | nil => exact trivial
  | cons fr rest ih =>
    cases fr with
    | todo _ _ _ _ _ _ | todoSlow _ => exact hrest htbl
    | commit slot P =>
      intro hP
      refine ih (tblS7ASet tbl slot P) ⟨tblS7ASet_wf htbl.1 slot P, fun s Q hq => ?_⟩ hrest
      rcases tblS7AGet_tblS7ASet_mem htbl.1 slot s P Q hq with rfl | hq'
      · exact hP
      · exact htbl.2 s Q hq'

private theorem singleton0_get (target : PeelState) :
    (StaticCertMap.empty.set 0 target).get 0 = some target := rfl

private theorem allCertTable_singleton0 {maxFace : ℕ} {arch : List (List (List ℕ))} {target :
  PeelState}
    (ht : CertifiedS7 maxFace arch target) : AllCertTableS7 maxFace arch (StaticCertMap.empty.set 0
      target) :=
  fun s Q hq => by
    rcases getAux_setAux_mem 20 .empty 0 s target Q hq with rfl | hq'
    · exact ht
    · cases hq'

/-! ## §6 S2 Tag-3 Bitmask & Tag-4 Small-Dual Soundness + Direct `checkPackedStaticLoopS7AK_sound`
-/

private theorem land_sub1_eq_zero_unique (bm a b : Nat) (h0 : Nat.land bm (Nat.sub bm 1) = 0)
    (ha : bm.testBit a = true) (hb : bm.testBit b = true) : a = b := by
  have haux : ∀ x y, x < y → bm.testBit x = true → bm.testBit y = true → False := by
    intro x y hxy hx hy
    have hdx : (bm / 2 ^ x) % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hx; exact of_decide_eq_true hx
    have hdy : (bm / 2 ^ y) % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hy; exact of_decide_eq_true hy
    have hpos_mod : 1 ≤ bm % 2 ^ y := by
      have hpow : 2 ^ x * 2 ^ (y - x) = 2 ^ y := by rw [← Nat.pow_add, show x + (y - x) = y by
        omega]
      have h1 : 1 ≤ (bm / 2 ^ x) % 2 ^ (y - x) := by
        have h2d : 2 ∣ 2 ^ (y - x) := by
          rw [show y - x = 1 + (y - x - 1) by omega, Nat.pow_add, Nat.pow_one]; exact
            Nat.dvd_mul_right 2 _
        rcases h2d with ⟨q, hq⟩
        have hmod := Nat.mod_mod_of_dvd (bm / 2 ^ x) (⟨q, hq⟩ : 2 ∣ 2 ^ (y - x))
        have hle := Nat.mod_le (bm / 2 ^ x % 2 ^ (y - x)) 2
        omega
      have hq : (bm % 2 ^ y) / 2 ^ x = (bm / 2 ^ x) % 2 ^ (y - x) := by
        rw [← hpow, Nat.mod_mul_right_div_self]
      have hdm := Nat.div_add_mod (bm % 2 ^ y) (2 ^ x)
      have hpos := Nat.mul_le_mul_left (2 ^ x) h1
      rw [Nat.mul_one, ← hq] at hpos
      have := Nat.two_pow_pos x
      omega
    have hdm := Nat.div_add_mod bm (2 ^ y)
    have hdiv_sub : (bm - 1) / 2 ^ y = bm / 2 ^ y := by
      have heq : bm - 1 = (bm % 2 ^ y - 1) + 2 ^ y * (bm / 2 ^ y) := by omega
      have hlt : bm % 2 ^ y - 1 < 2 ^ y := by have := Nat.mod_lt bm (Nat.two_pow_pos y); omega
      rw [heq, Nat.mul_comm (2 ^ y), Nat.add_mul_div_right _ _ (Nat.two_pow_pos y), Nat.div_eq_of_lt
        hlt, Nat.zero_add]
    have hby' : (bm - 1).testBit y = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_sub, hdy]; decide
    have hland : (Nat.land bm (Nat.sub bm 1)).testBit y = true := by
      rw [show Nat.land bm (Nat.sub bm 1) = bm &&& (bm - 1) from rfl, Nat.testBit_and, hy, hby'];
        rfl
    rw [h0] at hland; simp at hland
  by_cases hab : a = b
  · exact hab
  · rcases Nat.lt_or_gt_of_ne hab with h1 | h2
    · exact False.elim (haux a b h1 ha hb)
    · exact False.elim (haux b a h2 hb ha)

private theorem holeMaskS7AK_testBit (vs : List Nat) (acc u : Nat) :
    (holeMaskS7AK vs acc).testBit u = (acc.testBit u || decide (u ∈ vs)) := by
  induction vs generalizing acc with
  | nil => simp [holeMaskS7AK]
  | cons v rest ih =>
    change (holeMaskS7AK rest (Nat.lor acc (Nat.shiftLeft 1 v))).testBit u = _
    rw [ih, testBit_lor_nat, nat_shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    simp only [List.mem_cons]
    by_cases huv : v = u
    · subst huv; simp
    · have hne : u ≠ v := fun h => huv h.symm; simp [huv, hne]

private theorem checkHolesMaskS7AK_sound {mask : Nat} {hs : List (List Nat)}
    (h : checkHolesMaskS7AK mask hs = true) :
    ∀ hole ∈ hs, ∀ a ∈ hole, ∀ b ∈ hole, mask.testBit a = true → mask.testBit b = true → a = b := by
  induction hs with
  | nil => intro _ hm; cases hm
  | cons hole rest ih =>
    unfold checkHolesMaskS7AK at h; dsimp only at h
    have hlor_assoc : ∀ a b c : Nat, Nat.lor (Nat.lor a b) c = Nat.lor a (Nat.lor b c) := fun a b c
      =>
      Nat.eq_of_testBit_eq fun i => by simp [Nat.lor_eq, Bool.or_assoc]
    have hhm : List.rec (holeMaskS7AK hole 0) (fun a r1 _ => List.rec (holeMaskS7AK hole 0) (fun b
      r2 _ =>
        List.rec (holeMaskS7AK hole 0) (fun c r3 _ =>
        List.rec (Nat.lor (Nat.shiftLeft 1 a) (Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 c)))
          (fun d r4 _ =>
        List.rec (Nat.lor (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b)) (Nat.lor (Nat.shiftLeft
          1 c) (Nat.shiftLeft 1 d))) (fun e r5 _ =>
        List.rec (Nat.lor (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b)) (Nat.lor (Nat.lor
          (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 d)) (Nat.shiftLeft 1 e)))
          (fun _ _ _ => holeMaskS7AK hole 0) r5) r4) r3) r2) r1) hole = holeMaskS7AK hole 0 := by
      have h0l : ∀ x : Nat, Nat.lor 0 x = x := fun x => Nat.eq_of_testBit_eq fun i => by simp
        [Nat.lor_eq]
      rcases hole with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩
      · rfl
      · rfl
      · rfl
      · dsimp only [holeMaskS7AK]; simp only [h0l, hlor_assoc]
      · dsimp only [holeMaskS7AK]; simp only [h0l, hlor_assoc]
      · dsimp only [holeMaskS7AK]; simp only [h0l, hlor_assoc]
      · rfl
    rw [hhm] at h
    cases hb : Nat.beq (Nat.land (Nat.land (holeMaskS7AK hole 0) mask) (Nat.sub (Nat.land
      (holeMaskS7AK hole 0) mask) 1)) 0
    · rw [hb] at h; cases h
    · rw [hb] at h; dsimp only at h
      have h0 := Nat.eq_of_beq_eq_true hb
      intro x hx a ha b hb' hma hmb
      rcases List.mem_cons.mp hx with rfl | hxr
      · have hta : (Nat.land (holeMaskS7AK x 0) mask).testBit a = true := by
          rw [show Nat.land _ _ = _ &&& _ from rfl, Nat.testBit_and, holeMaskS7AK_testBit]; simp
            [ha, hma]
        have htb : (Nat.land (holeMaskS7AK x 0) mask).testBit b = true := by
          rw [show Nat.land _ _ = _ &&& _ from rfl, Nat.testBit_and, holeMaskS7AK_testBit]; simp
            [hb', hmb]
        exact land_sub1_eq_zero_unique _ a b h0 hta htb
      · exact ih h x hxr a ha b hb' hma hmb

private theorem checkFinalsDualGmpS7AK_eq_spec (D y3 y4 yA : Nat) (fs : List (List Nat)) (acc : Nat)
  :
    checkFinalsDualGmpS7AK D y3 y4 yA fs acc = checkFinalsDualGmpS7 D y3 y4 yA fs acc := by
  have hsh4 : ∀ v, Nat.shiftLeft v 4 = Nat.mul 16 v := fun v => by rw [nat_shiftLeft_eq]; change v *
    16 = 16 * v; exact Nat.mul_comm v 16
  rw [← checkFinalsDualGmpS7K_eq]
  induction fs generalizing acc with
  | nil => rfl
  | cons f fs ih =>
    rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | ⟨h, tl⟩⟩⟩⟩⟩⟩⟩
    · exact ih _
    · exact ih _
    · exact ih _
    · change Bool.rec (motive := fun _ => Option Nat) none (checkFinalsDualGmpS7AK D y3 y4 yA fs
      acc) _ =
        Bool.rec (motive := fun _ => Option Nat) none (checkFinalsDualGmpS7K D y3 y4 yA fs acc) _
      simp only [hsh4]; rw [ih]; rfl
    · change Bool.rec (motive := fun _ => Option Nat) none (checkFinalsDualGmpS7AK D y3 y4 yA fs _)
      _ =
        Bool.rec (motive := fun _ => Option Nat) none (checkFinalsDualGmpS7K D y3 y4 yA fs _) _
      simp only [hsh4]; rw [ih]; rfl
    · change Bool.rec (motive := fun _ => Option Nat) none (checkFinalsDualGmpS7AK D y3 y4 yA fs _)
      _ =
        Bool.rec (motive := fun _ => Option Nat) none (checkFinalsDualGmpS7K D y3 y4 yA fs _) _
      simp only [hsh4]; rw [ih]; rfl
    · change Bool.rec (motive := fun _ => Option Nat) none (checkFinalsDualGmpS7AK D y3 y4 yA fs _)
      _ =
        Bool.rec (motive := fun _ => Option Nat) none (checkFinalsDualGmpS7K D y3 y4 yA fs _) _
      simp only [hsh4]; rw [ih]; rfl
    · exact ih _

private theorem checkFinalsDualGmpD1S7AK_eq_spec (y3 y4 yA : Nat) (fs : List (List Nat)) (acc : Nat)
  :
    checkFinalsDualGmpD1S7AK y3 y4 yA fs acc = checkFinalsDualGmpS7 1 y3 y4 yA fs acc := by
  have hsh4 : ∀ v, Nat.shiftLeft v 4 = Nat.mul 16 v := fun v => by rw [nat_shiftLeft_eq]; change v *
    16 = 16 * v; exact Nat.mul_comm v 16
  have hmul1 : ∀ x : Nat, Nat.mul 1 x = x := fun x => Nat.one_mul x
  have hd1 : ∀ (gs : List (List Nat)) (a cs W : Nat), Nat.ble cs 1 = true →
      Bool.rec (motive := fun _ => Option Nat) (checkFinalsDualGmpS7K 1 y3 y4 yA gs a)
        (checkFinalsDualGmpS7K 1 y3 y4 yA gs (Nat.add a W)) (Nat.beq cs 0) =
      checkFinalsDualGmpS7K 1 y3 y4 yA gs (Nat.add a (Nat.mul (Nat.sub 1 cs) W)) := fun gs a cs W
        hcs => by
    have := Nat.ble_eq.mp hcs
    match cs with
    | 0 => change checkFinalsDualGmpS7K 1 y3 y4 yA gs (a + W) = checkFinalsDualGmpS7K 1 y3 y4 yA gs
      (a + 1 * W); rw [Nat.one_mul]
    | 1 => change checkFinalsDualGmpS7K 1 y3 y4 yA gs a = checkFinalsDualGmpS7K 1 y3 y4 yA gs (a + 0
      * W); simp
    | _ + 2 => omega
  have hsf_k : ∀ (l : List Nat), squanderFaceFastS7AK (listLenS7AK l 0) = squanderFaceFastK
    (listLenK l 0) := fun l => by
    have hlen_k : listLenK l 0 = listLenAux l 0 := listLenK_eq l 0
    have hlen_a : listLenS7AK l 0 = listLenAux l 0 := listLenS7AK_eq l 0
    rw [hlen_k, hlen_a, squanderFaceFastS7AK_eq, squanderFaceFastK_eq]
  rw [← checkFinalsDualGmpS7K_eq]
  induction fs generalizing acc with
  | nil => rfl
  | cons f fs ih =>
    rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | ⟨h, tl⟩⟩⟩⟩⟩⟩⟩
    · change checkFinalsDualGmpD1S7AK y3 y4 yA fs (Nat.add acc (squanderFaceFastS7AK (listLenS7AK []
      0))) =
        checkFinalsDualGmpS7K 1 y3 y4 yA fs (Nat.add acc (Nat.mul 1 (squanderFaceFastK (listLenK []
          0))))
      rw [hmul1, hsf_k]; exact ih _
    · change checkFinalsDualGmpD1S7AK y3 y4 yA fs (Nat.add acc (squanderFaceFastS7AK (listLenS7AK
      [a] 0))) =
        checkFinalsDualGmpS7K 1 y3 y4 yA fs (Nat.add acc (Nat.mul 1 (squanderFaceFastK (listLenK [a]
          0))))
      rw [hmul1, hsf_k]; exact ih _
    · change checkFinalsDualGmpD1S7AK y3 y4 yA fs (Nat.add acc (squanderFaceFastS7AK (listLenS7AK
      [a, b] 0))) =
        checkFinalsDualGmpS7K 1 y3 y4 yA fs (Nat.add acc (Nat.mul 1 (squanderFaceFastK (listLenK [a,
          b] 0))))
      rw [hmul1, hsf_k]; exact ih _
    · change Bool.rec (motive := fun _ => Option Nat) none (checkFinalsDualGmpD1S7AK y3 y4 yA fs
      acc) _ =
        Bool.rec (motive := fun _ => Option Nat) none (checkFinalsDualGmpS7K 1 y3 y4 yA fs acc) _
      simp only [hsh4]; rw [ih]; rfl
    · change Bool.rec (motive := fun _ => Option Nat) none
        (Bool.rec (motive := fun _ => Option Nat) (checkFinalsDualGmpD1S7AK y3 y4 yA fs acc)
          (checkFinalsDualGmpD1S7AK y3 y4 yA fs (Nat.add acc 2058)) _) _ =
        Bool.rec (motive := fun _ => Option Nat) none (checkFinalsDualGmpS7K 1 y3 y4 yA fs _) _
      simp only [hsh4, getDual16K]; rw [ih, ih]
      cases hcs : Nat.ble _ 1
      · rfl
      · exact hd1 fs acc _ 2058 hcs
    · change Bool.rec (motive := fun _ => Option Nat) none
        (Bool.rec (motive := fun _ => Option Nat) (checkFinalsDualGmpD1S7AK y3 y4 yA fs acc)
          (checkFinalsDualGmpD1S7AK y3 y4 yA fs (Nat.add acc 4819)) _) _ =
        Bool.rec (motive := fun _ => Option Nat) none (checkFinalsDualGmpS7K 1 y3 y4 yA fs _) _
      simp only [hsh4, getDual16K]; rw [ih, ih]
      cases hcs : Nat.ble _ 1
      · rfl
      · exact hd1 fs acc _ 4819 hcs
    · change Bool.rec (motive := fun _ => Option Nat) none
        (Bool.rec (motive := fun _ => Option Nat) (checkFinalsDualGmpD1S7AK y3 y4 yA fs acc)
          (checkFinalsDualGmpD1S7AK y3 y4 yA fs (Nat.add acc 7120)) _) _ =
        Bool.rec (motive := fun _ => Option Nat) none (checkFinalsDualGmpS7K 1 y3 y4 yA fs _) _
      simp only [hsh4, getDual16K]; rw [ih, ih]
      cases hcs : Nat.ble _ 1
      · rfl
      · exact hd1 fs acc _ 7120 hcs
    · change checkFinalsDualGmpD1S7AK y3 y4 yA fs (Nat.add acc (squanderFaceFastS7AK (listLenS7AK (a
      :: b :: c :: d :: e :: g :: h :: tl) 0))) =
        checkFinalsDualGmpS7K 1 y3 y4 yA fs (Nat.add acc (Nat.mul 1 (squanderFaceFastK (listLenK (a
          :: b :: c :: d :: e :: g :: h :: tl) 0))))
      rw [hmul1, hsf_k]; exact ih _

private theorem farkasPassSmallS7AK_eq (effMaxF : Nat) (P : PeelState) (vc hGmp : Nat)
    (hnv16 : P.nv < 16) (hhGmp : ∀ v < 16, permBitsGet hGmp v = vCountHoles P v)
    (fuel code rhs0 y3 y4 yA y0 : Nat) (st5 : Nat × Nat × Nat × Nat × Nat)
    (h : farkasPassSmallS7AK effMaxF P.nv vc hGmp fuel code rhs0 y3 y4 yA y0 = some st5) :
    let ds := unpackSmallDualsS7 fuel code
    sumDualRhsGmpS7 effMaxF P vc ds rhs0 = some st5.1 ∧
    buildDualGmpS7 ds y3 y4 yA = (st5.2.1, st5.2.2.1, st5.2.2.2.1) ∧
    y0BuildSpec ds y0 = st5.2.2.2.2 ∧
    y0SumSpec ds ≤ fuel * 255 ∧
    (∀ d ∈ ds, d.1 = 0 → d.2.1 < 16) := by
  have hsh4 : ∀ v, Nat.shiftLeft v 4 = Nat.mul 16 v := fun v => by rw [nat_shiftLeft_eq]; change v *
    16 = 16 * v; exact Nat.mul_comm v 16
  induction fuel generalizing code rhs0 y3 y4 yA y0 with
  | zero =>
    change Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Nat)) none (some (rhs0, y3,
      y4, yA, y0)) (Nat.beq code 0) = some st5 at h
    cases hz : Nat.beq code 0
    · rw [hz] at h; cases h
    · rw [hz] at h; injection h with h5; subst h5
      exact ⟨rfl, rfl, rfl, Nat.zero_le _, fun _ hm => by cases hm⟩
  | succ f ih =>
    have hstep : farkasPassSmallS7AK effMaxF P.nv vc hGmp (f + 1) code rhs0 y3 y4 yA y0 =
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Nat))
          (let e := Nat.land code 16383; let vk := Nat.land e 63; let kind := Nat.shiftRight vk 4
           let v := Nat.land vk 15; let y := Nat.shiftRight e 6; let code' := Nat.shiftRight code 14
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Nat))
             (let x := Nat.land (Nat.shiftRight vc (Nat.shiftLeft v 4)) 65535
              let t := Nat.land x 15; let q := Nat.land (Nat.shiftRight x 4) 15
              let r5 := Nat.land (Nat.shiftRight x 8) 15; let r6 := Nat.shiftRight x 12
              let h := Nat.land (Nat.shiftRight hGmp (Nat.shiftLeft v 2)) 15
              let dy := Nat.shiftLeft y (Nat.shiftLeft v 4)
              Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Nat))
                (Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Nat)) none
                  (Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Nat))
                    (Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Nat)) none
                      (farkasPassSmallS7AK effMaxF P.nv vc hGmp f code' (Nat.add rhs0 (Nat.mul y
                        (tqExcessS7K t q r5 r6))) (Nat.add y3 dy) (Nat.add y4 dy) yA y0)
                      (Nat.beq kind 2))
                    (farkasPassSmallS7AK effMaxF P.nv vc hGmp f code' (Nat.add rhs0 (Nat.mul y
                      (triExcessS7K t q r5 r6))) (Nat.add y3 dy) y4 yA y0)
                    (Nat.beq kind 1))
                  (Nat.beq h 0))
                (farkasPassSmallS7AK effMaxF P.nv vc hGmp f code' (Nat.add rhs0 (Nat.mul y
                  (minVertexWeightS7FastK effMaxF t q r5 r6 h))) (Nat.add y3 dy) (Nat.add y4 dy)
                  (Nat.add yA dy) (Nat.add y0 dy))
                (Nat.beq kind 0))
             none (Nat.ble P.nv v))
          (some (rhs0, y3, y4, yA, y0)) (Nat.beq code 0) := rfl
    rw [hstep] at h; unfold unpackSmallDualsS7; dsimp only at h ⊢
    by_cases hz : Nat.beq code 0 = true
    · simp only [hz] at h; simp only [hz, ↓reduceIte]; injection h with h5; subst h5
      exact ⟨rfl, rfl, rfl, Nat.zero_le _, fun _ hm => by cases hm⟩
    · simp only [Bool.eq_false_iff.mpr hz, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have he_eq : Nat.land code 16383 = Nat.mod code 16384 := land_shift_sub_one_eq_mod code 14
      have hvk_eq : Nat.land (Nat.mod code 16384) 63 = Nat.mod (Nat.mod code 16384) 64 :=
        land_63_eq_mod64 _
      have hk_eq : Nat.shiftRight (Nat.mod (Nat.mod code 16384) 64) 4 = Nat.div (Nat.mod (Nat.mod
        code 16384) 64) 16 := shiftRight_4_eq_div16 _
      have hv_eq : Nat.land (Nat.mod (Nat.mod code 16384) 64) 15 = Nat.mod (Nat.mod (Nat.mod code
        16384) 64) 16 := land_15_eq_mod16 _
      have hy_eq : Nat.shiftRight (Nat.mod code 16384) 6 = Nat.div (Nat.mod code 16384) 64 :=
        shiftRight_6_eq_div64 _
      have hc'_eq : Nat.shiftRight code 14 = Nat.div code 16384 := shiftRight_eq_div_shift code 14
      rw [he_eq, hvk_eq, hk_eq, hv_eq, hy_eq, hc'_eq] at h
      let e := Nat.mod code 16384; let vk := Nat.mod e 64; let kind := Nat.div vk 16; let v :=
        Nat.mod vk 16; let y := Nat.div e 64; let code' := Nat.div code 16384
      have hy_le : y ≤ 255 := by have : e < 16384 := Nat.mod_lt code (by decide); change e / 64 ≤
        255; omega
      by_cases hnv : Nat.ble P.nv v = true
      · rw [show Nat.ble P.nv (Nat.mod (Nat.mod (Nat.mod code 16384) 64) 16) = true from hnv] at h;
        cases h
      · rw [show Nat.ble P.nv (Nat.mod (Nat.mod (Nat.mod code 16384) 64) 16) = false from
        Bool.eq_false_iff.mpr hnv] at h
        have hv16 : v < 16 := Nat.lt_trans (Nat.lt_of_not_le fun hl => hnv (Nat.ble_eq.mpr hl))
          hnv16
        have hh_eq : Nat.land (Nat.shiftRight hGmp (Nat.shiftLeft v 2)) 15 = vCountHoles P v := by
          have := permBitsGetS7AK_eq hGmp v; unfold permBitsGetS7AK at this; rw [this, hhGmp v hv16]
        have hvc := getVCGmp_bit_eq vc v
        have hdy : Nat.shiftLeft y (Nat.mul 16 v) = y * pow16v v := by rw [pow16v_eq_shift,
          nat_shiftLeft_eq, nat_shiftLeft_eq, Nat.one_mul]
        rw [hsh4, hh_eq, minVertexWeightS7FastK_eq, minVertexWeightS7K_eq, triExcessS7K_eq,
          tqExcessS7K_eq, hdy] at h
        unfold sumDualRhsGmpS7 buildDualGmpS7 y0BuildSpec y0SumSpec
        simp only [Bool.eq_false_iff.mpr hnv, Bool.false_eq_true, ↓reduceIte]
        by_cases hk0 : Nat.beq kind 0 = true
        · rw [show Nat.beq (Nat.div (Nat.mod (Nat.mod code 16384) 64) 16) 0 = true from hk0] at h
          have hk0_u : Nat.beq (Nat.div (Nat.mod (Nat.mod code 16384) 64) 16) 0 = true := hk0
          simp only [hk0_u, ↓reduceIte, show Nat.ble P.nv (Nat.mod (Nat.mod (Nat.mod code 16384) 64)
            16) = false from Bool.eq_false_iff.mpr hnv, Bool.false_eq_true]
          rcases ih code' _ _ _ _ _ h with ⟨hr, hb, hy0, hys, hd16⟩
          refine ⟨by rw [← hvc]; exact hr, hb, hy0, Nat.le_trans (Nat.add_le_add hys hy_le) (by rw
            [Nat.add_mul, Nat.one_mul]), fun d hm hkd => ?_⟩
          rcases List.mem_cons.mp hm with rfl | hm'; exact hv16; exact hd16 d hm' hkd
        · have hk0b := Bool.eq_false_iff.mpr hk0
          rw [show Nat.beq (Nat.div (Nat.mod (Nat.mod code 16384) 64) 16) 0 = false from hk0b] at h
          have hk0b_u : Nat.beq (Nat.div (Nat.mod (Nat.mod code 16384) 64) 16) 0 = false := hk0b
          simp only [hk0b_u, Bool.false_eq_true, ↓reduceIte, show Nat.ble P.nv (Nat.mod (Nat.mod
            (Nat.mod code 16384) 64) 16) = false from Bool.eq_false_iff.mpr hnv]
          by_cases hh0 : Nat.beq (vCountHoles P v) 0 = true
          · simp only [hh0] at h
            have hh0_u : Nat.beq (vCountHoles P (Nat.mod (Nat.mod (Nat.mod code 16384) 64) 16)) 0 =
              true := hh0
            have hnot0 : ∀ d ∈ (kind, v, y) :: unpackSmallDualsS7 f code', (∀ d' ∈
              unpackSmallDualsS7 f code', d'.1 = 0 → d'.2.1 < 16) → d.1 = 0 → d.2.1 < 16 := fun d hm
              hrest hkd => by
              rcases List.mem_cons.mp hm with rfl | hm'; exfalso; dsimp only at hkd; rw [hkd] at
                hk0b; cases hk0b; exact hrest d hm' hkd
            by_cases hk1 : Nat.beq kind 1 = true
            · rw [show Nat.beq (Nat.div (Nat.mod (Nat.mod code 16384) 64) 16) 1 = true from hk1] at
              h
              simp only [show Nat.beq (Nat.div (Nat.mod (Nat.mod code 16384) 64) 16) 1 = true from
                hk1, hh0_u, ↓reduceIte]
              rcases ih code' _ _ _ _ _ h with ⟨hr, hb, hy0, hys, hd16⟩
              exact ⟨by rw [← hvc]; exact hr, hb, hy0, Nat.le_trans hys (by rw [Nat.add_mul,
                Nat.one_mul]; exact Nat.le_add_right _ 255), fun d hm => hnot0 d hm hd16⟩
            · have hk1b := Bool.eq_false_iff.mpr hk1
              rw [show Nat.beq (Nat.div (Nat.mod (Nat.mod code 16384) 64) 16) 1 = false from hk1b]
                at h
              simp only [show Nat.beq (Nat.div (Nat.mod (Nat.mod code 16384) 64) 16) 1 = false from
                hk1b, Bool.false_eq_true, ↓reduceIte]
              by_cases hk2 : Nat.beq kind 2 = true
              · rw [show Nat.beq (Nat.div (Nat.mod (Nat.mod code 16384) 64) 16) 2 = true from hk2]
                at h
                simp only [show Nat.beq (Nat.div (Nat.mod (Nat.mod code 16384) 64) 16) 2 = true from
                  hk2, hh0_u, ↓reduceIte]
                rcases ih code' _ _ _ _ _ h with ⟨hr, hb, hy0, hys, hd16⟩
                exact ⟨by rw [← hvc]; exact hr, hb, hy0, Nat.le_trans hys (by rw [Nat.add_mul,
                  Nat.one_mul]; exact Nat.le_add_right _ 255), fun d hm => hnot0 d hm hd16⟩
              · rw [show Nat.beq (Nat.div (Nat.mod (Nat.mod code 16384) 64) 16) 2 = false from
                Bool.eq_false_iff.mpr hk2] at h; cases h
          · simp only [Bool.eq_false_iff.mpr hh0] at h; cases h

theorem pruneFarkasSmallS7AK_imp {maxFace : Nat} {P : PeelState} {nf fsq vc adj fmask D code : Nat}
    (hinv : StateInv P nf fsq vc adj fmask)
    (hhs : ∀ h ∈ P.holes, h.Nodup ∧ ∀ x ∈ h, x < 16)
    (hbnd : ∀ v < 16, vCountHolesAux v P.holes 0 < 16)
    (h : pruneFarkasSmallS7AK maxFace P fsq vc D code = true) :
    pruneFarkasGmpS7 maxFace P D (unpackSmallDualsS7 32 code) = true := by
  unfold pruneFarkasSmallS7AK at h; unfold pruneFarkasGmpS7
  by_cases hD : Nat.beq D 0 = true; simp only [hD] at h; cases h
  simp only [Bool.eq_false_iff.mpr hD, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have hsq : faceSqSum P.finals = (scanFinalsGmp P.finals 0 0).1 := (faceSqSum_eq_scanFinalsGmp
    P.finals 0 0).symm
  rw [hinv.2.2.2.2.1, hsq, hinv.2.2.2.2.2.2.1, effSplitMaxFaceS7K_eq, scanHolesGmpS7AK_eq] at h
  have hhGmp : ∀ v < 16, permBitsGet (scanHolesGmp P.holes 0) v = vCountHoles P v := fun v hv =>
    scanHolesGmp_eq hhs hbnd v hv
  cases hfp : farkasPassSmallS7AK (effSplitMaxFaceS7 maxFace (scanFinalsGmp P.finals 0 0).1) P.nv
    (scanFinalsGmp P.finals 0 0).2 (scanHolesGmp P.holes 0) 32 code 0 0 0 0 0
  · rw [hfp] at h; cases h
  · rw [hfp] at h; dsimp only at h; rename_i st5
    rcases farkasPassSmallS7AK_eq _ P _ _ hinv.1 hhGmp 32 code 0 0 0 0 0 st5 hfp with ⟨hr, hb, hy0,
      hys, hd16⟩
    rw [hr, hb]; dsimp only
    have hfopt : Bool.rec (checkFinalsDualGmpS7AK D st5.2.1 st5.2.2.1 st5.2.2.2.1 P.finals st5.1)
        (checkFinalsDualGmpD1S7AK st5.2.1 st5.2.2.1 st5.2.2.2.1 P.finals st5.1) (Nat.beq D 1) =
        checkFinalsDualGmpS7 D st5.2.1 st5.2.2.1 st5.2.2.2.1 P.finals st5.1 := by
      cases hD1 : Nat.beq D 1
      · exact checkFinalsDualGmpS7AK_eq_spec D _ _ _ _ _
      · rw [Nat.eq_of_beq_eq_true hD1]; exact checkFinalsDualGmpD1S7AK_eq_spec _ _ _ _ _
    rw [hfopt] at h
    cases hcf : checkFinalsDualGmpS7 D st5.2.1 st5.2.2.1 st5.2.2.2.1 P.finals st5.1
    · rw [hcf] at h; cases h
    · rw [hcf] at h; dsimp only at h ⊢
      cases hh : checkHolesDualY0S7A D st5.2.2.2.2 P.holes
      · rw [hh] at h; cases h
      · rw [hh] at h; rw [← hy0] at hh
        rw [checkHolesDualY0S7A_imp D _ P.holes hd16 (by omega) hh]
        exact h

private theorem unpackMaskDualsS7_eq_range (mask : Nat) :
    ∀ fuel v, unpackMaskDualsS7 v fuel (Nat.shiftRight mask v) =
      ((List.range fuel).filter fun i => mask.testBit (v + i)).map fun i => (0, v + i, 1) := by
  intro fuel
  induction fuel with
  | zero => intro _; simp [unpackMaskDualsS7]
  | succ f ih =>
    intro v
    have hdiv : Nat.div (Nat.shiftRight mask v) 2 = Nat.shiftRight mask (v + 1) := by
      rw [shiftRight_eq_div_shift, shiftRight_eq_div_shift, nat_shiftLeft_eq, nat_shiftLeft_eq,
        Nat.one_mul, Nat.one_mul]
      change (mask / 2 ^ v) / 2 = mask / 2 ^ (v + 1); rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    have hmod : Nat.mod (Nat.shiftRight mask v) 2 = if mask.testBit v then 1 else 0 := by
      rw [shiftRight_eq_div_shift, nat_shiftLeft_eq, Nat.one_mul, Nat.testBit_eq_decide_div_mod_eq]
      change (mask / 2 ^ v) % 2 = _
      cases hm : (mask / 2 ^ v) % 2 with
      | zero => decide
      | succ k =>
        have : (mask / 2 ^ v) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : k = 0 := by omega
        subst this; decide
    have hzero : Nat.beq (Nat.shiftRight mask v) 0 = true →
        ∀ i, mask.testBit (v + i) = false := fun hz i => by
      have hsr0 := Nat.eq_of_beq_eq_true hz
      rw [shiftRight_eq_div_shift, nat_shiftLeft_eq, Nat.one_mul] at hsr0
      change mask / 2 ^ v = 0 at hsr0
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul, hsr0,
        Nat.zero_div, Nat.zero_mod]; rfl
    unfold unpackMaskDualsS7
    by_cases hz : Nat.beq (Nat.shiftRight mask v) 0 = true
    · simp only [hz, ↓reduceIte]
      have hnil : (List.range (f + 1)).filter (fun i => mask.testBit (v + i)) = [] := by
        rw [List.filter_eq_nil_iff]; intro i _; rw [hzero hz i]; simp
      rw [hnil]; rfl
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, hdiv, ih (v + 1)]
      have hrange : List.range (f + 1) = 0 :: (List.range f).map (· + 1) := by
        rw [List.range_succ_eq_map]
      rw [hrange, List.filter_cons, List.filter_map]
      have hfn : (((List.range f).filter ((fun i => mask.testBit (v + i)) ∘ (· + 1))).map (· +
        1)).map (fun i => (0, v + i, 1)) =
          ((List.range f).filter fun i => mask.testBit (v + 1 + i)).map fun i => (0, v + 1 + i, 1)
            := by
        rw [List.map_map]
        have h1 : (fun i => mask.testBit (v + (i + 1))) = (fun i => mask.testBit (v + 1 + i)) :=
          funext fun i => by rw [show v + (i + 1) = v + 1 + i by omega]
        have h2 : (fun i => (0, v + (i + 1), 1)) = (fun i => (0, v + 1 + i, 1)) := funext fun i =>
          by rw [show v + (i + 1) = v + 1 + i by omega]
        change ((List.range f).filter fun i => mask.testBit (v + (i + 1))).map (fun i => (0, v + (i
          + 1), 1)) = _
        rw [h1, h2]
      simp only [Nat.add_zero, hmod]
      cases mask.testBit v <;> simp [hfn]

private theorem testBit_add_pow2_lt {a v u : Nat} (ha : a < 2 ^ v) :
    (a + 2 ^ v).testBit u = (a.testBit u || decide (u = v)) := by
  by_cases huv : u = v
  · subst huv
    have h1 : (a + 2 ^ u) / 2 ^ u = 1 := by rw [Nat.add_div_right _ (Nat.two_pow_pos u),
      Nat.div_eq_of_lt ha, Nat.zero_add]
    simp [Nat.testBit_eq_decide_div_mod_eq, h1]
  · rcases Nat.lt_or_gt_of_ne huv with hlt | hgt
    · have hp : 2 ^ v = 2 ^ (v - u) * 2 ^ u := by rw [← Nat.pow_add, show v - u + u = v by omega]
      have h2d : 2 ∣ 2 ^ (v - u) := by
        rw [show v - u = 1 + (v - u - 1) by omega, Nat.pow_add, Nat.pow_one]; exact
          Nat.dvd_mul_right 2 _
      rcases h2d with ⟨q, hq⟩
      have hd : ((a + 2 ^ v) / 2 ^ u) % 2 = (a / 2 ^ u) % 2 := by
        rw [hp, Nat.add_mul_div_right _ _ (Nat.two_pow_pos u), hq, Nat.add_mul_mod_self_left]
      simp [Nat.testBit_eq_decide_div_mod_eq, hd, huv]
    · have hlt_sum : a + 2 ^ v < 2 ^ u := by
        have h1 : 2 ^ (v + 1) ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ (v + 1) = 2 ^ v + 2 ^ v := by rw [Nat.pow_succ]; omega
        omega
      have hlt_a : a < 2 ^ u := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt_sum, Nat.div_eq_of_lt hlt_a, huv]

private theorem testBit_lt_two_pow {a v u : Nat} (ha : a < 2 ^ v) (hu : v ≤ u) : a.testBit u = false
  := by
  have hlt : a < 2 ^ u := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hu)
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt, Nat.zero_mod]; rfl

private theorem placedFaceW_def : ∀ f : List Nat,
    (match f.length with | 4 => 2058 | 5 => 4819 | 6 => 7120 | _ => 0) =
      match f with | [_, _, _, _] => 2058 | [_, _, _, _, _] => 4819 | [_, _, _, _, _, _] => 7120 | _
        => 0
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | _ :: _ ::
    _ :: _ :: _ :: _ :: _ :: _ => rfl

private theorem maskLoopS7AK_sound (effMaxF nv vc fmask hGmp mask0 fsq0 : Nat) :
    ∀ fuel v mask usedF rhs pfsq maskPref,
      v + fuel ≤ 16 →
      maskPref < 2 ^ v →
      (∀ u, maskPref.testBit u = true → mask0.testBit u = true) →
      (∀ u, maskPref.testBit u = true → u < nv ∧ u < 16) →
      (∀ i < 32, usedF.testBit i = true ↔ ∃ u < v, maskPref.testBit u = true ∧ fmask.testBit (32 * u
        + i) = true) →
      (∀ u1 u2, u1 < v → u2 < v → u1 ≠ u2 → maskPref.testBit u1 = true → maskPref.testBit u2 = true
        → fmaskDisjointS7A fmask u1 u2 = true) →
      rhs = (((List.range v).filter maskPref.testBit).map fun u => minVertexWeightS7 effMaxF
        (getVCGmp vc u) (permBitsGet hGmp u)).sum + fsq0 →
      pfsq = (((List.range v).filter maskPref.testBit).map fun u => placedFaceSq (getVCGmp vc
        u)).sum →
      (∀ u < fuel, mask.testBit u = true → mask0.testBit (v + u) = true) →
      maskLoopS7AK effMaxF nv vc fmask hGmp fuel v mask usedF rhs pfsq = true →
      ∃ maskS : Nat, maskS < 2 ^ 16 ∧
        (∀ u, maskS.testBit u = true → mask0.testBit u = true) ∧
        (∀ u, maskS.testBit u = true → u < nv ∧ u < 16) ∧
        (∀ u1 u2, u1 ≠ u2 → maskS.testBit u1 = true → maskS.testBit u2 = true → fmaskDisjointS7A
          fmask u1 u2 = true) ∧
        15410 + (((List.range 16).filter maskS.testBit).map fun u => placedFaceSq (getVCGmp vc
          u)).sum ≤
          (((List.range 16).filter maskS.testBit).map fun u => minVertexWeightS7 effMaxF (getVCGmp
            vc u) (permBitsGet hGmp u)).sum + fsq0 := by
  have hsh4 : ∀ v, Nat.shiftLeft v 4 = Nat.mul 16 v := fun v => by rw [nat_shiftLeft_eq]; change v *
    16 = 16 * v; exact Nat.mul_comm v 16
  have hsh5 : ∀ v, Nat.shiftLeft v 5 = Nat.mul 32 v := fun v => by rw [nat_shiftLeft_eq]; change v *
    32 = 32 * v; exact Nat.mul_comm v 32
  have hfin_pref : ∀ (v maskPref : Nat), v ≤ 16 → maskPref < 2 ^ v →
      (List.range 16).filter maskPref.testBit = (List.range v).filter maskPref.testBit := fun v
        maskPref hv hlt => by
    rw [show (16 : Nat) = v + (16 - v) by omega, List.range_add, List.filter_append]
    have hnil : ((List.range (16 - v)).map (v + ·)).filter maskPref.testBit = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      rw [testBit_lt_two_pow hlt (by omega)]; simp
    rw [hnil, List.append_nil]
  have hclose : ∀ (v maskPref : Nat), v ≤ 16 → maskPref < 2 ^ v →
      (∀ u, maskPref.testBit u = true → mask0.testBit u = true) →
      (∀ u, maskPref.testBit u = true → u < nv ∧ u < 16) →
      (∀ u1 u2, u1 < v → u2 < v → u1 ≠ u2 → maskPref.testBit u1 = true → maskPref.testBit u2 = true
        → fmaskDisjointS7A fmask u1 u2 = true) →
      Nat.ble (15410 + (((List.range v).filter maskPref.testBit).map fun u => placedFaceSq (getVCGmp
        vc u)).sum)
              ((((List.range v).filter maskPref.testBit).map fun u => minVertexWeightS7 effMaxF
                (getVCGmp vc u) (permBitsGet hGmp u)).sum + fsq0) = true →
      ∃ maskS : Nat, maskS < 2 ^ 16 ∧
        (∀ u, maskS.testBit u = true → mask0.testBit u = true) ∧
        (∀ u, maskS.testBit u = true → u < nv ∧ u < 16) ∧
        (∀ u1 u2, u1 ≠ u2 → maskS.testBit u1 = true → maskS.testBit u2 = true → fmaskDisjointS7A
          fmask u1 u2 = true) ∧
        15410 + (((List.range 16).filter maskS.testBit).map fun u => placedFaceSq (getVCGmp vc
          u)).sum ≤
          (((List.range 16).filter maskS.testBit).map fun u => minVertexWeightS7 effMaxF (getVCGmp
            vc u) (permBitsGet hGmp u)).sum + fsq0 := by
    intro v maskPref hv hlt hm0 hnv hdisj hle
    have hfp := hfin_pref v maskPref hv hlt
    refine ⟨maskPref, Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hv), hm0, hnv, ?_, by
      rw [hfp]; exact Nat.ble_eq.mp hle⟩
    intro u1 u2 hne h1 h2
    have hu1 : u1 < v := Nat.lt_of_not_ge fun hge => by rw [testBit_lt_two_pow hlt hge] at h1; cases
      h1
    have hu2 : u2 < v := Nat.lt_of_not_ge fun hge => by rw [testBit_lt_two_pow hlt hge] at h2; cases
      h2
    exact hdisj u1 u2 hu1 hu2 hne h1 h2
  intro fuel
  induction fuel with
  | zero =>
    intro v mask usedF rhs pfsq maskPref hvf hlt hm0 hnv hused hdisj hrhs hpfsq _ hloop
    change Nat.ble (Nat.add 15410 pfsq) rhs = true at hloop
    rw [nat_add_eq, hrhs, hpfsq] at hloop
    exact hclose v maskPref (by omega) hlt hm0 hnv hdisj hloop
  | succ f ih =>
    intro v mask usedF rhs pfsq maskPref hvf hlt hm0 hnv hused hdisj hrhs hpfsq hmask hloop
    have hstep : maskLoopS7AK effMaxF nv vc fmask hGmp (f + 1) v mask usedF rhs pfsq =
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (maskLoopS7AK effMaxF nv vc fmask hGmp f (Nat.add v 1) (Nat.shiftRight mask 1) usedF rhs
              pfsq)
            (Bool.rec (motive := fun _ => Bool) false
              (let fm := Nat.land (Nat.shiftRight fmask (Nat.shiftLeft v 5)) 4294967295
               Bool.rec (motive := fun _ => Bool) false
                 (let x := Nat.land (Nat.shiftRight vc (Nat.shiftLeft v 4)) 65535
                  let t := Nat.land x 15; let q := Nat.land (Nat.shiftRight x 4) 15
                  let r5 := Nat.land (Nat.shiftRight x 8) 15; let r6 := Nat.shiftRight x 12
                  let h := Nat.land (Nat.shiftRight hGmp (Nat.shiftLeft v 2)) 15
                  let pl := Nat.add (Nat.add (Nat.mul 2058 q) (Nat.mul 4819 r5)) (Nat.mul 7120 r6)
                  let w := minVertexWeightS7FastK effMaxF t q r5 r6 h
                  maskLoopS7AK effMaxF nv vc fmask hGmp f (Nat.add v 1) (Nat.shiftRight mask 1)
                    (Nat.lor usedF fm) (Nat.add rhs w) (Nat.add pfsq pl))
                 (Nat.beq (Nat.land usedF fm) 0))
              (Nat.ble (Nat.add v 1) nv))
            (Nat.beq (Nat.land mask 1) 1))
          (Nat.ble (Nat.add 15410 pfsq) rhs)
          (Nat.beq mask 0) := rfl
    rw [hstep] at hloop; dsimp only at hloop
    by_cases hz : Nat.beq mask 0 = true
    · simp only [hz] at hloop; rw [nat_add_eq, hrhs, hpfsq] at hloop
      exact hclose v maskPref (by omega) hlt hm0 hnv hdisj hloop
    · simp only [Bool.eq_false_iff.mpr hz] at hloop
      have hsr_m : ∀ u, (Nat.shiftRight mask 1).testBit u = mask.testBit (u + 1) := fun u => by
        rw [shiftRight_eq_div_shift, nat_shiftLeft_eq, Nat.one_mul,
          Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        change decide (mask / 2 / 2 ^ u % 2 = 1) = decide (mask / 2 ^ (u + 1) % 2 = 1)
        rw [show (2 : Nat) ^ (u + 1) = 2 * 2 ^ u by rw [Nat.pow_succ]; exact Nat.mul_comm _ 2, ←
          Nat.div_div_eq_div_mul]
      have hmask' : ∀ u < f, (Nat.shiftRight mask 1).testBit u = true → mask0.testBit (v + 1 + u) =
        true := fun u hu ht => by
        rw [hsr_m] at ht; have := hmask (u + 1) (by omega) ht; rwa [show v + (u + 1) = v + 1 + u by
          omega] at this
      by_cases hbit : Nat.beq (Nat.land mask 1) 1 = true
      · simp only [hbit] at hloop
        by_cases hvnv : Nat.ble (Nat.add v 1) nv = true
        · simp only [hvnv] at hloop
          have hvnv' : v < nv := by have := Nat.ble_eq.mp hvnv; rw [nat_add_eq] at this; omega
          cases hfmd : Nat.beq (Nat.land usedF (Nat.land (Nat.shiftRight fmask (Nat.shiftLeft v 5))
            4294967295)) 0
          · rw [hfmd] at hloop; cases hloop
          · rw [hfmd] at hloop; dsimp only at hloop
            have hfmd0 := Nat.eq_of_beq_eq_true hfmd
            have hmv0 : mask.testBit 0 = true := by
              rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [Nat.pow_zero, Nat.div_one]
              have := Nat.eq_of_beq_eq_true hbit; rw [show Nat.land mask 1 = mask % 2 from
                land_1_eq_mod2 mask] at this; simp [this]
            have hfm_bit : ∀ i < 32, (Nat.land (Nat.shiftRight fmask (Nat.shiftLeft v 5))
              4294967295).testBit i = fmask.testBit (32 * v + i) := fun i hi => by
              rw [land_4294967295_eq_mod, hsh5,
                shiftRight_eq_div_shift, nat_shiftLeft_eq, Nat.one_mul,
                  Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
              have hp : (4294967296 : Nat) = 2 ^ (32 - i) * 2 ^ i := by rw [← Nat.pow_add, show 32 -
                i + i = 32 by omega]
              have h2d : 2 ∣ 2 ^ (32 - i) := by rw [show 32 - i = 1 + (32 - i - 1) by omega,
                Nat.pow_add, Nat.pow_one]; exact Nat.dvd_mul_right 2 _
              rcases h2d with ⟨q, hq⟩
              change decide ((fmask / 2 ^ (32 * v)) % 4294967296 / 2 ^ i % 2 = 1) = decide (fmask /
                2 ^ (32 * v + i) % 2 = 1)
              rw [hp, Nat.mul_comm (2 ^ (32 - i)), Nat.mod_mul_right_div_self, hq,
                Nat.mod_mul_right_mod, Nat.div_div_eq_div_mul, ← Nat.pow_add]
            let maskPref' := maskPref + 2 ^ v
            have hlt' : maskPref' < 2 ^ (v + 1) := by
              have hpw : 2 ^ (v + 1) = 2 ^ v + 2 ^ v := by rw [Nat.pow_succ, Nat.mul_two]
              dsimp only [maskPref']; omega
            have hrange : (List.range (v + 1)).filter maskPref'.testBit = (List.range v).filter
              maskPref.testBit ++ [v] := by
              rw [List.range_succ, List.filter_append, List.filter_singleton]
              have hf1 : (List.range v).filter maskPref'.testBit = (List.range v).filter
                maskPref.testBit :=
                List.filter_congr fun u hu => by rw [testBit_add_pow2_lt hlt]; have :=
                  List.mem_range.mp hu; simp [show u ≠ v by omega]
              rw [hf1, testBit_add_pow2_lt hlt]; simp
            have hvc := getVCGmp_bit_eq vc v; dsimp only at hvc
            have hh_eq : Nat.land (Nat.shiftRight hGmp (Nat.shiftLeft v 2)) 15 = permBitsGet hGmp v
              := by
              have := permBitsGetS7AK_eq hGmp v; unfold permBitsGetS7AK at this; exact this
            rw [hsh4, hh_eq, minVertexWeightS7FastK_eq, minVertexWeightS7K_eq] at hloop
            have hvc_r : (⟨Nat.land (Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535) 15, Nat.land
              (Nat.shiftRight (Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535) 4) 15, Nat.land
              (Nat.shiftRight (Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535) 8) 15,
              Nat.shiftRight (Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535) 12⟩ : VCountP) =
              getVCGmp vc v := hvc
            rw [hvc_r] at hloop
            refine ih (v + 1) (Nat.shiftRight mask 1) (Nat.lor usedF (Nat.land (Nat.shiftRight fmask
              (Nat.shiftLeft v 5)) 4294967295))
              _ _ maskPref' (by omega) hlt'
              (fun u hu => by rw [testBit_add_pow2_lt hlt] at hu; rcases Bool.or_eq_true_iff.mp hu
                with h1 | h2; exact hm0 u h1; rw [of_decide_eq_true h2]; simpa using hmask 0 (by
                omega) hmv0)
              (fun u hu => by rw [testBit_add_pow2_lt hlt] at hu; rcases Bool.or_eq_true_iff.mp hu
                with h1 | h2; exact hnv u h1; rw [of_decide_eq_true h2]; exact ⟨hvnv', by omega⟩)
              (fun i hi => by
                rw [show Nat.lor usedF _ = usedF ||| _ from rfl, Nat.testBit_or,
                  Bool.or_eq_true_iff, hused i hi, hfm_bit i hi]; constructor
                · rintro (⟨u, huv, hu, hfi⟩ | hfv)
                  · exact ⟨u, by omega, by rw [testBit_add_pow2_lt hlt]; simp [hu], hfi⟩
                  · exact ⟨v, by omega, by rw [testBit_add_pow2_lt hlt]; simp, hfv⟩
                · rintro ⟨u, huv, hu, hfi⟩; rw [testBit_add_pow2_lt hlt] at hu
                  rcases Bool.or_eq_true_iff.mp hu with h1 | h2
                  · exact Or.inl ⟨u, by have hne_u : u ≠ v := (fun he => by subst he; rw
                    [testBit_lt_two_pow hlt (Nat.le_refl _)] at h1; cases h1); omega, h1, hfi⟩
                  · rw [of_decide_eq_true h2] at hfi; exact Or.inr hfi)
              (fun u1 u2 hu1 hu2 hne h1 h2 => by
                have hdisj_v : ∀ u < v, maskPref.testBit u = true → fmaskDisjointS7A fmask u v =
                  true := fun u huv hu => by
                  unfold fmaskDisjointS7A; dsimp only
                  by_contra hne0
                  have hnz : Nat.land (Nat.land (Nat.shiftRight fmask (Nat.shiftLeft u 5))
                    4294967295) (Nat.land (Nat.shiftRight fmask (Nat.shiftLeft v 5)) 4294967295) ≠ 0
                    := fun hz => hne0 (Nat.beq_eq.mpr hz)
                  have ⟨i, hi_b⟩ : ∃ i, (Nat.land (Nat.land (Nat.shiftRight fmask (Nat.shiftLeft u
                    5)) 4294967295) (Nat.land (Nat.shiftRight fmask (Nat.shiftLeft v 5))
                    4294967295)).testBit i = true := by
                    cases hval : Nat.land (Nat.land (Nat.shiftRight fmask (Nat.shiftLeft u 5))
                      4294967295) (Nat.land (Nat.shiftRight fmask (Nat.shiftLeft v 5)) 4294967295)
                      with
                    | zero => exact False.elim (hnz hval)
                    | succ n =>
                      by_contra hno; push Not at hno
                      have hall : ∀ k, (n + 1).testBit k = false := fun k => by cases hk : (n +
                        1).testBit k; rfl; exact False.elim (hno k hk)
                      have : n + 1 = 0 := Nat.eq_of_testBit_eq fun k => by rw [hall k]; simp
                      omega
                  rw [show Nat.land _ _ = _ &&& _ from rfl, Nat.testBit_and] at hi_b
                  obtain ⟨hbu, hbv⟩ := Bool.and_eq_true_iff.mp hi_b
                  have hi32 : i < 32 := by
                    by_contra hge
                    rw [land_4294967295_eq_mod] at hbv
                    have hf_bit := testBit_lt_two_pow (a := (Nat.shiftRight fmask (Nat.shiftLeft v
                      5)) % 4294967296) (v := 32) (u := i)
                      (Nat.mod_lt _ (by decide : 0 < 2 ^ 32)) (by omega)
                    change ((fmask.shiftRight (v.shiftLeft 5)) % 4294967296).testBit i = true at hbv
                    rw [hf_bit] at hbv
                    cases hbv
                  have hfu : fmask.testBit (32 * u + i) = true := by
                    have hfm_u : (Nat.land (Nat.shiftRight fmask (Nat.shiftLeft u 5))
                      4294967295).testBit i = fmask.testBit (32 * u + i) := by
                      rw [land_4294967295_eq_mod, hsh5,
                        shiftRight_eq_div_shift, nat_shiftLeft_eq, Nat.one_mul,
                          Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
                      have hp : (4294967296 : Nat) = 2 ^ (32 - i) * 2 ^ i := by rw [← Nat.pow_add,
                        show 32 - i + i = 32 by omega]
                      have h2d : 2 ∣ 2 ^ (32 - i) := by rw [show 32 - i = 1 + (32 - i - 1) by omega,
                        Nat.pow_add, Nat.pow_one]; exact Nat.dvd_mul_right 2 _
                      rcases h2d with ⟨q, hq⟩
                      change decide ((fmask / 2 ^ (32 * u)) % 4294967296 / 2 ^ i % 2 = 1) = decide
                        (fmask / 2 ^ (32 * u + i) % 2 = 1)
                      rw [hp, Nat.mul_comm (2 ^ (32 - i)), Nat.mod_mul_right_div_self, hq,
                        Nat.mod_mul_right_mod, Nat.div_div_eq_div_mul, ← Nat.pow_add]
                    rwa [hfm_u] at hbu
                  have hused_i : usedF.testBit i = true := (hused i hi32).mpr ⟨u, huv, hu, hfu⟩
                  have hbad : (Nat.land usedF (Nat.land (Nat.shiftRight fmask (Nat.shiftLeft v 5))
                    4294967295)).testBit i = true := by
                    rw [show Nat.land _ _ = _ &&& _ from rfl, Nat.testBit_and, hused_i, hbv]; rfl
                  rw [hfmd0] at hbad; simp at hbad
                have hsym : ∀ a b, fmaskDisjointS7A fmask a b = fmaskDisjointS7A fmask b a := fun a
                  b => by
                  unfold fmaskDisjointS7A; dsimp only; rw [show Nat.land (Nat.land _ _) _ = Nat.land
                    _ (Nat.land _ _) from Nat.and_comm _ _]
                rw [testBit_add_pow2_lt hlt] at h1 h2
                rcases Bool.or_eq_true_iff.mp h1 with h1a | h1b <;> rcases Bool.or_eq_true_iff.mp h2
                  with h2a | h2b
                · exact hdisj u1 u2 (by have hne1 : u1 ≠ v := (fun he => by subst he; rw
                  [testBit_lt_two_pow hlt (Nat.le_refl _)] at h1a; cases h1a); omega)
                    (by have hne2 : u2 ≠ v := (fun he => by subst he; rw [testBit_lt_two_pow hlt
                      (Nat.le_refl _)] at h2a; cases h2a); omega) hne h1a h2a
                · rw [of_decide_eq_true h2b] at hne ⊢; exact hdisj_v u1 (by omega) h1a
                · rw [of_decide_eq_true h1b] at hne ⊢; rw [hsym]; exact hdisj_v u2 (by omega) h2a
                · exact False.elim (hne (by rw [of_decide_eq_true h1b, of_decide_eq_true h2b])))
              (by rw [hrange, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton, nat_add_eq, hrhs]; omega)
              (by rw [hrange, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton, nat_add_eq, hpfsq, ← hvc_r]; rfl)
              hmask' hloop
        · simp only [Bool.eq_false_iff.mpr hvnv] at hloop; cases hloop
      · simp only [Bool.eq_false_iff.mpr hbit] at hloop
        have hrange : (List.range (v + 1)).filter maskPref.testBit = (List.range v).filter
          maskPref.testBit := by
          rw [List.range_succ, List.filter_append, List.filter_singleton, testBit_lt_two_pow hlt
            (Nat.le_refl _)]; simp
        exact ih (v + 1) (Nat.shiftRight mask 1) usedF rhs pfsq maskPref (by omega)
          (Nat.lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by omega))) hm0 hnv
          (fun i hi => by rw [hused i hi]; constructor; rintro ⟨u, huv, hu, hfi⟩; exact ⟨u, by
            omega, hu, hfi⟩; rintro ⟨u, huv, hu, hfi⟩; exact ⟨u, by have hne : u ≠ v := (fun he =>
            by subst he; rw [testBit_lt_two_pow hlt (Nat.le_refl _)] at hu; cases hu); omega, hu,
            hfi⟩)
          (fun u1 u2 hu1 hu2 hne h1 h2 => hdisj u1 u2 (by have hne1 : u1 ≠ v := (fun he => by subst
            he; rw [testBit_lt_two_pow hlt (Nat.le_refl _)] at h1; cases h1); omega) (by have hne2 :
            u2 ≠ v := (fun he => by subst he; rw [testBit_lt_two_pow hlt (Nat.le_refl _)] at h2;
            cases h2); omega) hne h1 h2)
          (by rw [hrange]; exact hrhs) (by rw [hrange]; exact hpfsq) hmask' hloop

private theorem placedFaceSq_vCount_eq_face_sum (u : Nat) (fs : List (List Nat))
    (hvalid : AllFacesValid36 fs) (hnodup : ∀ f ∈ fs, f.Nodup) :
    placedFaceSq (vCountFinalsAux u fs 0 0 0 0) =
      (fs.map fun f => if u ∈ f then
        match f with | [_, _, _, _] => 2058 | [_, _, _, _, _] => 4819 | [_, _, _, _, _, _] => 7120 |
          _ => 0
        else 0).sum := by
  have hgen : ∀ (fs : List (List Nat)) t q r5 r6, AllFacesValid36 fs → (∀ f ∈ fs, f.Nodup) →
      placedFaceSq (vCountFinalsAux u fs t q r5 r6) = placedFaceSq ⟨t, q, r5, r6⟩ +
        (fs.map fun f => if u ∈ f then
          match f with | [_, _, _, _] => 2058 | [_, _, _, _, _] => 4819 | [_, _, _, _, _, _] => 7120
            | _ => 0
          else 0).sum := by
    intro fs; induction fs with
    | nil => intro t q r5 r6 _ _; simp [vCountFinalsAux]
    | cons f rest ih =>
      intro t q r5 r6 hval hnd
      have hf := hval.1; have hrest := hval.2.2.2.2; have hndr := fun g hg => hnd g
        (List.mem_cons_of_mem _ hg)
      unfold vCountFinalsAux
      have hstep3 : ∀ x1 x2 x3 : Nat, (Nat.beq u x1 || Nat.beq u x2 || Nat.beq u x3) = decide (u ∈
        [x1, x2, x3]) := fun x1 x2 x3 =>
        Bool.eq_iff_iff.mpr (by simp [Bool.or_eq_true, Nat.beq_eq, or_assoc])
      have hstep4 : ∀ x1 x2 x3 x4 : Nat, (Nat.beq u x1 || Nat.beq u x2 || Nat.beq u x3 || Nat.beq u
        x4) = decide (u ∈ [x1, x2, x3, x4]) := fun x1 x2 x3 x4 =>
        Bool.eq_iff_iff.mpr (by simp [Bool.or_eq_true, Nat.beq_eq, or_assoc])
      have hstep5 : ∀ x1 x2 x3 x4 x5 : Nat, (Nat.beq u x1 || Nat.beq u x2 || Nat.beq u x3 || Nat.beq
        u x4 || Nat.beq u x5) = decide (u ∈ [x1, x2, x3, x4, x5]) := fun x1 x2 x3 x4 x5 =>
        Bool.eq_iff_iff.mpr (by simp [Bool.or_eq_true, Nat.beq_eq, or_assoc])
      have hstep6 : ∀ x1 x2 x3 x4 x5 x6 : Nat, (Nat.beq u x1 || Nat.beq u x2 || Nat.beq u x3 ||
        Nat.beq u x4 || Nat.beq u x5 || Nat.beq u x6) = decide (u ∈ [x1, x2, x3, x4, x5, x6]) := fun
        x1 x2 x3 x4 x5 x6 =>
        Bool.eq_iff_iff.mpr (by simp [Bool.or_eq_true, Nat.beq_eq, or_assoc])
      rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩
      · dsimp only [List.length_nil] at hf; omega
      · dsimp only [List.length_cons, List.length_nil] at hf; omega
      · dsimp only [List.length_cons, List.length_nil] at hf; omega
      · simp only [vCountFinalsAux, listLenAux, hstep3]; by_cases hm : u ∈ [a, b, c] <;> (simp only
        [hm, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, List.map_cons,
        List.sum_cons]; rw [ih _ _ _ _ hrest hndr]; simp only [placedFaceSq]; omega)
      · simp only [vCountFinalsAux, listLenAux, hstep4]; by_cases hm : u ∈ [a, b, c, d] <;> (simp
        only [hm, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, List.map_cons,
        List.sum_cons]; rw [ih _ _ _ _ hrest hndr]; simp only [placedFaceSq]; omega)
      · simp only [vCountFinalsAux, listLenAux, hstep5]; by_cases hm : u ∈ [a, b, c, d, e] <;> (simp
        only [hm, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, List.map_cons,
        List.sum_cons]; rw [ih _ _ _ _ hrest hndr]; simp only [placedFaceSq]; omega)
      · simp only [vCountFinalsAux, listLenAux, hstep6]; by_cases hm : u ∈ [a, b, c, d, e, g] <;>
        (simp only [hm, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, List.map_cons,
        List.sum_cons]; rw [ih _ _ _ _ hrest hndr]; simp only [placedFaceSq]; omega)
      · have hle6 := hval.2.1; dsimp only [List.length_cons] at hle6; omega
  simpa [placedFaceSq] using hgen fs 0 0 0 0 hvalid hnodup

private theorem pruneMaskS7AK_imp {maxFace : Nat} {P : PeelState} {nf fsq vc adj fmask mask0 : Nat}
    (hinv : StateInv P nf fsq vc adj fmask)
    (hhs : ∀ h ∈ P.holes, h.Nodup ∧ ∀ x ∈ h, x < 16)
    (hbnd : ∀ v < 16, vCountHolesAux v P.holes 0 < 16)
    (hfn : ∀ f ∈ P.finals, f.Nodup)
    (h : pruneMaskS7AK maxFace P fsq vc fmask mask0 = true) :
    ∃ maskS : Nat, pruneFarkasGmpS7 maxFace P 1 (unpackMaskDualsS7 0 16 maskS) = true := by
  unfold pruneMaskS7AK at h
  cases hch : checkHolesMaskS7AK mask0 P.holes
  · rw [hch] at h; cases h
  · rw [hch] at h; dsimp only at h
    have hhuniq := checkHolesMaskS7AK_sound hch
    rw [effSplitMaxFaceS7K_eq, scanHolesGmpS7AK_eq] at h
    have hhGmp : ∀ v < 16, permBitsGet (scanHolesGmp P.holes 0) v = vCountHoles P v := fun v hv =>
      scanHolesGmp_eq hhs hbnd v hv
    have hml := maskLoopS7AK_sound (effSplitMaxFaceS7 maxFace fsq) P.nv vc fmask (scanHolesGmp
      P.holes 0) mask0 fsq
      16 0 mask0 0 fsq 0 0 (by omega) (by decide) (fun _ h => by simp at h) (fun _ h => by simp at
        h)
      (fun _ _ => by simp) (fun _ _ _ _ _ h => by simp at h) (by simp) (by simp) (fun u _ hu => by
        simpa using hu) h
    obtain ⟨maskS, hlt16, hsub, hnv, hdisj_f, hle⟩ := hml
    have hds_eq : unpackMaskDualsS7 0 16 maskS = ((List.range 16).filter maskS.testBit).map fun u =>
      (0, u, 1) := by
      have := unpackMaskDualsS7_eq_range maskS 16 0; simpa [shiftRight_eq_div_shift] using this
    refine ⟨maskS, ?_⟩
    rw [hds_eq]
    let S := (List.range 16).filter maskS.testBit
    have hS_nd : S.Nodup := (List.nodup_range).filter _
    have hS_mem : ∀ u, u ∈ S ↔ maskS.testBit u = true := fun u => by
      simp only [S, List.mem_filter, List.mem_range]; exact ⟨fun h => h.2, fun h => ⟨(hnv u h).2,
        h⟩⟩
    have hS_disj : ∀ u1 u2, u1 ≠ u2 → maskS.testBit u1 = true → maskS.testBit u2 = true →
      noListContainsBoth u1 u2 P.finals = true := fun u1 u2 hne h1 h2 => by
      rw [← hinv.2.2.2.2.2.2.2.2.2.2 u1 u2 (hnv u1 h1).2 (hnv u2 h2).2]; exact hdisj_f u1 u2 hne h1
        h2
    have hdisj_mem : ∀ f ∈ P.finals, ∀ u1 ∈ f, ∀ u2 ∈ f, maskS.testBit u1 = true → maskS.testBit u2
      = true → u1 = u2 := fun f hf u1 hu1 u2 hu2 h1 h2 => by
      by_contra hne
      have := hS_disj u1 u2 hne h1 h2
      have hgo : ∀ fs, noListContainsBoth u1 u2 fs = true → ∀ g ∈ fs, ¬(u1 ∈ g ∧ u2 ∈ g) := fun fs
        => by
        induction fs with | nil => intro _ _ hg; cases hg | cons g _ ihg =>
          intro hnl x hx; unfold noListContainsBoth at hnl
          rcases List.mem_cons.mp hx with rfl | hx'
          · rintro ⟨a, b⟩; rw [(natContains_eq u1 x).mpr a, (natContains_eq u2 x).mpr b] at hnl;
            cases hnl
          · cases hc : natContains u1 g && natContains u2 g; rw [hc] at hnl; exact ihg hnl x hx'; rw
            [hc] at hnl; cases hnl
      exact hgo P.finals this f hf ⟨hu1, hu2⟩
    unfold pruneFarkasGmpS7; simp only [show Nat.beq 1 0 = false from rfl, Bool.false_eq_true,
      ↓reduceIte]
    have hsq : faceSqSum P.finals = (scanFinalsGmp P.finals 0 0).1 := (faceSqSum_eq_scanFinalsGmp
      P.finals 0 0).symm
    rw [show (scanFinalsGmp P.finals 0 0).1 = fsq by rw [← hsq, hinv.2.2.2.2.1],
        show (scanFinalsGmp P.finals 0 0).2 = vc from hinv.2.2.2.2.2.2.1.symm]
    -- 1. sumDualRhsGmpS7
    have hsum_rhs : ∀ (xs : List Nat) (acc : Nat), (∀ u ∈ xs, u < P.nv ∧ u < 16) →
        sumDualRhsGmpS7 (effSplitMaxFaceS7 maxFace fsq) P vc (xs.map fun u => (0, u, 1)) acc =
          some ((xs.map fun u => minVertexWeightS7 (effSplitMaxFaceS7 maxFace fsq) (getVCGmp vc u)
            (permBitsGet (scanHolesGmp P.holes 0) u)).sum + acc) := by
      intro xs; induction xs with
      | nil => intro acc _; simp [sumDualRhsGmpS7]
      | cons u rest ih =>
        intro acc hxs; have hu := hxs u List.mem_cons_self
        have hnb : Nat.ble P.nv u = false := by cases hb : Nat.ble P.nv u; rfl; have :=
          Nat.ble_eq.mp hb; omega
        simp only [List.map_cons, sumDualRhsGmpS7, hnb, show Nat.beq 0 0 = true from rfl,
          Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
        rw [ih _ (fun x hx => hxs x (List.mem_cons_of_mem _ hx)), hhGmp u hu.2]; simp only
          [List.sum_cons]; congr 1; omega
    rw [hsum_rhs S 0 (fun u hu => hnv u ((hS_mem u).mp hu)), Nat.add_zero]
    dsimp only
    -- 2. buildDualGmpS7
    have hbd : ∀ (xs : List Nat) (a : Nat), buildDualGmpS7 (xs.map fun u => (0, u, 1)) a a a =
        let s := (xs.map pow16v).sum + a; (s, s, s) := by
      intro xs; induction xs with
      | nil => intro a; simp [buildDualGmpS7]
      | cons u rest ih =>
        intro a; simp only [List.map_cons, buildDualGmpS7, show Nat.beq 0 0 = true from rfl,
          ↓reduceIte, Nat.one_mul]
        rw [ih]; simp only [List.sum_cons]; exact congrArg (fun x => (x, x, x)) (by omega)
    rw [hbd S 0, Nat.add_zero]; dsimp only
    have hpow16 : ∀ x, pow16v x = 2 ^ (16 * x) := fun x => by rw [pow16v_eq_shift, nat_shiftLeft_eq,
      Nat.one_mul]; rfl
    have hget_add1 : ∀ (a u : Nat), u < 16 → getDual16 a u = 0 → a < 2 ^ 256 →
        a + 2 ^ (16 * u) < 2 ^ 256 ∧ ∀ w, getDual16 (a + 2 ^ (16 * u)) w = if w = u then 1 else
          getDual16 a w := by
      intro a u hu h0 ha
      have h0' : (a / 2 ^ (16 * u)) % 65536 = 0 := by unfold getDual16 at h0; rw [hpow16] at h0;
        exact h0
      have hpu : 2 ^ (16 * (u + 1)) = 65536 * 2 ^ (16 * u) := by rw [show 16 * (u + 1) = 16 + 16 * u
        by omega, Nat.pow_add]
      have hrem_q : (a % 2 ^ (16 * (u + 1))) / 2 ^ (16 * u) = 0 := by
        rw [hpu, Nat.mul_comm, Nat.mod_mul_right_div_self]; exact h0'
      have hrem_lt : a % 2 ^ (16 * (u + 1)) + 2 ^ (16 * u) < 2 ^ (16 * (u + 1)) := by
        have hdm := Nat.div_add_mod (a % 2 ^ (16 * (u + 1))) (2 ^ (16 * u))
        have hm := Nat.mod_lt (a % 2 ^ (16 * (u + 1))) (Nat.two_pow_pos (16 * u))
        rw [hrem_q, Nat.mul_zero, Nat.zero_add] at hdm; rw [hdm] at hm
        have hpos_m : 2 ^ (16 * u) ≤ 65535 * 2 ^ (16 * u) := by
          have := Nat.mul_le_mul_right (2 ^ (16 * u)) (by decide : 1 ≤ 65535); rw [Nat.one_mul] at
            this; exact this
        have hsum_p : 65536 * 2 ^ (16 * u) = 2 ^ (16 * u) + 65535 * 2 ^ (16 * u) := by
          rw [show (65536 : Nat) = 1 + 65535 from rfl, Nat.add_mul, Nat.one_mul]
        rw [hpu] at hdm hm ⊢; omega
      refine ⟨?_, fun w => ?_⟩
      · have hdm := Nat.div_add_mod a (2 ^ (16 * (u + 1)))
        have hq : a / 2 ^ (16 * (u + 1)) < 2 ^ (256 - 16 * (u + 1)) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show 256 - 16 * (u + 1) + 16
            * (u + 1) = 256 by omega]; exact ha
        have h1 : (a / 2 ^ (16 * (u + 1)) + 1) * 2 ^ (16 * (u + 1)) ≤ 2 ^ (256 - 16 * (u + 1)) * 2 ^
          (16 * (u + 1)) := Nat.mul_le_mul_right _ hq
        rw [← Nat.pow_add, show 256 - 16 * (u + 1) + 16 * (u + 1) = 256 by omega, Nat.add_mul,
          Nat.one_mul] at h1
        rw [Nat.mul_comm (2 ^ (16 * (u + 1)))] at hdm
        omega
      · unfold getDual16; rw [hpow16]; change ((a + 2 ^ (16 * u)) / 2 ^ (16 * w)) % 65536 = if w = u
        then 1 else (a / 2 ^ (16 * w)) % 65536
        by_cases hwu : w = u
        · subst hwu; rw [Nat.add_div_right _ (Nat.two_pow_pos _), Nat.add_mod, h0']; simp
        · rcases Nat.lt_or_gt_of_ne hwu with hlt | hgt
          · have hp : 2 ^ (16 * u) = 2 ^ (16 * (u - w)) * 2 ^ (16 * w) := by rw [← Nat.pow_add, show
            16 * (u - w) + 16 * w = 16 * u by omega]
            have h65 : 65536 ∣ 2 ^ (16 * (u - w)) := by
              rw [show 16 * (u - w) = 16 + 16 * (u - w - 1) by omega, Nat.pow_add]; exact
                Nat.dvd_mul_right _ _
            rcases h65 with ⟨q, hq⟩
            rw [hp, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), hq, Nat.add_mul_mod_self_left];
              simp [hwu]
          · have hdm := Nat.div_add_mod a (2 ^ (16 * (u + 1)))
            have hsp : a + 2 ^ (16 * u) = (a % 2 ^ (16 * (u + 1)) + 2 ^ (16 * u)) + (a / 2 ^ (16 *
              (u + 1))) * 2 ^ (16 * (u + 1)) := by
              rw [Nat.mul_comm (2 ^ (16 * (u + 1)))] at hdm; omega
            have hp : 2 ^ (16 * w) = 2 ^ (16 * (w - (u + 1))) * 2 ^ (16 * (u + 1)) := by rw [←
              Nat.pow_add, show 16 * (w - (u + 1)) + 16 * (u + 1) = 16 * w by omega]
            have hdiv_eq : ∀ b, b < 2 ^ (16 * (u + 1)) →
                (b + (a / 2 ^ (16 * (u + 1))) * 2 ^ (16 * (u + 1))) / 2 ^ (16 * w) =
                (a / 2 ^ (16 * (u + 1))) / 2 ^ (16 * (w - (u + 1))) := fun b hb => by
              rw [hp, Nat.mul_comm (2 ^ (16 * (w - (u + 1)))), ← Nat.div_div_eq_div_mul,
                Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hb, Nat.zero_add]
            have ha_eq : a = a % 2 ^ (16 * (u + 1)) + (a / 2 ^ (16 * (u + 1))) * 2 ^ (16 * (u + 1))
              := by
              rw [Nat.mul_comm (2 ^ (16 * (u + 1)))] at hdm; omega
            rw [ite_eq_right hwu, hsp, hdiv_eq _ hrem_lt, show a / 2 ^ (16 * w) = (a / 2 ^ (16 * (u + 1)))
              / 2 ^ (16 * (w - (u + 1))) by
              conv_lhs => rw [ha_eq]
              exact hdiv_eq _ (Nat.mod_lt a (Nat.two_pow_pos _))]
    let yM := (S.map pow16v).sum
    have hyM_get : ∀ v, getDual16 yM v = if maskS.testBit v then 1 else 0 := by
      have hy_aux : ∀ (xs : List Nat) (a : Nat), xs.Nodup → (∀ u ∈ xs, u < 16) →
          (∀ u ∈ xs, getDual16 a u = 0) → a < 2 ^ 256 →
          ∀ v, getDual16 (a + (xs.map pow16v).sum) v = if v ∈ xs then 1 else getDual16 a v := by
        intro xs; induction xs with
        | nil => intro a _ _ _ _ v; simp
        | cons u rest ih =>
          intro a hnd hlt16 hzero ha256 v
          rw [List.nodup_cons] at hnd
          have hu16 : u < 16 := hlt16 u List.mem_cons_self
          have hstep := hget_add1 a u hu16 (hzero u List.mem_cons_self) ha256
          rw [List.map_cons, List.sum_cons, ← Nat.add_assoc, hpow16 u]
          rw [ih (a + 2 ^ (16 * u)) hnd.2 (fun x hx => hlt16 x (List.mem_cons_of_mem _ hx))
            (fun x hx => by rw [hstep.2 x, ite_eq_right (fun he : x = u => hnd.1 (he ▸ hx)), hzero x
              (List.mem_cons_of_mem _ hx)])
            hstep.1 v]
          by_cases hvu : v = u
          · subst hvu; simp [hnd.1, hstep.2 v]
          · simp [hvu, hstep.2 v]
      intro v
      have := hy_aux S 0 hS_nd (fun u hu => (hnv u ((hS_mem u).mp hu)).2) (fun _ _ => by unfold
        getDual16; change (0 / _) % 65536 = 0; rw [Nat.zero_div, Nat.zero_mod]) (by decide) v
      rw [Nat.zero_add] at this; rw [this]
      by_cases hv : v ∈ S
      · simp [hv, (hS_mem v).mp hv]
      · have hf : maskS.testBit v = false := by cases ht : maskS.testBit v; rfl; exact False.elim
        (hv ((hS_mem v).mpr ht))
        simp only [hv, hf, Bool.false_eq_true, ↓reduceIte]; unfold getDual16; change (0 / _) % 65536
          = 0; rw [Nat.zero_div, Nat.zero_mod]
    -- 3. checkFinalsDualGmpS7
    have hcf_aux : ∀ (fs : List (List Nat)), AllFacesValid36 fs → (∀ f ∈ fs, f.Nodup) →
        (∀ f ∈ fs, ∀ u1 ∈ f, ∀ u2 ∈ f, maskS.testBit u1 = true → maskS.testBit u2 = true → u1 = u2)
          →
        ∀ acc, ∃ rhs, checkFinalsDualGmpS7 1 yM yM yM fs acc = some rhs ∧
          rhs + (fs.map fun f => (S.map fun u => if u ∈ f then
            match f with | [_, _, _, _] => 2058 | [_, _, _, _, _] => 4819 | [_, _, _, _, _, _] =>
              7120 | _ => 0
            else 0).sum).sum = acc + faceSqSum fs := by
      intro fs; induction fs with
      | nil => intro _ _ _ acc; exact ⟨acc, rfl, by simp [faceSqSum, faceSqSumAux]⟩
      | cons f rest ih =>
        intro hval hnd hfd acc
        have hf := hval.1; have hf6 := hval.2.1; have hfn' := hnd f List.mem_cons_self; have hfdisj
          := hfd f List.mem_cons_self
        have hsum_f : ∀ (w : Nat),
            (S.map fun u => if u ∈ f then w else 0).sum = (f.map fun x => if maskS.testBit x then 1
              else 0).sum * w := fun w => by
          have h1 : ∀ (xs : List Nat), xs.Nodup → (xs.map fun x => if maskS.testBit x then 1 else
            0).sum ≤ 1 →
              (∀ u1 ∈ xs, ∀ u2 ∈ xs, maskS.testBit u1 = true → maskS.testBit u2 = true → u1 = u2) →
              (S.map fun u => if u ∈ xs then w else 0).sum = (xs.map fun x => if maskS.testBit x
                then 1 else 0).sum * w := fun xs => by
            intro hxnd _ hxd
            by_cases hex : ∃ x ∈ xs, maskS.testBit x = true
            · obtain ⟨x0, hx0, htx0⟩ := hex
              have hS_eq : ∀ u, (if u ∈ xs then (if maskS.testBit u then w else 0) else 0) = if u =
                x0 then w else 0 := fun u => by
                by_cases hux : u = x0; subst hux; simp [hx0, htx0]
                by_cases hum : u ∈ xs; cases htu : maskS.testBit u; simp [hum, htu, hux]; exact
                  False.elim (hux (hxd u hum x0 hx0 htu htx0))
                simp [hum, hux]
              have hL : (S.map fun u => if u ∈ xs then w else 0).sum = w := by
                have hfil : ∀ (l : List Nat), l.Nodup → x0 ∈ l → (l.map fun u => if u = x0 then w
                  else 0).sum = w := fun l => by
                  induction l with | nil => intro _ hm; cases hm | cons y ys ihl =>
                    intro hnd' hm; rw [List.nodup_cons] at hnd'; rcases List.mem_cons.mp hm with rfl
                      | hmy
                    · simp only [List.map_cons, List.sum_cons, ↓reduceIte]
                      have h0 : ∀ (ms : List Nat), x0 ∉ ms → (ms.map fun u => if u = x0 then w else
                        0).sum = 0 := fun ms => by
                        induction ms with | nil => intro _; simp | cons z zs izs => intro hn; simp
                          [show z ≠ x0 from fun he => hn (he ▸ List.mem_cons_self), izs (fun hm =>
                          hn (List.mem_cons_of_mem _ hm))]
                      have := h0 ys hnd'.1; omega
                    · simp only [List.map_cons, List.sum_cons, show y ≠ x0 from fun he => hnd'.1 (he
                      ▸ hmy), ↓reduceIte, Nat.zero_add]; exact ihl hnd'.2 hmy
                have heq : S.map (fun u => if u ∈ xs then w else 0) = S.map (fun u => if u = x0 then
                  w else 0) :=
                  List.map_congr_left fun u hu => by have htu := (hS_mem u).mp hu; simpa [htu] using
                    hS_eq u
                rw [heq]; exact hfil S hS_nd ((hS_mem x0).mpr htx0)
              have hR : (xs.map fun x => if maskS.testBit x then 1 else 0).sum = 1 := by
                have hfil : ∀ (l : List Nat), l.Nodup → x0 ∈ l → (∀ z ∈ l, z ≠ x0 → maskS.testBit z
                  = false) → (l.map fun x => if maskS.testBit x then 1 else 0).sum = 1 := fun l =>
                  by
                  induction l with | nil => intro _ hm _; cases hm | cons y ys ihl =>
                    intro hnd' hm hall; rw [List.nodup_cons] at hnd'; rcases List.mem_cons.mp hm
                      with rfl | hmy
                    · simp only [List.map_cons, List.sum_cons, htx0, ↓reduceIte]
                      have h0 : ∀ (ms : List Nat), (∀ z ∈ ms, maskS.testBit z = false) → (ms.map fun
                        x => if maskS.testBit x then 1 else 0).sum = 0 := fun ms => by
                        induction ms with | nil => intro _; simp | cons z zs izs => intro ha; simp
                          [ha z List.mem_cons_self, izs (fun w' hw' => ha w' (List.mem_cons_of_mem _
                          hw'))]
                      have := h0 ys (fun z hz => hall z (List.mem_cons_of_mem _ hz) (fun he =>
                        hnd'.1 (he ▸ hz))); omega
                    · simp only [List.map_cons, List.sum_cons, hall y List.mem_cons_self (fun he =>
                      hnd'.1 (he ▸ hmy)), Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                      exact ihl hnd'.2 hmy (fun z hz => hall z (List.mem_cons_of_mem _ hz))
                exact hfil xs hxnd hx0 (fun z hz hne => by cases htz : maskS.testBit z; rfl; exact
                  False.elim (hne (hxd z hz x0 hx0 htz htx0)))
              rw [hL, hR, Nat.one_mul]
            · push Not at hex
              have hL : (S.map fun u => if u ∈ xs then w else 0).sum = 0 := by
                have : ∀ l : List Nat, (∀ u ∈ l, u ∉ xs) → (l.map fun u => if u ∈ xs then w else
                  0).sum = 0 := fun l => by
                  induction l with | nil => intro _; simp | cons y ys ihl => intro hn; simp [hn y
                    List.mem_cons_self, ihl (fun u hu => hn u (List.mem_cons_of_mem _ hu))]
                exact this S (fun u hu hum => hex u hum ((hS_mem u).mp hu))
              have hR : (xs.map fun x => if maskS.testBit x then 1 else 0).sum = 0 := by
                have : ∀ l : List Nat, (∀ x ∈ l, maskS.testBit x = false) → (l.map fun x => if
                  maskS.testBit x then 1 else 0).sum = 0 := fun l => by
                  induction l with | nil => intro _; simp | cons y ys ihl => intro hn; simp [hn y
                    List.mem_cons_self, ihl (fun u hu => hn u (List.mem_cons_of_mem _ hu))]
                exact this xs (fun x hx => Bool.eq_false_iff.mpr (hex x hx))
              rw [hL, hR, Nat.zero_mul]
          have hcs_le1 : (f.map fun x => if maskS.testBit x then 1 else 0).sum ≤ 1 := by
            by_contra hgt
            have hge1 : ∀ ms : List Nat, 1 ≤ (ms.map fun x => if maskS.testBit x then 1 else 0).sum
              → ∃ u ∈ ms, maskS.testBit u = true := fun ms => by
              induction ms with | nil => intro h1; simp at h1 | cons z zs izs =>
                intro h1; simp only [List.map_cons, List.sum_cons] at h1; cases htz : maskS.testBit
                  z
                · simp only [htz, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h1; obtain ⟨u,
                  hu, htu⟩ := izs h1; exact ⟨u, List.mem_cons_of_mem _ hu, htu⟩
                · exact ⟨z, List.mem_cons_self, htz⟩
            have hge2 : ∀ l : List Nat, l.Nodup → 2 ≤ (l.map fun x => if maskS.testBit x then 1 else
              0).sum → ∃ u1 ∈ l, ∃ u2 ∈ l, u1 ≠ u2 ∧ maskS.testBit u1 = true ∧ maskS.testBit u2 =
              true := fun l => by
              induction l with | nil => intro _ h2; simp at h2 | cons y ys ihl =>
                intro hnd' h2; rw [List.nodup_cons] at hnd'; simp only [List.map_cons,
                  List.sum_cons] at h2
                cases hty : maskS.testBit y
                · simp only [hty, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h2
                  obtain ⟨u1, hu1, u2, hu2, hne, ht1, ht2⟩ := ihl hnd'.2 h2; exact ⟨u1,
                    List.mem_cons_of_mem _ hu1, u2, List.mem_cons_of_mem _ hu2, hne, ht1, ht2⟩
                · simp only [hty, ↓reduceIte] at h2
                  obtain ⟨u2, hu2, ht2⟩ := hge1 ys (by omega)
                  exact ⟨y, List.mem_cons_self, u2, List.mem_cons_of_mem _ hu2, fun he => hnd'.1 (he
                    ▸ hu2), hty, ht2⟩
            obtain ⟨u1, hu1, u2, hu2, hne, ht1, ht2⟩ := hge2 f hfn' (by omega)
            exact hne (hfdisj u1 hu1 u2 hu2 ht1 ht2)
          exact h1 f hfn' hcs_le1 hfdisj
        have hcs_le1_aux : (f.map fun x => if maskS.testBit x then 1 else 0).sum ≤ 1 := by
          by_contra hgt
          have hge1 : ∀ ms : List Nat, 1 ≤ (ms.map fun x => if maskS.testBit x then 1 else 0).sum →
            ∃ u ∈ ms, maskS.testBit u = true := fun ms => by
            induction ms with | nil => intro h1; simp at h1 | cons z zs izs =>
              intro h1; simp only [List.map_cons, List.sum_cons] at h1; cases htz : maskS.testBit z
              · simp only [htz, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h1; obtain ⟨u, hu,
                htu⟩ := izs h1; exact ⟨u, List.mem_cons_of_mem _ hu, htu⟩
              · exact ⟨z, List.mem_cons_self, htz⟩
          have hge2 : ∀ l : List Nat, l.Nodup → 2 ≤ (l.map fun x => if maskS.testBit x then 1 else
            0).sum → ∃ u1 ∈ l, ∃ u2 ∈ l, u1 ≠ u2 ∧ maskS.testBit u1 = true ∧ maskS.testBit u2 = true
            := fun l => by
            induction l with | nil => intro _ h2; simp at h2 | cons y ys ihl =>
              intro hnd' h2; rw [List.nodup_cons] at hnd'; simp only [List.map_cons, List.sum_cons]
                at h2
              cases hty : maskS.testBit y
              · simp only [hty, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h2
                obtain ⟨u1, hu1, u2, hu2, hne, ht1, ht2⟩ := ihl hnd'.2 h2; exact ⟨u1,
                  List.mem_cons_of_mem _ hu1, u2, List.mem_cons_of_mem _ hu2, hne, ht1, ht2⟩
              · simp only [hty, ↓reduceIte] at h2
                obtain ⟨u2, hu2, ht2⟩ := hge1 ys (by omega)
                exact ⟨y, List.mem_cons_self, u2, List.mem_cons_of_mem _ hu2, fun he => hnd'.1 (he ▸
                  hu2), hty, ht2⟩
          obtain ⟨u1, hu1, u2, hu2, hne, ht1, ht2⟩ := hge2 f hfn' (by omega)
          exact hne (hfdisj u1 hu1 u2 hu2 ht1 ht2)
        have hstep_ih : ∀ a, ∃ rhs, checkFinalsDualGmpS7 1 yM yM yM rest a = some rhs ∧
            rhs + (rest.map fun g => (S.map fun u => if u ∈ g then match g with | [_, _, _, _] =>
              2058 | [_, _, _, _, _] => 4819 | [_, _, _, _, _, _] => 7120 | _ => 0 else 0).sum).sum
              = a + faceSqSum rest :=
          ih hval.2.2.2.2 (fun g hg => hnd g (List.mem_cons_of_mem _ hg)) (fun g hg => hfd g
            (List.mem_cons_of_mem _ hg))
        rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩ <;> (simp only
          [List.length_nil, List.length_cons] at hf hf6; try omega)
        · obtain ⟨rhs, hrhs, heq⟩ := hstep_ih acc
          have hle1 : Nat.blt 1 (getDual16 yM a + getDual16 yM b + getDual16 yM c) = false := by
            simp only [hyM_get] at *; simp only [List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, Nat.add_zero] at hcs_le1_aux
            cases hb : Nat.blt 1 _; rfl; exfalso; have := Nat.blt_eq.mp hb; omega
          refine ⟨rhs, by simp only [checkFinalsDualGmpS7, hle1, Bool.false_eq_true, ↓reduceIte];
            exact hrhs, ?_⟩
          rw [List.map_cons, List.sum_cons, show (S.map fun u => if u ∈ [a, b, c] then 0 else 0).sum
            = 0 by induction S with | nil => simp | cons _ _ _ => simp,
            faceSqSum_cons_eq, show squanderFaceFast ([a, b, c].length) = 0 from rfl]; omega
        · have hle1' : (if maskS.testBit a then 1 else 0) + (if maskS.testBit b then 1 else 0) + (if
          maskS.testBit c then 1 else 0) + (if maskS.testBit d then 1 else 0) ≤ 1 := by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at
              hcs_le1_aux; omega
          have hle1 : Nat.blt 1 (getDual16 yM a + getDual16 yM b + getDual16 yM c + getDual16 yM d)
            = false := by
            simp only [hyM_get]; cases hb : Nat.blt 1 _; rfl; exfalso; have := Nat.blt_eq.mp hb;
              omega
          obtain ⟨rhs, hrhs, heq⟩ := hstep_ih (acc + (1 - (getDual16 yM a + getDual16 yM b +
            getDual16 yM c + getDual16 yM d)) * 2058)
          refine ⟨rhs, by simp only [checkFinalsDualGmpS7, hle1, Bool.false_eq_true, ↓reduceIte];
            exact hrhs, ?_⟩
          have hsf := hsum_f 2058; simp only [List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Nat.add_zero] at hsf
          rw [List.map_cons, List.sum_cons, hsf, faceSqSum_cons_eq, show squanderFaceFast ([a, b, c,
            d].length) = 2058 from rfl]
          simp only [hyM_get] at heq ⊢; omega
        · have hle1' : (if maskS.testBit a then 1 else 0) + (if maskS.testBit b then 1 else 0) + (if
          maskS.testBit c then 1 else 0) + (if maskS.testBit d then 1 else 0) + (if maskS.testBit e
          then 1 else 0) ≤ 1 := by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at
              hcs_le1_aux; omega
          have hle1 : Nat.blt 1 (getDual16 yM a + getDual16 yM b + getDual16 yM c + getDual16 yM d +
            getDual16 yM e) = false := by
            simp only [hyM_get]; cases hb : Nat.blt 1 _; rfl; exfalso; have := Nat.blt_eq.mp hb;
              omega
          obtain ⟨rhs, hrhs, heq⟩ := hstep_ih (acc + (1 - (getDual16 yM a + getDual16 yM b +
            getDual16 yM c + getDual16 yM d + getDual16 yM e)) * 4819)
          refine ⟨rhs, by simp only [checkFinalsDualGmpS7, hle1, Bool.false_eq_true, ↓reduceIte];
            exact hrhs, ?_⟩
          have hsf := hsum_f 4819; simp only [List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Nat.add_zero] at hsf
          rw [List.map_cons, List.sum_cons, hsf, faceSqSum_cons_eq, show squanderFaceFast ([a, b, c,
            d, e].length) = 4819 from rfl]
          simp only [hyM_get] at heq ⊢; omega
        · have hle1' : (if maskS.testBit a then 1 else 0) + (if maskS.testBit b then 1 else 0) + (if
          maskS.testBit c then 1 else 0) + (if maskS.testBit d then 1 else 0) + (if maskS.testBit e
          then 1 else 0) + (if maskS.testBit g then 1 else 0) ≤ 1 := by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at
              hcs_le1_aux; omega
          have hle1 : Nat.blt 1 (getDual16 yM a + getDual16 yM b + getDual16 yM c + getDual16 yM d +
            getDual16 yM e + getDual16 yM g) = false := by
            simp only [hyM_get]; cases hb : Nat.blt 1 _; rfl; exfalso; have := Nat.blt_eq.mp hb;
              omega
          obtain ⟨rhs, hrhs, heq⟩ := hstep_ih (acc + (1 - (getDual16 yM a + getDual16 yM b +
            getDual16 yM c + getDual16 yM d + getDual16 yM e + getDual16 yM g)) * 7120)
          refine ⟨rhs, by simp only [checkFinalsDualGmpS7, hle1, Bool.false_eq_true, ↓reduceIte];
            exact hrhs, ?_⟩
          have hsf := hsum_f 7120; simp only [List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Nat.add_zero] at hsf
          rw [List.map_cons, List.sum_cons, hsf, faceSqSum_cons_eq, show squanderFaceFast ([a, b, c,
            d, e, g].length) = 7120 from rfl]
          simp only [hyM_get] at heq ⊢; omega
    obtain ⟨rhs, hrhs, hbal⟩ := hcf_aux P.finals hinv.2.2.2.1 hfn hdisj_mem _
    rw [hrhs]; dsimp only
    -- 4. checkHolesDualS7
    have hholes : checkHolesDualS7 1 (S.map fun u => (0, u, 1)) P.holes = true := by
      have hds_h : ∀ (hole : List Nat) (xs : List Nat) (acc : Nat),
          dualSumOnHoleS7 hole (xs.map fun u => (0, u, 1)) acc = acc + (xs.map fun u => if u ∈ hole
            then 1 else 0).sum := fun hole xs => by
        have hnc_dec : ∀ x l, natContains x l = decide (x ∈ l) := fun x l => by
          cases hb : natContains x l
          · by_cases hm : x ∈ l
            · rw [(natContains_eq x l).mpr hm] at hb; cases hb
            · simp [hm]
          · simp [(natContains_eq x l).mp hb]
        induction xs with | nil => intro acc; simp [dualSumOnHoleS7] | cons u rest ih =>
          intro acc; simp only [List.map_cons, List.sum_cons, dualSumOnHoleS7, show Nat.beq 0 0 =
            true from rfl, Bool.true_and, hnc_dec]
          by_cases hm : u ∈ hole
          · simp only [hm, decide_true, ↓reduceIte]; rw [ih (acc + 1)]; omega
          · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [ih acc]; omega
      have hgo : ∀ hs, (∀ hole ∈ hs, ∀ a ∈ hole, ∀ b ∈ hole, mask0.testBit a = true → mask0.testBit
        b = true → a = b) →
          checkHolesDualS7 1 (S.map fun u => (0, u, 1)) hs = true := fun hs => by
        induction hs with | nil => intro _; rfl | cons hole rest ih =>
          intro hhu; unfold checkHolesDualS7; rw [hds_h hole S 0, Nat.zero_add]
          have hle1 : (S.map fun u => if u ∈ hole then 1 else 0).sum ≤ 1 := by
            by_contra hgt
            have hge1 : ∀ ms : List Nat, 1 ≤ (ms.map fun u => if u ∈ hole then 1 else 0).sum → ∃ u ∈
              ms, u ∈ hole := fun ms => by
              induction ms with | nil => intro h1; simp at h1 | cons z zs izs =>
                intro h1; simp only [List.map_cons, List.sum_cons] at h1; by_cases hz : z ∈ hole
                · exact ⟨z, List.mem_cons_self, hz⟩
                · simp only [hz, ↓reduceIte, Nat.zero_add] at h1; obtain ⟨u, hu, hm⟩ := izs h1;
                  exact ⟨u, List.mem_cons_of_mem _ hu, hm⟩
            have hge2 : ∀ l : List Nat, l.Nodup → 2 ≤ (l.map fun u => if u ∈ hole then 1 else 0).sum
              → ∃ u1 ∈ l, ∃ u2 ∈ l, u1 ≠ u2 ∧ u1 ∈ hole ∧ u2 ∈ hole := fun l => by
              induction l with | nil => intro _ h2; simp at h2 | cons y ys ihl =>
                intro hnd' h2; rw [List.nodup_cons] at hnd'; simp only [List.map_cons,
                  List.sum_cons] at h2
                by_cases hy : y ∈ hole
                · simp only [hy, ↓reduceIte] at h2
                  obtain ⟨u2, hu2, hm2⟩ := hge1 ys (by omega)
                  exact ⟨y, List.mem_cons_self, u2, List.mem_cons_of_mem _ hu2, fun he => hnd'.1 (he
                    ▸ hu2), hy, hm2⟩
                · simp only [hy, ↓reduceIte, Nat.zero_add] at h2; obtain ⟨u1, hu1, u2, hu2, hne,
                  hm1, hm2⟩ := ihl hnd'.2 h2; exact ⟨u1, List.mem_cons_of_mem _ hu1, u2,
                  List.mem_cons_of_mem _ hu2, hne, hm1, hm2⟩
            obtain ⟨u1, hu1, u2, hu2, hne, hm1, hm2⟩ := hge2 S hS_nd (by omega)
            exact hne (hhu hole List.mem_cons_self u1 hm1 u2 hm2 (hsub u1 ((hS_mem u1).mp hu1))
              (hsub u2 ((hS_mem u2).mp hu2)))
          have hblt : Nat.blt 1 (S.map fun u => if u ∈ hole then 1 else 0).sum = false := by
            cases hb : Nat.blt 1 _; rfl; exfalso; have := Nat.blt_eq.mp hb; omega
          change (if Nat.blt 1 (S.map fun u => if u ∈ hole then 1 else 0).sum = true then false else
            checkHolesDualS7 1 (S.map fun u => (0, u, 1)) rest) = true
          rw [hblt]; exact ih (fun g hg => hhu g (List.mem_cons_of_mem _ hg))
      exact hgo P.holes hhuniq
    rw [hholes]
    -- 5. Double sum swap + final Nat.ble
    have hswap : ∀ (xs : List Nat) (fs : List (List Nat)),
        (fs.map fun f => (xs.map fun u => if u ∈ f then match f with | [_, _, _, _] => 2058 | [_, _,
          _, _, _] => 4819 | [_, _, _, _, _, _] => 7120 | _ => 0 else 0).sum).sum =
        (xs.map fun u => (fs.map fun f => if u ∈ f then match f with | [_, _, _, _] => 2058 | [_, _,
          _, _, _] => 4819 | [_, _, _, _, _, _] => 7120 | _ => 0 else 0).sum).sum := fun xs fs => by
      induction fs with
      | nil => simp
      | cons f rest ihf =>
        simp only [List.map_cons, List.sum_cons, ihf]
        have hadd : ∀ (l : List Nat) (g1 g2 : Nat → Nat), (l.map g1).sum + (l.map g2).sum = (l.map
          fun u => g1 u + g2 u).sum := fun l g1 g2 => by
          induction l with | nil => simp | cons _ _ ihl => simp only [List.map_cons, List.sum_cons];
            omega
        exact hadd xs _ _
    have hpfsq_eq : (P.finals.map fun f => (S.map fun u => if u ∈ f then match f with | [_, _, _, _]
      => 2058 | [_, _, _, _, _] => 4819 | [_, _, _, _, _, _] => 7120 | _ => 0 else 0).sum).sum =
        (S.map fun u => placedFaceSq (getVCGmp vc u)).sum := by
      rw [hswap S P.finals]
      refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
      rw [hinv.2.2.2.2.2.2.2.1 u, placedFaceSq_vCount_eq_face_sum u P.finals hinv.2.2.2.1 hfn]
    rw [hpfsq_eq, hinv.2.2.2.2.1] at hbal
    rw [hinv.2.2.2.2.1] at hle
    dsimp only [S] at hbal
    exact Nat.ble_eq.mpr (by change 15410 * 1 ≤ rhs; omega)

private theorem checkPackedStaticStepS7AFast_sound
    {maxFace : Nat} {arch : ArchTree} {archDepth w : Nat}
    {P : PeelState} {nf fsq vc adj fmask : Nat} {rest : List DagFrameS7A} {tbl : TblS7A}
    {contK : List DagFrameS7A → TblS7A → Bool}
    (htbl : AllCertTblS7A maxFace (arch.toListAux []) tbl) (hinv : StateInv P nf fsq vc adj fmask)
      (hrest : FramesInv rest)
    (hcont : ∀ st' tbl', FramesInv st' → AllCertTblS7A maxFace (arch.toListAux []) tbl' → contK st'
      tbl' = true → StackAllDoneS7Azim maxFace (arch.toListAux []) (mapFrameToSpec st'))
    (h : checkPackedStaticStepS7AFast maxFace arch archDepth w P nf fsq vc adj fmask rest tbl contK
      = true) :
    CertifiedS7Azim maxFace (arch.toListAux []) P ∧ StackAllDoneS7Azim maxFace (arch.toListAux [])
      (mapFrameToSpec rest) := by
  by_cases htag3 : Nat.mod w 8 = 3
  · unfold checkPackedStaticStepS7AFast at h; dsimp only at h
    rw [land_7_eq_mod8, shiftRight_3_eq_div8, htag3] at h
    simp only [show Nat.ble 3 1 = false from rfl, show Nat.ble 3 3 = true from rfl, show Nat.beq 3 2
      = false from rfl] at h
    cases hp : pruneMaskS7AK maxFace P fsq vc fmask (Nat.div w 8)
    · rw [hp] at h; cases h
    · rw [hp] at h; refine ⟨certifiedS7_to_azim ?_, hcont rest tbl hrest htbl h⟩
      intro L hL hUniq hGN hRest ht hmaxF φ hemb
      have hhs : ∀ hole ∈ P.holes, hole.Nodup ∧ ∀ x ∈ hole, x < 16 := fun hole hh =>
        ⟨List.Nodup.of_map φ (hemb.holes_valid hole hh).2.1, fun x hx => Nat.lt_trans
          (hemb.holes_verts hole hh x hx) hinv.1⟩
      have hbnd : ∀ v < 16, vCountHolesAux v P.holes 0 < 16 := fun v _ => by
        have := embeds_vCountHoles_lt_16 hUniq hGN hRest ht hmaxF hemb v; unfold vCountHoles at
          this; exact this
      obtain ⟨maskS, hpf⟩ := pruneMaskS7AK_imp hinv hhs hbnd hemb.finals_nodup hp
      have hstep : checkPackedStaticStepS7 maxFace arch archDepth (3 + 8 * maskS) P [] .empty (fun
        st' _ => st'.isEmpty) = true := by
        unfold checkPackedStaticStepS7; dsimp only
        have hm8 : Nat.mod (3 + 8 * maskS) 8 = 3 := by change (3 + 8 * maskS) % 8 = 3; omega
        have hd8 : Nat.div (3 + 8 * maskS) 8 = maskS := by change (3 + 8 * maskS) / 8 = maskS; omega
        rw [hm8, hd8]; simpa using hpf
      exact (checkPackedStaticStepS7_sound (fun _ _ hq => by cases hq) (fun st' _ _ hst' => by cases
        st' with | nil => exact trivial | cons _ _ => cases hst') hstep).1 L hL hUniq hGN hRest ht
        hmaxF φ hemb
  · by_cases htag4 : Nat.mod w 8 = 4
    · unfold checkPackedStaticStepS7AFast at h; dsimp only at h
      rw [land_7_eq_mod8, shiftRight_3_eq_div8, htag4] at h
      simp only [show Nat.ble 4 1 = false from rfl, show Nat.ble 4 3 = false from rfl, show Nat.ble
        4 5 = true from rfl, show Nat.beq 4 4 = true from rfl] at h
      rw [land_63_eq_mod64, shiftRight_6_eq_div64] at h
      cases hp : pruneFarkasSmallS7AK maxFace P fsq vc (Nat.mod (Nat.div w 8) 64) (Nat.div (Nat.div
        w 8) 64)
      · rw [hp] at h; cases h
      · rw [hp] at h; refine ⟨certifiedS7_to_azim ?_, hcont rest tbl hrest htbl h⟩
        intro L hL hUniq hGN hRest ht hmaxF φ hemb
        have hhs : ∀ hole ∈ P.holes, hole.Nodup ∧ ∀ x ∈ hole, x < 16 := fun hole hh =>
          ⟨List.Nodup.of_map φ (hemb.holes_valid hole hh).2.1, fun x hx => Nat.lt_trans
            (hemb.holes_verts hole hh x hx) hinv.1⟩
        have hbnd : ∀ v < 16, vCountHolesAux v P.holes 0 < 16 := fun v _ => by
          have := embeds_vCountHoles_lt_16 hUniq hGN hRest ht hmaxF hemb v; unfold vCountHoles at
            this; exact this
        have hpf := pruneFarkasSmallS7AK_imp hinv hhs hbnd hp
        have hstep : checkPackedStaticStepS7 maxFace arch archDepth w P [] .empty (fun st' _ =>
          st'.isEmpty) = true := by
          unfold checkPackedStaticStepS7; dsimp only
          rw [htag4]; simpa using hpf
        exact (checkPackedStaticStepS7_sound (fun _ _ hq => by cases hq) (fun st' _ _ hst' => by
          cases st' with | nil => exact trivial | cons _ _ => cases hst') hstep).1 L hL hUniq hGN
          hRest ht hmaxF φ hemb
    · by_cases htag6 : Nat.mod w 8 = 6
      · unfold checkPackedStaticStepS7AFast at h; dsimp only at h
        rw [land_7_eq_mod8, shiftRight_3_eq_div8, htag6] at h
        simp only [show Nat.ble 6 1 = false from rfl, show Nat.ble 6 3 = false from rfl, show
          Nat.ble 6 5 = false from rfl, show Nat.beq 6 6 = true from rfl] at h
        rw [land_1_eq_mod2, shiftRight_1_eq_div2, land_1048575_eq_mod1048576] at h
        set slot := Nat.mod (Nat.div (Nat.div w 8) 2) 1048576
        cases hget : tblS7AGet tbl slot with
        | none => rw [hget] at h; cases h
        | some target =>
          rw [hget] at h; dsimp only at h
          have hsh2 : ∀ v, Nat.shiftLeft v 2 = Nat.mul 4 v := fun v => by rw [nat_shiftLeft_eq];
            change v * 4 = 4 * v; exact Nat.mul_comm v 4
          rw [shiftRight_21_eq_div, hsh2, hsh2, land_shift_sub_one_eq_mod, shiftRight_eq_div_shift,
            listLenS7AK_eq, land_shift_sub_one_eq_mod, shiftRight_eq_div_shift, listLenS7AK_eq,
            unpackNibbles4K_eq, unpackBits5K_eq, ← pow4v_eq_shift P.nv, ← pow4v_eq_shift (listLenAux
              P.holes 0)] at h
          cases hiso : checkPeelIsoBitsS7AFast P target _ _ _ _
          · rw [hiso] at h; cases h
          · rw [hiso] at h
            have hiso_s := checkPeelIsoBitsS7AFast_imp _ _ _ _ _ _ hiso
            have htarg : CertifiedS7Azim maxFace (arch.toListAux []) target := htbl.2 slot target
              hget
            refine ⟨?_, hcont rest tbl hrest htbl h⟩
            intro L hL hUniq hGN hRest ht hmaxF W φ hemb
            rw [checkPeelIsoBits_eq_checkPeelIso P target _ _ _ _ hemb.finals_verts
              hemb.holes_verts] at hiso_s
            rcases embeds_of_checkPeelIso hiso_s hUniq hGN hemb with ⟨_, φ', hemb'⟩ | ⟨_, φ', hemb'⟩
            · exact htarg L hL hUniq hGN hRest ht hmaxF W φ' hemb'
            · obtain ⟨Wrev⟩ := azimTauWitness_reverse hL hUniq W
              have hmaxF_rev : ∀ F ∈ L.map List.reverse, F.length ≤ maxFace := by
                intro F hF; obtain ⟨F0, hF0, rfl⟩ := List.mem_map.mp hF
                simpa using hmaxF F0 hF0
              obtain ⟨a, ha_mem, hiso_rev⟩ := htarg (L.map List.reverse) (goodList_reverse hL)
                (allUniq_reverse hUniq) (goodListNodesStatic_reverse hL hUniq hGN)
                (staticIsRestricted_reverse hL hUniq hGN hRest) (tameTightS7_fgraph_reverse ht)
                hmaxF_rev Wrev φ' hemb'
              exact ⟨a, ha_mem, iso_fgraph_reverse_left hiso_rev⟩
      · unfold checkPackedStaticStepS7AFast at h; dsimp only at h
        rw [land_7_eq_mod8, shiftRight_3_eq_div8] at h
        have hsr8 : ∀ n, Nat.shiftRight n 8 = Nat.div (Nat.div n 16) 16 := fun n => by rw
          [shiftRight_8_eq_div256]; exact (Nat.div_div_eq_div_mul n 16 16).symm
        have htag_lt : Nat.mod w 8 < 8 := Nat.mod_lt w (by decide)
        generalize Nat.mod w 8 = tag at h htag_lt htag3 htag4 htag6 ⊢; generalize Nat.div w 8 = body
          at h ⊢
        match tag with
        | 0 =>
          simp only [show Nat.ble 0 1 = true from rfl, show Nat.beq 0 0 = true from rfl, ↓reduceIte]
            at h
          simp only [land_15_eq_mod16, shiftRight_4_eq_div16, hsr8, land_31_eq_mod32,
            shiftRight_13_eq, shiftRight_18_eq] at h
          cases hrs : runSplitS7AFast maxFace P nf fsq vc adj fmask _ _ _ _ _ rest
          · rw [hrs] at h; cases h
          · rw [hrs] at h; obtain ⟨hres, hsp⟩ := runSplitS7AFast_imp _ _ _ _ _ _ _ _ _ _ _ _ _ _
            hinv hrest hrs
            exact runSplitS7A_sound hsp (hcont _ tbl hres htbl h)
        | 1 =>
          simp only [show Nat.ble 1 1 = true from rfl, show Nat.beq 1 0 = false from rfl, show
            Nat.beq 1 1 = true from rfl, Bool.false_eq_true, ↓reduceIte] at h
          simp only [land_15_eq_mod16, shiftRight_4_eq_div16, hsr8, land_31_eq_mod32,
            shiftRight_13_eq, shiftRight_18_eq, shiftRight_23_eq] at h
          cases hrs : runSplitS7AFast maxFace P nf fsq vc adj fmask _ _ _ _ _ (.commit _ P :: rest)
          · rw [hrs] at h; cases h
          · rw [hrs] at h; obtain ⟨hres, hsp⟩ := runSplitS7AFast_imp _ _ _ _ _ _ _ _ _ _ _ _ _ _
            hinv
              (fun f hm => by rcases List.mem_cons.mp hm with rfl | hm'; trivial; exact hrest f hm')
                hrs
            change runSplitS7A _ _ _ _ _ _ _ (.commit _ P :: mapFrameToSpec rest) = _ at hsp
            obtain ⟨hP, hcommit⟩ := runSplitS7A_sound hsp (hcont _ tbl hres htbl h)
            exact ⟨hP, hcommit hP⟩
        | 2 =>
          simp only [show Nat.ble 2 1 = false from rfl, show Nat.ble 2 3 = true from rfl, show
            Nat.beq 2 2 = true from rfl, ↓reduceIte] at h
          rw [land_3_eq_mod4, shiftRight_2_eq_div4] at h; have hsub_lt : Nat.mod body 4 < 4 :=
            Nat.mod_lt body (by decide)
          have hpair : checkPackedStaticStepS7 maxFace arch archDepth (2 + 8 * body) P [] .empty
            (fun st' _ => st'.isEmpty) = true ∧ contK rest tbl = true := by
            have hstep_head : checkPackedStaticStepS7 maxFace arch archDepth (2 + 8 * body) P []
              .empty (fun st' _ => st'.isEmpty) =
                (let sub := Nat.mod body 4; let r := Nat.div body 4;
                 if Nat.beq sub 0 then if Nat.ble squanderTarget (faceSqSum P.finals) then true else
                   false
                 else if Nat.beq sub 1 then match P.holes with | [] => if Nat.blt P.nv 13 || Nat.blt
                   15 P.nv then true else false | _ => false
                 else if Nat.beq sub 2 then if pruneSingleVS7 maxFace P (Nat.mod r 16) then true
                   else false
                 else if prunePairVS7 maxFace P (Nat.mod r 16) (Nat.mod (Nat.div r 16) 16) then true
                   else false) := by
              unfold checkPackedStaticStepS7; dsimp only
              have hm8 : Nat.mod (2 + 8 * body) 8 = 2 := by change (2 + 8 * body) % 8 = 2; omega
              have hd8 : Nat.div (2 + 8 * body) 8 = body := by change (2 + 8 * body) / 8 = body;
                omega
              rw [hm8, hd8]
              simp only [show Nat.beq 2 0 = false from rfl, show Nat.beq 2 1 = false from rfl, show
                Nat.beq 2 2 = true from rfl, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                List.isEmpty_nil]
              rfl
            rw [hstep_head]; dsimp only
            generalize Nat.mod body 4 = sub at h hsub_lt ⊢
            match sub with
            | 0 =>
              simp only [show Nat.beq 0 0 = true from rfl, ↓reduceIte] at h ⊢
              rw [hinv.2.2.2.2.1] at h; cases hle : Nat.ble 15410 (faceSqSum P.finals); rw [hle] at
                h; cases h
              rw [hle] at h; exact ⟨by simp only [show squanderTarget = 15410 from rfl, hle,
                ↓reduceIte], h⟩
            | 1 =>
              simp only [show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl,
                Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hholes : P.holes with | cons _ _ => rw [hholes] at h; cases h | nil =>
                rw [hholes] at h
                have h12 : Nat.ble P.nv 12 = Nat.blt P.nv 13 := by cases h1 : Nat.ble P.nv 12 <;>
                  cases h2 : Nat.blt P.nv 13 <;> first | rfl | (exfalso; first | (have :=
                  Nat.blt_eq.mp h2; have := Nat.ble_eq.mpr (by omega : P.nv ≤ 12); simp_all) | (have
                  := Nat.ble_eq.mp h1; have := Nat.blt_eq.mpr (by omega : P.nv < 13); simp_all))
                rw [h12, nat_ble_succ_eq_blt 15 P.nv] at h
                cases h1 : Nat.blt P.nv 13 <;> cases h2 : Nat.blt 15 P.nv <;> simp only [h1, h2,
                  Bool.or_true, Bool.or_false, ↓reduceIte] at h ⊢
                · cases h
                all_goals exact ⟨trivial, h⟩
            | 2 =>
              simp only [show Nat.beq 2 0 = false from rfl, show Nat.beq 2 1 = false from rfl, show
                Nat.beq 2 2 = true from rfl, Bool.false_eq_true, ↓reduceIte] at h ⊢
              rw [land_15_eq_mod16, pruneSingleVS7K_eq] at h
              cases hp : pruneSingleVS7 maxFace P (Nat.mod (Nat.div body 4) 16)
              · rw [hp] at h; cases h
              · rw [hp] at h; exact ⟨rfl, h⟩
            | 3 =>
              simp only [show Nat.beq 3 0 = false from rfl, show Nat.beq 3 1 = false from rfl, show
                Nat.beq 3 2 = false from rfl, Bool.false_eq_true, ↓reduceIte] at h ⊢
              rw [land_15_eq_mod16, shiftRight_4_eq_div16, land_15_eq_mod16] at h
              cases hp : prunePairVS7AFast maxFace P fsq vc fmask _ _
              · rw [hp] at h; cases h
              · rw [hp] at h; exact ⟨by simp only [prunePairVS7AFast_imp hinv hp, ↓reduceIte], h⟩
            | _ + 4 => omega
          exact ⟨certifiedS7_to_azim (checkPackedStaticStepS7_sound (fun _ _ hq => by cases hq) (fun
            st' _ _ hst' => by cases st' with | nil => exact trivial | cons _ _ => cases hst')
            hpair.1).1, hcont rest tbl hrest htbl hpair.2⟩
        | 3 => exact False.elim (htag3 rfl)
        | 4 => exact False.elim (htag4 rfl)
        | 5 =>
          simp only [show Nat.ble 5 1 = false from rfl, show Nat.ble 5 3 = false from rfl, show
            Nat.ble 5 5 = true from rfl, show Nat.beq 5 4 = false from rfl, Bool.false_eq_true,
            ↓reduceIte] at h
          rw [land_4294967295_eq_mod, shiftRight_32_eq_div] at h
          by_cases hd0 : Nat.mod body 4294967296 = 0
          · rw [hd0] at h; simp only [Nat.beq_refl, ↓reduceIte] at h
            cases hp : pruneAzimTauS7AFast maxFace P (Nat.div body 4294967296)
            · rw [hp] at h; cases h
            · rw [hp] at h
              exact ⟨fun _ _ hUniq hGN hRest ht hmaxF W _ hemb => False.elim (pruneAzimTauS7A_sound
                (pruneAzimTauS7AFast_imp hp) hUniq hGN hRest ht hmaxF W hemb), hcont rest tbl hrest
                htbl h⟩
          · have hbeq0 : Nat.beq (Nat.mod body 4294967296) 0 = false := by cases hh : Nat.beq
            (Nat.mod body 4294967296) 0; rfl; exact absurd (Nat.beq_eq.mp hh) hd0
            rw [hbeq0] at h; simp only [Bool.false_eq_true, ↓reduceIte, unpackLargeDualsS7K_eq] at h
            cases hp : pruneFarkasS7 maxFace P (Nat.mod body 4294967296) (unpackLargeDualsS7 32
              (Nat.div body 4294967296))
            · rw [hp] at h; cases h
            · rw [hp] at h
              have hstep : checkPackedStaticStepS7 maxFace arch archDepth (5 + 8 * body) P [] .empty
                (fun st' _ => st'.isEmpty) = true := by
                unfold checkPackedStaticStepS7; dsimp only
                have hm8 : Nat.mod (5 + 8 * body) 8 = 5 := by change (5 + 8 * body) % 8 = 5; omega
                have hd8 : Nat.div (5 + 8 * body) 8 = body := by change (5 + 8 * body) / 8 = body;
                  omega
                rw [hm8, hd8]
                simp only [show Nat.beq 5 0 = false from rfl, show Nat.beq 5 1 = false from rfl,
                  show Nat.beq 5 2 = false from rfl,
                  show Nat.beq 5 3 = false from rfl, show Nat.beq 5 4 = false from rfl, show Nat.beq
                    5 5 = true from rfl,
                  Bool.false_eq_true, ↓reduceIte, hp]
                rfl
              exact ⟨certifiedS7_to_azim (checkPackedStaticStepS7_sound (fun _ _ hq => by cases hq)
                (fun st' _ _ hst' => by cases st' with | nil => exact trivial | cons _ _ => cases
                hst') hstep).1, hcont rest tbl hrest htbl h⟩
        | 6 => exact False.elim (htag6 rfl)
        | 7 =>
          simp only [show Nat.ble 7 1 = false from rfl, show Nat.ble 7 3 = false from rfl, show
            Nat.ble 7 5 = false from rfl, show Nat.beq 7 6 = false from rfl, Bool.false_eq_true,
            ↓reduceIte] at h
          have hsh2 : ∀ v, Nat.shiftLeft v 2 = Nat.mul 4 v := fun v => by rw [nat_shiftLeft_eq];
            change v * 4 = 4 * v; exact Nat.mul_comm v 4
          have hdiv32768 : Nat.shiftRight body 15 = Nat.div body 32768 := shiftRight_eq_div_shift
            body 15
          rw [land_1_eq_mod2, shiftRight_1_eq_div2, land_16383_eq_mod16384, hdiv32768, hsh2,
            land_shift_sub_one_eq_mod, shiftRight_eq_div_shift, listLenS7AK_eq, unpackBits5K_eq, ←
              pow4v_eq_shift P.nv] at h
          cases hleaf : checkArchLeafS7AFast arch archDepth P _ _ _ _
          · rw [hleaf] at h; cases h
          · rw [hleaf] at h
            have hstep : checkPackedStaticStepS7 maxFace arch archDepth (7 + 8 * body) P [] .empty
              (fun st' _ => st'.isEmpty) = true := by
              unfold checkPackedStaticStepS7; dsimp only
              have hm8 : Nat.mod (7 + 8 * body) 8 = 7 := by change (7 + 8 * body) % 8 = 7; omega
              have hd8 : Nat.div (7 + 8 * body) 8 = body := by change (7 + 8 * body) / 8 = body;
                omega
              rw [hm8, hd8]
              simp only [show Nat.beq 7 0 = false from rfl, show Nat.beq 7 1 = false from rfl, show
                Nat.beq 7 2 = false from rfl,
                show Nat.beq 7 3 = false from rfl, show Nat.beq 7 4 = false from rfl, show Nat.beq 7
                  5 = false from rfl,
                show Nat.beq 7 6 = false from rfl, Bool.false_eq_true, ↓reduceIte]
              simp only [checkArchLeafS7AFast_imp _ _ _ _ _ _ _ (by rw [pow4v_eq_shift,
                nat_shiftLeft_eq, Nat.one_mul]; exact Nat.mod_lt _ (Nat.two_pow_pos _)) hleaf,
                ↓reduceIte]; rfl
            exact ⟨certifiedS7_to_azim (checkPackedStaticStepS7_sound (fun _ _ hq => by cases hq)
              (fun st' _ _ hst' => by cases st' with | nil => exact trivial | cons _ _ => cases
              hst') hstep).1, hcont rest tbl hrest htbl h⟩
        | _ + 8 => omega

private theorem checkPackedStaticLoopS7AK_sound {maxFace : Nat} {arch : ArchTree} {archDepth : Nat}
    (ps : List Nat) :
    ∀ (frames : List DagFrameS7A) (tbl : TblS7A),
      FramesInv frames →
      AllCertTblS7A maxFace (arch.toListAux []) tbl →
      checkPackedStaticLoopS7AK maxFace arch archDepth ps frames tbl = true →
      StackAllDoneS7Azim maxFace (arch.toListAux []) (mapFrameToSpec frames) := by
  induction ps with
  | nil =>
    intro frames tbl hf htbl hok
    change List.rec true (fun _ _ _ => false) (drainCommitsS7A frames tbl).1 = true at hok
    have hdr := drainCommitsS7A_eq frames tbl hf htbl.1; dsimp only at hdr
    refine drainCommitsS7A_sound frames tbl htbl fun _ => ?_
    cases hdr1 : (drainCommitsS7A frames tbl).1 with
    | nil => rw [hdr1] at hdr; simp only [mapFrameToSpec, List.map]; exact trivial
    | cons _ _ => rw [hdr1] at hok; cases hok
  | cons w ws ih =>
    intro frames tbl hf htbl hok
    cases frames with | nil => cases hok | cons fr rest =>
      cases fr with
      | todo P nf fsq vc adj fmask =>
        unfold checkPackedStaticLoopS7AK at hok; dsimp only at hok
        exact checkPackedStaticStepS7AFast_sound htbl (hf _ (List.mem_cons_self ..)) (fun f hm => hf
          f (List.mem_cons_of_mem _ hm)) ih hok
      | todoSlow _ => cases hok
      | commit slot P =>
        unfold checkPackedStaticLoopS7AK at hok; dsimp only at hok
        change StackAllDoneS7Azim maxFace (arch.toListAux []) (StaticDagFrame.commit slot P ::
          mapFrameToSpec rest)
        intro hP
        have htbl1 : AllCertTblS7A maxFace (arch.toListAux []) (tblS7ASet tbl slot P) := by
          refine ⟨tblS7ASet_wf htbl.1 slot P, fun s Q hq => ?_⟩
          rcases tblS7AGet_tblS7ASet_mem htbl.1 slot s P Q hq with rfl | hq'; exact hP; exact htbl.2
            s Q hq'
        refine drainCommitsS7A_sound rest (tblS7ASet tbl slot P) htbl1 fun htbl2 => ?_
        have hdr := drainCommitsS7A_eq rest (tblS7ASet tbl slot P) (fun f hm => hf f
          (List.mem_cons_of_mem _ hm)) htbl1.1; dsimp only at hdr
        cases hdr1 : (drainCommitsS7A rest (tblS7ASet tbl slot P)).1 with
        | nil => rw [hdr1] at hok; cases hok
        | cons fr' rest' =>
          have hfr' : FramesInv (fr' :: rest') := hdr1 ▸ hdr.1
          rw [hdr1] at hok
          cases fr' with
          | todo Q nf fsq vc adj fmask =>
            exact checkPackedStaticStepS7AFast_sound htbl2 (hfr' _ (List.mem_cons_self ..)) (fun f
              hm => hfr' f (List.mem_cons_of_mem _ hm)) ih hok
          | todoSlow _ => cases hok
          | commit _ _ => cases hok

theorem forall_seedsS7Azim_nil {maxFace : ℕ} {arch : List (List (List ℕ))} :
    ∀ e ∈ ([] : List (ℕ × PeelState)), CertifiedS7Azim maxFace arch e.2 :=
  fun _ h => nomatch h

theorem forall_seedsS7Azim_cons {maxFace : ℕ} {arch : List (List (List ℕ))}
    {s : ℕ} {P : PeelState} {rest : List (ℕ × PeelState)}
    (hP : CertifiedS7Azim maxFace arch P)
    (hrest : ∀ e ∈ rest, CertifiedS7Azim maxFace arch e.2) :
    ∀ e ∈ (s, P) :: rest, CertifiedS7Azim maxFace arch e.2 :=
  fun _ h => by rcases List.mem_cons.mp h with rfl | hm; exact hP; exact hrest _ hm

/-- **Main Pure-Kernel S7A Certificate Soundness Theorem (`checkPackedStaticDagS7A_sound`)**:
Works for ALL `maxFace ≤ 6` (`Tri`, `Quad`, `Pent`, `Hex`), including S2b `tag = 5, D = 0`
open-hole `azim_tau` Euler disk Farkas LP certificates! -/
theorem checkPackedStaticDagS7A_sound {maxFace : ℕ} {arch : ArchTree} {archDepth : ℕ}
    {seeds : List (ℕ × PeelState)} {root : PeelState} {ps : List ℕ}
    (hseeds : ∀ e ∈ seeds, CertifiedS7Azim maxFace (arch.toListAux []) e.2)
    (hok : checkPackedStaticDagS7A maxFace arch archDepth seeds root ps = true) :
    CertifiedS7Azim maxFace (arch.toListAux []) root := by
  unfold checkPackedStaticDagS7A checkPackedStaticDagS7AK at hok
  have hcf : ∀ (f : List Nat) (nf fsq vc adj fmask : Nat) (onOk : Nat → Nat → Nat → Nat → Nat →
    DagFrameS7A),
      (∀ a b c d e, frameToSpec (onOk a b c d e) = StaticDagFrame.todo root) →
      frameToSpec (checkFaceAndAddS7A f nf fsq vc adj fmask onOk (.todoSlow root)) =
        StaticDagFrame.todo root := by
    intro f nf fsq vc adj fmask onOk hOk; unfold checkFaceAndAddS7A; dsimp only
    cases Nat.ble 31 nf; swap; rfl
    rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩⟩ <;>
      first | rfl | (simp only [bool_rec_eq_ite]; repeat (first | rfl | exact hOk _ _ _ _ _ |
        split))
  have haux : ∀ (fs : List (List Nat)) (nf fsq vc adj fmask : Nat),
      frameToSpec (initRootAuxS7A fs root nf fsq vc adj fmask) = StaticDagFrame.todo root := by
    intro fs; induction fs with | nil => intros; rfl | cons f _ ih => intro nf fsq vc adj fmask;
      exact hcf f nf fsq vc adj fmask _ fun _ _ _ _ _ => ih _ _ _ _ _
  have hrf : mapFrameToSpec [initRootFrameS7A root] = [StaticDagFrame.todo root] := by
    unfold initRootFrameS7A mapFrameToSpec; simp only [List.map]; apply congrArg (· :: []); cases
      Nat.ble 16 root.nv; exact haux _ _ _ _ _ _; rfl
  have hmem := tblS7AOfList_mem seeds
  have htbl : AllCertTblS7A maxFace (arch.toListAux []) (tblS7AOfList seeds) :=
    ⟨hmem.1, fun s Q hget => by obtain ⟨e, he, rfl⟩ := hmem.2 s Q hget; exact hseeds e he⟩
  have hd := checkPackedStaticLoopS7AK_sound ps [initRootFrameS7A root] (tblS7AOfList seeds)
    (initRootFrameS7A_inv root) htbl hok
  rw [hrf] at hd; exact hd.1

theorem checkPackedStaticDagS7A_sound_arch {maxFace : ℕ} {arch : ArchTree} {archDepth : ℕ}
    {archList : List (List (List ℕ))} (harch : arch.toListAux [] = archList)
    {seeds : List (ℕ × PeelState)} {root : PeelState} {ps : List ℕ}
    (hseeds : ∀ e ∈ seeds, CertifiedS7Azim maxFace archList e.2)
    (hok : checkPackedStaticDagS7A maxFace arch archDepth seeds root ps = true) :
    CertifiedS7Azim maxFace archList root := by
  rw [← harch] at hseeds ⊢; exact checkPackedStaticDagS7A_sound hseeds hok

end Kepler.Graphs.StaticCert
