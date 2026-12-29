/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PruneProof

/-! # Family Arithmetic -/

@[expose] public section

namespace Sun273568.Prune17
open Lines Mark Walk OddGrid Twins Sun273568.Field


lemma one_label {F : Family} (h : Solved F) {a : Label}
    (hx : a.x ∈ book0.reps) (hl : a.lines ∈ bundles F.b.other)
    (hb : a.back ∈ F.b.dirs) (hg : a.go ∈ F.b.dirs) (hne : a.go ≠ a.back) :
    Retained F a ∨ AllReject F a := by
  rcases orientation hb hg (Ne.symm hne) with e|e
  · exact h _ hx _ hl _ _ (List.mem_sublistsLen.mpr ⟨e,rfl⟩)
  rcases h _ hx _ hl _ _ (List.mem_sublistsLen.mpr ⟨e,rfl⟩) with ⟨j,hj,hj'⟩|hr
  · exact .inl ⟨j,hj,hj'.symm⟩
  · exact .inr (fun z hz hi => hr z hz ⟨hi.1,hi.2.2,hi.2.1⟩)


theorem apply_family {F : Family} {n m N : ℕ} (hf : F ∈ allFamilies) (h : Solved F)
    (hr : Ready N F) (hm : m % 11 ≠ 0) (hn : 131205 < N)
    (ht : (8 * (2 * (m : ℤ) ^ 3)) ^ 2 ≤ (N : ℤ)) (he : (2 * (m : ℤ) ^ 3) ^ 2 + N = 22 * (n : ℤ))
    (ho : N % 4 = 2) : Rotation273568.Good n := by
  by_cases bad : Fits N m
  · exact fits_good he bad
  have surv : Survive F N (2 * (m : ℤ) ^ 3) := by
    intro v hv a ha full
    have dh := (modulus_ok F hf).1
    have hi := (OddGrid.reduce dh ha full).2
    obtain ⟨hg,hne,ha⟩ := ha
    have cond : a.x ∈ book0.reps ∧ a.back ∈ F.b.dirs ∧ a.lines ∈ bundles F.b.other := by
      rcases ha with ⟨hx,e,hb⟩|⟨i,hli,e⟩
      · exact ⟨hx,hb,by rw [e];exact seeds hr hv.1⟩
      · have hl := listed_order hf hli
        simp only [projection,Prod.mk.injEq] at e
        rw [e.1,e.2.2,e.2.1]
        exact hl
    rcases one_label h cond.1 cond.2.2 cond.2.1 hg hne with ok|hrj
    · exact directed hf ok
    have reject := hrj _ (OddGrid.cut_admitted dh hr hv.1) hi
    exact (bad (OddGrid.sound dh hr (by omega) ht reject v hv.1 full.1.2.1 full.1.1 rfl)).elim
  obtain ⟨u,hu⟩ := make_start N ho
  have hnorm := hu.1
  obtain ⟨x,v,hx,hv,hpar,hal⟩ := normalizeOdd N u hu _ (Geo.unit m hm) (by omega)
  obtain ⟨g,hg,hentry⟩ := Mark.entry F N _ (from_survival hr surv) x v hx hv hpar hal
  exact ((Nat.not_le_of_lt hn) (trapped_bound N (Walk.trap N g hg hentry))).elim

/-- The test data for the family arithmetic construction. -/
def test (i m : ℕ) :=
  decide (m ≤ 35) && m % 11 != 0 && qr 3 m i true && qr 5 m i true && qr 17 m i true

theorem residues : (List.range 255).all (fun i => i % 3 != 0 ||
    (List.range 36).any (test i)) = true := by decide +kernel

lemma root {n m p : ℕ} (hd : p ∣ 255) (h : qr p m (n % 255) true = true) : Root n m p true := by
  simp only [qr,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨j,hj,hn,he⟩ := h
  refine ⟨j,hj,fun _ => by simpa using hn,?_⟩
  have hm : n % 255 ≡ n [MOD p] := Nat.mod_mod_of_dvd _ hd
  exact ((hm.mul_left 22).add_right (j ^ 2)).symm.trans (show 22 * (n % 255) + j ^ 2 ≡ 4 * m ^ 6
    [MOD p] from he)

theorem choice (n : ℕ) (hd : 3 ∣ n) :
    ∃ m ≤ 35, m % 11 ≠ 0 ∧ Root n m 3 true ∧ Root n m 5 true ∧ Root n m 17 true := by
  have h := List.all_eq_true.mp residues (n % 255) (List.mem_range.mpr (by omega))
  have h3 : n % 255 % 3 = 0 := by omega
  simp only [h3,bne_self_eq_false,Bool.false_or,List.any_eq_true,test,Bool.and_eq_true,
    decide_eq_true_eq,bne_iff_ne] at h
  obtain ⟨m,_,⟨⟨⟨⟨hm,hu⟩,ha⟩,hb⟩,hc⟩⟩ := h
  exact ⟨m,hm,hu,root (by decide) ha,root (by decide) hb,root (by decide) hc⟩

theorem use17 (h : Solved set0) (n m : ℕ) (ho : n % 2 = 1)
    (hl : 131205 + 4 * m ^ 6 < 22 * n) (hb : 260 * m ^ 6 ≤ 22 * n) (hu : m % 11 ≠ 0)
    (h3 : Root n m 3 true) (h5 : Root n m 5 true) (h17 : Root n m 17 true) :
    Rotation273568.Good n := by
  let N := 22 * n - 4 * m ^ 6
  have eq : N + 4 * m ^ 6 = 22 * n := by unfold N;omega
  have he : (N : ℤ) + 4 * (m : ℤ) ^ 6 = 22 * (n : ℤ) := by exact_mod_cast eq
  have hL : 256 * (m : ℤ) ^ 6 ≤ (N : ℤ) := by
    exact_mod_cast (show 256 * m ^ 6 ≤ N by omega)
  have hf : set0 ∈ allFamilies := List.mem_cons_self
  have hr : Ready N set0 := by
    refine ⟨⟨(by decide : Nat.Prime 3),Field.ok3,.inr rfl,of_root h3 eq⟩,?_⟩
    intro a ha
    simp only [set0,book0,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact ⟨(by decide : Nat.Prime 5),Field.ok5,.inr rfl,of_root h5 eq⟩
    · exact ⟨(by decide : Nat.Prime 17),Field.ok17,.inr rfl,of_root h17 eq⟩
  refine apply_family hf h hr hu (by omega) ?_ ?_ (by omega)
  · convert hL using 1; ring
  · linear_combination he

theorem large (h : Solved set0) (n : ℕ) (ho : n % 2 = 1) (hd : 3 ∣ n)
    (hn : 21724957386 < n) : Rotation273568.Good n := by
  obtain ⟨m,hm,hu,h3,h5,h17⟩ := choice n hd
  have hp : m ^ 6 ≤ 35 ^ 6 := Nat.pow_le_pow_left hm _
  exact use17 h n m ho (by omega) (by omega) hu h3 h5 h17

/-- The test60 data for the family arithmetic construction. -/
def test60 (i m : ℕ) :=
  decide (m ≤ 60) && m % 11 != 0 && qr 3 m i true && qr 5 m i true && qr 17 m i true

theorem residues60 : (List.range 255).all (fun i => i % 3 != 2 ||
    (List.range 61).any (test60 i)) = true := by decide +kernel

theorem choice60 (n : ℕ) (hd : n % 3 = 2) :
    ∃ m ≤ 60, m % 11 ≠ 0 ∧ Root n m 3 true ∧ Root n m 5 true ∧ Root n m 17 true := by
  have h := List.all_eq_true.mp residues60 (n % 255) (List.mem_range.mpr (by omega))
  have h3 : n % 255 % 3 = 2 := by omega
  simp only [h3,bne_self_eq_false,Bool.false_or,List.any_eq_true,test60,Bool.and_eq_true,
    decide_eq_true_eq,bne_iff_ne] at h
  obtain ⟨m,_,⟨⟨⟨⟨hm,hu⟩,ha⟩,hb⟩,hc⟩⟩ := h
  exact ⟨m,hm,hu,root (by decide) ha,root (by decide) hb,root (by decide) hc⟩

theorem large60 (h : Solved set0) (n : ℕ) (ho : n % 2 = 1) (hd : n % 3 = 2)
    (hn : 551389090909 < n) : Rotation273568.Good n := by
  obtain ⟨m,hm,hu,h3,h5,h17⟩ := choice60 n hd
  have hp : m ^ 6 ≤ 60 ^ 6 := Nat.pow_le_pow_left hm _
  exact use17 h n m ho (by omega) (by omega) hu h3 h5 h17

end Sun273568.Prune17
