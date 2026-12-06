/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Changed.Run

/-! Only one nonempty connected run contributes a changed fourth jet.
The statement retains the original orientation word and its location,
not only the length of its support. -/

@[expose] public section

noncomputable section
open C185General C185Grade MeasureTheory Polynomial
namespace C185Changed

/-- A cell agrees with the word at the specified start and is zero outside that interval. -/
structure Located {m : ℕ} (a : Cell m) {L : ℕ} (w : Word L) (start : ℕ)
    (fits : start + L ≤ m) : Prop where
  inside : ∀ j : Fin L, a ⟨start+j.val,by have :=j.isLt;omega⟩=letters w j
  outside : ∀ j : Fin m, (j.val<start ∨ start+L ≤ j.val) → a j=0

theorem positive_letters_ne {m : ℕ} (w : Word m) (j : Fin m) : letters w j≠0 := by
  unfold letters
  split <;> decide

theorem within_located {m L : ℕ} {a : Cell m} {w : Word L} {k : ℕ}
    {fit : k + L ≤ m} (l : Located a w k fit) {i : Fin m} (h : a i ≠ 0) :
    k ≤ i.val ∧ i.val<k+L := by
  by_contra! out
  exact h (l.outside i (by omega))

theorem at_located {m L : ℕ} {a : Cell m} {w : Word L} {k : ℕ}
    {fit : k + L ≤ m} (l : Located a w k fit) {i : Fin m}
    (p : k ≤ i.val) (q : i.val < k + L) : a i≠0 := by
  let j : Fin L := ⟨i.val-k,by omega⟩
  have eq := l.inside j
  have g : (⟨k+j.val,by have :=j.isLt;omega⟩:Fin m)=i := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [g] at eq
  rw [eq]
  exact positive_letters_ne w j

theorem placed_left {m L : ℕ} {a : Cell m} (x : Fin m) (xz : a x = 0)
    (rz : zeroword (rightPart a x))
    {w : Word L} {k : ℕ} {fit : k + L ≤ x.val}
    (h : Located (leftPart a x) w k fit) :
    Located a w k (show k+L ≤ m by have :=x.isLt;omega) := by
  refine ⟨?_,?_⟩
  · intro j
    have z := h.inside j
    simpa only [leftPart] using z
  · intro i oi
    rcases lt_trichotomy i.val x.val with l|e|r
    · exact h.outside ⟨i.val,l⟩ oi
    · rwa [Fin.ext e]
    · let j : Fin (m-x.val-1) := ⟨i.val-x.val-1,by have :=i.isLt;omega⟩
      have t := rz j
      have e : (⟨x.val+1+j.val,by have :=j.isLt;omega⟩:Fin m)=i := by
        apply Fin.ext
        dsimp [j]
        omega
      simpa only [rightPart,e] using t

theorem placed_right {m L : ℕ} {a : Cell m} (x : Fin m) (xz : a x = 0)
    (lz : zeroword (leftPart a x))
    {w : Word L} {k : ℕ} {fit : k + L ≤ m - x.val - 1}
    (h : Located (rightPart a x) w k fit) :
    Located a w (x.val+1+k) (show x.val+1+k+L ≤ m by have :=x.isLt;omega) := by
  refine ⟨?_,?_⟩
  · intro j
    have z := h.inside j
    simpa only [rightPart,Nat.add_assoc] using z
  · intro i oi
    rcases lt_trichotomy i.val x.val with l|e|r
    · exact lz ⟨i.val,l⟩
    · rwa [Fin.ext e]
    · let j : Fin (m-x.val-1) := ⟨i.val-x.val-1,by have :=i.isLt;omega⟩
      have t := h.outside j (by dsimp [j];omega)
      have e : (⟨x.val+1+j.val,by have :=j.isLt;omega⟩:Fin m)=i := by
        apply Fin.ext
        dsimp [j]
        omega
      simpa only [rightPart,e] using t

theorem zero_test_gap (P : Pair) (M : submatch P) :
    ∀ m (a : Cell m), zeroword a → gap P a=0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro a z
    by_cases hm : m=0
    · subst m
      have hz : ¬ ∃ i,a i=0 := fun ⟨i,_⟩ =>Fin.elim0 i
      unfold gap test
      rw [testPoly,testPoly,dite_eq_right hz,dite_eq_right hz]
      simp [fourth,runPoly]
    · have hz : ∃ i,a i=0 := ⟨⟨0,by omega⟩,z _⟩
      let i := hz.choose
      have l : zeroword (leftPart a i) := fun _ => z _
      have r : zeroword (rightPart a i) := fun _ => z _
      have L := ih _ i.isLt _ l
      have R := ih _ (by have :=i.isLt;omega : m-i.val-1<m) _ r
      rw [gap_split P M a hz]
      change (if zeroword (rightPart a i) then gap P (leftPart a i) else 0)+
        (if zeroword (leftPart a i) then gap P (rightPart a i) else 0)=0
      simp [l,r,L,R]

theorem decoded_letters {m : ℕ} (a : Cell m) (ha : ∀ i, a i ≠ 0) :
    letters (decode a)=a := by
  obtain ⟨w,rfl⟩ := represents a ha
  congr 1
  funext i
  cases h : w i <;> simp [decode,letters,h]

/-- The exact signed test coefficient identifies a single located,
nonempty positive word of cost at most four and span at most eight. -/
theorem changed_run_witness (P : Pair) (M : submatch P) :
    ∀ m (a : Cell m), gap P a≠0 →
      ∃ L k, ∃ fit : k+L ≤ m, ∃ w : Word L, 0<L ∧ L ≤ 8 ∧ e w ≤ 4 ∧
          Located a w k fit ∧ gap P a=runGap P w := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro a ne
    by_cases hz : ∃ i,a i=0
    · let i := hz.choose
      have eq := gap_split P M a hz
      change gap P a =
        (if zeroword (rightPart a i) then gap P (leftPart a i) else 0) +
        (if zeroword (leftPart a i) then gap P (rightPart a i) else 0) at eq
      by_cases l : zeroword (leftPart a i)
      · by_cases r : zeroword (rightPart a i)
        · exact False.elim (ne (zero_test_gap P M _ _ ((zero_split a i hz.choose_spec).mpr ⟨l,r⟩)))
        · have sides : gap P a=gap P (rightPart a i) := by simpa [r,l] using eq
          have h := ih _ (by have :=i.isLt;omega : m-i.val-1<m) _ (sides ▸ ne)
          obtain ⟨L,k,fit,w,lp,ub,c,coord,js⟩ := h
          exact ⟨L,i.val+1+k,by have :=i.isLt;omega,w,lp,ub,c,
            placed_right i hz.choose_spec l coord,sides.trans js⟩
      · by_cases r : zeroword (rightPart a i)
        · have sides : gap P a=gap P (leftPart a i) := by simpa [r,l] using eq
          have h := ih _ i.isLt _ (sides ▸ ne)
          obtain ⟨L,k,fit,w,lp,ub,c,coord,js⟩ := h
          exact ⟨L,k,by have :=i.isLt;omega,w,lp,ub,c,placed_left i hz.choose_spec r coord,
            sides.trans js⟩
        · exact False.elim (ne (by simpa [r,l] using eq))
    · let w := decode a
      have eq : gap P a=runGap P w := by
        unfold gap test
        rw [testPoly,testPoly,dite_eq_right hz,dite_eq_right hz]
        rfl
      have hm : 0<m := by
        by_contra! n
        have z : zeroword a := fun i => False.elim (by have :=i.isLt;omega)
        exact ne (zero_test_gap P M _ _ z)
      have ec : e w ≤ 4 := by
        by_contra! H
        have Z : runGap P w=0 := by simp [runGap,fourth,runPoly,show m≠0 by omega,
          show ¬e w ≤ 4 by omega]
        exact ne (eq.trans Z)
      have L8 : m ≤ 8 := by have :=length_bound w;omega
      refine ⟨m,0,by omega,w,hm,L8,ec,⟨?_,?_⟩,eq⟩
      · intro j
        simpa only [Nat.zero_add] using (congrFun (decoded_letters a (fun i h=>hz ⟨i,h⟩)) j).symm
      · intro j h
        exact False.elim (by have :=j.isLt;omega)

end C185Changed
