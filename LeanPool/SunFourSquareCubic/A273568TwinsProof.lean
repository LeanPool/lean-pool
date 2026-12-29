/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Twins
public import LeanPool.SunFourSquareCubic.A273568Grid

/-! # Twins Proof -/

@[expose] public section

namespace Sun273568.Twins
open Mark Walk


/-- The flip data for the twins proof construction. -/
def flip (a : Label) : Label := ⟨a.x,a.lines,a.go,a.back⟩

lemma reverse_reverse (a : Label) : flip (flip a) = a := rfl

lemma same {b : Book} {i j : ℕ} (h : samePair b i j = true) :
    Mark.decode b j = flip (Mark.decode b i) := by
  simp only [samePair,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨_,hx⟩,hl⟩,hb⟩,hg⟩ := h
  unfold flip
  rw [hx,hl,hb,hg]

lemma find {b : Book} {k : ℕ} {l : List ℕ} {i : ℕ}
    (h : paired b k l = true) (hi : i ∈ l) :
    ∃ j ∈ l, Mark.decode b j = flip (Mark.decode b i) := by
  have two {x y : ℕ} (ht : samePair b x y = true) (hx : i ∈ [x,y]) :
      ∃ j ∈ [x,y], Mark.decode b j = flip (Mark.decode b i) := by
    have e := same ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact ⟨y,by simp,e⟩
    · exact ⟨x,by simp,by rw [e,reverse_reverse]⟩
  induction k generalizing l with
  | zero =>
    rcases l with _|⟨x,_|⟨y,_|⟨z,t⟩⟩⟩
    · simp at hi
    · contradiction
    · exact two h hi
    · contradiction
  | succ k ih =>
    rcases l with _|⟨x,_|⟨y,_|⟨z,t⟩⟩⟩
    · simp at hi
    · contradiction
    · exact two h hi
    rw [paired,Bool.and_eq_true] at h
    by_cases e : side b k i = true
    · obtain ⟨j,hj,he⟩ := ih h.1 (List.mem_filter.mpr ⟨hi,e⟩)
      exact ⟨j,(List.mem_filter.mp hj).1,he⟩
    · obtain ⟨j,hj,he⟩ := ih h.2 (List.mem_filter.mpr ⟨hi,by simp [e]⟩)
      exact ⟨j,(List.mem_filter.mp hj).1,he⟩

lemma all_pairs {F : Family} (hf : F ∈ allFamilies) :
    paired F.b 36 (keys F.states) = true := by
  simp only [allFamilies,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := twins0; rw [testPairs,Bool.and_eq_true] at h; exact h.2
  · have h := twins1; rw [testPairs,Bool.and_eq_true] at h; exact h.2
  · have h := twins2; rw [testPairs,Bool.and_eq_true] at h; exact h.2
  · have h := twins3; rw [testPairs,Bool.and_eq_true] at h; exact h.2
  · have h := twins4; rw [testPairs,Bool.and_eq_true] at h; exact h.2
  · have h := twins5; rw [testPairs,Bool.and_eq_true] at h; exact h.2
  · have h := twins6; rw [testPairs,Bool.and_eq_true] at h; exact h.2
  · have h := twins7; rw [testPairs,Bool.and_eq_true] at h; exact h.2
  · have h := twins8; rw [testPairs,Bool.and_eq_true] at h; exact h.2
  · have h := twins9; rw [testPairs,Bool.and_eq_true] at h; exact h.2

lemma listed {F : Family} {i : ℕ} : Listed F i ↔ i ∈ keys F.states := by
  simp only [Listed,keys,List.mem_flatMap,List.mem_map]

theorem reflected {F : Family} (hf : F ∈ allFamilies) {i : ℕ} (hi : Listed F i) :
    ∃ j, Listed F j ∧ Mark.decode F.b j = flip (Mark.decode F.b i) := by
  obtain ⟨j,hj,eq⟩ := find (all_pairs hf) (listed.mp hi)
  exact ⟨j,listed.mpr hj,eq⟩

/-- Membership is now needed only up to interchange of the two directions. -/
def Retained (F : Family) (a : Label) : Prop :=
  ∃ j, Listed F j ∧ (Mark.decode F.b j = a ∨ Mark.decode F.b j = flip a)

theorem directed {F : Family} (hf : F ∈ allFamilies) {a : Label} (h : Retained F a) :
    ∃ j, Listed F j ∧ Mark.decode F.b j = a := by
  obtain ⟨j,hj,he|he⟩ := h
  · exact ⟨j,hj,he⟩
  obtain ⟨i,hi,e⟩ := reflected hf hj
  exact ⟨i,hi,by rw [e,he,reverse_reverse]⟩

/-- The unsigned coverage condition used in the twins proof argument. -/
def UnsignedCoverage : Prop :=
  ∀ F ∈ allFamilies, ∀ m N : ℕ, Field.Ready N F → m % 11 ≠ 0 →
    131205 < N → (8 * (2 * (m : ℤ) ^ 3)) ^ 2 ≤ (N : ℤ) →
    (N : ℤ) % 4 = 2 → ((N : ℤ) + (2 * (m : ℤ) ^ 3) ^ 2) % 11 = 0 →
    ¬ Fits N m → ∀ v, Valid N v → ∀ a : Label, Field.Candidate F v a →
    Full F.b.p (2 * (m : ℤ) ^ 3) a v → Retained F a

theorem exact_coverage : UnsignedCoverage ↔ Field.LabelCoverage := by
  constructor
  · intro h F hf m N hr he hl hs h4 h11 bad v hv a ha full
    exact directed hf (h F hf m N hr he hl hs h4 h11 bad v hv a ha full)
  · intro h F hf m N hr he hl hs h4 h11 bad v hv a ha full
    obtain ⟨j,hj,e⟩ := h F hf m N hr he hl hs h4 h11 bad v hv a ha full
    exact ⟨j,hj,.inl e⟩

theorem conditional (even : Grid.RotationTables) (odd : UnsignedCoverage) :
    ∀ n : ℕ, ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 :=
  Grid.conditional even (exact_coverage.mp odd)

end Sun273568.Twins
