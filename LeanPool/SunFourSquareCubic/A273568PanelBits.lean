/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Panels
public import LeanPool.SunFourSquareCubic.A273568StripProof

/-! # Panel Bits -/

@[expose] public section

namespace Sun273568.Panels
open Sun273568.Field


/-- The meets condition used in the panel bits argument. -/
def Meets (q : ℤ) (D : List Vec) (z : Vec) (i : ℕ) : Prop :=
  q ∣ dot (dir D (i + 1)) z

lemma unused (q : ℤ) (D : List Vec) (z : Vec) :
    q ∣ dot (dir D 0) z := by simp [dir,dot]

lemma beyond {q : ℤ} {D : List Vec} {z : Vec} {i : ℕ} (h : D.length < i) :
    q ∣ dot (dir D i) z := by
  have hh : D[i - 1]? = none := List.getElem?_eq_none (by omega)
  simp [dir,show i ≠ 0 by omega,hh,dot]

lemma small {w n u i : ℕ} (hu : u ≤ n) (h : (lane w n u).testBit i = true) :
    i < w * n := by
  unfold lane at h
  split at h
  · rwa [Strips.low,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at h
  next e =>
    simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Strips.low,
      Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one] at h
    have ne : u ≠ 0 := fun eq => e (beq_iff_eq.mpr eq)
    have hle := Nat.mul_le_mul_left w (show u - 1 + 1 ≤ n by omega)
    rw [Nat.mul_add,Nat.mul_one] at hle
    omega

lemma slot {w n u i : ℕ} (h : (lane w n u).testBit i = true) :
    u = 0 ∨ u ≠ 0 ∧ w * (u - 1) ≤ i ∧ i - w * (u - 1) < w := by
  unfold lane at h
  split at h
  next he => exact .inl (beq_iff_eq.mp he)
  next he =>
    right
    refine ⟨fun eq => he (beq_iff_eq.mpr eq),?_⟩
    simpa only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Strips.low,
      Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one] using h

lemma mask_sound {a : Entry} {D : List Vec} {z : Vec} {p : ℕ} (hlen : D.length ≤ 256)
    {i j k : ℕ} (hi : i < 4) (hk : k < 256)
    (ha : Meets 3 dirs3 z i) (hb : Meets 5 dirs5 z j) (hc : Meets p D z k)
    (h : (mask a).testBit (256 * (4 * j + i) + k) = true) :
    3 ∣ dot (dir dirs3 a.i) z ∧ 5 ∣ dot (dir dirs5 a.j) z ∧ (p : ℤ) ∣ dot (dir D a.k) z := by
  simp only [mask,Nat.testBit_and,Bool.and_eq_true] at h
  refine ⟨?_,?_,?_⟩
  · by_cases e : a.i ≤ 4
    · have hh := Strips.repeat_index h.1.2 (fun _ h' => small e h')
      rcases slot hh with h0|h0
      · rw [h0]; exact unused _ _ _
      · rw [show a.i = i + 1 by omega]; exact ha
    · exact beyond (by change 4 < a.i;omega)
  · rcases slot h.1.1 with h0|h0
    · rw [h0]; exact unused _ _ _
    · rw [show a.j = j + 1 by omega]; exact hb
  · by_cases e : a.k ≤ 256
    · have hh := Strips.repeat_index h.2 (fun _ h' => small e h')
      rcases slot hh with h0|h0
      · rw [h0]; exact unused _ _ _
      · rw [show a.k = k + 1 by omega]; exact hc
    · exact beyond (by omega)

lemma almost {p m : ℕ} (h : enough p m = true) {i j : ℕ}
    (hi : i < p + 1) (hj : j < p + 1) (hne : i ≠ j) :
    m.testBit i = true ∨ m.testBit j = true := by
  let f := Strips.low (p + 1)
  let u := (f - (m &&& f)).log2
  have eq : (m &&& f) ||| (1 <<< u) = f := beq_iff_eq.mp h
  have holds (k : ℕ) (hk : k < p + 1) : m.testBit k = true ∨ u = k := by
    have hbit : f.testBit k = true := by
      rw [show f = (1 <<< (p + 1)) - 1 by rfl,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
          decide_eq_true_eq]; exact hk
    have he := congrArg (fun a : ℕ => a.testBit k) eq
    simp only [Nat.testBit_or,Nat.testBit_and,hbit,Bool.and_true,Bool.or_eq_true,
      Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at he
    exact he
  rcases holds i hi with hi|hi
  · exact .inl hi
  rcases holds j hj with hj|hj
  · exact .inr hj
  · exact (hne (hi.symm.trans hj)).elim

lemma member {L : List Entry} {k : ℕ} (h : (total L).testBit k = true) :
    ∃ a ∈ L, (mask a).testBit k = true := by
  induction L with
  | nil => simp [total] at h
  | cons a L ih =>
    rw [total,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨a,List.mem_cons_self,h⟩
    obtain ⟨b,hb,hb'⟩ := ih h
    exact ⟨b,List.mem_cons_of_mem _ hb,hb'⟩

/-- A pair of distinct indices is needed when the corresponding prime splits.
    On the weak branch the same index is used twice. -/
def Supply (q : ℕ) (s : Bool) (D : List Vec) (z : Vec) : Prop :=
  ∃ i j : ℕ, i < q + 1 ∧ (if s then j < i else j = i) ∧
    Meets q D z i ∧ Meets q D z j

theorem select {L : List Entry} {s : Bool} {D : List Vec} {p : ℕ} {z : Vec}
    (hl : D.length = p + 1) (hp : p < 256)
    (s3 : Supply 3 false dirs3 z) (s5 : Supply 5 s dirs5 z) (sp : Supply p true D z)
    (h : test p s (total L) = true) :
    ∃ a ∈ L, 3 ∣ dot (dir dirs3 a.i) z ∧ 5 ∣ dot (dir dirs5 a.j) z ∧
      (p : ℤ) ∣ dot (dir D a.k) z := by
  obtain ⟨i,_,hi,_,ha,_⟩ := s3
  obtain ⟨j,j',hj,hj',hb,hb'⟩ := s5
  obtain ⟨k,k',hk,hk',hc,hc'⟩ := sp
  change k' < k at hk'
  have ht := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  have he : enough p (slice (total L) i j ||| slice (total L) i j') = true := by
    cases s with
    | true => exact List.all_eq_true.mp ht j' (List.mem_range.mpr hj')
    | false =>
      change j' = j at hj'
      rw [hj']; exact ht
  have ex : ∃ u v, Meets 5 dirs5 z u ∧ Meets p D z v ∧ v < 256 ∧
      (slice (total L) i u).testBit v = true := by
    rcases almost he hk (show k' < p + 1 by omega) (by omega) with h1|h1
    · rw [Nat.testBit_or,Bool.or_eq_true] at h1
      exact h1.elim (fun h2 => ⟨j,k,hb,hc,by omega,h2⟩) (fun h2 => ⟨j',k,hb',hc,by omega,h2⟩)
    · rw [Nat.testBit_or,Bool.or_eq_true] at h1
      exact h1.elim (fun h2 => ⟨j,k',hb,hc',by omega,h2⟩) (fun h2 => ⟨j',k',hb',hc',by omega,h2⟩)
  obtain ⟨u,v,hu,hv,hv',hit⟩ := ex
  rw [slice,Nat.testBit_shiftRight] at hit
  obtain ⟨a,ha',hh⟩ := member hit
  exact ⟨a,ha',mask_sound (by omega) hi hv' ha hu hv hh⟩

end Sun273568.Panels
