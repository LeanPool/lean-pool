/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadProof
public import LeanPool.SunFourSquareCubic.A273568QuadSparse

/-! # Quad Sparse Proof -/

@[expose] public section

namespace Sun273568.Quad
open Strips Sun273568.Field


lemma ascend {w m x t n : ℕ} (ht : t < 2 ^ n) (h : m.testBit x = true) :
    (repeatBits w m n).testBit (w * t + x) = true := by
  induction n generalizing t with
  | zero =>
    have : t = 0 := by omega
    simpa [repeatBits,this] using h
  | succ n ih =>
    rw [repeatBits,Nat.testBit_or,Bool.or_eq_true]
    by_cases e : t < 2 ^ n
    · exact .inl (ih e)
    · right
      rw [pow_succ] at ht
      have hl := Nat.mul_le_mul_left w (show 2 ^ n ≤ t by omega)
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        show w * t + x - w * 2 ^ n = w * (t - 2 ^ n) + x by rw [Nat.mul_sub];omega]
      exact ⟨by omega,ih (by omega)⟩

lemma descend {w m x t n : ℕ} (ht : t < 2 ^ n)
    (h : m.testBit (w * t + x) = true) : (down w m n).testBit x = true := by
  induction n generalizing t x with
  | zero =>
    have : t = 0 := by omega
    simpa [down,this] using h
  | succ n ih =>
    rw [down,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true]
    by_cases e : t < 2 ^ n
    · exact .inl (ih e h)
    · rw [pow_succ] at ht
      right
      apply ih (t:=t - 2 ^ n) (by omega)
      rw [← add_assoc,← Nat.mul_add,Nat.sub_add_cancel (by omega : 2 ^ n ≤ t)]
      exact h

lemma listed {l : List ℕ} {i : ℕ} (h : (flags l).testBit i = true) : i ∈ l := by
  induction l with
  | nil => simp [flags] at h
  | cons a l ih =>
    rw [flags,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    rcases h with rfl|h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

lemma match_row {P Q m a b x : ℕ} {B : Exceptions} (h : checkRow P Q m B a = true)
    (hQ : Q ≤ 32) (hb : 0 < b) (hb' : b < Q)
    (ha : (bars P a m).testBit x = true)
    (hc : (bars P a m).testBit (24 * P * b + x) = true) :
    x ∈ bucket B a b := by
  simp only [checkRow,Bool.or_eq_true,beq_iff_eq,List.all_eq_true] at h
  rcases h with h|h
  · have hd : (down (24 * P) (bars P a m >>> (24 * P)) 5).testBit x = true := by
      apply descend (t:=b - 1) (by omega)
      rw [Nat.testBit_shiftRight,show 24 * P + (24 * P * (b - 1) + x) = 24 * P * b + x by
        rw [Nat.mul_sub,Nat.mul_one]
        have := Nat.mul_le_mul_left (24 * P) hb
        rw [Nat.mul_one] at this
        omega]
      exact hc
    have e := congrArg (fun z : ℕ => z.testBit x) h
    simp [ha,hd] at e
  · have hx := h (b - 1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel hb] at hx
    rcases hx with hx|hx
    · have he := congrArg (fun z : ℕ => z.testBit x) hx
      simp only [Nat.testBit_and,Nat.testBit_shiftRight,ha,hc] at he
      simp at he
    · apply listed
      have he := congrArg (fun z : ℕ => z.testBit x) hx
      simpa only [Nat.testBit_and,Nat.testBit_shiftRight,ha,hc,Bool.true_and] using he

/-- The pos data for the quad sparse proof construction. -/
def pos (P t r s : ℕ) := 24 * P * s + (24 * r + t)

/-- A possible failure requires all four corners to be absent. -/
theorem sparse_sound {P Q m t r s a b : ℕ} {B : Exceptions}
    (h : sparse P Q m B = true) (hQ : Q ≤ 32) (ht : t < 24)
    (ha : 0 < a) (hb : 0 < b) (hr : r + a < P) (hs : s + b < Q)
    (miss : ∀ i ∈ [r, r + a], ∀ j ∈ [s, s + b], m.testBit (pos P t i j) = false) :
    pos P t r s ∈ bucket B a b := by
  have hm (i j : ℕ) (hi : i ∈ [r, r + a]) (hj : j ∈ [s, s + b]) :
      (low (24 * P * Q) ^^^ m).testBit (pos P t i j) = true := by
    have hi' : i < P := by simp at hi;omega
    have hj' : j < Q := by simp at hj;omega
    have hu := Nat.mul_le_mul_left (24 * P) (show j + 1 ≤ Q by omega)
    rw [Nat.mul_succ] at hu
    have hl : pos P t i j < 24 * P * Q := by unfold pos;omega
    rw [Nat.testBit_xor, low, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true hl,
      miss i hi j hj]
    rfl
  have cross (j : ℕ) (hj : j ∈ [s, s + b]) :
      (bars P a (low (24 * P * Q) ^^^ m)).testBit (pos P t r j) = true := by
    have hj' : j < Q := by simp at hj;omega
    rw [bars,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true,
      Nat.testBit_shiftRight,show 24 * a + pos P t r j = pos P t (r + a) j by unfold pos;ring]
    refine ⟨⟨hm r j (by simp) hj,hm (r + a) j (by simp) hj⟩,?_⟩
    apply ascend (t:=j) (by omega)
    rw [low,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega
  have hc := List.all_eq_true.mp h (a - 1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel ha] at hc
  apply match_row hc hQ hb (by omega) (cross s (by simp))
  rw [show 24 * P * b + pos P t r s = pos P t r (s + b) by unfold pos;ring]
  exact cross (s + b) (by simp)


theorem verify_sound {D E : List Vec} {p q i j prev : ℕ} {x b r z : Vec}
    {B : Exceptions} {T : Plan} {d f e g : Vec}
    (cp : IsCoprime 15 (p : ℤ)) (cq : IsCoprime (15 * (p : ℤ)) (q : ℤ))
    (hi : i < 4) (hj : j < 6) (hQ : E.length ≤ 32)
    (hd : d ∈ D) (hf : f ∈ D) (he : e ∈ E) (hg : g ∈ E)
    (ho : D.idxOf d < D.idxOf f) (ho' : E.idxOf e < E.idxOf g)
    (h₁ : Panels.Meets 3 dirs3 z i) (h₂ : Panels.Meets 5 dirs5 z j)
    (h₃ : ∀ a ∈ [d, f], (p : ℤ) ∣ dot a z) (h₄ : ∀ a ∈ [e, g], (q : ℤ) ∣ dot a z)
    (empty : ∀ a ∈ [d, f], ∀ c ∈ [e, g], prev.testBit (raw D E i j a c) = false)
    (h : verify p q D E x b r B prev T = true)
    (ok : raw D E i j d e ∉ bucket B (D.idxOf f - D.idxOf d) (E.idxOf g - E.idxOf e)) :
    OddGrid.Tiling 8 (15 * (p : ℤ) * q) x z r b := by
  have keep (l : List Cell) (b : Vec) (m : ℕ)
      (hem : ∀ a ∈ [d, f], ∀ c ∈ [e, g], m.testBit (raw D E i j a c) = false)
      (hn : ¬ OddGrid.Tiling 8 (15 * (p : ℤ) * q) x z r b) :
      ∀ a ∈ [d, f], ∀ c ∈ [e, g], (m ||| score p q D E x b r l).testBit (raw D E i j a c) = false
        := by
    intro a ha c hc
    rw [Nat.testBit_or,hem a ha c hc,Bool.false_or]
    apply Bool.eq_false_iff.mpr
    intro hm
    have ha' : a ∈ D := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> assumption
    have hc' : c ∈ E := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption
    exact hn (from_score cp cq hi hj ha' hc' h₁ h₂ (h₃ a ha) (h₄ c hc) hm)
  induction T generalizing b prev with
  | leaf l =>
    by_contra hn
    have hm := keep l b prev empty hn
    have hu := List.idxOf_lt_length_of_mem hf
    have hv := List.idxOf_lt_length_of_mem hg
    apply ok
    rw [verify] at h
    apply sparse_sound (r:=D.idxOf d) (s:=E.idxOf e) (t:=4 * j + i) h hQ
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [Nat.add_sub_of_le ho.le,Nat.add_sub_of_le ho'.le]
    intro a ha c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hc
    rcases ha with rfl|rfl <;> rcases hc with rfl|rfl
    · exact hm d (by simp) e (by simp)
    · exact hm d (by simp) g (by simp)
    · exact hm f (by simp) e (by simp)
    · exact hm f (by simp) g (by simp)
  | split l _ _ _ _ ia ib ic id =>
    by_contra hn
    have hem := keep l b prev empty hn
    simp only [verify,Bool.and_eq_true] at h
    exact hn (.split (ia hem h.1.1.1) (ib hem h.1.1.2) (ic hem h.1.2) (id hem h.2))


end Sun273568.Quad
