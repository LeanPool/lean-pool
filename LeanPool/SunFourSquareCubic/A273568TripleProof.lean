/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleDefs
public import LeanPool.SunFourSquareCubic.A273568PanelProof
public import LeanPool.SunFourSquareCubic.A273568OddGrid

/-! # Triple Proof -/

@[expose] public section

namespace Sun273568.Triples
open Geo Sun273568.Field Strips


lemma low_lt {w u : ℕ} (h : (low w).testBit u = true) : u < w := by
  rwa [low,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at h

lemma band_lt {w u : ℕ} {d : Vec} {l : List (List Vec)}
    (h : (band w d l).testBit u = true) : u < w * l.length := by
  induction l generalizing u with
  | nil => simp [band] at h
  | cons t l ih =>
    rw [List.length_cons,Nat.mul_succ]
    simp only [band,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨hle,h⟩
    · split at h
      · have := low_lt h; omega
      · simp at h
    · have := ih h; omega

lemma stripe_lt {w i u : ℕ} {D : List Vec}
    (h : (stripe w D i).testBit u = true) : u < w * width D := by
  unfold stripe at h
  split at h
  · exact low_lt h
  · have := band_lt h
    rwa [List.length_sublistsLen] at this

lemma band_hit {w u i : ℕ} {d : Vec} {l : List (List Vec)} {t : List Vec}
    (ht : l[i]? = some t) (hu : u < w)
    (h : (band w d l).testBit (w * i + u) = true) : d ∈ t := by
  induction l generalizing i with
  | nil => simp at ht
  | cons a l ih =>
    simp only [band,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at ht
      subst a
      simp only [Nat.mul_zero,zero_add] at h
      rcases h with h|h
      · split at h
        next e => exact List.contains_iff_mem.mp e
        · simp at h
      · omega
    | succ i =>
      rw [List.getElem?_cons_succ] at ht
      rw [Nat.mul_succ] at h
      rcases h with h|⟨_,h⟩
      · split at h
        · have := low_lt h; omega
        · simp at h
      · exact ih ht (by rwa [show w * i + w + u - w=w * i + u by omega] at h)

/-- The hit condition used in the triple proof argument. -/
def Hit (p : ℤ) (D : List Vec) (z : Vec) (i : ℕ) : Prop :=
  ∃ t, (List.sublistsLen 2 D)[i]? = some t ∧ ∀ d ∈ t, p ∣ dot d z

lemma stripe_hit {w u i j : ℕ} {p : ℤ} {D : List Vec} {z : Vec}
    (ht : Hit p D z i) (hu : u < w)
    (h : (stripe w D j).testBit (w * i + u) = true) : p ∣ dot (Panels.dir D j) z := by
  obtain ⟨t,ht,hd⟩ := ht
  unfold stripe at h
  split at h
  next e => rw [beq_iff_eq] at e; subst j; exact Panels.unused _ _ _
  · exact hd _ (band_hit ht hu h)

/-- The idx data for the triple proof construction. -/
def idx (D : List Vec) (i j k : ℕ) := width D * 15 * i + (width D * j + k)

lemma use_mask {i j k p : ℕ} {D : List Vec} {z : Vec} {a : Panels.Entry}
    (hj : j < 15) (hk : k < width D)
    (h₁ : Hit 3 dirs3 z i) (h₂ : Hit 5 dirs5 z j) (h₃ : Hit p D z k)
    (h : (mask D a).testBit (idx D i j k) = true) :
    3 ∣ dot (Panels.dir dirs3 a.i) z ∧ 5 ∣ dot (Panels.dir dirs5 a.j) z ∧
      (p : ℤ) ∣ dot (Panels.dir D a.k) z := by
  simp only [mask,Nat.testBit_and,Bool.and_eq_true] at h
  have hlt : width D * j + k < width D * 15 := by
    have := Nat.mul_le_mul_left (width D) (show j + 1 ≤ 15 by omega)
    rw [Nat.mul_succ] at this
    omega
  refine ⟨stripe_hit h₁ hlt h.1.1,?_,?_⟩
  · have hr := repeat_index h.1.2 (fun _ h' => stripe_lt h')
    rw [idx,Nat.mul_add_mod,Nat.mod_eq_of_lt hlt] at hr
    exact stripe_hit h₂ hk hr
  · have hr := repeat_index h.2 (fun t h' => by simpa using stripe_lt h')
    rw [idx,show width D * 15 * i + (width D * j + k) = width D * (15 * i + j) + k by ring,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hk] at hr
    exact stripe_hit (w:=1) (u:=0) h₃ (by decide) (by simpa using hr)

lemma take_score {i j k p : ℕ} {D : List Vec} {x z b r : Vec} {l : List Panels.Entry}
    (cop : IsCoprime 15 (p : ℤ)) (hj : j < 15) (hk : k < width D)
    (h₁ : Hit 3 dirs3 z i) (h₂ : Hit 5 dirs5 z j) (h₃ : Hit p D z k)
    (h : (score p D x b r l).testBit (idx D i j k) = true) :
    OddGrid.Tiling 8 (15 * (p : ℤ)) x z r b := by
  induction l with
  | nil => simp [score] at h
  | cons a l ih =>
    rw [score,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      next hc =>
        rw [check,Bool.and_eq_true,beq_iff_eq] at hc
        obtain ⟨u,v,w⟩ := use_mask hj hk h₁ h₂ h₃ h
        have h' := Panels.checked cop hc.1 u v w
        exact .done (M:=a.mat) ⟨h'.1,hc.2,h'.2⟩
      · simp at h
    · exact ih h

theorem tiling {i j k p : ℕ} {D : List Vec} {x z b r : Vec} {T : Tree}
    (cop : IsCoprime 15 (p : ℤ)) (hj : j < 15) (hk : k < width D)
    (h₁ : Hit 3 dirs3 z i) (h₂ : Hit 5 dirs5 z j) (h₃ : Hit p D z k)
    (h : (covered p D x b r T).testBit (idx D i j k) = true) :
    OddGrid.Tiling 8 (15 * (p : ℤ)) x z r b := by
  induction T generalizing b with
  | leaf l => exact take_score cop hj hk h₁ h₂ h₃ h
  | split l _ _ _ _ iu iv iw it =>
    simp only [covered,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨⟨⟨a,c⟩,d⟩,e⟩
    · exact take_score cop hj hk h₁ h₂ h₃ h
    · exact .split (iu a) (iv c) (iw d) (it e)

end Sun273568.Triples
