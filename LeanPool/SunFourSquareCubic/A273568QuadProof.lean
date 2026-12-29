/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadDefs
public import LeanPool.SunFourSquareCubic.A273568TripleProof

/-! # Quad Proof -/

@[expose] public section

namespace Sun273568.Quad
open Geo Strips Sun273568.Field


lemma works {p q : ℕ} {D E : List Vec} {x b r z : Vec} {a : Cell}
    (cp : IsCoprime 15 (p : ℤ)) (cq : IsCoprime (15 * (p : ℤ)) (q : ℤ))
    (h : hit p q D E x b r a = true)
    (h₁ : 3 ∣ dot (Panels.dir dirs3 a.i) z) (h₂ : 5 ∣ dot (Panels.dir dirs5 a.j) z)
    (h₃ : (p : ℤ) ∣ dot (Panels.dir D a.k) z) (h₄ : (q : ℤ) ∣ dot (Panels.dir E a.l) z) :
    OddGrid.Works 8 (15 * (p : ℤ) * q) x z b r a.mat := by
  simp only [hit,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,ho⟩,he⟩,h3⟩,h5⟩,hp⟩,hq⟩,hf⟩,hg⟩,hw⟩,hj⟩,hu⟩,hl⟩ := h
  obtain ⟨a₁,b₁,c₁⟩ := Panels.divides h3 h₁
  obtain ⟨a₂,b₂,c₂⟩ := Panels.divides h5 h₂
  obtain ⟨a₃,b₃,c₃⟩ := Panels.divides hp h₃
  obtain ⟨a₄,b₄,c₄⟩ := Panels.divides hq h₄
  have join (n : ℤ) (a : 3 ∣ n) (b : 5 ∣ n) (c : (p : ℤ) ∣ n) (d : (q : ℤ) ∣ n) :
      15 * (p : ℤ) * q ∣ n := cq.mul_dvd (cp.mul_dvd (by omega) c) d
  simp only [Geo.lo,Geo.hi,Int.natCast_natAbs] at hw hj hu hl
  exact ⟨ho,he,join _ a₁ a₂ a₃ a₄,join _ b₁ b₂ b₃ b₄,join _ c₁ c₂ c₃ c₄,hf,hg,hw,hj,hu,hl⟩

/-- The raw data for the quad proof construction. -/
def raw (D E : List Vec) (i j : ℕ) (d e : Vec) :=
  (24 * D.length) * E.idxOf e + (24 * D.idxOf d + (4 * j + i))

lemma use_lane {w u t n a : ℕ} {D : List Vec} {z : Vec} {q : ℤ} (hu : u < w)
    (ha : (Panels.lane w n a).testBit (w * t + u) = true)
    (h : q ∣ dot (Panels.dir D (t + 1)) z) : q ∣ dot (Panels.dir D a) z := by
  rcases Panels.slot ha with rfl|⟨hne,hle,hlt⟩
  · exact Panels.unused _ _ _
  have e : a - 1 = t := by
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with lt|gt
    · have hh := Nat.mul_le_mul_left w (show (a - 1) + 1 ≤ t by omega)
      rw [Nat.mul_succ] at hh
      omega
    · have hh := Nat.mul_le_mul_left w (show t + 1 ≤ a - 1 by omega)
      rw [Nat.mul_succ] at hh
      omega
  rw [show a = t + 1 by omega]; exact h

lemma dir_idx {D : List Vec} {d : Vec} (h : d ∈ D) : Panels.dir D (D.idxOf d + 1) = d := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
  have aux (l : List Vec) (hm : d ∈ l) : l[l.idxOf d]? = some d := by
    induction l with
    | nil => contradiction
    | cons b l ih =>
      by_cases hb : b = d
      · subst b; simp
      · have h' := ih ((List.mem_cons.mp hm).resolve_left (Ne.symm hb))
        simp [hb,h']
  simp [Panels.dir,aux D (List.mem_iff_getElem.mpr ⟨i,hi,he⟩)]

lemma test_mask {i j p q : ℕ} {D E : List Vec} {d e z : Vec} {a : Cell}
    (hi : i < 4) (hj : j < 6) (hd : d ∈ D) (he : e ∈ E)
    (h₁ : Panels.Meets 3 dirs3 z i) (h₂ : Panels.Meets 5 dirs5 z j)
    (h₃ : (p : ℤ) ∣ dot d z) (h₄ : (q : ℤ) ∣ dot e z)
    (hj' : a.j ≤ 6) (h : (mask D E a).testBit (raw D E i j d e) = true) :
    3 ∣ dot (Panels.dir dirs3 a.i) z ∧ 5 ∣ dot (Panels.dir dirs5 a.j) z ∧
    (p : ℤ) ∣ dot (Panels.dir D a.k) z ∧ (q : ℤ) ∣ dot (Panels.dir E a.l) z := by
  have hd' := List.idxOf_lt_length_of_mem hd
  have hl : 24 * D.idxOf d + (4 * j + i) < 24 * D.length := by omega
  have hs : 4 * j + i < 24 := by omega
  simp only [mask,raw,Nat.testBit_and,Bool.and_eq_true] at h
  have ha := repeat_index h.2 (fun t ht => by
    rw [Nat.testBit_and,Bool.and_eq_true] at ht
    exact Panels.small hj' ht.1)
  rw [show 24 * D.length * E.idxOf e + (24 * D.idxOf d + (4 * j + i)) =
        24 * (D.length * E.idxOf e + D.idxOf d) + (4 * j + i) by ring,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hs,Nat.testBit_and,Bool.and_eq_true] at ha
  refine ⟨?_,?_,?_,?_⟩
  · by_cases hle : a.i ≤ 4
    · have hh := repeat_index ha.2 (fun _ h' => Panels.small hle h')
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hi] at hh
      exact use_lane (w:=1) (u:=0) (t:=i) (n:=4) (by decide) (by simpa using hh) h₁
    · exact Panels.beyond (by change 4 < a.i; omega)
  · exact use_lane hi ha.1 h₂
  · by_cases hle : a.k ≤ D.length
    · have hh := repeat_index h.1.2 (fun _ h' => Panels.small hle h')
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hl] at hh
      exact use_lane hs hh (by rw [dir_idx hd];exact h₃)
    · exact Panels.beyond (by omega)
  · exact use_lane hl h.1.1 (by rw [dir_idx he];exact h₄)

lemma pack_bit {w i k : ℕ} {f : List Vec → ℕ} {l : List (List Vec)} {t : List Vec}
    (hi : l[i]? = some t) (h : (f t).testBit k = true) :
    (pack w f l).testBit (w * i + k) = true := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [pack,Nat.testBit_or,Bool.or_eq_true]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hi
      subst a
      left;simpa using h
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      right
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.mul_succ,
        show w * i + w + k - w = w * i + k by omega]
      exact ⟨by omega,ih hi⟩

lemma expand_bit {w i k : ℕ} {f : Vec → ℕ} {D t : List Vec}
    (hi : (List.sublistsLen 2 D)[i]? = some t) (_hk : k < w)
    (h : ∀ d ∈ t, (f d).testBit k = true) :
    (expand w D f).testBit (w * i + k) = true := by
  apply pack_bit hi
  have ht := (List.mem_sublistsLen.mp (List.mem_of_getElem? hi)).2
  rcases t with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩
  · simp at ht
  · simp at ht
  · rw [rowPair,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨h _ List.mem_cons_self,h _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · simp at ht

lemma part_bit {w m i k : ℕ} (hk : k < w) (h : m.testBit (w * i + k) = true) :
    (sectionBits w m i).testBit k = true := by
  rw [sectionBits,Nat.testBit_and,Nat.testBit_shiftRight,h,low,Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one,decide_eq_true hk];rfl

/-- The index data for the quad proof construction. -/
def index (D : List Vec) (i j u v : ℕ) := 24 * Triples.width D * v + (24 * u + (4 * j + i))

lemma bit_miss {D E t s : List Vec} {m i j u v : ℕ}
    (hi : i < 4) (hj : j < 6)
    (ht : (List.sublistsLen 2 D)[u]? = some t) (hs : (List.sublistsLen 2 E)[v]? = some s)
    (absent : ∀ d ∈ t, ∀ e ∈ s, m.testBit (raw D E i j d e) = false) :
    (missing D E m).testBit (index D i j u v) = true := by
  have hu : u < Triples.width D := by
    obtain ⟨hh,_⟩ := List.getElem?_eq_some_iff.mp ht
    rw [Triples.width,← List.length_sublistsLen]
    exact hh
  have hd := (List.mem_sublistsLen.mp (List.mem_of_getElem? ht)).1
  have he := (List.mem_sublistsLen.mp (List.mem_of_getElem? hs)).1
  have hl : 4 * j + i < 24 := by omega
  unfold missing index
  dsimp only
  apply expand_bit hs (by omega)
  intro e hem
  have he' := List.idxOf_lt_length_of_mem (he.subset hem)
  let w := 24 * D.length
  let b := sectionBits w (low (w * E.length) ^^^ m) (E.idxOf e)
  have single (d : Vec) (h : d ∈ t) : b.testBit (24 * D.idxOf d + (4 * j + i)) = true := by
    have hd' := List.idxOf_lt_length_of_mem (hd.subset h)
    have hlt : 24 * D.idxOf d + (4 * j + i) < w := by unfold w;omega
    have htop : raw D E i j d e < w * E.length := by
      have := Nat.mul_le_mul_left w (show E.idxOf e + 1 ≤ E.length by omega)
      rw [Nat.mul_succ] at this
      change w * E.idxOf e + _ < _
      omega
    apply part_bit hlt
    change (low (w * E.length) ^^^ m).testBit (raw D E i j d e) = true
    rw [Nat.testBit_xor,low,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
      decide_eq_true htop,absent d h e hem]
    rfl
  split
  next eq =>
    have heq : b = 0 := beq_iff_eq.mp eq
    have ht' := (List.mem_sublistsLen.mp (List.mem_of_getElem? ht)).2
    cases t with
    | nil => contradiction
    | cons a l =>
      have hh := single a List.mem_cons_self
      simp [heq] at hh
  · exact expand_bit ht hl (fun d h => part_bit hl (single d h))

lemma from_score {D E : List Vec} {p q i j : ℕ} {x b r z d e : Vec} {l : List Cell}
    (cp : IsCoprime 15 (p : ℤ)) (cq : IsCoprime (15 * (p : ℤ)) (q : ℤ))
    (hi : i < 4) (hj : j < 6) (hd : d ∈ D) (he : e ∈ E)
    (h₁ : Panels.Meets 3 dirs3 z i) (h₂ : Panels.Meets 5 dirs5 z j)
    (h₃ : (p : ℤ) ∣ dot d z) (h₄ : (q : ℤ) ∣ dot e z)
    (h : (score p q D E x b r l).testBit (raw D E i j d e) = true) :
    OddGrid.Tiling 8 (15 * (p : ℤ) * q) x z r b := by
  induction l with
  | nil => simp [score] at h
  | cons a l ih =>
    rw [score,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      next hc =>
        have hj' : a.j ≤ 6 := by
          by_contra hne
          simp [hit,show ¬a.j ≤ 6 from hne] at hc
        obtain ⟨h3,h5,hp,hq⟩ := test_mask hi hj hd he h₁ h₂ h₃ h₄ hj' h
        exact .done (works cp cq hc h3 h5 hp hq)
      · simp at h
    · exact ih h

theorem tiling {D E t s : List Vec} {p q i j u v prev : ℕ} {x b r z : Vec} {T : Tree}
    (cp : IsCoprime 15 (p : ℤ)) (cq : IsCoprime (15 * (p : ℤ)) (q : ℤ))
    (hi : i < 4) (hj : j < 6)
    (ht : (List.sublistsLen 2 D)[u]? = some t) (hs : (List.sublistsLen 2 E)[v]? = some s)
    (h₁ : Panels.Meets 3 dirs3 z i) (h₂ : Panels.Meets 5 dirs5 z j)
    (h₃ : ∀ d ∈ t, (p : ℤ) ∣ dot d z) (h₄ : ∀ e ∈ s, (q : ℤ) ∣ dot e z)
    (empty : ∀ d ∈ t, ∀ e ∈ s, prev.testBit (raw D E i j d e) = false)
    (h : (failures p q D E x b r prev T).testBit (index D i j u v) = false) :
    OddGrid.Tiling 8 (15 * (p : ℤ) * q) x z r b := by
  have hd := (List.mem_sublistsLen.mp (List.mem_of_getElem? ht)).1
  have he := (List.mem_sublistsLen.mp (List.mem_of_getElem? hs)).1
  have keep (l : List Cell) (b : Vec) (m : ℕ)
      (hem : ∀ d ∈ t, ∀ e ∈ s, m.testBit (raw D E i j d e) = false)
      (hn : ¬ OddGrid.Tiling 8 (15 * (p : ℤ) * q) x z r b) :
      ∀ d ∈ t, ∀ e ∈ s, (m ||| score p q D E x b r l).testBit (raw D E i j d e) = false := by
    intro d hdt e hes
    rw [Nat.testBit_or,hem d hdt e hes,Bool.false_or]
    apply Bool.eq_false_iff.mpr
    intro hm
    exact hn (from_score cp cq hi hj (hd.subset hdt) (he.subset hes) h₁ h₂ (h₃ d hdt) (h₄ e hes)
      hm)
  induction T generalizing b prev with
  | leaf l =>
    by_contra hn
    have hbit := bit_miss hi hj ht hs (keep l b prev empty hn)
    rw [failures,hbit] at h
    contradiction
  | split l _ _ _ _ ia ib ic id =>
    by_contra hn
    have hem := keep l b prev empty hn
    simp only [failures,Nat.testBit_or,Bool.or_eq_false_iff] at h
    exact hn (.split (ia hem h.1.1.1) (ib hem h.1.1.2) (ic hem h.1.2) (id hem h.2))

end Sun273568.Quad
