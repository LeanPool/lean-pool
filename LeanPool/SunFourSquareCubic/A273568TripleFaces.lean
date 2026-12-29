/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleProof
public import LeanPool.SunFourSquareCubic.A273568Jump

/-! # Triple Faces -/

@[expose] public section

namespace Sun273568.Triples
open Geo Mark Lines OddGrid Sun273568.Field


/-- The cert condition used in the triple faces argument. -/
def Cert (p : ℕ) (D : List Vec) (x b r : Vec) (bad : ℕ) : Prop :=
  ∃ T m, covered p D x b r T ||| m = Strips.low (width D * 90) ∧ m ||| bad = bad

/-- The six condition used in the triple faces argument. -/
def Six (p : ℕ) (D : List Vec) (x : Vec) (bad : ℕ) : Prop :=
  Cert p D x (1,0,0) (0,1,1) bad ∧ Cert p D x (-1,0,0) (0,1,1) bad ∧
  Cert p D x (0,1,0) (1,0,1) bad ∧ Cert p D x (0,-1,0) (1,0,1) bad ∧
  Cert p D x (0,0,1) (1,1,0) bad ∧ Cert p D x (0,0,-1) (1,1,0) bad

lemma certified {p i j k bad : ℕ} {D : List Vec} {x z : Vec}
    (cop : IsCoprime 15 (p : ℤ)) (hi : i < 6) (hj : j < 15) (hk : k < width D)
    (h₁ : Hit 3 dirs3 z i) (h₂ : Hit 5 dirs5 z j) (h₃ : Hit p D z k)
    (h : Six p D x bad) (hb : bad.testBit (idx D i j k) = false) :
    Faces 8 (15 * (p : ℤ)) x z := by
  have hlt : idx D i j k < width D * 90 := by
    have a := Nat.mul_le_mul_left (width D * 15) (show i ≤ 5 by omega)
    have b := Nat.mul_le_mul_left (width D) (show j ≤ 14 by omega)
    unfold idx
    omega
  have use_cert (b r : Vec) (hc : Cert p D x b r bad) : Tiling 8 (15 * (p : ℤ)) x z r b := by
    obtain ⟨T,m,he,hm⟩ := hc
    have ee := congrArg (fun n : ℕ => n.testBit (idx D i j k)) he
    have em := congrArg (fun n : ℕ => n.testBit (idx D i j k)) hm
    simp only [Nat.testBit_or,hb,Bool.or_false] at em
    simp only [Nat.testBit_or,em,Bool.or_false,Strips.low,Nat.one_shiftLeft,
      Nat.testBit_two_pow_sub_one,decide_eq_true hlt] at ee
    exact tiling cop hj hk h₁ h₂ h₃ ee
  obtain ⟨a,b,c,d,e,f⟩ := h
  rintro _ _ (⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩)
  · exact use_cert _ _ a
  · exact use_cert _ _ b
  · exact use_cert _ _ c
  · exact use_cert _ _ d
  · exact use_cert _ _ e
  · exact use_cert _ _ f

/-- The tag data for the triple faces construction. -/
def tag (p : ℤ) (l : List Vec) : Bundle := (l.map (fun d => (p, d))).reverse

lemma tagged_index {p : ℤ} {D : List Vec} {l : Bundle}
    (h : l ∈ List.sublistsLen 2 (D.map (fun d => (p, d)))) :
    ∃ j < width D, ∃ t, (List.sublistsLen 2 D)[j]? = some t ∧ tag p t = l.reverse := by
  obtain ⟨h,hl⟩ := List.mem_sublistsLen.mp h
  obtain ⟨t,ht,rfl⟩ := List.sublist_map_iff.mp h
  rw [List.length_map] at hl
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp (List.mem_sublistsLen.mpr ⟨ht,hl⟩)
  exact ⟨i,by simpa only [List.length_sublistsLen,width] using hi,t,
    by rw [List.getElem?_eq_getElem hi,ei],rfl⟩

/-- The at pair data for the triple faces construction. -/
def AtPair (p : ℕ) (D : List Vec) (L : Bundle) (b g : Vec) (i j k : ℕ) :=
  (List.sublistsLen 2 dirs3)[i]? = some [b, g] ∧
  ∃ t u, (List.sublistsLen 2 dirs5)[j]? = some t ∧ (List.sublistsLen 2 D)[k]? = some u ∧
    L = tag 5 t ++ tag p u

/-- The congruence and ordering hypotheses for a four-prime family. -/
def Shape (F : Family) (p : ℕ) (D : List Vec) :=
  F.b.p = 3 ∧ F.b.dirs = dirs3 ∧ modulus F = 15 * (p : ℤ) ∧
  ∃ s t : ℕ, F.b.other = [(5,s,2,dirs5),(p,t,2,D)]

theorem locate {F : Family} {p : ℕ} {D : List Vec} {L : Bundle} {b g : Vec}
    (hs : Shape F p D) (hl : L ∈ bundles F.b.other)
    (hb : [b, g] ∈ List.sublistsLen 2 F.b.dirs) :
    ∃ i < 6, ∃ j < 15, ∃ k < width D, AtPair p D L b g i j k := by
  obtain ⟨_,e,_,s,t,ho⟩ := hs
  rw [e] at hb
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp hb
  rw [ho,bundles,List.mem_flatMap] at hl
  obtain ⟨a,ha,hl⟩ := hl
  obtain ⟨a',ha',rfl⟩ := List.mem_map.mp hl
  rw [bundles,List.mem_flatMap] at ha'
  obtain ⟨c,hc,hc'⟩ := ha'
  simp only [bundles,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
    List.append_nil] at hc'
  obtain ⟨j,hj,u,hu,eu⟩ := tagged_index (p:=5) (D:=dirs5) ha
  obtain ⟨k,hk,v,hv,ev⟩ := tagged_index (p:=p) (D:=D) hc
  exact ⟨i,hi,j,hj,k,hk,by rw [List.getElem?_eq_getElem hi,ei],u,v,hu,hv,by rw [eu,ev,hc']⟩

theorem eliminate {F : Family} {p i j k bad : ℕ} {D : List Vec} {L : Bundle} {x b g : Vec}
    (hs : Shape F p D) (cop : IsCoprime 15 (p : ℤ)) (h : Six p D x bad)
    (hi : i < 6) (hj : j < 15) (hk : k < width D) (ha : AtPair p D L b g i j k)
    (hb : bad.testBit (idx D i j k) = false) : AllReject F ⟨x,L,b,g⟩ := by
  intro z _ hz
  obtain ⟨hi',t,u,hj',hk',rfl⟩ := ha
  obtain ⟨hl,hb',hg'⟩ := hz
  simp only [hs.1,Nat.cast_ofNat] at hb' hg'
  change Perp (tag 5 t ++ tag p u) z at hl
  have ht (q : ℤ) (a : List Vec) (hd : tag q a ⊆ tag 5 t ++ tag p u) :
      ∀ d ∈ a, q ∣ dot d z := by
    intro d hmem
    exact hl (q,d) (hd (List.mem_reverse.mpr (List.mem_map.mpr ⟨d,hmem,rfl⟩)))
  apply Rejected.direct
  rw [hs.2.2.1]
  apply certified cop hi hj hk _ _ _ h hb
  · exact ⟨_,hi',by simp [hb',hg']⟩
  · exact ⟨_,hj',ht _ _ (fun _ he => List.mem_append_left _ he)⟩
  · exact ⟨_,hk',ht _ _ (fun _ he => List.mem_append_right _ he)⟩

end Sun273568.Triples
