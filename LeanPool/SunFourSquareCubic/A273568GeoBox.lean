/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Verified
public import LeanPool.SunFourSquareCubic.A273568GeoBits

/-! # Geo Box -/

@[expose] public section

namespace Sun273568.Geo

/-- The found condition used in the geo box argument. -/
def Found (x v : Vec) : Prop :=
  ∃ (a : Move) (b r : Vec) (k l : ℤ), 0 < k ∧ 0 < l ∧ InBox k l v b r ∧
    valid x b r a = true ∧ dot a.d (cut 9 v) % 9 = 0 ∧ dot a.e (cut 5 v) % 5 = 0

lemma halves {k l v b r : ℤ} (h : inside k l v b r) :
    (inside (2 * k) l v (2 * b + 1 * r) r ∨ inside (2 * k) l v (2 * b + (-1) * r) r) ∧
    (r = 0 → inside (2 * k) l v (2 * b + 1 * r) r ∧ inside (2 * k) l v (2 * b + (-1) * r) r) := by
  simp only [inside, abs_le] at *
  constructor
  · by_cases he : k * v ≤ l * b
    · right
      constructor <;> linarith
    · left
      constructor <;> linarith
  · rintro rfl
    simp only [mul_zero,add_zero] at *
    constructor <;> constructor <;> linarith

theorem descend (x v : Vec) (hw : wanted.testBit (idx v) = true) (T : Tree)
    (k l : ℤ) (b r : Vec) (hk : 0 < k) (hl : 0 < l) (hb : InBox k l v b r)
    (hr : r.1 = 0 ∨ r.2.1 = 0 ∨ r.2.2 = 0) (hc : ok x b r T = true) : Found x v := by
  induction T generalizing k b with
  | leaf L =>
    rw [ok,Bool.and_eq_true,beq_iff_eq] at hc
    obtain ⟨a,h⟩ := choose_move L x b r v hw hc.1 hc.2
    exact ⟨a,b,r,k,l,hk,hl,hb,h⟩
  | branch A B C D ia ib ic id =>
    simp only [ok,Bool.and_eq_true] at hc
    have ha := halves hb.1
    have hm := halves hb.2.1
    have hn := halves hb.2.2
    have h2 : 0 < 2 * k := by omega
    have p : InBox (2 * k) l v (child b r 1 1 1) r ∨
        InBox (2 * k) l v (child b r 1 (-1) (-1)) r ∨
        InBox (2 * k) l v (child b r (-1) 1 (-1)) r ∨
        InBox (2 * k) l v (child b r (-1) (-1) 1) r := by
      simp only [InBox,child]
      rcases hr with h|h|h
      · obtain ⟨a,a'⟩ := ha.2 h
        rcases hm.1 with m|m <;> rcases hn.1 with n|n
        · exact .inl ⟨a,m,n⟩
        · exact .inr <| .inr <| .inl ⟨a',m,n⟩
        · exact .inr <| .inr <| .inr ⟨a',m,n⟩
        · exact .inr <| .inl ⟨a,m,n⟩
      · obtain ⟨m,m'⟩ := hm.2 h
        rcases ha.1 with a|a <;> rcases hn.1 with n|n
        · exact .inl ⟨a,m,n⟩
        · exact .inr <| .inl ⟨a,m',n⟩
        · exact .inr <| .inr <| .inr ⟨a,m',n⟩
        · exact .inr <| .inr <| .inl ⟨a,m,n⟩
      · obtain ⟨n,n'⟩ := hn.2 h
        rcases ha.1 with a|a <;> rcases hm.1 with m|m
        · exact .inl ⟨a,m,n⟩
        · exact .inr <| .inl ⟨a,m,n'⟩
        · exact .inr <| .inr <| .inl ⟨a,m,n'⟩
        · exact .inr <| .inr <| .inr ⟨a,m,n⟩
    rcases p with h|h|h|h
    · exact ia _ _ h2 h hc.1.1.1
    · exact ib _ _ h2 h hc.1.1.2
    · exact ic _ _ h2 h hc.1.2
    · exact id _ _ h2 h hc.2

/-- The faces condition used in the geo box argument. -/
def Faces (x : Vec) : Prop :=
  ∀ b r : Vec, ((b = (1,0,0) ∨ b = (-1,0,0)) ∧ r = (0,1,1)) ∨
    ((b = (0,1,0) ∨ b = (0,-1,0)) ∧ r = (1,0,1)) ∨
    ((b = (0,0,1) ∨ b = (0,0,-1)) ∧ r = (1,1,0)) → ∃ T, ok x b r T = true

theorem surface (x v : Vec) (hw : wanted.testBit (idx v) = true) (hv : 0 < dot v v)
    (hf : Faces x) : Found x v := by
  let l := max |v.1| (max |v.2.1| |v.2.2|)
  have h : 0 < l := by
    by_contra! h
    simp only [l,max_le_iff,abs_nonpos_iff] at h
    simp [dot,h.1,h.2.1,h.2.2] at hv
  have hv1 : |v.1| ≤ l := le_max_left _ _
  have hv2 : |v.2.1| ≤ l := le_trans (le_max_left _ _) (le_max_right _ _)
  have hv3 : |v.2.2| ≤ l := le_trans (le_max_right _ _) (le_max_right _ _)
  have hface : l = v.1 ∨ l = -v.1 ∨ l = v.2.1 ∨ l = -v.2.1 ∨ l = v.2.2 ∨ l = -v.2.2 := by
    simp only [l,abs_eq_max_neg]
    omega
  rcases hface with he|he|he|he|he|he
  · obtain ⟨t,ht⟩ := hf (1,0,0) (0,1,1) (by decide)
    refine descend x v hw t 1 l _ _ (by decide) h ?_ (by decide) ht
    simp only [InBox,inside,one_mul,mul_zero,mul_one,abs_le] at *
    omega
  · obtain ⟨t,ht⟩ := hf (-1,0,0) (0,1,1) (by decide)
    refine descend x v hw t 1 l _ _ (by decide) h ?_ (by decide) ht
    simp only [InBox,inside,one_mul,mul_zero,mul_one,mul_neg,abs_le] at *
    omega
  · obtain ⟨t,ht⟩ := hf (0,1,0) (1,0,1) (by decide)
    refine descend x v hw t 1 l _ _ (by decide) h ?_ (by decide) ht
    simp only [InBox,inside,one_mul,mul_zero,mul_one,abs_le] at *
    omega
  · obtain ⟨t,ht⟩ := hf (0,-1,0) (1,0,1) (by decide)
    refine descend x v hw t 1 l _ _ (by decide) h ?_ (by decide) ht
    simp only [InBox,inside,one_mul,mul_zero,mul_one,mul_neg,abs_le] at *
    omega
  · obtain ⟨t,ht⟩ := hf (0,0,1) (1,1,0) (by decide)
    refine descend x v hw t 1 l _ _ (by decide) h ?_ (by decide) ht
    simp only [InBox,inside,one_mul,mul_zero,mul_one,abs_le] at *
    omega
  · obtain ⟨t,ht⟩ := hf (0,0,-1) (1,1,0) (by decide)
    refine descend x v hw t 1 l _ _ (by decide) h ?_ (by decide) ht
    simp only [InBox,inside,one_mul,mul_zero,mul_one,mul_neg,abs_le] at *
    omega

end Sun273568.Geo
