/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Normalize
public import LeanPool.SunFourSquareCubic.A273568Strips

/-! # Grid Lift -/

@[expose] public section

namespace Sun273568.Grid
open Geo Strips


/-- At modulus q, -|z|² is a square, nonzero if s is true. -/
def Square (z : Vec) (q : ℕ) (s : Bool) : Prop :=
  ∃ j : ℕ, j < q ∧ (s = true → j ≠ 0) ∧
    dot z z + (j : ℤ) ^ 2 ≡ 0 [ZMOD (q : ℤ)]

/-- The local condition used in the grid lift argument. -/
def Local (z : Vec) (p : ℕ) (s : Bool) : Prop :=
  cut (15 * p) z = z ∧ dot z z ≡ 0 [ZMOD 3] ∧ Square z 5 s ∧ Square z p true

/-- The works condition used in the grid lift argument. -/
def Works (C H : ℤ) (x z b r : Vec) (M : Mat) : Prop :=
  let f := right (-1,-2,4) M
  let g := right (1,-4,-2) M
  let j := right (4,1,1) M
  let u := right (2,-1,1) M
  orth M H = true ∧ H ∣ dot M.1 z ∧ H ∣ dot M.2.1 z ∧ H ∣ dot M.2.2 z ∧
    (dot f x + H) % 11 = 0 ∧ (dot g x + H) % 11 = 0 ∧
    (0 ≤ lower f b r ∨ 0 ≤ lower g b r) ∧
    0 ≤ lower j b r ∧ 0 ≤ lower u b r ∧
    16 * H ^ 2 * upper b r ≤ (C * lower u b r) ^ 2

/-- A box can be certified directly or by its four closed subboxes.
    All matrix numerators are rescaled to the common denominator 15p. -/
inductive Tiling (C H : ℤ) (x z r : Vec) : Vec → Prop
  | done {b M} (ok : Works C H x z b r M) : Tiling C H x z r b
  | split {b} (a : Tiling C H x z r (child b r 1 1 1))
      (c : Tiling C H x z r (child b r 1 (-1) (-1)))
      (d : Tiling C H x z r (child b r (-1) 1 (-1)))
      (e : Tiling C H x z r (child b r (-1) (-1) 1)) : Tiling C H x z r b

/-- The found condition used in the grid lift argument. -/
def Found (C H : ℤ) (x z v : Vec) : Prop :=
  ∃ (M : Mat) (b r : Vec) (k l : ℤ), 0 < k ∧ 0 < l ∧ InBox k l v b r ∧ Works C H x z b r M

theorem descend {C H : ℤ} {x z v b r : Vec} (hc : Tiling C H x z r b)
    (k l : ℤ) (hk : 0 < k) (hl : 0 < l) (hb : InBox k l v b r)
    (hr : r.1 = 0 ∨ r.2.1 = 0 ∨ r.2.2 = 0) : Found C H x z v := by
  induction hc generalizing k with
  | done h => exact ⟨_,_,_,k,l,hk,hl,hb,h⟩
  | @split b _ _ _ _ ia ib ic id =>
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
    · exact ia _ h2 h
    · exact ib _ h2 h
    · exact ic _ h2 h
    · exact id _ h2 h

/-- The faces condition used in the grid lift argument. -/
def Faces (C H : ℤ) (x z : Vec) : Prop :=
  ∀ b r : Vec, ((b = (1,0,0) ∨ b = (-1,0,0)) ∧ r = (0,1,1)) ∨
    ((b = (0,1,0) ∨ b = (0,-1,0)) ∧ r = (1,0,1)) ∨
    ((b = (0,0,1) ∨ b = (0,0,-1)) ∧ r = (1,1,0)) → Tiling C H x z r b

theorem surface {C H : ℤ} {x z v : Vec} (hv : 0 < dot v v)
    (hf : Faces C H x z) : Found C H x z v := by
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
  · have ht := hf (1,0,0) (0,1,1) (by decide)
    refine descend ht 1 l (by decide) h ?_ (by decide)
    simp only [InBox,inside,one_mul,mul_zero,mul_one,abs_le] at *
    omega
  · have ht := hf (-1,0,0) (0,1,1) (by decide)
    refine descend ht 1 l (by decide) h ?_ (by decide)
    simp only [InBox,inside,one_mul,mul_zero,mul_one,mul_neg,abs_le] at *
    omega
  · have ht := hf (0,1,0) (1,0,1) (by decide)
    refine descend ht 1 l (by decide) h ?_ (by decide)
    simp only [InBox,inside,one_mul,mul_zero,mul_one,abs_le] at *
    omega
  · have ht := hf (0,-1,0) (1,0,1) (by decide)
    refine descend ht 1 l (by decide) h ?_ (by decide)
    simp only [InBox,inside,one_mul,mul_zero,mul_one,mul_neg,abs_le] at *
    omega
  · have ht := hf (0,0,1) (1,1,0) (by decide)
    refine descend ht 1 l (by decide) h ?_ (by decide)
    simp only [InBox,inside,one_mul,mul_zero,mul_one,abs_le] at *
    omega
  · have ht := hf (0,0,-1) (1,1,0) (by decide)
    refine descend ht 1 l (by decide) h ?_ (by decide)
    simp only [InBox,inside,one_mul,mul_zero,mul_one,mul_neg,abs_le] at *
    omega


lemma cancel {x v : Vec} {t H : ℤ} (hx : Aligned x v t) (hcop : IsCoprime 11 H)
    (f : Vec) (hf : (dot f x + H) % 11 = 0) (z : ℤ) (hz : dot f v = H * z) : 11 ∣ t + z := by
  have h : dot f x ≡ -H [ZMOD 11] := by unfold Int.ModEq; omega
  have q := (hx f).trans ((Int.ModEq.refl t).mul h)
  rw [hz] at q
  apply hcop.dvd_of_dvd_mul_left
  rw [show H * (t + z) = -(t * (-H) - H * z) by ring]
  exact dvd_neg.mpr (q.dvd)

theorem lift {C H : ℤ} {x v : Vec} {m N : ℕ} (hv : dot v v = (N : ℤ))
    (h4 : N % 4 = 0) (hc : 0 < C) (hh : 0 < H) (hcop : IsCoprime 11 H)
    (ht : (C * (2 * (m : ℤ) ^ 3)) ^ 2 ≤ (N : ℤ)) (hx : Aligned x v (2 * (m : ℤ) ^ 3))
    (h : Found C H x (cut H v) v) : Fits N m := by
  obtain ⟨M,b,r,k,l,hk,hl,hb,ho,h1,h2,h3,hf,hg,hw,hj,hu,he⟩ := h
  have liftrow (f : Vec) (hd : H ∣ dot f (cut H v)) : H ∣ dot f v :=
    Int.dvd_of_emod_eq_zero (Eq.trans (cut_right H f v).symm (Int.emod_eq_zero_of_dvd hd))
  obtain ⟨i,hi⟩ := liftrow _ h1
  obtain ⟨j,hj'⟩ := liftrow _ h2
  obtain ⟨z,hz⟩ := liftrow _ h3
  have hy : act M v = scale H (i,j,z) := by simp only [act,scale,hi,hj',hz]
  have hn := (RotationStep.norm (ne_of_gt hh) (orth_ok ho) hy).trans hv
  change i * i + j * j + z * z = (N : ℤ) at hn
  have hp := parity i j z (by omega)
  have d (f : Vec) : dot (right f M) v = H * dot f (i,j,z) := by
    rw [right_dot,hy,scale_dot]
  have df : dot (right (-1,-2,4) M) v = H * (-i - 2 * j + 4 * z) := by
    rw [d]; simp only [dot]; ring
  have dg : dot (right (1,-4,-2) M) v = H * (i - 4 * j - 2 * z) := by
    rw [d]; simp only [dot]; ring
  have dw := cancel hx hcop _ hf _ df
  have dx := cancel hx hcop _ hg _ dg
  refine fits_of_box m N i j z C k l H v b r (right (-1,-2,4) M) (right (1,-4,-2) M)
    (right (4,1,1) M) (right (2,-1,1) M) hk hl hh hb hv
    (by simpa only [sq] using hn) hp.1 hp.2 (by omega) (by omega) hc ht df dg ?_ ?_ hw hj hu he
  · rw [d]; simp only [dot]; ring
  · rw [d]; simp only [dot]; ring
end Sun273568.Grid
