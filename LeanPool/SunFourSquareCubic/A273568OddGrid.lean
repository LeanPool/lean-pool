/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Grid

/-! # Odd Grid -/

@[expose] public section

namespace Sun273568.OddGrid
open Geo Mark Walk


/-- The works condition used in the odd grid argument. -/
def Works (C H : ℤ) (x z b r : Vec) (M : Mat) : Prop :=
  let f := right (-1,-2,4) M
  let g := right (1,-4,-2) M
  let j := right (4,1,1) M
  let u := right (2,-1,1) M
  orth M H = true ∧ cut 2 (act M (0, 1, 1)) = cut 2 (scale H (0, 1, 1)) ∧ H ∣ dot M.1 z ∧ H ∣ dot
    M.2.1 z ∧ H ∣ dot M.2.2 z ∧
    (dot f x + H) % 11 = 0 ∧ (dot g x + H) % 11 = 0 ∧
    (0 ≤ lower f b r ∨ 0 ≤ lower g b r) ∧
    0 ≤ lower j b r ∧ 0 ≤ lower u b r ∧
    16 * H ^ 2 * upper b r ≤ (C * lower u b r) ^ 2

/-- Each certified matrix also preserves the odd parity pattern. -/
inductive Tiling (C H : ℤ) (x z r : Vec) : Vec → Prop
  | done {b M} (ok : Works C H x z b r M) : Tiling C H x z r b
  | split {b} (a : Tiling C H x z r (child b r 1 1 1))
      (c : Tiling C H x z r (child b r 1 (-1) (-1)))
      (d : Tiling C H x z r (child b r (-1) 1 (-1)))
      (e : Tiling C H x z r (child b r (-1) (-1) 1)) : Tiling C H x z r b

/-- The found condition used in the odd grid argument. -/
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

/-- The faces condition used in the odd grid argument. -/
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


theorem lift {C H : ℤ} {x v : Vec} {m N : ℕ} (hv : dot v v = (N : ℤ))
    (hpar : Represents 2 1 (0, 1, 1) v) (hc2 : IsCoprime 2 H) (hc : 0 < C) (hh : 0 < H) (hcop :
      IsCoprime 11 H)
    (ht : (C * (2 * (m : ℤ) ^ 3)) ^ 2 ≤ (N : ℤ)) (hx : Aligned x v (2 * (m : ℤ) ^ 3))
    (h : Found C H x (cut H v) v) : Fits N m := by
  obtain ⟨M,b,r,k,l,hk,hl,hb,ho,hm,h1,h2,h3,hf,hg,hw,hj,hu,he⟩ := h
  have liftrow (f : Vec) (hd : H ∣ dot f (cut H v)) : H ∣ dot f v :=
    Int.dvd_of_emod_eq_zero (Eq.trans (cut_right H f v).symm (Int.emod_eq_zero_of_dvd hd))
  obtain ⟨i,hi⟩ := liftrow _ h1
  obtain ⟨j,hj'⟩ := liftrow _ h2
  obtain ⟨z,hz⟩ := liftrow _ h3
  have hy : act M v = scale H (i,j,z) := by simp only [act,scale,hi,hj',hz]
  have hn := (RotationStep.norm (ne_of_gt hh) (orth_ok ho) hy).trans hv
  change i * i + j * j + z * z = (N : ℤ) at hn
  have hwpar := Mark.shift hc2 hm hpar hy
  have a := hwpar (1,0,0)
  have d0 := hwpar (0,1,1)
  simp only [dot,Int.ModEq,one_mul,zero_mul,add_zero,zero_add] at a d0
  have hp : 2 ∣ i ∧ 2 ∣ j + z := by omega
  have d (f : Vec) : dot (right f M) v = H * dot f (i,j,z) := by
    rw [right_dot,hy,scale_dot]
  have df : dot (right (-1,-2,4) M) v = H * (-i - 2 * j + 4 * z) := by
    rw [d]; simp only [dot]; ring
  have dg : dot (right (1,-4,-2) M) v = H * (i - 4 * j - 2 * z) := by
    rw [d]; simp only [dot]; ring
  have dw := Grid.cancel hx hcop _ hf _ df
  have dx := Grid.cancel hx hcop _ hg _ dg
  refine fits_of_box m N i j z C k l H v b r (right (-1,-2,4) M) (right (1,-4,-2) M)
    (right (4,1,1) M) (right (2,-1,1) M) hk hl hh hb hv
    (by simpa only [sq] using hn) hp.1 hp.2 (by omega) (by omega) hc ht df dg ?_ ?_ hw hj hu he
  · rw [d]; simp only [dot]; ring
  · rw [d]; simp only [dot]; ring

/-- All residues that can occur, including imprimitive vectors. -/
def Admitted (F : Family) (H : ℤ) (z : Vec) : Prop :=
  cut H z = z ∧ Grid.Square z F.b.p true ∧
    ∀ a ∈ F.b.other, Grid.Square z a.1 (a.2.2.1 == 2)

/-- The denom condition used in the odd grid argument. -/
def Denom (F : Family) (H : ℤ) : Prop :=
  0 < H ∧ IsCoprime 2 H ∧ IsCoprime 11 H ∧ (F.b.p : ℤ) ∣ H ∧
    ∀ a ∈ F.b.other, (a.1 : ℤ) ∣ H

/-- A move uses an integral lift and is normalized by a signed permutation.
    Both congruences in the last premise matter when q divides H. -/
inductive Rejected (F : Family) (H : ℤ) : Vec → Vec → Prop
  | direct {x z : Vec} (faces : Faces 8 H x z) : Rejected F H x z
  | move {x z y : Vec} {q : ℤ} {M : Mat}
      (hq : 0 < q) (div : q ∣ H) (orthogonal : orth M q = true)
      (integral : q ∣ dot M.1 z ∧ q ∣ dot M.2.1 z ∧ q ∣ dot M.2.2 z)
      (normal : cut 11 (act M x) = cut 11 (scale q y))
      (parity : cut 2 (act M (0,1,1)) = cut 2 (scale q (0,1,1)))
      (next : ∀ w, Admitted F H w →
        cut H (scale q w) = cut H (act M z) →
        cut H (right w M) = cut H (scale q z) → Rejected F H y w) :
      Rejected F H x z

lemma square {p N : ℕ} {s : Bool} {v : Vec} {H : ℤ}
    (hp : Nat.Prime p) (hd : (p : ℤ) ∣ H)
    (hr : Field.Available p N s) (hv : dot v v = (N : ℤ)) :
    Grid.Square (cut H v) p s := by
  obtain ⟨a,ha,hn⟩ := hr
  obtain ⟨j,hj,ej⟩ := Int.existsUnique_equiv_nat a (show (0 : ℤ)<p by exact_mod_cast hp.pos)
  have h := ((cut_dot H v v).of_dvd hd).add (ej.pow 2)
  rw [hv] at h
  refine ⟨j,by omega,?_,h.trans (Int.modEq_zero_iff_dvd.mpr ha)⟩
  rintro hs rfl
  exact hn hs (Int.modEq_zero_iff_dvd.mp (by simpa using ej.symm))

lemma cut_admitted {F : Family} {H : ℤ} {N : ℕ} {v : Vec}
    (dh : Denom F H) (r : Field.Ready N F) (hv : dot v v = (N : ℤ)) :
    Admitted F H (cut H v) :=
  ⟨by simp [cut],square r.1.1 dh.2.2.2.1 r.1.2.2.2 hv,
    fun a ha => square (r.2 a ha).1 (dh.2.2.2.2 a ha) (r.2 a ha).2.2.2 hv⟩

lemma scaled (H q : ℤ) (w : Vec) :
    cut H (scale q (cut H w)) = cut H (scale q w) := by
  have a (u : ℤ) : q * (u % H) ≡ q * u [ZMOD H] :=
    (Int.ModEq.refl q).mul (show u % H ≡ u [ZMOD H] from Int.emod_emod _ _)
  exact Prod.ext (a _) (Prod.ext (a _) (a _))

lemma acted (H : ℤ) (M : Mat) (v : Vec) :
    cut H (act M (cut H v)) = cut H (act M v) := by
  exact Prod.ext (cut_right H M.1 v) (Prod.ext (cut_right H M.2.1 v) (cut_right H M.2.2 v))

lemma rcut (H : ℤ) (M : Mat) (w : Vec) :
    cut H (right (cut H w) M) = cut H (right w M) := by
  let T : Mat := ((M.1.1,M.2.1.1,M.2.2.1),(M.1.2.1,M.2.1.2.1,M.2.2.2.1),
     (M.1.2.2,M.2.1.2.2,M.2.2.2.2))
  have conv (a : Vec) : right a M = act T a := by
    simp only [T,right,add,scale,act,dot,Prod.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> ring
  rw [conv,conv,acted]

theorem sound {F : Family} {H : ℤ} {m N : ℕ} {x z : Vec}
    (dh : Denom F H) (r : Field.Ready N F) (hn : 0 < N)
    (ht : (8 * (2 * (m : ℤ) ^ 3)) ^ 2 ≤ (N : ℤ)) (bad : Rejected F H x z) :
    ∀ v : Vec, dot v v = (N : ℤ) → Represents 2 1 (0,1,1) v →
      Represents 11 (2 * (m : ℤ) ^ 3) x v → cut H v = z → Fits N m := by
  induction bad with
  | direct faces =>
    intro v hv hp hx he
    subst_vars
    exact OddGrid.lift hv hp dh.2.1 (by decide) dh.1 dh.2.2.1 ht hx
      (surface (by omega) faces)
  | @move x z y q M hq hd ho hm hx hp _ ih =>
    intro v hv hpar hal he
    subst z
    have row' (f : Vec) (hf : q ∣ dot f (cut H v)) : q ∣ dot f v :=
      ((cut_right H f v).of_dvd hd).dvd_iff.mp hf
    obtain ⟨i,hi⟩ := row' _ hm.1
    obtain ⟨j,hj⟩ := row' _ hm.2.1
    obtain ⟨k,hk⟩ := row' _ hm.2.2
    let w : Vec := (i,j,k)
    have hw : act M v = scale q w := by simp only [act,w,scale,hi,hj,hk]
    have hlen := (RotationStep.norm (ne_of_gt hq) (orth_ok ho) hw).trans hv
    have hrev := RotationStep.reverse (ne_of_gt hq) (orth_ok ho) hw
    have hc2 := dh.2.1.of_isCoprime_of_dvd_right hd
    have hc11 := dh.2.2.1.of_isCoprime_of_dvd_right hd
    exact ih (cut H w) (cut_admitted dh r hlen) (by rw [scaled,acted,hw])
      (by rw [rcut,scaled,hrev]) w hlen (Mark.shift hc2 hp hpar hw)
      (Mark.shift hc11 hx hal hw) rfl
end Sun273568.OddGrid
