/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Flip
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.SplitIfs

/-! # Theorem 2.8 for all complexes, and flips in a part of `S`

The last definition, `KStatement`, is Theorem 2.8. The rest of the file prepares its
use for a part `B` of `S`, as in Lemma 4.1. The main lemma is `Kf.lift`: if the theorem
holds for the part `B`, perhaps with more demands, then after some allowed flips of `S` between
triangles of `B` there is a set of guards for `B`, and every triangle of `B` is hit or supported in
`S`.

**Tools.**
* `Same B S T`: the functions of `S` and `T` agree on `B`. After flips in one part, the other parts
  are the same in this sense.
* `Twin P Q`: the same darts in use, and the same functions on them. Everything that is defined here
  passes from `P` to `Q`.
* `Fed.lift`: hit or supported in a part implies hit or supported in `S`.
* `Reach.A`, `Reach.piece`, .. and `Reach.frozen`: what allowed flips keep.
* `Reach.lift`, `Reach.join`: allowed flips of a part are allowed flips of `S`, also after flips
  elsewhere.
* `exactify`: it is enough to prove the theorem for regions in which different vertices have
  different names. -/

@[expose] public section

noncomputable section

namespace VertexGuards

/-! ## The same rule for other names -/

/-- the rule `r` for the names `U`, which `q` translates into the names `V` -/
def Rule.comap {U V : Type} (r : Rule V) (q : U → V) : Rule U where
  cut := fun x y z w => r.cut (q x) (q y) (q z) (q w)
  sw := fun x y z w => r.sw (q x) (q y) (q z) (q w)
  good := fun x y z w => r.good (q x) (q y) (q z) (q w)

namespace Reg

/-! ## The same functions on `B` -/
section Plain
variable {D V : Type} {S T R : Reg D V} {B C : Finset D} {x : D}

/-- on `B` the region `T` has the functions of `S`. Nothing is said about `S.A` and `T.A` -/
structure Same (B : Finset D) (S T : Reg D V) : Prop where
  nx : ∀ x ∈ B, T.nx x = S.nx x
  lk : ∀ x ∈ B, T.lk x = S.lk x
  org : ∀ x ∈ B, T.org x = S.org x
  ang : ∀ x ∈ B, T.ang x = S.ang x
  dm : ∀ x ∈ B, T.dm x = S.dm x
  am : ∀ x ∈ B, T.am x = S.am x

theorem Same.refl (B : Finset D) (S : Reg D V) : Same B S S where
  nx := fun _ _ => rfl
  lk := fun _ _ => rfl
  org := fun _ _ => rfl
  ang := fun _ _ => rfl
  dm := fun _ _ => rfl
  am := fun _ _ => rfl

theorem Same.symm (h : Same B S T) : Same B T S where
  nx := fun x hx => (h.nx x hx).symm
  lk := fun x hx => (h.lk x hx).symm
  org := fun x hx => (h.org x hx).symm
  ang := fun x hx => (h.ang x hx).symm
  dm := fun x hx => (h.dm x hx).symm
  am := fun x hx => (h.am x hx).symm

theorem Same.trans (h : Same B S T) (k : Same B T R) : Same B S R where
  nx := fun x hx => (k.nx x hx).trans (h.nx x hx)
  lk := fun x hx => (k.lk x hx).trans (h.lk x hx)
  org := fun x hx => (k.org x hx).trans (h.org x hx)
  ang := fun x hx => (k.ang x hx).trans (h.ang x hx)
  dm := fun x hx => (k.dm x hx).trans (h.dm x hx)
  am := fun x hx => (k.am x hx).trans (h.am x hx)

theorem Same.mono (h : Same B S T) (hC : C ⊆ B) : Same C S T where
  nx := fun x hx => h.nx x (hC hx)
  lk := fun x hx => h.lk x (hC hx)
  org := fun x hx => h.org x (hC hx)
  ang := fun x hx => h.ang x (hC hx)
  dm := fun x hx => h.dm x (hC hx)
  am := fun x hx => h.am x (hC hx)

/-- the side before is the same, if `B` is closed under `nx` -/
theorem Same.pv (h : Same B S T) (t : ∀ x ∈ B, S.nx x ∈ B) (hx : x ∈ B) : T.pv x = S.pv x := by
  have h1 : T.nx x = S.nx x := h.nx x hx
  have h2 : T.nx (S.nx x) = S.nx (S.nx x) := h.nx (S.nx x) (t x hx)
  change T.nx (T.nx x) = S.nx (S.nx x)
  rw [h1, h2]

theorem Same.dst (h : Same B S T) (t : ∀ x ∈ B, S.nx x ∈ B) (hx : x ∈ B) : T.dst x = S.dst x := by
  have h1 : T.nx x = S.nx x := h.nx x hx
  have h2 : T.org (S.nx x) = S.org (S.nx x) := h.org (S.nx x) (t x hx)
  change T.org (T.nx x) = S.org (S.nx x)
  rw [h1, h2]

theorem Same.tset (h : Same B S T) (hB : S.TSet B) (e : T.A = S.A) : T.TSet B := by
  have h1 : B ⊆ T.A := by
    rw [e]
    exact hB.1
  have h2 : ∀ x ∈ B, T.nx x ∈ B := by
    intro x hx
    rw [h.nx x hx]
    exact hB.2 x hx
  exact ⟨h1, h2⟩

/-! ## Twins: the same darts in use, the same functions on them

The functions may differ on darts that are not in use. For example, after flips outside `B`,
`T.res B` is a twin of `S.res B` but not equal to it. -/

/-- the same darts in use, and the same functions on them -/
structure Twin (P Q : Reg D V) : Prop where
  A : Q.A = P.A
  same : Same P.A P Q
  nxA : ∀ x ∈ P.A, P.nx x ∈ P.A

variable {P Q : Reg D V}

/-- two regions that agree on `B` have twin parts -/
theorem Twin.of_same (h : Same B S T) (hB : S.TSet B) : Twin (S.res B) (T.res B) where
  A := rfl
  same := ⟨h.nx, h.lk, h.org, h.ang, h.dm, h.am⟩
  nxA := hB.2

theorem Twin.refl (t : ∀ x ∈ P.A, P.nx x ∈ P.A) : Twin P P := ⟨rfl, Same.refl P.A P, t⟩

/-- the same additional demands on both -/
theorem Twin.more (H : Twin P Q) (u v : D → ℕ) : Twin (P.more u v) (Q.more u v) := by
  have h1 : ∀ x ∈ P.A, Q.dm x + u x = P.dm x + u x := by
    intro x hx
    rw [H.same.dm x hx]
  have h2 : ∀ x ∈ P.A, Q.am x + v x = P.am x + v x := by
    intro x hx
    rw [H.same.am x hx]
  exact ⟨H.A, ⟨H.same.nx, H.same.lk, H.same.org, H.same.ang, h1, h2⟩, H.nxA⟩

theorem Twin.symm (H : Twin P Q) : Twin Q P := by
  have hm : Q.A ⊆ P.A := by
    intro x hx
    rw [H.A] at hx
    exact hx
  have hs : Same Q.A Q P := H.same.symm.mono hm
  have hn : ∀ x ∈ Q.A, Q.nx x ∈ Q.A := by
    intro x hx
    rw [H.same.nx x (hm hx), H.A]
    exact H.nxA x (hm hx)
  exact ⟨H.A.symm, hs, hn⟩

theorem Twin.trans (H : Twin P Q) (K : Twin Q R) : Twin P R := by
  have hm : P.A ⊆ Q.A := by
    intro x hx
    rw [H.A]
    exact hx
  have hs : Same P.A Q R := K.same.mono hm
  exact ⟨K.A.trans H.A, H.same.trans hs, H.nxA⟩

theorem Twin.tset (H : Twin P Q) : P.TSet P.A := ⟨Finset.Subset.refl P.A, H.nxA⟩

theorem Twin.link_imp (H : Twin P Q) (hl : P.Link x) : Q.Link x := by
  obtain ⟨h1, h2, h3⟩ := hl
  have e : Q.lk x = P.lk x := H.same.lk x h1
  have k1 : x ∈ Q.A := by
    rw [H.A]
    exact h1
  have k2 : Q.lk x ∈ Q.A := by
    rw [H.A, e]
    exact h2
  have k3 : Q.lk x ≠ x := by
    rw [e]
    exact h3
  exact ⟨k1, k2, k3⟩

theorem Twin.mk_imp (H : Twin P Q) (hm : P.Mk x) : Q.Mk x := by
  obtain ⟨hl, h1⟩ := hm
  have hx : x ∈ P.A := hl.1
  have ht : P.lk x ∈ P.A := hl.2.1
  have e1 : Q.lk x = P.lk x := H.same.lk x hx
  have e2 : Q.nx (P.lk x) = P.nx (P.lk x) := H.same.nx (P.lk x) ht
  have e3 : Q.ang x = P.ang x := H.same.ang x hx
  have e4 : Q.ang (P.nx (P.lk x)) = P.ang (P.nx (P.lk x)) :=
    H.same.ang (P.nx (P.lk x)) (H.nxA (P.lk x) ht)
  have h2 : 1 ≤ Q.ang x + Q.ang (Q.nx (Q.lk x)) := by
    rw [e1, e2, e3, e4]
    exact h1
  exact ⟨H.link_imp hl, h2⟩

theorem Twin.flp_imp (H : Twin P Q) (hf : P.Flp x) : Q.Flp x := by
  obtain ⟨hl, h1, h2⟩ := hf
  have e1 : Q.lk x = P.lk x := H.same.lk x hl.1
  have k1 : ¬ Q.Mk x := fun k => h1 (H.symm.mk_imp k)
  have k2 : ¬ Q.Mk (Q.lk x) := by
    rw [e1]
    exact fun k => h2 (H.symm.mk_imp k)
  exact ⟨H.link_imp hl, k1, k2⟩

end Plain

section Dec
variable {D V : Type} [DecidableEq D] {S T P Q : Reg D V} {r : Rule V} {B C : Finset D}
  {d s x : D} {G G' : Finset V} {u v : D → ℕ}

theorem Same.union (h : Same B S T) (k : Same C S T) : Same (B ∪ C) S T where
  nx := fun x hx => (Finset.mem_union.1 hx).elim (h.nx x) (k.nx x)
  lk := fun x hx => (Finset.mem_union.1 hx).elim (h.lk x) (k.lk x)
  org := fun x hx => (Finset.mem_union.1 hx).elim (h.org x) (k.org x)
  ang := fun x hx => (Finset.mem_union.1 hx).elim (h.ang x) (k.ang x)
  dm := fun x hx => (Finset.mem_union.1 hx).elim (h.dm x) (k.dm x)
  am := fun x hx => (Finset.mem_union.1 hx).elim (h.am x) (k.am x)

theorem Same.tri (h : Same B S T) (t : ∀ x ∈ B, S.nx x ∈ B) (hx : x ∈ B) : T.tri x = S.tri x := by
  have h1 : T.nx x = S.nx x := h.nx x hx
  have h2 : T.pv x = S.pv x := h.pv t hx
  change ({x, T.nx x, T.pv x} : Finset D) = {x, S.nx x, S.pv x}
  rw [h1, h2]

/-- a flip away from `C` changes nothing on `C` -/
theorem Same.flip (h : Same C S T) (ho : ∀ z ∈ C, z ∉ T.tri x ∧ z ∉ T.tri (T.lk x)) :
    Same C S (T.flip r x) where
  nx := fun z hz => (flip_out (r := r) (ho z hz).1 (ho z hz).2).1.trans (h.nx z hz)
  lk := h.lk
  org := fun z hz => (flip_out (r := r) (ho z hz).1 (ho z hz).2).2.1.trans (h.org z hz)
  ang := fun z hz => (flip_out (r := r) (ho z hz).1 (ho z hz).2).2.2.trans (h.ang z hz)
  dm := h.dm
  am := h.am

theorem Twin.tri (H : Twin P Q) (hx : x ∈ P.A) : Q.tri x = P.tri x := H.same.tri H.nxA hx

theorem Twin.leaf_imp (H : Twin P Q) (hl : P.Leaf x) : Q.Leaf x := by
  obtain ⟨hx, h1⟩ := hl
  have hx' : x ∈ Q.A := by
    rw [H.A]
    exact hx
  have e : (Q.tri x).filter (fun y => Q.Link y) = (P.tri x).filter (fun y => P.Link y) := by
    rw [H.tri hx]
    exact Finset.filter_congr fun y _ => ⟨fun k => H.symm.link_imp k, fun k => H.link_imp k⟩
  have h2 : ((Q.tri x).filter fun y => Q.Link y).card ≤ 1 := by
    rw [e]
    exact h1
  exact ⟨hx', h2⟩

theorem Twin.front_imp (H : Twin P Q) (hx : x ∈ P.A) (hf : P.Front x) : Q.Front x := by
  obtain ⟨y, hy, h1⟩ := hf
  have hyA : y ∈ P.A := H.tset.tri_sub hx hy
  have hy' : y ∈ Q.tri x := by
    rw [H.tri hx]
    exact hy
  have h2 : 0 < Q.dm y := by
    rw [H.same.dm y hyA]
    exact h1
  exact ⟨y, hy', h2⟩

theorem Twin.hit_imp (H : Twin P Q) (hx : x ∈ P.A) (hh : P.Hit G x) : Q.Hit G x := by
  obtain ⟨y, hy, h1⟩ := hh
  have hyA : y ∈ P.A := H.tset.tri_sub hx hy
  have hy' : y ∈ Q.tri x := by
    rw [H.tri hx]
    exact hy
  have h2 : Q.org y ∈ G := by
    rw [H.same.org y hyA]
    exact h1
  exact ⟨y, hy', h2⟩

theorem Twin.leans_imp (H : Twin P Q) (hx : x ∈ P.A) (hl : P.Leans G x) : Q.Leans G x := by
  rcases hl with ⟨y, hy, h1, h2⟩ | ⟨y, hy, h1, h2, h3, h4⟩
  · have hyA : y ∈ P.A := H.tset.tri_sub hx hy
    have hyt : P.lk y ∈ P.A := h1.1.2.1
    have hy' : y ∈ Q.tri x := by
      rw [H.tri hx]
      exact hy
    have k2 : Q.Hit G (Q.lk y) := by
      rw [H.same.lk y hyA]
      exact H.hit_imp hyt h2
    exact Or.inl ⟨y, hy', H.flp_imp h1, k2⟩
  · have hyA : y ∈ P.A := H.tset.tri_sub hx hy
    have hyt : P.lk y ∈ P.A := h1.1.2.1
    have hyr : P.rot y ∈ P.A := h2.1.1
    have hyp : P.pv y ∈ P.A := H.tset.pv_mem hyA
    have hy' : y ∈ Q.tri x := by
      rw [H.tri hx]
      exact hy
    have e1 : Q.pv y = P.pv y := H.same.pv H.nxA hyA
    have e2 : Q.lk (P.pv y) = P.lk (P.pv y) := H.same.lk (P.pv y) hyp
    have er : Q.rot y = P.rot y := by
      change Q.lk (Q.pv y) = P.lk (P.pv y)
      rw [e1, e2]
    have k2 : Q.Mk (Q.rot y) := by
      rw [er]
      exact H.mk_imp h2
    have k3 : Q.Hit G (Q.lk y) := by
      rw [H.same.lk y hyA]
      exact H.hit_imp hyt h3
    have k4 : Q.Hit G (Q.rot y) := by
      rw [er]
      exact H.hit_imp hyr h4
    exact Or.inr ⟨y, hy', H.mk_imp h1, k2, k3, k4⟩

theorem Twin.fed_imp (H : Twin P Q) (hx : x ∈ P.A) (hf : P.Fed G x) : Q.Fed G x := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have e1 : Q.dm x = P.dm x := H.same.dm x hx
  have e2 : Q.am x = P.am x := H.same.am x hx
  have e3 : Q.org x = P.org x := H.same.org x hx
  have e4 : Q.dst x = P.dst x := H.same.dst H.nxA hx
  have k1 : Q.Hit G x ∨ Q.Leans G x := by
    rcases h1 with h1 | h1
    · exact Or.inl (H.hit_imp hx h1)
    · exact Or.inr (H.leans_imp hx h1)
  have k2 : Q.Leaf x → Q.Hit G x := fun k => H.hit_imp hx (h2 (H.symm.leaf_imp k))
  have k3 : 0 < Q.dm x → Q.org x ∈ G ∨ Q.dst x ∈ G := by
    rw [e1, e3, e4]
    exact h3
  have k4 : 0 < Q.am x → Q.org x ∈ G := by
    rw [e2, e3]
    exact h4
  exact ⟨k1, k2, k3, k4⟩

theorem Twin.good_imp (H : Twin P Q) (hd : d ∈ P.A) (h : P.Good G d) : Q.Good G d := by
  refine ⟨H.hit_imp hd h.1, fun x hx => ?_⟩
  have hx' : x ∈ P.A := by
    rw [← H.A]
    exact hx
  exact H.fed_imp hx' (h.2 x hx')

theorem Twin.free_imp (H : Twin P Q) (hl : P.Link x) (hf : P.Free d x) : Q.Free d x := by
  have e1 : Q.lk x = P.lk x := H.same.lk x hl.1
  intro y hy
  rw [e1] at hy
  have hyA : y ∈ P.A := by
    rcases hy with e | e
    · rw [e]
      exact hl.1
    · rw [e]
      exact hl.2.1
  have hyA' : y ∈ Q.A := by
    rw [H.A]
    exact hyA
  obtain ⟨h1, h2, h3⟩ := hf y hy
  have k1 : d ∉ Q.tri y := by
    rw [H.tri hyA]
    exact h1
  exact ⟨k1, fun k => h2 (H.symm.front_imp hyA' k), fun k => h3 (H.symm.leaf_imp k)⟩

/-- twins stay twins when the same link is flipped: a flip reads only darts in use -/
theorem Twin.flip (H : Twin P Q) (hl : P.Link s) : Twin (P.flip r s) (Q.flip r s) := by
  -- the six darts are in use
  have sA : s ∈ P.A := hl.1
  have tA : P.lk s ∈ P.A := hl.2.1
  have aA : P.nx s ∈ P.A := H.nxA s sA
  have bA : P.pv s ∈ P.A := H.nxA (P.nx s) aA
  have cA : P.nx (P.lk s) ∈ P.A := H.nxA (P.lk s) tA
  have eA : P.pv (P.lk s) ∈ P.A := H.nxA (P.nx (P.lk s)) cA
  -- the darts
  have et : Q.lk s = P.lk s := H.same.lk s sA
  have ea : Q.nx s = P.nx s := H.same.nx s sA
  have eb : Q.pv s = P.pv s := H.same.pv H.nxA sA
  have ec : Q.nx (P.lk s) = P.nx (P.lk s) := H.same.nx (P.lk s) tA
  have ee : Q.pv (P.lk s) = P.pv (P.lk s) := H.same.pv H.nxA tA
  -- the vertices
  have os : Q.org s = P.org s := H.same.org s sA
  have oa : Q.org (P.nx s) = P.org (P.nx s) := H.same.org (P.nx s) aA
  have ob : Q.org (P.pv s) = P.org (P.pv s) := H.same.org (P.pv s) bA
  have oe : Q.org (P.pv (P.lk s)) = P.org (P.pv (P.lk s)) := H.same.org (P.pv (P.lk s)) eA
  -- the angles
  have gs : Q.ang s = P.ang s := H.same.ang s sA
  have gt : Q.ang (P.lk s) = P.ang (P.lk s) := H.same.ang (P.lk s) tA
  have ga : Q.ang (P.nx s) = P.ang (P.nx s) := H.same.ang (P.nx s) aA
  have gb : Q.ang (P.pv s) = P.ang (P.pv s) := H.same.ang (P.pv s) bA
  have gc : Q.ang (P.nx (P.lk s)) = P.ang (P.nx (P.lk s)) := H.same.ang (P.nx (P.lk s)) cA
  have ge : Q.ang (P.pv (P.lk s)) = P.ang (P.pv (P.lk s)) := H.same.ang (P.pv (P.lk s)) eA
  -- the answers of the rule
  have esw : Q.swb r s = P.swb r s := by
    change r.sw (Q.org s) (Q.org (Q.nx s)) (Q.org (Q.pv s)) (Q.org (Q.pv (Q.lk s)))
        (Q.ang s) (Q.ang (Q.nx s)) (Q.ang (Q.nx (Q.lk s))) (Q.ang (Q.lk s)) =
      r.sw (P.org s) (P.org (P.nx s)) (P.org (P.pv s)) (P.org (P.pv (P.lk s)))
        (P.ang s) (P.ang (P.nx s)) (P.ang (P.nx (P.lk s))) (P.ang (P.lk s))
    rw [et, ea, eb, ec, ee, os, oa, ob, oe, gs, ga, gc, gt]
  have egz : Q.gz r s = P.gz r s := by
    change r.cut (Q.org s) (Q.org (Q.nx s)) (Q.org (Q.pv s)) (Q.org (Q.pv (Q.lk s)))
        (Q.ang s) (Q.ang (Q.nx s)) (Q.ang (Q.nx (Q.lk s))) (Q.ang (Q.lk s)) =
      r.cut (P.org s) (P.org (P.nx s)) (P.org (P.pv s)) (P.org (P.pv (P.lk s)))
        (P.ang s) (P.ang (P.nx s)) (P.ang (P.nx (P.lk s))) (P.ang (P.lk s))
    rw [et, ea, eb, ec, ee, os, oa, ob, oe, gs, ga, gc, gt]
  have e1 : Q.s1 r s = P.s1 r s := by
    change (if Q.swb r s then Q.lk s else s) = if P.swb r s then P.lk s else s
    rw [esw, et]
  have e2 : Q.s2 r s = P.s2 r s := by
    change (if Q.swb r s then s else Q.lk s) = if P.swb r s then s else P.lk s
    rw [esw, et]
  -- the two new sides are in use
  have m1 : P.s1 r s ∈ P.A := by
    rcases P.s1_s2 r s with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e]
      exact sA
    · rw [e]
      exact tA
  have m2 : P.s2 r s ∈ P.A := by
    rcases P.s1_s2 r s with ⟨_, e⟩ | ⟨_, e⟩
    · rw [e]
      exact tA
    · rw [e]
      exact sA
  -- the three functions that change
  have fnx : ∀ x ∈ P.A, (Q.flip r s).nx x = (P.flip r s).nx x := by
    intro x hx
    rw [flip_nx_eq (S := Q), flip_nx_eq (S := P), e1, e2, et, ea, eb, ec, ee, H.same.nx x hx]
  have forg : ∀ x ∈ P.A, (Q.flip r s).org x = (P.flip r s).org x := by
    intro x hx
    rw [flip_org_eq (S := Q), flip_org_eq (S := P), e1, e2, et, eb, ee, ob, oe, H.same.org x hx]
  have fang : ∀ x ∈ P.A, (Q.flip r s).ang x = (P.flip r s).ang x := by
    intro x hx
    rw [flip_ang_eq (S := Q), flip_ang_eq (S := P), e1, e2, egz, et, ea, eb, ec, ee,
      gs, gt, ga, gb, gc, ge, H.same.ang x hx]
  have hnA : ∀ x ∈ P.A, (P.flip r s).nx x ∈ P.A := by
    intro x hx
    rw [flip_nx_eq (S := P)]
    split_ifs
    · exact m1
    · exact bA
    · exact cA
    · exact m2
    · exact eA
    · exact aA
    · exact H.nxA x hx
  exact ⟨H.A, ⟨fnx, H.same.lk, forg, fang, H.same.dm, H.same.am⟩, hnA⟩

/-- flips on a twin -/
theorem Twin.reach {P' : Reg D V} (H : Twin P Q) (h : Reach r d P P') :
    ∃ Q', Reach r d Q Q' ∧ Twin P' Q' := by
  induction h with
  | refl => exact ⟨Q, Reach.refl, H⟩
  | @step U x _ hf hx ih =>
    obtain ⟨X, h1, h2⟩ := ih
    have k1 : X.Flp x := h2.flp_imp hf
    have k2 : X.Free d x := h2.free_imp hf.1 hx
    exact ⟨X.flip r x, Reach.step h1 k1 k2, h2.flip hf.1⟩

/-- a triangle of a part stays hit or supported while flips are made elsewhere -/
theorem Fed.congr (h : Same B S T) (hB : S.TSet B) (hx : x ∈ B) (hf : (S.res B).Fed G x) :
    (T.res B).Fed G x :=
  (Twin.of_same h hB).fed_imp hx hf

/-! ## From a part to `S`

`B ⊆ S.A` is enough; for a `TSet` write `hB.1`. -/

omit [DecidableEq D] in
theorem Link.lift (hB : B ⊆ S.A) (hl : (S.res B).Link x) : S.Link x :=
  ((link_res hB).1 hl).2.1

omit [DecidableEq D] in
theorem Mk.lift (hB : B ⊆ S.A) (hm : (S.res B).Mk x) : S.Mk x := by
  classical
  obtain ⟨h1, h2⟩ := hm
  have h3 : 1 ≤ S.ang x + S.ang (S.nx (S.lk x)) := h2
  exact ⟨Link.lift hB h1, h3⟩

omit [DecidableEq D] in
theorem Flp.lift (h : S.Glued) (hB : B ⊆ S.A) (hf : (S.res B).Flp x) : S.Flp x := by
  classical
  obtain ⟨hl, h1, h2⟩ := hf
  have hl' : S.Link x := Link.lift hB hl
  have hxB : x ∈ B := hl.1
  have htB : S.lk x ∈ B := hl.2.1
  have e : S.lk (S.lk x) = x := h.lk2 x hl'.1
  have m : S.lk (S.lk x) ∈ B := by
    rw [e]
    exact hxB
  have k1 : ¬ S.Mk x := by
    intro k
    have k3 : (S.res B).Mk x := ⟨hl, k.2⟩
    exact h1 k3
  have k2 : ¬ S.Mk (S.lk x) := by
    intro k
    have l2 : (S.res B).Link (S.lk x) := (link_res hB).2 ⟨htB, k.1, m⟩
    have k3 : (S.res B).Mk (S.lk x) := ⟨l2, k.2⟩
    exact h2 k3
  exact ⟨hl', k1, k2⟩

omit [DecidableEq D] in
/-- a flippable link of `S` inside `B` is flippable in the part -/
theorem Flp.res (hB : B ⊆ S.A) (hx : x ∈ B) (hy : S.lk x ∈ B) (hf : S.Flp x) :
    (S.res B).Flp x := by
  classical
  obtain ⟨hl, h1, h2⟩ := hf
  have l1 : (S.res B).Link x := (link_res hB).2 ⟨hx, hl, hy⟩
  have k1 : ¬ (S.res B).Mk x := fun k => h1 (Mk.lift hB k)
  have k2 : ¬ (S.res B).Mk (S.lk x) := fun k => h2 (Mk.lift hB k)
  exact ⟨l1, k1, k2⟩

/-- a leaf of `S` that lies in the part is a leaf there -/
theorem Leaf.res (hB : B ⊆ S.A) (hx : x ∈ B) (hl : S.Leaf x) : (S.res B).Leaf x := by
  have h1 : ((S.tri x).filter fun y => (S.res B).Link y) ⊆ (S.tri x).filter fun y => S.Link y := by
    intro y hy
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_filter.2 ⟨h2, Link.lift hB h3⟩
  have h2 : ((S.tri x).filter fun y => (S.res B).Link y).card ≤ 1 :=
    (Finset.card_le_card h1).trans hl.2
  exact ⟨hx, h2⟩

theorem Leans.lift (h : S.Glued) (hB : B ⊆ S.A) (hl : (S.res B).Leans G x) : S.Leans G x := by
  rcases hl with ⟨y, hy, h1, h2⟩ | ⟨y, hy, h1, h2, h3, h4⟩
  · have k1 : S.Flp y := Flp.lift h hB h1
    have k2 : S.Hit G (S.lk y) := h2
    exact Or.inl ⟨y, hy, k1, k2⟩
  · have k1 : S.Mk y := Mk.lift hB h1
    have k2 : S.Mk (S.rot y) := Mk.lift hB h2
    have k3 : S.Hit G (S.lk y) := h3
    have k4 : S.Hit G (S.rot y) := h4
    exact Or.inr ⟨y, hy, k1, k2, k3, k4⟩

/-- **A triangle that is hit or supported in a part is hit or supported in `S`**
(Lemma 4.1(b)). A leaf of `S` is a leaf of the part, so it is hit. -/
theorem Fed.lift (h : S.Glued) (hB : B ⊆ S.A) (hx : x ∈ B) (hf : (S.res B).Fed G x) :
    S.Fed G x := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have k1 : S.Hit G x ∨ S.Leans G x := by
    rcases h1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Leans.lift h hB h1)
  have k2 : S.Leaf x → S.Hit G x := fun k => h2 (Leaf.res hB hx k)
  exact ⟨k1, k2, h3, h4⟩

/-- A flip that is allowed in the part, with more demands, is allowed in `S`. `e` gives the root of
the part; if the root `d` of `S` lies in the part, it is the triangle of `e` -/
theorem Free.lift {e : D} (h : S.Glued) (hB : S.TSet B) (hd : d ∈ B → e ∈ S.tri d)
    (hl : (S.res B).Link x) (hf : ((S.res B).more u v).Free e x) : S.Free d x := by
  intro y hy
  have hyB : y ∈ B := by
    rcases hy with e1 | e1
    · rw [e1]
      exact hl.1
    · rw [e1]
      exact hl.2.1
  obtain ⟨h1, h2, h3⟩ := hf y hy
  have h1' : e ∉ S.tri y := h1
  have k1 : d ∉ S.tri y := by
    intro k
    have a1 : d ∈ B := hB.tri_sub hyB k
    have a2 : e ∈ S.tri d := hd a1
    have a3 : S.tri d = S.tri y := h.tri_eq (hB.1 hyB) k
    rw [a3] at a2
    exact h1' a2
  have k2 : ¬ S.Front y := by
    intro k
    obtain ⟨z, hz, hz1⟩ := k
    have a1 : 0 < S.dm z + u z := by omega
    have a2 : ((S.res B).more u v).Front y := ⟨z, hz, a1⟩
    exact h2 a2
  have k3 : ¬ S.Leaf y := by
    intro k
    have a1 : (S.res B).Leaf y := Leaf.res hB.1 hyB k
    have a2 : ((S.res B).more u v).Leaf y := a1
    exact h3 a2
  exact ⟨k1, k2, k3⟩

/-! ## Fewer demands -/

theorem Fed.less (h : (S.more u v).Fed G x) : S.Fed G x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have k3 : 0 < S.dm x → S.org x ∈ G ∨ S.dst x ∈ G := by
    intro k
    have a1 : 0 < S.dm x + u x := by omega
    exact h3 a1
  have k4 : 0 < S.am x → S.org x ∈ G := by
    intro k
    have a1 : 0 < S.am x + v x := by omega
    exact h4 a1
  exact ⟨h1, h2, k3, k4⟩

theorem Good.less (h : (S.more u v).Good G d) : S.Good G d :=
  ⟨h.1, fun x hx => Fed.less (h.2 x hx)⟩

theorem Free.less (h : (S.more u v).Free d x) : S.Free d x := by
  intro y hy
  obtain ⟨h1, h2, h3⟩ := h y hy
  have k2 : ¬ S.Front y := by
    intro k
    obtain ⟨z, hz, hz1⟩ := k
    have a1 : 0 < S.dm z + u z := by omega
    have a2 : (S.more u v).Front y := ⟨z, hz, a1⟩
    exact h2 a2
  exact ⟨h1, k2, h3⟩

end Dec

/-! ## Other names for the vertices, more guards -/

/-- every vertex `a` gets the name `q a` -/
def push {D U V : Type} (S : Reg D U) (q : U → V) : Reg D V := S.ren fun x => q (S.org x)

section Push
variable {D U V : Type} [DecidableEq D] {S : Reg D U} {q : U → V} {G : Finset U} {G' : Finset V}
  {d x : D}

/-- a flip and then new names, or the other way around -/
theorem flip_push (S : Reg D U) (q : U → V) (r : Rule V) (s : D) :
    (S.push q).flip r s = (S.flip (r.comap q) s).push q := by
  -- the rule gets the same names, so it gives the same answers
  have a1 : (S.push q).s1 r s = S.s1 (r.comap q) s := rfl
  have a2 : (S.push q).s2 r s = S.s2 (r.comap q) s := rfl
  have a3 : (S.push q).gz r s = S.gz (r.comap q) s := rfl
  have b1 : ((S.push q).flip r s).nx = ((S.flip (r.comap q) s).push q).nx := rfl
  have b2 : ((S.push q).flip r s).ang = ((S.flip (r.comap q) s).push q).ang := rfl
  have e : ((S.push q).flip r s).org = ((S.flip (r.comap q) s).push q).org := by
    funext x
    change (if x = S.s1 (r.comap q) s then q (S.org (S.pv (S.lk s))) else
        if x = S.s2 (r.comap q) s then q (S.org (S.pv s)) else q (S.org x)) =
      q (if x = S.s1 (r.comap q) s then S.org (S.pv (S.lk s)) else
        if x = S.s2 (r.comap q) s then S.org (S.pv s) else S.org x)
    split_ifs <;> rfl
  exact Reg.ext rfl b1 rfl e b2 rfl rfl

theorem Hit.push (hG : ∀ a ∈ G, q a ∈ G') (h : S.Hit G x) : (S.push q).Hit G' x := by
  obtain ⟨y, hy, h1⟩ := h
  have h2 : (S.push q).org y ∈ G' := hG (S.org y) h1
  exact ⟨y, hy, h2⟩

theorem Leans.push (hG : ∀ a ∈ G, q a ∈ G') (h : S.Leans G x) : (S.push q).Leans G' x := by
  rcases h with ⟨y, hy, h1, h2⟩ | ⟨y, hy, h1, h2, h3, h4⟩
  · have k1 : (S.push q).Flp y := h1
    have k2 : (S.push q).Hit G' (S.lk y) := Hit.push hG h2
    exact Or.inl ⟨y, hy, k1, k2⟩
  · have k1 : (S.push q).Mk y := h1
    have k2 : (S.push q).Mk (S.rot y) := h2
    have k3 : (S.push q).Hit G' (S.lk y) := Hit.push hG h3
    have k4 : (S.push q).Hit G' (S.rot y) := Hit.push hG h4
    exact Or.inr ⟨y, hy, k1, k2, k3, k4⟩

theorem Fed.push (hG : ∀ a ∈ G, q a ∈ G') (h : S.Fed G x) : (S.push q).Fed G' x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have k1 : (S.push q).Hit G' x ∨ (S.push q).Leans G' x := by
    rcases h1 with h1 | h1
    · exact Or.inl (Hit.push hG h1)
    · exact Or.inr (Leans.push hG h1)
  have k2 : (S.push q).Leaf x → (S.push q).Hit G' x := by
    intro k
    have k0 : S.Leaf x := k
    exact Hit.push hG (h2 k0)
  have k3 : 0 < S.dm x → q (S.org x) ∈ G' ∨ q (S.dst x) ∈ G' := by
    intro k
    rcases h3 k with a | a
    · exact Or.inl (hG (S.org x) a)
    · exact Or.inr (hG (S.dst x) a)
  have k4 : 0 < S.am x → q (S.org x) ∈ G' := fun k => hG (S.org x) (h4 k)
  exact ⟨k1, k2, k3, k4⟩

theorem Good.push (hG : ∀ a ∈ G, q a ∈ G') (h : S.Good G d) : (S.push q).Good G' d :=
  ⟨Hit.push hG h.1, fun x hx => Fed.push hG (h.2 x hx)⟩

omit [DecidableEq D] in
/-- the old names again -/
theorem push_id (S : Reg D U) : S.push id = S := rfl

variable {H : Finset U}

theorem Hit.mono (hG : G ⊆ H) (h : S.Hit G x) : S.Hit H x := by
  obtain ⟨y, hy, h1⟩ := h
  exact ⟨y, hy, hG h1⟩

/-- more guards do no harm -/
theorem Fed.mono (hG : G ⊆ H) (h : S.Fed G x) : S.Fed H x := by
  have hG' : ∀ a ∈ G, id a ∈ H := fun a ha => hG ha
  have k : (S.push id).Fed H x := Fed.push hG' h
  rw [push_id] at k
  exact k

theorem Good.mono (hG : G ⊆ H) (h : S.Good G d) : S.Good H d :=
  ⟨Hit.mono hG h.1, fun x hx => Fed.mono hG (h.2 x hx)⟩

end Push

theorem OK.glued {D V : Type} [DecidableEq D] {S : Reg D V} (h : S.OK) : S.Glued := by
  obtain ⟨_, _, hP⟩ := h
  exact hP.toGlued

end Reg

/-! ## What allowed flips keep -/
section Keep
variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d w x y : D} {B : Finset D}

/-- first the flips to `T`, then those to `R` -/
theorem Reach.trans {R : Reg D V} (h : Reach r d S T) (k : Reach r d T R) : Reach r d S R := by
  induction k with
  | refl => exact h
  | step _ hf hx ih => exact Reach.step ih hf hx

theorem Reach.A (h : Reach r d S T) : T.A = S.A := by
  induction h with
  | refl => rfl
  | step _ _ _ ih => exact ih

theorem Reach.lk (h : Reach r d S T) : T.lk = S.lk := by
  induction h with
  | refl => rfl
  | step _ _ _ ih => exact ih

theorem Reach.dm (h : Reach r d S T) : T.dm = S.dm := by
  induction h with
  | refl => rfl
  | step _ _ _ ih => exact ih

theorem Reach.am (h : Reach r d S T) : T.am = S.am := by
  induction h with
  | refl => rfl
  | step _ _ _ ih => exact ih

theorem Reach.link (h : Reach r d S T) : T.Link x ↔ S.Link x := by
  change (x ∈ T.A ∧ T.lk x ∈ T.A ∧ T.lk x ≠ x) ↔ (x ∈ S.A ∧ S.lk x ∈ S.A ∧ S.lk x ≠ x)
  rw [h.A, h.lk]

theorem Reach.wall (h : Reach r d S T) : T.Wall x ↔ S.Wall x := by
  have h1 : T.Link x ↔ S.Link x := h.link
  change (x ∈ T.A ∧ ¬ T.Link x) ↔ (x ∈ S.A ∧ ¬ S.Link x)
  rw [h.A, h1]

theorem Reach.W (h : Reach r d S T) : T.W = S.W := by
  ext z
  have h1 : z ∈ T.W ↔ T.Wall z := Reg.mem_W
  have h2 : z ∈ S.W ↔ S.Wall z := Reg.mem_W
  exact h1.trans (h.wall.trans h2.symm)

theorem Reach.val6 (h : Reach r d S T) : T.val6 = S.val6 := by
  induction h with
  | refl => rfl
  | @step U z _ _ _ ih =>
    have e : (U.flip r z).val6 = U.val6 := Reg.val6_flip
    exact e.trans ih

/-- a complex stays a complex, with the same boundary curves and the same outer curve -/
theorem Reach.piece {ln : V → ℕ} {o : ℕ} (h : Reach r d S T) (hP : S.Piece ln o) :
    T.Piece ln o := by
  induction h with
  | refl => exact hP
  | step _ hf _ ih => exact Reg.Piece.flip ih hf

theorem Reach.ok (h : Reach r d S T) (hS : S.OK) : T.OK := by
  obtain ⟨ln, o, hP⟩ := hS
  exact ⟨ln, o, h.piece hP⟩

theorem Reach.exact (h : Reach r d S T) (hS : S.OK) (hE : S.Exact) : T.Exact := by
  induction h with
  | refl => exact hE
  | @step U z h1 hf _ ih =>
    obtain ⟨ln, o, hP⟩ := h1.ok hS
    exact Reg.Exact.flip ih hP hf

/-- a wall keeps its two ends -/
theorem Reach.walls (h : Reach r d S T) (hS : S.OK) (hw : S.Wall w) :
    T.org w = S.org w ∧ T.dst w = S.dst w := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | @step U z h1 hf _ ih =>
    obtain ⟨ln, o, hP⟩ := h1.ok hS
    have hw1 : U.Wall w := h1.wall.2 hw
    have hne : U.lk z ∉ U.tri z := hP.lk_not_mem_tri hf.1
    obtain ⟨e1, e2⟩ := Reg.flip_wall (r := r) hP.toGlued hf.1 hne hw1
    exact ⟨e1.trans ih.1, e2.trans ih.2⟩

/-- the angle at a vertex stays the same -/
theorem Reach.tot (h : Reach r d S T) (hS : S.OK) (a : V) : T.tot a = S.tot a := by
  induction h with
  | refl => rfl
  | @step U z h1 hf _ ih =>
    obtain ⟨ln, o, hP⟩ := h1.ok hS
    have hne : U.lk z ∉ U.tri z := hP.lk_not_mem_tri hf.1
    have e : (U.flip r z).tot a = U.tot a := Reg.flip_tot hP.toGlued hf.1 hne a
    exact e.trans ih

theorem Reach.closed (h : Reach r d S T) (hS : S.OK) : T.Closed B ↔ S.Closed B := by
  induction h with
  | refl => exact Iff.rfl
  | @step U z h1 hf _ ih =>
    obtain ⟨ln, o, hP⟩ := h1.ok hS
    have hne : U.lk z ∉ U.tri z := hP.lk_not_mem_tri hf.1
    have e : (U.flip r z).Closed B ↔ U.Closed B := Reg.flip_closed hP.toGlued hf.1 hne
    exact e.trans ih

/-- the components stay the same -/
theorem Reach.cmp (h : Reach r d S T) (hS : S.OK) (x : D) : T.cmp x = S.cmp x := by
  induction h with
  | refl => rfl
  | @step U z h1 hf _ ih =>
    obtain ⟨ln, o, hP⟩ := h1.ok hS
    have hne : U.lk z ∉ U.tri z := hP.lk_not_mem_tri hf.1
    have e : (U.flip r z).cmp x = U.cmp x := Reg.flip_cmp hP.toGlued hf.1 hne x
    exact e.trans ih

/-- **Allowed flips never change** the root, the triangles that have a wall with a demand, and the
leaves -/
theorem Reach.frozen (h : Reach r d S T) (hS : S.OK) (hy : y ∈ S.A)
    (hf : d ∈ S.tri y ∨ S.Front y ∨ S.Leaf y) :
    Reg.Same (S.tri y) S T ∧ T.tri y = S.tri y := by
  induction h with
  | refl => exact ⟨Reg.Same.refl (S.tri y) S, rfl⟩
  | @step U z h1 hfl hx ih =>
    obtain ⟨i1, i2⟩ := ih
    obtain ⟨ln, o, hP⟩ := h1.ok hS
    have hg : U.Glued := hP.toGlued
    have hyU : y ∈ U.A := by
      rw [h1.A]
      exact hy
    -- `y` lies in neither of the two triangles that change
    have key : ∀ a, a = z ∨ a = U.lk z → a ∈ U.A → y ∉ U.tri a := by
      intro a ha haA hm
      obtain ⟨n1, n2, n3⟩ := hx a ha
      have e : U.tri a = S.tri y := (hg.tri_eq haA hm).symm.trans i2
      rcases hf with k | k | k
      · refine n1 ?_
        rw [e]
        exact k
      · obtain ⟨b, hb, hb1⟩ := k
        have b1 : b ∈ U.tri a := by
          rw [e]
          exact hb
        have b2 : 0 < U.dm b := by
          rw [h1.dm]
          exact hb1
        have b3 : U.Front a := ⟨b, b1, b2⟩
        exact n2 b3
      · have b1 : (U.tri a).filter (fun c => U.Link c) = (S.tri y).filter (fun c => S.Link c) := by
          rw [e]
          exact Finset.filter_congr fun c _ => h1.link
        have b2 : ((U.tri a).filter fun c => U.Link c).card ≤ 1 := by
          rw [b1]
          exact k.2
        have b3 : U.Leaf a := ⟨haA, b2⟩
        exact n3 b3
    have hz : z ∈ U.A := hfl.1.1
    have ht : U.lk z ∈ U.A := hfl.1.2.1
    have y1 : y ∉ U.tri z := key z (Or.inl rfl) hz
    have y2 : y ∉ U.tri (U.lk z) := key (U.lk z) (Or.inr rfl) ht
    -- so no side of its triangle does
    have hout : ∀ c ∈ S.tri y, c ∉ U.tri z ∧ c ∉ U.tri (U.lk z) := by
      intro c hc
      have hc1 : c ∈ U.tri y := by
        rw [i2]
        exact hc
      have e : U.tri c = U.tri y := hg.tri_eq hyU hc1
      have hyc : y ∈ U.tri c := by
        rw [e]
        exact Reg.mem_tri_self
      constructor
      · intro k
        have e1 : U.tri c = U.tri z := hg.tri_eq hz k
        rw [e1] at hyc
        exact y1 hyc
      · intro k
        have e1 : U.tri c = U.tri (U.lk z) := hg.tri_eq ht k
        rw [e1] at hyc
        exact y2 hyc
    have H : U.Six z := hP.six hfl.1
    have k1 : (U.flip r z).tri y = U.tri y := Reg.flip_tri_out hg H hyU y1 y2
    exact ⟨i1.flip hout, k1.trans i2⟩

/-- so such a triangle is hit after the flips exactly if it was hit before -/
theorem Reach.hit_frozen {G : Finset V} (h : Reach r d S T) (hS : S.OK) (hy : y ∈ S.A)
    (hf : d ∈ S.tri y ∨ S.Front y ∨ S.Leaf y) : T.Hit G y ↔ S.Hit G y := by
  obtain ⟨h1, h2⟩ := h.frozen hS hy hf
  constructor
  · rintro ⟨z, hz, k⟩
    rw [h2] at hz
    rw [h1.org z hz] at k
    exact ⟨z, hz, k⟩
  · rintro ⟨z, hz, k⟩
    have hz' : z ∈ T.tri y := by
      rw [h2]
      exact hz
    have k' : T.org z ∈ G := by
      rw [h1.org z hz]
      exact k
    exact ⟨z, hz', k'⟩

end Keep

/-! ## Flips in a part are flips in `S` -/
section Lift
variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d e : D} {B : Finset D}
  {u v : D → ℕ}

/-- with fewer demands at least the same flips are allowed -/
theorem Reach.less {T' : Reg D V} (h : Reach r d (S.more u v) T') :
    ∃ T, Reach r d S T ∧ T' = T.more u v := by
  induction h with
  | refl => exact ⟨S, Reach.refl, rfl⟩
  | @step P x _ hf hx ih =>
    obtain ⟨T, h1, h2⟩ := ih
    subst h2
    have k1 : T.Flp x := hf
    have k2 : T.Free d x := Reg.Free.less hx
    exact ⟨T.flip r x, Reach.step h1 k1 k2, rfl⟩

/-- **Allowed flips in the part `B`, with more demands there, are allowed flips in `S`.** `e` gives
the root of the part. The region reached in the part is the part `B` of `T`, and nothing changes
outside `B` -/
theorem Reach.lift {T' : Reg D V} (hS : S.OK) (hB : S.TSet B) (hd : d ∈ B → e ∈ S.tri d)
    (h : Reach r e ((S.res B).more u v) T') :
    ∃ T, Reach r d S T ∧ T' = (T.res B).more u v ∧ Reg.Same (S.A \ B) S T ∧ T.TSet B := by
  have main : ∃ T, Reach r d S T ∧ T' = (T.res B).more u v ∧ Reg.Same (S.A \ B) S T ∧
      T.TSet B ∧ (d ∈ B → e ∈ T.tri d) := by
    induction h with
    | refl => exact ⟨S, Reach.refl, rfl, Reg.Same.refl (S.A \ B) S, hB, hd⟩
    | @step P x _ hf hx ih =>
      obtain ⟨T, h1, h2, h3, h4, h5⟩ := ih
      subst h2
      obtain ⟨ln, o, hP⟩ := h1.ok hS
      have hg : T.Glued := hP.toGlued
      have hf1 : (T.res B).Flp x := hf
      have hl1 : (T.res B).Link x := hf1.1
      have hxB : x ∈ B := hl1.1
      have htB : T.lk x ∈ B := hl1.2.1
      have hf2 : T.Flp x := Reg.Flp.lift hg h4.1 hf1
      have hx2 : T.Free d x := Reg.Free.lift hg h4 h5 hl1 hx
      have hne : T.lk x ∉ T.tri x := hP.lk_not_mem_tri hf2.1
      have H : T.Six x := hg.six hf2.1 hne
      -- outside `B` nothing happens
      have k3 : Reg.Same (S.A \ B) S (T.flip r x) := by
        refine h3.flip fun z hz => ?_
        have hzB : z ∉ B := (Finset.mem_sdiff.1 hz).2
        exact ⟨fun k => hzB (h4.tri_sub hxB k), fun k => hzB (h4.tri_sub htB k)⟩
      -- `B` still consists of whole triangles: the part is a gluing after its own flip
      have k4 : (T.flip r x).TSet B := by
        have a1 : (T.res B).Glued := hg.res h4
        have a2 : ((T.res B).flip r x).Glued := Reg.Glued.flip a1 hl1 hne
        have a3 : ((T.flip r x).res B).Glued := a2
        exact ⟨h4.1, a3.nxA⟩
      -- the root does not change
      have k5 : d ∈ B → e ∈ (T.flip r x).tri d := by
        intro k
        have a1 : d ∉ T.tri x := (hx2 x (Or.inl rfl)).1
        have a2 : d ∉ T.tri (T.lk x) := (hx2 (T.lk x) (Or.inr rfl)).1
        have a3 : (T.flip r x).tri d = T.tri d := Reg.flip_tri_out hg H (h4.1 k) a1 a2
        rw [a3]
        exact h5 k
      have k0 : ((T.res B).more u v).flip r x = ((T.flip r x).res B).more u v := rfl
      exact ⟨T.flip r x, Reach.step h1 hf2 hx2, k0, k3, k4, k5⟩
  obtain ⟨T, h1, h2, h3, h4, _⟩ := main
  exact ⟨T, h1, h2, h3, h4⟩

/-- the flips of a part can be made in every region that agrees with `S` on `B` -/
theorem Reach.congr {S' : Reg D V} (h : Reg.Same B S T) (hB : S.TSet B)
    (hr : Reach r e ((S.res B).more u v) S') :
    ∃ T', Reach r e ((T.res B).more u v) T' ∧ Reg.Twin S' T' :=
  ((Reg.Twin.of_same h hB).more u v).reach hr

/-- Flips outside `B` have led from `S` to `S₁`, and flips in `B` were found in `S`. They can be
made in `S₁`, too: so one can treat several parts one after the other -/
theorem Reach.join {S₁ T' : Reg D V} (hS : S.OK) (hB : S.TSet B) (h1 : Reach r d S S₁)
    (hs : Reg.Same B S S₁) (hd : d ∈ B → e ∈ S.tri d) (h2 : Reach r e ((S.res B).more u v) T') :
    ∃ T, Reach r d S₁ T ∧ Reg.Twin T' ((T.res B).more u v) ∧ Reg.Same (S.A \ B) S₁ T ∧
      T.TSet B := by
  obtain ⟨Q, q1, q2⟩ := Reach.congr hs hB h2
  have t1 : S₁.TSet B := hs.tset hB h1.A
  have hd1 : d ∈ B → e ∈ S₁.tri d := by
    intro k
    rw [hs.tri hB.2 k]
    exact hd k
  obtain ⟨T, k1, k2, k3, k4⟩ := Reach.lift (h1.ok hS) t1 hd1 q1
  rw [k2] at q2
  rw [h1.A] at k3
  exact ⟨T, k1, q2, k3, k4⟩

end Lift

/-! ## `k` guards are enough -/
namespace Reg
section Solve
variable {D V : Type} [DecidableEq D] {S T P Q : Reg D V} {r : Rule V} {d e : D} {B : Finset D}
  {u v : D → ℕ} {k m : ℕ}

/-- after some allowed flips there is a good set of at most `k` vertices. By definition `S.Kf r d`
is `∀ k, S.val6 ≤ 18 * k + 6 → S.Sol r d k` -/
def Sol (S : Reg D V) (r : Rule V) (d : D) (k : ℕ) : Prop :=
  ∃ T : Reg D V, Reach r d S T ∧ ∃ G : Finset V, G.card ≤ k ∧ T.Good G d

theorem kf_iff : S.Kf r d ↔ ∀ k : ℕ, S.val6 ≤ 18 * k + 6 → S.Sol r d k := Iff.rfl

theorem Sol.mono (h : S.Sol r d k) (hk : k ≤ m) : S.Sol r d m := by
  obtain ⟨T, h1, G, h2, h3⟩ := h
  exact ⟨T, h1, G, h2.trans hk, h3⟩

theorem Sol.less (h : (S.more u v).Sol r d k) : S.Sol r d k := by
  obtain ⟨T', h1, G, h2, h3⟩ := h
  obtain ⟨T, k1, k2⟩ := Reach.less h1
  rw [k2] at h3
  exact ⟨T, k1, G, h2, Good.less h3⟩

theorem Sol.of_reach (h : Reach r d S T) (h2 : T.Sol r d k) : S.Sol r d k := by
  obtain ⟨R, h3, h4⟩ := h2
  exact ⟨R, h.trans h3, h4⟩

theorem Sol.twin (H : Twin P Q) (hd : d ∈ P.A) (h : P.Sol r d k) : Q.Sol r d k := by
  obtain ⟨P', h1, G, h2, h3⟩ := h
  obtain ⟨Q', q1, q2⟩ := H.reach h1
  have hd' : d ∈ P'.A := by
    rw [h1.A]
    exact hd
  exact ⟨Q', q1, G, h2, q2.good_imp hd' h3⟩

/-- **Lemma 4.1**: the theorem for a part, used in `S`. The part `B` carries the demands
of `S` and the additional demands `u` on its walls and `v` at its vertices; here a link of `S` that
leaves `B` is a wall of the part. After allowed flips inside `B` there is a set `G` of at most `k`
vertices that hits the triangle of `e` and satisfies the demands, and every triangle of the part is
hit or supported. By `Fed.lift` this holds in `T`, too, and by `Fed.congr` it stays true while other
parts are treated. -/
theorem Kf.lift (hS : S.OK) (hB : S.TSet B) (hP : ((S.res B).more u v).OK)
    (hd : d ∈ B → e ∈ S.tri d) (hK : ((S.res B).more u v).Kf r e)
    (hk : ((S.res B).more u v).val6 ≤ 18 * k + 6) :
    ∃ (T : Reg D V) (G : Finset V), Reach r d S T ∧ Same (S.A \ B) S T ∧ T.TSet B ∧ G.card ≤ k ∧
      (∀ x ∈ B, (T.res B).Fed G x) ∧ T.Hit G e ∧
      (∀ x ∈ B, 0 < u x → S.org x ∈ G ∨ S.dst x ∈ G) ∧ ∀ x ∈ B, 0 < v x → S.org x ∈ G := by
  obtain ⟨T', h1, G, h2, h3⟩ := hK k hk
  obtain ⟨T, k1, k2, k3, k4⟩ := Reach.lift hS hB hd h1
  have hg : ((S.res B).more u v).Glued := hP.glued
  have hA : T'.A = B := h1.A
  have hfed : ∀ x ∈ B, T'.Fed G x := by
    intro x hx
    have hx' : x ∈ T'.A := by
      rw [hA]
      exact hx
    exact h3.2 x hx'
  have f1 : ∀ x ∈ B, (T.res B).Fed G x := by
    intro x hx
    have a : T'.Fed G x := hfed x hx
    rw [k2] at a
    exact Fed.less a
  have f2 : T.Hit G e := by
    have a : T'.Hit G e := h3.1
    rw [k2] at a
    exact a
  have f3 : ∀ x ∈ B, 0 < u x → S.org x ∈ G ∨ S.dst x ∈ G := by
    intro x hx h0
    have a1 : 0 < S.dm x + u x := by omega
    have a2 : ((S.res B).more u v).Wall x := ⟨hx, hg.dmW x hx a1⟩
    obtain ⟨w1, w2⟩ := h1.walls hP a2
    have a3 : 0 < T'.dm x := by
      rw [h1.dm]
      exact a1
    have a4 : T'.org x ∈ G ∨ T'.dst x ∈ G := (hfed x hx).2.2.1 a3
    rw [w1, w2] at a4
    exact a4
  have f4 : ∀ x ∈ B, 0 < v x → S.org x ∈ G := by
    intro x hx h0
    have a1 : 0 < S.am x + v x := by omega
    have a2 : ((S.res B).more u v).Wall x := ⟨hx, hg.amW x hx a1⟩
    obtain ⟨w1, _⟩ := h1.walls hP a2
    have a3 : 0 < T'.am x := by
      rw [h1.am]
      exact a1
    have a4 : T'.org x ∈ G := (hfed x hx).2.2.2 a3
    rw [w1] at a4
    exact a4
  exact ⟨T, G, k1, k3, k4, h2, f1, f2, f3, f4⟩

end Solve

/-! ## One name for every fan -/
section Exactify

/-- the same flips after renaming -/
theorem reach_push {D U V : Type} [DecidableEq D] {S T : Reg D U} {q : U → V} {r : Rule V} {d : D}
    (h : Reach (r.comap q) d S T) : Reach r d (S.push q) (T.push q) := by
  induction h with
  | refl => exact Reach.refl
  | @step R x _ hf hx ih =>
    have h1 : (R.push q).Flp x := hf
    have h2 : (R.push q).Free d x := hx
    have h3 : Reach r d (S.push q) ((R.push q).flip r x) := Reach.step ih h1 h2
    rw [flip_push] at h3
    exact h3

theorem Kf.push {D U V : Type} [DecidableEq D] {S : Reg D U} {q : U → V} {r : Rule V} {d : D}
    (h : S.Kf (r.comap q) d) : (S.push q).Kf r d := by
  classical
  intro k hk
  have hk' : S.val6 ≤ 18 * k + 6 := hk
  obtain ⟨T, h1, G, h2, h3⟩ := h k hk'
  have h4 : (G.image q).card ≤ k := Finset.card_image_le.trans h2
  have h5 : (T.push q).Good (G.image q) d :=
    Good.push (fun a ha => Finset.mem_image_of_mem q ha) h3
  exact ⟨T.push q, reach_push h1, G.image q, h4, h5⟩

variable {D V : Type} [DecidableEq D] {S : Reg D V} {ln : V → ℕ} {o : ℕ} {x w w' : D}

/-- the fan of `x` begins at the wall `w` -/
def Run {D V : Type} (S : Reg D V) (x w : D) : Prop :=
  ∃ n, S.back^[n] x = w ∧ S.Wall w ∧ ∀ m < n, S.Link (S.back^[m] x)

omit [DecidableEq D] in
theorem Run.unique (h : S.Run x w) (k : S.Run x w') : w = w' := by
  classical
  obtain ⟨n, h1, h2, h3⟩ := h
  obtain ⟨m, k1, k2, k3⟩ := k
  have e : n = m := by
    rcases Nat.lt_trichotomy n m with l | l | l
    · have a : S.Link (S.back^[n] x) := k3 n l
      rw [h1] at a
      exact absurd a h2.2
    · exact l
    · have a : S.Link (S.back^[m] x) := h3 m l
      rw [k1] at a
      exact absurd a k2.2
  rw [e] at h1
  exact h1.symm.trans k1

omit [DecidableEq D] in
theorem Run.wall (hw : S.Wall w) : S.Run w w :=
  ⟨0, rfl, hw, fun m hm => absurd hm (Nat.not_lt_zero m)⟩

omit [DecidableEq D] in
/-- one step around the vertex stays in the fan -/
theorem Run.of_back (hl : S.Link x) (h : S.Run (S.back x) w) : S.Run x w := by
  classical
  obtain ⟨n, h1, h2, h3⟩ := h
  have k1 : S.back^[n + 1] x = w := (Function.iterate_succ_apply S.back n x).trans h1
  have k3 : ∀ m < n + 1, S.Link (S.back^[m] x) := by
    intro m hm
    cases m with
    | zero => exact hl
    | succ m =>
      have a : S.Link (S.back^[m] (S.back x)) := h3 m (by omega)
      have b : S.back^[m + 1] x = S.back^[m] (S.back x) := Function.iterate_succ_apply S.back m x
      rw [b]
      exact a
  exact ⟨n + 1, k1, h2, k3⟩

/-- The new name `p x` of the vertex of `x` is the wall where the fan of `x` begins; outside the
darts in use it is `x`, so that `S.org` leads back everywhere -/
theorem Piece.exists_names (h : S.Piece ln o) :
    ∃ p : D → D, (∀ x, S.org (p x) = S.org x) ∧ ∀ x ∈ S.A, S.Run x (p x) := by
  have h0 : ∀ x, ∃ a, S.org a = S.org x ∧ (x ∈ S.A → S.Run x a) := by
    intro x
    by_cases hx : x ∈ S.A
    · obtain ⟨n, h1, h2, h3⟩ := h.exists_first hx
      exact ⟨S.back^[n] x, h2, fun _ => ⟨n, rfl, h1, h3⟩⟩
    · exact ⟨x, rfl, fun k => absurd k hx⟩
  choose p h1 h2 using h0
  exact ⟨p, h1, h2⟩

/-- **Different vertices may be assumed to have different names.** The new names are darts: every
vertex is named after the wall where its fan begins. If the theorem holds with the new names, it
holds with the old ones; `q` leads back to these -/
theorem exactify (h : S.OK) :
    ∃ (S' : Reg D D) (q : D → V), S'.OK ∧ S'.Exact ∧ S'.A = S.A ∧ S'.val6 = S.val6 ∧
      ∀ (r : Rule V) (d : D), S'.Kf (r.comap q) d → S.Kf r d := by
  obtain ⟨ln, o, hP⟩ := h
  obtain ⟨p, h1, h2⟩ := hP.exists_names
  have hg : S.Glued := hP.toGlued
  -- the two sides of a link have the same new name at its end
  have hp : ∀ z, S.Link z → p (S.lk z) = p (S.nx z) := by
    intro z hz
    have l2 : S.Link (S.lk z) := hz.symm hg
    have e : S.back (S.lk z) = S.nx z := congrArg S.nx (hg.lk2 z hz.1)
    have r1 : S.Run (S.lk z) (p (S.lk z)) := h2 (S.lk z) l2.1
    have r2 : S.Run (S.nx z) (p (S.nx z)) := h2 (S.nx z) (hg.nxA z hz.1)
    rw [← e] at r2
    have r3 : S.Run (S.lk z) (p (S.back (S.lk z))) := Run.of_back l2 r2
    rw [e] at r3
    exact r1.unique r3
  have hP' : (S.ren p).Piece (ln ∘ S.org) o :=
    Piece.ren (q := S.org) hP (fun z _ => h1 z) hp
  -- a wall is its own name
  have hw : ∀ z, S.Wall z → p z = z := fun z hz => (h2 z hz.1).unique (Run.wall hz)
  have hE : (S.ren p).Exact := by
    intro a b ha hb hab
    have ha' : S.Wall a := ha
    have hb' : S.Wall b := hb
    have e : p a = p b := hab
    exact (hw a ha').symm.trans (e.trans (hw b hb'))
  have hback : (S.ren p).push S.org = S := by
    have e : (fun x => S.org (p x)) = S.org := funext h1
    exact Reg.ext rfl rfl rfl e rfl rfl rfl
  refine ⟨S.ren p, S.org, ⟨ln ∘ S.org, o, hP'⟩, hE, rfl, ren_val6 S p, fun r d hK => ?_⟩
  have a : ((S.ren p).push S.org).Kf r d := Kf.push hK
  rw [hback] at a
  exact a

end Exactify
end Reg

/-! ## The theorem -/

/-- **Theorem 2.8**: for every complex, every rule for the angles, and every root `d`,
there is after some allowed flips a good set of at most `⌊w / 3⌋` vertices, where `w` is the weight.
It is proved in the other files of this folder; the proof ends in `End.lean` -/
def KStatement : Prop :=
  ∀ (D V : Type) [DecidableEq D] (r : Rule V) (S : Reg D V), S.OK → ∀ d ∈ S.A, S.Kf r d

end VertexGuards
