/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.PieceA
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Flips (Lemma 2.6)

**Result.** If a flippable link of a complex is flipped, the result is a complex with the same
boundary curves and the same angle at every vertex: `Piece.flip`, `flip_tot`. The number `val6`,
that is, the weight, stays the same (`val6_flip`), and so do the walls and their ends (`flip_wall`).

**The picture.** `s : x → y` is the link, `t = lk s`; `a = nx s : y → z`, `b = pv s : z → x`;
`c = nx t : x → w`, `e = pv t : w → y`. The triangles are `(s, a, b)`, `(t, c, e)` before and
`(c, p, b) = (x, w, z)`, `(a, q, e) = (y, z, w)` after the flip. Here `p = S.s1 r s : w → z` and
`q = S.s2 r s : z → w` are `s` and `t` in one of the two orders. No lemma asks which one. The
letters `a b c e p q` appear in the names of the lemmas.

**Hypotheses.** They are always `(h : S.Glued) (hs : S.Link s) (hne : S.lk s ∉ S.tri s)`; the last
one says that the triangle is not glued to itself along the link. In a complex this always holds
(`Piece.lk_not_mem_tri`), so the last section does without it. The rule `r`, which gives the new
angles, is implicit. -/

@[expose] public section

noncomputable section

namespace VertexGuards

/-! ## A rule exists -/

/-- the middle of the admitted angles is admitted -/
theorem mid_good {x₁ y₁ x₂ y₂ g : ℝ}
    (hg : g = (max 0 (y₂ - x₁) + min (1 - x₁ - y₁) (1 - x₁ - x₂)) / 2)
    (h1 : x₁ + y₁ < 1) (h2 : x₂ + y₂ < 1) (h3 : x₁ + x₂ < 1) (h4 : y₁ + y₂ < 1) :
    0 < g ∧ g < 1 - x₁ - y₁ ∧ 0 < 1 - (x₁ + x₂) - g ∧ 1 - (x₁ + x₂) - g < 1 - x₂ - y₂ := by
  have key : ∀ L U : ℝ, 0 ≤ L → y₂ - x₁ ≤ L → U ≤ 1 - x₁ - y₁ → U ≤ 1 - x₁ - x₂ → L < U →
      0 < (L + U) / 2 ∧ (L + U) / 2 < 1 - x₁ - y₁ ∧ 0 < 1 - (x₁ + x₂) - (L + U) / 2 ∧
        1 - (x₁ + x₂) - (L + U) / 2 < 1 - x₂ - y₂ := by
    intro L U k1 k2 k3 k4 k5
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
  have k5 : max 0 (y₂ - x₁) < min (1 - x₁ - y₁) (1 - x₁ - x₂) :=
    lt_min (max_lt (by linarith) (by linarith)) (max_lt (by linarith) (by linarith))
  rw [hg]
  exact key _ _ (le_max_left _ _) (le_max_right _ _) (min_le_left _ _) (min_le_right _ _) k5

/-- the middle rule: the new angle lies in the middle of the admitted ones -/
def Rule.mid (V : Type) : Rule V where
  cut := fun _ _ _ _ x₁ y₁ x₂ y₂ => (max 0 (y₂ - x₁) + min (1 - x₁ - y₁) (1 - x₁ - x₂)) / 2
  sw := fun _ _ _ _ _ _ _ _ => false
  good := fun _ _ _ _ x₁ y₁ x₂ y₂ _ _ _ _ h1 h2 h3 h4 =>
    mid_good (g := (max 0 (y₂ - x₁) + min (1 - x₁ - y₁) (1 - x₁ - x₂)) / 2) rfl h1 h2 h3 h4

instance instNonemptyRule (V : Type) : Nonempty (Rule V) := ⟨Rule.mid V⟩

namespace Reg
variable {D V : Type}

/-! ## The six darts -/

/-- The six darts of the two triangles at the link `s`: they are in use, and no two are equal. The
laws of a gluing that are used for them are here, too. -/
structure Six (S : Reg D V) (s : D) : Prop where
  sA : s ∈ S.A
  tA : S.lk s ∈ S.A
  aA : S.nx s ∈ S.A
  bA : S.pv s ∈ S.A
  cA : S.nx (S.lk s) ∈ S.A
  eA : S.pv (S.lk s) ∈ S.A
  nxb : S.nx (S.pv s) = s
  nxe : S.nx (S.pv (S.lk s)) = S.lk s
  lkt : S.lk (S.lk s) = s
  /-- `c` starts where `s` starts -/
  orgs : S.org (S.nx (S.lk s)) = S.org s
  /-- `t` starts where `a` starts -/
  orgt : S.org (S.lk s) = S.org (S.nx s)
  st : s ≠ S.lk s
  sa : s ≠ S.nx s
  sb : s ≠ S.pv s
  sc : s ≠ S.nx (S.lk s)
  se : s ≠ S.pv (S.lk s)
  ta : S.lk s ≠ S.nx s
  tb : S.lk s ≠ S.pv s
  tc : S.lk s ≠ S.nx (S.lk s)
  te : S.lk s ≠ S.pv (S.lk s)
  ab : S.nx s ≠ S.pv s
  ac : S.nx s ≠ S.nx (S.lk s)
  ae : S.nx s ≠ S.pv (S.lk s)
  bc : S.pv s ≠ S.nx (S.lk s)
  be : S.pv s ≠ S.pv (S.lk s)
  ce : S.nx (S.lk s) ≠ S.pv (S.lk s)

/-- two cycles of three with one dart of the second outside the first have no dart in common -/
theorem six_aux {n : D → D} {s t : D} (s3 : n (n (n s)) = s) (t3 : n (n (n t)) = t)
    (n1 : t ≠ s) (n2 : t ≠ n s) (n3 : t ≠ n (n s)) :
    s ≠ n t ∧ s ≠ n (n t) ∧ n s ≠ n t ∧ n s ≠ n (n t) ∧ n (n s) ≠ n t ∧ n (n s) ≠ n (n t) := by
  have sc : s ≠ n t := fun e => n3 (by rw [e, t3])
  have se : s ≠ n (n t) := fun e => n2 (by rw [e, t3])
  have ac : n s ≠ n t := fun e => n1 (by
    have k : n (n (n s)) = n (n (n t)) := congrArg (fun u => n (n u)) e
    rw [s3, t3] at k
    exact k.symm)
  have ae : n s ≠ n (n t) := fun e => sc (by
    have k : n (n (n s)) = n (n (n (n t))) := congrArg (fun u => n (n u)) e
    rw [s3, t3] at k
    exact k)
  have bc : n (n s) ≠ n t := fun e => se (by
    have k : n (n (n s)) = n (n t) := congrArg n e
    rw [s3] at k
    exact k)
  have be : n (n s) ≠ n (n t) := fun e => n1 (by
    have k : n (n (n s)) = n (n (n t)) := congrArg n e
    rw [s3, t3] at k
    exact k.symm)
  exact ⟨sc, se, ac, ae, bc, be⟩

/-- the three darts of one triangle are different -/
theorem three_aux {n : D → D} {s : D} (s3 : n (n (n s)) = s) (s1 : n s ≠ s) (s2 : n (n s) ≠ n s) :
    s ≠ n s ∧ s ≠ n (n s) ∧ n s ≠ n (n s) := by
  refine ⟨s1.symm, fun e => s1 ?_, s2.symm⟩
  have k : n s = n (n (n s)) := congrArg n e
  rw [s3] at k
  exact k

/-! `p` and `q` against the other darts -/
section Plain
variable {S : Reg D V} {s x : D} {B : Finset D}

theorem s1_ne (h1 : s ≠ x) (h2 : S.lk s ≠ x) (r : Rule V) : S.s1 r s ≠ x := by
  rcases S.s1_s2 r s with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e]; exact h1
  · rw [e]; exact h2

theorem s2_ne (h1 : s ≠ x) (h2 : S.lk s ≠ x) (r : Rule V) : S.s2 r s ≠ x := by
  rcases S.s1_s2 r s with ⟨_, e⟩ | ⟨_, e⟩
  · rw [e]; exact h2
  · rw [e]; exact h1

theorem ne_s1 (h1 : x ≠ s) (h2 : x ≠ S.lk s) (r : Rule V) : x ≠ S.s1 r s :=
  (s1_ne h1.symm h2.symm r).symm

theorem ne_s2 (h1 : x ≠ s) (h2 : x ≠ S.lk s) (r : Rule V) : x ≠ S.s2 r s :=
  (s2_ne h1.symm h2.symm r).symm

theorem ne_of_ne_s12 {r : Rule V} (h1 : x ≠ S.s1 r s) (h2 : x ≠ S.s2 r s) :
    x ≠ s ∧ x ≠ S.lk s := by
  rcases S.s1_s2 r s with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1] at h1; rw [e2] at h2; exact ⟨h1, h2⟩
  · rw [e1] at h1; rw [e2] at h2; exact ⟨h2, h1⟩

/-- a set that contains both darts of the link or none contains both of `p`, `q` or none -/
theorem s12_mem (st : s ∈ B → S.lk s ∈ B) (ts : S.lk s ∈ B → s ∈ B) (r : Rule V) :
    (S.s1 r s ∈ B ↔ s ∈ B) ∧ (S.s2 r s ∈ B ↔ s ∈ B) := by
  rcases S.s1_s2 r s with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]; exact ⟨Iff.rfl, ⟨ts, st⟩⟩
  · rw [e1, e2]; exact ⟨⟨ts, st⟩, Iff.rfl⟩

theorem sum_s12 (S : Reg D V) (r : Rule V) (s : D) (f : D → ℝ) :
    f (S.s1 r s) + f (S.s2 r s) = f s + f (S.lk s) := by
  rcases S.s1_s2 r s with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
  · rw [e1, e2]; exact add_comm _ _

namespace Six
variable (H : S.Six s) (r : Rule V)
include H

theorem links : S.Link s := ⟨H.sA, H.tA, H.st.symm⟩
theorem linkt : S.Link (S.lk s) :=
  ⟨H.tA, by rw [H.lkt]; exact H.sA, by rw [H.lkt]; exact H.st⟩

theorem pc : S.s1 r s ≠ S.nx (S.lk s) := s1_ne H.sc H.tc r
theorem pb : S.s1 r s ≠ S.pv s := s1_ne H.sb H.tb r
theorem pa : S.s1 r s ≠ S.nx s := s1_ne H.sa H.ta r
theorem pe : S.s1 r s ≠ S.pv (S.lk s) := s1_ne H.se H.te r
theorem qc : S.s2 r s ≠ S.nx (S.lk s) := s2_ne H.sc H.tc r
theorem qb : S.s2 r s ≠ S.pv s := s2_ne H.sb H.tb r
theorem qa : S.s2 r s ≠ S.nx s := s2_ne H.sa H.ta r
theorem qe : S.s2 r s ≠ S.pv (S.lk s) := s2_ne H.se H.te r

theorem pq : S.s1 r s ≠ S.s2 r s := by
  rcases S.s1_s2 r s with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]; exact H.st
  · rw [e1, e2]; exact H.st.symm

theorem pA : S.s1 r s ∈ S.A := by
  rcases S.s1_s2 r s with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e]; exact H.sA
  · rw [e]; exact H.tA

theorem qA : S.s2 r s ∈ S.A := by
  rcases S.s1_s2 r s with ⟨_, e⟩ | ⟨_, e⟩
  · rw [e]; exact H.tA
  · rw [e]; exact H.sA

/-- `p` and `q` are glued to each other -/
theorem lkp : S.lk (S.s1 r s) = S.s2 r s := by
  rcases S.s1_s2 r s with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact (congrArg S.lk e1).trans e2.symm
  · exact (congrArg S.lk e1).trans (H.lkt.trans e2.symm)

theorem lkq : S.lk (S.s2 r s) = S.s1 r s := by
  rcases S.s1_s2 r s with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact (congrArg S.lk e2).trans (H.lkt.trans e1.symm)
  · exact (congrArg S.lk e2).trans e1.symm

end Six
end Plain

variable [DecidableEq D] {S : Reg D V} {s x y : D} {r : Rule V} {B : Finset D}

theorem ne_of_not_mem_tri (h : x ∉ S.tri y) : x ≠ y ∧ x ≠ S.nx y ∧ x ≠ S.pv y :=
  ⟨fun e => h (mem_tri.2 (Or.inl e)), fun e => h (mem_tri.2 (Or.inr (Or.inl e))),
    fun e => h (mem_tri.2 (Or.inr (Or.inr e)))⟩

/-- **The six darts are different.** The hypothesis `hne` is needed: a triangle that is glued to
itself along `s` has only three darts. -/
theorem Glued.six (h : S.Glued) (hs : S.Link s) (hne : S.lk s ∉ S.tri s) : S.Six s := by
  have sA : s ∈ S.A := hs.1
  have tA : S.lk s ∈ S.A := hs.2.1
  have aA : S.nx s ∈ S.A := h.nxA s sA
  have cA : S.nx (S.lk s) ∈ S.A := h.nxA _ tA
  have bA : S.pv s ∈ S.A := h.nxA _ aA
  have eA : S.pv (S.lk s) ∈ S.A := h.nxA _ cA
  have s3 : S.nx (S.nx (S.nx s)) = s := h.nx3 s sA
  have t3 : S.nx (S.nx (S.nx (S.lk s))) = S.lk s := h.nx3 _ tA
  have lkt : S.lk (S.lk s) = s := h.lk2 s sA
  obtain ⟨n1, n2, n3⟩ := ne_of_not_mem_tri hne
  obtain ⟨sa, sb, ab⟩ := three_aux (n := S.nx) s3 (h.nx1 s sA) (h.nx1 _ aA)
  obtain ⟨tc, te, ce⟩ := three_aux (n := S.nx) t3 (h.nx1 _ tA) (h.nx1 _ cA)
  obtain ⟨sc, se, ac, ae, bc, be⟩ := six_aux (n := S.nx) s3 t3 n1 n2 n3
  have l2 : S.Link (S.lk s) := ⟨tA, by rw [lkt]; exact sA, by rw [lkt]; exact n1.symm⟩
  have os : S.org (S.nx (S.lk s)) = S.org s := by
    have k : S.org (S.lk (S.lk s)) = S.org (S.nx (S.lk s)) := h.ends _ l2
    rw [lkt] at k
    exact k.symm
  have ot : S.org (S.lk s) = S.org (S.nx s) := h.ends s hs
  exact
    { sA := sA, tA := tA, aA := aA, bA := bA, cA := cA, eA := eA,
      nxb := s3, nxe := t3, lkt := lkt, orgs := os, orgt := ot,
      st := n1.symm, sa := sa, sb := sb, sc := sc, se := se,
      ta := n2, tb := n3, tc := tc, te := te,
      ab := ab, ac := ac, ae := ae, bc := bc, be := be, ce := ce }

/-- the side after a dart outside a triangle is outside, too -/
theorem Glued.nx_not_mem_tri (h : S.Glued) (hy : y ∈ S.A) (hx : x ∈ S.A) (hn : x ∉ S.tri y) :
    S.nx x ∉ S.tri y := by
  have x3 : S.nx (S.nx (S.nx x)) = x := h.nx3 x hx
  have y3 : S.nx (S.nx (S.nx y)) = y := h.nx3 y hy
  intro m
  apply hn
  rcases mem_tri.1 m with e | e | e
  · -- `nx x = y`: `x` is the side before `y`
    have k : S.nx (S.nx (S.nx x)) = S.nx (S.nx y) := congrArg (fun u => S.nx (S.nx u)) e
    exact mem_tri.2 (Or.inr (Or.inr (x3.symm.trans k)))
  · -- `nx x = nx y`
    have k : S.nx (S.nx (S.nx x)) = S.nx (S.nx (S.nx y)) := congrArg (fun u => S.nx (S.nx u)) e
    exact mem_tri.2 (Or.inl (x3.symm.trans (k.trans y3)))
  · -- `nx x = nx (nx y)`
    have k : S.nx (S.nx (S.nx x)) = S.nx (S.nx (S.nx (S.nx y))) :=
      congrArg (fun u => S.nx (S.nx u)) e
    exact mem_tri.2 (Or.inr (Or.inl (x3.symm.trans (k.trans (congrArg S.nx y3)))))

/-! ## The region after the flip

`H : S.Six s` is always the first explicit argument. Nothing changes outside the six darts. -/

theorem flip_nx_eq (x : D) : (S.flip r s).nx x =
    if x = S.nx (S.lk s) then S.s1 r s else
    if x = S.s1 r s then S.pv s else
    if x = S.pv s then S.nx (S.lk s) else
    if x = S.nx s then S.s2 r s else
    if x = S.s2 r s then S.pv (S.lk s) else
    if x = S.pv (S.lk s) then S.nx s else S.nx x := rfl

theorem flip_org_eq (x : D) : (S.flip r s).org x =
    if x = S.s1 r s then S.org (S.pv (S.lk s)) else
    if x = S.s2 r s then S.org (S.pv s) else S.org x := rfl

theorem flip_ang_eq (x : D) : (S.flip r s).ang x =
    if x = S.nx (S.lk s) then S.ang s + S.ang (S.nx (S.lk s)) else
    if x = S.nx s then S.ang (S.nx s) + S.ang (S.lk s) else
    if x = S.pv s then S.gz r s else
    if x = S.s2 r s then S.ang (S.pv s) - S.gz r s else
    if x = S.s1 r s then 1 - (S.ang s + S.ang (S.nx (S.lk s))) - S.gz r s else
    if x = S.pv (S.lk s) then
      S.ang (S.pv (S.lk s)) - (1 - (S.ang s + S.ang (S.nx (S.lk s))) - S.gz r s) else
    S.ang x := rfl

/-- a dart is one of the six, or outside both triangles. Use it with `rcases .. with rfl | ..` -/
theorem flip_cases (S : Reg D V) (r : Rule V) (s x : D) :
    x = S.nx (S.lk s) ∨ x = S.s1 r s ∨ x = S.pv s ∨ x = S.nx s ∨ x = S.s2 r s ∨
      x = S.pv (S.lk s) ∨ (x ∉ S.tri s ∧ x ∉ S.tri (S.lk s)) := by
  by_cases h1 : x ∈ S.tri s
  · rcases mem_tri.1 h1 with e | e | e
    · rcases S.s1_s2 r s with ⟨k, _⟩ | ⟨_, k⟩
      · exact Or.inr (Or.inl (e.trans k.symm))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e.trans k.symm)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inl e))
  · by_cases h2 : x ∈ S.tri (S.lk s)
    · rcases mem_tri.1 h2 with e | e | e
      · rcases S.s1_s2 r s with ⟨_, k⟩ | ⟨k, _⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e.trans k.symm)))))
        · exact Or.inr (Or.inl (e.trans k.symm))
      · exact Or.inl e
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))))

/-! ### `nx`: `c → p → b → c` and `a → q → e → a` -/

@[simp] theorem flip_nx_c (_H : S.Six s) : (S.flip r s).nx (S.nx (S.lk s)) = S.s1 r s := by
  rw [flip_nx_eq, ite_eq_left rfl]

@[simp] theorem flip_nx_p (H : S.Six s) : (S.flip r s).nx (S.s1 r s) = S.pv s := by
  rw [flip_nx_eq, ite_eq_right (H.pc r), ite_eq_left rfl]

@[simp] theorem flip_nx_b (H : S.Six s) : (S.flip r s).nx (S.pv s) = S.nx (S.lk s) := by
  rw [flip_nx_eq, ite_eq_right H.bc, ite_eq_right (H.pb r).symm, ite_eq_left rfl]

@[simp] theorem flip_nx_a (H : S.Six s) : (S.flip r s).nx (S.nx s) = S.s2 r s := by
  rw [flip_nx_eq, ite_eq_right H.ac, ite_eq_right (H.pa r).symm, ite_eq_right H.ab,
    ite_eq_left rfl]

@[simp] theorem flip_nx_q (H : S.Six s) : (S.flip r s).nx (S.s2 r s) = S.pv (S.lk s) := by
  rw [flip_nx_eq, ite_eq_right (H.qc r), ite_eq_right (H.pq r).symm, ite_eq_right (H.qb r),
    ite_eq_right (H.qa r), ite_eq_left rfl]

@[simp] theorem flip_nx_e (H : S.Six s) : (S.flip r s).nx (S.pv (S.lk s)) = S.nx s := by
  rw [flip_nx_eq, ite_eq_right H.ce.symm, ite_eq_right (H.pe r).symm, ite_eq_right H.be.symm,
    ite_eq_right H.ae.symm, ite_eq_right (H.qe r).symm, ite_eq_left rfl]

theorem flip_nx_out (h1 : x ∉ S.tri s) (h2 : x ∉ S.tri (S.lk s)) :
    (S.flip r s).nx x = S.nx x := by
  obtain ⟨xs, xa, xb⟩ := ne_of_not_mem_tri h1
  obtain ⟨xt, xc, xe⟩ := ne_of_not_mem_tri h2
  rw [flip_nx_eq, ite_eq_right xc, ite_eq_right (ne_s1 xs xt r), ite_eq_right xb,
    ite_eq_right xa, ite_eq_right (ne_s2 xs xt r), ite_eq_right xe]

/-! ### `org`: only `p` and `q` get a new start -/

@[simp] theorem flip_org_p (_H : S.Six s) :
    (S.flip r s).org (S.s1 r s) = S.org (S.pv (S.lk s)) := by
  rw [flip_org_eq, ite_eq_left rfl]

@[simp] theorem flip_org_q (H : S.Six s) : (S.flip r s).org (S.s2 r s) = S.org (S.pv s) := by
  rw [flip_org_eq, ite_eq_right (H.pq r).symm, ite_eq_left rfl]

theorem flip_org_out (h1 : x ≠ s) (h2 : x ≠ S.lk s) : (S.flip r s).org x = S.org x := by
  rw [flip_org_eq, ite_eq_right (ne_s1 h1 h2 r), ite_eq_right (ne_s2 h1 h2 r)]

@[simp] theorem flip_org_c (H : S.Six s) :
    (S.flip r s).org (S.nx (S.lk s)) = S.org (S.nx (S.lk s)) :=
  flip_org_out H.sc.symm H.tc.symm

@[simp] theorem flip_org_b (H : S.Six s) : (S.flip r s).org (S.pv s) = S.org (S.pv s) :=
  flip_org_out H.sb.symm H.tb.symm

@[simp] theorem flip_org_a (H : S.Six s) : (S.flip r s).org (S.nx s) = S.org (S.nx s) :=
  flip_org_out H.sa.symm H.ta.symm

@[simp] theorem flip_org_e (H : S.Six s) :
    (S.flip r s).org (S.pv (S.lk s)) = S.org (S.pv (S.lk s)) :=
  flip_org_out H.se.symm H.te.symm

/-! ### `ang` -/

@[simp] theorem flip_ang_c (_H : S.Six s) :
    (S.flip r s).ang (S.nx (S.lk s)) = S.ang s + S.ang (S.nx (S.lk s)) := by
  rw [flip_ang_eq, ite_eq_left rfl]

@[simp] theorem flip_ang_a (H : S.Six s) :
    (S.flip r s).ang (S.nx s) = S.ang (S.nx s) + S.ang (S.lk s) := by
  rw [flip_ang_eq, ite_eq_right H.ac, ite_eq_left rfl]

@[simp] theorem flip_ang_b (H : S.Six s) : (S.flip r s).ang (S.pv s) = S.gz r s := by
  rw [flip_ang_eq, ite_eq_right H.bc, ite_eq_right H.ab.symm, ite_eq_left rfl]

@[simp] theorem flip_ang_q (H : S.Six s) :
    (S.flip r s).ang (S.s2 r s) = S.ang (S.pv s) - S.gz r s := by
  rw [flip_ang_eq, ite_eq_right (H.qc r), ite_eq_right (H.qa r), ite_eq_right (H.qb r),
    ite_eq_left rfl]

@[simp] theorem flip_ang_p (H : S.Six s) :
    (S.flip r s).ang (S.s1 r s) = 1 - (S.ang s + S.ang (S.nx (S.lk s))) - S.gz r s := by
  rw [flip_ang_eq, ite_eq_right (H.pc r), ite_eq_right (H.pa r), ite_eq_right (H.pb r),
    ite_eq_right (H.pq r), ite_eq_left rfl]

@[simp] theorem flip_ang_e (H : S.Six s) :
    (S.flip r s).ang (S.pv (S.lk s)) =
      S.ang (S.pv (S.lk s)) - (1 - (S.ang s + S.ang (S.nx (S.lk s))) - S.gz r s) := by
  rw [flip_ang_eq, ite_eq_right H.ce.symm, ite_eq_right H.ae.symm, ite_eq_right H.be.symm,
    ite_eq_right (H.qe r).symm, ite_eq_right (H.pe r).symm, ite_eq_left rfl]

theorem flip_ang_out (h1 : x ∉ S.tri s) (h2 : x ∉ S.tri (S.lk s)) :
    (S.flip r s).ang x = S.ang x := by
  obtain ⟨xs, xa, xb⟩ := ne_of_not_mem_tri h1
  obtain ⟨xt, xc, xe⟩ := ne_of_not_mem_tri h2
  rw [flip_ang_eq, ite_eq_right xc, ite_eq_right xa, ite_eq_right xb,
    ite_eq_right (ne_s2 xs xt r), ite_eq_right (ne_s1 xs xt r), ite_eq_right xe]

/-- nothing changes outside the two triangles -/
theorem flip_out (h1 : x ∉ S.tri s) (h2 : x ∉ S.tri (S.lk s)) :
    (S.flip r s).nx x = S.nx x ∧ (S.flip r s).org x = S.org x ∧ (S.flip r s).ang x = S.ang x :=
  ⟨flip_nx_out h1 h2,
    flip_org_out (ne_of_not_mem_tri h1).1 (ne_of_not_mem_tri h2).1, flip_ang_out h1 h2⟩

/-! ### `pv` and the triangles -/

@[simp] theorem flip_pv_c (H : S.Six s) : (S.flip r s).pv (S.nx (S.lk s)) = S.pv s := by
  change (S.flip r s).nx ((S.flip r s).nx (S.nx (S.lk s))) = S.pv s
  rw [flip_nx_c H, flip_nx_p H]

@[simp] theorem flip_pv_p (H : S.Six s) : (S.flip r s).pv (S.s1 r s) = S.nx (S.lk s) := by
  change (S.flip r s).nx ((S.flip r s).nx (S.s1 r s)) = S.nx (S.lk s)
  rw [flip_nx_p H, flip_nx_b H]

@[simp] theorem flip_pv_b (H : S.Six s) : (S.flip r s).pv (S.pv s) = S.s1 r s := by
  change (S.flip r s).nx ((S.flip r s).nx (S.pv s)) = S.s1 r s
  rw [flip_nx_b H, flip_nx_c H]

@[simp] theorem flip_pv_a (H : S.Six s) : (S.flip r s).pv (S.nx s) = S.pv (S.lk s) := by
  change (S.flip r s).nx ((S.flip r s).nx (S.nx s)) = S.pv (S.lk s)
  rw [flip_nx_a H, flip_nx_q H]

@[simp] theorem flip_pv_q (H : S.Six s) : (S.flip r s).pv (S.s2 r s) = S.nx s := by
  change (S.flip r s).nx ((S.flip r s).nx (S.s2 r s)) = S.nx s
  rw [flip_nx_q H, flip_nx_e H]

@[simp] theorem flip_pv_e (H : S.Six s) : (S.flip r s).pv (S.pv (S.lk s)) = S.s2 r s := by
  change (S.flip r s).nx ((S.flip r s).nx (S.pv (S.lk s))) = S.s2 r s
  rw [flip_nx_e H, flip_nx_a H]

theorem flip_pv_out (h : S.Glued) (H : S.Six s) (hx : x ∈ S.A) (h1 : x ∉ S.tri s)
    (h2 : x ∉ S.tri (S.lk s)) : (S.flip r s).pv x = S.pv x := by
  have h3 : S.nx x ∉ S.tri s := h.nx_not_mem_tri H.sA hx h1
  have h4 : S.nx x ∉ S.tri (S.lk s) := h.nx_not_mem_tri H.tA hx h2
  change (S.flip r s).nx ((S.flip r s).nx x) = S.nx (S.nx x)
  rw [flip_nx_out h1 h2, flip_nx_out h3 h4]

/-- the new triangle `x w z` -/
theorem flip_tri_c (H : S.Six s) :
    (S.flip r s).tri (S.nx (S.lk s)) = {S.nx (S.lk s), S.s1 r s, S.pv s} := by
  change ({S.nx (S.lk s), (S.flip r s).nx (S.nx (S.lk s)), (S.flip r s).pv (S.nx (S.lk s))} :
    Finset D) = {S.nx (S.lk s), S.s1 r s, S.pv s}
  rw [flip_nx_c H, flip_pv_c H]

/-- the new triangle `y z w` -/
theorem flip_tri_a (H : S.Six s) :
    (S.flip r s).tri (S.nx s) = {S.nx s, S.s2 r s, S.pv (S.lk s)} := by
  change ({S.nx s, (S.flip r s).nx (S.nx s), (S.flip r s).pv (S.nx s)} : Finset D) =
    {S.nx s, S.s2 r s, S.pv (S.lk s)}
  rw [flip_nx_a H, flip_pv_a H]

theorem flip_tri_out (h : S.Glued) (H : S.Six s) (hx : x ∈ S.A) (h1 : x ∉ S.tri s)
    (h2 : x ∉ S.tri (S.lk s)) : (S.flip r s).tri x = S.tri x := by
  change ({x, (S.flip r s).nx x, (S.flip r s).pv x} : Finset D) = {x, S.nx x, S.pv x}
  rw [flip_nx_out h1 h2, flip_pv_out h H hx h1 h2]

/-! ### `dst`: only `p` and `q` get a new end -/

@[simp] theorem flip_dst_p (H : S.Six s) : (S.flip r s).dst (S.s1 r s) = S.org (S.pv s) := by
  change (S.flip r s).org ((S.flip r s).nx (S.s1 r s)) = S.org (S.pv s)
  rw [flip_nx_p H, flip_org_b H]

@[simp] theorem flip_dst_q (H : S.Six s) :
    (S.flip r s).dst (S.s2 r s) = S.org (S.pv (S.lk s)) := by
  change (S.flip r s).org ((S.flip r s).nx (S.s2 r s)) = S.org (S.pv (S.lk s))
  rw [flip_nx_q H, flip_org_e H]

/-- `nx` may change at `x`, but the end of `x` does not -/
theorem flip_dst_out (h : S.Glued) (H : S.Six s) (hx : x ∈ S.A) (h1 : x ≠ s)
    (h2 : x ≠ S.lk s) : (S.flip r s).dst x = S.dst x := by
  rcases S.flip_cases r s x with rfl | rfl | rfl | rfl | rfl | rfl | ⟨o1, o2⟩
  · change (S.flip r s).org ((S.flip r s).nx (S.nx (S.lk s))) = S.org (S.pv (S.lk s))
    rw [flip_nx_c H, flip_org_p H]
  · exact (ne_s1 h1 h2 r rfl).elim
  · change (S.flip r s).org ((S.flip r s).nx (S.pv s)) = S.org (S.nx (S.pv s))
    rw [flip_nx_b H, flip_org_c H, H.nxb]
    exact H.orgs
  · change (S.flip r s).org ((S.flip r s).nx (S.nx s)) = S.org (S.pv s)
    rw [flip_nx_a H, flip_org_q H]
  · exact (ne_s2 h1 h2 r rfl).elim
  · change (S.flip r s).org ((S.flip r s).nx (S.pv (S.lk s))) = S.org (S.nx (S.pv (S.lk s)))
    rw [flip_nx_e H, flip_org_a H, H.nxe]
    exact H.orgt.symm
  · have h3 : S.nx x ∉ S.tri s := h.nx_not_mem_tri H.sA hx o1
    have h4 : S.nx x ∉ S.tri (S.lk s) := h.nx_not_mem_tri H.tA hx o2
    change (S.flip r s).org ((S.flip r s).nx x) = S.org (S.nx x)
    rw [flip_nx_out o1 o2,
      flip_org_out (ne_of_not_mem_tri h3).1 (ne_of_not_mem_tri h4).1]

/-! ## The laws of a gluing -/

theorem flip_nxA (h : S.Glued) (H : S.Six s) (hx : x ∈ S.A) : (S.flip r s).nx x ∈ S.A := by
  rcases S.flip_cases r s x with rfl | rfl | rfl | rfl | rfl | rfl | ⟨o1, o2⟩
  · rw [flip_nx_c H]; exact H.pA r
  · rw [flip_nx_p H]; exact H.bA
  · rw [flip_nx_b H]; exact H.cA
  · rw [flip_nx_a H]; exact H.qA r
  · rw [flip_nx_q H]; exact H.eA
  · rw [flip_nx_e H]; exact H.aA
  · rw [flip_nx_out o1 o2]; exact h.nxA x hx

theorem flip_nx3 (h : S.Glued) (H : S.Six s) (hx : x ∈ S.A) :
    (S.flip r s).nx ((S.flip r s).nx ((S.flip r s).nx x)) = x := by
  rcases S.flip_cases r s x with rfl | rfl | rfl | rfl | rfl | rfl | ⟨o1, o2⟩
  · rw [flip_nx_c H, flip_nx_p H, flip_nx_b H]
  · rw [flip_nx_p H, flip_nx_b H, flip_nx_c H]
  · rw [flip_nx_b H, flip_nx_c H, flip_nx_p H]
  · rw [flip_nx_a H, flip_nx_q H, flip_nx_e H]
  · rw [flip_nx_q H, flip_nx_e H, flip_nx_a H]
  · rw [flip_nx_e H, flip_nx_a H, flip_nx_q H]
  · have h3 : S.nx x ∉ S.tri s := h.nx_not_mem_tri H.sA hx o1
    have h4 : S.nx x ∉ S.tri (S.lk s) := h.nx_not_mem_tri H.tA hx o2
    have h5 : S.nx (S.nx x) ∉ S.tri s := h.nx_not_mem_tri H.sA (h.nxA x hx) h3
    have h6 : S.nx (S.nx x) ∉ S.tri (S.lk s) := h.nx_not_mem_tri H.tA (h.nxA x hx) h4
    rw [flip_nx_out o1 o2, flip_nx_out h3 h4, flip_nx_out h5 h6]
    exact h.nx3 x hx

theorem flip_nx1 (h : S.Glued) (H : S.Six s) (hx : x ∈ S.A) : (S.flip r s).nx x ≠ x := by
  rcases S.flip_cases r s x with rfl | rfl | rfl | rfl | rfl | rfl | ⟨o1, o2⟩
  · rw [flip_nx_c H]; exact H.pc r
  · rw [flip_nx_p H]; exact (H.pb r).symm
  · rw [flip_nx_b H]; exact H.bc.symm
  · rw [flip_nx_a H]; exact H.qa r
  · rw [flip_nx_q H]; exact (H.qe r).symm
  · rw [flip_nx_e H]; exact H.ae
  · rw [flip_nx_out o1 o2]; exact h.nx1 x hx

/-- a glued side still runs the other way in the neighbor -/
theorem flip_ends (h : S.Glued) (H : S.Six s) (hx : S.Link x) :
    (S.flip r s).org (S.lk x) = (S.flip r s).dst x := by
  by_cases e1 : x = S.s1 r s
  · rw [e1, H.lkp r, flip_org_q H, flip_dst_p H]
  · by_cases e2 : x = S.s2 r s
    · rw [e2, H.lkq r, flip_org_p H, flip_dst_q H]
    · obtain ⟨x1, x2⟩ := ne_of_ne_s12 e1 e2
      have hl : S.lk (S.lk x) = x := h.lk2 x hx.1
      have k1 : S.lk x ≠ s := fun e => x2 (hl.symm.trans (congrArg S.lk e))
      have k2 : S.lk x ≠ S.lk s := fun e =>
        x1 (hl.symm.trans ((congrArg S.lk e).trans H.lkt))
      rw [flip_org_out k1 k2, flip_dst_out h H hx.1 x1 x2]
      exact h.ends x hx

/-- after a flip we again have a gluing -/
theorem Glued.flip (h : S.Glued) (hs : S.Link s) (hne : S.lk s ∉ S.tri s) :
    (S.flip r s).Glued := by
  have H : S.Six s := h.six hs hne
  -- the types are written with `S.A` and `S.lk`, so that `S` is found at once in the lemmas
  have kA : ∀ x ∈ S.A, (S.flip r s).nx x ∈ S.A := fun x hx => flip_nxA h H hx
  have k3 : ∀ x ∈ S.A, (S.flip r s).nx ((S.flip r s).nx ((S.flip r s).nx x)) = x :=
    fun x hx => flip_nx3 h H hx
  have k1 : ∀ x ∈ S.A, (S.flip r s).nx x ≠ x := fun x hx => flip_nx1 h H hx
  have ke : ∀ x, S.Link x → (S.flip r s).org (S.lk x) = (S.flip r s).dst x :=
    fun x hx => flip_ends h H hx
  exact
    { nxA := kA
      nx3 := k3
      nx1 := k1
      lk2 := h.lk2
      ends := ke
      dmW := h.dmW
      amW := h.amW }

theorem flip_wall_iff : (S.flip r s).Wall x ↔ S.Wall x := Iff.rfl

theorem flip_W : (S.flip r s).W = S.W := by
  ext x
  have h1 : x ∈ (S.flip r s).W ↔ (S.flip r s).Wall x := mem_W
  have h2 : (S.flip r s).Wall x ↔ S.Wall x := Iff.rfl
  have h3 : x ∈ S.W ↔ S.Wall x := mem_W
  exact (h1.trans h2).trans h3.symm

theorem flip_Lks : (S.flip r s).Lks = S.Lks := by
  ext x
  have h1 : x ∈ (S.flip r s).Lks ↔ (S.flip r s).Link x := mem_Lks
  have h2 : (S.flip r s).Link x ↔ S.Link x := Iff.rfl
  have h3 : x ∈ S.Lks ↔ S.Link x := mem_Lks
  exact (h1.trans h2).trans h3.symm

omit [DecidableEq D] in
/-- a wall is neither `s` nor `lk s` -/
theorem Six.wall_ne (H : S.Six s) (hw : S.Wall x) : x ≠ s ∧ x ≠ S.lk s :=
  ⟨fun e => hw.2 (by rw [e]; exact H.links), fun e => hw.2 (by rw [e]; exact H.linkt)⟩

/-- a wall keeps its two ends -/
theorem flip_wall (h : S.Glued) (hs : S.Link s) (hne : S.lk s ∉ S.tri s) (hw : S.Wall x) :
    (S.flip r s).org x = S.org x ∧ (S.flip r s).dst x = S.dst x := by
  have H := h.six hs hne
  obtain ⟨x1, x2⟩ := H.wall_ne hw
  exact ⟨flip_org_out x1 x2, flip_dst_out h H hw.1 x1 x2⟩

/-- **A flip keeps the weight** -/
theorem val6_flip : (S.flip r s).val6 = S.val6 := by
  have e : (S.flip r s).W.card = S.W.card := by rw [flip_W]
  have e1 : (S.flip r s).val6 = S.A.card + 3 * (S.flip r s).W.card +
      6 * (∑ x ∈ S.A, S.dm x) + 12 * (∑ x ∈ S.A, S.am x) := rfl
  have e2 : S.val6 = S.A.card + 3 * S.W.card +
      6 * (∑ x ∈ S.A, S.dm x) + 12 * (∑ x ∈ S.A, S.am x) := rfl
  rw [e1, e2, e]

/-! ## Sums over all darts -/

/-- a sum over all darts, the six darts written out -/
theorem Six.sum (H : S.Six s) (f : D → ℝ) :
    ∑ x ∈ S.A, f x = ∑ x ∈ S.A \ (S.tri s ∪ S.tri (S.lk s)), f x +
      ((f s + (f (S.nx s) + f (S.pv s))) +
        (f (S.lk s) + (f (S.nx (S.lk s)) + f (S.pv (S.lk s))))) := by
  have m1 : s ∉ ({S.nx s, S.pv s} : Finset D) := by
    intro m
    rcases Finset.mem_insert.1 m with e | e
    · exact H.sa e
    · exact H.sb (Finset.mem_singleton.1 e)
  have m2 : S.lk s ∉ ({S.nx (S.lk s), S.pv (S.lk s)} : Finset D) := by
    intro m
    rcases Finset.mem_insert.1 m with e | e
    · exact H.tc e
    · exact H.te (Finset.mem_singleton.1 e)
  have k1 : ∑ x ∈ S.tri s, f x = f s + (f (S.nx s) + f (S.pv s)) := by
    change ∑ x ∈ ({s, S.nx s, S.pv s} : Finset D), f x = f s + (f (S.nx s) + f (S.pv s))
    rw [Finset.sum_insert m1, Finset.sum_pair H.ab]
  have k2 : ∑ x ∈ S.tri (S.lk s), f x =
      f (S.lk s) + (f (S.nx (S.lk s)) + f (S.pv (S.lk s))) := by
    change ∑ x ∈ ({S.lk s, S.nx (S.lk s), S.pv (S.lk s)} : Finset D), f x =
      f (S.lk s) + (f (S.nx (S.lk s)) + f (S.pv (S.lk s)))
    rw [Finset.sum_insert m2, Finset.sum_pair H.ce]
  have sub : S.tri s ∪ S.tri (S.lk s) ⊆ S.A := by
    intro y hy
    rcases Finset.mem_union.1 hy with m | m
    · rcases mem_tri.1 m with e | e | e
      · rw [e]; exact H.sA
      · rw [e]; exact H.aA
      · rw [e]; exact H.bA
    · rcases mem_tri.1 m with e | e | e
      · rw [e]; exact H.tA
      · rw [e]; exact H.cA
      · rw [e]; exact H.eA
  have dis : Disjoint (S.tri s) (S.tri (S.lk s)) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    rcases mem_tri.1 hy with e | e | e
    · rcases mem_tri.1 hy' with e' | e' | e'
      · exact H.st (e.symm.trans e')
      · exact H.sc (e.symm.trans e')
      · exact H.se (e.symm.trans e')
    · rcases mem_tri.1 hy' with e' | e' | e'
      · exact H.ta (e'.symm.trans e)
      · exact H.ac (e.symm.trans e')
      · exact H.ae (e.symm.trans e')
    · rcases mem_tri.1 hy' with e' | e' | e'
      · exact H.tb (e'.symm.trans e)
      · exact H.bc (e.symm.trans e')
      · exact H.be (e.symm.trans e')
  have k3 := Finset.sum_sdiff sub (f := f)
  rw [Finset.sum_union dis, k1, k2] at k3
  exact k3.symm

/-- the twelve terms of `flip_weight`; `f` are the new ones, `g` the values at the vertices -/
theorem weight_aux {αs αa αb αt αc αe z gs ga gb gt gc ge fs fa fb ft fc fe fp fq : ℝ}
    (hs : gc = gs) (ht : gt = ga) (hpq : fp + fq = fs + ft)
    (vp : fp = (1 - (αs + αc) - z) * ge) (vq : fq = (αb - z) * gb)
    (va : fa = (αa + αt) * ga) (vb : fb = z * gb) (vc : fc = (αs + αc) * gc)
    (ve : fe = (αe - (1 - (αs + αc) - z)) * ge) :
    (fs + (fa + fb)) + (ft + (fc + fe)) =
      (αs * gs + (αa * ga + αb * gb)) + (αt * gt + (αc * gc + αe * ge)) := by
  have e1 : (fs + (fa + fb)) + (ft + (fc + fe)) = (fs + ft) + fa + fb + fc + fe := by ring
  rw [e1, ← hpq, vp, vq, va, vb, vc, ve, hs, ht]
  ring

/-- **A flip moves angles from dart to dart, but not from vertex to vertex**: for every function `g`
on the vertices, the sum of angle times `g` stays the same. The link need not be flippable for
this. -/
theorem flip_weight (h : S.Glued) (hs : S.Link s) (hne : S.lk s ∉ S.tri s) (g : V → ℝ) :
    ∑ x ∈ S.A, (S.flip r s).ang x * g ((S.flip r s).org x) =
      ∑ x ∈ S.A, S.ang x * g (S.org x) := by
  have H := h.six hs hne
  -- outside the six darts nothing changes
  have k0 : ∑ x ∈ S.A \ (S.tri s ∪ S.tri (S.lk s)),
        (S.flip r s).ang x * g ((S.flip r s).org x) =
      ∑ x ∈ S.A \ (S.tri s ∪ S.tri (S.lk s)), S.ang x * g (S.org x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have h2 := (Finset.mem_sdiff.1 hx).2
    have o1 : x ∉ S.tri s := fun m => h2 (Finset.mem_union.2 (Or.inl m))
    have o2 : x ∉ S.tri (S.lk s) := fun m => h2 (Finset.mem_union.2 (Or.inr m))
    rw [flip_ang_out o1 o2, flip_org_out (ne_of_not_mem_tri o1).1 (ne_of_not_mem_tri o2).1]
  -- the new values
  have vp : (S.flip r s).ang (S.s1 r s) * g ((S.flip r s).org (S.s1 r s)) =
      (1 - (S.ang s + S.ang (S.nx (S.lk s))) - S.gz r s) * g (S.org (S.pv (S.lk s))) := by
    rw [flip_ang_p H, flip_org_p H]
  have vq : (S.flip r s).ang (S.s2 r s) * g ((S.flip r s).org (S.s2 r s)) =
      (S.ang (S.pv s) - S.gz r s) * g (S.org (S.pv s)) := by
    rw [flip_ang_q H, flip_org_q H]
  have va : (S.flip r s).ang (S.nx s) * g ((S.flip r s).org (S.nx s)) =
      (S.ang (S.nx s) + S.ang (S.lk s)) * g (S.org (S.nx s)) := by
    rw [flip_ang_a H, flip_org_a H]
  have vb : (S.flip r s).ang (S.pv s) * g ((S.flip r s).org (S.pv s)) =
      S.gz r s * g (S.org (S.pv s)) := by
    rw [flip_ang_b H, flip_org_b H]
  have vc : (S.flip r s).ang (S.nx (S.lk s)) * g ((S.flip r s).org (S.nx (S.lk s))) =
      (S.ang s + S.ang (S.nx (S.lk s))) * g (S.org (S.nx (S.lk s))) := by
    rw [flip_ang_c H, flip_org_c H]
  have ve : (S.flip r s).ang (S.pv (S.lk s)) * g ((S.flip r s).org (S.pv (S.lk s))) =
      (S.ang (S.pv (S.lk s)) - (1 - (S.ang s + S.ang (S.nx (S.lk s))) - S.gz r s)) *
        g (S.org (S.pv (S.lk s))) := by
    rw [flip_ang_e H, flip_org_e H]
  -- `p`, `q` are `s`, `t` in some order
  have hpq : (S.flip r s).ang (S.s1 r s) * g ((S.flip r s).org (S.s1 r s)) +
        (S.flip r s).ang (S.s2 r s) * g ((S.flip r s).org (S.s2 r s)) =
      (S.flip r s).ang s * g ((S.flip r s).org s) +
        (S.flip r s).ang (S.lk s) * g ((S.flip r s).org (S.lk s)) :=
    S.sum_s12 r s fun x => (S.flip r s).ang x * g ((S.flip r s).org x)
  have k1 := weight_aux (congrArg g H.orgs) (congrArg g H.orgt) hpq vp vq va vb vc ve
  exact (H.sum fun x => (S.flip r s).ang x * g ((S.flip r s).org x)).trans
    ((congrArg₂ (fun u v : ℝ => u + v) k0 k1).trans
      (H.sum fun x => S.ang x * g (S.org x)).symm)

omit [DecidableEq D] in
/-- `tot` as a sum over all darts -/
theorem tot_eq_weight [DecidableEq V] (S : Reg D V) (v : V) :
    S.tot v = ∑ x ∈ S.A, S.ang x * (if S.org x = v then (1 : ℝ) else 0) := by
  classical
  rw [tot_eq S v, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases e : S.org x = v
  · rw [ite_eq_left e, ite_eq_left e, mul_one]
  · rw [ite_eq_right e, ite_eq_right e, mul_zero]

/-- Compute the angle sum at a vertex by weighting its incident darts. -/
theorem flip_tot_aux (h : S.Glued) (hs : S.Link s) (hne : S.lk s ∉ S.tri s)
    (v : V) : (S.flip r s).tot v = S.tot v := by
  classical
  have k : ∑ x ∈ S.A, (S.flip r s).ang x * (if (S.flip r s).org x = v then (1 : ℝ) else 0) =
      ∑ x ∈ S.A, S.ang x * (if S.org x = v then (1 : ℝ) else 0) :=
    flip_weight h hs hne fun u => if u = v then (1 : ℝ) else 0
  exact (tot_eq_weight (S.flip r s) v).trans (k.trans (tot_eq_weight S v).symm)

/-- **The angle at every vertex stays the same** -/
theorem flip_tot (h : S.Glued) (hs : S.Link s) (hne : S.lk s ∉ S.tri s) (v : V) :
    (S.flip r s).tot v = S.tot v :=
  flip_tot_aux h hs hne v

/-- `exc` as a sum over all darts, minus the walls of the curve -/
theorem exc_eq_weight (S : Reg D V) (ln : V → ℕ) (i : ℕ) :
    S.exc ln i = ∑ x ∈ S.A, S.ang x * (if ln (S.org x) = i then (1 : ℝ) else 0) -
      ∑ x ∈ S.A, (if S.Link x then (0 : ℝ) else if ln (S.org x) = i then 1 else 0) := by
  -- the sum over the darts of the curve, as a sum over all darts
  have k : S.exc ln i = ∑ x ∈ S.A,
      if ln (S.org x) = i then (S.ang x - if S.Link x then (0 : ℝ) else 1) else 0 := by
    unfold exc
    exact Finset.sum_filter _ _
  -- dart by dart
  have k1 : ∑ x ∈ S.A,
        (if ln (S.org x) = i then (S.ang x - if S.Link x then (0 : ℝ) else 1) else 0) =
      ∑ x ∈ S.A, (S.ang x * (if ln (S.org x) = i then (1 : ℝ) else 0) -
        (if S.Link x then (0 : ℝ) else if ln (S.org x) = i then 1 else 0)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases e : ln (S.org x) = i
    · by_cases l : S.Link x
      · simp [e, l]
      · simp [e, l]
    · by_cases l : S.Link x
      · simp [e, l]
      · simp [e, l]
  have k2 : ∑ x ∈ S.A, (S.ang x * (if ln (S.org x) = i then (1 : ℝ) else 0) -
        (if S.Link x then (0 : ℝ) else if ln (S.org x) = i then 1 else 0)) =
      ∑ x ∈ S.A, S.ang x * (if ln (S.org x) = i then (1 : ℝ) else 0) -
        ∑ x ∈ S.A, (if S.Link x then (0 : ℝ) else if ln (S.org x) = i then 1 else 0) :=
    Finset.sum_sub_distrib _ _
  exact k.trans (k1.trans k2)

/-- the turning of every boundary curve stays the same -/
theorem flip_exc (h : S.Glued) (hs : S.Link s) (hne : S.lk s ∉ S.tri s) (ln : V → ℕ) (i : ℕ) :
    (S.flip r s).exc ln i = S.exc ln i := by
  have H := h.six hs hne
  have k1 : ∑ x ∈ S.A, (S.flip r s).ang x *
        (if ln ((S.flip r s).org x) = i then (1 : ℝ) else 0) =
      ∑ x ∈ S.A, S.ang x * (if ln (S.org x) = i then (1 : ℝ) else 0) :=
    flip_weight h hs hne fun u => if ln u = i then (1 : ℝ) else 0
  have k2 : ∑ x ∈ S.A, (if (S.flip r s).Link x then (0 : ℝ) else
        if ln ((S.flip r s).org x) = i then 1 else 0) =
      ∑ x ∈ S.A, (if S.Link x then (0 : ℝ) else if ln (S.org x) = i then 1 else 0) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    by_cases l : S.Link x
    · have l' : (S.flip r s).Link x := l
      exact (ite_eq_left l').trans (ite_eq_left l).symm
    · have l' : ¬ (S.flip r s).Link x := l
      obtain ⟨x1, x2⟩ := H.wall_ne ⟨hx, l⟩
      have e : (if ln ((S.flip r s).org x) = i then (1 : ℝ) else 0) =
          if ln (S.org x) = i then 1 else 0 := by
        rw [flip_org_out x1 x2]
      exact (ite_eq_right l').trans (e.trans (ite_eq_right l).symm)
  exact (exc_eq_weight (S.flip r s) ln i).trans
    ((congrArg₂ (fun u v : ℝ => u - v) k1 k2).trans (exc_eq_weight S ln i).symm)

/-- the vertices stay the same -/
theorem flip_names (h : S.Glued) (hs : S.Link s) (hne : S.lk s ∉ S.tri s) (P : V → Prop) :
    (∃ x ∈ S.A, P ((S.flip r s).org x)) ↔ ∃ x ∈ S.A, P (S.org x) := by
  have H := h.six hs hne
  constructor
  · rintro ⟨x, hx, k⟩
    by_cases e1 : x = S.s1 r s
    · rw [e1, flip_org_p H] at k
      exact ⟨_, H.eA, k⟩
    · by_cases e2 : x = S.s2 r s
      · rw [e2, flip_org_q H] at k
        exact ⟨_, H.bA, k⟩
      · obtain ⟨x1, x2⟩ := ne_of_ne_s12 e1 e2
        rw [flip_org_out x1 x2] at k
        exact ⟨x, hx, k⟩
  · rintro ⟨x, hx, k⟩
    by_cases e1 : x = s
    · rw [e1] at k
      refine ⟨S.nx (S.lk s), H.cA, ?_⟩
      rw [flip_org_c H, H.orgs]
      exact k
    · by_cases e2 : x = S.lk s
      · rw [e2] at k
        refine ⟨S.nx s, H.aA, ?_⟩
        rw [flip_org_a H, ← H.orgt]
        exact k
      · refine ⟨x, hx, ?_⟩
        rw [flip_org_out e1 e2]
        exact k

/-- the boundary curves stay the same -/
theorem flip_labels (h : S.Glued) (hs : S.Link s) (hne : S.lk s ∉ S.tri s) (ln : V → ℕ) :
    (S.flip r s).labels ln = S.labels ln := by
  ext i
  rw [mem_labels, mem_labels]
  exact flip_names h hs hne fun v => ln v = i

/-! ## Closed sets of triangles -/

/-- a set that is closed after the flip was closed before: `s` and `lk s` stay together -/
theorem closed_of_flip (H : S.Six s) (hB : (S.flip r s).Closed B) : S.Closed B := by
  have hA : B ⊆ S.A := hB.1.1
  have hn : ∀ x ∈ B, (S.flip r s).nx x ∈ B := hB.1.2
  have hl : ∀ x ∈ B, S.Link x → S.lk x ∈ B := hB.2
  have st : s ∈ B → S.lk s ∈ B := fun m => hl s m H.links
  have ts : S.lk s ∈ B → s ∈ B := fun m => by
    have k : S.lk (S.lk s) ∈ B := hl _ m H.linkt
    rw [H.lkt] at k
    exact k
  obtain ⟨P, Q⟩ := s12_mem st ts r
  -- the two new triangles
  have cp : S.nx (S.lk s) ∈ B → S.s1 r s ∈ B := fun m => by
    have k := hn _ m
    rw [flip_nx_c H] at k
    exact k
  have pb : S.s1 r s ∈ B → S.pv s ∈ B := fun m => by
    have k := hn _ m
    rw [flip_nx_p H] at k
    exact k
  have bc : S.pv s ∈ B → S.nx (S.lk s) ∈ B := fun m => by
    have k := hn _ m
    rw [flip_nx_b H] at k
    exact k
  have aq : S.nx s ∈ B → S.s2 r s ∈ B := fun m => by
    have k := hn _ m
    rw [flip_nx_a H] at k
    exact k
  have qe : S.s2 r s ∈ B → S.pv (S.lk s) ∈ B := fun m => by
    have k := hn _ m
    rw [flip_nx_q H] at k
    exact k
  have ea : S.pv (S.lk s) ∈ B → S.nx s ∈ B := fun m => by
    have k := hn _ m
    rw [flip_nx_e H] at k
    exact k
  have four : s ∈ B →
      S.nx s ∈ B ∧ S.pv s ∈ B ∧ S.nx (S.lk s) ∈ B ∧ S.pv (S.lk s) ∈ B := fun m => by
    have mb := pb (P.2 m)
    have me := qe (Q.2 m)
    exact ⟨ea me, mb, bc mb, me⟩
  have hn' : ∀ x ∈ B, S.nx x ∈ B := by
    intro x hx
    rcases S.flip_cases r s x with rfl | rfl | rfl | rfl | rfl | rfl | ⟨o1, o2⟩
    · exact (four (P.1 (cp hx))).2.2.2
    · have m := four (P.1 hx)
      rcases S.s1_s2 r s with ⟨e, _⟩ | ⟨e, _⟩
      · rw [e]; exact m.1
      · rw [e]; exact m.2.2.1
    · rw [H.nxb]; exact P.1 (cp (bc hx))
    · exact (four (Q.1 (aq hx))).2.1
    · have m := four (Q.1 hx)
      rcases S.s1_s2 r s with ⟨_, e⟩ | ⟨_, e⟩
      · rw [e]; exact m.2.2.1
      · rw [e]; exact m.1
    · rw [H.nxe]; exact st (Q.1 (aq (ea hx)))
    · have k := hn x hx
      rw [flip_nx_out o1 o2] at k
      exact k
  exact ⟨⟨hA, hn'⟩, hl⟩

/-- a set that is closed before the flip is closed after it -/
theorem Closed.flip (hB : S.Closed B) (H : S.Six s) : (S.flip r s).Closed B := by
  have hA : B ⊆ S.A := hB.1.1
  have hn : ∀ x ∈ B, S.nx x ∈ B := hB.1.2
  have hl : ∀ x ∈ B, S.Link x → S.lk x ∈ B := hB.2
  have st : s ∈ B → S.lk s ∈ B := fun m => hl s m H.links
  have ts : S.lk s ∈ B → s ∈ B := fun m => by
    have k : S.lk (S.lk s) ∈ B := hl _ m H.linkt
    rw [H.lkt] at k
    exact k
  obtain ⟨P, Q⟩ := s12_mem st ts r
  -- the two old triangles
  have bs : S.pv s ∈ B → s ∈ B := fun m => by
    have k := hn _ m
    rw [H.nxb] at k
    exact k
  have es : S.pv (S.lk s) ∈ B → s ∈ B := fun m => by
    have k := hn _ m
    rw [H.nxe] at k
    exact ts k
  have ab : S.nx s ∈ B → S.pv s ∈ B := fun m => hn _ m
  have ce : S.nx (S.lk s) ∈ B → S.pv (S.lk s) ∈ B := fun m => hn _ m
  have hn' : ∀ x ∈ B, (S.flip r s).nx x ∈ B := by
    intro x hx
    rcases S.flip_cases r s x with rfl | rfl | rfl | rfl | rfl | rfl | ⟨o1, o2⟩
    · rw [flip_nx_c H]; exact P.2 (es (ce hx))
    · rw [flip_nx_p H]; exact ab (hn s (P.1 hx))
    · rw [flip_nx_b H]; exact hn _ (st (bs hx))
    · rw [flip_nx_a H]; exact Q.2 (bs (ab hx))
    · rw [flip_nx_q H]; exact ce (hn _ (st (Q.1 hx)))
    · rw [flip_nx_e H]; exact hn s (es hx)
    · rw [flip_nx_out o1 o2]; exact hn x hx
  exact ⟨⟨hA, hn'⟩, hl⟩

/-- the closed sets, and so the components, are the same before and after a flip -/
theorem flip_closed (h : S.Glued) (hs : S.Link s) (hne : S.lk s ∉ S.tri s) :
    (S.flip r s).Closed B ↔ S.Closed B :=
  ⟨closed_of_flip (h.six hs hne), fun hB => hB.flip (h.six hs hne)⟩

/-- a flip keeps a region connected -/
theorem Conn.flip (hc : S.Conn) (h : S.Glued) (hs : S.Link s) (hne : S.lk s ∉ S.tri s) :
    (S.flip r s).Conn :=
  ⟨hc.1, fun B hB hn => hc.2 B (closed_of_flip (h.six hs hne) hB) hn⟩

/-! ## Angles -/

omit [DecidableEq D] in
/-- a flippable link is reflex at neither end, in numbers -/
theorem Flp.lt (hf : S.Flp s) (h : S.Glued) :
    S.ang s + S.ang (S.nx (S.lk s)) < 1 ∧ S.ang (S.nx s) + S.ang (S.lk s) < 1 := by
  classical
  obtain ⟨l, m1, m2⟩ := hf
  have lkt : S.lk (S.lk s) = s := h.lk2 s l.1
  have l2 : S.Link (S.lk s) := ⟨l.2.1, by rw [lkt]; exact l.1, by rw [lkt]; exact l.2.2.symm⟩
  constructor
  · exact not_le.1 fun k => m1 ⟨l, k⟩
  · refine not_le.1 fun k => m2 ⟨l2, ?_⟩
    rw [lkt]
    linarith

omit [DecidableEq D] in
/-- what `Rule.good` says about the flip of `s` -/
theorem flip_gz (h : S.Glued) (H : S.Six s) (hf : S.Flp s) (hp : ∀ x ∈ S.A, 0 < S.ang x)
    (h1 : ∀ x ∈ S.A, S.ang x + S.ang (S.nx x) + S.ang (S.pv x) = 1) :
    0 < S.gz r s ∧ S.gz r s < S.ang (S.pv s) ∧
      0 < 1 - (S.ang s + S.ang (S.nx (S.lk s))) - S.gz r s ∧
      1 - (S.ang s + S.ang (S.nx (S.lk s))) - S.gz r s < S.ang (S.pv (S.lk s)) := by
  classical
  obtain ⟨f1, f2⟩ := hf.lt h
  have ps := hp _ H.sA
  have pa := hp _ H.aA
  have pb := hp _ H.bA
  have pt := hp _ H.tA
  have pc := hp _ H.cA
  have pe := hp _ H.eA
  have e1 := h1 _ H.sA
  have e2 := h1 _ H.tA
  have q1 : S.ang s + S.ang (S.nx s) < 1 := by linarith
  have q2 : S.ang (S.nx (S.lk s)) + S.ang (S.lk s) < 1 := by linarith
  have g := r.good (S.org s) (S.dst s) (S.org (S.pv s)) (S.org (S.pv (S.lk s)))
    (S.ang s) (S.ang (S.nx s)) (S.ang (S.nx (S.lk s))) (S.ang (S.lk s)) ps pa pc pt q1 q2 f1 f2
  have g1 : 0 < S.gz r s := g.1
  have g2 : S.gz r s < 1 - S.ang s - S.ang (S.nx s) := g.2.1
  have g3 : 0 < 1 - (S.ang s + S.ang (S.nx (S.lk s))) - S.gz r s := g.2.2.1
  have g4 : 1 - (S.ang s + S.ang (S.nx (S.lk s))) - S.gz r s <
      1 - S.ang (S.nx (S.lk s)) - S.ang (S.lk s) := g.2.2.2
  refine ⟨g1, ?_, g3, ?_⟩
  · linarith
  · linarith

/-- all angles stay positive -/
theorem flip_pos (h : S.Glued) (H : S.Six s) (hf : S.Flp s) (hp : ∀ x ∈ S.A, 0 < S.ang x)
    (h1 : ∀ x ∈ S.A, S.ang x + S.ang (S.nx x) + S.ang (S.pv x) = 1) (hx : x ∈ S.A) :
    0 < (S.flip r s).ang x := by
  obtain ⟨g1, g2, g3, g4⟩ := flip_gz (r := r) h H hf hp h1
  rcases S.flip_cases r s x with rfl | rfl | rfl | rfl | rfl | rfl | ⟨o1, o2⟩
  · have k1 := hp _ H.sA
    have k2 := hp _ H.cA
    rw [flip_ang_c H]
    linarith
  · rw [flip_ang_p H]; exact g3
  · rw [flip_ang_b H]; exact g1
  · have k1 := hp _ H.aA
    have k2 := hp _ H.tA
    rw [flip_ang_a H]
    linarith
  · rw [flip_ang_q H]
    linarith
  · rw [flip_ang_e H]
    linarith
  · rw [flip_ang_out o1 o2]; exact hp x hx

/-- the angles of a triangle still add up to 1 (180 degrees) -/
theorem flip_sum1 (h : S.Glued) (H : S.Six s)
    (h1 : ∀ x ∈ S.A, S.ang x + S.ang (S.nx x) + S.ang (S.pv x) = 1) (hx : x ∈ S.A) :
    (S.flip r s).ang x + (S.flip r s).ang ((S.flip r s).nx x) +
      (S.flip r s).ang ((S.flip r s).pv x) = 1 := by
  have e1 := h1 _ H.sA
  have e2 := h1 _ H.tA
  rcases S.flip_cases r s x with rfl | rfl | rfl | rfl | rfl | rfl | ⟨o1, o2⟩
  · rw [flip_nx_c H, flip_pv_c H, flip_ang_c H, flip_ang_p H, flip_ang_b H]
    ring
  · rw [flip_nx_p H, flip_pv_p H, flip_ang_p H, flip_ang_b H, flip_ang_c H]
    ring
  · rw [flip_nx_b H, flip_pv_b H, flip_ang_b H, flip_ang_c H, flip_ang_p H]
    ring
  · rw [flip_nx_a H, flip_pv_a H, flip_ang_a H, flip_ang_q H, flip_ang_e H]
    linarith
  · rw [flip_nx_q H, flip_pv_q H, flip_ang_q H, flip_ang_e H, flip_ang_a H]
    linarith
  · rw [flip_nx_e H, flip_pv_e H, flip_ang_e H, flip_ang_a H, flip_ang_q H]
    linarith
  · have h3 : S.nx x ∉ S.tri s := h.nx_not_mem_tri H.sA hx o1
    have h4 : S.nx x ∉ S.tri (S.lk s) := h.nx_not_mem_tri H.tA hx o2
    have h5 : S.pv x ∉ S.tri s := h.nx_not_mem_tri H.sA (h.nxA x hx) h3
    have h6 : S.pv x ∉ S.tri (S.lk s) := h.nx_not_mem_tri H.tA (h.nxA x hx) h4
    rw [flip_nx_out o1 o2, flip_pv_out h H hx o1 o2, flip_ang_out o1 o2, flip_ang_out h3 h4,
      flip_ang_out h5 h6]
    exact h1 x hx

/-! ## A flip of a complex -/

/-- the result of a flip is a complex with the same curves and the same outer curve, here with `hne`
as a hypothesis -/
theorem Piece.flip_of {ln : V → ℕ} {o : ℕ} (h : S.Piece ln o) (hf : S.Flp s)
    (hne : S.lk s ∉ S.tri s) : (S.flip r s).Piece ln o := by
  have hg : S.Glued := h.toGlued
  have hs : S.Link s := hf.1
  have H := hg.six hs hne
  have wall' : ∀ x, (S.flip r s).Wall x →
      ln ((S.flip r s).dst x) = ln ((S.flip r s).org x) := by
    intro x hx
    have hw : S.Wall x := hx
    obtain ⟨e1, e2⟩ := flip_wall (r := r) hg hs hne hw
    rw [e1, e2]
    exact h.wall x hw
  have flat' : (S.flip r s).A.card + 12 ≤
      6 * ((S.flip r s).labels ln).card + 3 * (S.flip r s).W.card := by
    rw [flip_labels hg hs hne ln, flip_W]
    exact h.flat
  have lt2' : ∀ v, (S.flip r s).tot v < 2 := by
    intro v
    rw [flip_tot hg hs hne v]
    exact h.lt2 v
  have hole' : ∀ i ∈ (S.flip r s).labels ln, i ≠ o → 2 ≤ (S.flip r s).exc ln i := by
    intro i hi hio
    rw [flip_labels hg hs hne ln] at hi
    rw [flip_exc hg hs hne ln i]
    exact h.hole i hi hio
  have glued' : (S.flip r s).Glued := hg.flip hs hne
  have conn' : (S.flip r s).Conn := h.conn.flip hg hs hne
  have pos' : ∀ x ∈ S.A, 0 < (S.flip r s).ang x :=
    fun x hx => flip_pos hg H hf h.pos h.sum1 hx
  have sum1' : ∀ x ∈ S.A, (S.flip r s).ang x + (S.flip r s).ang ((S.flip r s).nx x) +
      (S.flip r s).ang ((S.flip r s).pv x) = 1 :=
    fun x hx => flip_sum1 hg H h.sum1 hx
  exact
    { toGlued := glued'
      conn := conn'
      wall := wall'
      flat := flat'
      pos := pos'
      sum1 := sum1'
      lt2 := lt2'
      hole := hole' }

/-- a flip keeps `Exact`, here with `hne` as a hypothesis: every wall starts where it started -/
theorem Exact.flip_of (he : S.Exact) (h : S.Glued) (hs : S.Link s) (hne : S.lk s ∉ S.tri s) :
    (S.flip r s).Exact := by
  intro x y hx hy e
  have hx' : S.Wall x := hx
  have hy' : S.Wall y := hy
  have e1 := (flip_wall (r := r) h hs hne hx').1
  have e2 := (flip_wall (r := r) h hs hne hy').1
  exact he x y hx' hy' (e1.symm.trans (e.trans e2))

/-! ## The same without the hypothesis `hne` -/

/-- a flip keeps the components -/
theorem flip_cmp (h : S.Glued) (hs : S.Link s) (hne : S.lk s ∉ S.tri s) (x : D) :
    (S.flip r s).cmp x = S.cmp x := by
  ext z
  constructor
  · intro hz
    obtain ⟨m, k⟩ := (mem_cmp (S := S.flip r s)).1 hz
    exact (mem_cmp (S := S)).2
      ⟨m, fun C hC hx => k C ((flip_closed (r := r) h hs hne).2 hC) hx⟩
  · intro hz
    obtain ⟨m, k⟩ := (mem_cmp (S := S)).1 hz
    exact (mem_cmp (S := S.flip r s)).2
      ⟨m, fun C hC hx => k C ((flip_closed (r := r) h hs hne).1 hC) hx⟩

/-- in a complex, the six darts at a link are always different -/
theorem Piece.six {ln : V → ℕ} {o : ℕ} (h : S.Piece ln o) (hs : S.Link s) : S.Six s :=
  h.toGlued.six hs (h.lk_not_mem_tri hs)

theorem Piece.flip {ln : V → ℕ} {o : ℕ} (h : S.Piece ln o) (hf : S.Flp s) :
    (S.flip r s).Piece ln o :=
  h.flip_of hf (h.lk_not_mem_tri hf.1)

theorem OK.flip (h : S.OK) (hf : S.Flp s) : (S.flip r s).OK := by
  obtain ⟨ln, o, hp⟩ := h
  exact ⟨ln, o, hp.flip hf⟩

theorem Exact.flip {ln : V → ℕ} {o : ℕ} (he : S.Exact) (h : S.Piece ln o) (hf : S.Flp s) :
    (S.flip r s).Exact :=
  he.flip_of h.toGlued hf.1 (h.lk_not_mem_tri hf.1)

end Reg

end VertexGuards
