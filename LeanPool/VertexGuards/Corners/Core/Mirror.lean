/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Flip
public import LeanPool.VertexGuards.Corners.Core.Row
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The mirror image

Many cases of the proof come in two forms that are mirror images of each other; the paper then says
"by symmetry". This file defines the mirror image `S.mir` of a region and shows that everything in
the statement of Theorem 2.8 is carried over: complexes (`Piece.mir`), good sets
(`Good.mir`), flips (`mir_flip`, `Reach.mir`), and the theorem itself (`Kf.of_mir`). The mirror
image of a flip is a flip with a mirrored rule for the new angles; this is one reason why the
theorem is stated for every `Rule`.

**The definition.** In the mirror every triangle is run through the other way: `nx` becomes `pv`,
`org` becomes `dst`, `ang` and `am` are read at `nx x`; `lk` and `dm` stay. This is done only where
`nx (nx (nx x)) = x`; the other darts, which are never in use, keep their values (`inv3`, `tw3`). So
the following are equations between regions, not only on the darts in use: `S.mir.mir = S`
(`mir_mir`), `(S.flip r s).mir = S.mir.flip r.mir s` (`mir_flip`), `(S.res B).mir = S.mir.res B`
(`mir_res`). For the values on the darts in use see `mir_nx`, `mir_org`, `mir_ang`, `mir_am`.

**Demands at vertices.** Such a demand is written on a wall that starts at the vertex. In the mirror
it can come to stand on a link, so the lemmas about complexes and flips have the hypothesis
`ha : ∀ x ∈ S.A, S.am x = 0`: no vertex carries a demand. The smallest counterexample satisfies it,
by Lemma 4.4. -/

@[expose] public section

noncomputable section

namespace VertexGuards

/-! ## The mirrored rule -/

/-- the bounds for the mirrored angle are the bounds for the old one, read the other way -/
theorem mir_good {x₁ y₁ x₂ y₂ g : ℝ} (g1 : 0 < g) (g2 : g < 1 - y₁ - x₁)
    (g3 : 0 < 1 - (y₁ + y₂) - g) (g4 : 1 - (y₁ + y₂) - g < 1 - y₂ - x₂) :
    0 < 1 - x₁ - y₁ - g ∧ 1 - x₁ - y₁ - g < 1 - x₁ - y₁ ∧
      0 < 1 - (x₁ + x₂) - (1 - x₁ - y₁ - g) ∧
      1 - (x₁ + x₂) - (1 - x₁ - y₁ - g) < 1 - x₂ - y₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith

/-- the mirrored rule: `x` and `y` change places, and so do the darts `w → z` and `z → w` -/
def Rule.mir {V : Type} (r : Rule V) : Rule V where
  cut := fun x y z w x₁ y₁ x₂ y₂ => 1 - x₁ - y₁ - r.cut y x z w y₁ x₁ y₂ x₂
  sw := fun x y z w x₁ y₁ x₂ y₂ => !r.sw y x z w y₁ x₁ y₂ x₂
  good := by
    intro x y z w x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ h1 h2 h3 h4
    have k1 : y₁ + x₁ < 1 := by linarith
    have k2 : y₂ + x₂ < 1 := by linarith
    obtain ⟨g1, g2, g3, g4⟩ := r.good y x z w y₁ x₁ y₂ x₂ hy₁ hx₁ hy₂ hx₂ k1 k2 h4 h3
    exact mir_good g1 g2 g3 g4

theorem Rule.eq_of {V : Type} {r r' : Rule V} (h1 : r.cut = r'.cut) (h2 : r.sw = r'.sw) :
    r = r' := by
  obtain ⟨c, w, g⟩ := r
  obtain ⟨c', w', g'⟩ := r'
  have k1 : c = c' := h1
  have k2 : w = w' := h2
  subst k1
  subst k2
  rfl

theorem Rule.mir_mir {V : Type} (r : Rule V) : r.mir.mir = r := by
  have k1 : r.mir.mir.cut = r.cut := by
    funext x y z w x₁ y₁ x₂ y₂
    change 1 - x₁ - y₁ - (1 - y₁ - x₁ - r.cut x y z w x₁ y₁ x₂ y₂) = r.cut x y z w x₁ y₁ x₂ y₂
    ring
  have k2 : r.mir.mir.sw = r.sw := by
    funext x y z w x₁ y₁ x₂ y₂
    change (!(!r.sw x y z w x₁ y₁ x₂ y₂)) = r.sw x y z w x₁ y₁ x₂ y₂
    exact Bool.not_not _
  exact Rule.eq_of k1 k2

/-! ## Cycles of three, run through the other way

A dart `x` lies on a cycle of three if `n (n (n x)) = x`. -/
section Cycles
variable {D α : Type} [DecidableEq D] {n n' : D → D} {f f' : D → α} {x : D} {A : Finset D}

/-- run through the cycles of three the other way; nothing changes elsewhere -/
def inv3 (n : D → D) (x : D) : D := if n (n (n x)) = x then n (n x) else n x

/-- read `f` at the next dart, on the cycles of three -/
def tw3 (n : D → D) (f : D → α) (x : D) : α := if n (n (n x)) = x then f (n x) else f x

theorem inv3_of (e : n (n (n x)) = x) : inv3 n x = n (n x) := by
  unfold inv3
  exact ite_eq_left e

theorem inv3_ne (e : ¬ n (n (n x)) = x) : inv3 n x = n x := by
  unfold inv3
  exact ite_eq_right e

theorem tw3_of (e : n (n (n x)) = x) : tw3 n f x = f (n x) := by
  unfold tw3
  exact ite_eq_left e

theorem tw3_ne (e : ¬ n (n (n x)) = x) : tw3 n f x = f x := by
  unfold tw3
  exact ite_eq_right e

/-- the three values on a cycle of three -/
theorem inv3_cyc (e : n (n (n x)) = x) :
    inv3 n x = n (n x) ∧ inv3 n (n (n x)) = n x ∧ inv3 n (n x) = x := by
  have e1 : n (n (n (n x))) = n x := congrArg n e
  have e2 : n (n (n (n (n x)))) = n (n x) := congrArg n e1
  exact ⟨inv3_of e, (inv3_of e2).trans e1, (inv3_of e1).trans e⟩

/-- no new cycles of three -/
theorem cyc_of_inv3 (h : inv3 n (inv3 n (inv3 n x)) = x) : n (n (n x)) = x := by
  by_contra c0
  rw [inv3_ne (n := n) (x := x) c0] at h
  by_cases c1 : n (n (n (n x))) = n x
  · obtain ⟨k1, k2, _⟩ := inv3_cyc (n := n) (x := n x) c1
    rw [k1, k2] at h
    have a1 : n (n (n (n x))) = n (n x) := congrArg (fun u => n (n u)) h
    have a2 : n x = x := c1.symm.trans (a1.trans h)
    have a3 : n (n (n x)) = n x := congrArg n h
    exact c0 (a3.trans a2)
  · rw [inv3_ne (n := n) (x := n x) c1] at h
    by_cases c2 : n (n (n (n (n x)))) = n (n x)
    · rw [inv3_of (n := n) (x := n (n x)) c2] at h
      have a1 : n (n (n (n (n x)))) = n x := congrArg n h
      have a2 : n (n x) = n x := c2.symm.trans a1
      have a3 : n (n (n x)) = n (n x) := congrArg n a2
      have a4 : n (n (n (n x))) = n (n (n x)) := congrArg n a3
      exact c1 (a4.trans (a3.trans a2))
    · rw [inv3_ne (n := n) (x := n (n x)) c2] at h
      exact c0 h

/-- twice the other way is the old way -/
theorem inv3_inv3 (n : D → D) (x : D) : inv3 (inv3 n) x = n x := by
  by_cases e : n (n (n x)) = x
  · obtain ⟨k1, k2, k3⟩ := inv3_cyc (n := n) (x := x) e
    have c : inv3 n (inv3 n (inv3 n x)) = x := by rw [k1, k2, k3]
    have k4 : inv3 (inv3 n) x = inv3 n (inv3 n x) := inv3_of c
    rw [k4, k1, k2]
  · have c : ¬ inv3 n (inv3 n (inv3 n x)) = x := fun h => e (cyc_of_inv3 h)
    have k4 : inv3 (inv3 n) x = inv3 n x := inv3_ne c
    rw [k4]
    exact inv3_ne e

theorem tw3_tw3 (n : D → D) (f : D → α) (x : D) : tw3 (inv3 n) (tw3 n f) x = f x := by
  by_cases e : n (n (n x)) = x
  · obtain ⟨k1, k2, k3⟩ := inv3_cyc (n := n) (x := x) e
    have c : inv3 n (inv3 n (inv3 n x)) = x := by rw [k1, k2, k3]
    have e2 : n (n (n (n (n x)))) = n (n x) := congrArg (fun u => n (n u)) e
    have k4 : tw3 (inv3 n) (tw3 n f) x = tw3 n f (inv3 n x) := tw3_of c
    have k5 : tw3 n f (n (n x)) = f (n (n (n x))) := tw3_of e2
    rw [k4, k1, k5, e]
  · have c : ¬ inv3 n (inv3 n (inv3 n x)) = x := fun h => e (cyc_of_inv3 h)
    have k4 : tw3 (inv3 n) (tw3 n f) x = tw3 n f x := tw3_ne c
    rw [k4]
    exact tw3_ne e

omit [DecidableEq D] in
/-- a cycle of three outside `A` is the same for a function that agrees outside `A` -/
theorem cyc_out (hA : ∀ y ∈ A, n y ∈ A) (hn : ∀ y, y ∉ A → n' y = n y) (hx : x ∉ A)
    (e : n (n (n x)) = x) :
    n' (n' (n' x)) = x ∧ n' x = n x ∧ n' (n' x) = n (n x) ∧ n x ∉ A := by
  classical
  have m2 : n (n x) ∉ A := fun m => hx (by
    have k : n (n (n x)) ∈ A := hA _ m
    rw [e] at k
    exact k)
  have m1 : n x ∉ A := fun m => m2 (hA _ m)
  have k1 : n' x = n x := hn x hx
  have k2 : n' (n' x) = n (n x) := by
    rw [k1]
    exact hn _ m1
  have k3 : n' (n' (n' x)) = x := by
    rw [k2]
    exact (hn _ m2).trans e
  exact ⟨k3, k1, k2, m1⟩

theorem inv3_out (hA : ∀ y ∈ A, n y ∈ A) (hA' : ∀ y ∈ A, n' y ∈ A)
    (hn : ∀ y, y ∉ A → n' y = n y) (hx : x ∉ A) : inv3 n' x = inv3 n x := by
  by_cases e : n (n (n x)) = x
  · obtain ⟨c, _, k2, _⟩ := cyc_out hA hn hx e
    have a1 : inv3 n' x = n' (n' x) := inv3_of c
    have a2 : inv3 n x = n (n x) := inv3_of e
    rw [a1, a2]
    exact k2
  · have c : ¬ n' (n' (n' x)) = x := fun k =>
      e (cyc_out hA' (fun y hy => (hn y hy).symm) hx k).1
    have a1 : inv3 n' x = n' x := inv3_ne c
    have a2 : inv3 n x = n x := inv3_ne e
    rw [a1, a2]
    exact hn x hx

theorem tw3_out (hA : ∀ y ∈ A, n y ∈ A) (hA' : ∀ y ∈ A, n' y ∈ A)
    (hn : ∀ y, y ∉ A → n' y = n y) (hf : ∀ y, y ∉ A → f' y = f y) (hx : x ∉ A) :
    tw3 n' f' x = tw3 n f x := by
  by_cases e : n (n (n x)) = x
  · obtain ⟨c, k1, _, m1⟩ := cyc_out hA hn hx e
    have a1 : tw3 n' f' x = f' (n' x) := tw3_of c
    have a2 : tw3 n f x = f (n x) := tw3_of e
    rw [a1, a2, k1]
    exact hf _ m1
  · have c : ¬ n' (n' (n' x)) = x := fun k =>
      e (cyc_out hA' (fun y hy => (hn y hy).symm) hx k).1
    have a1 : tw3 n' f' x = f' x := tw3_ne c
    have a2 : tw3 n f x = f x := tw3_ne e
    rw [a1, a2]
    exact hf x hx

end Cycles

namespace Reg

variable {D V : Type} [DecidableEq D]

/-! ## The definition -/

/-- **the mirror image** -/
def mir (S : Reg D V) : Reg D V where
  A := S.A
  nx := inv3 S.nx
  lk := S.lk
  org := tw3 S.nx S.org
  ang := tw3 S.nx S.ang
  dm := S.dm
  am := tw3 S.nx S.am

section Values
variable {S : Reg D V} {x y : D} {B : Finset D}

@[simp] theorem mir_A (S : Reg D V) : S.mir.A = S.A := rfl
@[simp] theorem mir_lk (S : Reg D V) : S.mir.lk = S.lk := rfl
@[simp] theorem mir_dm (S : Reg D V) : S.mir.dm = S.dm := rfl
/-- the mirror image of a part -/
theorem mir_res (S : Reg D V) (B : Finset D) : (S.res B).mir = S.mir.res B := rfl
theorem mir_link : S.mir.Link x ↔ S.Link x := Iff.rfl
theorem mir_wall : S.mir.Wall x ↔ S.Wall x := Iff.rfl

/-- the mirror image of the mirror image, for all darts -/
theorem mir_mir (S : Reg D V) : S.mir.mir = S := by
  have k1 : S.mir.mir.nx = S.nx := by
    funext x
    exact inv3_inv3 S.nx x
  have k2 : S.mir.mir.org = S.org := by
    funext x
    exact tw3_tw3 S.nx S.org x
  have k3 : S.mir.mir.ang = S.ang := by
    funext x
    exact tw3_tw3 S.nx S.ang x
  have k4 : S.mir.mir.am = S.am := by
    funext x
    exact tw3_tw3 S.nx S.am x
  exact Reg.ext rfl k1 rfl k2 k3 rfl k4

/-! ### The values on the darts in use -/

theorem mir_nx (h : S.Glued) (hx : x ∈ S.A) : S.mir.nx x = S.pv x :=
  inv3_of (n := S.nx) (h.nx3 x hx)

theorem mir_org (h : S.Glued) (hx : x ∈ S.A) : S.mir.org x = S.dst x :=
  tw3_of (n := S.nx) (f := S.org) (h.nx3 x hx)

theorem mir_ang (h : S.Glued) (hx : x ∈ S.A) : S.mir.ang x = S.ang (S.nx x) :=
  tw3_of (n := S.nx) (f := S.ang) (h.nx3 x hx)

theorem mir_am (h : S.Glued) (hx : x ∈ S.A) : S.mir.am x = S.am (S.nx x) :=
  tw3_of (n := S.nx) (f := S.am) (h.nx3 x hx)

theorem mir_pv (h : S.Glued) (hx : x ∈ S.A) : S.mir.pv x = S.nx x := by
  change S.mir.nx (S.mir.nx x) = S.nx x
  rw [mir_nx h hx, mir_nx h (h.pvA hx)]
  exact h.pv_pv hx

theorem mir_dst (h : S.Glued) (hx : x ∈ S.A) : S.mir.dst x = S.org x := by
  change S.mir.org (S.mir.nx x) = S.org x
  rw [mir_nx h hx, mir_org h (h.pvA hx)]
  exact h.dst_pv hx

/-- the third vertex is the same -/
theorem mir_org_pv (h : S.Glued) (hx : x ∈ S.A) : S.mir.org (S.mir.pv x) = S.org (S.pv x) := by
  rw [mir_pv h hx]
  exact mir_org h (h.nxA x hx)

theorem mir_ang_nx (h : S.Glued) (hx : x ∈ S.A) : S.mir.ang (S.mir.nx x) = S.ang x := by
  rw [mir_nx h hx, mir_ang h (h.pvA hx), h.nx_pv hx]

theorem mir_ang_pv (h : S.Glued) (hx : x ∈ S.A) : S.mir.ang (S.mir.pv x) = S.ang (S.pv x) := by
  rw [mir_pv h hx]
  exact mir_ang h (h.nxA x hx)

/-- one step around the vertex `dst x` -/
theorem mir_rot (h : S.Glued) (hx : x ∈ S.A) : S.mir.rot x = S.lk (S.nx x) :=
  congrArg S.lk (mir_pv h hx)

theorem mir_back (h : S.Glued) (hx : S.Link x) : S.mir.back x = S.pv (S.lk x) :=
  mir_nx h hx.2.1

theorem mir_tri (h : S.Glued) (hx : x ∈ S.A) : S.mir.tri x = S.tri x := by
  have e1 : S.mir.nx x = S.pv x := mir_nx h hx
  have e2 : S.mir.pv x = S.nx x := mir_pv h hx
  ext z
  constructor
  · intro hz
    rcases mem_tri.1 hz with e | e | e
    · exact mem_tri.2 (Or.inl e)
    · exact mem_tri.2 (Or.inr (Or.inr (e.trans e1)))
    · exact mem_tri.2 (Or.inr (Or.inl (e.trans e2)))
  · intro hz
    rcases mem_tri.1 hz with e | e | e
    · exact mem_tri.2 (Or.inl e)
    · exact mem_tri.2 (Or.inr (Or.inr (e.trans e2.symm)))
    · exact mem_tri.2 (Or.inr (Or.inl (e.trans e1.symm)))

theorem mir_W (S : Reg D V) : S.mir.W = S.W := by
  ext x
  exact (mem_W (S := S.mir)).trans (mir_wall.trans (mem_W (S := S)).symm)

theorem mir_exits (S : Reg D V) (B : Finset D) : S.mir.exits B = S.exits B := by
  ext x
  constructor
  · intro hx
    obtain ⟨h1, h2, h3⟩ := (mem_exits (S := S.mir)).1 hx
    exact (mem_exits (S := S)).2 ⟨h1, h2, h3⟩
  · intro hx
    obtain ⟨h1, h2, h3⟩ := (mem_exits (S := S)).1 hx
    exact (mem_exits (S := S.mir)).2 ⟨h1, h2, h3⟩

/-- no demands at vertices in the mirror either -/
theorem mir_am_zero (h : S.Glued) (ha : ∀ x ∈ S.A, S.am x = 0) :
    ∀ x ∈ S.mir.A, S.mir.am x = 0 := by
  intro x hx
  have hx' : x ∈ S.A := hx
  exact (mir_am h hx').trans (ha _ (h.nxA x hx'))

end Values

/-! ## The mirror image of a complex -/
section Class
variable {S : Reg D V} {x y : D} {B : Finset D} {ln : V → ℕ} {o : ℕ}

/-- without demands at vertices, the mirror image is a gluing -/
theorem Glued.mir (h : S.Glued) (ha : ∀ x ∈ S.A, S.am x = 0) : S.mir.Glued := by
  have c1 : ∀ x ∈ S.A, S.mir.nx x ∈ S.A := by
    intro x hx
    rw [mir_nx h hx]
    exact h.pvA hx
  have c2 : ∀ x ∈ S.A, S.mir.nx (S.mir.nx (S.mir.nx x)) = x := by
    intro x hx
    rw [mir_nx h hx, mir_nx h (h.pvA hx), h.pv_pv hx, mir_nx h (h.nxA x hx)]
    exact h.pv_nx hx
  have c3 : ∀ x ∈ S.A, S.mir.nx x ≠ x := by
    intro x hx
    rw [mir_nx h hx]
    exact h.pv_ne hx
  have c4 : ∀ x, S.Link x → S.mir.org (S.lk x) = S.mir.dst x := by
    intro x l
    have a1 : S.mir.org (S.lk x) = S.dst (S.lk x) := mir_org h l.2.1
    have a2 : S.dst (S.lk x) = S.org x := h.dst_lk l
    have a3 : S.mir.dst x = S.org x := mir_dst h l.1
    exact a1.trans (a2.trans a3.symm)
  have c5 : ∀ x ∈ S.A, 0 < S.mir.am x → ¬ S.Link x := by
    intro x hx h0
    have k : S.mir.am x = 0 := mir_am_zero h ha x hx
    rw [k] at h0
    exact (Nat.lt_irrefl 0 h0).elim
  exact
    { nxA := c1
      nx3 := c2
      nx1 := c3
      lk2 := h.lk2
      ends := c4
      dmW := h.dmW
      amW := c5 }

theorem mir_tset (h : S.Glued) : S.mir.TSet B ↔ S.TSet B := by
  constructor
  · intro hB
    have h1 : B ⊆ S.A := hB.1
    have h2 : ∀ x ∈ B, S.mir.nx x ∈ B := hB.2
    refine ⟨h1, fun x hx => ?_⟩
    have k1 : S.mir.nx x ∈ B := h2 x hx
    rw [mir_nx h (h1 hx)] at k1
    have k2 : S.mir.nx (S.pv x) ∈ B := h2 _ k1
    rw [mir_nx h (h1 k1), h.pv_pv (h1 hx)] at k2
    exact k2
  · intro hB
    refine ⟨hB.1, fun x hx => ?_⟩
    rw [mir_nx h (hB.1 hx)]
    exact hB.pv_mem hx

theorem mir_closed (h : S.Glued) : S.mir.Closed B ↔ S.Closed B :=
  ⟨fun hB => ⟨(mir_tset h).1 hB.1, hB.2⟩, fun hB => ⟨(mir_tset h).2 hB.1, hB.2⟩⟩

theorem mir_conn (h : S.Glued) : S.mir.Conn ↔ S.Conn :=
  ⟨fun hc => ⟨hc.1, fun B hB hn => hc.2 B ((mir_closed h).2 hB) hn⟩,
    fun hc => ⟨hc.1, fun B hB hn => hc.2 B ((mir_closed h).1 hB) hn⟩⟩

/-- the same for a part -/
theorem mir_conn_res (h : S.Glued) (hB : S.TSet B) : (S.mir.res B).Conn ↔ (S.res B).Conn :=
  mir_conn (S := S.res B) (h.res hB)

/-- the vertices are the same -/
theorem mir_names (h : S.Glued) (P : V → Prop) :
    (∃ x ∈ S.A, P (S.mir.org x)) ↔ ∃ x ∈ S.A, P (S.org x) := by
  constructor
  · rintro ⟨x, hx, k⟩
    rw [mir_org h hx] at k
    exact ⟨S.nx x, h.nxA x hx, k⟩
  · rintro ⟨x, hx, k⟩
    refine ⟨S.pv x, h.pvA hx, ?_⟩
    rw [mir_org h (h.pvA hx), h.dst_pv hx]
    exact k

theorem mir_labels (h : S.Glued) (ln : V → ℕ) : S.mir.labels ln = S.labels ln := by
  ext i
  rw [mem_labels, mem_labels]
  exact mir_names h fun v => ln v = i

/-- the angles stay at their vertices -/
theorem mir_weight (h : S.Glued) (g : V → ℝ) :
    ∑ x ∈ S.A, S.mir.ang x * g (S.mir.org x) = ∑ x ∈ S.A, S.ang x * g (S.org x) := by
  have k1 : ∑ x ∈ S.A, S.mir.ang x * g (S.mir.org x) =
      ∑ x ∈ S.A, S.ang (S.nx x) * g (S.org (S.nx x)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have a1 : S.mir.ang x = S.ang (S.nx x) := mir_ang h hx
    have a2 : S.mir.org x = S.org (S.nx x) := mir_org h hx
    rw [a1, a2]
  exact k1.trans (h.sum_nx h.tset_A fun x => S.ang x * g (S.org x))

theorem mir_tot (h : S.Glued) (v : V) : S.mir.tot v = S.tot v := by
  classical
  have k : ∑ x ∈ S.A, S.mir.ang x * (if S.mir.org x = v then (1 : ℝ) else 0) =
      ∑ x ∈ S.A, S.ang x * (if S.org x = v then (1 : ℝ) else 0) :=
    mir_weight h fun u => if u = v then (1 : ℝ) else 0
  exact (tot_eq_weight S.mir v).trans (k.trans (tot_eq_weight S v).symm)

theorem mir_exc (h : S.Glued) (hw : ∀ x, S.Wall x → ln (S.dst x) = ln (S.org x)) (i : ℕ) :
    S.mir.exc ln i = S.exc ln i := by
  have k1 : ∑ x ∈ S.A, S.mir.ang x * (if ln (S.mir.org x) = i then (1 : ℝ) else 0) =
      ∑ x ∈ S.A, S.ang x * (if ln (S.org x) = i then (1 : ℝ) else 0) :=
    mir_weight h fun u => if ln u = i then (1 : ℝ) else 0
  have k2 : ∑ x ∈ S.A, (if S.mir.Link x then (0 : ℝ) else
        if ln (S.mir.org x) = i then 1 else 0) =
      ∑ x ∈ S.A, (if S.Link x then (0 : ℝ) else if ln (S.org x) = i then 1 else 0) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    by_cases l : S.Link x
    · have l' : S.mir.Link x := l
      exact (ite_eq_left l').trans (ite_eq_left l).symm
    · have l' : ¬ S.mir.Link x := l
      have a1 : S.mir.org x = S.dst x := mir_org h hx
      have a2 : ln (S.dst x) = ln (S.org x) := hw x ⟨hx, l⟩
      have e : (if ln (S.mir.org x) = i then (1 : ℝ) else 0) =
          if ln (S.org x) = i then 1 else 0 := by
        rw [a1, a2]
      exact (ite_eq_right l').trans (e.trans (ite_eq_right l).symm)
  exact (exc_eq_weight S.mir ln i).trans
    ((congrArg₂ (fun u v : ℝ => u - v) k1 k2).trans (exc_eq_weight S ln i).symm)

theorem val6_mir (h : S.Glued) : S.mir.val6 = S.val6 := by
  have e0 : S.mir.val6 = S.A.card + 3 * S.mir.W.card + 6 * (∑ x ∈ S.A, S.dm x) +
      12 * (∑ x ∈ S.A, S.mir.am x) := rfl
  have e1 : S.val6 = S.A.card + 3 * S.W.card + 6 * (∑ x ∈ S.A, S.dm x) +
      12 * (∑ x ∈ S.A, S.am x) := rfl
  have e2 : ∑ x ∈ S.A, S.mir.am x = ∑ x ∈ S.A, S.am (S.nx x) :=
    Finset.sum_congr rfl fun x hx => mir_am h hx
  have e3 : ∑ x ∈ S.A, S.am (S.nx x) = ∑ x ∈ S.A, S.am x :=
    h.sum_nx h.tset_A fun x => S.am x
  rw [e0, e1, mir_W, e2, e3]

/-- **Without demands at vertices, the mirror image of a complex is a complex**, with the same
boundary curves and the same outer curve -/
theorem Piece.mir (h : S.Piece ln o) (ha : ∀ x ∈ S.A, S.am x = 0) : S.mir.Piece ln o := by
  have hg : S.Glued := h.toGlued
  have c1 : ∀ x, S.Wall x → ln (S.mir.dst x) = ln (S.mir.org x) := by
    intro x hx
    have a1 : S.mir.dst x = S.org x := mir_dst hg hx.1
    have a2 : S.mir.org x = S.dst x := mir_org hg hx.1
    rw [a1, a2]
    exact (h.wall x hx).symm
  have c2 : S.A.card + 12 ≤ 6 * (S.mir.labels ln).card + 3 * S.mir.W.card := by
    rw [mir_labels hg ln, mir_W]
    exact h.flat
  have c3 : ∀ x ∈ S.A, 0 < S.mir.ang x := by
    intro x hx
    rw [mir_ang hg hx]
    exact h.pos _ (hg.nxA x hx)
  have c4 : ∀ x ∈ S.A, S.mir.ang x + S.mir.ang (S.mir.nx x) + S.mir.ang (S.mir.pv x) = 1 := by
    intro x hx
    have a0 : S.ang x + S.ang (S.nx x) + S.ang (S.pv x) = 1 := h.sum1 x hx
    have a1 : S.mir.ang x = S.ang (S.nx x) := mir_ang hg hx
    have a2 : S.mir.ang (S.mir.nx x) = S.ang x := mir_ang_nx hg hx
    have a3 : S.mir.ang (S.mir.pv x) = S.ang (S.pv x) := mir_ang_pv hg hx
    linarith
  have c5 : ∀ v, S.mir.tot v < 2 := by
    intro v
    rw [mir_tot hg v]
    exact h.lt2 v
  have c6 : ∀ i ∈ S.mir.labels ln, i ≠ o → 2 ≤ S.mir.exc ln i := by
    intro i hi hio
    rw [mir_labels hg ln] at hi
    rw [mir_exc hg h.wall i]
    exact h.hole i hi hio
  exact
    { toGlued := hg.mir ha
      conn := (mir_conn hg).2 h.conn
      wall := c1
      flat := c2
      pos := c3
      sum1 := c4
      lt2 := c5
      hole := c6 }

theorem OK.mir (h : S.OK) (ha : ∀ x ∈ S.A, S.am x = 0) : S.mir.OK := by
  obtain ⟨ln, o, hp⟩ := h
  exact ⟨ln, o, hp.mir ha⟩

/-- the mirror image of `Exact`: two walls that end at the same vertex are equal, because the fan of
the vertex has only one last side -/
theorem Exact.mir (he : S.Exact) (h : S.Piece ln o) : S.mir.Exact := by
  have hg : S.Glued := h.toGlued
  intro x y hx hy e
  have wx : S.Wall x := hx
  have wy : S.Wall y := hy
  have ax : S.nx x ∈ S.A := hg.nxA x wx.1
  have ay : S.nx y ∈ S.A := hg.nxA y wy.1
  have a1 : S.mir.org x = S.org (S.nx x) := mir_org hg wx.1
  have a2 : S.mir.org y = S.org (S.nx y) := mir_org hg wy.1
  have e' : S.org (S.nx y) = S.org (S.nx x) := a2.symm.trans (e.symm.trans a1)
  obtain ⟨m, ρ, R⟩ := h.exists_row he ax
  obtain ⟨i, hi, ei⟩ := R.index ax rfl
  obtain ⟨j, hj, ej⟩ := R.index ay e'
  have wi : S.Wall (S.pv (ρ i)) := by
    rw [ei, hg.pv_nx wx.1]
    exact wx
  have wj : S.Wall (S.pv (ρ j)) := by
    rw [ej, hg.pv_nx wy.1]
    exact wy
  have k1 : i = m - 1 := (R.wall_pv_iff hi).1 wi
  have k2 : j = m - 1 := (R.wall_pv_iff hj).1 wj
  have k3 : ρ i = ρ j := congrArg ρ (k1.trans k2.symm)
  exact hg.nx_inj wx.1 wy.1 (ei.symm.trans (k3.trans ej))

end Class

/-! ## Reflex links and good sets -/
section Words
variable {S : Reg D V} {x y d : D} {G : Finset V}

/-- a link is reflex at one of its ends exactly if it is reflex at this end in the mirror, where the
dart runs the other way -/
theorem mir_mk (h : S.Glued) (hx : x ∈ S.A) : S.mir.Mk x ↔ S.Mk (S.lk x) := by
  have key : S.Link x → S.mir.ang x + S.mir.ang (S.mir.nx (S.lk x)) =
      S.ang (S.lk x) + S.ang (S.nx (S.lk (S.lk x))) := by
    intro l
    have a1 : S.mir.ang x = S.ang (S.nx x) := mir_ang h hx
    have a2 : S.mir.ang (S.mir.nx (S.lk x)) = S.ang (S.lk x) := mir_ang_nx h l.2.1
    have a3 : S.lk (S.lk x) = x := h.lk2 x hx
    rw [a1, a2, a3]
    exact add_comm _ _
  constructor
  · intro k
    have l : S.Link x := k.1
    have k2 : 1 ≤ S.mir.ang x + S.mir.ang (S.mir.nx (S.lk x)) := k.2
    exact ⟨(h.link_lk hx).2 l, k2.trans (le_of_eq (key l))⟩
  · intro k
    have l : S.Link x := (h.link_lk hx).1 k.1
    have k2 : 1 ≤ S.ang (S.lk x) + S.ang (S.nx (S.lk (S.lk x))) := k.2
    exact ⟨l, k2.trans (le_of_eq (key l).symm)⟩

theorem mir_mk_lk (h : S.Glued) (l : S.Link x) : S.mir.Mk (S.lk x) ↔ S.Mk x := by
  have k : S.mir.Mk (S.lk x) ↔ S.Mk (S.lk (S.lk x)) := mir_mk h l.2.1
  rw [h.lk2 x l.1] at k
  exact k

theorem mir_flp (h : S.Glued) (hx : x ∈ S.A) : S.mir.Flp x ↔ S.Flp x := by
  constructor
  · intro k
    have l : S.Link x := k.1
    have m1 : ¬ S.mir.Mk x := k.2.1
    have m2 : ¬ S.mir.Mk (S.lk x) := k.2.2
    exact ⟨l, fun q => m2 ((mir_mk_lk h l).2 q), fun q => m1 ((mir_mk h hx).2 q)⟩
  · intro k
    have l : S.Link x := k.1
    have m1 : ¬ S.Mk x := k.2.1
    have m2 : ¬ S.Mk (S.lk x) := k.2.2
    exact ⟨l, fun q => m2 ((mir_mk h hx).1 q), fun q => m1 ((mir_mk_lk h l).1 q)⟩

theorem mir_leaf (h : S.Glued) (hx : x ∈ S.A) : S.mir.Leaf x ↔ S.Leaf x := by
  have k : ((S.mir.tri x).filter fun y => S.Link y).card =
      ((S.tri x).filter fun y => S.Link y).card := by
    rw [mir_tri h hx]
  constructor
  · intro q
    have q2 : ((S.mir.tri x).filter fun y => S.Link y).card ≤ 1 := q.2
    rw [k] at q2
    exact ⟨hx, q2⟩
  · intro q
    have q2 : ((S.tri x).filter fun y => S.Link y).card ≤ 1 := q.2
    rw [← k] at q2
    exact ⟨hx, q2⟩

theorem mir_front (h : S.Glued) (hx : x ∈ S.A) : S.mir.Front x ↔ S.Front x := by
  constructor
  · rintro ⟨y, hy, k⟩
    rw [mir_tri h hx] at hy
    exact ⟨y, hy, k⟩
  · rintro ⟨y, hy, k⟩
    rw [← mir_tri h hx] at hy
    exact ⟨y, hy, k⟩

theorem mir_hit (h : S.Glued) (hx : x ∈ S.A) : S.mir.Hit G x ↔ S.Hit G x := by
  have a1 : S.mir.org x = S.dst x := mir_org h hx
  have a2 : S.mir.dst x = S.org x := mir_dst h hx
  have a3 : S.mir.org (S.mir.pv x) = S.org (S.pv x) := mir_org_pv h hx
  constructor
  · intro k
    rcases hit_iff.1 k with k | k | k
    · rw [a1] at k
      exact hit_iff.2 (Or.inr (Or.inl k))
    · rw [a2] at k
      exact hit_iff.2 (Or.inl k)
    · rw [a3] at k
      exact hit_iff.2 (Or.inr (Or.inr k))
  · intro k
    rcases hit_iff.1 k with k | k | k
    · rw [← a2] at k
      exact hit_iff.2 (Or.inr (Or.inl k))
    · rw [← a1] at k
      exact hit_iff.2 (Or.inl k)
    · rw [← a3] at k
      exact hit_iff.2 (Or.inr (Or.inr k))

/-- The triangle is supported over the same links. In the second case the two links change places:
they are `y` and `pv y`, both reflex at the vertex between them -/
theorem Leans.mir (h : S.Glued) (hx : x ∈ S.A) (k : S.Leans G x) : S.mir.Leans G x := by
  have e : S.mir.tri x = S.tri x := mir_tri h hx
  rcases k with ⟨y, hy, f, k⟩ | ⟨y, hy, m1, m2, k1, k2⟩
  · have ay : y ∈ S.A := h.tri_sub hx hy
    have hy' : y ∈ S.mir.tri x := by
      rw [e]
      exact hy
    have f' : S.mir.Flp y := (mir_flp h ay).2 f
    have k' : S.mir.Hit G (S.lk y) := (mir_hit h f.1.2.1).2 k
    exact Or.inl ⟨y, hy', f', k'⟩
  · have ay : y ∈ S.A := h.tri_sub hx hy
    have ap : S.pv y ∈ S.A := h.pvA ay
    have hp : S.pv y ∈ S.mir.tri x := by
      rw [e]
      exact (h.tset_tri hx).pv_mem hy
    have l1 : S.Link y := m1.1
    have l2 : S.Link (S.rot y) := m2.1
    have e1 : S.mir.rot (S.pv y) = S.lk y := by
      rw [mir_rot h ap, h.nx_pv ay]
    have n1 : S.mir.Mk (S.pv y) := (mir_mk h ap).2 m2
    have n2 : S.mir.Mk (S.mir.rot (S.pv y)) := by
      rw [e1]
      exact (mir_mk_lk h l1).2 m1
    have n3 : S.mir.Hit G (S.lk (S.pv y)) := (mir_hit h l2.1).2 k2
    have n4 : S.mir.Hit G (S.mir.rot (S.pv y)) := by
      rw [e1]
      exact (mir_hit h l1.2.1).2 k1
    exact Or.inr ⟨S.pv y, hp, n1, n2, n3, n4⟩

/-- the demand at the start of `x` in the mirror is the demand at the start of `nx x` -/
theorem Fed.mir (h : S.Glued) (hx : x ∈ S.A) (k : S.Fed G x)
    (k' : 0 < S.am (S.nx x) → S.org (S.nx x) ∈ G) : S.mir.Fed G x := by
  obtain ⟨h1, h2, h3, _⟩ := k
  have c1 : S.mir.Hit G x ∨ S.mir.Leans G x := by
    rcases h1 with q | q
    · exact Or.inl ((mir_hit h hx).2 q)
    · exact Or.inr (Leans.mir h hx q)
  have c2 : S.mir.Leaf x → S.mir.Hit G x := fun q =>
    (mir_hit h hx).2 (h2 ((mir_leaf h hx).1 q))
  have c3 : 0 < S.dm x → S.mir.org x ∈ G ∨ S.mir.dst x ∈ G := by
    intro q
    rw [mir_org h hx, mir_dst h hx]
    exact (h3 q).symm
  have c4 : 0 < S.mir.am x → S.mir.org x ∈ G := by
    intro q
    rw [mir_am h hx] at q
    rw [mir_org h hx]
    exact k' q
  exact ⟨c1, c2, c3, c4⟩

/-- a good set is good in the mirror; there may be demands at vertices -/
theorem Good.mir (h : S.Glued) (hd : d ∈ S.A) (k : S.Good G d) : S.mir.Good G d := by
  obtain ⟨k1, k2⟩ := k
  refine ⟨(mir_hit h hd).2 k1, fun x hx => ?_⟩
  have hx' : x ∈ S.A := hx
  have q : S.Fed G (S.nx x) := k2 (S.nx x) (h.nxA x hx')
  exact Fed.mir h hx' (k2 x hx') q.2.2.2

/-- an allowed flip is allowed in the mirror -/
theorem Free.mir (h : S.Glued) (l : S.Link x) (k : S.Free d x) : S.mir.Free d x := by
  intro y e
  have e' : y = x ∨ y = S.lk x := e
  have ay : y ∈ S.A := by
    rcases e' with q | q
    · rw [q]
      exact l.1
    · rw [q]
      exact l.2.1
  obtain ⟨a, b, c⟩ := k y e'
  have a' : d ∉ S.mir.tri y := by
    rw [mir_tri h ay]
    exact a
  exact ⟨a', fun q => b ((mir_front h ay).1 q), fun q => c ((mir_leaf h ay).1 q)⟩

end Words

/-! ## A flip in the mirror

`s`, `t = lk s`, and `a b c e p q` are as in `Flip.lean`. In the mirror `s` runs from `y` to `x`, so
`a` and `b` change places, and so do `c` and `e`, `p` and `q` (this is why `Rule.mir` has
`!r.sw`). -/
section FlipMirror
variable {S : Reg D V} {s x : D} {ln : V → ℕ} {o : ℕ}

/-- the four other darts in the mirror -/
theorem mir_at (h : S.Glued) (H : S.Six s) :
    S.mir.nx s = S.pv s ∧ S.mir.pv s = S.nx s ∧
      S.mir.nx (S.mir.lk s) = S.pv (S.lk s) ∧ S.mir.pv (S.mir.lk s) = S.nx (S.lk s) :=
  ⟨mir_nx h H.sA, mir_pv h H.sA, mir_nx h H.tA, mir_pv h H.tA⟩

/-- the angle of the mirrored rule -/
theorem mir_gz (h : S.Glued) (H : S.Six s) (r : Rule V) :
    S.mir.gz r.mir s = 1 - S.ang (S.nx s) - S.ang s - S.gz r s := by
  have o1 : S.mir.org s = S.dst s := mir_org h H.sA
  have o2 : S.mir.dst s = S.org s := mir_dst h H.sA
  have o3 : S.mir.org (S.mir.pv s) = S.org (S.pv s) := mir_org_pv h H.sA
  have o4 : S.mir.org (S.mir.pv (S.lk s)) = S.org (S.pv (S.lk s)) := mir_org_pv h H.tA
  have a1 : S.mir.ang s = S.ang (S.nx s) := mir_ang h H.sA
  have a2 : S.mir.ang (S.mir.nx s) = S.ang s := mir_ang_nx h H.sA
  have a3 : S.mir.ang (S.mir.nx (S.lk s)) = S.ang (S.lk s) := mir_ang_nx h H.tA
  have a4 : S.mir.ang (S.lk s) = S.ang (S.nx (S.lk s)) := mir_ang h H.tA
  have e1 : S.mir.gz r.mir s = 1 - S.mir.ang s - S.mir.ang (S.mir.nx s) -
      r.cut (S.mir.dst s) (S.mir.org s) (S.mir.org (S.mir.pv s)) (S.mir.org (S.mir.pv (S.lk s)))
        (S.mir.ang (S.mir.nx s)) (S.mir.ang s) (S.mir.ang (S.lk s))
        (S.mir.ang (S.mir.nx (S.lk s))) := rfl
  have e2 : S.gz r s = r.cut (S.org s) (S.dst s) (S.org (S.pv s)) (S.org (S.pv (S.lk s)))
      (S.ang s) (S.ang (S.nx s)) (S.ang (S.nx (S.lk s))) (S.ang (S.lk s)) := rfl
  rw [e1, e2, o1, o2, o3, o4, a2, a3, a4, a1]

/-- the other answer of the mirrored rule -/
theorem mir_swb (h : S.Glued) (H : S.Six s) (r : Rule V) :
    S.mir.swb r.mir s = !S.swb r s := by
  have o1 : S.mir.org s = S.dst s := mir_org h H.sA
  have o2 : S.mir.dst s = S.org s := mir_dst h H.sA
  have o3 : S.mir.org (S.mir.pv s) = S.org (S.pv s) := mir_org_pv h H.sA
  have o4 : S.mir.org (S.mir.pv (S.lk s)) = S.org (S.pv (S.lk s)) := mir_org_pv h H.tA
  have a1 : S.mir.ang s = S.ang (S.nx s) := mir_ang h H.sA
  have a2 : S.mir.ang (S.mir.nx s) = S.ang s := mir_ang_nx h H.sA
  have a3 : S.mir.ang (S.mir.nx (S.lk s)) = S.ang (S.lk s) := mir_ang_nx h H.tA
  have a4 : S.mir.ang (S.lk s) = S.ang (S.nx (S.lk s)) := mir_ang h H.tA
  have e1 : S.mir.swb r.mir s =
      !r.sw (S.mir.dst s) (S.mir.org s) (S.mir.org (S.mir.pv s)) (S.mir.org (S.mir.pv (S.lk s)))
        (S.mir.ang (S.mir.nx s)) (S.mir.ang s) (S.mir.ang (S.lk s))
        (S.mir.ang (S.mir.nx (S.lk s))) := rfl
  have e2 : S.swb r s = r.sw (S.org s) (S.dst s) (S.org (S.pv s)) (S.org (S.pv (S.lk s)))
      (S.ang s) (S.ang (S.nx s)) (S.ang (S.nx (S.lk s))) (S.ang (S.lk s)) := rfl
  rw [e1, e2, o1, o2, o3, o4, a2, a3, a4, a1]

/-- `p` and `q` change places -/
theorem mir_s12 (h : S.Glued) (H : S.Six s) (r : Rule V) :
    S.mir.s1 r.mir s = S.s2 r s ∧ S.mir.s2 r.mir s = S.s1 r s := by
  have w : S.mir.swb r.mir s = !S.swb r s := mir_swb h H r
  have e1 : S.mir.s1 r.mir s = if S.mir.swb r.mir s then S.lk s else s := rfl
  have e2 : S.mir.s2 r.mir s = if S.mir.swb r.mir s then s else S.lk s := rfl
  have f1 : S.s1 r s = if S.swb r s then S.lk s else s := rfl
  have f2 : S.s2 r s = if S.swb r s then s else S.lk s := rfl
  have no : ∀ b : Bool, b = false → ¬ b = true := by
    intro b h1 h2
    exact Bool.false_ne_true (h1.symm.trans h2)
  have two : ∀ b : Bool, b = true ∨ b = false := by
    intro b
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [e1, e2, f1, f2]
  rcases two (S.swb r s) with k | k
  · have w1 : S.mir.swb r.mir s = false := w.trans (congrArg (fun b : Bool => !b) k)
    have w2 : ¬ S.mir.swb r.mir s = true := no _ w1
    exact ⟨(ite_eq_right w2).trans (ite_eq_left k).symm,
      (ite_eq_right w2).trans (ite_eq_left k).symm⟩
  · have w1 : S.mir.swb r.mir s = true := w.trans (congrArg (fun b : Bool => !b) k)
    have k2 : ¬ S.swb r s = true := no _ k
    exact ⟨(ite_eq_left w1).trans (ite_eq_right k2).symm,
      (ite_eq_left w1).trans (ite_eq_right k2).symm⟩

/-- a dart that is not in use is in neither triangle -/
theorem Six.out (H : S.Six s) (h : S.Glued) (hx : x ∉ S.A) :
    x ∉ S.tri s ∧ x ∉ S.tri (S.lk s) :=
  ⟨fun m => hx (h.tri_sub H.sA m), fun m => hx (h.tri_sub H.tA m)⟩

theorem mir_out (h : S.Glued) {y : D} (hy : y ∈ S.A) (k : x ∉ S.tri y) : x ∉ S.mir.tri y := by
  rw [mir_tri h hy]
  exact k

theorem mir_flip_nx (h : S.Glued) (H : S.Six s) (HM : S.mir.Six s) {r : Rule V}
    (hF : (S.flip r s).Glued) (x : D) :
    (S.flip r s).mir.nx x = (S.mir.flip r.mir s).nx x := by
  obtain ⟨n1, n2, n3, n4⟩ := mir_at h H
  obtain ⟨e1, e2⟩ := mir_s12 h H r
  by_cases hx : x ∈ S.A
  · have k : (S.flip r s).mir.nx x = (S.flip r s).pv x := mir_nx hF hx
    rw [k]
    rcases S.flip_cases r s x with rfl | rfl | rfl | rfl | rfl | rfl | ⟨o1, o2⟩
    · -- `c`, the `e` of the mirror
      have t := flip_nx_e (r := r.mir) HM
      rw [n4, n1] at t
      exact (flip_pv_c (r := r) H).trans t.symm
    · -- `p`, the `q` of the mirror
      have t := flip_nx_q (r := r.mir) HM
      rw [e2, n4] at t
      exact (flip_pv_p (r := r) H).trans t.symm
    · -- `b`, the `a` of the mirror
      have t := flip_nx_a (r := r.mir) HM
      rw [n1, e2] at t
      exact (flip_pv_b (r := r) H).trans t.symm
    · -- `a`, the `b` of the mirror
      have t := flip_nx_b (r := r.mir) HM
      rw [n2, n3] at t
      exact (flip_pv_a (r := r) H).trans t.symm
    · -- `q`, the `p` of the mirror
      have t := flip_nx_p (r := r.mir) HM
      rw [e1, n2] at t
      exact (flip_pv_q (r := r) H).trans t.symm
    · -- `e`, the `c` of the mirror
      have t := flip_nx_c (r := r.mir) HM
      rw [n3, e1] at t
      exact (flip_pv_e (r := r) H).trans t.symm
    · have t : (S.mir.flip r.mir s).nx x = S.mir.nx x :=
        flip_nx_out (mir_out h H.sA o1) (mir_out h H.tA o2)
      have t2 : S.mir.nx x = S.pv x := mir_nx h hx
      exact (flip_pv_out (r := r) h H hx o1 o2).trans (t.trans t2).symm
  · obtain ⟨o1, o2⟩ := H.out h hx
    have hn : ∀ y, y ∉ S.A → (S.flip r s).nx y = S.nx y := fun y hy =>
      flip_nx_out (H.out h hy).1 (H.out h hy).2
    have t : (S.mir.flip r.mir s).nx x = S.mir.nx x :=
      flip_nx_out (mir_out h H.sA o1) (mir_out h H.tA o2)
    have t2 : inv3 (S.flip r s).nx x = inv3 S.nx x := inv3_out h.nxA hF.nxA hn hx
    exact t2.trans t.symm

theorem mir_flip_org (h : S.Glued) (H : S.Six s) (HM : S.mir.Six s) {r : Rule V}
    (hF : (S.flip r s).Glued) (x : D) :
    (S.flip r s).mir.org x = (S.mir.flip r.mir s).org x := by
  obtain ⟨e1, e2⟩ := mir_s12 h H r
  by_cases hx : x ∈ S.A
  · have k : (S.flip r s).mir.org x = (S.flip r s).dst x := mir_org hF hx
    rw [k]
    by_cases x1 : x = S.s1 r s
    · have t := flip_org_q (r := r.mir) HM
      rw [e2] at t
      have t2 : S.mir.org (S.mir.pv s) = S.org (S.pv s) := mir_org_pv h H.sA
      rw [x1]
      exact (flip_dst_p (r := r) H).trans (t.trans t2).symm
    · by_cases x2 : x = S.s2 r s
      · have t := flip_org_p (r := r.mir) HM
        rw [e1] at t
        have t2 : S.mir.org (S.mir.pv (S.mir.lk s)) = S.org (S.pv (S.lk s)) := mir_org_pv h H.tA
        rw [x2]
        exact (flip_dst_q (r := r) H).trans (t.trans t2).symm
      · obtain ⟨y1, y2⟩ := ne_of_ne_s12 x1 x2
        have t : (S.mir.flip r.mir s).org x = S.mir.org x := flip_org_out y1 y2
        have t2 : S.mir.org x = S.dst x := mir_org h hx
        exact (flip_dst_out (r := r) h H hx y1 y2).trans (t.trans t2).symm
  · have x1 : x ≠ s := fun e => hx (by
      rw [e]
      exact H.sA)
    have x2 : x ≠ S.lk s := fun e => hx (by
      rw [e]
      exact H.tA)
    have hn : ∀ y, y ∉ S.A → (S.flip r s).nx y = S.nx y := fun y hy =>
      flip_nx_out (H.out h hy).1 (H.out h hy).2
    have ho : ∀ y, y ∉ S.A → (S.flip r s).org y = S.org y := fun y hy =>
      flip_org_out (ne_of_not_mem_tri (H.out h hy).1).1 (ne_of_not_mem_tri (H.out h hy).2).1
    have t : (S.mir.flip r.mir s).org x = S.mir.org x := flip_org_out x1 x2
    have t2 : tw3 (S.flip r s).nx (S.flip r s).org x = tw3 S.nx S.org x :=
      tw3_out h.nxA hF.nxA hn ho hx
    exact t2.trans t.symm

theorem mir_flip_ang (h : S.Glued) (h1 : ∀ x ∈ S.A, S.ang x + S.ang (S.nx x) + S.ang (S.pv x) = 1)
    (H : S.Six s) (HM : S.mir.Six s) {r : Rule V} (hF : (S.flip r s).Glued) (x : D) :
    (S.flip r s).mir.ang x = (S.mir.flip r.mir s).ang x := by
  obtain ⟨n1, n2, n3, n4⟩ := mir_at h H
  obtain ⟨e1, e2⟩ := mir_s12 h H r
  have g : S.mir.gz r.mir s = 1 - S.ang (S.nx s) - S.ang s - S.gz r s := mir_gz h H r
  -- the old angles in the mirror
  have vs : S.mir.ang s = S.ang (S.nx s) := mir_ang h H.sA
  have vt : S.mir.ang (S.mir.lk s) = S.ang (S.nx (S.lk s)) := mir_ang h H.tA
  have va : S.mir.ang (S.nx s) = S.ang (S.pv s) := mir_ang h H.aA
  have vc : S.mir.ang (S.nx (S.lk s)) = S.ang (S.pv (S.lk s)) := mir_ang h H.cA
  have vb : S.mir.ang (S.pv s) = S.ang s := by
    rw [mir_ang h H.bA, H.nxb]
  have ve : S.mir.ang (S.pv (S.lk s)) = S.ang (S.lk s) := by
    rw [mir_ang h H.eA, H.nxe]
  -- the angle sums of the two old triangles
  have q1 : S.ang s + S.ang (S.nx s) + S.ang (S.pv s) = 1 := h1 s H.sA
  have q2 : S.ang (S.lk s) + S.ang (S.nx (S.lk s)) + S.ang (S.pv (S.lk s)) = 1 := h1 _ H.tA
  by_cases hx : x ∈ S.A
  · have k : (S.flip r s).mir.ang x = (S.flip r s).ang ((S.flip r s).nx x) := mir_ang hF hx
    rw [k]
    rcases S.flip_cases r s x with rfl | rfl | rfl | rfl | rfl | rfl | ⟨o1, o2⟩
    · have t := flip_ang_e (r := r.mir) HM
      rw [n4, n3, vc, vs, ve, g] at t
      have k1 : (S.flip r s).ang ((S.flip r s).nx (S.nx (S.lk s))) =
          1 - (S.ang s + S.ang (S.nx (S.lk s))) - S.gz r s := by
        rw [flip_nx_c H]
        exact flip_ang_p H
      linarith
    · have t := flip_ang_q (r := r.mir) HM
      rw [e2, n2, va, g] at t
      have k1 : (S.flip r s).ang ((S.flip r s).nx (S.s1 r s)) = S.gz r s := by
        rw [flip_nx_p H]
        exact flip_ang_b H
      linarith
    · have t := flip_ang_a (r := r.mir) HM
      rw [n1, vb, vt] at t
      have k1 : (S.flip r s).ang ((S.flip r s).nx (S.pv s)) =
          S.ang s + S.ang (S.nx (S.lk s)) := by
        rw [flip_nx_b H]
        exact flip_ang_c H
      linarith
    · have t := flip_ang_b (r := r.mir) HM
      rw [n2, g] at t
      have k1 : (S.flip r s).ang ((S.flip r s).nx (S.nx s)) = S.ang (S.pv s) - S.gz r s := by
        rw [flip_nx_a H]
        exact flip_ang_q H
      linarith
    · have t := flip_ang_p (r := r.mir) HM
      rw [e1, n3, vs, ve, g] at t
      have k1 : (S.flip r s).ang ((S.flip r s).nx (S.s2 r s)) =
          S.ang (S.pv (S.lk s)) - (1 - (S.ang s + S.ang (S.nx (S.lk s))) - S.gz r s) := by
        rw [flip_nx_q H]
        exact flip_ang_e H
      linarith
    · have t := flip_ang_c (r := r.mir) HM
      rw [n3, vs, ve] at t
      have k1 : (S.flip r s).ang ((S.flip r s).nx (S.pv (S.lk s))) =
          S.ang (S.nx s) + S.ang (S.lk s) := by
        rw [flip_nx_e H]
        exact flip_ang_a H
      linarith
    · have o3 : S.nx x ∉ S.tri s := h.nx_not_mem_tri H.sA hx o1
      have o4 : S.nx x ∉ S.tri (S.lk s) := h.nx_not_mem_tri H.tA hx o2
      have t : (S.mir.flip r.mir s).ang x = S.mir.ang x :=
        flip_ang_out (mir_out h H.sA o1) (mir_out h H.tA o2)
      have t2 : S.mir.ang x = S.ang (S.nx x) := mir_ang h hx
      have k1 : (S.flip r s).ang ((S.flip r s).nx x) = S.ang (S.nx x) := by
        rw [flip_nx_out o1 o2]
        exact flip_ang_out o3 o4
      exact k1.trans (t.trans t2).symm
  · obtain ⟨o1, o2⟩ := H.out h hx
    have hn : ∀ y, y ∉ S.A → (S.flip r s).nx y = S.nx y := fun y hy =>
      flip_nx_out (H.out h hy).1 (H.out h hy).2
    have ho : ∀ y, y ∉ S.A → (S.flip r s).ang y = S.ang y := fun y hy =>
      flip_ang_out (H.out h hy).1 (H.out h hy).2
    have t : (S.mir.flip r.mir s).ang x = S.mir.ang x :=
      flip_ang_out (mir_out h H.sA o1) (mir_out h H.tA o2)
    have t2 : tw3 (S.flip r s).nx (S.flip r s).ang x = tw3 S.nx S.ang x :=
      tw3_out h.nxA hF.nxA hn ho hx
    exact t2.trans t.symm

/-- `ha` is needed here: a demand on the wall `w` stands at `pv w` in the mirror, and this dart can
be `s` -/
theorem mir_flip_am (h : S.Glued) (H : S.Six s) (ha : ∀ x ∈ S.A, S.am x = 0) {r : Rule V}
    (hF : (S.flip r s).Glued) (x : D) :
    (S.flip r s).mir.am x = (S.mir.flip r.mir s).am x := by
  by_cases hx : x ∈ S.A
  · have k1 : (S.flip r s).mir.am x = 0 := mir_am_zero hF ha x hx
    have k2 : S.mir.am x = 0 := mir_am_zero h ha x hx
    exact k1.trans k2.symm
  · have hn : ∀ y, y ∉ S.A → (S.flip r s).nx y = S.nx y := fun y hy =>
      flip_nx_out (H.out h hy).1 (H.out h hy).2
    have t2 : tw3 (S.flip r s).nx S.am x = tw3 S.nx S.am x :=
      tw3_out h.nxA hF.nxA hn (fun _ _ => rfl) hx
    exact t2

/-- **The mirror image of a flip is the flip of the mirror image, with the mirrored rule**, if no
vertex carries a demand -/
theorem mir_flip {r : Rule V} (h : S.Piece ln o) (hs : S.Flp s) (ha : ∀ x ∈ S.A, S.am x = 0) :
    (S.flip r s).mir = S.mir.flip r.mir s := by
  have hg : S.Glued := h.toGlued
  have l : S.Link s := hs.1
  have l' : S.mir.Link s := l
  have H : S.Six s := h.six l
  have HM : S.mir.Six s := (h.mir ha).six l'
  have hF : (S.flip r s).Glued := (h.flip (r := r) hs).toGlued
  have k1 : (S.flip r s).mir.nx = (S.mir.flip r.mir s).nx := by
    funext x
    exact mir_flip_nx hg H HM hF x
  have k2 : (S.flip r s).mir.org = (S.mir.flip r.mir s).org := by
    funext x
    exact mir_flip_org hg H HM hF x
  have k3 : (S.flip r s).mir.ang = (S.mir.flip r.mir s).ang := by
    funext x
    exact mir_flip_ang hg h.sum1 H HM hF x
  have k4 : (S.flip r s).mir.am = (S.mir.flip r.mir s).am := by
    funext x
    exact mir_flip_am hg H ha hF x
  exact Reg.ext rfl k1 rfl k2 k3 rfl k4

end FlipMirror

/-! ## The fan in the mirror -/
section RowMirror
variable {S : Reg D V} {z : V} {m : ℕ} {ρ : ℕ → D} {ln : V → ℕ} {o : ℕ}

/-- the fan of `z`, read from its other end; there may be demands at vertices -/
theorem Row.mir (h : S.Glued) (R : S.Row z m ρ) :
    S.mir.Row z m fun i => S.pv (ρ (m - 1 - i)) := by
  have hm : 0 < m := R.pos
  have c1 : ∀ x, (x ∈ S.A ∧ S.mir.org x = z) ↔ ∃ i < m, S.pv (ρ (m - 1 - i)) = x := by
    intro x
    constructor
    · rintro ⟨hx, e⟩
      have e' : S.org (S.nx x) = z := (mir_org h hx).symm.trans e
      obtain ⟨j, hj, ej⟩ := R.index (h.nxA x hx) e'
      have a : m - 1 - (m - 1 - j) = j := by omega
      refine ⟨m - 1 - j, by omega, ?_⟩
      rw [a, ej]
      exact h.pv_nx hx
    · rintro ⟨i, hi, e⟩
      have hj : m - 1 - i < m := by omega
      have aj : ρ (m - 1 - i) ∈ S.A := R.memA hj
      have ap : S.pv (ρ (m - 1 - i)) ∈ S.A := h.pvA aj
      have k : S.mir.org (S.pv (ρ (m - 1 - i))) = z :=
        (mir_org h ap).trans ((h.dst_pv aj).trans (R.org_eq hj))
      rw [e] at ap k
      exact ⟨ap, k⟩
  have c2 : ∀ i j, i < m → j < m → S.pv (ρ (m - 1 - i)) = S.pv (ρ (m - 1 - j)) → i = j := by
    intro i j hi hj e
    have li : m - 1 - i < m := by omega
    have lj : m - 1 - j < m := by omega
    have k : S.nx (S.pv (ρ (m - 1 - i))) = S.nx (S.pv (ρ (m - 1 - j))) := congrArg S.nx e
    rw [h.nx_pv (R.memA li), h.nx_pv (R.memA lj)] at k
    have q : m - 1 - i = m - 1 - j := R.index_inj li lj k
    omega
  have c3 : S.Wall (S.pv (ρ (m - 1 - 0))) := by
    rw [Nat.sub_zero]
    exact R.last
  have c4 : S.Wall (S.mir.pv (S.pv (ρ (m - 1 - (m - 1))))) := by
    have a : m - 1 - (m - 1) = 0 := by omega
    have a0 : ρ 0 ∈ S.A := R.memA hm
    rw [a, mir_pv h (h.pvA a0), h.nx_pv a0]
    exact R.first
  have c5 : ∀ i, i + 1 < m → S.Link (S.mir.pv (S.pv (ρ (m - 1 - i)))) ∧
      S.pv (ρ (m - 1 - (i + 1))) = S.lk (S.mir.pv (S.pv (ρ (m - 1 - i)))) := by
    intro i hi
    obtain ⟨j, e1, e2, hj⟩ : ∃ j, m - 1 - i = j + 1 ∧ m - 1 - (i + 1) = j ∧ j + 1 < m :=
      ⟨m - 1 - (i + 1), by omega, rfl, by omega⟩
    have aj : ρ (j + 1) ∈ S.A := R.memA hj
    have k : S.mir.pv (S.pv (ρ (j + 1))) = ρ (j + 1) := by
      rw [mir_pv h (h.pvA aj)]
      exact h.nx_pv aj
    rw [e1, e2, k]
    exact ⟨R.link_succ h hj, (R.lk_succ h hj).symm⟩
  exact
    { mem := c1
      inj := fun i hi j hj e => c2 i j (Set.mem_Iio.1 hi) (Set.mem_Iio.1 hj) e
      pos := hm
      first := c3
      last := c4
      step := c5 }

theorem Neat.mir (N : S.Neat ln o) (ha : ∀ x ∈ S.A, S.am x = 0) : S.mir.Neat ln o := by
  have hg : S.Glued := N.piece.toGlued
  have c1 : ∀ x, ¬ S.mir.Leaf x := by
    intro x l
    have hx : x ∈ S.A := l.1
    exact N.no_leaf x ((mir_leaf hg hx).1 l)
  have c2 : ∀ x, S.Link x → ln (S.mir.org x) ≠ ln (S.mir.dst x) := by
    intro x l
    rw [mir_org hg l.1, mir_dst hg l.1]
    exact (N.two_lines x l).symm
  have c3 : ∀ x y, S.Link x → S.Link y → S.mir.org x = S.mir.org y →
      S.mir.dst x = S.mir.dst y → x = y := by
    intro x y lx ly e1 e2
    rw [mir_org hg lx.1, mir_org hg ly.1] at e1
    rw [mir_dst hg lx.1, mir_dst hg ly.1] at e2
    exact N.no_double x y lx ly e2 e1
  exact
    { piece := N.piece.mir ha
      ex := N.ex.mir N.piece
      no_leaf := c1
      two_lines := c2
      no_double := c3 }

/-- the triangles at `z` are the same -/
theorem mir_kite (h : S.Glued) (ha : ∀ x ∈ S.A, S.am x = 0) (z : V) : S.mir.kite z = S.kite z := by
  have hM : S.mir.Glued := h.mir ha
  ext y
  constructor
  · intro hy
    obtain ⟨a, k⟩ := hM.mem_kite_hit.1 hy
    have a' : y ∈ S.A := a
    exact h.mem_kite_hit.2 ⟨a', (mir_hit h a').1 k⟩
  · intro hy
    obtain ⟨a, k⟩ := h.mem_kite_hit.1 hy
    have a' : y ∈ S.mir.A := a
    exact hM.mem_kite_hit.2 ⟨a', (mir_hit h a).2 k⟩

end RowMirror

end Reg

/-! ## Allowed flips in the mirror -/
section ReachMirror
variable {D V : Type} [DecidableEq D] {r : Rule V} {d : D} {S T : Reg D V} {ln : V → ℕ} {o : ℕ}

/-- `Reach.mir`, with what is needed for the induction -/
theorem Reach.mir_all (h : S.Piece ln o) (ha : ∀ x ∈ S.A, S.am x = 0) (R : Reach r d S T) :
    T.Piece ln o ∧ T.A = S.A ∧ T.am = S.am ∧ Reach r.mir d S.mir T.mir := by
  induction R with
  | refl => exact ⟨h, rfl, rfl, Reach.refl⟩
  | @step U z _ hf hx ih =>
    obtain ⟨hU, eA, eam, RU⟩ := ih
    have hg : U.Glued := hU.toGlued
    have l : U.Link z := hf.1
    have ha' : ∀ x ∈ U.A, U.am x = 0 := by
      intro x hx
      rw [eA] at hx
      rw [eam]
      exact ha x hx
    have e : (U.flip r z).mir = U.mir.flip r.mir z := Reg.mir_flip hU hf ha'
    have f' : U.mir.Flp z := (Reg.mir_flp hg l.1).2 hf
    have x' : U.mir.Free d z := Reg.Free.mir hg l hx
    have R' : Reach r.mir d S.mir (U.mir.flip r.mir z) := Reach.step RU f' x'
    refine ⟨hU.flip hf, eA, eam, ?_⟩
    rw [e]
    exact R'

/-- without demands at vertices, allowed flips are allowed flips in the mirror -/
theorem Reach.mir (h : S.Piece ln o) (ha : ∀ x ∈ S.A, S.am x = 0) (R : Reach r d S T) :
    Reach r.mir d S.mir T.mir :=
  (Reach.mir_all h ha R).2.2.2

/-- back from the mirror -/
theorem Reach.of_mir (h : S.Piece ln o) (ha : ∀ x ∈ S.A, S.am x = 0)
    (R : Reach r.mir d S.mir T) : Reach r d S T.mir ∧ T.Glued ∧ T.A = S.A := by
  have hM : S.mir.Piece ln o := h.mir ha
  have haM : ∀ x ∈ S.mir.A, S.mir.am x = 0 := Reg.mir_am_zero h.toGlued ha
  obtain ⟨p, eA, _, q⟩ := Reach.mir_all hM haM R
  rw [Rule.mir_mir, Reg.mir_mir] at q
  exact ⟨q, p.toGlued, eA⟩

/-- a good set found after flips in the mirror is a good set after flips in `S` -/
theorem Reg.good_of_mir {G : Finset V} (h : S.Piece ln o) (ha : ∀ x ∈ S.A, S.am x = 0)
    (hd : d ∈ S.A) (R : Reach r.mir d S.mir T) (k : T.Good G d) :
    Reach r d S T.mir ∧ T.mir.Good G d := by
  obtain ⟨q, hT, eA⟩ := Reach.of_mir h ha R
  have hd' : d ∈ T.A := by
    rw [eA]
    exact hd
  exact ⟨q, Reg.Good.mir hT hd' k⟩

/-- **If Theorem 2.8 holds for the mirror image, it holds for `S`** -/
theorem Reg.Kf.of_mir (h : S.Piece ln o) (ha : ∀ x ∈ S.A, S.am x = 0) (hd : d ∈ S.A)
    (k : S.mir.Kf r.mir d) : S.Kf r d := by
  intro n hn
  have hn' : S.mir.val6 ≤ 18 * n + 6 := by
    rw [Reg.val6_mir h.toGlued]
    exact hn
  obtain ⟨T, R, G, hG, q⟩ := k n hn'
  obtain ⟨R', q'⟩ := Reg.good_of_mir h ha hd R q
  exact ⟨T.mir, R', G, hG, q'⟩

end ReachMirror

end VertexGuards
