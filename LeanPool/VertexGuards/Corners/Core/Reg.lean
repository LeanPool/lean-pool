/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.ByContra

/-! # Triangles, links, parts, components

Elementary facts about glued triangles: the three sides of a triangle, the two darts of a link, the
number `val6` for a part (`val6_split`: this is how weights add up when `S` is cut into two parts,
see equation (2.3)), and connected components (`cmp`). No angles occur in this file.

The names of the lemmas about `h : S.Glued` begin with `Glued.`, so one can write `h.tri_card hx`.
Many of these names also work without the prefix (`tri_card h hx`): see `export` at the end. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

/-! ## Triangles, without `DecidableEq` -/
section Plain
variable {D V : Type} {S : Reg D V} {x y : D} {B C : Finset D}

/-- the side before a side in use is in use -/
theorem Glued.pvA (h : S.Glued) (hx : x ∈ S.A) : S.pv x ∈ S.A :=
  h.nxA (S.nx x) (h.nxA x hx)
theorem Glued.nx_pv (h : S.Glued) (hx : x ∈ S.A) : S.nx (S.pv x) = x :=
  h.nx3 x hx
theorem Glued.pv_nx (h : S.Glued) (hx : x ∈ S.A) : S.pv (S.nx x) = x :=
  h.nx3 x hx
/-- the side before the one before `x` is the one after `x` -/
theorem Glued.pv_pv (h : S.Glued) (hx : x ∈ S.A) : S.pv (S.pv x) = S.nx x :=
  h.nx3 (S.nx x) (h.nxA x hx)
/-- the side before `x` ends where `x` starts -/
theorem Glued.dst_pv (h : S.Glued) (hx : x ∈ S.A) : S.dst (S.pv x) = S.org x :=
  congrArg S.org (h.nx_pv hx)

/-- the three sides of a triangle are different: `pv x ≠ x` -/
theorem Glued.pv_ne (h : S.Glued) (hx : x ∈ S.A) : S.pv x ≠ x := by
  intro e
  have e1 : S.nx (S.pv x) = S.nx x := congrArg S.nx e
  have e2 : S.nx (S.pv x) = x := h.nx_pv hx
  exact h.nx1 x hx (e1.symm.trans e2)

/-- the three sides of a triangle are different: `nx x ≠ pv x` -/
theorem Glued.nx_ne_pv (h : S.Glued) (hx : x ∈ S.A) : S.nx x ≠ S.pv x := by
  intro e
  have e1 : S.nx (S.nx x) = S.nx x := e.symm
  exact h.nx1 (S.nx x) (h.nxA x hx) e1

theorem Glued.nx_inj (h : S.Glued) (hx : x ∈ S.A) (hy : y ∈ S.A) (e : S.nx x = S.nx y) :
    x = y := by
  have e1 : S.pv (S.nx x) = S.pv (S.nx y) := congrArg S.pv e
  rw [h.pv_nx hx, h.pv_nx hy] at e1
  exact e1

theorem Glued.lk_inj (h : S.Glued) (hx : x ∈ S.A) (hy : y ∈ S.A) (e : S.lk x = S.lk y) :
    x = y := by
  have e1 : S.lk (S.lk x) = S.lk (S.lk y) := congrArg S.lk e
  rw [h.lk2 x hx, h.lk2 y hy] at e1
  exact e1

/-- the darts in use form whole triangles -/
theorem Glued.tset_A (h : S.Glued) : S.TSet S.A :=
  ⟨Finset.Subset.refl S.A, h.nxA⟩

theorem TSet.pv_mem (hB : S.TSet B) (hx : x ∈ B) : S.pv x ∈ B :=
  hB.2 (S.nx x) (hB.2 x hx)

/-! ## Links, without `DecidableEq` -/

/-- the partner of a link is a link -/
theorem Link.symm (h : S.Glued) (hx : S.Link x) : S.Link (S.lk x) := by
  have e : S.lk (S.lk x) = x := h.lk2 x hx.1
  have h1 : S.lk (S.lk x) ∈ S.A := by
    rw [e]
    exact hx.1
  have h2 : S.lk (S.lk x) ≠ S.lk x := by
    rw [e]
    exact fun e1 => hx.2.2 e1.symm
  exact ⟨hx.2.1, h1, h2⟩

theorem Glued.link_lk (h : S.Glued) (hx : x ∈ S.A) : S.Link (S.lk x) ↔ S.Link x := by
  constructor
  · intro h1
    have h2 : S.Link (S.lk (S.lk x)) := Link.symm h h1
    rw [h.lk2 x hx] at h2
    exact h2
  · exact fun h1 => Link.symm h h1

/-! ## Parts, without `DecidableEq` -/

/-- the links of the part `B` are the links of `S` between two darts of `B` -/
theorem link_res (hB : B ⊆ S.A) : (S.res B).Link x ↔ x ∈ B ∧ S.Link x ∧ S.lk x ∈ B := by
  constructor
  · intro h
    have h1 : x ∈ B := h.1
    have h2 : S.lk x ∈ B := h.2.1
    have h3 : S.lk x ≠ x := h.2.2
    exact ⟨h1, ⟨hB h1, hB h2, h3⟩, h2⟩
  · intro h
    exact ⟨h.1, h.2.2, h.2.1.2.2⟩

/-- a set of whole triangles of `S` is again a gluing -/
theorem Glued.res (h : S.Glued) (hB : S.TSet B) : (S.res B).Glued where
  nxA := hB.2
  nx3 := fun x hx => h.nx3 x (hB.1 hx)
  nx1 := fun x hx => h.nx1 x (hB.1 hx)
  lk2 := fun x hx => h.lk2 x (hB.1 hx)
  ends := fun x hx => h.ends x ((link_res hB.1).1 hx).2.1
  dmW := fun x hx h1 h2 => h.dmW x (hB.1 hx) h1 ((link_res hB.1).1 h2).2.1
  amW := fun x hx h1 h2 => h.amW x (hB.1 hx) h1 ((link_res hB.1).1 h2).2.1

/-- whole triangles of `S` inside `B` are whole triangles of the part `B` -/
theorem TSet.res (hC : S.TSet C) (hCB : C ⊆ B) : (S.res B).TSet C :=
  ⟨hCB, hC.2⟩

/-- whole triangles of a part are whole triangles of `S` -/
theorem TSet.of_res (hB : B ⊆ S.A) (hC : (S.res B).TSet C) : S.TSet C := by
  have h1 : C ⊆ B := hC.1
  exact ⟨Finset.Subset.trans h1 hB, hC.2⟩

theorem Glued.closed_A (h : S.Glued) : S.Closed S.A :=
  ⟨h.tset_A, fun _ _ hl => hl.2.1⟩

/-- a set that is closed in a closed part is closed in `S` -/
theorem Closed.of_res (hB : S.Closed B) (hC : (S.res B).Closed C) : S.Closed C := by
  have h1 : C ⊆ B := hC.1.1
  refine ⟨TSet.of_res hB.1.1 hC.1, fun x hx hl => ?_⟩
  have h2 : (S.res B).Link x := (link_res hB.1.1).2 ⟨h1 hx, hl, hB.2 x (h1 hx) hl⟩
  exact hC.2 x hx h2

/-- a set that is closed in `S` is closed in every part that contains it -/
theorem Closed.res (hB : B ⊆ S.A) (hC : S.Closed C) (hCB : C ⊆ B) : (S.res B).Closed C :=
  ⟨TSet.res hC.1 hCB, fun x hx hl => hC.2 x hx ((link_res hB).1 hl).2.1⟩

/-! ## More demands -/

/-- more demands on walls, and at vertices, written on walls: the result is a gluing -/
theorem Glued.more {e a : D → ℕ} (h : S.Glued) (he : ∀ x ∈ S.A, 0 < e x → ¬ S.Link x)
    (ha : ∀ x ∈ S.A, 0 < a x → ¬ S.Link x) : (S.more e a).Glued where
  nxA := h.nxA
  nx3 := h.nx3
  nx1 := h.nx1
  lk2 := h.lk2
  ends := h.ends
  dmW := fun x hx h1 => by
    have h2 : 0 < S.dm x + e x := h1
    change ¬ S.Link x
    rcases Nat.eq_zero_or_pos (S.dm x) with h3 | h3
    · exact he x hx (by omega)
    · exact h.dmW x hx h3
  amW := fun x hx h1 => by
    have h2 : 0 < S.am x + a x := h1
    change ¬ S.Link x
    rcases Nat.eq_zero_or_pos (S.am x) with h3 | h3
    · exact ha x hx (by omega)
    · exact h.amW x hx h3

end Plain

section Dec
variable {D V : Type} [DecidableEq D] {S : Reg D V} {x y : D} {B C : Finset D}

/-! ## Triangles -/

theorem mem_tri_self : x ∈ S.tri x := mem_tri.2 (Or.inl rfl)
theorem nx_mem_tri : S.nx x ∈ S.tri x := mem_tri.2 (Or.inr (Or.inl rfl))
theorem pv_mem_tri : S.pv x ∈ S.tri x := mem_tri.2 (Or.inr (Or.inr rfl))

/-- a triangle has three sides -/
theorem Glued.tri_card (h : S.Glued) (hx : x ∈ S.A) : (S.tri x).card = 3 := by
  have h1 : x ∉ ({S.nx x, S.pv x} : Finset D) := by
    intro hm
    rcases Finset.mem_insert.1 hm with e | e
    · exact h.nx1 x hx e.symm
    · exact h.pv_ne hx (Finset.mem_singleton.1 e).symm
  have h2 : S.nx x ∉ ({S.pv x} : Finset D) :=
    fun hm => h.nx_ne_pv hx (Finset.mem_singleton.1 hm)
  have e0 : (S.tri x).card = (insert x ({S.nx x, S.pv x} : Finset D)).card := rfl
  have e1 : (insert x ({S.nx x, S.pv x} : Finset D)).card =
      ({S.nx x, S.pv x} : Finset D).card + 1 := Finset.card_insert_of_notMem h1
  have e2 : ({S.nx x, S.pv x} : Finset D).card = ({S.pv x} : Finset D).card + 1 :=
    Finset.card_insert_of_notMem h2
  have e3 : ({S.pv x} : Finset D).card = 1 := Finset.card_singleton (S.pv x)
  omega

theorem Glued.tri_sub (h : S.Glued) (hx : x ∈ S.A) : S.tri x ⊆ S.A := by
  intro y hy
  rcases mem_tri.1 hy with e | e | e
  · rw [e]; exact hx
  · rw [e]; exact h.nxA x hx
  · rw [e]; exact h.pvA hx

theorem Glued.tri_nx (h : S.Glued) (hx : x ∈ S.A) : S.tri (S.nx x) = S.tri x := by
  have e1 : S.nx (S.nx x) = S.pv x := rfl
  have e2 : S.pv (S.nx x) = x := h.pv_nx hx
  ext z
  rw [mem_tri, mem_tri, e1, e2]
  constructor
  · rintro (h1 | h1 | h1)
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
    · exact Or.inl h1
  · rintro (h1 | h1 | h1)
    · exact Or.inr (Or.inr h1)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)

theorem Glued.tri_pv (h : S.Glued) (hx : x ∈ S.A) : S.tri (S.pv x) = S.tri x := by
  have e1 : S.tri (S.nx (S.pv x)) = S.tri (S.pv x) := h.tri_nx (h.pvA hx)
  have e2 : S.nx (S.pv x) = x := h.nx_pv hx
  rw [e2] at e1
  exact e1.symm

/-- the triangle of each of its sides is the same -/
theorem Glued.tri_eq (h : S.Glued) (hx : x ∈ S.A) (hy : y ∈ S.tri x) : S.tri y = S.tri x := by
  rcases mem_tri.1 hy with e | e | e
  · rw [e]
  · rw [e]; exact h.tri_nx hx
  · rw [e]; exact h.tri_pv hx

theorem Glued.mem_tri_symm (h : S.Glued) (hx : x ∈ S.A) (hy : y ∈ S.tri x) : x ∈ S.tri y := by
  rw [h.tri_eq hx hy]
  exact mem_tri_self

/-- one triangle is a set of whole triangles -/
theorem Glued.tset_tri (h : S.Glued) (hx : x ∈ S.A) : S.TSet (S.tri x) := by
  refine ⟨h.tri_sub hx, fun y hy => ?_⟩
  have h1 : S.nx y ∈ S.tri y := nx_mem_tri
  rw [h.tri_eq hx hy] at h1
  exact h1

/-- a set of whole triangles contains the triangle of each of its darts -/
theorem TSet.tri_sub (hB : S.TSet B) (hx : x ∈ B) : S.tri x ⊆ B := by
  intro y hy
  rcases mem_tri.1 hy with e | e | e
  · rw [e]; exact hx
  · rw [e]; exact hB.2 x hx
  · rw [e]; exact hB.pv_mem hx

theorem TSet.union (hB : S.TSet B) (hC : S.TSet C) : S.TSet (B ∪ C) := by
  refine ⟨Finset.union_subset hB.1 hC.1, fun x hx => ?_⟩
  rcases Finset.mem_union.1 hx with h1 | h1
  · exact Finset.mem_union_left C (hB.2 x h1)
  · exact Finset.mem_union_right B (hC.2 x h1)

theorem TSet.inter (hB : S.TSet B) (hC : S.TSet C) : S.TSet (B ∩ C) := by
  refine ⟨fun x hx => hB.1 (Finset.mem_inter.1 hx).1, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hx
  exact Finset.mem_inter.2 ⟨hB.2 x h1, hC.2 x h2⟩

theorem TSet.sdiff (h : S.Glued) (hB : S.TSet B) (hC : S.TSet C) : S.TSet (B \ C) := by
  refine ⟨fun x hx => hB.1 (Finset.mem_sdiff.1 hx).1, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
  refine Finset.mem_sdiff.2 ⟨hB.2 x h1, fun h3 => h2 ?_⟩
  have h4 : S.pv (S.nx x) ∈ C := hC.pv_mem h3
  rw [h.pv_nx (hB.1 h1)] at h4
  exact h4

/-- the triangles outside `B` -/
theorem TSet.compl (h : S.Glued) (hB : S.TSet B) : S.TSet (S.A \ B) :=
  TSet.sdiff h h.tset_A hB

omit [DecidableEq D] in
/-- a set of whole triangles has three darts for each triangle -/
theorem TSet.three_dvd (h : S.Glued) (hB : S.TSet B) : 3 ∣ B.card := by
  classical
  induction B using Finset.strongInduction with
  | H B ih =>
    rcases Finset.eq_empty_or_nonempty B with e | ⟨x, hx⟩
    · have h1 : B.card = 0 := Finset.card_eq_zero.2 e
      omega
    · have hxA : x ∈ S.A := hB.1 hx
      have h1 : S.tri x ⊆ B := hB.tri_sub hx
      have h2 : B \ S.tri x ⊂ B := Finset.sdiff_ssubset h1 ⟨x, mem_tri_self⟩
      have h3 : 3 ∣ (B \ S.tri x).card :=
        ih (B \ S.tri x) h2 (TSet.sdiff h hB (h.tset_tri hxA))
      have h4 : (B \ S.tri x).card + (S.tri x).card = B.card :=
        Finset.card_sdiff_add_card_eq_card h1
      have h5 : (S.tri x).card = 3 := h.tri_card hxA
      omega

omit [DecidableEq D] in
/-- in a sum over whole triangles, every side can be replaced by the next one -/
theorem Glued.sum_nx {M : Type*} [AddCommMonoid M] (h : S.Glued) (hB : S.TSet B) (f : D → M) :
    ∑ x ∈ B, f (S.nx x) = ∑ x ∈ B, f x := by
  have h1 : ∀ x ∈ B, S.nx x ∈ B := hB.2
  have h2 : ∀ x ∈ B, S.pv x ∈ B := fun x hx => hB.pv_mem hx
  have h3 : ∀ x ∈ B, S.pv (S.nx x) = x := fun x hx => h.pv_nx (hB.1 hx)
  have h4 : ∀ x ∈ B, S.nx (S.pv x) = x := fun x hx => h.nx_pv (hB.1 hx)
  exact Finset.sum_nbij' S.nx S.pv h1 h2 h3 h4 fun _ _ => rfl

omit [DecidableEq D] in
/-- the same for the side before -/
theorem Glued.sum_pv {M : Type*} [AddCommMonoid M] (h : S.Glued) (hB : S.TSet B) (f : D → M) :
    ∑ x ∈ B, f (S.pv x) = ∑ x ∈ B, f x := by
  have h1 : ∑ x ∈ B, f (S.nx (S.nx x)) = ∑ x ∈ B, f (S.nx x) :=
    h.sum_nx hB fun x => f (S.nx x)
  exact h1.trans (h.sum_nx hB f)

/-! ## Links -/

omit [DecidableEq D] in
/-- a function with the same value on both darts of every link adds up to 0 modulo 2 -/
theorem Link.pair_sum (h : S.Glued) (B : Finset D) (hB : ∀ x ∈ B, S.Link x ∧ S.lk x ∈ B)
    (f : D → ZMod 2) (hf : ∀ x ∈ B, f (S.lk x) = f x) : ∑ x ∈ B, f x = 0 := by
  have two : ∀ a : ZMod 2, a + a = 0 := by decide
  have h1 : ∀ x (_ : x ∈ B), f x + f (S.lk x) = 0 := by
    intro x hx
    rw [hf x hx]
    exact two (f x)
  have h2 : ∀ x (_ : x ∈ B), f x ≠ 0 → S.lk x ≠ x := fun x hx _ => (hB x hx).1.2.2
  have h3 : ∀ x (_ : x ∈ B), S.lk x ∈ B := fun x hx => (hB x hx).2
  have h4 : ∀ x (_ : x ∈ B), S.lk (S.lk x) = x := fun x hx => h.lk2 x (hB x hx).1.1
  exact Finset.sum_involution (fun x _ => S.lk x) h1 h2 h3 h4

/-- the darts of the links come in pairs -/
theorem Glued.even_Lks (h : S.Glued) : 2 ∣ S.Lks.card := by
  have h0 : ∀ x ∈ S.Lks, S.Link x ∧ S.lk x ∈ S.Lks := by
    intro x hx
    have h1 : S.Link x := mem_Lks.1 hx
    exact ⟨h1, mem_Lks.2 (Link.symm h h1)⟩
  have h1 : ∑ _x ∈ S.Lks, (1 : ZMod 2) = 0 :=
    Link.pair_sum h S.Lks h0 (fun _ => 1) fun _ _ => rfl
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  exact (ZMod.natCast_eq_zero_iff S.Lks.card 2).1 h1

/-- every side is a wall or a link -/
theorem card_split (S : Reg D V) : S.A.card = S.W.card + S.Lks.card := by
  have h1 : S.Lks.card + S.W.card = S.A.card :=
    Finset.card_filter_add_card_filter_not (s := S.A) (fun x => S.Link x)
  omega

/-- `val6` is divisible by 6; it is `6 (w - 1)` for the weight `w` -/
theorem Glued.six_dvd (h : S.Glued) : 6 ∣ S.val6 := by
  have h1 : 3 ∣ S.A.card := TSet.three_dvd h h.tset_A
  have h2 : 2 ∣ S.Lks.card := h.even_Lks
  have h3 : S.A.card = S.W.card + S.Lks.card := card_split S
  have h4 : S.val6 = S.A.card + 3 * S.W.card + 6 * (∑ x ∈ S.A, S.dm x) +
      12 * (∑ x ∈ S.A, S.am x) := rfl
  omega

/-! ## Parts -/

/-- the walls of a part: the walls of `S` in it, and the links that leave it -/
theorem wall_res (hB : B ⊆ S.A) :
    (S.res B).Wall x ↔ (S.Wall x ∧ x ∈ B) ∨ x ∈ S.exits B := by
  constructor
  · intro h0
    have h1 : x ∈ B := h0.1
    have h2 : ¬ (S.res B).Link x := h0.2
    by_cases h3 : S.Link x
    · have h4 : S.lk x ∉ B := fun h5 => h2 ((link_res hB).2 ⟨h1, h3, h5⟩)
      exact Or.inr (mem_exits.2 ⟨h1, h3, h4⟩)
    · exact Or.inl ⟨⟨hB h1, h3⟩, h1⟩
  · intro h0
    rcases h0 with ⟨h1, h2⟩ | h1
    · exact ⟨h2, fun h3 => h1.2 ((link_res hB).1 h3).2.1⟩
    · obtain ⟨h2, h3, h4⟩ := mem_exits.1 h1
      exact ⟨h2, fun h5 => h4 ((link_res hB).1 h5).2.2⟩

/-- the same for the sets -/
theorem W_res (hB : B ⊆ S.A) : (S.res B).W = (S.W ∩ B) ∪ S.exits B := by
  ext x
  have h1 : x ∈ (S.res B).W ↔ (S.res B).Wall x := mem_W
  have h2 : (S.res B).Wall x ↔ (S.Wall x ∧ x ∈ B) ∨ x ∈ S.exits B := wall_res hB
  have h3 : x ∈ (S.W ∩ B) ∪ S.exits B ↔ (S.Wall x ∧ x ∈ B) ∨ x ∈ S.exits B := by
    rw [Finset.mem_union, Finset.mem_inter, mem_W]
  exact (h1.trans h2).trans h3.symm

/-- no side is a wall of a part for both reasons -/
theorem disjoint_W_exits (S : Reg D V) (B : Finset D) : Disjoint (S.W ∩ B) (S.exits B) := by
  refine Finset.disjoint_left.2 fun x h1 h2 => ?_
  have h3 : S.Wall x := mem_W.1 (Finset.mem_inter.1 h1).1
  exact h3.2 (mem_exits.1 h2).2.1

/-- the number of walls of a part -/
theorem card_W_res (hB : B ⊆ S.A) :
    (S.res B).W.card = (S.W ∩ B).card + (S.exits B).card := by
  rw [W_res hB]
  exact Finset.card_union_of_disjoint (disjoint_W_exits S B)

/-- a link that leaves `B` leaves the rest in the other direction -/
theorem Glued.lk_exit (h : S.Glued) (hx : x ∈ S.exits B) : S.lk x ∈ S.exits (S.A \ B) := by
  obtain ⟨h1, h2, h3⟩ := mem_exits.1 hx
  have e : S.lk (S.lk x) = x := h.lk2 x h2.1
  have h4 : S.lk x ∈ S.A \ B := Finset.mem_sdiff.2 ⟨h2.2.1, h3⟩
  have h5 : S.lk (S.lk x) ∉ S.A \ B := by
    rw [e]
    exact fun h6 => (Finset.mem_sdiff.1 h6).2 h1
  exact mem_exits.2 ⟨h4, Link.symm h h2, h5⟩

/-- the same from the other side -/
theorem Glued.lk_exit_compl (h : S.Glued) (hx : x ∈ S.exits (S.A \ B)) : S.lk x ∈ S.exits B := by
  obtain ⟨h1, h2, h3⟩ := mem_exits.1 hx
  have e : S.lk (S.lk x) = x := h.lk2 x h2.1
  have h4 : S.lk x ∈ B := by
    by_contra h5
    exact h3 (Finset.mem_sdiff.2 ⟨h2.2.1, h5⟩)
  have h5 : S.lk (S.lk x) ∉ B := by
    rw [e]
    exact (Finset.mem_sdiff.1 h1).2
  exact mem_exits.2 ⟨h4, Link.symm h h2, h5⟩

/-- as many links lead from `B` to the rest as from the rest to `B` -/
theorem Glued.exits_compl (h : S.Glued) (_hB : S.TSet B) :
    (S.exits (S.A \ B)).card = (S.exits B).card := by
  have h1 : ∀ x (_ : x ∈ S.exits (S.A \ B)), S.lk x ∈ S.exits B :=
    fun x hx => h.lk_exit_compl hx
  have h2 : ∀ x (_ : x ∈ S.exits B), S.lk x ∈ S.exits (S.A \ B) :=
    fun x hx => h.lk_exit hx
  have h3 : ∀ x (_ : x ∈ S.exits (S.A \ B)), S.lk (S.lk x) = x :=
    fun x hx => h.lk2 x (mem_exits.1 hx).2.1.1
  have h4 : ∀ x (_ : x ∈ S.exits B), S.lk (S.lk x) = x :=
    fun x hx => h.lk2 x (mem_exits.1 hx).2.1.1
  exact Finset.card_bij' (fun x _ => S.lk x) (fun x _ => S.lk x) h1 h2 h3 h4

/-- no link leaves `B` exactly if `B` is closed -/
theorem exits_eq_empty (hB : S.TSet B) : S.exits B = ∅ ↔ S.Closed B := by
  constructor
  · intro h0
    refine ⟨hB, fun x hx hl => ?_⟩
    by_contra h1
    have h2 : x ∈ S.exits B := mem_exits.2 ⟨hx, hl, h1⟩
    rw [h0] at h2
    exact Finset.notMem_empty x h2
  · intro h0
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨h1, h2, h3⟩ := mem_exits.1 hx
    exact h3 (h0.2 x h1 h2)

/-- `val6` of a part, counted in `S` -/
theorem val6_res (hB : B ⊆ S.A) :
    (S.res B).val6 = B.card + 3 * ((S.W ∩ B).card + (S.exits B).card) +
      6 * (∑ x ∈ B, S.dm x) + 12 * (∑ x ∈ B, S.am x) := by
  have e1 : (S.res B).val6 = B.card + 3 * (S.res B).W.card +
      6 * (∑ x ∈ B, S.dm x) + 12 * (∑ x ∈ B, S.am x) := rfl
  have e2 : (S.res B).W.card = (S.W ∩ B).card + (S.exits B).card := card_W_res hB
  omega

/-- the walls of `S` in `B` and in the rest -/
theorem card_W_cut (S : Reg D V) (B : Finset D) :
    (S.W ∩ (S.A \ B)).card + (S.W ∩ B).card = S.W.card := by
  have h1 : S.W ∩ (S.A \ B) = S.W \ B := by
    ext x
    constructor
    · intro h2
      obtain ⟨h3, h4⟩ := Finset.mem_inter.1 h2
      exact Finset.mem_sdiff.2 ⟨h3, (Finset.mem_sdiff.1 h4).2⟩
    · intro h2
      obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 h2
      have h5 : S.Wall x := mem_W.1 h3
      exact Finset.mem_inter.2 ⟨h3, Finset.mem_sdiff.2 ⟨h5.1, h4⟩⟩
  rw [h1]
  exact Finset.card_sdiff_add_card_inter S.W B

/-- `S` is cut into `B` and the rest. Every link between them makes one new wall on each side. For
the weights this says: `w(B) + w(S - B) = w(S) + 1 +` the number of links between `B` and `S - B` -/
theorem Glued.val6_split (h : S.Glued) (hB : S.TSet B) :
    (S.res B).val6 + (S.res (S.A \ B)).val6 = S.val6 + 6 * (S.exits B).card := by
  have h0 : S.A \ B ⊆ S.A := Finset.sdiff_subset
  have h1 : (S.res B).val6 = B.card + 3 * ((S.W ∩ B).card + (S.exits B).card) +
      6 * (∑ x ∈ B, S.dm x) + 12 * (∑ x ∈ B, S.am x) := val6_res hB.1
  have h2 : (S.res (S.A \ B)).val6 =
      (S.A \ B).card + 3 * ((S.W ∩ (S.A \ B)).card + (S.exits (S.A \ B)).card) +
      6 * (∑ x ∈ S.A \ B, S.dm x) + 12 * (∑ x ∈ S.A \ B, S.am x) := val6_res h0
  have h3 : (S.exits (S.A \ B)).card = (S.exits B).card := h.exits_compl hB
  have h4 : (S.A \ B).card + B.card = S.A.card := Finset.card_sdiff_add_card_eq_card hB.1
  have h5 : (S.W ∩ (S.A \ B)).card + (S.W ∩ B).card = S.W.card := card_W_cut S B
  have h6 : (∑ x ∈ S.A \ B, S.dm x) + (∑ x ∈ B, S.dm x) = ∑ x ∈ S.A, S.dm x :=
    Finset.sum_sdiff hB.1
  have h7 : (∑ x ∈ S.A \ B, S.am x) + (∑ x ∈ B, S.am x) = ∑ x ∈ S.A, S.am x :=
    Finset.sum_sdiff hB.1
  have h8 : S.val6 = S.A.card + 3 * S.W.card + 6 * (∑ x ∈ S.A, S.dm x) +
      12 * (∑ x ∈ S.A, S.am x) := rfl
  omega

/-- the links that leave `C` inside the part `B` -/
theorem exits_res (hB : B ⊆ S.A) (hC : C ⊆ B) :
    (S.res B).exits C = (S.exits C).filter fun x => S.lk x ∈ B := by
  ext x
  constructor
  · intro h0
    obtain ⟨h1, h2, h3⟩ := mem_exits.1 h0
    obtain ⟨_, h4, h5⟩ := (link_res hB).1 h2
    have h6 : S.lk x ∉ C := h3
    exact Finset.mem_filter.2 ⟨mem_exits.2 ⟨h1, h4, h6⟩, h5⟩
  · intro h0
    obtain ⟨h1, h5⟩ := Finset.mem_filter.1 h0
    obtain ⟨h2, h3, h4⟩ := mem_exits.1 h1
    have h6 : (S.res B).Link x := (link_res hB).2 ⟨hC h2, h3, h5⟩
    have h7 : (S.res B).lk x ∉ C := h4
    exact mem_exits.2 ⟨h2, h6, h7⟩

/-! ## Connected sets and components -/

/-- a closed set of `E` meets every smaller part `B` in a closed set of `B` -/
theorem Closed.trace {E : Finset D} (hBE : B ⊆ E) (tB : S.TSet B) (hC : (S.res E).Closed C) :
    (S.res B).Closed (C ∩ B) := by
  have t1 : ∀ x ∈ C ∩ B, S.nx x ∈ C ∩ B := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hx
    have h3 : S.nx x ∈ C := hC.1.2 x h1
    exact Finset.mem_inter.2 ⟨h3, tB.2 x h2⟩
  have t2 : ∀ x ∈ C ∩ B, (S.res B).Link x → S.lk x ∈ C ∩ B := by
    intro x hx hl
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hx
    have h3 : S.lk x ∈ B := hl.2.1
    have h4 : S.lk x ≠ x := hl.2.2
    have h5 : (S.res E).Link x := ⟨hBE h2, hBE h3, h4⟩
    have h6 : S.lk x ∈ C := hC.2 x h1 h5
    exact Finset.mem_inter.2 ⟨h6, h3⟩
  exact ⟨⟨fun x hx => (Finset.mem_inter.1 hx).2, t1⟩, t2⟩

/-- the rest of a closed set is closed -/
theorem Closed.compl (h : S.Glued) (hB : S.Closed B) : S.Closed (S.A \ B) := by
  refine ⟨TSet.compl h hB.1, fun x hx hl => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
  refine Finset.mem_sdiff.2 ⟨hl.2.1, fun h3 => h2 ?_⟩
  have h4 : S.lk (S.lk x) ∈ B := hB.2 (S.lk x) h3 (Link.symm h hl)
  rw [h.lk2 x h1] at h4
  exact h4

/-- if `S` is connected, a link leaves every nonempty set of triangles other than `S` -/
theorem Conn.exit (hc : S.Conn) (hB : S.TSet B) (hne : B.Nonempty) (hp : B ≠ S.A) :
    (S.exits B).Nonempty := by
  refine Finset.nonempty_of_ne_empty fun h0 => hp ?_
  exact hc.2 B ((exits_eq_empty hB).1 h0) hne

/-- The component of `x`: all darts that lie in every closed set with `x`. For `x ∉ S.A` this is all
of `S.A`, so the lemmas below ask for `x ∈ S.A`. -/
def cmp (S : Reg D V) (x : D) : Finset D :=
  S.A.filter fun y => ∀ B ∈ S.A.powerset, S.Closed B → x ∈ B → y ∈ B

theorem mem_cmp : y ∈ S.cmp x ↔ y ∈ S.A ∧ ∀ B, S.Closed B → x ∈ B → y ∈ B := by
  constructor
  · intro h0
    have h3 : y ∈ S.A.filter fun y => ∀ B ∈ S.A.powerset, S.Closed B → x ∈ B → y ∈ B := h0
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h3
    exact ⟨h1, fun B hB => h2 B (Finset.mem_powerset.2 hB.1.1) hB⟩
  · intro h0
    have h3 : y ∈ S.A.filter fun y => ∀ B ∈ S.A.powerset, S.Closed B → x ∈ B → y ∈ B :=
      Finset.mem_filter.2 ⟨h0.1, fun B _ => h0.2 B⟩
    exact h3

theorem cmp_sub : S.cmp x ⊆ S.A := fun _ hy => (mem_cmp.1 hy).1

theorem mem_cmp_self (hx : x ∈ S.A) : x ∈ S.cmp x :=
  mem_cmp.2 ⟨hx, fun _ _ h1 => h1⟩

/-- the component is the smallest closed set that contains `x` -/
theorem Closed.cmp_sub (hB : S.Closed B) (hx : x ∈ B) : S.cmp x ⊆ B :=
  fun _ hy => (mem_cmp.1 hy).2 B hB hx

theorem Glued.cmp_closed (h : S.Glued) : S.Closed (S.cmp x) := by
  have t1 : ∀ y ∈ S.cmp x, S.nx y ∈ S.cmp x := by
    intro y hy
    obtain ⟨h1, h2⟩ := mem_cmp.1 hy
    exact mem_cmp.2 ⟨h.nxA y h1, fun B hB hx => hB.1.2 y (h2 B hB hx)⟩
  have t2 : ∀ y ∈ S.cmp x, S.Link y → S.lk y ∈ S.cmp x := by
    intro y hy hl
    obtain ⟨_, h2⟩ := mem_cmp.1 hy
    exact mem_cmp.2 ⟨hl.2.1, fun B hB hx => hB.2 y (h2 B hB hx) hl⟩
  exact ⟨⟨Reg.cmp_sub, t1⟩, t2⟩

/-- if `y` lies in the component of `x`, then `x` lies in that of `y` -/
theorem Glued.cmp_symm (h : S.Glued) (hx : x ∈ S.A) (hy : y ∈ S.cmp x) : x ∈ S.cmp y := by
  obtain ⟨h1, h2⟩ := mem_cmp.1 hy
  by_contra hc
  have h3 : S.Closed (S.A \ S.cmp y) := Closed.compl h h.cmp_closed
  have h4 : y ∈ S.A \ S.cmp y := h2 (S.A \ S.cmp y) h3 (Finset.mem_sdiff.2 ⟨hx, hc⟩)
  exact (Finset.mem_sdiff.1 h4).2 (mem_cmp_self h1)

/-- a component is the component of each of its darts -/
theorem Glued.cmp_eq (h : S.Glued) (hx : x ∈ S.A) (hy : y ∈ S.cmp x) : S.cmp y = S.cmp x := by
  have h1 : S.cmp y ⊆ S.cmp x := Closed.cmp_sub h.cmp_closed hy
  have h2 : S.cmp x ⊆ S.cmp y := Closed.cmp_sub h.cmp_closed (h.cmp_symm hx hy)
  exact Finset.Subset.antisymm h1 h2

/-- a component is connected -/
theorem Glued.cmp_conn (h : S.Glued) (hx : x ∈ S.A) : (S.res (S.cmp x)).Conn := by
  have h0 : x ∈ S.cmp x := mem_cmp_self hx
  refine ⟨⟨x, h0⟩, fun C hC hne => ?_⟩
  obtain ⟨y, hy⟩ := hne
  have h1 : C ⊆ S.cmp x := hC.1.1
  have h2 : S.Closed C := Closed.of_res h.cmp_closed hC
  have h3 : S.cmp y ⊆ C := Closed.cmp_sub h2 hy
  rw [h.cmp_eq hx (h1 hy)] at h3
  have h9 : C = S.cmp x := Finset.Subset.antisymm h1 h3
  exact h9

/-- one triangle is connected -/
theorem Glued.tri_conn (h : S.Glued) (hx : x ∈ S.A) : (S.res (S.tri x)).Conn := by
  have h0 : x ∈ S.tri x := mem_tri_self
  refine ⟨⟨x, h0⟩, fun C hC hne => ?_⟩
  obtain ⟨y, hy⟩ := hne
  have h1 : C ⊆ S.tri x := hC.1.1
  have h2 : S.TSet C := TSet.of_res (h.tri_sub hx) hC.1
  have h3 : S.tri y ⊆ C := h2.tri_sub hy
  rw [h.tri_eq hx (h1 hy)] at h3
  have h9 : C = S.tri x := Finset.Subset.antisymm h1 h3
  exact h9

/-- two connected parts with a link between them form a connected part -/
theorem Conn.union (h : S.Glued) (tB : S.TSet B) (tC : S.TSet C) (hB : (S.res B).Conn)
    (hC : (S.res C).Conn) (hx : x ∈ B) (hl : S.Link x) (hy : S.lk x ∈ C) :
    (S.res (B ∪ C)).Conn := by
  have mx : x ∈ B ∪ C := Finset.mem_union_left C hx
  have my : S.lk x ∈ B ∪ C := Finset.mem_union_right B hy
  have e : S.lk (S.lk x) = x := h.lk2 x hl.1
  refine ⟨⟨x, mx⟩, fun E hE hne => ?_⟩
  have hs : E ⊆ B ∪ C := hE.1.1
  -- a closed set that meets one of the two contains it
  have kB : (E ∩ B).Nonempty → B ⊆ E := by
    intro h1
    have h2 : E ∩ B = B := hB.2 (E ∩ B) (Closed.trace Finset.subset_union_left tB hE) h1
    exact Finset.inter_eq_right.1 h2
  have kC : (E ∩ C).Nonempty → C ⊆ E := by
    intro h1
    have h2 : E ∩ C = C := hC.2 (E ∩ C) (Closed.trace Finset.subset_union_right tC hE) h1
    exact Finset.inter_eq_right.1 h2
  -- the link leads from the one to the other
  have lB : x ∈ E → S.lk x ∈ E := by
    intro h1
    have h2 : (S.res (B ∪ C)).Link x := ⟨mx, my, hl.2.2⟩
    exact hE.2 x h1 h2
  have lC : S.lk x ∈ E → x ∈ E := by
    intro h1
    have h2 : S.lk (S.lk x) ∈ B ∪ C := by
      rw [e]
      exact mx
    have h3 : S.lk (S.lk x) ≠ S.lk x := by
      rw [e]
      exact fun e1 => hl.2.2 e1.symm
    have h4 : (S.res (B ∪ C)).Link (S.lk x) := ⟨my, h2, h3⟩
    have h5 : S.lk (S.lk x) ∈ E := hE.2 (S.lk x) h1 h4
    rw [e] at h5
    exact h5
  have hBC : B ⊆ E ∧ C ⊆ E := by
    obtain ⟨z, hz⟩ := hne
    rcases Finset.mem_union.1 (hs hz) with h1 | h1
    · have h2 : B ⊆ E := kB ⟨z, Finset.mem_inter.2 ⟨hz, h1⟩⟩
      have h3 : S.lk x ∈ E := lB (h2 hx)
      exact ⟨h2, kC ⟨S.lk x, Finset.mem_inter.2 ⟨h3, hy⟩⟩⟩
    · have h2 : C ⊆ E := kC ⟨z, Finset.mem_inter.2 ⟨hz, h1⟩⟩
      have h3 : x ∈ E := lC (h2 hy)
      exact ⟨kB ⟨x, Finset.mem_inter.2 ⟨h3, hx⟩⟩, h2⟩
  have h9 : E = B ∪ C := Finset.Subset.antisymm hs (Finset.union_subset hBC.1 hBC.2)
  exact h9

/-! ## Weights with more demands; the gluing undone at one link -/

/-- demands do not change the walls -/
theorem more_W (S : Reg D V) (e a : D → ℕ) : (S.more e a).W = S.W := by
  ext x
  have h1 : x ∈ (S.more e a).W ↔ (S.more e a).Wall x := mem_W
  have h2 : (S.more e a).Wall x ↔ S.Wall x := Iff.rfl
  have h3 : x ∈ S.W ↔ S.Wall x := mem_W
  exact (h1.trans h2).trans h3.symm

/-- a demand on a wall adds 1 to the weight, and a demand at a vertex adds 2; `val6` counts this six
times -/
theorem val6_more (S : Reg D V) (e a : D → ℕ) :
    (S.more e a).val6 = S.val6 + 6 * (∑ x ∈ S.A, e x) + 12 * (∑ x ∈ S.A, a x) := by
  have h1 : ∑ x ∈ S.A, (S.dm x + e x) = (∑ x ∈ S.A, S.dm x) + (∑ x ∈ S.A, e x) :=
    Finset.sum_add_distrib
  have h2 : ∑ x ∈ S.A, (S.am x + a x) = (∑ x ∈ S.A, S.am x) + (∑ x ∈ S.A, a x) :=
    Finset.sum_add_distrib
  have h3 : (S.more e a).val6 = S.A.card + 3 * (S.more e a).W.card +
      6 * (∑ x ∈ S.A, (S.dm x + e x)) + 12 * (∑ x ∈ S.A, (S.am x + a x)) := rfl
  have h4 : (S.more e a).W.card = S.W.card := congrArg Finset.card (more_W S e a)
  have h5 : S.val6 = S.A.card + 3 * S.W.card + 6 * (∑ x ∈ S.A, S.dm x) +
      12 * (∑ x ∈ S.A, S.am x) := rfl
  omega

/-! The fields of `unlink` -/
@[simp] theorem unlink_A (S : Reg D V) (x : D) : (S.unlink x).A = S.A := rfl
@[simp] theorem unlink_nx (S : Reg D V) (x : D) : (S.unlink x).nx = S.nx := rfl
@[simp] theorem unlink_org (S : Reg D V) (x : D) : (S.unlink x).org = S.org := rfl
@[simp] theorem unlink_ang (S : Reg D V) (x : D) : (S.unlink x).ang = S.ang := rfl
@[simp] theorem unlink_dm (S : Reg D V) (x : D) : (S.unlink x).dm = S.dm := rfl
@[simp] theorem unlink_am (S : Reg D V) (x : D) : (S.unlink x).am = S.am := rfl
@[simp] theorem unlink_pv (S : Reg D V) (x y : D) : (S.unlink x).pv y = S.pv y := rfl
@[simp] theorem unlink_dst (S : Reg D V) (x y : D) : (S.unlink x).dst y = S.dst y := rfl
theorem unlink_lk (S : Reg D V) (x y : D) :
    (S.unlink x).lk y = if y = x ∨ y = S.lk x then y else S.lk y := rfl
theorem unlink_lk_eq (hy : y = x ∨ y = S.lk x) : (S.unlink x).lk y = y :=
  (unlink_lk S x y).trans (ite_eq_left hy)
theorem unlink_lk_ne (hy : ¬ (y = x ∨ y = S.lk x)) : (S.unlink x).lk y = S.lk y :=
  (unlink_lk S x y).trans (ite_eq_right hy)

/-- after the gluing is undone at `x`, the other links are left -/
theorem Glued.link_unlink (_h : S.Glued) (_hx : S.Link x) :
    (S.unlink x).Link y ↔ S.Link y ∧ y ≠ x ∧ y ≠ S.lk x := by
  by_cases c : y = x ∨ y = S.lk x
  · have e : (S.unlink x).lk y = y := unlink_lk_eq c
    constructor
    · intro h1
      have h2 : (S.unlink x).lk y ≠ y := h1.2.2
      exact absurd e h2
    · intro h1
      rcases c with c | c
      · exact absurd c h1.2.1
      · exact absurd c h1.2.2
  · have e : (S.unlink x).lk y = S.lk y := unlink_lk_ne c
    constructor
    · intro h1
      have h2 : y ∈ S.A := h1.1
      have h3 : (S.unlink x).lk y ∈ S.A := h1.2.1
      have h4 : (S.unlink x).lk y ≠ y := h1.2.2
      rw [e] at h3 h4
      exact ⟨⟨h2, h3, h4⟩, fun c1 => c (Or.inl c1), fun c1 => c (Or.inr c1)⟩
    · intro h1
      have h3 : (S.unlink x).lk y ∈ S.A := by
        rw [e]
        exact h1.1.2.1
      have h4 : (S.unlink x).lk y ≠ y := by
        rw [e]
        exact h1.1.2.2
      exact ⟨h1.1.1, h3, h4⟩

/-- the gluing undone at one link is again a gluing -/
theorem Glued.unlink (h : S.Glued) (hx : S.Link x) : (S.unlink x).Glued where
  nxA := h.nxA
  nx3 := h.nx3
  nx1 := h.nx1
  lk2 := by
    intro y hy
    have hyA : y ∈ S.A := hy
    by_cases c : y = x ∨ y = S.lk x
    · have e : (S.unlink x).lk y = y := unlink_lk_eq c
      rw [e, e]
    · have e : (S.unlink x).lk y = S.lk y := unlink_lk_ne c
      have c1 : ¬ (S.lk y = x ∨ S.lk y = S.lk x) := by
        rintro (e1 | e1)
        · have e2 : S.lk (S.lk y) = S.lk x := congrArg S.lk e1
          rw [h.lk2 y hyA] at e2
          exact c (Or.inr e2)
        · exact c (Or.inl (h.lk_inj hyA hx.1 e1))
      have e3 : (S.unlink x).lk (S.lk y) = S.lk (S.lk y) := unlink_lk_ne c1
      rw [e, e3]
      exact h.lk2 y hyA
  ends := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := (h.link_unlink hx).1 hy
    have c : ¬ (y = x ∨ y = S.lk x) := by
      rintro (e1 | e1)
      · exact h2 e1
      · exact h3 e1
    have e : (S.unlink x).lk y = S.lk y := unlink_lk_ne c
    rw [e]
    exact h.ends y h1
  dmW := fun y hy h1 h2 => h.dmW y hy h1 ((h.link_unlink hx).1 h2).1
  amW := fun y hy h1 h2 => h.amW y hy h1 ((h.link_unlink hx).1 h2).1

/-- the new walls are the two darts of the link -/
theorem Glued.W_unlink (h : S.Glued) (hx : S.Link x) :
    (S.unlink x).W = insert x (insert (S.lk x) S.W) := by
  ext y
  constructor
  · intro h0
    have h1 : (S.unlink x).Wall y := mem_W.1 h0
    have h2 : y ∈ S.A := h1.1
    by_cases c1 : y = x
    · exact Finset.mem_insert.2 (Or.inl c1)
    · by_cases c2 : y = S.lk x
      · exact Finset.mem_insert.2 (Or.inr (Finset.mem_insert.2 (Or.inl c2)))
      · have h3 : ¬ S.Link y := fun h4 => h1.2 ((h.link_unlink hx).2 ⟨h4, c1, c2⟩)
        have h4 : y ∈ S.W := mem_W.2 ⟨h2, h3⟩
        exact Finset.mem_insert.2 (Or.inr (Finset.mem_insert.2 (Or.inr h4)))
  · intro h0
    refine mem_W.2 ?_
    rcases Finset.mem_insert.1 h0 with c1 | h1
    · have h2 : y ∈ S.A := by
        rw [c1]
        exact hx.1
      exact ⟨h2, fun h3 => ((h.link_unlink hx).1 h3).2.1 c1⟩
    · rcases Finset.mem_insert.1 h1 with c2 | h2
      · have h3 : y ∈ S.A := by
          rw [c2]
          exact hx.2.1
        exact ⟨h3, fun h4 => ((h.link_unlink hx).1 h4).2.2 c2⟩
      · have h3 : S.Wall y := mem_W.1 h2
        exact ⟨h3.1, fun h4 => h3.2 ((h.link_unlink hx).1 h4).1⟩

theorem Glued.card_W_unlink (h : S.Glued) (hx : S.Link x) :
    (S.unlink x).W.card = S.W.card + 2 := by
  have h1 : S.lk x ∉ S.W := fun h2 => (mem_W.1 h2).2 (Link.symm h hx)
  have h2 : x ∉ insert (S.lk x) S.W := by
    intro h3
    rcases Finset.mem_insert.1 h3 with h4 | h4
    · exact hx.2.2 h4.symm
    · exact (mem_W.1 h4).2 hx
  have e1 : (insert x (insert (S.lk x) S.W)).card = (insert (S.lk x) S.W).card + 1 :=
    Finset.card_insert_of_notMem h2
  have e2 : (insert (S.lk x) S.W).card = S.W.card + 1 := Finset.card_insert_of_notMem h1
  have e3 : (S.unlink x).W.card = (insert x (insert (S.lk x) S.W)).card :=
    congrArg Finset.card (h.W_unlink hx)
  omega

end Dec

/-! The same names without the prefix `Glued.` -/
export Glued (pvA nx_pv pv_nx pv_ne nx_ne_pv tri_card tri_sub tri_eq tset_tri sum_nx even_Lks
  six_dvd exits_compl val6_split cmp_closed cmp_symm cmp_eq cmp_conn link_unlink card_W_unlink)

end Reg

end VertexGuards
