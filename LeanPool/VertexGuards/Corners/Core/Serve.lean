/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Small
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose

/-! # Groups of parts and loaded walls (Lemma 4.6)

**The items.** Some triangles of `S` are taken out, and `Y` is the rest. An item is a dart of `Y`;
or a wall `q ∈ Q` outside `Y`, in the applications a loaded one, of which one end has to be a guard;
or a single vertex that has to be a guard, given by a dart `z ∈ Z` that starts there. The paper has
no items of the third kind; they have the weight 1.

**Groups.** Two vertices are tied (`Tie`) if one can go from one to the other along darts of
`Y ∪ Q`. A group is a class of items with tied vertices (`grp`, `groups`). As a link joins two
triangles with common vertices, these are the groups of the paper. `Hang Y Q Z` says that all items
are one group.

**Results.** `Min.serve` is Lemma 4.6: for one group of weight `w` with the prescribed
vertices `A` there is a set of at most `⌊(w + 2 |A|) / 3⌋` guards. `Min.serve_all` treats all
groups, one after the other. `sum_gv`, `sum_floor` and `sum_floor_lt` add up the weights and the
bounds of the groups, as in Lemma 5.1. All this is proved for every complex `S` for
which Theorem 2.8 holds for all complexes with fewer triangles (`Ind r S`); a smallest
counterexample is one. The leaves of the rest are not changed by the flips (the last clause, or the
field `frz`).

**The proof** differs from the paper in one point. There one piece is removed from the group. Here a
part of the group grows by one component, one wall or one vertex that touches it (`Srv.grow`). The
arithmetic is the same (`Srv.share`). -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

/-! ## Tied vertices -/
section Names
variable {D V : Type} {S : Reg D V} {E E' Y Q Z Y' Q' Z' : Finset D} {u v w : V} {x q z : D}

/-- `u` and `v` are tied by the darts of `E`: a set of vertices that contains both ends or no end of
each dart of `E` contains `v` if it contains `u` -/
def Tie (S : Reg D V) (E : Finset D) (u v : V) : Prop :=
  ∀ P : V → Prop, (∀ x ∈ E, (P (S.org x) ↔ P (S.dst x))) → P u → P v

theorem Tie.refl (S : Reg D V) (E : Finset D) (u : V) : S.Tie E u u := fun _ _ h => h

theorem Tie.trans (h : S.Tie E u v) (k : S.Tie E v w) : S.Tie E u w :=
  fun P hP hu => k P hP (h P hP hu)

theorem Tie.symm (h : S.Tie E u v) : S.Tie E v u := by
  intro P hP hv
  by_contra hu
  have h1 : ∀ x ∈ E, (¬ P (S.org x) ↔ ¬ P (S.dst x)) := fun x hx => not_congr (hP x hx)
  have h2 : ¬ P v := h (fun a => ¬ P a) h1 hu
  exact h2 hv

/-- the two ends of a dart are tied -/
theorem tie_dart (S : Reg D V) (hx : x ∈ E) : S.Tie E (S.org x) (S.dst x) :=
  fun _ hP h => (hP x hx).1 h

theorem Tie.mono (hE : E ⊆ E') (h : S.Tie E u v) : S.Tie E' u v :=
  fun P hP hu => h P (fun x hx => hP x (hE hx)) hu

/-- `v` is a vertex of an item -/
def Nm (S : Reg D V) (Y Q Z : Finset D) (v : V) : Prop :=
  (∃ x ∈ Y, S.org x = v) ∨ (∃ q ∈ Q, S.org q = v ∨ S.dst q = v) ∨ ∃ z ∈ Z, S.org z = v

theorem nm_dart (S : Reg D V) (hx : x ∈ Y) : S.Nm Y Q Z (S.org x) := Or.inl ⟨x, hx, rfl⟩
theorem nm_org (S : Reg D V) (hq : q ∈ Q) : S.Nm Y Q Z (S.org q) :=
  Or.inr (Or.inl ⟨q, hq, Or.inl rfl⟩)
theorem nm_dst (S : Reg D V) (hq : q ∈ Q) : S.Nm Y Q Z (S.dst q) :=
  Or.inr (Or.inl ⟨q, hq, Or.inr rfl⟩)
theorem nm_corner (S : Reg D V) (hz : z ∈ Z) : S.Nm Y Q Z (S.org z) :=
  Or.inr (Or.inr ⟨z, hz, rfl⟩)

theorem Nm.mono (hY : Y ⊆ Y') (hQ : Q ⊆ Q') (hZ : Z ⊆ Z') (h : S.Nm Y Q Z v) :
    S.Nm Y' Q' Z' v := by
  rcases h with ⟨x, hx, h1⟩ | ⟨p, hp, h1⟩ | ⟨y, hy, h1⟩
  · exact Or.inl ⟨x, hY hx, h1⟩
  · exact Or.inr (Or.inl ⟨p, hQ hp, h1⟩)
  · exact Or.inr (Or.inr ⟨y, hZ hy, h1⟩)

end Names

section Main
variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d e x y : D} {v w : V}
  {Y Y₁ Y₂ Q Q₁ Q₂ Z Z₁ B C E K g : Finset D} {As : Finset V}

/-- all items are one group -/
def Hang (S : Reg D V) (Y Q Z : Finset D) : Prop :=
  ∀ u v, S.Nm Y Q Z u → S.Nm Y Q Z v → S.Tie (Y ∪ Q) u v

/-- it is enough that every vertex of an item is tied to one vertex `c` -/
theorem hang_of_hub (c : V) (h : ∀ v, S.Nm Y Q Z v → S.Tie (Y ∪ Q) c v) : S.Hang Y Q Z :=
  fun u v hu hv => (h u hu).symm.trans (h v hv)

omit [DecidableEq D] in
/-- the vertices of a connected part are tied, so a component lies in one group -/
theorem tie_conn (tC : S.TSet C) (hC : (S.res C).Conn) (hE : C ⊆ E) (hx : x ∈ C) (hy : y ∈ C)
    (gS : S.Glued) : S.Tie E (S.org x) (S.org y) := by
  classical
  intro P hP hPx
  have h1 : ∀ z ∈ C, (P (S.org z) ↔ P (S.dst z)) := fun z hz => hP z (hE hz)
  -- the darts of `C` that start at a vertex in `P`
  obtain ⟨F, hF⟩ : ∃ F : Finset D, F = C.filter fun z => P (S.org z) := ⟨_, rfl⟩
  have mF : ∀ z, (z ∈ F ↔ z ∈ C ∧ P (S.org z)) := by
    intro z
    rw [hF]
    exact Finset.mem_filter
  have h2 : ∀ z ∈ F, S.nx z ∈ F := by
    intro z hz
    obtain ⟨i1, i2⟩ := (mF z).1 hz
    have i3 : P (S.org (S.nx z)) := (h1 z i1).1 i2
    exact (mF (S.nx z)).2 ⟨tC.2 z i1, i3⟩
  have h3 : ∀ z ∈ F, (S.res C).Link z → S.lk z ∈ F := by
    intro z hz hl
    obtain ⟨i1, i2⟩ := (mF z).1 hz
    have i3 : S.org (S.lk z) = S.dst z := gS.ends z ((link_res tC.1).1 hl).2.1
    have i4 : P (S.org (S.lk z)) := by
      rw [i3]
      exact (h1 z i1).1 i2
    have i5 : S.lk z ∈ C := hl.2.1
    exact (mF (S.lk z)).2 ⟨i5, i4⟩
  have h0 : F ⊆ C := fun z hz => ((mF z).1 hz).1
  have h4 : (S.res C).Closed F := ⟨⟨h0, h2⟩, h3⟩
  have h5 : F = C := hC.2 F h4 ⟨x, (mF x).2 ⟨hx, hPx⟩⟩
  have h6 : y ∈ F := by
    rw [h5]
    exact hy
  exact ((mF y).1 h6).2

/-! ## The weight of a group -/

/-- `6 (w - 1)` for the weight `w` of the group with the triangles `Y` and the loaded walls `Q`. A
loaded wall alone has the weight 3 -/
def gv (S : Reg D V) (Y Q : Finset D) : ℕ := (S.res Y).val6 + 12 * Q.card

/-- what the dart `x` adds to `val6` of the part `Y` -/
def wt (S : Reg D V) (Y : Finset D) (x : D) : ℕ :=
  1 + (if (S.res Y).Link x then 0 else 3) + 6 * S.dm x + 12 * S.am x

namespace Srv

theorem val6_sum (S : Reg D V) :
    S.val6 = ∑ x ∈ S.A, (1 + (if S.Link x then 0 else 3) + 6 * S.dm x + 12 * S.am x) := by
  have h1 : S.A.card = ∑ _x ∈ S.A, (1 : ℕ) := Finset.card_eq_sum_ones S.A
  have h2 : S.W.card = ∑ x ∈ S.A, (if ¬ S.Link x then 1 else 0 : ℕ) :=
    Finset.card_filter (fun x => ¬ S.Link x) S.A
  have h3 : ∑ x ∈ S.A, (if S.Link x then 0 else 3 : ℕ) = 3 * S.W.card := by
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : S.Link x
    · simp [hx]
    · simp [hx]
  have h4 : ∑ x ∈ S.A, 6 * S.dm x = 6 * (∑ x ∈ S.A, S.dm x) := (Finset.mul_sum _ _ _).symm
  have h5 : ∑ x ∈ S.A, 12 * S.am x = 12 * (∑ x ∈ S.A, S.am x) := (Finset.mul_sum _ _ _).symm
  have h6 : ∑ x ∈ S.A, (1 + (if S.Link x then 0 else 3) + 6 * S.dm x + 12 * S.am x) =
      (∑ _x ∈ S.A, (1 : ℕ)) + (∑ x ∈ S.A, (if S.Link x then 0 else 3 : ℕ)) +
        (∑ x ∈ S.A, 6 * S.dm x) + ∑ x ∈ S.A, 12 * S.am x := by
    simp only [Finset.sum_add_distrib]
  have h7 : S.val6 = S.A.card + 3 * S.W.card + 6 * (∑ x ∈ S.A, S.dm x) +
      12 * (∑ x ∈ S.A, S.am x) := rfl
  omega

/-- for a part `B` of `Y` that no link of `Y` leaves, `val6` is a sum over the darts of `B` -/
theorem val6_part (hB : (S.res Y).Closed B) : (S.res B).val6 = ∑ x ∈ B, S.wt Y x := by
  have hBY : B ⊆ Y := hB.1.1
  have h1 : (S.res B).val6 =
      ∑ x ∈ B, (1 + (if (S.res B).Link x then 0 else 3) + 6 * S.dm x + 12 * S.am x) :=
    val6_sum (S.res B)
  rw [h1]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h2 : (S.res Y).Link x → (S.res B).Link x := fun h => ⟨hx, hB.2 x hx h, h.2.2⟩
  have h3 : (S.res B).Link x → (S.res Y).Link x := fun h => ⟨hBY h.1, hBY h.2.1, h.2.2⟩
  have h4 : (if (S.res B).Link x then 0 else 3 : ℕ) = (if (S.res Y).Link x then 0 else 3 : ℕ) := by
    by_cases hl : (S.res Y).Link x
    · have hl' : (S.res B).Link x := h2 hl
      rw [ite_eq_left hl, ite_eq_left hl']
    · have hl' : ¬ (S.res B).Link x := fun h => hl (h3 h)
      rw [ite_eq_right hl, ite_eq_right hl']
  change 1 + (if (S.res B).Link x then 0 else 3) + 6 * S.dm x + 12 * S.am x =
    1 + (if (S.res Y).Link x then 0 else 3) + 6 * S.dm x + 12 * S.am x
  rw [h4]

theorem closed_union (h1 : S.Closed B) (h2 : S.Closed C) : S.Closed (B ∪ C) := by
  refine ⟨h1.1.union h2.1, fun x hx hl => ?_⟩
  rcases Finset.mem_union.1 hx with k | k
  · exact Finset.mem_union_left C (h1.2 x k hl)
  · exact Finset.mem_union_right B (h2.2 x k hl)

omit [DecidableEq D] in
theorem closed_empty (S : Reg D V) : S.Closed ∅ :=
  ⟨⟨Finset.empty_subset _, fun x hx => absurd hx (Finset.notMem_empty x)⟩,
    fun x hx => absurd hx (Finset.notMem_empty x)⟩

/-- `gv` is additive for two parts without a common dart -/
theorem gv_union (h1 : (S.res Y).Closed Y₁) (h2 : (S.res Y).Closed Y₂) (hd : Disjoint Y₁ Y₂)
    (hq : Disjoint Q₁ Q₂) : S.gv (Y₁ ∪ Y₂) (Q₁ ∪ Q₂) = S.gv Y₁ Q₁ + S.gv Y₂ Q₂ := by
  have e1 : (S.res Y₁).val6 = ∑ x ∈ Y₁, S.wt Y x := val6_part h1
  have e2 : (S.res Y₂).val6 = ∑ x ∈ Y₂, S.wt Y x := val6_part h2
  have e3 : (S.res (Y₁ ∪ Y₂)).val6 = ∑ x ∈ Y₁ ∪ Y₂, S.wt Y x := val6_part (closed_union h1 h2)
  have e4 : ∑ x ∈ Y₁ ∪ Y₂, S.wt Y x = (∑ x ∈ Y₁, S.wt Y x) + ∑ x ∈ Y₂, S.wt Y x :=
    Finset.sum_union hd
  have e5 : (Q₁ ∪ Q₂).card = Q₁.card + Q₂.card := Finset.card_union_of_disjoint hq
  unfold gv
  omega

theorem six_gv (gS : S.Glued) (tY : S.TSet Y) (Q : Finset D) : 6 ∣ S.gv Y Q := by
  have h1 : 6 ∣ (S.res Y).val6 := (gS.res tY).six_dvd
  unfold gv
  omega

/-! ## Guards for a group, and the induction as a hypothesis -/

end Srv

/-- Theorem 2.8 holds for all complexes with fewer triangles than `S`, for the rule
`r`. For a smallest counterexample this is `M.ih r` -/
def Ind (S : Reg D V) (r : Rule V) : Prop :=
  ∀ S' : Reg D V, S'.OK → S'.A.card < S.A.card → ∀ d' ∈ S'.A, S'.Kf r d'

/-- Allowed flips inside `Y` lead from `T` to `T'`, and there `G` is a set of guards for the group
`Y`, `Q`: the triangles of `Y` are hit or supported, the triangle of `e` is hit, each wall in `Q`
has an end in `G`, and `G` contains the prescribed vertices `As`. `card` says
`|G| ≤ (w + 2 |As|) / 3` for the weight `w` of the group. The leaves of the part `Y` are not
changed. Vertices, weight and leaves are those of `S` -/
structure Serves (S : Reg D V) (r : Rule V) (d e : D) (T T' : Reg D V) (Y Q : Finset D)
    (As G : Finset V) : Prop where
  reach : Reach r d T T'
  out : Same (S.A \ Y) T T'
  tset : T'.TSet Y
  card : 18 * G.card ≤ S.gv Y Q + 6 + 12 * As.card
  anc : As ⊆ G
  fed : ∀ x ∈ Y, (T'.res Y).Fed G x
  hit : Y.Nonempty → T'.Hit G e
  wsh : ∀ q ∈ Q, S.org q ∈ G ∨ S.dst q ∈ G
  frz : ∀ x ∈ Y, (S.res Y).Leaf x → Same (S.tri x) T T'

/-- Such guards exist for the items `Y`, `Q`, `Z` in every region `T` that is reached from `S` by
flips outside `Y`, whatever vertices `As` of items are prescribed, if those of `Z` are among them -/
def Can (S : Reg D V) (r : Rule V) (d : D) (Y Q Z : Finset D) : Prop :=
  ∀ (T : Reg D V) (As : Finset V) (e : D), Reach r d S T → Same Y S T →
    (∀ a ∈ As, S.Nm Y Q Z a) → (∀ z ∈ Z, S.org z ∈ As) → (Y.Nonempty → e ∈ Y) →
    (d ∈ Y → e ∈ S.tri d) → ∃ (T' : Reg D V) (G : Finset V), S.Serves r d e T T' Y Q As G

namespace Srv

/-! ## One component -/

omit [DecidableEq D] in
/-- the same component after flips elsewhere -/
theorem conn_same (hs : Same C S T) (hl : T.lk = S.lk) (hc : (S.res C).Conn) :
    (T.res C).Conn := by
  classical
  refine ⟨hc.1, fun B hB hne => ?_⟩
  have hBC : B ⊆ C := hB.1.1
  have h1 : ∀ x ∈ B, S.nx x ∈ B := by
    intro x hx
    have k1 : T.nx x ∈ B := hB.1.2 x hx
    have k2 : T.nx x = S.nx x := hs.nx x (hBC hx)
    rw [k2] at k1
    exact k1
  have h2 : ∀ x ∈ B, (S.res C).Link x → S.lk x ∈ B := by
    intro x hx hlx
    have k2 : T.lk x = S.lk x := congrFun hl x
    have k3 : S.lk x ∈ C := hlx.2.1
    have k4 : S.lk x ≠ x := hlx.2.2
    have k5 : T.lk x ∈ C := by
      rw [k2]
      exact k3
    have k6 : T.lk x ≠ x := by
      rw [k2]
      exact k4
    have k1 : T.lk x ∈ B := hB.2 x hx ⟨hBC hx, k5, k6⟩
    rw [k2] at k1
    exact k1
  have h3 : (S.res C).Closed B := ⟨⟨hBC, h1⟩, h2⟩
  have h4 : B = C := hc.2 B h3 hne
  exact h4

omit [DecidableEq D] in
/-- choose one dart for each vertex in `As` -/
theorem pick {P : D → Prop} {f : D → V} (As : Finset V) (h : ∀ a ∈ As, ∃ w, P w ∧ f w = a) :
    ∃ F : Finset D, F.card ≤ As.card ∧ (∀ w ∈ F, P w) ∧ ∀ a ∈ As, ∃ w ∈ F, f w = a := by
  classical
  choose c hc using h
  refine ⟨As.attach.image fun a => c a.val a.property, ?_, ?_, ?_⟩
  · have h1 : (As.attach.image fun a => c a.val a.property).card ≤ As.attach.card :=
        Finset.card_image_le
    have h2 : As.attach.card = As.card := Finset.card_attach
    omega
  · intro w hw
    obtain ⟨a, _, ha⟩ := Finset.mem_image.1 hw
    rw [← ha]
    exact (hc a.val a.property).1
  · intro a ha
    have h1 : c a ha ∈ As.attach.image fun a => c a.val a.property :=
      Finset.mem_image.2 ⟨⟨a, ha⟩, Finset.mem_attach As ⟨a, ha⟩, rfl⟩
    exact ⟨c a ha, h1, (hc a ha).2⟩

omit [DecidableEq D] in
/-- a demand on each dart of `F`, at most `|F|` in all -/
theorem wish (F : Finset D) : ∃ u : D → ℕ, (∀ z, 0 < u z → z ∈ F) ∧ (∀ z ∈ F, 0 < u z) ∧
    ∀ C : Finset D, ∑ x ∈ C, u x ≤ F.card := by
  classical
  refine ⟨fun x => if x ∈ F then 1 else 0, fun z hz => ?_, fun z hz => ?_, fun C => ?_⟩
  · by_contra hn
    have h1 : (if z ∈ F then 1 else 0 : ℕ) = 0 := ite_eq_right hn
    have h2 : 0 < (if z ∈ F then 1 else 0 : ℕ) := hz
    rw [h1] at h2
    exact Nat.lt_irrefl 0 h2
  · have h1 : (if z ∈ F then 1 else 0 : ℕ) = 1 := ite_eq_left hz
    change 0 < (if z ∈ F then 1 else 0 : ℕ)
    omega
  · have h1 : (C.filter fun x => x ∈ F).card = ∑ x ∈ C, (if x ∈ F then 1 else 0 : ℕ) :=
      Finset.card_filter (fun x => x ∈ F) C
    have h2 : (C.filter fun x => x ∈ F).card ≤ F.card :=
      Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2
    change ∑ x ∈ C, (if x ∈ F then 1 else 0 : ℕ) ≤ F.card
    rw [← h1]
    exact h2

/-- `Kf.lift` with one more clause at the end: the leaves of the part `B` are not changed. They need
not be leaves of `S`, so this does not follow from `Reach r d S T` alone -/
theorem lift_leaf {p q : D → ℕ} {k : ℕ} (hS : S.OK) (hB : S.TSet B)
    (hP : ((S.res B).more p q).OK) (hd : d ∈ B → e ∈ S.tri d) (hK : ((S.res B).more p q).Kf r e)
    (hk : ((S.res B).more p q).val6 ≤ 18 * k + 6) :
    ∃ (T : Reg D V) (G : Finset V), Reach r d S T ∧ Same (S.A \ B) S T ∧ T.TSet B ∧ G.card ≤ k ∧
      (∀ x ∈ B, (T.res B).Fed G x) ∧ T.Hit G e ∧ (∀ x ∈ B, 0 < q x → S.org x ∈ G) ∧
      ∀ x ∈ B, (S.res B).Leaf x → Same (S.tri x) S T := by
  obtain ⟨T', h1, G, h2, h3⟩ := hK k hk
  obtain ⟨T, k1, k2, k3, k4⟩ := Reach.lift hS hB hd h1
  have hg : ((S.res B).more p q).Glued := hP.glued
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
  have f3 : ∀ x ∈ B, 0 < q x → S.org x ∈ G := by
    intro x hx h0
    have a1 : 0 < S.am x + q x := by omega
    have a2 : ((S.res B).more p q).Wall x := ⟨hx, hg.amW x hx a1⟩
    obtain ⟨w1, _⟩ := h1.walls hP a2
    have a3 : 0 < T'.am x := by
      rw [h1.am]
      exact a1
    have a4 : T'.org x ∈ G := (hfed x hx).2.2.2 a3
    rw [w1] at a4
    exact a4
  have f4 : ∀ x ∈ B, (S.res B).Leaf x → Same (S.tri x) S T := by
    intro x hx hl
    have a1 : ((S.res B).more p q).Leaf x := hl
    have a2 : x ∈ ((S.res B).more p q).A := hx
    have a3 : Same (S.tri x) ((S.res B).more p q) T' := (h1.frozen hP a2 (Or.inr (Or.inr a1))).1
    rw [k2] at a3
    have b1 : ∀ y ∈ S.tri x, T.nx y = S.nx y := a3.nx
    have b2 : ∀ y ∈ S.tri x, T.lk y = S.lk y := a3.lk
    have b3 : ∀ y ∈ S.tri x, T.org y = S.org y := a3.org
    have b4 : ∀ y ∈ S.tri x, T.ang y = S.ang y := a3.ang
    have b5 : ∀ y ∈ S.tri x, T.dm y = S.dm y := fun y _ => congrFun k1.dm y
    have b6 : ∀ y ∈ S.tri x, T.am y = S.am y := fun y _ => congrFun k1.am y
    exact ⟨b1, b2, b3, b4, b5, b6⟩
  exact ⟨T, G, k1, k3, k4, h2, f1, f2, f3, f4⟩

/-- **One component**, by Lemma 4.1. For each prescribed vertex there is one more demand,
at the start of one wall of the component -/
theorem can_comp (hS : S.OK) (ih : S.Ind r) (tC : S.TSet C) (cC : (S.res C).Conn)
    (hp : C ≠ S.A) : S.Can r d C ∅ ∅ := by
  intro T As e hT hs hAs _ he hd
  have gS : S.Glued := hS.glued
  have okT : T.OK := hT.ok hS
  have tT : T.TSet C := hs.tset tC hT.A
  have cT : (T.res C).Conn := conn_same hs hT.lk cC
  obtain ⟨ln, o, hP⟩ := okT.part tT cT
  have hCne : C.Nonempty := cC.1
  have heC : e ∈ C := he hCne
  have hdC : d ∈ C → e ∈ T.tri d := by
    intro h
    have e1 : T.tri d = S.tri d := hs.tri tC.2 h
    rw [e1]
    exact hd h
  -- one wall for each prescribed vertex
  have hw : ∀ a ∈ As, ∃ w, (T.res C).Wall w ∧ T.org w = a := by
    intro a ha
    have h0 : ∃ x ∈ C, S.org x = a := by
      rcases hAs a ha with h | ⟨q, hq, _⟩ | ⟨z, hz, _⟩
      · exact h
      · exact absurd hq (Finset.notMem_empty q)
      · exact absurd hz (Finset.notMem_empty z)
    obtain ⟨x, hx, hxa⟩ := h0
    have hx' : x ∈ (T.res C).A := hx
    obtain ⟨w, hw1, hw2⟩ := hP.name_has_wall hx'
    have h3 : T.org w = T.org x := hw2
    have h4 : T.org x = S.org x := hs.org x hx
    exact ⟨w, hw1, h3.trans (h4.trans hxa)⟩
  obtain ⟨F, hF1, hF2, hF3⟩ := pick As hw
  obtain ⟨v, hv1, hv2, hv3⟩ := wish F
  -- the component with these demands is a complex
  have h5 : ∀ z ∈ (T.res C).A, 0 < (fun _ : D => (0 : ℕ)) z → ¬ (T.res C).Link z :=
    fun z _ h => (Nat.lt_irrefl 0 h).elim
  have h6 : ∀ z ∈ (T.res C).A, 0 < v z → ¬ (T.res C).Link z :=
    fun z _ h => (hF2 z (hv1 z h)).2
  have okP : ((T.res C).more (fun _ => 0) v).OK := ⟨ln, o, hP.more h5 h6⟩
  -- its weight
  have a1 : ((T.res C).more (fun _ => 0) v).val6 =
      (T.res C).val6 + 6 * (∑ _x ∈ C, (0 : ℕ)) + 12 * (∑ x ∈ C, v x) :=
    val6_more (T.res C) (fun _ => 0) v
  have a2 : ∑ _x ∈ C, (0 : ℕ) = 0 := Finset.sum_const_zero
  have a3 : ∑ x ∈ C, v x ≤ F.card := hv3 C
  have a4 : (T.res C).val6 = (S.res C).val6 := val6_res_reach hT C
  have a5 : 6 ∣ (S.res C).val6 := (gS.res tC).six_dvd
  rw [a2] at a1
  have a6 : ((T.res C).more (fun _ => 0) v).val6 ≤
      18 * (((S.res C).val6 + 12 * As.card + 6) / 18) + 6 := by
    rw [a1, a4]
    omega
  have a7 : C.card < S.A.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨tC.1, hp⟩)
  have a8 : ((T.res C).more (fun _ => 0) v).Kf r e := ih _ okP a7 e heC
  obtain ⟨T', G, k1, k2, k3, k4, k5, k6, k8, k9⟩ := lift_leaf okT tT okP hdC a8 a6
  have b1 : Same (S.A \ C) T T' := by
    rw [hT.A] at k2
    exact k2
  have b2 : 18 * G.card ≤ S.gv C ∅ + 6 + 12 * As.card := by
    have c1 : S.gv C ∅ = (S.res C).val6 + 12 * (∅ : Finset D).card := rfl
    have c2 : (∅ : Finset D).card = 0 := Finset.card_empty
    rw [c2] at c1
    omega
  have b3 : As ⊆ G := by
    intro a ha
    obtain ⟨w, hwF, hwa⟩ := hF3 a ha
    have hwC : w ∈ C := (hF2 w hwF).1
    have h1 : T.org w ∈ G := k8 w hwC (hv2 w hwF)
    rw [hwa] at h1
    exact h1
  have b4 : ∀ x ∈ C, (S.res C).Leaf x → Same (S.tri x) T T' := by
    intro x hx hl
    have h1 : (T.res C).Leaf x := (Twin.of_same hs tC).leaf_imp hl
    have h2 : Same (T.tri x) T T' := k9 x hx h1
    have h3 : T.tri x = S.tri x := hs.tri tC.2 hx
    rw [h3] at h2
    exact h2
  exact ⟨T', G,
    { reach := k1
      out := b1
      tset := k3
      card := b2
      anc := b3
      fed := k5
      hit := fun _ => k6
      wsh := fun q hq => absurd hq (Finset.notMem_empty q)
      frz := b4 }⟩

/-! ## One wall, one vertex, nothing -/

/-- without triangles there are no flips, and the conditions on triangles are empty -/
theorem serves_none {G : Finset V} (h1 : 18 * G.card ≤ S.gv ∅ Q + 6 + 12 * As.card) (h2 : As ⊆ G)
    (h3 : ∀ q ∈ Q, S.org q ∈ G ∨ S.dst q ∈ G) : S.Serves r d e T T ∅ Q As G where
  reach := Reach.refl
  out := Same.refl _ _
  tset := ⟨Finset.empty_subset _, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  card := h1
  anc := h2
  fed := fun x hx => absurd hx (Finset.notMem_empty x)
  hit := fun h => absurd h Finset.not_nonempty_empty
  wsh := h3
  frz := fun x hx => absurd hx (Finset.notMem_empty x)

theorem can_empty : S.Can r d ∅ ∅ ∅ := by
  intro T As e _ _ hAs _ _ _
  have h1 : As ⊆ ∅ := by
    intro a ha
    rcases hAs a ha with ⟨x, hx, _⟩ | ⟨q, hq, _⟩ | ⟨z, hz, _⟩
    · exact absurd hx (Finset.notMem_empty x)
    · exact absurd hq (Finset.notMem_empty q)
    · exact absurd hz (Finset.notMem_empty z)
  have h2 : (∅ : Finset V).card = 0 := Finset.card_empty
  refine ⟨T, ∅, serves_none ?_ h1 fun q hq => absurd hq (Finset.notMem_empty q)⟩
  rw [h2]
  omega

/-- a loaded wall alone has the weight 3. Take one of its ends, or the prescribed ends if there are
any -/
theorem can_wall (q : D) : S.Can r d ∅ {q} ∅ := by
  classical
  intro T As e _ _ hAs _ _ _
  have hA : ∀ a ∈ As, a = S.org q ∨ a = S.dst q := by
    intro a ha
    rcases hAs a ha with ⟨x, hx, _⟩ | ⟨p, hp, h⟩ | ⟨z, hz, _⟩
    · exact absurd hx (Finset.notMem_empty x)
    · have e1 : p = q := Finset.mem_singleton.1 hp
      rw [e1] at h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · exact absurd hz (Finset.notMem_empty z)
  have c1 : S.gv ∅ {q} = (S.res ∅).val6 + 12 * ({q} : Finset D).card := rfl
  have c2 : ({q} : Finset D).card = 1 := Finset.card_singleton q
  rw [c2] at c1
  have key : ∃ G : Finset V, 18 * G.card ≤ S.gv ∅ {q} + 6 + 12 * As.card ∧ As ⊆ G ∧
      (S.org q ∈ G ∨ S.dst q ∈ G) := by
    rcases Finset.eq_empty_or_nonempty As with h | ⟨a, ha⟩
    · have c3 : ({S.org q} : Finset V).card = 1 := Finset.card_singleton (S.org q)
      refine ⟨{S.org q}, ?_, ?_, Or.inl (Finset.mem_singleton_self _)⟩
      · rw [c3]
        omega
      · rw [h]
        exact Finset.empty_subset _
    · have h3 : As ⊆ ({S.org q, S.dst q} : Finset V) := by
        intro b hb
        rcases hA b hb with k | k
        · exact Finset.mem_insert.2 (Or.inl k)
        · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 k))
      have h4 : As.card ≤ ({S.org q, S.dst q} : Finset V).card := Finset.card_le_card h3
      have h5 : ({S.org q, S.dst q} : Finset V).card ≤ 2 := Finset.card_le_two
      refine ⟨As, by omega, Finset.Subset.refl As, ?_⟩
      rcases hA a ha with k | k
      · rw [k] at ha
        exact Or.inl ha
      · rw [k] at ha
        exact Or.inr ha
  obtain ⟨G, g1, g2, g3⟩ := key
  refine ⟨T, G, serves_none g1 g2 fun p hp => ?_⟩
  have e1 : p = q := Finset.mem_singleton.1 hp
  rw [e1]
  exact g3

/-- a single vertex -/
theorem can_corner (z : D) : S.Can r d ∅ ∅ {z} := by
  intro T As e _ _ hAs _ _ _
  have hA : ∀ a ∈ As, a = S.org z := by
    intro a ha
    rcases hAs a ha with ⟨x, hx, _⟩ | ⟨q, hq, _⟩ | ⟨p, hp, h⟩
    · exact absurd hx (Finset.notMem_empty x)
    · exact absurd hq (Finset.notMem_empty q)
    · have e1 : p = z := Finset.mem_singleton.1 hp
      rw [e1] at h
      exact h.symm
  have h1 : As.card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => (hA a ha).trans (hA b hb).symm
  refine ⟨T, As, serves_none (by omega) (Finset.Subset.refl As) fun q hq => ?_⟩
  exact absurd hq (Finset.notMem_empty q)

/-- a single vertex that is a vertex of another item can be added to the group -/
theorem can_add_corner {z : D} (h : S.Can r d Y Q Z) (hz : S.Nm Y Q Z (S.org z)) :
    S.Can r d Y Q (insert z Z) := by
  intro T As e hT hs hAs hZ he hd
  have h1 : ∀ a ∈ As, S.Nm Y Q Z a := by
    intro a ha
    rcases hAs a ha with k | k | ⟨y, hy, k⟩
    · exact Or.inl k
    · exact Or.inr (Or.inl k)
    · rcases Finset.mem_insert.1 hy with e1 | e1
      · rw [e1] at k
        rw [← k]
        exact hz
      · exact Or.inr (Or.inr ⟨y, e1, k⟩)
  have h2 : ∀ y ∈ Z, S.org y ∈ As := fun y hy => hZ y (Finset.mem_insert_of_mem hy)
  exact h T As e hT hs h1 h2 he hd

/-! ## Two groups with a common vertex -/

/-- **The arithmetic in the proof of Lemma 4.6.** Two groups have the vertices `N₁` and
`N₂`, and `w` is a common one; `m` and `n` are 6 times (weight minus 1). The prescribed vertices
`As` are shared out as `B₁` and `B₂`. If for both groups the weight plus twice the number of
prescribed vertices is divisible by 3, then `w` is prescribed in both: the bounds stay the same, but
`w` is counted twice -/
theorem share {N₁ N₂ : V → Prop} {m n : ℕ} (hm : 6 ∣ m) (hn : 6 ∣ n)
    (hA : ∀ a ∈ As, N₁ a ∨ N₂ a) (h1 : N₁ w) (h2 : N₂ w) :
    ∃ B₁ B₂ : Finset V, (∀ a ∈ B₁, N₁ a) ∧ (∀ a ∈ B₂, N₂ a) ∧ (∀ a ∈ As, N₁ a → a ∈ B₁) ∧
      (∀ a ∈ As, a ∈ B₁ ∨ a ∈ B₂) ∧
      ∀ G₁ G₂ G : Finset V, B₁ ⊆ G₁ → B₂ ⊆ G₂ → (∀ a ∈ G, a ∈ G₁ ∨ a ∈ G₂) →
        18 * G₁.card ≤ m + 6 + 12 * B₁.card → 18 * G₂.card ≤ n + 6 + 12 * B₂.card →
        18 * G.card ≤ m + n + 6 + 12 * As.card := by
  classical
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : Finset V, A₁ = As.filter fun a => N₁ a := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : Finset V, A₂ = As.filter fun a => ¬ N₁ a := ⟨_, rfl⟩
  have c0 : A₁.card + A₂.card = As.card := by
    rw [hA₁, hA₂]
    exact Finset.card_filter_add_card_filter_not fun a => N₁ a
  have m1 : ∀ a, (a ∈ A₁ ↔ a ∈ As ∧ N₁ a) := by
    intro a
    rw [hA₁]
    exact Finset.mem_filter
  have m2 : ∀ a, (a ∈ A₂ ↔ a ∈ As ∧ ¬ N₁ a) := by
    intro a
    rw [hA₂]
    exact Finset.mem_filter
  have m3 : ∀ a ∈ As, a ∈ A₁ ∨ a ∈ A₂ := by
    intro a ha
    by_cases k : N₁ a
    · exact Or.inl ((m1 a).2 ⟨ha, k⟩)
    · exact Or.inr ((m2 a).2 ⟨ha, k⟩)
  have m4 : ∀ a ∈ A₂, N₂ a := by
    intro a ha
    obtain ⟨k1, k2⟩ := (m2 a).1 ha
    exact (hA a k1).resolve_left k2
  have uni : ∀ G₁ G₂ G : Finset V, (∀ a ∈ G, a ∈ G₁ ∨ a ∈ G₂) →
      G.card + (G₁ ∩ G₂).card ≤ G₁.card + G₂.card := by
    intro G₁ G₂ G hG
    have p3 : G ⊆ G₁ ∪ G₂ := fun a ha => Finset.mem_union.2 (hG a ha)
    have p4 : G.card ≤ (G₁ ∪ G₂).card := Finset.card_le_card p3
    have p5 : (G₁ ∪ G₂).card + (G₁ ∩ G₂).card = G₁.card + G₂.card :=
      Finset.card_union_add_card_inter G₁ G₂
    omega
  by_cases hc : (m + 12 * A₁.card) % 18 = 12 ∧ (n + 12 * A₂.card) % 18 = 12
  · obtain ⟨hc1, hc2⟩ := hc
    refine ⟨insert w A₁, insert w A₂, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.1 ha with k | k
      · rw [k]
        exact h1
      · exact ((m1 a).1 k).2
    · intro a ha
      rcases Finset.mem_insert.1 ha with k | k
      · rw [k]
        exact h2
      · exact m4 a k
    · intro a ha k
      exact Finset.mem_insert_of_mem ((m1 a).2 ⟨ha, k⟩)
    · intro a ha
      rcases m3 a ha with k | k
      · exact Or.inl (Finset.mem_insert_of_mem k)
      · exact Or.inr (Finset.mem_insert_of_mem k)
    · intro G₁ G₂ G i1 i2 hG j1 j2
      have p1 : w ∈ G₁ := i1 (Finset.mem_insert_self w A₁)
      have p2 : w ∈ G₂ := i2 (Finset.mem_insert_self w A₂)
      have p6 : 0 < (G₁ ∩ G₂).card :=
        Finset.card_pos.2 ⟨w, Finset.mem_inter.2 ⟨p1, p2⟩⟩
      have p7 : (insert w A₁).card ≤ A₁.card + 1 := Finset.card_insert_le w A₁
      have p8 : (insert w A₂).card ≤ A₂.card + 1 := Finset.card_insert_le w A₂
      have p9 : G.card + (G₁ ∩ G₂).card ≤ G₁.card + G₂.card := uni G₁ G₂ G hG
      omega
  · refine ⟨A₁, A₂, fun a ha => ((m1 a).1 ha).2, m4, fun a ha k => (m1 a).2 ⟨ha, k⟩, m3, ?_⟩
    intro G₁ G₂ G _ _ hG j1 j2
    have p9 : G.card + (G₁ ∩ G₂).card ≤ G₁.card + G₂.card := uni G₁ G₂ G hG
    omega

/-- the choice of a triangle in a part: that of `e` if it is there -/
theorem want (tB : S.TSet B) (e : D) (hd : d ∈ B → e ∈ S.tri d) :
    ∃ e', (e ∈ B → e' = e) ∧ (B.Nonempty → e' ∈ B) ∧ (d ∈ B → e' ∈ S.tri d) := by
  by_cases h : e ∈ B
  · exact ⟨e, fun _ => rfl, fun _ => h, hd⟩
  · have hdB : d ∉ B := fun k => h (tB.tri_sub k (hd k))
    rcases Finset.eq_empty_or_nonempty B with k | ⟨y, hy⟩
    · refine ⟨e, fun _ => rfl, fun i => ?_, hd⟩
      rw [k] at i
      exact absurd i Finset.not_nonempty_empty
    · exact ⟨y, fun i => absurd i h, fun _ => hy, fun i => absurd i hdB⟩

/-- a triangle that is hit stays hit when flips are made elsewhere -/
theorem hit_same {G : Finset V} (h : Same B S T) (tB : S.TSet B) (hx : x ∈ B)
    (hh : S.Hit G x) : T.Hit G x := by
  have h1 : (S.res B).Hit G x := hh
  have h2 : (T.res B).Hit G x := (Twin.of_same h tB).hit_imp hx h1
  exact h2

/-- **Two groups with a common vertex `w`** (Lemma 4.6). The second one has no single
vertices -/
theorem can_union (hS : S.OK) (hY : Y ⊆ S.A) (t1 : (S.res Y).Closed Y₁)
    (t2 : (S.res Y).Closed Y₂) (hdj : Disjoint Y₁ Y₂) (hq : Disjoint Q₁ Q₂)
    (h1 : S.Can r d Y₁ Q₁ Z) (h2 : S.Can r d Y₂ Q₂ ∅) (hw1 : S.Nm Y₁ Q₁ Z w)
    (hw2 : S.Nm Y₂ Q₂ ∅ w) : S.Can r d (Y₁ ∪ Y₂) (Q₁ ∪ Q₂) Z := by
  classical
  intro T As e hT hs hAs hZ he hd
  have gS : S.Glued := hS.glued
  have s1 : S.TSet Y₁ := TSet.of_res hY t1.1
  have s2 : S.TSet Y₂ := TSet.of_res hY t2.1
  have hA' : ∀ a ∈ As, S.Nm Y₁ Q₁ Z a ∨ S.Nm Y₂ Q₂ ∅ a := by
    intro a ha
    rcases hAs a ha with ⟨x, hx, k⟩ | ⟨q, hq', k⟩ | ⟨z, hz, k⟩
    · rcases Finset.mem_union.1 hx with i | i
      · exact Or.inl (Or.inl ⟨x, i, k⟩)
      · exact Or.inr (Or.inl ⟨x, i, k⟩)
    · rcases Finset.mem_union.1 hq' with i | i
      · exact Or.inl (Or.inr (Or.inl ⟨q, i, k⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨q, i, k⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨z, hz, k⟩))
  obtain ⟨B₁, B₂, b1, b2, b3, b4, b5⟩ :=
    share (N₁ := S.Nm Y₁ Q₁ Z) (N₂ := S.Nm Y₂ Q₂ ∅) (six_gv gS s1 Q₁) (six_gv gS s2 Q₂) hA' hw1 hw2
  have b3' : ∀ z ∈ Z, S.org z ∈ B₁ := fun z hz => b3 _ (hZ z hz) (nm_corner S hz)
  obtain ⟨e₁, w1, w2, w3⟩ := want (d := d) s1 e fun k => hd (Finset.mem_union_left Y₂ k)
  obtain ⟨e₂, w4, w5, w6⟩ := want (d := d) s2 e fun k => hd (Finset.mem_union_right Y₁ k)
  have o1 : Y₂ ⊆ S.A \ Y₁ :=
    fun x hx => Finset.mem_sdiff.2 ⟨s2.1 hx, fun k => Finset.disjoint_left.1 hdj k hx⟩
  have o2 : Y₁ ⊆ S.A \ Y₂ :=
    fun x hx => Finset.mem_sdiff.2 ⟨s1.1 hx, fun k => Finset.disjoint_left.1 hdj hx k⟩
  have o3 : S.A \ (Y₁ ∪ Y₂) ⊆ S.A \ Y₁ := by
    intro x hx
    obtain ⟨i1, i2⟩ := Finset.mem_sdiff.1 hx
    exact Finset.mem_sdiff.2 ⟨i1, fun k => i2 (Finset.mem_union_left Y₂ k)⟩
  have o4 : S.A \ (Y₁ ∪ Y₂) ⊆ S.A \ Y₂ := by
    intro x hx
    obtain ⟨i1, i2⟩ := Finset.mem_sdiff.1 hx
    exact Finset.mem_sdiff.2 ⟨i1, fun k => i2 (Finset.mem_union_right Y₁ k)⟩
  -- the first group in `T`
  have hs1 : Same Y₁ S T := hs.mono fun _ hx => Finset.mem_union_left Y₂ hx
  obtain ⟨T₁, G₁, k₁⟩ := h1 T B₁ e₁ hT hs1 b1 b3' w2 w3
  -- the second group in the region that the first one has reached
  have hT1 : Reach r d S T₁ := hT.trans k₁.reach
  have hs2 : Same Y₂ S T := hs.mono fun _ hx => Finset.mem_union_right Y₁ hx
  have hs3 : Same Y₂ S T₁ := hs2.trans (k₁.out.mono o1)
  have b6 : ∀ z ∈ (∅ : Finset D), S.org z ∈ B₂ := fun z hz => absurd hz (Finset.notMem_empty z)
  obtain ⟨T₂, G₂, k₂⟩ := h2 T₁ B₂ e₂ hT1 hs3 b2 b6 w5 w6
  -- both together
  have hT2 : Reach r d S T₂ := hT1.trans k₂.reach
  have g2 : T₂.Glued := (hT2.ok hS).glued
  have s3 : Same Y₁ T₁ T₂ := k₂.out.mono o2
  have tt1 : T₂.TSet Y₁ := s3.tset k₁.tset k₂.reach.A
  have tt : T₂.TSet (Y₁ ∪ Y₂) := tt1.union k₂.tset
  have gU : (T₂.res (Y₁ ∪ Y₂)).Glued := g2.res tt
  have u1 : Y₁ ⊆ Y₁ ∪ Y₂ := Finset.subset_union_left
  have u2 : Y₂ ⊆ Y₁ ∪ Y₂ := Finset.subset_union_right
  have u1' : Y₁ ⊆ (T₂.res (Y₁ ∪ Y₂)).A := u1
  have u2' : Y₂ ⊆ (T₂.res (Y₁ ∪ Y₂)).A := u2
  have f1 : ∀ x ∈ Y₁ ∪ Y₂, (T₂.res (Y₁ ∪ Y₂)).Fed (G₁ ∪ G₂) x := by
    intro x hx
    rcases Finset.mem_union.1 hx with k | k
    · have i1 : (T₁.res Y₁).Fed G₁ x := k₁.fed x k
      have i2 : (T₂.res Y₁).Fed G₁ x := Fed.congr s3 k₁.tset k i1
      have i3 : ((T₂.res (Y₁ ∪ Y₂)).res Y₁).Fed G₁ x := i2
      have i4 : (T₂.res (Y₁ ∪ Y₂)).Fed G₁ x := Fed.lift gU u1' k i3
      exact Fed.mono Finset.subset_union_left i4
    · have i1 : (T₂.res Y₂).Fed G₂ x := k₂.fed x k
      have i3 : ((T₂.res (Y₁ ∪ Y₂)).res Y₂).Fed G₂ x := i1
      have i4 : (T₂.res (Y₁ ∪ Y₂)).Fed G₂ x := Fed.lift gU u2' k i3
      exact Fed.mono Finset.subset_union_right i4
  have f2 : (Y₁ ∪ Y₂).Nonempty → T₂.Hit (G₁ ∪ G₂) e := by
    intro hne
    rcases Finset.mem_union.1 (he hne) with k | k
    · have i1 : T₁.Hit G₁ e₁ := k₁.hit ⟨e, k⟩
      rw [w1 k] at i1
      have i2 : T₂.Hit G₁ e := hit_same s3 k₁.tset k i1
      exact Hit.mono Finset.subset_union_left i2
    · have i1 : T₂.Hit G₂ e₂ := k₂.hit ⟨e, k⟩
      rw [w4 k] at i1
      exact Hit.mono Finset.subset_union_right i1
  have f3 : ∀ q ∈ Q₁ ∪ Q₂, S.org q ∈ G₁ ∪ G₂ ∨ S.dst q ∈ G₁ ∪ G₂ := by
    intro q hq'
    rcases Finset.mem_union.1 hq' with k | k
    · rcases k₁.wsh q k with i | i
      · exact Or.inl (Finset.mem_union_left G₂ i)
      · exact Or.inr (Finset.mem_union_left G₂ i)
    · rcases k₂.wsh q k with i | i
      · exact Or.inl (Finset.mem_union_right G₁ i)
      · exact Or.inr (Finset.mem_union_right G₁ i)
  have f4 : As ⊆ G₁ ∪ G₂ := by
    intro a ha
    rcases b4 a ha with k | k
    · exact Finset.mem_union_left G₂ (k₁.anc k)
    · exact Finset.mem_union_right G₁ (k₂.anc k)
  have f5 : 18 * (G₁ ∪ G₂).card ≤ S.gv (Y₁ ∪ Y₂) (Q₁ ∪ Q₂) + 6 + 12 * As.card := by
    rw [gv_union t1 t2 hdj hq]
    exact b5 G₁ G₂ (G₁ ∪ G₂) k₁.anc k₂.anc (fun a ha => Finset.mem_union.1 ha) k₁.card k₂.card
  -- a leaf of both together is a leaf of its group, and the other group does not change it
  have v1 : Y₁ ⊆ (S.res (Y₁ ∪ Y₂)).A := u1
  have v2 : Y₂ ⊆ (S.res (Y₁ ∪ Y₂)).A := u2
  have f6 : ∀ x ∈ Y₁ ∪ Y₂, (S.res (Y₁ ∪ Y₂)).Leaf x → Same (S.tri x) T T₂ := by
    intro x hx hl
    rcases Finset.mem_union.1 hx with k | k
    · have i1 : ((S.res (Y₁ ∪ Y₂)).res Y₁).Leaf x := Leaf.res v1 k hl
      have i2 : (S.res Y₁).Leaf x := i1
      have i3 : S.tri x ⊆ Y₁ := fun z hz => s1.tri_sub k hz
      have i4 : Same (S.tri x) T T₁ := k₁.frz x k i2
      have i5 : Same (S.tri x) T₁ T₂ := s3.mono i3
      exact i4.trans i5
    · have i1 : ((S.res (Y₁ ∪ Y₂)).res Y₂).Leaf x := Leaf.res v2 k hl
      have i2 : (S.res Y₂).Leaf x := i1
      have i3 : S.tri x ⊆ Y₂ := fun z hz => s2.tri_sub k hz
      have i4 : Same (S.tri x) T T₁ := (k₁.out.mono o1).mono i3
      have i5 : Same (S.tri x) T₁ T₂ := k₂.frz x k i2
      exact i4.trans i5
  exact ⟨T₂, G₁ ∪ G₂,
    { reach := k₁.reach.trans k₂.reach
      out := (k₁.out.mono o3).trans (k₂.out.mono o4)
      tset := tt
      card := f5
      anc := f4
      fed := f1
      hit := f2
      wsh := f3
      frz := f6 }⟩

/-! ## A group grows item by item -/

omit [DecidableEq D] in
/-- the component of `y` in the part `Y` -/
theorem comp (gY : (S.res Y).Glued) (hy : y ∈ Y) :
    ∃ C : Finset D, (S.res Y).Closed C ∧ y ∈ C ∧ (S.res C).Conn ∧
      ∀ B : Finset D, (S.res Y).Closed B → (∃ x ∈ C, x ∈ B) → y ∈ B := by
  classical
  have hy' : y ∈ (S.res Y).A := hy
  have h1 : (S.res Y).Closed ((S.res Y).cmp y) := gY.cmp_closed
  have h2 : y ∈ (S.res Y).cmp y := mem_cmp_self hy'
  have h3 : ((S.res Y).res ((S.res Y).cmp y)).Conn := gY.cmp_conn hy'
  have h4 : ∀ B : Finset D, (S.res Y).Closed B → (∃ x ∈ (S.res Y).cmp y, x ∈ B) → y ∈ B := by
    intro B hB hx
    obtain ⟨x, hx1, hx2⟩ := hx
    have k1 : (S.res Y).cmp x ⊆ B := Closed.cmp_sub hB hx2
    have k2 : y ∈ (S.res Y).cmp x := gY.cmp_symm hy' hx1
    exact k1 k2
  exact ⟨(S.res Y).cmp y, h1, h2, h3, h4⟩

/-- the rest gets smaller -/
theorem card_drop {Y B B' : Finset D} (hy : y ∈ Y) (h1 : y ∉ B) (h2 : y ∈ B') (hB : B ⊆ B') :
    (Y \ B').card < (Y \ B).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
  · intro x hx
    obtain ⟨i1, i2⟩ := Finset.mem_sdiff.1 hx
    exact Finset.mem_sdiff.2 ⟨i1, fun k => i2 (hB k)⟩
  · intro k
    have i : y ∈ Y \ B := Finset.mem_sdiff.2 ⟨hy, h1⟩
    rw [← k] at i
    exact (Finset.mem_sdiff.1 i).2 h2

/-- if no item outside `Y₁`, `Q₁`, `Z₁` has a vertex in common with them, there is no item
outside -/
theorem full (gS : S.Glued) (tY : S.TSet Y) (hg : S.Hang Y Q Z) (cY : (S.res Y).Closed Y₁)
    (hQ : Q₁ ⊆ Q) (hZ : Z₁ ⊆ Z) (hne : ∃ v, S.Nm Y₁ Q₁ Z₁ v)
    (h1 : ¬ ∃ y ∈ Y, y ∉ Y₁ ∧ S.Nm Y₁ Q₁ Z₁ (S.org y))
    (h2 : ¬ ∃ q ∈ Q, q ∉ Q₁ ∧ (S.Nm Y₁ Q₁ Z₁ (S.org q) ∨ S.Nm Y₁ Q₁ Z₁ (S.dst q)))
    (h3 : ¬ ∃ z ∈ Z, z ∉ Z₁ ∧ S.Nm Y₁ Q₁ Z₁ (S.org z)) : Y₁ = Y ∧ Q₁ = Q ∧ Z₁ = Z := by
  have hY : Y₁ ⊆ Y := cY.1.1
  have P1 : ∀ x ∈ Y ∪ Q, (S.Nm Y₁ Q₁ Z₁ (S.org x) ↔ S.Nm Y₁ Q₁ Z₁ (S.dst x)) := by
    intro x hx
    rcases Finset.mem_union.1 hx with k | k
    · by_cases j : x ∈ Y₁
      · have j1 : S.nx x ∈ Y₁ := cY.1.2 x j
        have j2 : S.Nm Y₁ Q₁ Z₁ (S.dst x) := Or.inl ⟨S.nx x, j1, rfl⟩
        exact iff_of_true (nm_dart S j) j2
      · have j1 : S.nx x ∉ Y₁ := by
          intro l
          have l2 : (S.res Y).pv (S.nx x) ∈ Y₁ := cY.1.pv_mem l
          have l3 : S.pv (S.nx x) = x := gS.pv_nx (tY.1 k)
          have l4 : S.pv (S.nx x) ∈ Y₁ := l2
          rw [l3] at l4
          exact j l4
        have j2 : ¬ S.Nm Y₁ Q₁ Z₁ (S.org x) := fun i => h1 ⟨x, k, j, i⟩
        have j3 : ¬ S.Nm Y₁ Q₁ Z₁ (S.dst x) := fun i => h1 ⟨S.nx x, tY.2 x k, j1, i⟩
        exact iff_of_false j2 j3
    · by_cases j : x ∈ Q₁
      · exact iff_of_true (nm_org S j) (nm_dst S j)
      · have j2 : ¬ S.Nm Y₁ Q₁ Z₁ (S.org x) := fun i => h2 ⟨x, k, j, Or.inl i⟩
        have j3 : ¬ S.Nm Y₁ Q₁ Z₁ (S.dst x) := fun i => h2 ⟨x, k, j, Or.inr i⟩
        exact iff_of_false j2 j3
  obtain ⟨v, hv⟩ := hne
  have hv' : S.Nm Y Q Z v := hv.mono hY hQ hZ
  have P2 : ∀ u, S.Nm Y Q Z u → S.Nm Y₁ Q₁ Z₁ u := by
    intro u hu
    have k : S.Tie (Y ∪ Q) v u := hg v u hv' hu
    exact k (S.Nm Y₁ Q₁ Z₁) P1 hv
  refine ⟨Finset.Subset.antisymm hY fun y hy => ?_, Finset.Subset.antisymm hQ fun q hq => ?_,
    Finset.Subset.antisymm hZ fun z hz => ?_⟩
  · by_contra j
    exact h1 ⟨y, hy, j, P2 _ (nm_dart S hy)⟩
  · by_contra j
    exact h2 ⟨q, hq, j, Or.inl (P2 _ (nm_org S hq))⟩
  · by_contra j
    exact h3 ⟨z, hz, j, P2 _ (nm_corner S hz)⟩

omit [DecidableEq D] in
theorem not_all {Y' : Finset D} (tY : S.TSet Y) (hYA : Y ≠ S.A) (h : Y' ⊆ Y) : Y' ≠ S.A := by
  classical
  intro k
  rw [k] at h
  exact hYA (Finset.Subset.antisymm tY.1 h)

/-- if guards exist for a nonempty part of the group, they exist for the whole group: the part
grows, and `n` is the number of missing items -/
theorem grow (hS : S.OK) (ih : S.Ind r) (tY : S.TSet Y) (hYA : Y ≠ S.A) (hg : S.Hang Y Q Z) :
    ∀ (n : ℕ) (Y₁ Q₁ Z₁ : Finset D), (Y \ Y₁).card + (Q \ Q₁).card + (Z \ Z₁).card = n →
      (S.res Y).Closed Y₁ → Q₁ ⊆ Q → Z₁ ⊆ Z → (∃ v, S.Nm Y₁ Q₁ Z₁ v) → S.Can r d Y₁ Q₁ Z₁ →
      S.Can r d Y Q Z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro Y₁ Q₁ Z₁ hn cY hQ hZ hne hc
    have gS : S.Glued := hS.glued
    have gY : (S.res Y).Glued := gS.res tY
    by_cases h1 : ∃ y ∈ Y, y ∉ Y₁ ∧ S.Nm Y₁ Q₁ Z₁ (S.org y)
    · -- a component
      obtain ⟨y, hy, hy1, hyn⟩ := h1
      obtain ⟨C, cC, yC, kC, mC⟩ := comp gY hy
      have dj : Disjoint Y₁ C := Finset.disjoint_left.2 fun x i j => hy1 (mC Y₁ cY ⟨x, j, i⟩)
      have sC : S.TSet C := TSet.of_res tY.1 cC.1
      have nC : C ≠ S.A := not_all tY hYA cC.1.1
      have k1 : S.Can r d C ∅ ∅ := can_comp hS ih sC kC nC
      have k2 : S.Can r d (Y₁ ∪ C) (Q₁ ∪ ∅) Z₁ :=
        can_union hS tY.1 cY cC dj (Finset.disjoint_empty_right Q₁) hc k1 hyn (nm_dart S yC)
      have k3 : Q₁ ∪ ∅ = Q₁ := Finset.union_empty Q₁
      rw [k3] at k2
      have k4 : (Y \ (Y₁ ∪ C)).card < (Y \ Y₁).card :=
        card_drop hy hy1 (Finset.mem_union_right Y₁ yC) Finset.subset_union_left
      have k5 : (Y \ (Y₁ ∪ C)).card + (Q \ Q₁).card + (Z \ Z₁).card < n := by omega
      have k6 : ∃ v, S.Nm (Y₁ ∪ C) Q₁ Z₁ v :=
        ⟨S.org y, nm_dart S (Finset.mem_union_right Y₁ yC)⟩
      exact IH _ k5 (Y₁ ∪ C) Q₁ Z₁ rfl (closed_union cY cC) hQ hZ k6 k2
    · by_cases h2 : ∃ q ∈ Q, q ∉ Q₁ ∧ (S.Nm Y₁ Q₁ Z₁ (S.org q) ∨ S.Nm Y₁ Q₁ Z₁ (S.dst q))
      · -- a wall
        obtain ⟨q, hq, hq1, hqn⟩ := h2
        have dq : Disjoint Q₁ {q} := Finset.disjoint_singleton_right.2 hq1
        have mq : q ∈ ({q} : Finset D) := Finset.mem_singleton_self q
        have c0 : (S.res Y).Closed ∅ := closed_empty (S.res Y)
        have d0 : Disjoint Y₁ ∅ := Finset.disjoint_empty_right Y₁
        have k1 : S.Can r d ∅ {q} ∅ := can_wall q
        have k2 : S.Can r d (Y₁ ∪ ∅) (Q₁ ∪ {q}) Z₁ := by
          rcases hqn with k | k
          · exact can_union hS tY.1 cY c0 d0 dq hc k1 k (nm_org S mq)
          · exact can_union hS tY.1 cY c0 d0 dq hc k1 k (nm_dst S mq)
        have k3 : Y₁ ∪ ∅ = Y₁ := Finset.union_empty Y₁
        rw [k3] at k2
        have k4 : (Q \ (Q₁ ∪ {q})).card < (Q \ Q₁).card :=
          card_drop hq hq1 (Finset.mem_union_right Q₁ mq) Finset.subset_union_left
        have k5 : (Y \ Y₁).card + (Q \ (Q₁ ∪ {q})).card + (Z \ Z₁).card < n := by omega
        have k6 : ∃ v, S.Nm Y₁ (Q₁ ∪ {q}) Z₁ v :=
          ⟨S.org q, nm_org S (Finset.mem_union_right Q₁ mq)⟩
        have k7 : Q₁ ∪ {q} ⊆ Q :=
          Finset.union_subset hQ (Finset.singleton_subset_iff.2 hq)
        exact IH _ k5 Y₁ (Q₁ ∪ {q}) Z₁ rfl cY k7 hZ k6 k2
      · by_cases h3 : ∃ z ∈ Z, z ∉ Z₁ ∧ S.Nm Y₁ Q₁ Z₁ (S.org z)
        · -- a single vertex
          obtain ⟨z, hz, hz1, hzn⟩ := h3
          have k2 : S.Can r d Y₁ Q₁ (insert z Z₁) := can_add_corner hc hzn
          have k4 : (Z \ insert z Z₁).card < (Z \ Z₁).card :=
            card_drop hz hz1 (Finset.mem_insert_self z Z₁) (Finset.subset_insert z Z₁)
          have k5 : (Y \ Y₁).card + (Q \ Q₁).card + (Z \ insert z Z₁).card < n := by omega
          have k6 : ∃ v, S.Nm Y₁ Q₁ (insert z Z₁) v :=
            ⟨S.org z, nm_corner S (Finset.mem_insert_self z Z₁)⟩
          have k7 : insert z Z₁ ⊆ Z := Finset.insert_subset hz hZ
          exact IH _ k5 Y₁ Q₁ (insert z Z₁) rfl cY hQ k7 k6 k2
        · -- nothing is left
          obtain ⟨e1, e2, e3⟩ := full gS tY hg cY hQ hZ hne h1 h2 h3
          rw [e1, e2, e3] at hc
          exact hc

/-- guards exist for every group -/
theorem can_all (hS : S.OK) (ih : S.Ind r) (tY : S.TSet Y) (hYA : Y ≠ S.A)
    (hg : S.Hang Y Q Z) : S.Can r d Y Q Z := by
  have gS : S.Glued := hS.glued
  have gY : (S.res Y).Glued := gS.res tY
  have c0 : (S.res Y).Closed ∅ := closed_empty (S.res Y)
  rcases Finset.eq_empty_or_nonempty Y with h1 | ⟨y, hy⟩
  · rcases Finset.eq_empty_or_nonempty Q with h2 | ⟨q, hq⟩
    · rcases Finset.eq_empty_or_nonempty Z with h3 | ⟨z, hz⟩
      · rw [h1, h2, h3]
        exact can_empty
      · exact grow hS ih tY hYA hg _ ∅ ∅ {z} rfl c0 (Finset.empty_subset Q)
          (Finset.singleton_subset_iff.2 hz)
          ⟨S.org z, nm_corner S (Finset.mem_singleton_self z)⟩ (can_corner z)
    · exact grow hS ih tY hYA hg _ ∅ {q} ∅ rfl c0 (Finset.singleton_subset_iff.2 hq)
        (Finset.empty_subset Z) ⟨S.org q, nm_org S (Finset.mem_singleton_self q)⟩ (can_wall q)
  · obtain ⟨C, cC, yC, kC, _⟩ := comp gY hy
    have sC : S.TSet C := TSet.of_res tY.1 cC.1
    have nC : C ≠ S.A := not_all tY hYA cC.1.1
    exact grow hS ih tY hYA hg _ C ∅ ∅ rfl cC (Finset.empty_subset Q) (Finset.empty_subset Z)
      ⟨S.org y, nm_dart S yC⟩ (can_comp hS ih sC kC nC)

end Srv

/-! ## One group -/

/-- **One group** (Lemma 4.6), for every complex for which Theorem 2.8
holds for all complexes with fewer triangles. The items are the triangles `Y`, the walls `Q` and the
single vertices `Z`. `As` are the prescribed vertices; those of `Z` must be among them. The chosen
triangle is that of `e` -/
theorem serve_of (hS : S.OK) (ih : S.Ind r) (tY : S.TSet Y) (hYA : Y ≠ S.A)
    (hg : S.Hang Y Q Z) (hA : ∀ a ∈ As, S.Nm Y Q Z a) (hZ : ∀ z ∈ Z, S.org z ∈ As)
    (he : Y.Nonempty → e ∈ Y) (hd : d ∈ Y → e ∈ S.tri d) :
    ∃ (T : Reg D V) (G : Finset V), S.Serves r d e S T Y Q As G :=
  have h : S.Can r d Y Q Z := Srv.can_all hS ih tY hYA hg
  h S As e Reach.refl (Same.refl Y S) hA hZ he hd

/-- **Lemma 4.6** for a smallest counterexample, without single vertices. The chosen
triangle is that of `e`; if the root `d` lies in `Y`, it must be the triangle of `d` -/
theorem Min.serve {k : ℕ} (M : Min r S d k) (tY : S.TSet Y) (hYA : Y ≠ S.A) (hg : S.Hang Y Q ∅)
    (hA : ∀ a ∈ As, S.Nm Y Q ∅ a) (he : Y.Nonempty → e ∈ Y) (hd : d ∈ Y → e ∈ S.tri d) :
    ∃ T : Reg D V, Reach r d S T ∧ Same (S.A \ Y) S T ∧ T.TSet Y ∧ ∃ G : Finset V,
      18 * G.card ≤ S.gv Y Q + 6 + 12 * As.card ∧ As ⊆ G ∧ (∀ x ∈ Y, (T.res Y).Fed G x) ∧
      (Y.Nonempty → T.Hit G e) ∧ (∀ q ∈ Q, S.org q ∈ G ∨ S.dst q ∈ G) ∧
      ∀ x ∈ Y, (S.res Y).Leaf x → Same (S.tri x) S T := by
  have hZ : ∀ z ∈ (∅ : Finset D), S.org z ∈ As := fun z hz => absurd hz (Finset.notMem_empty z)
  obtain ⟨T, G, h⟩ := serve_of M.ok (M.ih r) tY hYA hg hA hZ he hd
  exact ⟨T, h.reach, h.out, h.tset, G, h.card, h.anc, h.fed, h.hit, h.wsh,
    h.frz⟩

/-! ## The groups of all items -/

open Classical in
/-- the group of the item `x` -/
def grp (S : Reg D V) (Y Q Z : Finset D) (x : D) : Finset D :=
  (Y ∪ Q ∪ Z).filter fun y => S.Tie (Y ∪ Q) (S.org x) (S.org y)

/-- the set of all groups -/
def groups (S : Reg D V) (Y Q Z : Finset D) : Finset (Finset D) :=
  (Y ∪ Q ∪ Z).image (S.grp Y Q Z)

open Classical in
/-- the single vertices in the group `g` -/
def anc (S : Reg D V) (Z g : Finset D) : Finset V := (g ∩ Z).image S.org

theorem mem_grp : y ∈ S.grp Y Q Z x ↔ y ∈ Y ∪ Q ∪ Z ∧ S.Tie (Y ∪ Q) (S.org x) (S.org y) := by
  unfold grp
  classical
  exact Finset.mem_filter

theorem mem_groups : g ∈ S.groups Y Q Z ↔ ∃ x ∈ Y ∪ Q ∪ Z, S.grp Y Q Z x = g := by
  unfold groups
  exact Finset.mem_image

theorem mem_anc : v ∈ S.anc Z g ↔ ∃ z ∈ g ∩ Z, S.org z = v := by
  unfold anc
  classical
  exact Finset.mem_image

theorem mem_grp_self (hx : x ∈ Y ∪ Q ∪ Z) : x ∈ S.grp Y Q Z x :=
  mem_grp.2 ⟨hx, Tie.refl S _ _⟩

theorem grp_mem_groups (hx : x ∈ Y ∪ Q ∪ Z) : S.grp Y Q Z x ∈ S.groups Y Q Z :=
  mem_groups.2 ⟨x, hx, rfl⟩

/-- items with tied vertices are in the same group -/
theorem grp_eq (h : S.Tie (Y ∪ Q) (S.org x) (S.org y)) : S.grp Y Q Z x = S.grp Y Q Z y := by
  ext z
  rw [mem_grp, mem_grp]
  exact ⟨fun k => ⟨k.1, h.symm.trans k.2⟩, fun k => ⟨k.1, h.trans k.2⟩⟩

/-- two items are in the same group if and only if their vertices are tied -/
theorem grp_eq_iff (hy : y ∈ Y ∪ Q ∪ Z) :
    S.grp Y Q Z x = S.grp Y Q Z y ↔ S.Tie (Y ∪ Q) (S.org x) (S.org y) := by
  constructor
  · intro h
    have h1 : y ∈ S.grp Y Q Z x := by
      rw [h]
      exact mem_grp_self hy
    exact (mem_grp.1 h1).2
  · exact grp_eq

/-- an item lies in one group only -/
theorem grp_of_mem (hg : g ∈ S.groups Y Q Z) (hy : y ∈ g) : S.grp Y Q Z y = g := by
  obtain ⟨x, _, hx⟩ := mem_groups.1 hg
  rw [← hx] at hy
  have h1 : S.grp Y Q Z x = S.grp Y Q Z y := grp_eq (mem_grp.1 hy).2
  exact h1.symm.trans hx

/-- **To count the groups**: if every item is tied to one of the vertices `c i`, there are at most
as many groups as indices `i` -/
theorem card_groups_le {ι : Type} (I : Finset ι) (c : ι → V)
    (h : ∀ x ∈ Y ∪ Q ∪ Z, ∃ i ∈ I, S.Tie (Y ∪ Q) (c i) (S.org x)) :
    (S.groups Y Q Z).card ≤ I.card := by
  classical
  have h1 : S.groups Y Q Z ⊆
      I.image fun i => (Y ∪ Q ∪ Z).filter fun y => S.Tie (Y ∪ Q) (c i) (S.org y) := by
    intro g hg
    obtain ⟨x, hx, hxg⟩ := mem_groups.1 hg
    obtain ⟨i, hi, hix⟩ := h x hx
    refine Finset.mem_image.2 ⟨i, hi, ?_⟩
    show ((Y ∪ Q ∪ Z).filter fun y => S.Tie (Y ∪ Q) (c i) (S.org y)) = g
    rw [← hxg]
    ext y
    rw [mem_grp, Finset.mem_filter]
    exact ⟨fun k => ⟨k.1, hix.symm.trans k.2⟩, fun k => ⟨k.1, hix.trans k.2⟩⟩
  exact (Finset.card_le_card h1).trans Finset.card_image_le

namespace Srv

theorem sub_Y : Y ⊆ Y ∪ Q ∪ Z :=
  fun _ hx => Finset.mem_union_left Z (Finset.mem_union_left Q hx)
theorem sub_Q : Q ⊆ Y ∪ Q ∪ Z :=
  fun _ hx => Finset.mem_union_left Z (Finset.mem_union_right Y hx)
theorem sub_Z : Z ⊆ Y ∪ Q ∪ Z := fun _ hx => Finset.mem_union_right (Y ∪ Q) hx

/-- no link leaves the triangles of a group -/
theorem group_closed (gS : S.Glued) (tY : S.TSet Y) (hg : g ∈ S.groups Y Q Z) :
    (S.res Y).Closed (g ∩ Y) := by
  obtain ⟨x, _, hx⟩ := mem_groups.1 hg
  have key : ∀ y ∈ g ∩ Y, ∀ z ∈ Y, S.org z = S.dst y → z ∈ g ∩ Y := by
    intro y hy z hz hzy
    obtain ⟨hy1, hy2⟩ := Finset.mem_inter.1 hy
    rw [← hx] at hy1
    have k1 : S.Tie (Y ∪ Q) (S.org x) (S.org y) := (mem_grp.1 hy1).2
    have k2 : S.Tie (Y ∪ Q) (S.org y) (S.dst y) := tie_dart S (Finset.mem_union_left Q hy2)
    have k3 : S.Tie (Y ∪ Q) (S.org x) (S.org z) := by
      rw [hzy]
      exact k1.trans k2
    have k4 : z ∈ S.grp Y Q Z x := mem_grp.2 ⟨sub_Y hz, k3⟩
    rw [hx] at k4
    exact Finset.mem_inter.2 ⟨k4, hz⟩
  have h1 : ∀ y ∈ g ∩ Y, S.nx y ∈ g ∩ Y :=
    fun y hy => key y hy (S.nx y) (tY.2 y (Finset.mem_inter.1 hy).2) rfl
  have h2 : ∀ y ∈ g ∩ Y, (S.res Y).Link y → S.lk y ∈ g ∩ Y := by
    intro y hy hl
    have k1 : S.lk y ∈ Y := hl.2.1
    have k2 : S.org (S.lk y) = S.dst y := gS.ends y ((link_res tY.1).1 hl).2.1
    exact key y hy (S.lk y) k1 k2
  have h0 : g ∩ Y ⊆ Y := Finset.inter_subset_right
  exact ⟨⟨h0, h1⟩, h2⟩

/-- the items of a group are tied to one another by darts of this group alone -/
theorem group_hang (hg : g ∈ S.groups Y Q Z) : S.Hang (g ∩ Y) (g ∩ Q) (g ∩ Z) := by
  obtain ⟨x, _, hx⟩ := mem_groups.1 hg
  have m0 : ∀ y ∈ g, S.Tie (Y ∪ Q) (S.org x) (S.org y) := by
    intro y hy
    rw [← hx] at hy
    exact (mem_grp.1 hy).2
  have m1 : ∀ y ∈ Y ∪ Q, S.Tie (Y ∪ Q) (S.org x) (S.org y) → y ∈ (g ∩ Y) ∪ (g ∩ Q) := by
    intro y hy k
    have k1 : y ∈ S.grp Y Q Z x := mem_grp.2 ⟨Finset.mem_union_left Z hy, k⟩
    rw [hx] at k1
    rcases Finset.mem_union.1 hy with i | i
    · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨k1, i⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨k1, i⟩)
  have m2 : ∀ u, S.Nm (g ∩ Y) (g ∩ Q) (g ∩ Z) u → S.Tie (Y ∪ Q) (S.org x) u := by
    intro u hu
    rcases hu with ⟨y, hy, k⟩ | ⟨q, hq, k⟩ | ⟨z, hz, k⟩
    · rw [← k]
      exact m0 y (Finset.mem_inter.1 hy).1
    · obtain ⟨i1, i2⟩ := Finset.mem_inter.1 hq
      rcases k with k | k
      · rw [← k]
        exact m0 q i1
      · rw [← k]
        exact (m0 q i1).trans (tie_dart S (Finset.mem_union_right Y i2))
    · rw [← k]
      exact m0 z (Finset.mem_inter.1 hz).1
  intro u v hu hv P hP hPu
  have t1 : S.Tie (Y ∪ Q) u v := (m2 u hu).symm.trans (m2 v hv)
  have t2 : ∀ y ∈ Y ∪ Q, ((S.Tie (Y ∪ Q) (S.org x) (S.org y) → P (S.org y)) ↔
      (S.Tie (Y ∪ Q) (S.org x) (S.dst y) → P (S.dst y))) := by
    intro y hy
    have k0 : S.Tie (Y ∪ Q) (S.org y) (S.dst y) := tie_dart S hy
    constructor
    · intro h k
      have k1 : S.Tie (Y ∪ Q) (S.org x) (S.org y) := k.trans k0.symm
      exact (hP y (m1 y hy k1)).1 (h k1)
    · intro h k
      have k1 : S.Tie (Y ∪ Q) (S.org x) (S.dst y) := k.trans k0
      exact (hP y (m1 y hy k)).2 (h k1)
  have t3 : S.Tie (Y ∪ Q) (S.org x) v → P v :=
    t1 (fun a => S.Tie (Y ∪ Q) (S.org x) a → P a) t2 fun _ => hPu
  exact t3 (m2 v hv)

/-- different groups have no common triangle -/
theorem group_disj {g' : Finset D} (hg : g ∈ S.groups Y Q Z) (hg' : g' ∈ S.groups Y Q Z)
    (hne : g ≠ g') : Disjoint (g ∩ Y) (g' ∩ Y) := by
  refine Finset.disjoint_left.2 fun x h1 h2 => hne ?_
  have k1 : S.grp Y Q Z x = g := grp_of_mem hg (Finset.mem_inter.1 h1).1
  have k2 : S.grp Y Q Z x = g' := grp_of_mem hg' (Finset.mem_inter.1 h2).1
  exact k1.symm.trans k2

theorem inter_eq (hg : g ∈ S.groups Y Q Z) (hB : B ⊆ Y ∪ Q ∪ Z) :
    (B.filter fun y => S.grp Y Q Z y = g) = g ∩ B := by
  ext y
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    have h3 : y ∈ S.grp Y Q Z y := mem_grp_self (hB h1)
    rw [h2] at h3
    exact Finset.mem_inter.2 ⟨h3, h1⟩
  · intro h
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 h
    exact Finset.mem_filter.2 ⟨h2, grp_of_mem hg h1⟩

/-- a sum over items is the sum of the sums over the groups -/
theorem sum_groups (S : Reg D V) (hB : B ⊆ Y ∪ Q ∪ Z) (f : D → ℕ) :
    ∑ g ∈ S.groups Y Q Z, ∑ y ∈ g ∩ B, f y = ∑ y ∈ B, f y := by
  have h1 : ∀ y ∈ B, S.grp Y Q Z y ∈ S.groups Y Q Z := fun y hy => grp_mem_groups (hB hy)
  have h2 : ∑ g ∈ S.groups Y Q Z, ∑ y ∈ B.filter (fun y => S.grp Y Q Z y = g), f y =
      ∑ y ∈ B, f y := Finset.sum_fiberwise_of_maps_to h1 f
  refine Eq.trans ?_ h2
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [inter_eq hg hB]

theorem card_groups (S : Reg D V) (hB : B ⊆ Y ∪ Q ∪ Z) :
    ∑ g ∈ S.groups Y Q Z, (g ∩ B).card = B.card := by
  have h1 : ∑ g ∈ S.groups Y Q Z, ∑ _y ∈ g ∩ B, (1 : ℕ) = ∑ _y ∈ B, (1 : ℕ) :=
    sum_groups S hB fun _ => 1
  have h2 : ∑ g ∈ S.groups Y Q Z, (g ∩ B).card = ∑ g ∈ S.groups Y Q Z, ∑ _y ∈ g ∩ B, (1 : ℕ) :=
    Finset.sum_congr rfl fun g _ => Finset.card_eq_sum_ones (g ∩ B)
  have h3 : B.card = ∑ _y ∈ B, (1 : ℕ) := Finset.card_eq_sum_ones B
  exact h2.trans (h1.trans h3.symm)

theorem card_anc_le (S : Reg D V) (Z g : Finset D) : (S.anc Z g).card ≤ (g ∩ Z).card := by
  unfold anc
  classical
  exact Finset.card_image_le

end Srv

/-- **`gv` of the groups adds up to `gv` of all items.** With `Min.row_value` this is the sum in
Lemma 5.1 -/
theorem sum_gv (gS : S.Glued) (tY : S.TSet Y) :
    ∑ g ∈ S.groups Y Q Z, S.gv (g ∩ Y) (g ∩ Q) = S.gv Y Q := by
  have h1 : ∀ g ∈ S.groups Y Q Z,
      S.gv (g ∩ Y) (g ∩ Q) = (∑ y ∈ g ∩ Y, S.wt Y y) + 12 * (g ∩ Q).card := by
    intro g hg
    have k1 : (S.res (g ∩ Y)).val6 = ∑ y ∈ g ∩ Y, S.wt Y y :=
      Srv.val6_part (Srv.group_closed gS tY hg)
    unfold gv
    rw [k1]
  have h2 : ∑ g ∈ S.groups Y Q Z, ∑ y ∈ g ∩ Y, S.wt Y y = ∑ y ∈ Y, S.wt Y y :=
    Srv.sum_groups S Srv.sub_Y (S.wt Y)
  have h3 : ∑ g ∈ S.groups Y Q Z, (g ∩ Q).card = Q.card := Srv.card_groups S Srv.sub_Q
  have h4 : (S.res Y).Closed Y := (gS.res tY).closed_A
  have h5 : (S.res Y).val6 = ∑ y ∈ Y, S.wt Y y := Srv.val6_part h4
  have h6 : ∑ g ∈ S.groups Y Q Z, 12 * (g ∩ Q).card =
      12 * ∑ g ∈ S.groups Y Q Z, (g ∩ Q).card := (Finset.mul_sum _ _ _).symm
  have h7 : ∑ g ∈ S.groups Y Q Z, S.gv (g ∩ Y) (g ∩ Q) =
      ∑ g ∈ S.groups Y Q Z, ((∑ y ∈ g ∩ Y, S.wt Y y) + 12 * (g ∩ Q).card) :=
    Finset.sum_congr rfl h1
  have h8 : ∑ g ∈ S.groups Y Q Z, ((∑ y ∈ g ∩ Y, S.wt Y y) + 12 * (g ∩ Q).card) =
      (∑ g ∈ S.groups Y Q Z, ∑ y ∈ g ∩ Y, S.wt Y y) +
        ∑ g ∈ S.groups Y Q Z, 12 * (g ∩ Q).card := Finset.sum_add_distrib
  have h9 : S.gv Y Q = (S.res Y).val6 + 12 * Q.card := rfl
  omega

/-- the sum of the bounds `⌊(w + 2 |A|) / 3⌋` over the groups: `6 (w - 1) / 18` adds up as in
`sum_gv`, each single vertex adds at most `12 / 18`, and each group `6 / 18` -/
theorem sum_floor (gS : S.Glued) (tY : S.TSet Y) :
    18 * (∑ g ∈ S.groups Y Q Z, (S.gv (g ∩ Y) (g ∩ Q) + 12 * (S.anc Z g).card + 6) / 18) ≤
      S.gv Y Q + 12 * Z.card + 6 * (S.groups Y Q Z).card := by
  have h1 : ∀ g ∈ S.groups Y Q Z,
      18 * ((S.gv (g ∩ Y) (g ∩ Q) + 12 * (S.anc Z g).card + 6) / 18) ≤
        S.gv (g ∩ Y) (g ∩ Q) + 12 * (g ∩ Z).card + 6 := by
    intro g _
    have k1 : (S.anc Z g).card ≤ (g ∩ Z).card := Srv.card_anc_le S Z g
    omega
  have h2 : ∑ g ∈ S.groups Y Q Z, S.gv (g ∩ Y) (g ∩ Q) = S.gv Y Q := sum_gv gS tY
  have h3 : ∑ g ∈ S.groups Y Q Z, 12 * (g ∩ Z).card =
      12 * ∑ g ∈ S.groups Y Q Z, (g ∩ Z).card := (Finset.mul_sum _ _ _).symm
  have h3' : ∑ g ∈ S.groups Y Q Z, (g ∩ Z).card = Z.card := Srv.card_groups S Srv.sub_Z
  have h4 : ∑ _g ∈ S.groups Y Q Z, (6 : ℕ) = (S.groups Y Q Z).card * 6 :=
    Finset.sum_const_nat fun _ _ => rfl
  have h7 : ∑ g ∈ S.groups Y Q Z,
      18 * ((S.gv (g ∩ Y) (g ∩ Q) + 12 * (S.anc Z g).card + 6) / 18) =
      18 * ∑ g ∈ S.groups Y Q Z,
        ((S.gv (g ∩ Y) (g ∩ Q) + 12 * (S.anc Z g).card + 6) / 18) := (Finset.mul_sum _ _ _).symm
  have h8 : ∑ g ∈ S.groups Y Q Z, (S.gv (g ∩ Y) (g ∩ Q) + 12 * (g ∩ Z).card + 6) =
      (∑ g ∈ S.groups Y Q Z, (S.gv (g ∩ Y) (g ∩ Q) + 12 * (g ∩ Z).card)) +
        ∑ _g ∈ S.groups Y Q Z, (6 : ℕ) := Finset.sum_add_distrib
  have h9 : ∑ g ∈ S.groups Y Q Z, (S.gv (g ∩ Y) (g ∩ Q) + 12 * (g ∩ Z).card) =
      (∑ g ∈ S.groups Y Q Z, S.gv (g ∩ Y) (g ∩ Q)) +
        ∑ g ∈ S.groups Y Q Z, 12 * (g ∩ Z).card := Finset.sum_add_distrib
  have h5 : ∑ g ∈ S.groups Y Q Z,
      18 * ((S.gv (g ∩ Y) (g ∩ Q) + 12 * (S.anc Z g).card + 6) / 18) ≤
      ∑ g ∈ S.groups Y Q Z, (S.gv (g ∩ Y) (g ∩ Q) + 12 * (g ∩ Z).card + 6) :=
    Finset.sum_le_sum h1
  omega

/-- if `w + 2 |A|` is not divisible by 3 for the group `g₀`, the estimate in `sum_floor` improves by
`6 / 18`. In terms of `gv`, divisible by 3 means 12 modulo 18 -/
theorem sum_floor_lt (gS : S.Glued) (tY : S.TSet Y) {g₀ : Finset D} (hg₀ : g₀ ∈ S.groups Y Q Z)
    (hn : (S.gv (g₀ ∩ Y) (g₀ ∩ Q) + 12 * (S.anc Z g₀).card) % 18 ≠ 12) :
    18 * (∑ g ∈ S.groups Y Q Z, (S.gv (g ∩ Y) (g ∩ Q) + 12 * (S.anc Z g).card + 6) / 18) + 6 ≤
      S.gv Y Q + 12 * Z.card + 6 * (S.groups Y Q Z).card := by
  have h1 : ∀ g ∈ S.groups Y Q Z,
      18 * ((S.gv (g ∩ Y) (g ∩ Q) + 12 * (S.anc Z g).card + 6) / 18) +
        (if g = g₀ then 6 else 0 : ℕ) ≤ S.gv (g ∩ Y) (g ∩ Q) + 12 * (g ∩ Z).card + 6 := by
    intro g hg
    have k1 : (S.anc Z g).card ≤ (g ∩ Z).card := Srv.card_anc_le S Z g
    by_cases k : g = g₀
    · have k2 : S.TSet (g ∩ Y) := TSet.of_res tY.1 (Srv.group_closed gS tY hg).1
      have k3 : 6 ∣ S.gv (g ∩ Y) (g ∩ Q) := Srv.six_gv gS k2 (g ∩ Q)
      rw [← k] at hn
      rw [ite_eq_left k]
      omega
    · rw [ite_eq_right k]
      omega
  have h2 : ∑ g ∈ S.groups Y Q Z, S.gv (g ∩ Y) (g ∩ Q) = S.gv Y Q := sum_gv gS tY
  have h3 : ∑ g ∈ S.groups Y Q Z, 12 * (g ∩ Z).card =
      12 * ∑ g ∈ S.groups Y Q Z, (g ∩ Z).card := (Finset.mul_sum _ _ _).symm
  have h3' : ∑ g ∈ S.groups Y Q Z, (g ∩ Z).card = Z.card := Srv.card_groups S Srv.sub_Z
  have h4 : ∑ _g ∈ S.groups Y Q Z, (6 : ℕ) = (S.groups Y Q Z).card * 6 :=
    Finset.sum_const_nat fun _ _ => rfl
  have h7 : ∑ g ∈ S.groups Y Q Z,
      18 * ((S.gv (g ∩ Y) (g ∩ Q) + 12 * (S.anc Z g).card + 6) / 18) =
      18 * ∑ g ∈ S.groups Y Q Z,
        ((S.gv (g ∩ Y) (g ∩ Q) + 12 * (S.anc Z g).card + 6) / 18) := (Finset.mul_sum _ _ _).symm
  have h8 : ∑ g ∈ S.groups Y Q Z, (S.gv (g ∩ Y) (g ∩ Q) + 12 * (g ∩ Z).card + 6) =
      (∑ g ∈ S.groups Y Q Z, (S.gv (g ∩ Y) (g ∩ Q) + 12 * (g ∩ Z).card)) +
        ∑ _g ∈ S.groups Y Q Z, (6 : ℕ) := Finset.sum_add_distrib
  have h9 : ∑ g ∈ S.groups Y Q Z, (S.gv (g ∩ Y) (g ∩ Q) + 12 * (g ∩ Z).card) =
      (∑ g ∈ S.groups Y Q Z, S.gv (g ∩ Y) (g ∩ Q)) +
        ∑ g ∈ S.groups Y Q Z, 12 * (g ∩ Z).card := Finset.sum_add_distrib
  have h6 : ∑ g ∈ S.groups Y Q Z, (if g = g₀ then 6 else 0 : ℕ) = 6 :=
    (Finset.sum_ite_eq' (S.groups Y Q Z) g₀ fun _ => 6).trans (ite_eq_left hg₀)
  have h5 : ∑ g ∈ S.groups Y Q Z,
      (18 * ((S.gv (g ∩ Y) (g ∩ Q) + 12 * (S.anc Z g).card + 6) / 18) +
        (if g = g₀ then 6 else 0 : ℕ)) ≤
      ∑ g ∈ S.groups Y Q Z, (S.gv (g ∩ Y) (g ∩ Q) + 12 * (g ∩ Z).card + 6) :=
    Finset.sum_le_sum h1
  have h10 : ∑ g ∈ S.groups Y Q Z,
      (18 * ((S.gv (g ∩ Y) (g ∩ Q) + 12 * (S.anc Z g).card + 6) / 18) +
        (if g = g₀ then 6 else 0 : ℕ)) =
      (∑ g ∈ S.groups Y Q Z,
        18 * ((S.gv (g ∩ Y) (g ∩ Q) + 12 * (S.anc Z g).card + 6) / 18)) +
        ∑ g ∈ S.groups Y Q Z, (if g = g₀ then 6 else 0 : ℕ) := Finset.sum_add_distrib
  omega

/-! ## All groups, one after the other -/

namespace Srv

/-- what is known when the groups in `s` have been treated: `T` differs from `S` only in their
triangles, and `G` is a set of guards for them -/
structure Done (S : Reg D V) (r : Rule V) (d e : D) (Y Q Z : Finset D) (s : Finset (Finset D))
    (T : Reg D V) (G : Finset V) : Prop where
  reach : Reach r d S T
  out : ∀ B : Finset D, B ⊆ S.A → (∀ g ∈ s, Disjoint B (g ∩ Y)) → Same B S T
  card : G.card ≤ ∑ g ∈ s, (S.gv (g ∩ Y) (g ∩ Q) + 12 * (S.anc Z g).card + 6) / 18
  tset : ∀ g ∈ s, T.TSet (g ∩ Y)
  anc : ∀ g ∈ s, S.anc Z g ⊆ G
  fed : ∀ g ∈ s, ∀ x ∈ g ∩ Y, (T.res (g ∩ Y)).Fed G x
  hit : ∀ g ∈ s, e ∈ g ∩ Y → T.Hit G e
  wsh : ∀ g ∈ s, ∀ q ∈ g ∩ Q, S.org q ∈ G ∨ S.dst q ∈ G
  frz : ∀ g ∈ s, ∀ x ∈ g ∩ Y, (S.res (g ∩ Y)).Leaf x → Same (S.tri x) S T

theorem done_empty : Done S r d e Y Q Z ∅ S ∅ where
  reach := Reach.refl
  out := fun B _ _ => Same.refl B S
  card := (le_of_eq Finset.card_empty).trans (Nat.zero_le _)
  tset := fun g hg => absurd hg (Finset.notMem_empty g)
  anc := fun g hg => absurd hg (Finset.notMem_empty g)
  fed := fun g hg => absurd hg (Finset.notMem_empty g)
  hit := fun g hg => absurd hg (Finset.notMem_empty g)
  wsh := fun g hg => absurd hg (Finset.notMem_empty g)
  frz := fun g hg => absurd hg (Finset.notMem_empty g)

/-- one more group, treated in the region that the others have reached -/
theorem done_insert (hS : S.OK) (ih : S.Ind r) (tY : S.TSet Y) (hYA : Y ≠ S.A)
    (hd : d ∈ Y → e ∈ S.tri d) {s : Finset (Finset D)} {G : Finset V}
    (hs : ∀ g' ∈ s, g' ∈ S.groups Y Q Z) (hg : g ∈ S.groups Y Q Z) (hgs : g ∉ s)
    (H : Done S r d e Y Q Z s T G) :
    ∃ (T' : Reg D V) (G' : Finset V), Done S r d e Y Q Z (insert g s) T' G' := by
  classical
  have gS : S.Glued := hS.glued
  have hgY : g ∩ Y ⊆ Y := Finset.inter_subset_right
  have hgA : g ∩ Y ⊆ S.A := Finset.Subset.trans hgY tY.1
  have t1 : S.TSet (g ∩ Y) := TSet.of_res tY.1 (group_closed gS tY hg).1
  have t2 : g ∩ Y ≠ S.A := not_all tY hYA hgY
  have dj : ∀ g' ∈ s, Disjoint (g ∩ Y) (g' ∩ Y) := by
    intro g' hg'
    refine group_disj hg (hs g' hg') ?_
    intro k
    rw [k] at hgs
    exact hgs hg'
  have s0 : Same (g ∩ Y) S T := H.out (g ∩ Y) hgA dj
  have hd1 : d ∈ g ∩ Y → e ∈ S.tri d := fun k => hd (hgY k)
  obtain ⟨e₁, w1, w2, w3⟩ := want t1 e hd1
  have a1 : ∀ a ∈ S.anc Z g, S.Nm (g ∩ Y) (g ∩ Q) (g ∩ Z) a :=
    fun a ha => Or.inr (Or.inr (mem_anc.1 ha))
  have a2 : ∀ z ∈ g ∩ Z, S.org z ∈ S.anc Z g := fun z hz => mem_anc.2 ⟨z, hz, rfl⟩
  have can : S.Can r d (g ∩ Y) (g ∩ Q) (g ∩ Z) := can_all hS ih t1 t2 (group_hang hg)
  obtain ⟨T', G', k⟩ := can T (S.anc Z g) e₁ H.reach s0 a1 a2 w2 w3
  -- the triangles of the other groups are not changed
  have old : ∀ g' ∈ s, Same (g' ∩ Y) T T' := by
    intro g' hg'
    refine k.out.mono fun x hx => Finset.mem_sdiff.2 ⟨tY.1 (Finset.mem_inter.1 hx).2, ?_⟩
    exact fun i => Finset.disjoint_left.1 (dj g' hg') i hx
  have c1 : (G ∪ G').card ≤ G.card + G'.card := Finset.card_union_le G G'
  have c2 : 18 * G'.card ≤ S.gv (g ∩ Y) (g ∩ Q) + 6 + 12 * (S.anc Z g).card := k.card
  have c3 : G'.card ≤ (S.gv (g ∩ Y) (g ∩ Q) + 12 * (S.anc Z g).card + 6) / 18 := by omega
  have c4 : G.card ≤ ∑ g ∈ s, (S.gv (g ∩ Y) (g ∩ Q) + 12 * (S.anc Z g).card + 6) / 18 := H.card
  refine ⟨T', G ∪ G',
    { reach := H.reach.trans k.reach
      out := ?_
      card := ?_
      tset := ?_
      anc := ?_
      fed := ?_
      hit := ?_
      wsh := ?_
      frz := ?_ }⟩
  · intro B hB hBd
    have i1 : Same B S T := H.out B hB fun g' hg' => hBd g' (Finset.mem_insert_of_mem hg')
    have i2 : Disjoint B (g ∩ Y) := hBd g (Finset.mem_insert_self g s)
    have i3 : B ⊆ S.A \ (g ∩ Y) :=
      fun x hx => Finset.mem_sdiff.2 ⟨hB hx, Finset.disjoint_left.1 i2 hx⟩
    exact i1.trans (k.out.mono i3)
  · have c5 : ∑ g' ∈ insert g s, (S.gv (g' ∩ Y) (g' ∩ Q) + 12 * (S.anc Z g').card + 6) / 18 =
        (S.gv (g ∩ Y) (g ∩ Q) + 12 * (S.anc Z g).card + 6) / 18 +
          ∑ g' ∈ s, (S.gv (g' ∩ Y) (g' ∩ Q) + 12 * (S.anc Z g').card + 6) / 18 :=
      Finset.sum_insert hgs
    omega
  · intro g' hg'
    rcases Finset.mem_insert.1 hg' with i | i
    · rw [i]
      exact k.tset
    · exact (old g' i).tset (H.tset g' i) k.reach.A
  · intro g' hg'
    rcases Finset.mem_insert.1 hg' with i | i
    · rw [i]
      exact Finset.Subset.trans k.anc Finset.subset_union_right
    · exact Finset.Subset.trans (H.anc g' i) Finset.subset_union_left
  · intro g' hg'
    rcases Finset.mem_insert.1 hg' with i | i
    · rw [i]
      exact fun x hx => Fed.mono Finset.subset_union_right (k.fed x hx)
    · intro x hx
      have j1 : (T'.res (g' ∩ Y)).Fed G x := Fed.congr (old g' i) (H.tset g' i) hx (H.fed g' i x hx)
      exact Fed.mono Finset.subset_union_left j1
  · intro g' hg'
    rcases Finset.mem_insert.1 hg' with i | i
    · rw [i]
      intro he
      have j1 : T'.Hit G' e₁ := k.hit ⟨e, he⟩
      rw [w1 he] at j1
      exact Hit.mono Finset.subset_union_right j1
    · intro he
      have j1 : T'.Hit G e := hit_same (old g' i) (H.tset g' i) he (H.hit g' i he)
      exact Hit.mono Finset.subset_union_left j1
  · intro g' hg'
    rcases Finset.mem_insert.1 hg' with i | i
    · rw [i]
      intro q hq
      rcases k.wsh q hq with j | j
      · exact Or.inl (Finset.mem_union_right G j)
      · exact Or.inr (Finset.mem_union_right G j)
    · intro q hq
      rcases H.wsh g' i q hq with j | j
      · exact Or.inl (Finset.mem_union_left G' j)
      · exact Or.inr (Finset.mem_union_left G' j)
  · intro g' hg'
    rcases Finset.mem_insert.1 hg' with i | i
    · rw [i]
      intro x hx hl
      have j0 : S.tri x ⊆ g ∩ Y := fun z hz => t1.tri_sub hx hz
      have j1 : Same (S.tri x) S T := s0.mono j0
      have j2 : Same (S.tri x) T T' := k.frz x hx hl
      exact j1.trans j2
    · intro x hx hl
      have t3 : S.TSet (g' ∩ Y) := TSet.of_res tY.1 (group_closed gS tY (hs g' i)).1
      have j0 : S.tri x ⊆ g' ∩ Y := fun z hz => t3.tri_sub hx hz
      have j1 : Same (S.tri x) S T := H.frz g' i x hx hl
      have j2 : Same (S.tri x) T T' := (old g' i).mono j0
      exact j1.trans j2

theorem done_all (hS : S.OK) (ih : S.Ind r) (tY : S.TSet Y) (hYA : Y ≠ S.A)
    (hd : d ∈ Y → e ∈ S.tri d) (s : Finset (Finset D)) :
    (∀ g ∈ s, g ∈ S.groups Y Q Z) →
      ∃ (T : Reg D V) (G : Finset V), Done S r d e Y Q Z s T G := by
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨S, ∅, done_empty⟩
  | insert g s hgs IH =>
    intro hs
    have h1 : ∀ g' ∈ s, g' ∈ S.groups Y Q Z := fun g' hg' => hs g' (Finset.mem_insert_of_mem hg')
    have h2 : g ∈ S.groups Y Q Z := hs g (Finset.mem_insert_self g s)
    obtain ⟨T, G, H⟩ := IH h1
    exact done_insert hS ih tY hYA hd h1 h2 hgs H

end Srv

/-- **All groups, one after the other**, for every complex for which Theorem 2.8 holds
for all complexes with fewer triangles. In the region `T` that is reached, every triangle of `Y` is
hit or supported in the part `Y`, and so in `T` (`Fed.lift`); if it has at most one link inside `Y`,
it is hit. Last clause: the leaves of the part `Y` are not changed -/
theorem serve_all_of (hS : S.OK) (ih : S.Ind r) (tY : S.TSet Y) (hYA : Y ≠ S.A)
    (hd : d ∈ Y → e ∈ S.tri d) :
    ∃ T : Reg D V, Reach r d S T ∧ Same (S.A \ Y) S T ∧ T.TSet Y ∧ ∃ G : Finset V,
      G.card ≤ ∑ g ∈ S.groups Y Q Z,
        (S.gv (g ∩ Y) (g ∩ Q) + 12 * (S.anc Z g).card + 6) / 18 ∧
      (∀ x ∈ Y, (T.res Y).Fed G x) ∧ (e ∈ Y → T.Hit G e) ∧
      (∀ q ∈ Q, S.org q ∈ G ∨ S.dst q ∈ G) ∧ (∀ z ∈ Z, S.org z ∈ G) ∧
      ∀ x ∈ Y, (S.res Y).Leaf x → Same (S.tri x) S T := by
  obtain ⟨T, G, H⟩ :=
    Srv.done_all (Q := Q) (Z := Z) hS ih tY hYA hd (S.groups Y Q Z) fun _ hg => hg
  -- every item lies in its group
  have m1 : ∀ x ∈ Y ∪ Q ∪ Z, S.grp Y Q Z x ∈ S.groups Y Q Z := fun x hx => grp_mem_groups hx
  have m2 : ∀ x ∈ Y, x ∈ S.grp Y Q Z x ∩ Y :=
    fun x hx => Finset.mem_inter.2 ⟨mem_grp_self (Srv.sub_Y hx), hx⟩
  have m3 : ∀ x ∈ Q, x ∈ S.grp Y Q Z x ∩ Q :=
    fun x hx => Finset.mem_inter.2 ⟨mem_grp_self (Srv.sub_Q hx), hx⟩
  have m4 : ∀ x ∈ Z, x ∈ S.grp Y Q Z x ∩ Z :=
    fun x hx => Finset.mem_inter.2 ⟨mem_grp_self (Srv.sub_Z hx), hx⟩
  have gT : T.Glued := (H.reach.ok hS).glued
  have n1 : Y ⊆ T.A := by
    rw [H.reach.A]
    exact tY.1
  have n2 : ∀ x ∈ Y, T.nx x ∈ Y := by
    intro x hx
    have k1 : T.TSet (S.grp Y Q Z x ∩ Y) := H.tset _ (m1 x (Srv.sub_Y hx))
    have k2 : T.nx x ∈ S.grp Y Q Z x ∩ Y := k1.2 x (m2 x hx)
    exact (Finset.mem_inter.1 k2).2
  have tT : T.TSet Y := ⟨n1, n2⟩
  have gY : (T.res Y).Glued := gT.res tT
  have f1 : Same (S.A \ Y) S T := by
    refine H.out (S.A \ Y) Finset.sdiff_subset fun g _ => ?_
    refine Finset.disjoint_left.2 fun x h1 h2 => ?_
    exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_inter.1 h2).2
  have f2 : ∀ x ∈ Y, (T.res Y).Fed G x := by
    intro x hx
    have k1 : (T.res (S.grp Y Q Z x ∩ Y)).Fed G x :=
      H.fed _ (m1 x (Srv.sub_Y hx)) x (m2 x hx)
    have k2 : ((T.res Y).res (S.grp Y Q Z x ∩ Y)).Fed G x := k1
    have k0 : S.grp Y Q Z x ∩ Y ⊆ Y := Finset.inter_subset_right
    have k3 : S.grp Y Q Z x ∩ Y ⊆ (T.res Y).A := k0
    exact Fed.lift gY k3 (m2 x hx) k2
  have f3 : e ∈ Y → T.Hit G e := fun he => H.hit _ (m1 e (Srv.sub_Y he)) (m2 e he)
  have f4 : ∀ q ∈ Q, S.org q ∈ G ∨ S.dst q ∈ G :=
    fun q hq => H.wsh _ (m1 q (Srv.sub_Q hq)) q (m3 q hq)
  have f5 : ∀ z ∈ Z, S.org z ∈ G := by
    intro z hz
    have k1 : S.org z ∈ S.anc Z (S.grp Y Q Z z) := mem_anc.2 ⟨z, m4 z hz, rfl⟩
    exact H.anc _ (m1 z (Srv.sub_Z hz)) k1
  have f6 : ∀ x ∈ Y, (S.res Y).Leaf x → Same (S.tri x) S T := by
    intro x hx hl
    have k0 : S.grp Y Q Z x ∩ Y ⊆ Y := Finset.inter_subset_right
    have k3 : S.grp Y Q Z x ∩ Y ⊆ (S.res Y).A := k0
    have k1 : ((S.res Y).res (S.grp Y Q Z x ∩ Y)).Leaf x := Leaf.res k3 (m2 x hx) hl
    have k2 : (S.res (S.grp Y Q Z x ∩ Y)).Leaf x := k1
    exact H.frz _ (m1 x (Srv.sub_Y hx)) x (m2 x hx) k2
  exact ⟨T, H.reach, f1, tT, G, H.card, f2, f3, f4, f5, f6⟩

/-- **Lemma 4.6 for all groups at `K`, one after the other.** The triangles `K` are
taken out and are not changed. `Q` and `Z` are the walls and single vertices that `G` has to
satisfy. The triangle of `e` is hit if it lies in the rest; if the root `d` lies in the rest, it
must be the triangle of `d`. Last clause: the leaves of the rest are not changed -/
theorem Min.serve_all {k : ℕ} (M : Min r S d k) (tK : S.TSet K) (hK : K.Nonempty)
    (Q Z : Finset D) (hd : d ∈ S.A \ K → e ∈ S.tri d) :
    ∃ T : Reg D V, Reach r d S T ∧ Same K S T ∧ T.TSet (S.A \ K) ∧ ∃ G : Finset V,
      G.card ≤ ∑ g ∈ S.groups (S.A \ K) Q Z,
        (S.gv (g ∩ (S.A \ K)) (g ∩ Q) + 12 * (S.anc Z g).card + 6) / 18 ∧
      (∀ x ∈ S.A \ K, (T.res (S.A \ K)).Fed G x) ∧ (e ∈ S.A \ K → T.Hit G e) ∧
      (∀ q ∈ Q, S.org q ∈ G ∨ S.dst q ∈ G) ∧ (∀ z ∈ Z, S.org z ∈ G) ∧
      ∀ x ∈ S.A \ K, (S.res (S.A \ K)).Leaf x → Same (S.tri x) S T := by
  have gS : S.Glued := M.ok.glued
  have tY : S.TSet (S.A \ K) := TSet.compl gS tK
  have hYA : S.A \ K ≠ S.A := by
    intro h
    obtain ⟨x, hx⟩ := hK
    have h1 : x ∈ S.A := tK.1 hx
    rw [← h] at h1
    exact (Finset.mem_sdiff.1 h1).2 hx
  obtain ⟨T, h1, h2, h3, G, h4⟩ :=
    serve_all_of (Q := Q) (Z := Z) M.ok (M.ih r) tY hYA hd
  have h5 : K ⊆ S.A \ (S.A \ K) :=
    fun x hx => Finset.mem_sdiff.2 ⟨tK.1 hx, fun i => (Finset.mem_sdiff.1 i).2 hx⟩
  exact ⟨T, h1, h2.mono h5, h3, G, h4⟩

end Main

end Reg
end VertexGuards
