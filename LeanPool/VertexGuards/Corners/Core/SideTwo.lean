/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.SideFlip
public import LeanPool.VertexGuards.Corners.Core.SideWords

/-! # The two components beside `J`

The first steps in the proof of Lemma 6.7. Let `X` have exactly two links to the rest.
Suppose that all plain triangles with apex `u` lie in `X`, or that one of the two links leads to
such a triangle. Take two components at `u` that have links to `X`. Then one of them lies in `X`
(`Windows.two`). This is used for `X` and for its mirror image, and before and after a flip. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d c : D} {k : ℕ} {x y q e : D}
  {z u : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t K L X : Finset D} {i j l : ℕ} {G : Finset V}
  {κ : Gate D}

/-- a component is connected -/
theorem Cut.conn_lobe (M : Min r S d k) (C : S.Cut z m ρ I t) (hx : x ∈ S.wind ρ I t) :
    (S.res (S.lobe ρ I t x)).Conn :=
  (M.glued.res (C.tset_wind M)).cmp_conn (S := S.res (S.wind ρ I t)) hx

omit [DecidableEq D] in
/-- a connected set that has a link to `X` and does not lie in `X`: a link of `X` leads to a
triangle of the set outside `X` -/
theorem Conn.over (hL : S.TSet L) (hX : S.TSet X) (hc : (S.res L).Conn) (he : e ∈ X)
    (hel : S.lk e ∈ L) (hn : ¬ L ⊆ X) : S.Link e →
      ∃ s ∈ X, S.Link s ∧ S.lk s ∈ L ∧ S.lk s ∉ X := by
  classical
  intro hl
  by_contra hno
  push Not at hno
  have h1 : (S.res L).Closed (L ∩ X) := by
    refine ⟨TSet.res (hL.inter hX) inter_subset_left, fun w hw hlw => ?_⟩
    obtain ⟨_, h2, h3⟩ := (link_res hL.1).1 hlw
    exact mem_inter.2 ⟨h3, hno w (mem_inter.1 hw).2 h2 h3⟩
  have h2 : L ∩ X = L := hc.2 _ h1 ⟨S.lk e, mem_inter.2 ⟨hel, hno e he hl hel⟩⟩
  exact hn (inter_eq_left.1 h2)

/-- **Of two components with links to `X`, one lies in `X`.** -/
theorem Windows.two (M : Min r S d k) (C : S.Cut z m ρ I t) (W : S.Windows m ρ I t)
    (hX : S.TSet X) (nd : d ∉ X) (ex : S.exits X = {x, y}) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
    (ei : ∃ e ∈ X, S.Link e ∧ S.lk e ∈ S.lobe ρ I t (ρ (i + 1)))
    (ej : ∃ e ∈ X, S.Link e ∧ S.lk e ∈ S.lobe ρ I t (ρ (j + 1)))
    (hc : (∀ q ∈ S.A, q ∉ X → q ∈ S.wind ρ I t) ∨ S.lk x ∉ S.wind ρ I t) :
    S.lobe ρ I t (ρ (i + 1)) ⊆ X ∨ S.lobe ρ I t (ρ (j + 1)) ⊆ X := by
  by_contra hn
  push Not at hn
  have wi := C.rho_wind M (W.nb i hi).2.1 (W.nb i hi).2.2.1
  have wj := C.rho_wind M (W.nb j hj).2.1 (W.nb j hj).2.2.1
  rcases hc with hc | hc
  · have cR : (S.res (S.A \ X)).Conn :=
      M.conn_of_exits (TSet.compl M.glued hX) ⟨d, mem_sdiff.2 ⟨M.hd, nd⟩⟩
        (by
          have h2 : ({x, y} : Finset D).card ≤ 2 := card_le_two
          rw [M.glued.exits_compl hX, ex]
          omega)
    obtain ⟨o, ho, h1⟩ := W.in_one M C (TSet.compl M.glued hX) cR
      (fun q hq => hc q (mem_sdiff.1 hq).1 (mem_sdiff.1 hq).2) (mem_sdiff.2 ⟨M.hd, nd⟩)
    have key : ∀ i ∈ I, ¬ S.lobe ρ I t (ρ (i + 1)) ⊆ X → i = o := by
      intro i hi h2
      obtain ⟨q, hq, hqX⟩ := not_subset.1 h2
      exact W.eq_of_mem M C hi ho hq (h1 (mem_sdiff.2 ⟨(C.tset_lobe M).1 hq, hqX⟩))
    exact hij ((key i hi hn.1).trans (key j hj hn.2).symm)
  · have key : ∀ i ∈ I, ¬ S.lobe ρ I t (ρ (i + 1)) ⊆ X →
        (∃ e ∈ X, S.Link e ∧ S.lk e ∈ S.lobe ρ I t (ρ (i + 1))) →
        S.lk y ∈ S.lobe ρ I t (ρ (i + 1)) := by
      intro i hi h2 ⟨e, h3, h4, h5⟩
      obtain ⟨s, h6, h7, h8, h9⟩ := Conn.over (C.tset_lobe M) hX
        (C.conn_lobe M (C.rho_wind M (W.nb i hi).2.1 (W.nb i hi).2.2.1)) h3 h5 h2 h4
      have h10 : s ∈ S.exits X := Reg.mem_exits.2 ⟨h6, h7, h9⟩
      rw [ex, mem_insert, mem_singleton] at h10
      rcases h10 with rfl | rfl
      · exact (hc (Reg.Cut.lobe_sub h8)).elim
      · exact h8
    exact hij (W.eq_of_mem M C hi hj (key i hi hn.1 ei) (key j hj hn.2 ej))

/-- a plain triangle with apex `z` lies in no component, if all these triangles are taken out -/
theorem Windows.behind_not (M : Min r S d k) (C : S.Cut z m ρ I t) (W : S.Windows m ρ I t)
    (hI : S.pst m ρ ⊆ I) (hq : q ∈ S.tri e) (hp : S.Post q) (ha : S.org (S.pv q) = z) :
    e ∉ S.wind ρ I t := by
  intro h1
  obtain ⟨i, _, h2⟩ := W.all e h1
  exact Windows.quiet M C hI ((C.tset_lobe M).tri_sub h2 hq) hp ha

/-- every fragment with fewer triangles than `X` is trivial; this is the field `least` of `MinSide`
-/
def Least (r : Rule V) (S : Reg D V) (d : D) (X : Finset D) : Prop :=
  ∀ (T : Reg D V) (X' : Finset D) (x' y' : D) (κ' : Gate D),
    Reach r d S T ∨ Reach r.mir d S.mir T → T.Side d X' x' y' κ' → X'.card < X.card → X'.card = 3

/-- all plain triangles with apex `u` lie in `X`, or the link `x` leads to one of them -/
def Seen (S : Reg D V) (X : Finset D) (x : D) (u : V) : Prop :=
  (∀ q, S.Post q → S.org (S.pv q) = u → q ∈ X) ∨
    ∃ q ∈ S.tri (S.lk x), S.Post q ∧ S.org (S.pv q) = u

/-- **Lemma 6.7 for a reflex pair in `X`** whose target is the apex of a plain triangle:
case (β) holds, and the triangle behind `p a` lies in `X`. Here `X` need not be given as a fragment;
it must not be the set `Z` of this pair. -/
theorem DFlag.inside (M : Min r S d k) (f : S.DFlag d c) (hX : S.TSet X) (nd : d ∉ X)
    (ex : S.exits X = {x, y}) (hl : Least r S d X) (hc : c ∈ X) (hJ : S.nb c ∈ X)
    (hv : 1 ≤ S.v0 (S.target c)) (hs : S.Seen X x (S.target c))
    (hne : ∀ x' y', ¬ S.mir.Side d X x' y' (.jin c)) :
    S.FrontBeside c ∧ S.lk (S.pv (S.nb c)) ∈ X := by
  have h := M.glued
  have hbA := f.wt.nbA
  obtain ⟨m, ρ, R⟩ := M.exists_row (h.pvA hbA)
  have R : S.Row (S.target c) m ρ := R
  obtain ⟨j, hj, hjJ⟩ := f.wt.place M R
  have C := f.cut M R hj hjJ
  have W := f.windows M R hj hjJ
  have hjI : j ∈ insert j (S.pst m ρ) := mem_insert_self _ _
  have hjp := f.not_pst (m := m) M hjJ
  obtain ⟨i, hij⟩ := exists_prv hjI
  obtain ⟨l, hjl⟩ := exists_nxt hjI
  obtain ⟨a, ha⟩ : (S.pst m ρ).Nonempty := card_pos.1 (by rw [← R.v0_eq]; omega)
  have haj : a ≠ j := fun e => hjp (e ▸ ha)
  have haI : a ∈ insert j (S.pst m ρ) := mem_insert_of_mem ha
  have n1 : i ≠ j := by
    rintro rfl
    rcases hij.2.2 with h1 | h1
    · omega
    · have := h1.1 a haI
      have := h1.2 a haI
      omega
  have n2 : l ≠ j := by
    rintro rfl
    rcases hjl.2.2 with h1 | h1
    · omega
    · have := h1.1 a haI
      have := h1.2 a haI
      omega
  have tJ : S.tri (S.nb c) ⊆ X := hX.tri_sub hJ
  have tt : S.tri c ⊆ X := hX.tri_sub hc
  have l1 : S.Link (S.pv (S.nb c)) := f.jn _ Reg.pv_mem_tri
  have l2 : S.Link (S.nx (S.nb c)) := f.jn _ Reg.nx_mem_tri
  have hnj := W.nb j hjI
  -- the two neighbors of `J`
  have eA : S.lk (S.pv (S.nb c)) ∈ S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (i + 1)) := by
    rw [f.lk_pa M R hj hjJ]
    exact (Reg.mem_exits.1 (W.gates M C hij).2.1).1
  have eZ : S.lk (S.nx (S.nb c)) ∈ S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1)) := by
    rw [f.lk_pz M R hj hjJ]
    exact Reg.Cut.lobe_self (C.rho_wind M hnj.2.1 hnj.2.2.1)
  have hcase : (∀ q ∈ S.A, q ∉ X → q ∈ S.wind ρ (insert j (S.pst m ρ)) (S.tri c)) ∨
      S.lk x ∉ S.wind ρ (insert j (S.pst m ρ)) (S.tri c) := by
    rcases hs with hs | ⟨q, h1, h2, h3⟩
    · refine Or.inl fun q hq hqX => Reg.mem_wind.2 ⟨hq, fun i hi h1 => hqX ?_, fun h1 => hqX (tt
        h1)⟩
      rcases mem_insert.1 hi with rfl | hi
      · exact tJ (f.tri_place M hjJ ▸ h1)
      · obtain ⟨h2, h3⟩ := mem_pst.1 hi
        have h4 := hs _ h3 (by rw [h.pv_nx (R.memA h2), R.org_eq h2])
        have h5 := hX.pv_mem h4
        rw [h.pv_nx (R.memA h2)] at h5
        exact hX.tri_sub h5 h1
    · exact Or.inr (W.behind_not M C (subset_insert _ _) h1 h2 h3)
  have two := W.two M C hX nd ex hij.1 hjI n1 ⟨_, tJ Reg.pv_mem_tri, l1, eA⟩
    ⟨_, tJ Reg.nx_mem_tri, l2, eZ⟩ hcase
  -- `Z` can't lie in `X`
  have nZ : ¬ S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1)) ⊆ X := by
    intro hZ
    have H1 := Side.of_flag_in M f R hj hjJ hjl n2 fun h1 => nd (hZ h1)
    have h2 : S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1)) ∪
        (S.tri (S.nb c) ∪ S.tri c) ⊆ X := union_subset hZ (union_subset tJ tt)
    have h3 : (S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1)) ∪
        (S.tri (S.nb c) ∪ S.tri c)).card ≠ 3 := by
      intro h4
      have := (H1.cap M.mir h4).2.2.2.2.2
      simp at this
    rcases (card_le_card h2).lt_or_eq with h4 | h4
    · exact h3 (hl _ _ _ _ _ (Or.inr .refl) H1 h4)
    · have h5 := eq_of_subset_of_card_le h2 h4.ge
      rw [h5] at H1
      exact hne _ _ H1
  have hA := two.resolve_right nZ
  have H2 := Side.of_flag_out M f R hj hjJ hij n1 fun h1 => nd (hA h1)
  have h3 := hl _ _ _ _ _ (Or.inl .refl) H2 (card_lt_card ⟨hA, fun h1 =>
    f.J_out M hjJ Reg.mem_tri_self (h1 hJ)⟩)
  obtain ⟨_, g2, _, g4, _⟩ := H2.cap M h3
  have hxA := H2.x_mem.2.1.1
  refine ⟨⟨?_, ?_⟩, hA H2.y_mem.1⟩
  · rw [g2, h.pv_pv hxA]
    omega
  · rw [g2, h.nx_pv hxA]
    exact H2.gx

end Reg
end VertexGuards
