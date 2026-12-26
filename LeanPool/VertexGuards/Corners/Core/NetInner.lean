/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.NetDefs

/-! # Charges: the center of an inner fragment

If the fragment `X` is inner, no wall of `X` ends at its center `p`, and no plain triangle of `X`
has the apex
`p`. So no plain triangle of `X` has the vertex `p` (`MinS.wt_apart`). The two links that lead out
of `X` end
at `p`, so none of them is a side of a plain triangle of `X`. This gives λ(X) = 0, which is
Lemma 7.6, and the charge 2 at `p`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c s s' x y : D} {k : ℕ}
  {X : Finset D} {p v w : V} {j : ℕ}

/-- no plain triangle of an inner fragment has the center as a vertex -/
theorem MinS.wt_apart (M : Min r S d k) (h : MinS r S d X p j) (hi : S.Inn X p) (hy : y ∈ X)
    (hw : S.HasWT y) : S.org y ≠ p ∧ S.dst y ≠ p := by
  have hg := M.glued
  have hX : S.TSet X := h.ts M
  obtain ⟨c, hc, w⟩ := hw
  have hcX : c ∈ X := hX.tri_sub hy hc
  have hyA : y ∈ S.A := hX.1 hy
  obtain ⟨n1, n2⟩ : S.org c ≠ p ∧ S.dst c ≠ p := hi c hcX w.1.1
  have n3 : S.org (S.pv c) ≠ p := h.quiet M hcX w.1
  rcases mem_tri.1 hc with e | e | e
  · rw [e] at n1 n2
    exact ⟨n1, n2⟩
  · -- `c` is the side after `y`: `y` leads from the apex to `org c`
    have e1 : S.pv c = y := by
      rw [e]
      exact hg.pv_nx hyA
    rw [e1] at n3
    rw [e] at n1
    exact ⟨n3, n1⟩
  · -- `c` is the side before `y`: `y` leads from `dst c` to the apex
    have e1 : S.nx c = y := by
      rw [e]
      exact hg.nx_pv hyA
    have n4 : S.org (S.nx c) ≠ p := n2
    rw [e1] at n4
    have e2 : S.pv c = S.nx y := by
      rw [e]
      exact hg.pv_pv hyA
    rw [e2] at n3
    exact ⟨n4, n3⟩

/-- so a link of a plain triangle of an inner fragment does not lead out of the fragment -/
theorem MinS.lk_mem (M : Min r S d k) (h : MinS r S d X p j) (hi : S.Inn X p) (hy : y ∈ X)
    (hw : S.HasWT y) (hl : S.Link y) : S.lk y ∈ X := by
  by_contra hn
  obtain ⟨n1, n2⟩ := h.wt_apart M hi hy hw
  have he : y ∈ S.exits X := mem_exits.2 ⟨hy, hl, hn⟩
  rcases h.exit_p M he with ⟨e, _⟩ | ⟨e, _⟩
  · exact n1 e
  · exact n2 e

/-- **Lemma 7.6**: if `X` is inner, then λ(X) = 0; and the center has charge 2 -/
theorem MinS.inner_net (M : Min r S d k) (h : MinS r S d X p j) (hi : S.Inn X p) :
    S.lam X = 0 ∧ S.net X p = 2 := by
  classical
  have hX : S.TSet X := h.ts M
  have a1 : S.lam X = 0 := by
    unfold lam
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro y hy ⟨h1, h2, h3⟩
    exact h3 (h.lk_mem M hi hy h1 h2)
  have a2 : S.U X p = 0 := by
    unfold U
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro y hy ⟨h1, _, h3⟩
    obtain ⟨n1, n2⟩ := h.wt_apart M hi hy h1
    rcases h3 with ⟨_, e⟩ | ⟨_, e⟩
    · exact n1 e
    · exact n2 e
  have a3 : S.E X p = 0 := by
    unfold E
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro q hq ⟨h1, h2⟩
    have h3 : S.dm q = 0 := h.bare M q (hX.1 hq) h2
    omega
  have a4 : S.Db X p = 0 := by
    have b1 : ∀ c ∈ X, S.Dou X c → S.apex c ≠ p := fun c hc f => h.quiet M hc f.1.1
    unfold Db
    rw [Nat.add_eq_zero_iff, Finset.card_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Finset.filter_eq_empty_iff]
    constructor
    · rintro c hc ⟨h1, h2, _⟩
      exact b1 c hc h1 h2
    · rintro c hc ⟨h1, h2, _⟩
      exact b1 c hc h1 h2
  have a5 : (S.res X).cop p = 1 := by
    rw [h.cop_p M]
    unfold copies
    exact ite_eq_left hi
  refine ⟨a1, ?_⟩
  unfold net
  rw [a2, a3, a4, a5]
  omega

/-- so both neighbors of a plain triangle of an inner fragment lie in the fragment -/
theorem MinS.inner_nb (M : Min r S d k) (h : MinS r S d X p j) (hi : S.Inn X p) (hc : c ∈ X)
    (hw : S.WT c) : S.nb c ∈ X ∧ S.ob c ∈ X := by
  have hg := M.glued
  have hX : S.TSet X := h.ts M
  have hcA : c ∈ S.A := hX.1 hc
  have w1 : S.HasWT (S.pv c) := by
    refine ⟨c, ?_, hw⟩
    rw [hg.tri_pv hcA]
    exact mem_tri_self
  have w2 : S.HasWT (S.nx c) := by
    refine ⟨c, ?_, hw⟩
    rw [hg.tri_nx hcA]
    exact mem_tri_self
  exact ⟨h.lk_mem M hi (hX.pv_mem hc) w1 hw.2.2, h.lk_mem M hi (hX.2 c hc) w2 hw.2.1⟩

end Reg
end VertexGuards
