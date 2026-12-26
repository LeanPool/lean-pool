/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.SideIn

/-! # Facts about one fragment

Lemma 6.1(a), (b) and Lemma 6.3(b): the fragment and the rest are
connected, its links end at different vertices, no loaded wall ends at the center, and everything
that counts at a regular vertex lies in the fragment. -/

@[expose] public section

noncomputable section

namespace VertexGuards

/-- the last place before `i` where `P` holds -/
theorem exists_last_before {P : ℕ → Prop} {l i : ℕ} (hl : P l) (hli : l < i) :
    ¬ P i → ∃ a, l ≤ a ∧ a < i ∧ P a ∧ ∀ b, a < b → b ≤ i → ¬ P b := by
  induction i with
  | zero => omega
  | succ i ih =>
    intro hi
    by_cases h : P i
    · exact ⟨i, by omega, by omega, h, fun b h1 h2 => by
        rwa [show b = i + 1 by omega]⟩
    · have h0 : l < i := by
        rcases Nat.lt_or_ge l i with h1 | h1
        · exact h1
        · exact (h (by rwa [show i = l by omega])).elim
      obtain ⟨a, h1, h2, h3, h4⟩ := ih h0 h
      refine ⟨a, h1, by omega, h3, fun b h5 h6 => ?_⟩
      rcases Nat.lt_or_ge i b with h7 | h7
      · rwa [show b = i + 1 by omega]
      · exact h4 b h5 h7

namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d c : D} {k : ℕ} {x y q : D}
  {z u : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t K X : Finset D} {i j l : ℕ} {G : Finset V}
  {κ : Gate D}

section
variable (M : Min r S d k) (H : S.Side d X x y κ)
include H

theorem Side.x_mem : x ∈ X ∧ S.Link x ∧ S.lk x ∉ X :=
  Reg.mem_exits.1 (H.ex ▸ mem_insert_self _ _)

theorem Side.y_mem : y ∈ X ∧ S.Link y ∧ S.lk y ∉ X :=
  Reg.mem_exits.1 (H.ex ▸ mem_insert_of_mem (mem_singleton_self _))

theorem Side.exit_cases (h1 : q ∈ X) (h2 : S.Link q) (h3 : S.lk q ∉ X) : q = x ∨ q = y := by
  have h4 : q ∈ S.exits X := Reg.mem_exits.2 ⟨h1, h2, h3⟩
  rwa [H.ex, mem_insert, mem_singleton] at h4

theorem Side.card_exits : (S.exits X).card = 2 := by rw [H.ex, card_pair H.ne]

include M

theorem Side.connX : (S.res X).Conn :=
  M.conn_of_exits H.ts ⟨x, H.x_mem.1⟩ (by rw [H.card_exits]; omega)

theorem Side.connR : (S.res (S.A \ X)).Conn :=
  M.conn_of_exits (TSet.compl M.glued H.ts) ⟨d, mem_sdiff.2 ⟨M.hd, H.nd⟩⟩
    (by rw [M.glued.exits_compl H.ts, H.card_exits]; omega)

/-- the apex of the plain triangle behind `x` is `p` -/
theorem Side.apex : S.org (S.pv (S.pv (S.lk x))) = S.org x := by
  have h := M.glued
  rw [h.pv_pv H.x_mem.2.1.2.1]
  exact h.dst_lk H.x_mem.2.1

theorem Side.v0_pos : 1 ≤ S.v0 (S.org x) := by
  have h := M.glued
  have hA := H.gx.1.1.1
  rw [← H.apex M]
  refine Reg.v0_pos (h.pvA hA) ?_
  rw [h.nx_pv hA]
  exact H.gx.1

theorem Side.bare : S.Bare (S.org x) := M.bare (H.v0_pos M)

/-- the ends of the two links other than `p` are different -/
theorem Side.ends : S.dst x ≠ S.org y := by
  have h := M.glued
  intro e
  have h1 : S.lk x = y := by
    refine M.no_double (H.x_mem.2.1.symm h) H.y_mem.2.1 ?_ ?_
    · rw [h.org_lk H.x_mem.2.1, e]
    · rw [h.dst_lk H.x_mem.2.1, H.at_p]
  exact H.x_mem.2.2 (h1 ▸ H.y_mem.1)

/-- A triangle outside `X` in the fan of a regular vertex `u` is neither loaded nor plain with apex
`u`: its side opposite `u` is a link, and its walls at `u` carry no demand. -/
theorem Side.row_out (hu : S.Regular X x y κ u) (R : S.Row u m ρ) (hi : i < m) (ho : ρ i ∉ X) :
    S.Link (S.nx (ρ i)) ∧ (S.Wall (ρ i) → S.dm (ρ i) = 0) ∧
      (S.Wall (S.pv (ρ i)) → S.dm (S.pv (ρ i)) = 0) := by
  have h := M.glued
  obtain ⟨⟨q, hq, hqu⟩, hup, hua⟩ := hu
  obtain ⟨l, hl, rfl⟩ := R.index (H.ts.1 hq) hqu
  have hli : l ≠ i := fun e => ho (e ▸ hq)
  rcases Nat.lt_or_ge l i with hlt | hge
  · -- the fan leaves `X` over `x`
    obtain ⟨a, _, h2, h3, h4⟩ := exists_last_before (P := fun i => ρ i ∈ X) hq hlt ho
    obtain ⟨h5, h6⟩ := R.step a (by omega)
    have h6 : ρ (a + 1) = S.lk (S.pv (ρ a)) := h6
    have h7 : S.pv (ρ a) = x := by
      refine (H.exit_cases (H.ts.pv_mem h3) h5 (h6 ▸ h4 (a + 1) (by omega) (by
        omega))).resolve_right
        fun e => hup ?_
      rw [← H.at_p, ← e, h.dst_pv (R.memA (by omega)), R.org_eq (by omega)]
    rw [h7] at h6
    have h8 := H.gx
    rw [← h6] at h8
    have h9 := (R.wall_pv_iff (show a + 1 < m by omega)).1 h8.1.1
    obtain rfl : i = a + 1 := by omega
    have hA := R.memA hi
    refine ⟨?_, fun h1 => ?_, fun _ => h8.1.2⟩
    · have := h8.2.2
      rwa [h.pv_pv hA] at this
    · have := h8.2.1
      rw [h.nx_pv hA] at this
      exact (h1.2 this).elim
  · -- the fan comes into `X` over `y`
    have hlt : i < l := by omega
    obtain ⟨a, h1, h2, h3, h4⟩ : ∃ a, i ≤ a ∧ a < l ∧ ρ a ∉ X ∧ ρ (a + 1) ∈ X := by
      by_contra hc
      push Not at hc
      have : ∀ n, i + n ≤ l → ρ (i + n) ∉ X := by
        intro n
        induction n with
        | zero => exact fun _ => ho
        | succ n ih => exact fun h1 => hc (i + n) (by omega) (by omega) (ih (by omega))
      exact this (l - i) (by omega) (by rwa [show i + (l - i) = l by omega])
    have hA := R.memA (show a < m by omega)
    have h5 := R.lk_succ h (show a + 1 < m by omega)
    have h6 : ρ (a + 1) = y := by
      refine (H.exit_cases h4 (R.link_succ h (by omega)) ?_).resolve_left fun e => hup ?_
      · rw [h5]
        exact fun h7 => h3 (by have := H.ts.2 _ h7; rwa [h.nx_pv hA] at this)
      · rw [← e, R.org_eq (by omega)]
    rw [h6] at h5
    have h7 : ρ a = S.nx (S.lk y) := by rw [h5, h.nx_pv hA]
    have h8 := H.gy
    cases κ with
    | wall =>
      have h8 : S.WT (S.nx (S.lk y)) := h8
      rw [← h7] at h8
      have h9 := (R.wall_iff h (show a < m by omega)).1 h8.1.1
      obtain rfl : i = a := by omega
      exact ⟨h8.2.1, fun _ => h8.1.2, fun h1 => (h1.2 h8.2.2).elim⟩
    | jout c =>
      obtain ⟨f, _, hy⟩ : S.DFlag d c ∧ c ∉ X ∧ y = S.lk (S.pv (S.nb c)) := h8
      have hb := f.wt.nbA
      have l1 := f.jn _ (Reg.pv_mem_tri (S := S) (x := S.nb c))
      have h9 : ρ a = S.nb c := by rw [h7, hy, h.lk2 _ l1.1, h.nx_pv hb]
      rcases Nat.lt_or_ge i a with h10 | h10
      · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        have h11 := R.lk_succ h (show b + 1 < m by omega)
        rw [h9, f.wt.lk_nb h] at h11
        have h12 : ρ b = c := by
          rw [← h.nx_pv (R.memA (show b < m by omega)), ← h11, h.nx_pv f.wt.1.1.1]
        have h13 := (R.wall_iff h (show b < m by omega)).1 (h12 ▸ f.wt.1.1)
        obtain rfl : i = b := by omega
        rw [h12]
        exact ⟨f.wt.2.1, fun _ => f.wt.1.2, fun h1 => (h1.2 f.wt.2.2).elim⟩
      · obtain rfl : i = a := by omega
        rw [h9]
        exact ⟨f.jn _ Reg.nx_mem_tri, fun h1 => (h1.2 (f.jn _ Reg.mem_tri_self)).elim,
          fun h1 => (h1.2 l1).elim⟩
    | jin c => exact (hua rfl (by rw [← h6, R.org_eq (by omega)])).elim

/-- **A plain triangle whose apex is a regular vertex lies in `X`.** -/
theorem Side.posts_in (hu : S.Regular X x y κ u) (hq : S.Post q) (he : S.org (S.pv q) = u) :
    q ∈ X := by
  have h := M.glued
  have hqA := hq.1.1
  obtain ⟨m, ρ, R⟩ := M.exists_row (h.pvA hqA)
  rw [he] at R
  obtain ⟨i, hi, e⟩ := R.index (h.pvA hqA) he
  have e2 : S.nx (ρ i) = q := by rw [e, h.nx_pv hqA]
  by_contra hc
  refine hq.1.2 (e2 ▸ (H.row_out M hu R hi fun h1 => hc ?_).1)
  exact e2 ▸ H.ts.2 _ h1

/-- **A loaded wall that ends at a regular vertex lies in `X`.** -/
theorem Side.wish_in (hu : S.Regular X x y κ u) (hq : q ∈ S.A) (hd : 0 < S.dm q)
    (he : S.org q = u ∨ S.dst q = u) : q ∈ X := by
  have h := M.glued
  have hw : S.Wall q := ⟨hq, h.dmW q hq hd⟩
  have e0 : ∃ q' ∈ S.A, S.org q' = u := by
    rcases he with he | he
    · exact ⟨q, hq, he⟩
    · exact ⟨S.nx q, h.nxA q hq, he⟩
  obtain ⟨q', hq', rfl⟩ := e0
  obtain ⟨m, ρ, R⟩ := M.exists_row hq'
  by_contra hc
  rcases he with he | he
  · obtain ⟨i, hi, e⟩ := R.index hq he
    have := (H.row_out M hu R hi (e ▸ hc)).2.1 (e ▸ hw)
    rw [e] at this
    omega
  · obtain ⟨i, hi, e⟩ := R.index (h.nxA q hq) he
    have e2 : S.pv (ρ i) = q := by rw [e, h.pv_nx hq]
    have := (H.row_out M hu R hi fun h1 => hc (e2 ▸ H.ts.pv_mem h1)).2.2 (e2 ▸ hw)
    rw [e2] at this
    omega

end
end Reg
end VertexGuards
