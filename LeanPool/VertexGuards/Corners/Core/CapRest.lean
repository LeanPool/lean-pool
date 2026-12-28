/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.CapDefs

/-! # The angles of the rest at the ends of the two links

`Side.outs_rest` lists the darts outside `X` that start at a regular vertex of `X`; see
Lemma 6.3. `Side.rest_lt` says that the angles of the rest at `x'` and at `y'` are less than 180
degrees. This is a step in the proof of Lemma 10.1. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d x y q : D} {k : ℕ}
  {X : Finset D} {κ : Gate D} {u v : V}

/-- the darts outside `X` that start at a regular vertex of `X`: the dart behind `x`; for an M_j,
the wall of
the triangle behind `y`; for an A with the reflex pair given by `c`, the sides `c` of `t` and `nb
c` of `J` -/
theorem Side.outs_rest (H : S.Side d X x y κ) (M : Min r S d k) (hu : S.Regular X x y κ u)
    (hq : q ∈ S.A) (e : S.org q = u) (ho : q ∉ X) :
    q = S.lk x ∨ (κ = .wall ∧ q = S.nx (S.lk y)) ∨ ∃ c, κ = .jout c ∧ (q = c ∨ q = S.nb c) := by
  have h := M.glued
  obtain ⟨m, ρ, R⟩ := M.exists_row hq
  rw [e] at R
  obtain ⟨i, hi, rfl⟩ := R.index hq e
  clear hq e
  obtain ⟨⟨q, hq, hqu⟩, hup, hua⟩ := hu
  obtain ⟨l, hl, rfl⟩ := R.index (H.ts.1 hq) hqu
  have hli : l ≠ i := fun e => ho (e ▸ hq)
  rcases Nat.lt_or_ge l i with hlt | hge
  · obtain ⟨a, _, h2, h3, h4⟩ := exists_last_before (P := fun i => ρ i ∈ X) hq hlt ho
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
    exact Or.inl h6
  · have hlt : i < l := by omega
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
      exact Or.inr (Or.inl ⟨rfl, h7⟩)
    | jout c =>
      refine Or.inr (Or.inr ⟨c, rfl, ?_⟩)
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
        exact Or.inl h12
      · obtain rfl : i = a := by omega
        exact Or.inr h9
    | jin c => exact (hua rfl (by rw [← h6, R.org_eq (by omega)])).elim

/-- if `X` is an A, the darts `c` and `nb c` of the reflex pair start at the same vertex as `y` -/
theorem Side.org_c {c : D} (H : S.Side d X x y (.jout c)) (M : Min r S d k) :
    S.org c = S.org y ∧ S.org (S.nb c) = S.org y := by
  have h := M.glued
  obtain ⟨f, _, hy⟩ : S.DFlag d c ∧ c ∉ X ∧ y = S.lk (S.pv (S.nb c)) := H.gy
  have hb := f.wt.nbA
  have l1 := f.jn _ (Reg.pv_mem_tri (S := S) (x := S.nb c))
  have e1 : S.org y = S.org (S.nb c) := by rw [hy, h.org_lk l1, h.dst_pv hb]
  have e2 : S.org (S.nb c) = S.org c := by
    rw [show S.nb c = S.lk (S.pv c) from rfl, h.org_lk f.wt.2.2, h.dst_pv f.wt.1.1.1]
  exact ⟨(e1.trans e2).symm, e1.symm⟩

theorem Side.reg_x (H : S.Side d X x y κ) (M : Min r S d k) (hj : κ.jins = 0) :
    S.Regular X x y κ (S.dst x) :=
  ⟨⟨S.nx x, H.ts.2 _ H.x_mem.1, rfl⟩, (M.ends_ne (H.ts.1 H.x_mem.1)).symm, fun e => by omega⟩

theorem Side.reg_y (H : S.Side d X x y κ) (M : Min r S d k) (hj : κ.jins = 0) :
    S.Regular X x y κ (S.org y) :=
  ⟨⟨y, H.y_mem.1, rfl⟩, fun e => (H.three_names M).2.1 e.symm, fun e => by omega⟩

/-- outside `X`, only the dart `lk x` starts at `x' = S.dst x` -/
theorem Side.outs_x (H : S.Side d X x y κ) (M : Min r S d k) (hj : κ.jins = 0) (hq : q ∈ S.A)
    (ho : q ∉ X) (e : S.org q = S.dst x) : q = S.lk x := by
  have h := M.glued
  have n3 := H.ends M
  rcases H.outs_rest M (H.reg_x M hj) hq e ho with h1 | ⟨-, h1⟩ | ⟨c, rfl, h1⟩
  · exact h1
  · refine absurd ?_ n3
    rw [← e, h1]
    exact h.dst_lk H.y_mem.2.1
  · obtain ⟨e1, e2⟩ := H.org_c M
    rcases h1 with rfl | rfl
    · exact absurd (e.symm.trans e1) n3
    · exact absurd (e.symm.trans e2) n3

/-- outside `X`, only these darts start at `y' = S.org y` -/
theorem Side.outs_y (H : S.Side d X x y κ) (M : Min r S d k) (hj : κ.jins = 0) (hq : q ∈ S.A)
    (ho : q ∉ X) (e : S.org q = S.org y) :
    (κ = .wall ∧ q = S.nx (S.lk y)) ∨ ∃ c, κ = .jout c ∧ (q = c ∨ q = S.nb c) := by
  rcases H.outs_rest M (H.reg_y M hj) hq e ho with h1 | h1
  · refine absurd ?_ (H.ends M)
    rw [← e, h1, M.glued.org_lk H.x_mem.2.1]
  · exact h1

/-- **The rest has less than 180 degrees at `x'` and at `y'`.** There it has only one triangle, or
it has `t`
and `J`, whose angles at `z` are together at least 180 degrees -/
theorem Side.rest_lt (H : S.Side d X x y κ) (M : Min r S d k) (hj : κ.jins = 0) :
    (S.res (S.A \ X)).tot (S.dst x) < 1 ∧ (S.res (S.A \ X)).tot (S.org y) < 1 := by
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have pos := hP.pos
  have sub : ∀ (v : V) (E : Finset D), E ⊆ S.A →
      (∀ q ∈ S.A, q ∉ X → S.org q = v → q ∈ E) →
      (S.res (S.A \ X)).tot v ≤ ∑ q ∈ E, S.ang q := by
    intro v E hE hs
    rw [tot_outs]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q hq _ => (pos q (hE hq)).le
    obtain ⟨h1, h2⟩ := mem_outs.1 hq
    have h1 := Finset.mem_sdiff.1 h1
    exact hs q h1.1 h1.2 h2
  have one : ∀ q ∈ S.A, S.ang q < 1 := by
    intro q hq
    have h1 := hP.sum1 q hq
    have h2 := pos _ (h.nxA q hq)
    have h3 := pos _ (h.pvA hq)
    linarith
  constructor
  · have hA : S.lk x ∈ S.A := H.x_mem.2.1.2.1
    refine lt_of_le_of_lt (sub _ {S.lk x} (Finset.singleton_subset_iff.2 hA) ?_) ?_
    · intro q h1 h2 h3
      exact Finset.mem_singleton.2 (H.outs_x M hj h1 h2 h3)
    · rw [Finset.sum_singleton]
      exact one _ hA
  · cases κ with
    | wall =>
      have hA : S.nx (S.lk y) ∈ S.A := h.nxA _ H.y_mem.2.1.2.1
      refine lt_of_le_of_lt (sub _ {S.nx (S.lk y)} (Finset.singleton_subset_iff.2 hA) ?_) ?_
      · intro q h1 h2 h3
        rcases H.outs_y M hj h1 h2 h3 with ⟨-, h4⟩ | ⟨c, h4, -⟩
        · exact Finset.mem_singleton.2 h4
        · cases h4
      · rw [Finset.sum_singleton]
        exact one _ hA
    | jout c =>
      obtain ⟨f, -, -⟩ : S.DFlag d c ∧ c ∉ X ∧ y = S.lk (S.pv (S.nb c)) := H.gy
      have hc := f.wt.1.1.1
      have hb := f.wt.nbA
      have hcb : c ≠ S.nb c := by
        intro e
        exact f.wt.1.1.2 (e ▸ f.jn _ Reg.mem_tri_self)
      refine lt_of_le_of_lt (sub _ {c, S.nb c} ?_ ?_) ?_
      · intro q hq
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact hc
        · rw [Finset.mem_singleton.1 hq]
          exact hb
      · intro q h1 h2 h3
        rcases H.outs_y M hj h1 h2 h3 with ⟨h4, -⟩ | ⟨c', h4, h5⟩
        · cases h4
        · cases h4
          rcases h5 with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · rw [Finset.sum_pair hcb]
        have m1 : 1 ≤ S.ang (S.pv c) + S.ang (S.nx (S.nb c)) := f.m1.2
        have s1 := hP.sum1 c hc
        have s2 := hP.sum1 _ hb
        have p1 := pos _ (h.nxA c hc)
        have p2 := pos _ (h.pvA hb)
        linarith
    | jin c => simp at hj

end Reg
end VertexGuards
