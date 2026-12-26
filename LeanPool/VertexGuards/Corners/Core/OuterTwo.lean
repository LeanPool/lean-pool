/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Net

/-! # Two convex vertices of an outer fragment

Lemma 8.2. All angles are in units of 180 degrees. `p = S.org x` is the center of the outer
fragment `X`, `b = (S.res X).tot p` is the sum of the angles of `X` at its two copies of `p`, and
`w = S.tot p` is the angle of `S` there, so `b ≤ w < 2`. Let `C` be the boundary curve of `S` that
contains
`p`.

1. Both walls at `p` lie in `X` (`Side.outer_walls`). So the fan of every other vertex of `C` lies
in `X`
  (`Side.line_rest`), because the two links to the rest of `S` join `p` to other curves; and its
  angle in `X`
  is that in `S` (`Side.tot_line`).
2. `X` is a complex. Its boundary curves are those of `S`, but the ones that the rest touches have
become one,
  which contains `C` (`Piece.rest_compl`).
3. `Side.two_sum` gives a set `F` of vertices of `X` other than `p`. For the sum `s` of `1 -
angle` over `F`,
  we have `1 < s`, and if `s < 2`, then `b < 1`:
* if `p` is not on the outer curve of `X`, then `F` is this curve, and `s ≥ 2`;
* if `p` is on the outer curve of `X` and `C` is the outer curve of `S`, then `F` is `C` without
`p`, and
  `s ≥ 2 - (1 - w) = 1 + w`;
* if `p` is on the outer curve of `X` and `C` is a hole curve of `S`, then `F` is the outer curve
of `X`
  without `C`, and `s ≥ 2 - (2 - b) - (-2 - (1 - w)) = 3 + b - w > 1 + b`.
4. Every term of the sum is less than 1, so at least two of them are positive; if there are only
two, then
  `s < 2` (`two_of_sum`). -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c x y z : D} {k : ℕ}
  {X : Finset D} {v : V} {κ : Gate D} {A : Finset V} {ln : V → ℕ} {o m : ℕ}

/-- if numbers `1 - g v`, each less than 1, have a sum of more than 1, at least two of them are
positive; if
there are only two, the sum is less than 2 -/
theorem two_of_sum {F : Finset V} {g : V → ℝ} (hg : ∀ v ∈ F, 0 < g v)
    (hs : 1 < ∑ v ∈ F, (1 - g v)) :
    ∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ g a < 1 ∧ g b < 1 ∧
      ((∀ v ∈ F, g v < 1 → v = a ∨ v = b) → ∑ v ∈ F, (1 - g v) < 2) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Finset V, ∀ v, v ∈ P ↔ v ∈ F ∧ g v < 1 :=
    ⟨F.filter fun v => g v < 1, fun v => Finset.mem_filter⟩
  have hPF : P ⊆ F := fun v hv => ((hP v).1 hv).1
  have h1 : ∑ v ∈ F, (1 - g v) ≤ ∑ v ∈ P, (1 - g v) := by
    have e1 : ∑ v ∈ F \ P, (1 - g v) + ∑ v ∈ P, (1 - g v) = ∑ v ∈ F, (1 - g v) :=
      Finset.sum_sdiff hPF
    have e2 : ∑ v ∈ F \ P, (1 - g v) ≤ 0 := by
      refine Finset.sum_nonpos fun v hv => ?_
      obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 hv
      have h7 : 1 ≤ g v := not_lt.1 fun h8 => h6 ((hP v).2 ⟨h5, h8⟩)
      linarith
    linarith
  have h2 : 1 < P.card := by
    by_contra hc
    have h3 : P.card ≤ 1 := by omega
    have h4 : ∑ v ∈ P, (1 - g v) ≤ ∑ v ∈ P, (1 : ℝ) := by
      refine Finset.sum_le_sum fun v hv => ?_
      have h5 : 0 < g v := hg v (hPF hv)
      linarith
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h4
    have h5 : (P.card : ℝ) ≤ 1 := by exact_mod_cast h3
    linarith
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
  refine ⟨a, hPF ha, b, hPF hb, hab, ((hP a).1 ha).2, ((hP b).1 hb).2, fun hall => ?_⟩
  have h3 : P = {a, b} := by
    ext v
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hv
      obtain ⟨h4, h5⟩ := (hP v).1 hv
      exact hall v h4 h5
    · rintro (e | e)
      · rw [e]
        exact ha
      · rw [e]
        exact hb
  rw [h3, Finset.sum_pair hab] at h1
  have h4 : 0 < g a := hg a (hPF ha)
  have h5 : 0 < g b := hg b (hPF hb)
  linarith

/-- exactly one wall starts at each vertex of a smallest counterexample -/
theorem Min.cop_all (M : Min r S d k) (hz : z ∈ S.A) : S.cop (S.org z) = 1 := by
  classical
  obtain ⟨ln, o, hP⟩ := M.ok
  obtain ⟨w, hw, hwz⟩ := hP.name_has_wall hz
  unfold cop
  refine Finset.card_eq_one.2 ⟨w, ?_⟩
  ext q
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    exact M.exact q w (mem_W.1 h1) hw (h2.trans hwz.symm)
  · intro e
    rw [e]
    exact ⟨mem_W.2 hw, hwz⟩

/-- If `X` and the rest of `S` are connected, then `X` is a complex, and the boundary curves of
`S` that the
rest touches go into one curve of `X`; see Lemma 2.4 -/
theorem Piece.rest_compl (h : S.Piece ln o) (hX : S.TSet X) (hXc : (S.res X).Conn)
    (hRc : (S.res (S.A \ X)).Conn) (hm : m ∈ (S.res (S.A \ X)).labels ln) :
    (S.res X).Piece (melt ((S.res (S.A \ X)).labels ln) m ∘ ln)
      (melt ((S.res (S.A \ X)).labels ln) m o) := by
  have e : S.A \ (S.A \ X) = X := Finset.sdiff_sdiff_eq_self hX.1
  have hc : (S.res (S.A \ (S.A \ X))).Conn := by
    rw [e]
    exact hXc
  have h1 := h.part_compl (X := S.A \ X) (m := m) (hX.compl h.toGlued) hRc hc hm
  rw [e] at h1
  exact h1

/-- both walls at the center of an outer fragment lie in the fragment -/
theorem Side.outer_walls (M : Min r S d k) (H : S.Side d X x y κ) (ho : ¬ S.Inn X (S.org x))
    (q : D) (hq : S.Wall q) (he : S.org q = S.org x ∨ S.dst q = S.org x) : q ∈ X := by
  classical
  have hg : S.Glued := M.glued
  have h0 : ∃ q0 ∈ X, S.Wall q0 ∧ S.org q0 = S.org x := by
    by_contra hc
    exact ho ((H.inn_iff M).2 fun q hq hw e => hc ⟨q, hq, hw, e⟩)
  obtain ⟨q0, hq0, hw0, e0⟩ := h0
  have h1 : ∃ q1 ∈ X, S.Wall q1 ∧ S.dst q1 = S.org x := by
    by_contra hc
    obtain ⟨g, g1, g0⟩ := exists_ind_int (S.org x)
    have s : ∑ p ∈ S.W ∩ X, (g (S.dst p) - g (S.org p)) +
        ∑ p ∈ S.exits X, (g (S.dst p) - g (S.org p)) = 0 := wall_sum_part hg H.ts g
    have x1 : g (S.dst x) = 0 := g0 _ (M.ends_ne H.x_mem.2.1.1).symm
    have y1 : g (S.org y) = 0 := by
      refine g0 _ fun e => M.ends_ne H.y_mem.2.1.1 ?_
      rw [H.at_p]
      exact e
    have s1 : ∑ p ∈ S.exits X, (g (S.dst p) - g (S.org p)) = 0 := by
      rw [H.ex, Finset.sum_pair H.ne, H.at_p, x1, y1, g1]
      omega
    have s2 : ∑ p ∈ S.W ∩ X, (g (S.dst p) - g (S.org p)) + ∑ p ∈ S.W ∩ X, g (S.org p) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨k1, k2⟩ := Finset.mem_inter.1 hp
      have k3 : g (S.dst p) = 0 := g0 _ fun e => hc ⟨p, k2, mem_W.1 k1, e⟩
      omega
    have gn : ∀ a, 0 ≤ g a := by
      intro a
      by_cases e : a = S.org x
      · rw [e, g1]
        omega
      · rw [g0 a e]
    have s3 : g (S.org q0) ≤ ∑ p ∈ S.W ∩ X, g (S.org p) :=
      Finset.single_le_sum (f := fun p => g (S.org p)) (fun p _ => gn (S.org p))
        (Finset.mem_inter.2 ⟨mem_W.2 hw0, hq0⟩)
    rw [e0, g1] at s3
    omega
  obtain ⟨q1, hq1, hw1, e1⟩ := h1
  rcases he with e | e
  · have h2 : q = q0 := M.exact q q0 hq hw0 (e.trans e0.symm)
    rw [h2]
    exact hq0
  · have h2 : q = q1 := M.exact_dst hq hw1 (e.trans e1.symm)
    rw [h2]
    exact hq1

/-- **The fan of every other vertex on the boundary curve of `p` lies in `X`**: going along this
curve from
`p`, one stays in `X` until one comes back to `p` -/
theorem Side.line_rest (M : Min r S d k) (H : S.Side d X x y κ) (ho : ¬ S.Inn X (S.org x))
    (hP : S.Piece ln o) (hz : z ∈ S.A) (hl : ln (S.org z) = ln (S.org x))
    (hp : S.org z ≠ S.org x) : z ∈ X := by
  have hg : S.Glued := M.glued
  obtain ⟨hxX, hxl, hxo⟩ := H.x_mem
  obtain ⟨hyX, hyl, hyo⟩ := H.y_mem
  by_contra hzX
  -- a link between `X` and the rest that starts on this curve starts at `p`
  have cross : ∀ q, S.Link q → ¬ (S.lk q ∈ X ↔ q ∈ X) → ln (S.org q) = ln (S.org x) →
      S.org q = S.org x := by
    intro q hq hn he
    by_cases hqX : q ∈ X
    · have h1 : S.lk q ∉ X := fun h2 => hn ⟨fun _ => hqX, fun _ => h2⟩
      rcases H.exit_cases hqX hq h1 with e | e
      · rw [e]
      · rw [e] at he
        have h2 : ln (S.org y) ≠ ln (S.dst y) := M.two_lines hP hyl
        rw [H.at_p] at h2
        exact absurd he h2
    · have h1 : S.lk q ∈ X := by
        by_contra h2
        exact hn ⟨fun h3 => absurd h3 h2, fun h3 => absurd h3 hqX⟩
      have h2 : S.Link (S.lk q) := hq.symm hg
      have h3 : S.lk (S.lk q) = q := hg.lk2 q hq.1
      have h4 : S.lk (S.lk q) ∉ X := by
        rw [h3]
        exact hqX
      have h5 : S.org q = S.dst (S.lk q) := (hg.dst_lk hq).symm
      rcases H.exit_cases h1 h2 h4 with e | e
      · rw [e] at h5
        rw [h5] at he
        exact absurd he.symm (M.two_lines hP hxl)
      · rw [e, H.at_p] at h5
        exact h5
  have hwall := H.outer_walls M ho
  have hlab : S.Lab fun q => q ∉ X ∧ ln (S.org q) = ln (S.org x) ∧ S.org q ≠ S.org x := by
    constructor
    · intro q hq
      have e1 : S.org (S.nx (S.lk q)) = S.org q := hg.org_back hq
      have e2 : S.nx (S.lk q) ∈ X ↔ S.lk q ∈ X := by
        constructor
        · intro h1
          have h2 : S.pv (S.nx (S.lk q)) ∈ X := H.ts.pv_mem h1
          rw [hg.pv_nx hq.2.1] at h2
          exact h2
        · exact H.ts.2 _
      change (S.nx (S.lk q) ∉ X ∧ ln (S.org (S.nx (S.lk q))) = ln (S.org x) ∧
          S.org (S.nx (S.lk q)) ≠ S.org x) =
        (q ∉ X ∧ ln (S.org q) = ln (S.org x) ∧ S.org q ≠ S.org x)
      rw [e1, e2]
      refine propext ⟨fun h1 => ⟨fun h2 => ?_, h1.2⟩, fun h1 => ⟨fun h2 => ?_, h1.2⟩⟩
      · exact h1.2.2 (cross q hq (fun h3 => h1.1 (h3.2 h2)) h1.2.1)
      · exact h1.2.2 (cross q hq (fun h3 => h1.1 (h3.1 h2)) h1.2.1)
    · intro q hq
      have e1 : ln (S.dst q) = ln (S.org q) := hP.wall q hq
      have e2 : S.nx q ∈ X ↔ q ∈ X := by
        constructor
        · intro h1
          have h2 : S.pv (S.nx q) ∈ X := H.ts.pv_mem h1
          rw [hg.pv_nx hq.1] at h2
          exact h2
        · exact H.ts.2 _
      change (S.nx q ∉ X ∧ ln (S.dst q) = ln (S.org x) ∧ S.dst q ≠ S.org x) =
        (q ∉ X ∧ ln (S.org q) = ln (S.org x) ∧ S.org q ≠ S.org x)
      rw [e1, e2]
      exact propext ⟨fun h1 => ⟨h1.1, h1.2.1, fun h2 => h1.1 (hwall q hq (Or.inl h2))⟩,
        fun h1 => ⟨h1.1, h1.2.1, fun h2 => h1.1 (hwall q hq (Or.inr h2))⟩⟩
  have h1 : (z ∉ X ∧ ln (S.org z) = ln (S.org x) ∧ S.org z ≠ S.org x) =
      (x ∉ X ∧ ln (S.org x) = ln (S.org x) ∧ S.org x ≠ S.org x) :=
    Lab.finest (f := fun q => ln (S.org q)) hg hP.conn hP.flat hP.lab hlab z hz x hxl.1 hl
  exact (h1.mp ⟨hzX, hl, hp⟩).1 hxX

/-- so the other vertices on the boundary curve of `p` have the same angle in `X` as in `S` -/
theorem Side.tot_line (M : Min r S d k) (H : S.Side d X x y κ) (ho : ¬ S.Inn X (S.org x))
    (hP : S.Piece ln o) (hv : ln v = ln (S.org x)) (hp : v ≠ S.org x) :
    (S.res X).tot v = S.tot v := by
  classical
  have e1 : (S.res X).tot v = ∑ z ∈ X with S.org z = v, S.ang z := (S.res X).tot_eq v
  have e2 : S.tot v = ∑ z ∈ S.A with S.org z = v, S.ang z := S.tot_eq v
  rw [e1, e2]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext z
  rw [Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨H.ts.1 h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨H.line_rest M ho hP h1 ?_ ?_, h2⟩
    · rw [h2]
      exact hv
    · rw [h2]
      exact hp

/-- **Lemma 8.2 as a statement about a sum.** There are vertices of `X` other than `p` whose
numbers `1 - angle` have a sum of more than 1; if this sum is less than 2, the angles of `X` at
the two copies
of `p` have a sum of less than 180 degrees -/
theorem Side.two_sum (M : Min r S d k) (H : S.Side d X x y κ) (ho : ¬ S.Inn X (S.org x)) :
    ∃ F : Finset V, (∀ v ∈ F, v ∈ S.nms X ∧ v ≠ S.org x) ∧
      1 < ∑ v ∈ F, (1 - (S.res X).tot v) ∧
      (∑ v ∈ F, (1 - (S.res X).tot v) < 2 → (S.res X).tot (S.org x) < 1) := by
  classical
  obtain ⟨ln, o, hP⟩ := M.ok
  have hg : S.Glued := M.glued
  obtain ⟨hxX, hxl, hxo⟩ := H.x_mem
  -- the boundary curves of `X`: those that the rest touches go into the curve of `p`
  have hC : ln (S.org x) ∈ (S.res (S.A \ X)).labels ln := by
    refine mem_touch.2 ⟨S.nx (S.lk x), ?_, congrArg ln (hg.org_back hxl)⟩
    exact (H.ts.compl hg).2 _ (Finset.mem_sdiff.2 ⟨hxl.2.1, hxo⟩)
  obtain ⟨l, i, hX, hlC⟩ : ∃ (l : V → ℕ) (i : ℕ), (S.res X).Piece l i ∧
      ∀ v, ln v = ln (S.org x) → l v = ln (S.org x) := by
    refine ⟨_, _, hP.rest_compl H.ts (H.connX M) (H.connR M) hC, fun v hv => ?_⟩
    change melt ((S.res (S.A \ X)).labels ln) (ln (S.org x)) (ln v) = ln (S.org x)
    rw [hv]
    exact melt_of_mem hC
  have hlp : l (S.org x) = ln (S.org x) := hlC _ rfl
  obtain ⟨N, hN⟩ : ∃ N : Finset V, N = (S.res X).names l i := ⟨_, rfl⟩
  have hsum : 2 ≤ ∑ v ∈ N, (((S.res X).cop v : ℝ) - (S.res X).tot v) := by
    rw [hN]
    exact hX.outer_convex
  have hnm : ∀ v ∈ N, (∃ q ∈ X, S.org q = v) ∧ l v = i := by
    intro v hv
    rw [hN] at hv
    obtain ⟨q, h1, h2, h3⟩ := mem_names.1 hv
    refine ⟨⟨q, h1, h3⟩, ?_⟩
    rw [← h3]
    exact h2
  have hcop : ∀ v ∈ N, v ≠ S.org x → ((S.res X).cop v : ℝ) = 1 := by
    intro v hv hne
    have h1 : (S.res X).cop v = 1 := H.cop_one M (hnm v hv).1 hne
    rw [h1, Nat.cast_one]
  have hb : 0 < (S.res X).tot (S.org x) := hX.tot_pos hxX
  by_cases hio : ln (S.org x) = i
  swap
  · -- `p` is not on the outer curve of `X`: `F` is this curve
    have hne : ∀ v ∈ N, v ≠ S.org x := by
      intro v hv e
      have h1 : l v = i := (hnm v hv).2
      rw [e, hlp] at h1
      exact hio h1
    have h1 : ∑ v ∈ N, (((S.res X).cop v : ℝ) - (S.res X).tot v) =
        ∑ v ∈ N, (1 - (S.res X).tot v) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hcop v hv (hne v hv)]
    rw [h1] at hsum
    refine ⟨N, fun v hv => ⟨mem_nms.2 (hnm v hv).1, hne v hv⟩, ?_, fun h2 => ?_⟩
    · linarith
    · linarith
  · -- `p` is on the outer curve of `X`; it has two copies there
    have hpN : S.org x ∈ N := by
      rw [hN]
      exact mem_names.2 ⟨x, hxX, hlp.trans hio, rfl⟩
    have hcp : ((S.res X).cop (S.org x) : ℝ) = 2 := by
      have h1 : (S.res X).cop (S.org x) = 2 := by
        rw [H.cop_p M]
        unfold copies
        exact ite_eq_right ho
      rw [h1]
      norm_num
    have s1 : (((S.res X).cop (S.org x) : ℝ) - (S.res X).tot (S.org x)) +
        ∑ v ∈ N.erase (S.org x), (((S.res X).cop v : ℝ) - (S.res X).tot v) =
        ∑ v ∈ N, (((S.res X).cop v : ℝ) - (S.res X).tot v) :=
      Finset.add_sum_erase N (fun v => ((S.res X).cop v : ℝ) - (S.res X).tot v) hpN
    have s2 : ∑ v ∈ N.erase (S.org x), (((S.res X).cop v : ℝ) - (S.res X).tot v) =
        ∑ v ∈ N.erase (S.org x), (1 - (S.res X).tot v) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hcop v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)]
    have s3 : (S.res X).tot (S.org x) ≤ ∑ v ∈ N.erase (S.org x), (1 - (S.res X).tot v) := by
      rw [hcp, s2] at s1
      linarith
    -- the boundary curve of `p` in `S`, without `p`
    obtain ⟨K, hK⟩ : ∃ K : Finset V, K = (S.names ln (ln (S.org x))).erase (S.org x) := ⟨_, rfl⟩
    have hKm : ∀ v ∈ K, v ≠ S.org x ∧ ln v = ln (S.org x) ∧ ∃ q ∈ X, S.org q = v := by
      intro v hv
      rw [hK] at hv
      have h1 : v ≠ S.org x := Finset.ne_of_mem_erase hv
      obtain ⟨q, h2, h3, h4⟩ := mem_names.1 (Finset.mem_of_mem_erase hv)
      have h5 : S.org q ≠ S.org x := by
        rw [h4]
        exact h1
      refine ⟨h1, ?_, q, H.line_rest M ho hP h2 h3 h5, h4⟩
      rw [← h4]
      exact h3
    have hKN : K ⊆ N.erase (S.org x) := by
      intro v hv
      obtain ⟨h1, h2, q, h3, h4⟩ := hKm v hv
      refine Finset.mem_erase.2 ⟨h1, ?_⟩
      rw [hN]
      refine mem_names.2 ⟨q, h3, ?_, h4⟩
      have h5 : l v = i := (hlC v h2).trans hio
      rw [← h4] at h5
      exact h5
    have t1 : S.exc ln (ln (S.org x)) =
        ∑ v ∈ S.names ln (ln (S.org x)), (S.tot v - (S.cop v : ℝ)) := exc_names S ln _
    have t2 : (S.tot (S.org x) - (S.cop (S.org x) : ℝ)) + ∑ v ∈ K, (S.tot v - (S.cop v : ℝ)) =
        ∑ v ∈ S.names ln (ln (S.org x)), (S.tot v - (S.cop v : ℝ)) := by
      rw [hK]
      exact Finset.add_sum_erase _ (fun v => S.tot v - (S.cop v : ℝ))
        (mem_names.2 ⟨x, hxl.1, rfl, rfl⟩)
    have t3 : ∑ v ∈ K, (S.tot v - (S.cop v : ℝ)) + ∑ v ∈ K, (1 - (S.res X).tot v) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun v hv => ?_
      obtain ⟨h1, h2, q, h3, h4⟩ := hKm v hv
      have h5 : S.cop v = 1 := by
        rw [← h4]
        exact M.cop_all (H.ts.1 h3)
      rw [H.tot_line M ho hP h2 h1, h5, Nat.cast_one]
      ring
    have t4 : (S.cop (S.org x) : ℝ) = 1 := by
      rw [M.cop_all hxl.1, Nat.cast_one]
    have hle : (S.res X).tot (S.org x) ≤ S.tot (S.org x) := hP.res_tot_le H.ts.1 _
    have hlt : S.tot (S.org x) < 2 := hP.lt2 _
    rw [t4] at t2
    by_cases hCo : ln (S.org x) = o
    · -- it is the outer curve of `S`: `F = K`
      have u1 : S.exc ln (ln (S.org x)) ≤ -2 := by
        rw [hCo]
        exact hP.outer_exc
      refine ⟨K, fun v hv => ⟨mem_nms.2 (hKm v hv).2.2, (hKm v hv).1⟩, ?_, fun h2 => ?_⟩
      · linarith
      · linarith
    · -- it is a hole curve of `S`: `F` is the rest of the outer curve of `X`
      have u1 : 2 ≤ S.exc ln (ln (S.org x)) :=
        hP.hole _ (mem_labels.2 ⟨x, hxl.1, rfl⟩) hCo
      have u2 : ∑ v ∈ N.erase (S.org x) \ K, (1 - (S.res X).tot v) +
          ∑ v ∈ K, (1 - (S.res X).tot v) = ∑ v ∈ N.erase (S.org x), (1 - (S.res X).tot v) :=
        Finset.sum_sdiff hKN
      refine ⟨N.erase (S.org x) \ K, fun v hv => ?_, ?_, fun h2 => ?_⟩
      · have h1 : v ∈ N.erase (S.org x) := (Finset.mem_sdiff.1 hv).1
        exact ⟨mem_nms.2 (hnm v (Finset.mem_of_mem_erase h1)).1, Finset.ne_of_mem_erase h1⟩
      · linarith
      · linarith

/-- **Lemma 8.2.** An outer fragment has two convex vertices other than `p`; if it has only
two, the angles at the two copies of `p` have a sum of less than 180 degrees -/
theorem MinSide.two_convex (M : Min r S d k) (h : MinSide r S d X x y κ)
    (ho : ¬ S.Inn X (S.org x)) :
    ∃ a ∈ S.nms X, ∃ b ∈ S.nms X, a ≠ b ∧ a ≠ S.org x ∧ b ≠ S.org x ∧ (S.res X).tot a < 1 ∧
      (S.res X).tot b < 1 ∧
      ((∀ v ∈ S.nms X, v ≠ S.org x → (S.res X).tot v < 1 → v = a ∨ v = b) →
        (S.res X).tot (S.org x) < 1) := by
  have H : S.Side d X x y κ := h.side
  obtain ⟨F, hF, h1, h2⟩ := H.two_sum M ho
  obtain ⟨l, i, hX⟩ := M.ok.part H.ts (H.connX M)
  have hpos : ∀ v ∈ F, 0 < (S.res X).tot v := by
    intro v hv
    obtain ⟨q, hq, e⟩ := mem_nms.1 (hF v hv).1
    have h3 : 0 < (S.res X).tot (S.org q) := hX.tot_pos hq
    rw [e] at h3
    exact h3
  obtain ⟨a, ha, b, hb, hab, la, lb, h3⟩ := two_of_sum hpos h1
  exact ⟨a, (hF a ha).1, b, (hF b hb).1, hab, (hF a ha).2, (hF b hb).2, la, lb, fun hall =>
    h2 (h3 fun v hv hlt => hall v (hF v hv).1 (hF v hv).2 hlt)⟩

end Reg
end VertexGuards
