/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Mirror
public import LeanPool.VertexGuards.Corners.Core.Row
public import LeanPool.VertexGuards.Corners.Core.Small

/-! # The fan and the mirror image of a smallest counterexample

This file applies `Row.lean` (fans) and `Mirror.lean` to a smallest counterexample
`M : Min r S d k`. `Min.neat` says that it satisfies the hypotheses of `Row.lean`. It has no demands
at vertices (`Min.no_am`), so `Min.mir` needs no hypothesis, and these demands do not occur in
`Min.row_value`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d x : D} {k : ℕ}
  {ln : V → ℕ} {o : ℕ} {z : V} {m : ℕ} {ρ : ℕ → D}

/-- a smallest counterexample satisfies the hypotheses of `Row.lean` -/
theorem Min.neat (M : Min r S d k) (hP : S.Piece ln o) : S.Neat ln o where
  piece := hP
  ex := M.exact
  no_leaf := fun y => M.no_leaf y
  two_lines := fun _ hx => M.two_lines hP hx
  no_double := fun _ _ hx hy h1 h2 => M.no_double hx hy h1 h2

theorem Min.exists_neat (M : Min r S d k) : ∃ ln o, S.Neat ln o := by
  obtain ⟨ln, o, hP⟩ := M.ok
  exact ⟨ln, o, M.neat hP⟩

/-- every vertex has a fan -/
theorem Min.exists_row (M : Min r S d k) (hx : x ∈ S.A) : ∃ m ρ, S.Row (S.org x) m ρ := by
  obtain ⟨ln, o, hP⟩ := M.ok
  exact hP.exists_row M.exact hx

/-- two links that are reflex at `z` follow one another in the fan of `z`
(equation (2.2)) -/
theorem Min.row_marks (M : Min r S d k) (R : S.Row z m ρ) {i j : ℕ} (hij : i < j) (hj : j < m)
    (hi : S.Mk (ρ i)) (hj' : S.Mk (ρ j)) : j = i + 1 := by
  obtain ⟨ln, o, hP⟩ := M.ok
  exact R.marks hP hij hj hi hj'

/-- no link opposite `z` leads to a triangle of the fan of `z` (Lemma 4.5(c)) -/
theorem Min.row_opp (M : Min r S d k) (R : S.Row z m ρ) {i j : ℕ} (hi : i < m) (hj : j < m)
    (hl : S.Link (S.nx (ρ i))) : S.lk (S.nx (ρ i)) ≠ S.nx (ρ j) := by
  obtain ⟨ln, o, N⟩ := M.exists_neat
  exact R.opp N hi hj hl

/-- the triangle behind a link opposite `z` lies outside the fan -/
theorem Min.lk_opp_not_mem (M : Min r S d k) (hx : x ∈ S.outs z) (hl : S.Link (S.nx x)) :
    S.lk (S.nx x) ∉ S.kite z := by
  obtain ⟨ln, o, N⟩ := M.exists_neat
  exact N.lk_opp_not_mem hx hl

/-- the fan has three darts for each of its `m` triangles -/
theorem Min.kite_card (M : Min r S d k) (R : S.Row z m ρ) : (S.kite z).card = 3 * m := by
  obtain ⟨ln, o, N⟩ := M.exists_neat
  exact R.kite_card N

/-- **The weight without the fan of `z`**, as in the proof of Lemma 5.1: `v0 z` is the
number of plain triangles with apex `z`, the next two terms count the loaded walls that end at `z`,
and `w0 z` is the number of loaded walls opposite `z` -/
theorem Min.row_value (M : Min r S d k) (R : S.Row z m ρ) :
    (S.res (S.A \ S.kite z)).val6 + 12 * S.w0 z +
      6 * (S.v0 z + S.dm (ρ 0) + S.dm (S.pv (ρ (m - 1))) + 1) ≤ 18 * k + 6 := by
  obtain ⟨ln, o, N⟩ := M.exists_neat
  have h1 : (S.res (S.A \ S.kite z)).val6 + 12 * S.w0 z + 12 * S.amo z +
      6 * (S.v0 z + S.dm (ρ 0) + S.dm (S.pv (ρ (m - 1))) + 1) + 12 * S.amz z ≤ S.val6 := R.value N
  have h2 : S.val6 = 18 * k + 6 := M.val
  omega

/-- **The mirror image of a smallest counterexample is a smallest counterexample**, for the mirrored
rule. The field `ih` stays the same, because it speaks about all rules -/
theorem Min.mir (M : Min r S d k) : Min r.mir S.mir d k := by
  have ha : ∀ y ∈ S.A, S.am y = 0 := M.no_am
  obtain ⟨ln, o, h⟩ := M.ok
  have hg : S.Glued := h.toGlued
  have c1 : S.mir.OK := ⟨ln, o, h.mir ha⟩
  have c2 : S.mir.Exact := Exact.mir M.exact h
  have c3 : S.mir.val6 = 18 * k + 6 := (val6_mir hg).trans M.val
  have c4 : ¬ ∃ T : Reg D V, Reach r.mir d S.mir T ∧
      ∃ G : Finset V, G.card ≤ k ∧ T.Good G d := by
    intro q
    obtain ⟨T, R, G, hG, hT⟩ := q
    obtain ⟨R', hT'⟩ := good_of_mir h ha M.hd R hT
    exact M.bad ⟨T.mir, R', G, hG, hT'⟩
  exact ⟨c1, c2, M.hd, c3, c4, M.ih⟩

end Reg
end VertexGuards
