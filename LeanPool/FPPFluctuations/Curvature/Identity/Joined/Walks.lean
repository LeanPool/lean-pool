/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Partition
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Splitting a layered walk at successive shells, with additive costs and offsets. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- A walk together with its endpoints. -/
structure JoinedWalkPiece where
  /-- Initial vertex of the walk piece. -/
  start : Vertex 1
  /-- Terminal vertex of the walk piece. -/
  finish : Vertex 1
  /-- Lattice walk between the stored endpoints. -/
  walk : (latticeGraph 1).Walk start finish

/-- The signed transverse increment of one piece. -/
def JoinedWalkPiece.offset (p : JoinedWalkPiece) (t : ℝ) : ℝ :=
  lineOffset t 0 (p.finish - p.start)

/-- Reduced cost of one piece. -/
noncomputable def JoinedWalkPiece.cost (p : JoinedWalkPiece) (μ : PtNorm 1) (t : ℝ)
    (ω : Config 1) : ℝ := reducedCost μ t (deriv (slopeCost μ) t) ω p.walk

theorem joined_offset_sub (t h : ℝ) (x y : Vertex 1) :
    lineOffset t 0 (y - x) = lineOffset t h y - lineOffset t h x := by
  simp only [lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub, sub_zero]
  ring

/-- A layered walk can be split just before the first dart in layer `j` or later. -/
private theorem joined_split_walk {L : ℕ} {a j b : ℤ} {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hp : IsLayeredWalk L a b p) :
    ∃ (z : Vertex 1) (q : (latticeGraph 1).Walk x z) (r : (latticeGraph 1).Walk z y),
      p = q.append r ∧ IsLayeredWalk L a j q ∧ IsLayeredWalk L j b r := by
  induction p with
  | nil => exact ⟨_, .nil, .nil, rfl, by simp [IsLayeredWalk], by simp [IsLayeredWalk]⟩
  | @cons u v w e p ih =>
    let d : (latticeGraph 1).Dart := ⟨(u, v), e⟩
    have hd : d ∈ (p.cons e).darts := List.mem_cons_self
    have hpair := hp.2
    rw [Walk.darts_cons, List.map_cons, List.pairwise_cons] at hpair
    by_cases hj : j ≤ layerOf L ⟨d.edge, d.edge_mem⟩
    · refine ⟨u, .nil, p.cons e, rfl, by simp [IsLayeredWalk], ⟨?_, hp.2⟩⟩
      intro f hf
      obtain ⟨hn, _, hi⟩ := hp.1 f hf
      rw [Walk.darts_cons, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact ⟨hn, hj, hi⟩
      · exact ⟨hn, hj.trans (hpair.1 _ (List.mem_map_of_mem hf)), hi⟩
    · have htail : IsLayeredWalk L a b p :=
        ⟨fun f hf => hp.1 f (List.mem_cons_of_mem _ hf), hpair.2⟩
      obtain ⟨z, q, r, hqr, hq, hr⟩ := ih htail
      refine ⟨z, q.cons e, r, congrArg (Walk.cons e) hqr, ⟨?_, ?_⟩, hr⟩
      · intro f hf
        rw [Walk.darts_cons, List.mem_cons] at hf
        rcases hf with rfl | hf
        · exact ⟨(hp.1 d hd).1, (hp.1 d hd).2.1, lt_of_not_ge hj⟩
        · exact hq.1 f hf
      · rw [Walk.darts_cons, List.map_cons, List.pairwise_cons]
        refine ⟨fun l hl => ?_, hq.2⟩
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hl
        have hmem : f ∈ p.darts := by
          rw [hqr, Walk.darts_append]
          exact List.mem_append_left _ hf
        exact hpair.1 _ (List.mem_map_of_mem hmem)

private theorem joined_dart_columns {L : ℕ} (hL : 1 ≤ L) {a b : ℤ}
    {x y : Vertex 1} {p : (latticeGraph 1).Walk x y} (hp : IsLayeredWalk L a b p)
    {d : (latticeGraph 1).Dart} (hd : d ∈ p.darts) {z : Vertex 1} (hz : z ∈ d.edge) :
    a * (L : ℤ) ≤ z.1 ∧ z.1 ≤ b * (L : ℤ) := by
  obtain ⟨hn, ha, hb⟩ := hp.1 d hd
  let l := layerOf L ⟨d.edge, d.edge_mem⟩
  have hh := ((inLayer_iff_mem_stripEdgeSet hL l ⟨d.edge, d.edge_mem⟩).mp ⟨hn, rfl⟩).1 z hz
  have hL0 : 0 ≤ (L : ℤ) := Int.natCast_nonneg L
  exact ⟨(mul_le_mul_of_nonneg_right ha hL0).trans hh.1,
    hh.2.trans (mul_le_mul_of_nonneg_right (show l + 1 ≤ b from hb) hL0)⟩

/-- Every vertex of a nonempty piece is between its layer boundaries. -/
theorem joined_walk_columns {L : ℕ} (hL : 1 ≤ L) {a b : ℤ}
    {x y : Vertex 1} (p : (latticeGraph 1).Walk x y) (hp : IsLayeredWalk L a b p)
    (hn : ¬ p.Nil) {z : Vertex 1} (hz : z ∈ p.support) :
    a * (L : ℤ) ≤ z.1 ∧ z.1 ≤ b * (L : ℤ) := by
  induction p with
  | nil => exact (hn Walk.Nil.nil).elim
  | @cons u v w e p ih =>
    let d : (latticeGraph 1).Dart := ⟨(u, v), e⟩
    have hd : d ∈ (p.cons e).darts := List.mem_cons_self
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact joined_dart_columns hL hp hd (Sym2.mem_mk_left _ _)
    · by_cases hnil : p.Nil
      · cases hnil
        simp only [Walk.support_nil, List.mem_singleton] at hz
        subst z
        exact joined_dart_columns hL hp hd (Sym2.mem_mk_right _ _)
      · have hpair := hp.2
        rw [Walk.darts_cons, List.map_cons, List.pairwise_cons] at hpair
        exact ih ⟨fun f hf => hp.1 f (List.mem_cons_of_mem _ hf), hpair.2⟩ hnil hz

private theorem joined_transition_column {L : ℕ} (hL : 1 ≤ L)
    {a j b : ℤ} (haj : a < j) (hjb : j ≤ b) {x z y : Vertex 1}
    (p : (latticeGraph 1).Walk x z) (q : (latticeGraph 1).Walk z y)
    (hp : IsLayeredWalk L a j p) (hq : IsLayeredWalk L j b q)
    (hx : x.1 = a * (L : ℤ)) (hy : y.1 = b * (L : ℤ)) :
    z.1 = j * (L : ℤ) := by
  have hLpos : (0 : ℤ) < L := by omega
  have haj' := mul_lt_mul_of_pos_right haj hLpos
  have hjb' := mul_le_mul_of_nonneg_right hjb hLpos.le
  by_cases hn : p.Nil
  · cases hn
    by_cases hn' : q.Nil
    · cases hn'
      omega
    · have hz := (joined_walk_columns hL q hq hn' q.start_mem_support).1
      omega
  · have hz := (joined_walk_columns hL p hp hn p.end_mem_support).2
    by_cases hn' : q.Nil
    · cases hn'
      omega
    · exact hz.antisymm (joined_walk_columns hL q hq hn' q.start_mem_support).1

private theorem joined_nil_of_empty_layers {L : ℕ} {a : ℤ} {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hp : IsLayeredWalk L a a p) : p.Nil := by
  cases p with
  | nil => exact Walk.Nil.nil
  | cons e p =>
    let d : (latticeGraph 1).Dart := ⟨(_, _), e⟩
    have h := (hp.1 d List.mem_cons_self).2
    exact (not_lt_of_ge h.1 h.2).elim

/-- A decomposition indexed by the clipped shells. If the original endpoints are on
the limiting cuts, each component also has endpoints on its two limiting cuts.
Every component endpoint is within the total transverse variation of the start. -/
theorem joined_walk_pieces {K L : ℕ} (hL : 1 ≤ L) (i₀ a b : ℤ)
    (hab : a ≤ b) (ha : -(2 : ℤ) ^ K ≤ a) (hb : b ≤ (2 : ℤ) ^ K)
    (μ : PtNorm 1) (t h : ℝ) (ω : Config 1)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (hπ : IsLayeredWalk L (i₀ + a) (i₀ + b) π) :
    ∃ p : (ℤ × ℤ) → JoinedWalkPiece,
      (∀ I ∈ joinedShellPieces K a b,
        IsLayeredWalk L (i₀ + max a I.1) (i₀ + min b I.2) (p I).walk) ∧
      (x.1 = (i₀ + a) * (L : ℤ) → y.1 = (i₀ + b) * (L : ℤ) →
        ∀ I ∈ joinedShellPieces K a b,
          (p I).start.1 = (i₀ + max a I.1) * (L : ℤ) ∧
            (p I).finish.1 = (i₀ + min b I.2) * (L : ℤ)) ∧
      (∑ I ∈ joinedShellPieces K a b, (p I).offset t) = lineOffset t 0 (y - x) ∧
      (∑ I ∈ joinedShellPieces K a b, (p I).cost μ t ω) =
        reducedCost μ t (deriv (slopeCost μ) t) ω π ∧
      (∀ I ∈ joinedShellPieces K a b,
        let T := ∑ J ∈ joinedShellPieces K a b, |(p J).offset t|
        |lineOffset t h (p I).start - lineOffset t h x| ≤ T ∧
          |lineOffset t h (p I).finish - lineOffset t h x| ≤ T) := by
  classical
  let n := (b - a).toNat
  have hN : (n : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
  clear_value n
  induction n using Nat.strong_induction_on generalizing a x y with
  | ind n ih =>
    by_cases hz : a = b
    · subst a
      cases joined_nil_of_empty_layers π hπ
      have hh : joinedShellPieces K b b = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        exact fun I hI => (not_lt_of_ge ((min_le_left ..).trans (le_max_left ..)))
          (joinedShellPieces_mem.mp hI).2
      refine ⟨fun _ => ⟨x, x, .nil⟩, ?_⟩
      rw [hh]
      simp only [Finset.notMem_empty, false_implies, implies_true, Finset.sum_empty, sub_self,
        and_true, true_and, reducedCost]
      simp [tangentLine, lineOffset, walkCost]
    have hab' : a < b := lt_of_le_of_ne hab hz
    obtain ⟨I, hI, hleft, hright⟩ := joined_shell_cover ha (hab'.trans_le hb)
    obtain ⟨hnot, hsplit, hnext⟩ := joinedShellPieces_eq_insert hab' hI hleft hright
    let j := min b I.2
    have haj : a < j := lt_min hab' hright
    have hjb : j ≤ b := min_le_left ..
    obtain ⟨z, π₁, π₂, hπeq, hπ₁, hπ₂⟩ :=
      joined_split_walk (j := i₀ + j) π hπ
    have hn' : (b - j).toNat < n := by omega
    obtain ⟨q, hq, hqcuts, hdisp, hcost, hvar⟩ :=
      ih _ hn' j hjb (ha.trans haj.le) π₂ hπ₂ (Int.toNat_of_nonneg (sub_nonneg.mpr hjb))
    let P : JoinedWalkPiece := ⟨x, z, π₁⟩
    let p : (ℤ × ℤ) → JoinedWalkPiece := fun J => if J = I then P else q J
    have hpI : p I = P := by simp only [p, ite_eq_left rfl]
    have hpq (J : ℤ × ℤ) (hJ : J ∈ joinedShellPieces K j b) : p J = q J := by
      have hnot' : I ∉ joinedShellPieces K j b := hnot
      have hne : J ≠ I := fun h => hnot' (h ▸ hJ)
      exact ite_eq_right hne
    have hS (f : JoinedWalkPiece → ℝ) :
        (∑ J ∈ joinedShellPieces K a b, f (p J)) =
          f P + ∑ J ∈ joinedShellPieces K j b, f (q J) := by
      rw [hsplit, Finset.sum_insert hnot, hpI]
      exact congrArg (f P + ·) (Finset.sum_congr rfl fun J hJ => congrArg f (hpq J hJ))
    have hpoint (hx : x.1 = (i₀ + a) * (L : ℤ)) (hy : y.1 = (i₀ + b) * (L : ℤ)) :
        z.1 = (i₀ + j) * (L : ℤ) :=
      joined_transition_column hL (add_lt_add_right haj i₀) (add_le_add_right hjb i₀) π₁ π₂ hπ₁ hπ₂
      hx hy
    refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
    · intro J hJ
      rw [hsplit, Finset.mem_insert] at hJ
      rcases hJ with rfl | hJ
      · rw [hpI, max_eq_left hleft]
        exact hπ₁
      · obtain ⟨hjl, hal⟩ := hnext J hJ
        change j ≤ J.1 at hjl
        rw [hpq J hJ, hal, ← max_eq_right hjl]
        exact hq J hJ
    · intro hx hy J hJ
      rw [hsplit, Finset.mem_insert] at hJ
      rcases hJ with rfl | hJ
      · rw [hpI, max_eq_left hleft]
        exact ⟨hx, hpoint hx hy⟩
      · obtain ⟨hjl, hal⟩ := hnext J hJ
        change j ≤ J.1 at hjl
        rw [hpq J hJ, hal, ← max_eq_right hjl]
        exact hqcuts (hpoint hx hy) hy J hJ
    · rw [hS (fun p => p.offset t), hdisp]
      change lineOffset t 0 (z - x) + lineOffset t 0 (y - z) = _
      simp only [joined_offset_sub t h]
      ring
    · rw [hS (fun p => p.cost μ t ω), hcost, hπeq, reducedCost_append]
      rfl
    · intro J hJ
      dsimp only
      rw [hS (fun p => |p.offset t|)]
      rw [hsplit, Finset.mem_insert] at hJ
      have hsum : 0 ≤ ∑ J ∈ joinedShellPieces K j b, |(q J).offset t| :=
        Finset.sum_nonneg fun J _ => abs_nonneg ((q J).offset t)
      rcases hJ with rfl | hJ
      · rw [hpI]
        change |lineOffset t h x - lineOffset t h x| ≤ _ ∧ |lineOffset t h z - lineOffset t h x| ≤ _
        rw [sub_self, abs_zero, ← joined_offset_sub, ← show P.offset t = lineOffset t 0 (z - x) from
        rfl]
        exact ⟨add_nonneg (abs_nonneg _) hsum, le_add_of_nonneg_right hsum⟩
      · rw [hpq J hJ]
        obtain ⟨hstart, hend⟩ := hvar J hJ
        have haux (v : Vertex 1) (hv : |lineOffset t h v - lineOffset t h z| ≤
              ∑ J ∈ joinedShellPieces K j b, |(q J).offset t|) :
            |lineOffset t h v - lineOffset t h x| ≤ |P.offset t| +
              ∑ J ∈ joinedShellPieces K j b, |(q J).offset t| := by
          rw [JoinedWalkPiece.offset, joined_offset_sub t h]
          change _ ≤ |lineOffset t h z - lineOffset t h x| + _
          exact (abs_sub_le _ _ _).trans (by rw [add_comm]; exact add_le_add_right hv _)
        exact ⟨haux _ hstart, haux _ hend⟩

end FPPCurvature
