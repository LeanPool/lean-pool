/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Placed

/-! # Good sets see everything

Lemma 3.3. If the complex lies in the plane and `G` is good (`Reg.Good`), every point of
the region is seen from a vertex in `G`: from a vertex of its own triangle, over a flippable link
(`quad_sees`), or from one of the two neighbors behind links that are reflex at their common vertex
(`doubled_sees`). -/

@[expose] public section

open Real

namespace VertexGuards

namespace Room

variable {D V : Type} [DecidableEq D] {S : Reg D V} {pt : V → Pt} {Q : Set Pt} {G : Finset V}

omit [DecidableEq D] in
theorem Placed.sub (h : Placed pt S Q) {x : D} (hx : x ∈ S.A) : tr pt S x ⊆ Q := by
  rw [← h.fill]; exact Set.subset_iUnion₂ (s := fun x _ => tr pt S x) x hx

theorem tr_tri (hG : S.Glued) {x y : D} (hx : x ∈ S.A) (hy : y ∈ S.tri x) :
    y ∈ S.A ∧ tr pt S y = tr pt S x := by
  rcases Reg.mem_tri.1 hy with rfl | rfl | rfl
  · exact ⟨hx, rfl⟩
  · exact ⟨hG.nxA x hx, tr_nx hG hx⟩
  · exact ⟨hG.nxA _ (hG.nxA x hx), tr_pv hG hx⟩

omit [DecidableEq D] in
theorem org_tr (h : Placed pt S Q) {x : D} (hx : x ∈ S.A) : pt (S.org x) ∈ tr pt S x :=
  left_mem_cTri (h.pos x hx)

omit [DecidableEq D] in
/-- a guard at a corner of a triangle sees all of the triangle -/
theorem corner_sees (h : Placed pt S Q) {x : D} (hx : x ∈ S.A) {g : V} (hg : g ∈ G)
    (hgx : pt g ∈ tr pt S x) {z : Pt} (hz : z ∈ tr pt S x) : ∃ g ∈ G, segment ℝ (pt g) z ⊆ Q :=
  ⟨g, hg, ((convex_cTri _ _ _).segment_subset hgx hz).trans (h.sub hx)⟩

omit [DecidableEq D] in
/-- the vertices and the angles beside a link -/
theorem beside (h : Placed pt S Q) (hG : S.Glued) {y : D} (hl : S.Link y) :
    S.org (S.lk y) = S.dst y ∧ S.dst (S.lk y) = S.org y ∧
    tr pt S (S.lk y) = CTri (pt (S.dst y)) (pt (S.org y)) (pt (S.org (S.pv (S.lk y)))) ∧
    0 < ccw (pt (S.dst y)) (pt (S.org y)) (pt (S.org (S.pv (S.lk y)))) ∧
    S.ang (S.nx (S.lk y)) =
      angl (pt (S.org y)) (pt (S.org (S.pv (S.lk y)))) (pt (S.dst y)) / π := by
  classical
  have H := turned (r := trueRule pt) hG hl (h.not_tri hG hl) (swb_true pt S y)
  have d1 : S.dst (S.lk y) = S.org y := H.oc
  have d2 : S.org (S.lk y) = S.dst y := H.ot
  refine ⟨d2, d1, by rw [tr, d1, d2], ?_, ?_⟩
  · have := h.pos _ H.mt; rwa [d1, d2] at this
  · have := h.angle _ H.mc
    rwa [show S.pv (S.nx (S.lk y)) = S.lk y from H.ne, H.oc, H.ot] at this

/-- **Lemma 3.3**, for all triangles together: a good set sees every point of `Q`. -/
theorem Placed.sees (h : Placed pt S Q) (hG : S.Glued) (ht : ∀ v, S.tot v < 2) {d : D}
    (hd : S.Good G d) {z : Pt} (hz : z ∈ Q) : ∃ g ∈ G, segment ℝ (pt g) z ⊆ Q := by
  rw [← h.fill] at hz
  obtain ⟨x, hx, hz⟩ := Set.mem_iUnion₂.1 hz
  rcases (hd.2 x hx).1 with hit | lean
  · obtain ⟨y, hy, hg⟩ := hit
    obtain ⟨hyA, e⟩ := tr_tri (pt := pt) hG hx hy
    exact corner_sees h hx hg (by rw [← e]; exact org_tr h hyA) hz
  -- a corner of the triangle of `y`
  have own : ∀ y ∈ S.A, z ∈ tr pt S y → (S.org y ∈ G ∨ S.dst y ∈ G ∨ S.org (S.pv y) ∈ G) →
      ∃ g ∈ G, segment ℝ (pt g) z ⊆ Q := by
    intro y hy hzy hg
    rcases hg with hg | hg | hg
    · exact corner_sees h hy hg (left_mem_cTri (h.pos y hy)) hzy
    · exact corner_sees h hy hg (mid_mem_cTri (h.pos y hy)) hzy
    · exact corner_sees h hy hg (right_mem_cTri (h.pos y hy)) hzy
  rcases lean with ⟨y, hy, hf, hh⟩ | ⟨y, hy, m1, m2, hh1, hh2⟩
  · -- over a flippable link
    obtain ⟨hyA, e⟩ := tr_tri (pt := pt) hG hx hy
    rw [← e] at hz
    obtain ⟨b1, b2, b3, _, _⟩ := beside h hG hf.1
    rw [Reg.hit_iff, b1, b2] at hh
    rcases hh with hg | hg | hg
    · exact own y hyA hz (.inr (.inl hg))
    · exact own y hyA hz (.inl hg)
    · obtain ⟨⟨h1, h2, h3, h4⟩, _⟩ := h.quad hG hf
      have e1 : tr pt S y = CTri (pt (S.org (S.pv y))) (pt (S.org y)) (pt (S.dst y)) :=
        cTri_rot.symm.trans cTri_rot.symm
      refine ⟨_, hg, (quad_sees (a := pt (S.org (S.pv y))) (b := pt (S.org y)) (c := pt (S.dst y))
        (by rw [ccw_rot']; exact h1) h2 (by simp only [ccw] at *; linarith)
        (by simp only [ccw] at *; linarith)
        (by rw [← e1]; exact hz)).trans ?_⟩
      rw [← e1, ← b3]
      exact Set.union_subset (h.sub hyA) (h.sub hf.1.2.1)
  · -- two links that are reflex at a common vertex
    obtain ⟨hyA, e⟩ := tr_tri (pt := pt) hG hx hy
    rw [← e] at hz
    have hbA : S.pv y ∈ S.A := hG.nxA _ (hG.nxA y hyA)
    have hnb : S.nx (S.pv y) = y := hG.nx3 y hyA
    have hrr : S.lk (S.rot y) = S.pv y := hG.lk2 _ hbA
    have l1 : S.Link y := m1.1
    have l2 : S.Link (S.rot y) := m2.1
    have l3 : S.Link (S.pv y) := ⟨hbA, l2.1, fun k => l2.2.2 (by rw [hrr]; exact k.symm)⟩
    have r1 : S.org (S.rot y) = S.org y := by
      have := hG.ends _ l3; rw [Reg.dst, hnb] at this; exact this
    have r2 : S.dst (S.rot y) = S.org (S.pv y) := by
      have := hG.ends _ l2; rw [hrr] at this; exact this.symm
    obtain ⟨b1, b2, b3, b4, b5⟩ := beside h hG l1
    have c1 := h.pos y hyA
    have c2 := h.pos _ l2.1
    rw [r1, r2] at c2
    have g1 := h.angle y hyA
    have g2 := h.angle _ l2.1
    rw [r1, r2] at g2
    have hp := pi_pos
    have k1 := m1.2
    have k2 := m2.2
    rw [hrr, hnb] at k2
    rw [Reg.hit_iff, b1, b2] at hh1
    rw [Reg.hit_iff, r1, r2] at hh2
    -- three sides that start at this vertex
    have n1 : y ≠ S.rot y := fun k => by
      have : S.org (S.pv y) = S.dst y := by rw [← r2, ← k]
      rw [this] at c1; simp at c1
    have n2 : y ≠ S.nx (S.lk y) := fun k => by
      have : S.dst y = S.org (S.pv (S.lk y)) := by
        conv_lhs => rw [k]
        rfl
      rw [← this] at b4; simp at b4
    have n3 : S.rot y ≠ S.nx (S.lk y) := fun k => by
      have : S.org (S.pv y) = S.org (S.pv (S.lk y)) := by rw [← r2, k]; rfl
      rw [← this, ccw_swap] at b4; linarith
    have hsum : S.ang (S.nx (S.lk y)) + S.ang y + S.ang (S.rot y) < 2 := by
      classical
      refine lt_of_le_of_lt ?_ (ht (S.org y))
      rw [Reg.tot_eq]
      have hsub : ({S.nx (S.lk y), y, S.rot y} : Finset D) ⊆ S.A.filter fun x => S.org x = S.org y
        := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_filter.2 ⟨hG.nxA _ l1.2.1, b2⟩
        · exact Finset.mem_filter.2 ⟨hyA, rfl⟩
        · exact Finset.mem_filter.2 ⟨l2.1, r1⟩
      have hpos : ∀ w ∈ S.A, 0 ≤ S.ang w := fun w hw => by
        rw [h.angle w hw]; exact (div_pos (angl_mem (h.pos w hw)).1 hp).le
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := S.ang) hsub
        fun w hw _ => hpos w (Finset.mem_filter.1 hw).1
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at this
      · linarith
      · simp only [Finset.mem_singleton]; exact n1
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨n2.symm, n3.symm⟩
    rw [g1, b5, ← add_div, le_div_iff₀ hp, one_mul] at k1
    rw [g1, g2, ← add_div, le_div_iff₀ hp, one_mul] at k2
    rw [g1, g2, b5, ← add_div, ← add_div, div_lt_iff₀ hp] at hsum
    have key := doubled_sees c1 b4 c2 (by linarith) (by linarith) hsum hz
    have t2 : tr pt S (S.rot y) = CTri (pt (S.org y)) (pt (S.org (S.pv y))) (pt (S.org (S.pv
      (S.rot y)))) := by
      rw [tr, r1, r2]
    rcases hh1 with hg | hg | hg
    · exact own y hyA hz (.inr (.inl hg))
    · exact own y hyA hz (.inl hg)
    rcases hh2 with hg' | hg' | hg'
    · exact own y hyA hz (.inl hg')
    · exact own y hyA hz (.inr (.inr hg'))
    rcases key with key | key
    · refine ⟨_, hg, key.trans ?_⟩
      rw [← b3]; exact Set.union_subset (h.sub hyA) (h.sub l1.2.1)
    · refine ⟨_, hg', key.trans ?_⟩
      rw [← t2]; exact Set.union_subset (h.sub hyA) (h.sub l2.1)

/-- allowed flips keep all assumptions of `Placed.sees` -/
theorem reach_placed (h : Placed pt S Q) (hG : S.Glued) (ht : ∀ v, S.tot v < 2) {d : D} {T : Reg D
  V}
    (hR : Reach (trueRule pt) d S T) : Placed pt T Q ∧ T.Glued ∧ ∀ v, T.tot v < 2 := by
  induction hR with
  | refl => exact ⟨h, hG, ht⟩
  | @step T x _ hf _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have H := turned (r := trueRule pt) h2 hf.1 (h1.not_tri h2 hf.1) (swb_true pt T x)
    exact ⟨h1.turn h2 hf, glued_turn h2 H, fun v => by rw [tot_turn H]; exact h3 v⟩

end Room

end VertexGuards
