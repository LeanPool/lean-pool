/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks

/-! Splitting a layered walk at the transition site on a cut. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem approach_transition_height {L : ℕ} {i₀ i₁ k : ℤ} {u x v : Vertex 1}
    (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk x v)
    (hp : IsLayeredWalk L i₀ k p) (hq : IsLayeredWalk L k i₁ q) :
    walkCutHeight L k (p.append q) = x.2 0 := by
  let test (d : (latticeGraph 1).Dart) := decide (k ≤ layerOf L ⟨d.edge, d.edge_mem⟩)
  have hpre : p.darts.findIdx test = p.darts.length :=
    List.findIdx_eq_length_of_false fun d hd => decide_eq_false (not_le_of_gt (hp.1 d hd).2.2)
  have hpost : q.darts.findIdx test = 0 := by
    cases q with
    | nil => rfl
    | cons h q =>
      let d : (latticeGraph 1).Dart := ⟨(_, _), h⟩
      have hd : test d = true := decide_eq_true (hq.1 d List.mem_cons_self).2.1
      rw [Walk.darts_cons, List.findIdx_cons]
      change (if test d = true then 0 else _) = 0
      rw [ite_eq_left hd]
  change ((p.append q).getVert ((p.append q).darts.findIdx test)).2 0 = _
  rw [Walk.darts_append, List.findIdx_append, hpre, hpost]
  simp only [lt_irrefl, ite_false, Nat.zero_add, Walk.length_darts, Walk.getVert_append',
    le_refl, ite_true, Walk.getVert_length]

private theorem approach_layered_transition_split {L : ℕ} (hL : 1 ≤ L) {i j k : ℤ}
    {u v : Vertex 1} (π : (latticeGraph 1).Walk u v) (hπ : IsLayeredWalk L i j π)
    (hu : u.1 ≤ k * L) (hv : k * L ≤ v.1) :
    ∃ (x : Vertex 1) (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk x v),
      x.1 = k * L ∧ π = p.append q ∧ IsLayeredWalk L i k p ∧ IsLayeredWalk L k j q := by
  have hL₀ : 0 ≤ (L : ℤ) := Int.natCast_nonneg L
  induction π with
  | nil =>
    exact ⟨_, .nil, .nil, hu.antisymm hv, rfl, by simp [IsLayeredWalk], by simp [IsLayeredWalk]⟩
  | @cons u z v h π ih =>
    let d : (latticeGraph 1).Dart := ⟨(u, z), h⟩
    let l := layerOf L ⟨d.edge, d.edge_mem⟩
    have hd : d ∈ (π.cons h).darts := List.mem_cons_self
    have hstrip := (inLayer_iff_mem_stripEdgeSet hL l ⟨d.edge, d.edge_mem⟩).mp
      ⟨(hπ.1 d hd).1, rfl⟩
    have hpair := hπ.2
    rw [Walk.darts_cons, List.map_cons, List.pairwise_cons] at hpair
    by_cases hkl : k ≤ l
    · have hleft := (hstrip.1 u (Sym2.mem_mk_left u z)).1
      refine ⟨u, .nil, π.cons h, hu.antisymm ?_, rfl, by simp [IsLayeredWalk], ⟨?_, hπ.2⟩⟩
      · exact (mul_le_mul_of_nonneg_right hkl hL₀).trans hleft
      · intro e he
        obtain ⟨hn, _, hj⟩ := hπ.1 e he
        refine ⟨hn, ?_, hj⟩
        rw [Walk.darts_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact hkl
        · exact hkl.trans (hpair.1 _ (List.mem_map_of_mem he))
    · have htail : IsLayeredWalk L i j π :=
        ⟨fun e he => hπ.1 e (List.mem_cons_of_mem _ he), hpair.2⟩
      have hright := (hstrip.1 z (Sym2.mem_mk_right u z)).2
      have hz := hright.trans (mul_le_mul_of_nonneg_right (show l + 1 ≤ k by omega) hL₀)
      obtain ⟨x, p, q, hx, hpq, hp, hq⟩ := ih htail hz hv
      refine ⟨x, p.cons h, q, hx, congrArg (Walk.cons h) hpq, ⟨?_, ?_⟩, hq⟩
      · intro e he
        rw [Walk.darts_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨(hπ.1 d hd).1, (hπ.1 d hd).2.1, lt_of_not_ge hkl⟩
        · exact hp.1 e he
      · rw [Walk.darts_cons, List.map_cons, List.pairwise_cons]
        refine ⟨fun l' hl' => ?_, hp.2⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl'
        have hmem : e ∈ π.darts := by
          rw [hpq, Walk.darts_append]
          exact List.mem_append_left _ he
        exact hpair.1 _ (List.mem_map_of_mem hmem)

/-- The transition site at cut `k` splits a layered walk into layered pieces (G1a's
`walkCutHeight`). -/
theorem exists_append_walkCutHeight {L : ℕ} (hL : 1 ≤ L) {i₀ i₁ k : ℤ} (hk₀ : i₀ ≤ k)
    (hk₁ : k ≤ i₁) {a b : ℤ} (π : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b))
    (hπ : IsLayeredWalk L i₀ i₁ π) :
    ∃ (p : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L k (walkCutHeight L k π)))
      (q : (latticeGraph 1).Walk (cutSite L k (walkCutHeight L k π)) (cutSite L i₁ b)),
      π = p.append q ∧ IsLayeredWalk L i₀ k p ∧ IsLayeredWalk L k i₁ q := by
  have hL₀ : 0 ≤ (L : ℤ) := Int.natCast_nonneg L
  obtain ⟨x, p, q, hx, hpq, hp, hq⟩ :=
    approach_layered_transition_split hL π hπ
      (mul_le_mul_of_nonneg_right hk₀ hL₀) (mul_le_mul_of_nonneg_right hk₁ hL₀)
  have hh : walkCutHeight L k π = x.2 0 := hpq ▸ approach_transition_height p q hp hq
  have hsite : cutSite L k (walkCutHeight L k π) = x := by
    apply Prod.ext
    · exact hx.symm
    · funext r
      rw [Subsingleton.elim r (0 : Fin 1)]
      exact hh
  rw [hsite]
  exact ⟨p, q, hpq, hp, hq⟩

/-- Conversely every such split is at the transition site. -/
theorem walkCutHeight_eq_of_append {L : ℕ} (_hL : 1 ≤ L) {i₀ i₁ k : ℤ} {a b y : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L k y))
    (q : (latticeGraph 1).Walk (cutSite L k y) (cutSite L i₁ b))
    (hp : IsLayeredWalk L i₀ k p) (hq : IsLayeredWalk L k i₁ q) :
    walkCutHeight L k (p.append q) = y := by
  exact approach_transition_height p q hp hq

end FPPCurvature
