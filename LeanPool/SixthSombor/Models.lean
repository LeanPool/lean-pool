/-
Copyright (c) 2026 Vova Osmuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vova Osmuk
-/
module

public import LeanPool.SixthSombor.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Extremal models for the normalized sixth Sombor index

A split model has every edge incident to its prescribed hub set, including
all edges between hubs. Its score counts only the edges crossing the partition.
The minimum is zero, with equality on a connected graph exactly for regular graphs.
-/

@[expose] public section


noncomputable section
namespace SixthSombor
open Finset SimpleGraph

variable {V : Type}

/-- Join the complete graph on the hubs to the edgeless graph on the rest. -/
def splitGraph (H : Finset V) : SimpleGraph V where
  Adj v w := v ≠ w ∧ (v ∈ H ∨ w ∈ H)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance splitGraphDecidable [DecidableEq V] (H : Finset V) : DecidableRel (splitGraph H).Adj :=
  fun v w => inferInstanceAs (Decidable (v ≠ w ∧ (v ∈ H ∨ w ∈ H)))

theorem splitGraph_isSplit (H : Finset V) : IsSplit (splitGraph H) H :=
  fun _ _ => Iff.rfl

theorem split_connected (G : SimpleGraph V) {H : Finset V} (hs : IsSplit G H)
    (hH : H.Nonempty) : G.Connected := by
  obtain ⟨h,hh⟩ := hH
  have reach : ∀ v, G.Reachable v h := by
    intro v
    by_cases hv : v = h
    · exact hv ▸ Reachable.rfl
    · exact ((hs v h).mpr ⟨hv, Or.inr hh⟩).reachable
  let : Nonempty V := ⟨h⟩
  exact ⟨fun v w => (reach v).trans (reach w).symm⟩

private theorem eq_weight_zero (a : ℝ) : F a a = 0 := by simp [F]

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every term is a square. -/
theorem score_nonneg : 0 ≤ score G :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

/-- A zero sum of squares forces equality of degrees along every edge. -/
theorem score_eq_zero_iff (hc : G.Connected) :
    score G = 0 ↔ ∀ u v : V, G.degree u = G.degree v := by
  constructor
  · intro h
    have he : ∀ u v : V, G.Adj u v → G.degree u = G.degree v := by
      intro u v huv
      unfold score at h
      have ht := (div_eq_zero_iff.mp h).resolve_right (by norm_num)
      have hu := (sum_eq_zero_iff_of_nonneg
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).mp ht u (mem_univ _)
      have hw := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hu v
        ((G.mem_neighborFinset u v).mpr huv)
      have hdeg := sub_eq_zero.mp ((div_eq_zero_iff.mp (sq_eq_zero_iff.mp hw)).resolve_right
        (by positivity))
      exact_mod_cast (sq_eq_sq₀ (by positivity) (by positivity)).mp hdeg
    intro u v
    obtain ⟨p⟩ := hc.preconnected u v
    induction p with
    | nil => rfl
    | cons h _ ih => exact (he _ _ h).trans ih
  · intro h
    unfold score
    have hall (u v : V) : F (G.degree u) (G.degree v) = 0 := by
      rw [h u v, eq_weight_zero]
    simp [hall]

variable [DecidableEq V]

omit [DecidableEq V] in
/-- An edge contributes exactly when it joins a hub to a non-hub and the
two degrees differ. The score formula remains valid for all hub counts. -/
theorem split_score {H : Finset V} (hs : IsSplit G H) :
    score G = candidate (Fintype.card V) H.card := by
  classical
  let D := (Fintype.card V : ℝ) - 1
  let B := F (H.card : ℝ) D
  have hubDeg (u : V) (hu : u ∈ H) : (G.degree u : ℝ) = D := by
    have hd : G.neighborFinset u = univ.erase u := by
      ext w
      simp [hs u w, hu, ne_comm]
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    rw [← G.card_neighborFinset_eq_degree, hd, card_erase_of_mem (mem_univ _), card_univ,
      Nat.cast_sub hn, Nat.cast_one]
  have leafAdj (v : V) (hv : v ∈ Hᶜ) : G.neighborFinset v = H := by
    ext w
    rw [G.mem_neighborFinset, hs v w]
    have h := mem_compl.mp hv
    exact ⟨fun p => p.2.resolve_left h, fun hw => ⟨fun e => h (e.symm ▸ hw), Or.inr hw⟩⟩
  have leafDeg (v : V) (hv : v ∈ Hᶜ) : G.degree v = H.card := by
    rw [← G.card_neighborFinset_eq_degree, leafAdj v hv]
  let row (v : V) := ∑ w ∈ G.neighborFinset v, F (G.degree v) (G.degree w)
  have leafRow (v : V) (hv : v ∈ Hᶜ) : row v = H.card * B := by
    unfold row
    rw [leafAdj v hv, leafDeg v hv]
    calc
      _ = ∑ _w ∈ H, B := sum_congr rfl fun w hw => by rw [hubDeg w hw]
      _ = _ := by simp
  have hubRow (u : V) (hu : u ∈ H) : row u = (Hᶜ.card : ℝ) * B := by
    have hsub : Hᶜ ⊆ G.neighborFinset u := by
      intro w hw
      rw [G.mem_neighborFinset, hs u w]
      exact ⟨fun e => mem_compl.mp hw (e ▸ hu), Or.inl hu⟩
    unfold row
    rw [hubDeg u hu, ← sum_subset hsub]
    · calc
        _ = ∑ _w ∈ Hᶜ, B := sum_congr rfl fun w hw => by
          rw [leafDeg w hw, normalizedEdgeWeight_comm]
        _ = _ := by simp
    · intro w _ hw
      rw [hubDeg w (by simpa using hw), eq_weight_zero]
  change (∑ v, row v) / 2 = _
  rw [← sum_add_sum_compl H row,
    sum_congr (s₂ := H) rfl hubRow, sum_congr (s₂ := Hᶜ) rfl leafRow,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ H)]
  unfold candidate g Q B D
  ring

omit [DecidableEq V] in
/-- For at most two vertices, every edge joins two vertices of degree one. -/
theorem score_eq_zero_of_card_le_two (hn : Fintype.card V ≤ 2) : score G = 0 := by
  have hd {u v : V} (h : G.Adj u v) : G.degree u = 1 := by
    have := (G.degree_pos_iff_exists_adj _).mpr ⟨v,h⟩
    have := G.degree_lt_card_verts u
    omega
  unfold score
  refine div_eq_zero_iff.mpr (Or.inl (sum_eq_zero fun u _ => sum_eq_zero fun v hv => ?_))
  have h := (G.mem_neighborFinset u v).mp hv
  rw [hd h, hd h.symm, eq_weight_zero]

/-- Every positive hub count up to the number of vertices is realized. -/
theorem split_exists (V : Type) [Fintype V] [DecidableEq V] (j : ℕ) (hj : 0 < j)
    (hj' : j ≤ Fintype.card V) :
    ∃ H : Finset V, H.card = j ∧ (splitGraph H).Connected ∧
      score (splitGraph H) = candidate (Fintype.card V) j := by
  obtain ⟨H, _, hH⟩ := exists_subset_card_eq (s := (univ : Finset V))
    (show j ≤ #univ from by simpa using hj')
  refine ⟨H, hH, split_connected _ (splitGraph_isSplit H) (card_pos.mp (hH.symm ▸ hj)), ?_⟩
  rw [split_score _ (splitGraph_isSplit H), hH]

/-- The complete graph exhibits the zero minimum on every nonempty vertex set. -/
theorem split_univ_min [Nonempty V] :
    (splitGraph (univ : Finset V)).Connected ∧ score (splitGraph (univ : Finset V)) = 0 := by
  refine ⟨split_connected _ (splitGraph_isSplit _) univ_nonempty, ?_⟩
  rw [split_score _ (splitGraph_isSplit _), card_univ]
  simp [candidate]

omit [DecidableRel G.Adj] [DecidableEq V] in
/-- The vertex and hub counts determine a split model up to isomorphism. -/
theorem split_iso {W : Type} [Fintype W] (K : SimpleGraph W)
    {H : Finset V} {J : Finset W} (hs : IsSplit G H) (ht : IsSplit K J)
    (hn : Fintype.card V = Fintype.card W) (hj : H.card = J.card) : Nonempty (G ≃g K) := by
  classical
  have he : Fintype.card {v : V // v ∈ H} = Fintype.card {w : W // w ∈ J} := by
    simpa [Fintype.card_subtype] using hj
  have he' : Fintype.card {v : V // v ∉ H} = Fintype.card {w : W // w ∉ J} := by
    rw [Fintype.card_subtype_compl (· ∈ H), Fintype.card_subtype_compl (· ∈ J), he, hn]
  let a := Fintype.equivOfCardEq he
  let b := Fintype.equivOfCardEq he'
  let e : V ≃ W := (Equiv.sumCompl (· ∈ H)).symm.trans
    ((Equiv.sumCongr a b).trans (Equiv.sumCompl (· ∈ J)))
  have h (u : V) : e u ∈ J ↔ u ∈ H := by
    by_cases hu : u ∈ H
    · simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hu]
      exact iff_of_true (a ⟨u,hu⟩).property hu
    · simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hu]
      exact iff_of_false (b ⟨u,hu⟩).property hu
  refine ⟨⟨e, ?_⟩⟩
  intro u v
  rw [ht, hs, h, h]
  simp

end SixthSombor
