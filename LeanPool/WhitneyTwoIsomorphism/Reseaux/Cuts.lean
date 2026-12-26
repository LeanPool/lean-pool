/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.Incidence
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.Dirichlet

/-! # Edge cuts for signed flows on finite networks

The sign is positive for an edge leaving the set. Edges retain their indices,
so parallel edges count separately. A loop never crosses a cut.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped Matrix BigOperators
namespace Theorie.Reseaux

variable {V E : Type*} (G : Network V E)

open scoped Classical in
/-- Signed contribution of a unit flow on an edge to the outward flux. -/
noncomputable def Network.cutSign (S : Set V) : E → ℝ :=
  G.current (fun v => if v ∈ S then 1 else 0)

variable [Fintype E]

open scoped Classical in
/-- Edges with exactly one endpoint in the specified set. -/
noncomputable def Network.cutEdges (S : Set V) : Finset E :=
  Finset.univ.filter fun e => ¬ (G.tail e ∈ S ↔ G.head e ∈ S)

theorem Network.mem_cutEdges (S : Set V) (e : E) :
    e ∈ G.cutEdges S ↔ ¬ (G.tail e ∈ S ↔ G.head e ∈ S) := by
  simp [Network.cutEdges]

theorem Network.cutSign_eq_zero_of_notMem {S : Set V} {e : E}
    (h : e ∉ G.cutEdges S) : G.cutSign S e = 0 := by
  have he := not_not.mp (mt (G.mem_cutEdges S e).mpr h)
  by_cases ht : G.tail e ∈ S
  · simp [Network.cutSign, Network.current, ht, he.mp ht]
  · have hh : G.head e ∉ S := fun h => ht (he.mpr h)
    simp [Network.cutSign, Network.current, ht, hh]

theorem Network.abs_cutSign_of_mem {S : Set V} {e : E}
    (h : e ∈ G.cutEdges S) : |G.cutSign S e| = 1 := by
  rw [G.mem_cutEdges] at h
  by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;>
    simp [Network.cutSign, Network.current, ht, hh] at h ⊢

/-- A path from inside to outside forces at least one crossing edge. -/
theorem Network.cutEdges_nonempty_of_reaches {S : Set V} {x y : V}
    (hx : x ∈ S) (hy : y ∉ S) (hr : G.Reaches x y) :
    (G.cutEdges S).Nonempty := by
  classical
  by_contra hempty
  have hz : ∀ e, G.cutSign S e = 0 :=
    fun e => G.cutSign_eq_zero_of_notMem (S := S) (e := e) (fun h => hempty ⟨e, h⟩)
  have he := G.potential_eq_of_reaches (fun v => if v ∈ S then 1 else 0) hz hr
  simp [hx, hy] at he

variable [Fintype V]

open scoped Classical in
/-- Discrete divergence theorem for any signed edge flow. -/
theorem Network.cut_flux_eq_sum_divergence (S : Set V) (j : E → ℝ) :
    (∑ e ∈ G.cutEdges S, G.cutSign S e * j e) =
      ∑ v : V, if v ∈ S then (G.incidence ℝ *ᵥ j) v else 0 := by
  calc
    _ = ∑ e : E, G.cutSign S e * j e := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ he
      rw [G.cutSign_eq_zero_of_notMem he, zero_mul]
    _ = _ := by
      simpa [Network.cutSign, ite_mul] using
        G.sum_current_mul_flow (fun v => if v ∈ S then 1 else 0) j

omit [Fintype V] in
/-- Kirchhoff conservation at every vertex of a set implies zero net flux. -/
theorem Network.cut_flux_eq_zero {S : Set V} [Finite V] {j : E → ℝ}
    (hbal : ∀ v ∈ S, (G.incidence ℝ *ᵥ j) v = 0) :
    (∑ e ∈ G.cutEdges S, G.cutSign S e * j e) = 0 := by
  classical
  let := Fintype.ofFinite V
  rw [G.cut_flux_eq_sum_divergence]
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : v ∈ S
  · rw [ite_eq_left hv, hbal v hv]
  · rw [ite_eq_right hv]

omit [Fintype V] in
open scoped Classical in
/-- Two crossing edges of a balanced cut carry equal absolute flow. -/
theorem Network.abs_flow_eq_of_cut_pair {S : Set V} [Finite V] {j : E → ℝ} {e f : E}
    (hbal : ∀ v ∈ S, (G.incidence ℝ *ᵥ j) v = 0)
    (hne : e ≠ f) (hp : G.cutEdges S = {e, f}) : |j e| = |j f| := by
  let := Fintype.ofFinite V
  have hz := G.cut_flux_eq_zero hbal
  have he := G.abs_cutSign_of_mem (S := S) (e := e) (by simp [hp])
  have hf := G.abs_cutSign_of_mem (S := S) (e := f) (by simp [hp])
  have hem : e ∉ ({f} : Finset E) := by simp [hne]
  rw [hp, Finset.sum_insert hem, Finset.sum_singleton] at hz
  have hh : G.cutSign S e * j e = -(G.cutSign S f * j f) := by linarith
  have ha := congrArg (fun r : ℝ => |r|) hh
  simpa only [abs_neg, abs_mul, he, hf, one_mul] using ha

omit [Fintype V] in
/-- A nonempty balanced cut cannot have one or two edges when absolute
flows on the cut are nonzero and pairwise distinct. -/
theorem Network.three_le_card_cutEdges_of_flow {S : Set V} [Finite V] {j : E → ℝ}
    (hbal : ∀ v ∈ S, (G.incidence ℝ *ᵥ j) v = 0)
    (hne : (G.cutEdges S).Nonempty)
    (hnz : ∀ e ∈ G.cutEdges S, j e ≠ 0)
    (hinj : Set.InjOn (fun e => |j e|) ↑(G.cutEdges S)) :
    3 ≤ (G.cutEdges S).card := by
  classical
  let := Fintype.ofFinite V
  have hpos := Finset.card_pos.mpr hne
  by_contra h
  have hc : (G.cutEdges S).card = 1 ∨ (G.cutEdges S).card = 2 := by omega
  rcases hc with h1 | h2
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
    have hm : e ∈ G.cutEdges S := by simp [he]
    have hz := G.cut_flux_eq_zero hbal
    rw [he, Finset.sum_singleton] at hz
    have hs := G.abs_cutSign_of_mem hm
    rw [(mul_eq_zero.mp hz).resolve_right (hnz e hm), abs_zero] at hs
    exact zero_ne_one hs
  · obtain ⟨e, f, hef, hp⟩ := Finset.card_eq_two.mp h2
    exact hef (hinj (by simp [hp]) (by simp [hp]) (G.abs_flow_eq_of_cut_pair hbal hef hp))

omit [Fintype V] in
/-- Electrical specialization with a path witnessing that the cut is nonempty. -/
theorem Network.three_le_card_cutEdges_of_current {S : Set V} [Finite V] {u : V → ℝ} {x y : V}
    (hx : x ∈ S) (hy : y ∉ S) (hr : G.Reaches x y)
    (hbal : ∀ v ∈ S, G.divergence u v = 0)
    (hnz : ∀ e, G.current u e ≠ 0)
    (hinj : Function.Injective (fun e => |G.current u e|)) :
    3 ≤ (G.cutEdges S).card := by
  let := Fintype.ofFinite V
  refine G.three_le_card_cutEdges_of_flow (j := G.current u) ?_
    (G.cutEdges_nonempty_of_reaches hx hy hr) (fun e _ => hnz e) hinj.injOn
  rw [G.incidence_current_divergence]
  exact hbal

end Theorie.Reseaux
