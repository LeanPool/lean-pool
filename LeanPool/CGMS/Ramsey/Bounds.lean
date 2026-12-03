/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.FiniteRamsey.RamseyNumber
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.TypeStar

/-!
# Elementary bounds on two-colour Ramsey numbers

Positivity, the linear lower bound `r ≤ R(r, s)`, the product lower bound
`(r - 1) * (s - 1) < R(r, s)` and the exponential upper bound `R(i, j) ≤ i ^ (j - 1)`.

## Main declarations

* `SimpleGraph.not_ramseyProperty_of_lt_ramseyNumber`,
  `SimpleGraph.not_ramseyProperty_iff_lt_ramseyNumber`: `n < R(r, s)` iff `n` fails the property.
* `SimpleGraph.ramseyNumber_pos`: `0 < R(r, s)` for positive `r` and `s`.
* `SimpleGraph.le_ramseyNumber_of_two_le`: `r ≤ R(r, s)` for `s ≥ 2`.
* `SimpleGraph.mul_lt_ramseyNumber`: `(r - 1) * (s - 1) < R(r, s)`.
* `SimpleGraph.ramseyNumber_le_pow_pred`: `R(i, j) ≤ i ^ (j - 1)`.

## Provenance

`mul_lt_ramseyNumber` and `ramseyNumber_le_pow_pred` restate `RN_times_lower` and
`RN_le_argpower` of L. C. Paulson's Archive of Formal Proofs entry `Ramsey_Bounds`. See the file
`NOTICE`.

## References

* [P. Erdős and G. Szekeres, *A combinatorial problem in
  geometry*](https://www.numdam.org/item/CM_1935__2__463_0/)
* [L. C. Paulson, *Ramsey Number Bounds*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Ramsey_Bounds.html)

## Tags

ramsey theory, ramsey number, combinatorics
-/

public section

namespace SimpleGraph

/-- **A host below `R(r, s)` fails the property.** -/
theorem not_ramseyProperty_of_lt_ramseyNumber {n r s : ℕ} (h : n < ramseyNumber ![r, s]) :
    ¬ RamseyProperty n r s := fun hn =>
  (ramseyNumber_le_of_ramseyProperty hn).not_gt h

/-- **The least-number characterisation, failure form.** `n` fails the `(r, s)` Ramsey property
exactly when `n < R(r, s)`. -/
theorem not_ramseyProperty_iff_lt_ramseyNumber {n r s : ℕ} :
    ¬ RamseyProperty n r s ↔ n < ramseyNumber ![r, s] := by
  rw [ramseyProperty_iff_ramseyNumber_le, not_le]

/-- **`R(r, s)` is positive** for positive clique sizes. -/
theorem ramseyNumber_pos {r s : ℕ} (hr : 0 < r) (hs : 0 < s) : 0 < ramseyNumber ![r, s] :=
  Nat.pos_of_ne_zero fun h0 => not_ramseyProperty_zero_of_pos hr hs
    (ramseyProperty_iff_ramseyNumber_le.mpr h0.le)

/-- **`r ≤ R(r, s)` whenever `s ≥ 2`.** Fewer than `r` vertices carry no red `r`-clique, and the
all-red colouring has no blue `s`-clique for `s ≥ 2`. -/
theorem le_ramseyNumber_of_two_le {r s : ℕ} (hs : 2 ≤ s) : r ≤ ramseyNumber ![r, s] := by
  by_contra! h
  let C : TwoColoring (Fin (ramseyNumber ![r, s])) := fun _ => true
  have hbot : C.labelGraph false = ⊥ := by
    ext x y
    rw [TopEdgeLabeling.labelGraph_adj]
    exact ⟨fun ⟨_, h⟩ => Bool.noConfusion (h : true = false), fun h => h.elim⟩
  rcases ramseyNumber_spec r s C with hred | ⟨t, ht⟩
  · exact not_hasMonochromaticClique_of_card_lt _ (by simpa using h) hred
  · exact cliqueFree_bot hs t (hbot ▸ ht)

/-- The two-colouring of the complete graph in which the edges of `G` are red and the
non-edges blue. -/
private def graphColoring {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    TwoColoring V :=
  EdgeLabeling.mk (fun x y _ => decide (G.Adj x y)) (by simp [G.adj_comm])

private theorem graphColoring_red {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (graphColoring G).labelGraph true = G := by
  ext x y
  rw [TopEdgeLabeling.labelGraph_adj]
  exact ⟨fun ⟨_, h⟩ => by simpa [graphColoring, EdgeLabeling.get_mk] using h,
    fun h => ⟨G.ne_of_adj h, by simpa [graphColoring, EdgeLabeling.get_mk] using h⟩⟩

private theorem graphColoring_blue {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (graphColoring G).labelGraph false = Gᶜ := by
  ext x y
  rw [TopEdgeLabeling.labelGraph_adj, compl_adj]
  exact ⟨fun ⟨hne, h⟩ => ⟨hne, by simpa [graphColoring, EdgeLabeling.get_mk] using h⟩,
    fun ⟨hne, h⟩ => ⟨hne, by simpa [graphColoring, EdgeLabeling.get_mk] using h⟩⟩

/-- A graph on `Fin n` with no `r`-clique whose complement has no `s`-clique witnesses the
failure of the `(r, s)` Ramsey property. -/
private theorem not_ramseyProperty_of_cliqueFree {n r s : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree r) (hGc : Gᶜ.CliqueFree s) :
    ¬ RamseyProperty n r s := fun h => by
  classical
  exact (h (graphColoring G)).elim
    (fun ⟨t, ht⟩ => hG t (by rwa [RedClique, graphColoring_red] at ht))
    (fun ⟨t, ht⟩ => hGc t (by rwa [BlueClique, graphColoring_blue] at ht))

/-- The graph on `Fin (p * q)` joining two points of the same row of the identification
`Fin p × Fin q ≃ Fin (p * q)`. -/
private def rowGraph (p q : ℕ) : SimpleGraph (Fin (p * q)) where
  Adj a b := (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2 ∧ a ≠ b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private instance (p q : ℕ) : DecidableRel (rowGraph p q).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _))

private theorem rowGraph_cliqueFree (p q : ℕ) : (rowGraph p q).CliqueFree (p + 1) := by
  intro K hK
  have hinj : Set.InjOn (fun a => (finProdFinEquiv.symm a).1) (↑K : Set (Fin (p * q))) := by
    intro a ha b hb hab
    by_contra hne
    exact hne (finProdFinEquiv.symm.injective (Prod.ext hab (hK.isClique ha hb hne).1))
  have hcard : K.card ≤ p := by
    simpa using Finset.card_le_card_of_injOn (fun a => (finProdFinEquiv.symm a).1)
      (t := (Finset.univ : Finset (Fin p))) (fun a _ => Finset.mem_univ _) hinj
  have := hK.card_eq
  omega

private theorem rowGraph_compl_cliqueFree (p q : ℕ) : (rowGraph p q)ᶜ.CliqueFree (q + 1) := by
  intro K hK
  have hinj : Set.InjOn (fun a => (finProdFinEquiv.symm a).2) (↑K : Set (Fin (p * q))) := by
    intro a ha b hb hab
    by_contra hne
    exact (hK.isClique ha hb hne).2 ⟨hab, hne⟩
  have hcard : K.card ≤ q := by
    simpa using Finset.card_le_card_of_injOn (fun a => (finProdFinEquiv.symm a).2)
      (t := (Finset.univ : Finset (Fin q))) (fun a _ => Finset.mem_univ _) hinj
  have := hK.card_eq
  omega

/-- **The product lower bound.** `(r - 1) * (s - 1) < R(r, s)`: colour `r - 1` blue cliques of
size `s - 1` and join distinct cliques in red. -/
theorem mul_lt_ramseyNumber {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (r - 1) * (s - 1) < ramseyNumber ![r, s] := by
  refine not_ramseyProperty_iff_lt_ramseyNumber.mp ?_
  have h := not_ramseyProperty_of_cliqueFree (rowGraph (r - 1) (s - 1))
    (rowGraph_cliqueFree (r - 1) (s - 1)) (rowGraph_compl_cliqueFree (r - 1) (s - 1))
  rwa [Nat.sub_add_cancel hr, Nat.sub_add_cancel hs] at h

/-- **`R(i, j) ≤ i ^ (j - 1)`** for `i, j ≥ 1`, from the binomial bound and
`Nat.choose_add_le_add_one_pow`. -/
theorem ramseyNumber_le_pow_pred {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ramseyNumber ![i, j] ≤ i ^ (j - 1) := by
  have h1 := ramseyNumber_le_binomialBound i j
  simp only [ramseyBinomialBound, Combinatorics.Ramsey.binomialBound] at h1
  have hsymm : (i + j - 2).choose (i - 1) = (i + j - 2).choose (j - 1) := by
    rw [show i - 1 = (i + j - 2) - (j - 1) by omega]
    exact Nat.choose_symm (by omega)
  rw [hsymm, show i + j - 2 = (i - 1) + (j - 1) by omega] at h1
  have h3 := Nat.choose_add_le_add_one_pow (i - 1) (j - 1)
  rw [Nat.sub_add_cancel hi] at h3
  exact h1.trans h3

end SimpleGraph
