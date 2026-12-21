/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.Dense

/-!
# Equality in the dense case

At equality the arc correction, both degree penalties and the count of
triples spanning a single arc all vanish. In particular, nonadjacency is an
equivalence relation and its classes give the parts of the undirected graph.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

variable {V : Type}

open scoped Classical in
private theorem zero_summand {S : Finset V} {f : V → ℤ}
    (hsum : ∑ v ∈ S, f v = 0) (hnonneg : ∀ v ∈ S, 0 ≤ f v) {v : V} (hv : v ∈ S) :
    f v = 0 :=
  (sum_eq_zero_iff_of_nonneg hnonneg).mp hsum v hv

open scoped Classical in
private theorem degree_of_deficit_zero (G : V → V → Prop) (S : Finset V) (q : ℤ)
    (h : deficit G S q = 0) {v : V} (hv : v ∈ S) :
    deg G S v = q - 1 ∨ deg G S v = q := by
  unfold deficit at h
  have hv0 := zero_summand h (fun u _ => by
    by_cases hu : 1 ≤ q - deg G S u
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)) hv
  rcases mul_eq_zero.mp hv0 with h0 | h0 <;> omega

open scoped Classical in
/-- If no triple spans a single arc, every vertex meets at least one
endpoint of each adjacent pair. -/
theorem adjacent_pair_of_singleEdgeTwice_zero (G : V → V → Prop) (S : Finset V)
    (h : singleEdgeTwice G S = 0) {u v w : V} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (huv : adj G u v) : adj G u w ∨ adj G v w := by
  have hn (x y z : V) :
      0 ≤ bit (adj G x y) * (1 - bit (adj G x z)) * (1 - bit (adj G y z)) :=
    mul_nonneg (mul_nonneg (bit_nonneg _) (sub_nonneg.mpr (bit_le_one _)))
      (sub_nonneg.mpr (bit_le_one _))
  unfold singleEdgeTwice at h
  have h1 := zero_summand h (fun x _ => sum_nonneg fun y _ =>
    sum_nonneg fun z _ => hn x y z) hu
  have h2 := zero_summand h1 (fun y _ => sum_nonneg fun z _ => hn u y z) hv
  have h3 := zero_summand h2 (fun z _ => hn u v z) hw
  by_cases huw : adj G u w
  · exact Or.inl huw
  by_cases hvw : adj G v w
  · exact Or.inr hvw
  simp [Fdf.bit, huv, huw, hvw] at h3

open scoped Classical in
private theorem nonadj_equiv (G : V → V → Prop) (ho : oriented G)
    (hp : ∀ u v w, adj G u v → adj G u w ∨ adj G v w) :
    Equivalence (fun u v => ¬adj G u v) := by
  obtain ⟨hirr, hsym⟩ := adj_symm0 ho
  refine ⟨hirr, ?_, ?_⟩
  · exact fun {u v} huv hvu => huv (hsym v u hvu)
  · intro u v w huv hvw huw
    exact (hp u w v huw).elim huv (fun hwv => hvw (hsym w v hwv))

open scoped Classical in
private theorem nonadj_class_size {N : ℕ} (G : Fin N → Fin N → Prop) (u : Fin N) :
    ((univ.filter (fun v => ¬adj G u v)).card : ℤ) + deg (adj G) univ u = N := by
  rw [card_filter, Nat.cast_sum, deg, ← sum_add_distrib]
  calc
    _ = ∑ _ : Fin N, (1 : ℤ) := by
      refine sum_congr rfl fun v _ => ?_
      by_cases h : adj G u v <;> simp [Fdf.bit, h]
    _ = _ := by simp

open scoped Classical in
/-- Equality above the arc threshold forces that threshold exactly. The
shadow is complete multipartite, every part has size `n` or `n + 1`, and
every vertex has out - degree `n` or `n + 1`, where `n = N / 3`. -/
theorem fdf_dense_equality_structure (N : ℕ) (G : Fin N → Fin N → Prop) (ho : oriented G)
    (hdense : (↑(N ^ 2 / 3 : ℕ) : ℤ) ≤ arcs G univ)
    (heq : 2 * (FDF N G).card = fdfExactBound2 N) :
    let n : ℤ := ↑(N / 3)
    arcs G univ = (↑(N ^ 2 / 3 : ℕ) : ℤ) ∧
    deficit G univ (n + 1) = 0 ∧ deficit (adj G) univ ((N : ℤ) - n) = 0 ∧
    singleEdgeTwice G univ = 0 ∧
    (∀ u, deg G univ u = n ∨ deg G univ u = n + 1) ∧
    (∀ u, deg (adj G) univ u = (N : ℤ) - n - 1 ∨ deg (adj G) univ u = (N : ℤ) - n) ∧
    (∀ u v w, adj G u v → adj G u w ∨ adj G v w) ∧
    Equivalence (fun u v => ¬adj G u v) ∧
    (∀ u, ((univ.filter (fun v => ¬adj G u v)).card : ℤ) = n ∨
      ((univ.filter (fun v => ¬adj G u v)).card : ℤ) = n + 1) := by
  intro n
  have hn : 0 ≤ n := Int.natCast_nonneg _
  have hcorr := mul_nonneg (show 0 ≤ 2 * n + 4 by omega) (sub_nonneg.mpr hdense)
  have h := fdf_exact_difference N G ho
  change 3 * (fdfExactBound2 N : ℤ) - 6 * ((FDF N G).card : ℤ) =
    3 * deficit G univ (n + 1) + deficit (adj G) univ ((N : ℤ) - n) +
    2 * singleEdgeTwice G univ + (2 * n + 4) * (arcs G univ - (↑(N ^ 2 / 3 : ℕ) : ℤ)) at h
  have h1 := deficit_nonneg G univ (n + 1)
  have h2 := deficit_nonneg (adj G) univ ((N : ℤ) - n)
  have h3 := singleEdgeTwice_nonneg G univ
  have hcorr0 : (2 * n + 4) * (arcs G univ - (↑(N ^ 2 / 3 : ℕ) : ℤ)) = 0 := by omega
  have he := (mul_eq_zero.mp hcorr0).resolve_left (by omega)
  have hout : deficit G univ (n + 1) = 0 := by omega
  have hdeg : deficit (adj G) univ ((N : ℤ) - n) = 0 := by omega
  have hq : singleEdgeTwice G univ = 0 := by omega
  have hd (u : Fin N) := degree_of_deficit_zero (adj G) univ _ hdeg (mem_univ u)
  have hp (u v w : Fin N) := adjacent_pair_of_singleEdgeTwice_zero G univ hq
    (mem_univ u) (mem_univ v) (mem_univ w)
  refine ⟨sub_eq_zero.mp he, hout, hdeg, hq, ?_, hd, hp, nonadj_equiv G ho hp, ?_⟩
  · intro u
    have hu := degree_of_deficit_zero G univ _ hout (mem_univ u)
    omega
  · intro u
    have hu := hd u
    have hc := nonadj_class_size G u
    omega

end FonDerFlaassV2
