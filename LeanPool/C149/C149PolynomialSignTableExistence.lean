/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149PolynomialSignTable
public import LeanPool.C149.C149QEIntervalGeometry

/-! Construction of polynomial sign-table rows constant on intervals separated by roots. -/

@[expose] public section

namespace C149.PolynomialSignTable

open Polynomial

lemma row_eq_on_cell {ps : List ℝ[X]} {k : ℕ} {roots : Fin k → ℝ}
    (hroots : ∀ t, HasRoot ps t ↔ ∃ i, roots i = t)
    {j : Fin (k + 1)} {t u : ℝ} (ht : Cell roots j t) (hu : Cell roots j u) :
    row ps t = row ps u := by
  apply List.map_congr_left
  intro p hp
  apply C149.QEIntervalGeometry.polynomial_sign_eq_of_rootFree p
    (cell_ordConnected roots j).isPreconnected ?_ ht hu
  intro x hx hp0 hpx
  exact cell_no_root hx ((hroots x).mp ⟨p, hp, hp0, hpx⟩)

/-- The finite union of the real root sets of the polynomial list. -/
noncomputable def rootFinset (ps : List ℝ[X]) : Finset ℝ :=
  ps.toFinset.biUnion (fun p => p.roots.toFinset)

lemma mem_rootFinset (ps : List ℝ[X]) (t : ℝ) : t ∈ rootFinset ps ↔ HasRoot ps t := by
  classical
  simp [rootFinset, HasRoot, Polynomial.mem_roots', Polynomial.IsRoot.def]

/-- Every finite real polynomial family has an actual finite sign table. -/
theorem exists_realizes (ps : List ℝ[X]) : ∃ T, Realizes ps T := by
  classical
  let s := rootFinset ps
  let roots : Fin s.card → ℝ := s.orderEmbOfFin rfl
  have hm : StrictMono roots := (s.orderEmbOfFin rfl).strictMono
  have hroots : ∀ t, HasRoot ps t ↔ ∃ i, roots i = t := by
    intro t
    rw [← mem_rootFinset]
    have hrange := Finset.range_orderEmbOfFin s rfl
    change t ∈ s ↔ t ∈ Set.range (s.orderEmbOfFin rfl)
    rw [hrange]
    rfl
  let sample (j : Fin (s.card + 1)) : ℝ := Classical.choose (cell_nonempty hm j)
  have hsample (j : Fin (s.card + 1)) : Cell roots j (sample j) :=
    Classical.choose_spec (cell_nonempty hm j)
  refine ⟨⟨s.card, fun i => row ps (roots i), fun j => row ps (sample j)⟩,
    roots, hm, hroots, fun _ => rfl, ?_⟩
  intro j t ht
  exact row_eq_on_cell hroots ht (hsample j)

lemma SameTable.refl (ps : List ℝ[X]) : SameTable ps ps := by
  obtain ⟨T, hT⟩ := exists_realizes ps
  exact ⟨T, hT, hT⟩


end C149.PolynomialSignTable
