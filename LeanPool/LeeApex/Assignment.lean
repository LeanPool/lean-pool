/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Uniformity
public import LeanPool.LeeApex.Geometry.ColourFull

/-! Restrict a polynomial colouring to an arbitrary set of n points. -/

@[expose] public section

noncomputable section
open Finset Module
open Thresholds Thresholds.Clean Thresholds.Colour Thresholds.Geo
namespace Apex

variable {n : ℕ} {K : Type} [Field K] [Fintype K]

open scoped Classical in
/-- The polynomial space used for colours in the lower-bound construction. -/
abbrev Space (K : Type) [Field K] := ↥(polyT K 3 0 15)

open scoped Classical in
/-- Evaluation functionals at the embedded host vertices. -/
def samples (s : Fin n ↪ Point K 3 0) (i : Fin n) : Dual K (Space K) :=
  evaluation K (polyT K 3 0 15) (s i)

omit [Fintype K] in
open scoped Classical in
theorem independent (s : Fin n ↪ Point K 3 0) (f : Fin 9 ↪ Fin n) :
    LinearIndependent K (samples s ∘ f) :=
  full_strong_degree (S := 3) K (show 9 ≤ 15 by decide) 9 le_rfl
    (s ∘ f) (s.injective.comp f.injective) (fun _ => Set.mem_univ _)

open scoped Classical in
/-- Triples of polynomials whose common evaluation fibre exceeds the cutoff. -/
def failure (b : Point K 3 0) : Set (Fin 3 → Space K) :=
  {f | 3375 < {x | ∀ i, evaluation K (polyT K 3 0 15) x (f i) =
    evaluation K (polyT K 3 0 15) b (f i)}.ncard}

open scoped Classical in
omit [Fintype K] in
theorem bad_subset [Finite K] [Fintype (Space K)] (s : Fin n ↪ Point K 3 0) (p : Mark n) :
    {c : Space K → K | bad (tensor (samples s) c) p} ⊆
      restrictRows (samples s ∘ p.1) ⁻¹' failure (s p.2) := by
  rintro c ⟨ho, hb⟩
  rw [← Set.ncard_coe_finset] at hb
  refine hb.trans_le (Set.ncard_le_ncard_of_injOn s ?_ s.injective.injOn)
  intro a ha
  obtain ⟨_, ha, he⟩ := mem_filter.mp ha
  intro i
  exact (insert_value (samples s) c p.1 ha i).symm.trans
    ((congrFun he i).trans (insert_value (samples s) c p.1 ho i))

omit [Field K] in
open scoped Classical in
theorem space_available (hn : n ≤ (Fintype.card K) ^ 3) :
    Nonempty (Fin n ↪ Point K 3 0) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa [Point] using hn

end Apex
