/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Exact dyadic row bands and the possible locations of visiting darts (pl:4810–4819). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- At an even number of layers per radius, every row ends on its intended cut. -/
theorem hit_row_bands {L : ℕ} {r : ℝ} (o : Site) (s : ℕ)
    (hL : (L : ℝ) ≠ 0) (hr : r = 2 * s * L) :
    (∀ i : Fin 4, rowCut L r o i =
      (o.1 : ℤ) + (![-4 * (s : ℤ), -2 * (s : ℤ), (s : ℤ), 2 * (s : ℤ)] : Fin 4 → ℤ) i) ∧
    (∀ i : Fin 4, rowCut L r o i + rowLayers L r i =
      (o.1 : ℤ) + (![-2 * (s : ℤ), -(s : ℤ), 2 * (s : ℤ), 4 * (s : ℤ)] : Fin 4 → ℤ) i) := by
  have hs (u : ℝ) (v : ℤ) (hv : u * (2 * s) = v) :
      scaledCut L r o u = (o.1 : ℤ) + v := by
    have heq : u * r = (v : ℝ) * L := by rw [hr, ← hv]; ring
    rw [scaledCut, heq, mul_div_cancel_right₀ _ hL, Int.floor_intCast]
  have hstart (i : Fin 4) : rowCut L r o i =
      (o.1 : ℤ) + (![-4 * (s : ℤ), -2 * (s : ℤ), (s : ℤ), 2 * (s : ℤ)] : Fin 4 → ℤ) i := by
    unfold rowCut
    apply hs
    fin_cases i <;> norm_num [rowStart] <;> ring
  have hlen (i : Fin 4) : rowLayers L r i = if i = 0 ∨ i = 3 then 2 * s else s := by
    suffices heq : rowLength i * r = ((if i = 0 ∨ i = 3 then 2 * s else s : ℕ) : ℝ) * L by
      rw [rowLayers, heq, mul_div_cancel_right₀ _ hL, Nat.floor_natCast]
    fin_cases i <;> norm_num [rowLength, hr] <;> ring
  refine ⟨hstart, fun i => ?_⟩
  rw [hstart, hlen]
  fin_cases i <;> norm_num <;> omega

/-- Any visit to a box supported in a row band requires a dart in that same band. -/
theorem hit_no_visit_of_disjoint_layers {L : ℕ} {box : Set (Vertex 1)} {a b c d : ℤ}
    (hbox : edgesWithin L box ⊆ layerBand L c d) {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hp : IsLayeredWalk L a b p)
    (hsep : b ≤ c ∨ d ≤ a) : ¬ VisitsBox L box p := by
  rintro ⟨dart, hdart, edge, hedge, _, heq, _⟩
  obtain ⟨_, hlo, hhi⟩ := hp.1 dart hdart
  obtain ⟨_, hlo', hhi'⟩ := hbox hedge
  omega

/-- Visits of the left boxes can happen only on the prefix of an option. Visits of the right
boxes can happen only on its suffix. -/
theorem hit_option_visits_by_band {L d m : ℕ} {o : Site} {r : ℝ} {s : ℕ}
    (hL : (L : ℝ) ≠ 0) (hs : 0 < s) (hr : r = 2 * s * L) {κ : OptionKind}
    (W : OptionWalk L d m o.1 κ) (box : Fin 4 → Set (Vertex 1))
    (hbox : ∀ i, edgesWithin L (box i) ⊆
      layerBand L (rowCut L r o i) (rowCut L r o i + rowLayers L r i)) :
    (∀ i : Fin 4, ¬ VisitsBox L (box i) W.mid) ∧
    (∀ i : Fin 4, i < 2 → ¬ VisitsBox L (box i) W.post) ∧
    (∀ i : Fin 4, 2 ≤ i → ¬ VisitsBox L (box i) W.pre) := by
  obtain ⟨hstart, hend⟩ := hit_row_bands o s hL hr
  refine ⟨fun i => hit_no_visit_of_disjoint_layers (hbox i) W.mid W.mid_layered ?_,
    fun i hi => hit_no_visit_of_disjoint_layers (hbox i) W.post W.post_layered ?_,
    fun i hi => hit_no_visit_of_disjoint_layers (hbox i) W.pre W.pre_layered ?_⟩
  · rw [hend, hstart]
    fin_cases i <;> norm_num <;> omega
  · rw [hend, hstart]
    fin_cases i <;> norm_num at hi
    all_goals norm_num
    omega
  · rw [hend, hstart]
    fin_cases i <;> norm_num at hi
    all_goals norm_num

end FPPCurvature
