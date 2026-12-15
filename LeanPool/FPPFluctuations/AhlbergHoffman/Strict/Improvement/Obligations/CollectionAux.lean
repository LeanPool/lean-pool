/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CollectionAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ChainBoxExcessAuxBasic

/-!
# The abstract argument for `collection` (Part V, Proposition 7.1)

Source: Part V, Section 7.1.

* `collection_core` (abstract). On a space `Ω` with a "merge" `mg`, finitely many admissible lists
`V` closed under
  sublists, nonnegative measurable fields `Y z` that are local for `mg`, charges `-β⁻¹ c z` with `Y
  z = (-β⁻¹ c z)₊`,
  box excesses `Ex z` with the tower property `E[G Ex z] = E[G c z]` for local `G`, and the chain
  bound
  `E ∑_{z ∈ Γ} Ex z ≥ -β C (L+1)` for every local measurable selection `Γ`: the expected maximum
  over `V` of
  `∑_{z ∈ l} Y z` is at most `C (L+1)`. The maximizing list is selected measurably and locally,
  shortest first (so
  that sites with `Y z = 0` are omitted); on the selected list `Y z = -β⁻¹ c z`, and the tower
  property turns
  `-β⁻¹ E ∑ c z` into `-β⁻¹ E ∑ Ex z ≤ C (L+1)` (Part V, Section 7.1).

The assembly with the road pair is in `CollectionAuxMain`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.CollectionAux

/-! ### The abstract argument -/

/-- The indicator of a fibre times a function is the indicator of the fibre of the function. -/
theorem indicator_one_mul {Ω : Type*} (A : Set Ω) (H : Ω → ℝ) :
    (fun x => A.indicator (1 : Ω → ℝ) x * H x) = A.indicator H := by
  funext x
  by_cases hx : x ∈ A <;> simp [Set.indicator, hx]

/-- The indicator of a list sum is the list sum of the indicators. -/
theorem indicator_list_sum_map {Ω ι : Type*} (A : Set Ω) (φ : ι → Ω → ℝ) (l : List ι) (x : Ω) :
    A.indicator (fun x => (l.map fun z => φ z x).sum) x = (l.map fun z => A.indicator (φ z) x).sum
      := by
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx]
  · simp only [Set.indicator_of_notMem hx]
    rw [List.sum_eq_zero]
    intro a ha
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 ha
    simp

section Core

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The abstract collection estimate. -/
theorem collection_core (μ : Measure Ω) (mg : Ω → Ω → Ω)
    (V : Set (List (ℤ × ℤ))) (hV : V.Finite) (h0 : [] ∈ V)
    (hsub : ∀ l ∈ V, ∀ l' : List (ℤ × ℤ), l'.Sublist l → l' ∈ V)
    (Y Ex c : ℤ × ℤ → Ω → ℝ) (β C L : ℝ) (hβ : 0 < β)
    (hY0 : ∀ z x, 0 ≤ Y z x) (hYm : ∀ z, Measurable (Y z))
    (hYc : ∀ l ∈ V, ∀ z ∈ l, ∀ x, Y z x = max (-(β⁻¹ * c z x)) 0)
    (hYloc : ∀ l ∈ V, ∀ z ∈ l, ∀ x y, Y z (mg x y) = Y z x)
    (hEx : ∀ l ∈ V, ∀ z ∈ l, Integrable (Ex z) μ)
    (hc : ∀ l ∈ V, ∀ z ∈ l, Integrable (c z) μ)
    (htow : ∀ G : Ω → ℝ, Measurable G → (∃ C, ∀ x, |G x| ≤ C) → (∀ x y, G (mg x y) = G x) →
      ∀ l ∈ V, ∀ z ∈ l, ∫ x, G x * Ex z x ∂μ = ∫ x, G x * c z x ∂μ)
    (hch : ∀ Γ : Ω → List (ℤ × ℤ), (∀ l, MeasurableSet {x | Γ x = l}) → (∀ x y, Γ (mg x y) = Γ x) →
      (∀ x, Γ x ∈ V) →
      Integrable (fun x => ((Γ x).map fun z => Ex z x).sum) μ ∧
        -(β * C * (L + 1)) ≤ ∫ x, ((Γ x).map fun z => Ex z x).sum ∂μ) :
    ∫⁻ x, ⨆ l ∈ V, (l.map fun z => ENNReal.ofReal (Y z x)).sum ∂μ ≤ ENNReal.ofReal (C * (L + 1)) :=
      by
  classical
  have hfm : ∀ l : List (ℤ × ℤ), Measurable fun x => (l.map fun z => ENNReal.ofReal (Y z x)).sum :=
    by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (ENNReal.measurable_ofReal.comp (hYm a)).add ih
  obtain ⟨Γ, hΓV, hΓmax, hΓmin, hΓm, hΓloc'⟩ := exists_selection V hV h0
    (fun l x => (l.map fun z => ENNReal.ofReal (Y z x)).sum) hfm
  have hΓloc : ∀ x y, Γ (mg x y) = Γ x := by
    intro x y
    refine hΓloc' _ _ fun l hl => ?_
    refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
    rw [hYloc l hl z hz x y]
  -- the selected sites carry a positive access field
  have hpos : ∀ x, ∀ z ∈ Γ x, 0 < Y z x := by
    intro x z hz
    by_contra hle
    have hz0 : Y z x = 0 := le_antisymm (not_lt.1 hle) (hY0 z x)
    have hperm := List.perm_cons_erase hz
    have hsum : ((((Γ x).erase z)).map fun z => ENNReal.ofReal (Y z x)).sum =
        ((Γ x).map fun z => ENNReal.ofReal (Y z x)).sum := by
      have := (hperm.map fun z => ENNReal.ofReal (Y z x)).sum_eq
      rw [this]
      simp [hz0]
    have hV' : (Γ x).erase z ∈ V := hsub _ (hΓV x) _ (List.erase_sublist)
    have hlen : ((Γ x).erase z).length < (Γ x).length := by
      have := List.length_erase_of_mem hz
      have := List.length_pos_of_mem hz
      omega
    have h : (((Γ x).erase z).map fun z => ENNReal.ofReal (Y z x)).sum <
        ((Γ x).map fun z => ENNReal.ofReal (Y z x)).sum := hΓmin x _ hV' hlen
    rw [hsum] at h
    exact lt_irrefl _ h
  -- the sum along the selection
  let W : Ω → ℝ := fun x => ((Γ x).map fun z => Y z x).sum
  have hWnn : ∀ x, 0 ≤ W x := fun x => List.sum_nonneg fun a ha => by
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 ha
    exact hY0 z x
  have hsumW : ∀ x, (⨆ l ∈ V, (l.map fun z => ENNReal.ofReal (Y z x)).sum) = ENNReal.ofReal (W x)
    := by
    intro x
    rw [← hΓmax x]
    exact ofReal_list_sum (fun z => Y z x) _ fun z _ => hY0 z x
  have hWc : ∀ x, W x = -β⁻¹ * ((Γ x).map fun z => c z x).sum := by
    intro x
    rw [← sum_map_neg_mul β⁻¹ (fun z => c z x)]
    refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
    have h1 := hYc _ (hΓV x) z hz x
    have h2 := hpos x z hz
    rcases le_total (-(β⁻¹ * c z x)) 0 with h | h
    · rw [max_eq_right h] at h1
      exact absurd h2 (by rw [h1]; exact lt_irrefl _)
    · rw [max_eq_left h] at h1
      exact h1
  -- integrability and the tower property for the selected sums
  let Ls : Finset (List (ℤ × ℤ)) := hV.toFinset
  have hΓL : ∀ x, Γ x ∈ Ls := fun x => hV.mem_toFinset.2 (hΓV x)
  have hcF : ∀ l ∈ Ls, Integrable (fun x => (l.map fun z => c z x).sum) μ := fun l hl =>
    ChainBoxExcessAux.integrable_list_sum_map c l fun z hz => hc l (hV.mem_toFinset.1 hl) z hz
  have hEF : ∀ l ∈ Ls, Integrable (fun x => (l.map fun z => Ex z x).sum) μ := fun l hl =>
    ChainBoxExcessAux.integrable_list_sum_map Ex l fun z hz => hEx l (hV.mem_toFinset.1 hl) z hz
  have hcI : Integrable (fun x => ((Γ x).map fun z => c z x).sum) μ :=
    ChainBoxExcessAux.fibre_integrable Γ Ls hΓL hΓm (fun l x => (l.map fun z => c z x).sum) hcF
  have hceq : ∫ x, ((Γ x).map fun z => c z x).sum ∂μ = ∫ x, ((Γ x).map fun z => Ex z x).sum ∂μ := by
    rw [ChainBoxExcessAux.fibre_integral Γ Ls hΓL hΓm (fun l x => (l.map fun z => c z x).sum) hcF,
      ChainBoxExcessAux.fibre_integral Γ Ls hΓL hΓm (fun l x => (l.map fun z => Ex z x).sum) hEF]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlV : l ∈ V := hV.mem_toFinset.1 hl
    have hind : ∀ φ : ℤ × ℤ → Ω → ℝ, (∀ z ∈ l, Integrable (φ z) μ) →
        ∫ x, {y | Γ y = l}.indicator (fun x => (l.map fun z => φ z x).sum) x ∂μ =
          (l.map fun z => ∫ x, {y | Γ y = l}.indicator (φ z) x ∂μ).sum := by
      intro φ hφ
      rw [show (fun x => {y | Γ y = l}.indicator (fun x => (l.map fun z => φ z x).sum) x) =
          fun x => (l.map fun z => {y | Γ y = l}.indicator (φ z) x).sum from
        funext (indicator_list_sum_map _ φ l)]
      exact ChainBoxExcessAux.integral_list_sum_map (fun z x => {y | Γ y = l}.indicator (φ z) x) l
        fun z hz => (hφ z hz).indicator (hΓm l)
    rw [hind c fun z hz => hc l hlV z hz, hind Ex fun z hz => hEx l hlV z hz]
    refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
    have h := htow ({y | Γ y = l}.indicator (1 : Ω → ℝ)) (measurable_one.indicator (hΓm l))
      ⟨1, fun x => by by_cases hx : x ∈ {y | Γ y = l} <;> simp [Set.indicator, hx]⟩
      (fun x y => by
        have hmem : (mg x y ∈ {y | Γ y = l}) ↔ x ∈ {y | Γ y = l} := by
          change Γ _ = l ↔ Γ x = l
          rw [hΓloc x y]
        simp only [Set.indicator, hmem, Pi.one_apply]) l hlV z hz
    rw [indicator_one_mul, indicator_one_mul] at h
    exact h.symm
  -- the final estimate
  have hWint : Integrable W μ := by
    have : W = fun x => -β⁻¹ * ((Γ x).map fun z => c z x).sum := funext hWc
    rw [this]
    exact hcI.const_mul _
  have hWb : ∫ x, W x ∂μ ≤ C * (L + 1) := by
    have : W = fun x => -β⁻¹ * ((Γ x).map fun z => c z x).sum := funext hWc
    rw [this, integral_const_mul, hceq]
    obtain ⟨-, hlow⟩ := hch Γ hΓm hΓloc hΓV
    have hβinv : 0 ≤ β⁻¹ := inv_nonneg.2 hβ.le
    have h1 : -β⁻¹ * ∫ x, ((Γ x).map fun z => Ex z x).sum ∂μ ≤ -β⁻¹ * (-(β * C * (L + 1))) :=
      mul_le_mul_of_nonpos_left hlow (by linarith)
    have h2 : -β⁻¹ * (-(β * C * (L + 1))) = C * (L + 1) := by
      field_simp
    linarith
  calc ∫⁻ x, ⨆ l ∈ V, (l.map fun z => ENNReal.ofReal (Y z x)).sum ∂μ
      = ∫⁻ x, ENNReal.ofReal (W x) ∂μ := lintegral_congr hsumW
    _ = ENNReal.ofReal (∫ x, W x ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hWint (Eventually.of_forall hWnn)).symm
    _ ≤ ENNReal.ofReal (C * (L + 1)) := ENNReal.ofReal_le_ofReal hWb

end Core

end AhlbergHoffman.Strict.Improvement.CollectionAux
