/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimarySavingAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostAbsMeanAuxMeasure
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OneCapAuxProb
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawIndepDisjointAux

/-!
# Helpers for `primarySaving`: the prices in the master world

Source: Part V, Section 9.1.

* `link_ne_top_bot_ae`: a link is almost surely finite (`link_lt_top` and `link_negPart_mean`).
* `rowPrice_finite`, `crossingCost_le_min`: once the nodes `c_j, c_{j+1}` exist and the links of the
two rows are finite,
  `Z_j = β⁻¹ min(B_j, L₋, L₊) ≤ min(L₋ / β, L₊ / β)` (Part V, Section 9.1 and (9.3)).
* `mixture_integral`: the phase mixture of the bounded function of a link at the rows of the primary
path equals the
  phase mixture of the phase-zero links at column zero (`phasesLocality` with
  `completionWorld_law`), because
  the phases `a ↦ (c - a) mod q_s` permute the rows (Part V, Sections 8.1 and 9.1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.PrimarySavingAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### Finite links -/

/-- A measurable `EReal` variable with `X < ⊤` almost surely and `∫⁻ (-X)⁺ < ⊤` is almost surely
finite.
-/
theorem ereal_ne_top_bot_ae {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (X : Ω → EReal)
    (hX : Measurable X) (hlt : ∀ᵐ w ∂ν, X w < ⊤) (hneg : ∫⁻ w, (-(X w)).toENNReal ∂ν ≠ ⊤) :
    ∀ᵐ w ∂ν, X w ≠ ⊤ ∧ X w ≠ ⊥ := by
  have hG : Measurable (fun e : EReal => (-e).toENNReal) := by
    have hanti : Antitone (fun e : EReal => (-e).toENNReal) := fun e₁ e₂ h =>
      EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 h)
    exact hanti.measurable
  have h2 : ∀ᵐ w ∂ν, (-(X w)).toENNReal < ⊤ := ae_lt_top (hG.comp hX) hneg
  filter_upwards [hlt, h2] with w hw1 hw2
  refine ⟨hw1.ne, fun hbot => ?_⟩
  rw [hbot] at hw2
  simp at hw2

/-! ### The prices of the two rows and the column -/

/-- With both nodes present and a finite link, the row price is a finite real. -/
theorem rowPrice_finite (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (upper : Bool)
    (x : World π.U BlockLabel) {gj wj gj' wj' : ℤ}
    (h1 : primaryNode π L φ j x = some (gj, wj)) (h2 : primaryNode π L φ (j + 1) x = some (gj',
      wj'))
    (hl : link π φ j (primaryRow j upper) (completionWorld π L .primary x) ≠ ⊤)
    (hl' : link π φ j (primaryRow j upper) (completionWorld π L .primary x) ≠ ⊥) :
    rowPrice π L φ j upper x ≠ ⊤ ∧ rowPrice π L φ j upper x ≠ ⊥ := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, link π φ j (primaryRow j upper) (completionWorld π L .primary x) = ℓ :=
    ⟨_, (EReal.coe_toReal hl hl').symm⟩
  simp only [rowPrice, h1, h2, hℓ]
  rw [← EReal.coe_add, ← EReal.coe_add]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- The price of the forward portion of `G` is never `⊥`. -/
theorem longPrice_ne_bot (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (x : World π.U BlockLabel) :
    longPrice π L φ j x ≠ ⊥ := by
  unfold longPrice
  split
  · exact EReal.coe_ne_bot _
  · simp

/-- Once both nodes exist and the links of the two rows are finite, `Z_j ≤ min (L₋ / β, L₊ / β)`
(Part V, Section 9.1 and (9.3)).
-/
theorem crossingCost_le_min (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (x : World π.U BlockLabel)
    (hβ : 0 < π.value) {gj wj gj' wj' : ℤ}
    (h1 : primaryNode π L φ j x = some (gj, wj)) (h2 : primaryNode π L φ (j + 1) x = some (gj',
      wj'))
    (hl : ∀ upper : Bool, link π φ j (primaryRow j upper) (completionWorld π L .primary x) ≠ ⊤ ∧
      link π φ j (primaryRow j upper) (completionWorld π L .primary x) ≠ ⊥) :
    crossingCost π L φ j x ≤
      min ((rowPrice π L φ j false x).toReal / π.value) ((rowPrice π L φ j true x).toReal /
        π.value) := by
  have hf := rowPrice_finite π L φ j false x h1 h2 (hl false).1 (hl false).2
  have ht := rowPrice_finite π L φ j true x h1 h2 (hl true).1 (hl true).2
  have key := PrimarySavingAux.toReal_min3_le (longPrice_ne_bot π L φ j x) hf.1 hf.2 ht.1 ht.2
  have e : crossingCost π L φ j x =
      (min (longPrice π L φ j x) (min (rowPrice π L φ j false x) (rowPrice π L φ j true x))).toReal
        /
        π.value := rfl
  rw [e]
  exact le_min (div_le_div_of_nonneg_right (key.trans (min_le_left _ _)) hβ.le)
    (div_le_div_of_nonneg_right (key.trans (min_le_right _ _)) hβ.le)

/-- The row price is the grid-world price of the primary completion. -/
theorem rowPrice_eq_gRow (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (upper : Bool)
    (x : World π.U BlockLabel) :
    rowPrice π L φ j upper x = CrossingCostLocalAux.gRow π φ j upper (completionWorld π L .primary
      x) := rfl

/-- The normalized row price is measurable in the master world. -/
theorem measurable_rowPrice (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (upper : Bool)
    (hmp : MeasurePreserving (completionWorld π L .primary) (worldLaw P π.U BlockLabel)
      (worldLaw P π.U (Bool × ℤ))) :
    Measurable (fun x => (rowPrice π L φ j upper x).toReal / π.value) := by
  have := (CrossingCostAbsMeanAux.measurable_gRow π φ j upper).comp hmp.measurable
  exact (this.ereal_toReal).div_const _

/-! ### The phase mixture -/

/-- The phase mixture of a bounded function of the link at the rows of the primary path: the phases
permute the rows,
so the sum over the phases `a < q_s` of `∫ G (X_{a}/β)` for `X_a` the link of columns `j,
  j+1` at the row `primaryRow j u`
equals the sum over the rows `h < q_s` of the phase-zero links at column zero (Part V,
  Section 8.1). -/
theorem mixture_integral (π : RoadPair P g n) (L : ℕ) (j : ℤ) {q_s : ℕ} (hq0 : 0 < q_s) (β : ℝ) (u :
Bool)
    (G : ℝ → ℝ) (hG : Measurable G)
    (hmp : MeasurePreserving (completionWorld π L .primary) (worldLaw P π.U BlockLabel)
      (worldLaw P π.U (Bool × ℤ)))
    (hlinkmeas : ∀ (φ : ℝ) (j k : ℤ), Measurable (link π φ j k))
    (hlaw : ∀ a j k : ℤ, 0 ≤ a → a < (q_s : ℤ) →
      (worldLaw P π.U (Bool × ℤ)).map (link π ((a : ℝ) * rowSpacing g) j k) =
        (worldLaw P π.U (Bool × ℤ)).map (link π 0 0 ((k - 8000 * j - a) % (q_s : ℤ)))) :
    ∑ a ∈ Finset.range q_s, ∫ x, G ((link π ((a : ℝ) * rowSpacing g) j (primaryRow j u)
        (completionWorld π L .primary x)).toReal / β) ∂(worldLaw P π.U BlockLabel) =
      ∑ h ∈ Finset.range q_s, ∫ w, G ((link π 0 0 (h : ℤ) w).toReal / β) ∂(worldLaw P π.U (Bool ×
      ℤ)) := by
  set ν := worldLaw P π.U (Bool × ℤ) with hν
  have hG' : Measurable (fun e : EReal => G (e.toReal / β)) :=
    hG.comp (measurable_ereal_toReal.div_const β)
  -- one phase
  obtain ⟨cu, hcu⟩ : ∃ cu : ℤ, cu = if u then 4500 else 3500 := ⟨_, rfl⟩
  set Φ0 : ℤ → ℝ := fun k => ∫ w, G ((link π 0 0 k w).toReal / β) ∂ν with hΦ0
  have hone : ∀ a ∈ Finset.range q_s,
      ∫ x, G ((link π ((a : ℝ) * rowSpacing g) j (primaryRow j u)
        (completionWorld π L .primary x)).toReal / β) ∂(worldLaw P π.U BlockLabel) =
      Φ0 ((cu - (a : ℤ)) % (q_s : ℤ)) := by
    intro a ha
    have ha' : a < q_s := Finset.mem_range.1 ha
    have hΦ : Measurable (fun w => G ((link π ((a : ℝ) * rowSpacing g) j (primaryRow j u) w).toReal
    / β)) :=
      hG'.comp (hlinkmeas _ _ _)
    have e1 : ∫ x, G ((link π ((a : ℝ) * rowSpacing g) j (primaryRow j u)
        (completionWorld π L .primary x)).toReal / β) ∂(worldLaw P π.U BlockLabel) =
        ∫ w, G ((link π ((a : ℝ) * rowSpacing g) j (primaryRow j u) w).toReal / β) ∂ν := by
      have := integral_map (μ := worldLaw P π.U BlockLabel) hmp.measurable.aemeasurable
        (f := fun w => G ((link π ((a : ℝ) * rowSpacing g) j (primaryRow j u) w).toReal / β))
        (by rw [hmp.map_eq]; exact hΦ.aestronglyMeasurable)
      rw [hmp.map_eq] at this
      exact this.symm
    have e2 : ∫ w, G ((link π ((a : ℝ) * rowSpacing g) j (primaryRow j u) w).toReal / β) ∂ν =
        ∫ e, G (e.toReal / β) ∂(ν.map (link π ((a : ℝ) * rowSpacing g) j (primaryRow j u))) := by
      rw [integral_map (hlinkmeas _ _ _).aemeasurable hG'.aestronglyMeasurable]
    have hlaw' := hlaw (a : ℤ) j (primaryRow j u) (Int.natCast_nonneg a) (by exact_mod_cast ha')
    rw [Int.cast_natCast] at hlaw'
    have hk : primaryRow j u - 8000 * j - (a : ℤ) = cu - (a : ℤ) := by
      rw [hcu]
      unfold primaryRow
      ring
    rw [hk] at hlaw'
    have e3 : ∫ e, G (e.toReal / β) ∂(ν.map (link π 0 0 ((cu - (a : ℤ)) % (q_s : ℤ)))) =
        Φ0 ((cu - (a : ℤ)) % (q_s : ℤ)) := by
      rw [integral_map (hlinkmeas _ _ _).aemeasurable hG'.aestronglyMeasurable]
    rw [e1, e2, hlaw', e3]
  rw [Finset.sum_congr rfl hone]
  exact sum_range_emod hq0 cu Φ0

end AhlbergHoffman.Strict.Improvement.PrimarySavingAux
