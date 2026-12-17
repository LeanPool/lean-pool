/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositeLowerQuadrant
public import LeanPool.NoisyCubicShell.U1.CubicSelectedThermalTranslation

/-! # Cubic Opposite Lower Quadrant Law -/

@[expose] public section

namespace U1.N5
open Finset Submodule U1.Chi U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Both finite spans use the same element of the ambient rational-function field. -/
def oppositeLowerQuadrantSpanEquiv (R : ℕ) :
    ↥(GroundSpan (puncturePacket (quadrantSites (2 * R)))) ≃ₗ[F₂] ↥(lowerPanelSpan R)
    where
  toFun x := ⟨x.val, (oppositeLowerQuadrantSpan R).le x.property⟩
  invFun x := ⟨x.val, (oppositeLowerQuadrantSpan R).ge x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Actual finite packet characters and normalized lower-panel characters agree on the labels.
-/
def oppositeLowerQuadrantDualEquiv (R : ℕ) :
    CubicGroundDual (puncturePacket (quadrantSites (2 * R))) ≃ₗ[F₂] LowerPanelDual R :=
  LinearEquiv.arrowCongr (oppositeLowerQuadrantSpanEquiv R) (LinearEquiv.refl F₂ F₂)

theorem oppositeLowerQuadrantDualEquiv_read (R : ℕ)
    (f : CubicGroundDual (puncturePacket (quadrantSites (2 * R)))) (q : RF)
    (hq : q ∈ lowerPanelSpan R) :
    oppositeLowerQuadrantDualEquiv R f ⟨q, hq⟩ =
      cubicHaarExtend (puncturePacket (quadrantSites (2 * R))) f q :=
  (cubicHaarExtend_subtype _ f ⟨q, (oppositeLowerQuadrantSpan R).ge hq⟩).symm

theorem oppositeLowerQuadrantDualEquiv_symm_read (R : ℕ) (f : LowerPanelDual R) (q : RF)
    (hq : q ∈ lowerPanelSpan R) :
    cubicHaarExtend (puncturePacket (quadrantSites (2 * R)))
        ((oppositeLowerQuadrantDualEquiv R).symm f) q =
      f ⟨q, hq⟩ :=
  by rw [← oppositeLowerQuadrantDualEquiv_read R _ q hq, LinearEquiv.apply_symm_apply]

theorem oppositeLowerQuadrantDualEquiv_site (R : ℕ)
    (f : CubicGroundDual (puncturePacket (quadrantSites (2 * R))))
    (i : OppositePanelIndex R) :
    oppositeLowerQuadrantDualEquiv R f
        ⟨oppositePanelNormalizedLabel R (lowerPanelSite R i.1 i.2),
          subset_span (Set.mem_range_self i)⟩ =
      cubicHaarExtend (puncturePacket (quadrantSites (2 * R))) f
        (siteM (oppositeLowerQuadrantEquiv R i).val) :=
  by
  calc
    _ =
        cubicHaarExtend (puncturePacket (quadrantSites (2 * R))) f
          (oppositePanelNormalizedLabel R (lowerPanelSite R i.1 i.2)) :=
      oppositeLowerQuadrantDualEquiv_read R f _ _
    _ = _ := by rw [oppositeLowerRelativeSite_normalized, oppositeLowerQuadrantEquiv_val]

theorem oppositeLowerQuadrantHaarMass (R : ℕ) (f : LowerPanelDual R) :
    cubicHaarMass (puncturePacket (quadrantSites (2 * R)))
        ((oppositeLowerQuadrantDualEquiv R).symm f) =
      1 / (Nat.card (LowerPanelDual R) : ℝ) :=
  by
  rw [cubicHaarMass, ← Nat.card_eq_fintype_card,
    Nat.card_congr (oppositeLowerQuadrantDualEquiv R).toEquiv]

/-- The complete lower heat word is translated and reindexed as one joint packet. -/
theorem oppositeLowerQuadrantThermal (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (h : ↥(puncturePacket (quadrantSites (2 * R))) → Bit) :
    selectedThermalAtom u hu hs (fun i : OppositePanelIndex R => lowerPanelSite R i.1 i.2)
        (h ∘ oppositeLowerQuadrantEquiv R) =
      selectedThermalAtom u hu hs Subtype.val h :=
  by
  classical
  let e := oppositeLowerQuadrantEquiv R
  let q : ↥(puncturePacket (quadrantSites (2 * R))) → Site := Subtype.val
  have ht :
    (fun i : OppositePanelIndex R => q (e i) + lowerPanelCorner R) = fun i =>
      lowerPanelSite R i.1 i.2 :=
    funext (oppositeLowerRelativeSite_translate R)
  have hh := selectedThermalAtom_translate u hu hs (q ∘ e) (lowerPanelCorner R) (h ∘ e)
  change selectedThermalAtom u hu hs (fun i => q (e i) + lowerPanelCorner R) (h ∘ e) = _ at hh
  rw [ht] at hh
  refine hh.trans ?_
  have hp := selectedThermalAtom_pullback u hu hs q e (fun v => if v = h ∘ e then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at hp
  classical
  have he (w : ↥(puncturePacket (quadrantSites (2 * R))) → Bit) : w ∘ e = h ∘ e ↔ w = h :=
    e.surjective.injective_comp_right.eq_iff
  simp only [he, sum_ite_eq', mem_univ, ite_true] at hp
  exact hp

/-- Reindexing the BSC word on the actual punctured lower grid preserves every product weight.
-/
theorem oppositePuncturedLowerQuadrantDetector (R : ℕ) (δ : ℝ)
    (a : ↥(quadrantSites (2 * R)) → Bool) :
    physicalDetectorMass δ (a ∘ oppositePuncturedLowerQuadrantEquiv R) =
      physicalDetectorMass δ a :=
  by
  unfold physicalDetectorMass
  exact Fintype.prod_equiv (oppositePuncturedLowerQuadrantEquiv R) _ _ (fun _ => rfl)

/--
The full lower detector splits into the punctured native product and the single corner BSC. -/
theorem oppositeLowerQuadrantDetector (R : ℕ) (δ : ℝ) (a : OppositePanelIndex R → Bool) :
    physicalDetectorMass δ a =
      physicalDetectorMass δ
          (a ∘ Subtype.val ∘ (oppositePuncturedLowerQuadrantEquiv R).symm) *
        bsc δ (a (0, 0)) :=
  by
  classical
  let p (i : OppositePanelIndex R) := 0 < i.1.val + i.2.val
  let e := Equiv.sumCompl p
  have h0 (i : { i : OppositePanelIndex R // ¬p i }) : i.val = (0, 0) :=
    by
    have hi := i.property
    change ¬0 < i.val.1.val + i.val.2.val at hi
    apply Prod.ext
    · apply Fin.ext
      change i.val.1.val = 0
      omega
    · apply Fin.ext
      change i.val.2.val = 0
      omega
  let : Unique { i : OppositePanelIndex R // ¬p i } :=
    ⟨⟨(0, 0), by simp [p]⟩, fun i => Subtype.ext (h0 i)⟩
  let f (i : OppositePanelIndex R) := bsc δ (a i)
  let d (i : ↥(quadrantSites (2 * R))) :=
    a ((oppositePuncturedLowerQuadrantEquiv R).symm i).val
  change (∏ i, f i) = physicalDetectorMass δ d * f (0, 0)
  rw [← Fintype.prod_equiv e (f ∘ e) f (fun _ => rfl), Fintype.prod_sum_type]
  congr 1
  · exact
      (Fintype.prod_equiv (oppositePuncturedLowerQuadrantEquiv R) _ _
            (fun i =>
              by
              change f i.val = bsc δ (d (oppositePuncturedLowerQuadrantEquiv R i))
              simp [d, f])).trans
        rfl
  · rw [Fintype.prod_unique]
    rfl

end
end U1.N5
