/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntZeroSoft.Compact
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! Joint convergence from coercive hyperspace windows with summably controlled losses. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace FPPLattice

private theorem int_zero_soft_law_limsup {ι : Type*} [MeasurableSpace ι]
    (P : Measure ι)
    (E : ℕ → ι → intEpiSpace) (hE : ∀ j, Measurable (E j))
    (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j, (Ldisc j : Measure intEpiSpace) = P.map (E j))
    (hlim : Tendsto Ldisc atTop (𝓝 L))
    (U : ℕ → ι → EReal × EReal) (hU : ∀ j, Measurable (U j))
    (Vdisc : ℕ → ProbabilityMeasure (EReal × EReal))
    (hVdisc : ∀ j, (Vdisc j : Measure (EReal × EReal)) = P.map (U j))
    (K : Set (EReal × EReal)) (C : Set intEpiSpace) (hC : IsClosed C)
    (G : Set intEpiSpace) (η : ℝ≥0∞)
    (hgood : ∀ᶠ j in atTop, P (E j ⁻¹' Gᶜ) ≤ η)
    (A : ℕ → Set intEpiSpace)
    (hA : ∀ᶠ j in atTop, ∀ ω, U j ω ∈ K → E j ω ∈ G → E j ω ∈ A j)
    (hcluster : ∀ (φ : ℕ → ℕ) (x : ℕ → intEpiSpace) (y : intEpiSpace), StrictMono φ →
      (∀ j, x j ∈ A (φ j)) → Tendsto x atTop (𝓝 y) → y ∈ C)
    (hK : IsClosed K) :
    Filter.limsup (fun j => (Vdisc j : Measure (EReal × EReal)) K) atTop ≤
      (L : Measure intEpiSpace) C + η := by
  have hineq : ∀ᶠ j in atTop, (Vdisc j : Measure (EReal × EReal)) K ≤
      (Ldisc j : Measure intEpiSpace) (A j) + η := by
    filter_upwards [hgood, hA] with j hj hAj
    rw [hVdisc, Measure.map_apply (hU j) hK.measurableSet]
    have hsub : U j ⁻¹' K ⊆ E j ⁻¹' A j ∪ E j ⁻¹' Gᶜ := by
      intro ω hω
      by_cases hg : E j ω ∈ G
      · exact Or.inl (hAj ω hω hg)
      · exact Or.inr hg
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add ((Measure.le_map_apply (hE j).aemeasurable (A j)).trans_eq (congrArg
        (fun m : Measure intEpiSpace => m (A j)) (hmap j).symm)) hj))
  calc
    _ ≤ Filter.limsup (fun j => (Ldisc j : Measure intEpiSpace) (A j) + η) atTop :=
      limsup_le_limsup hineq
    _ = Filter.limsup (fun j => (Ldisc j : Measure intEpiSpace) (A j)) atTop + η :=
      limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ _ := add_le_add (int_limsup_measure_le_of_cluster Ldisc L hlim A hC hcluster) le_rfl

/-- Two soft objectives on the same epigraph converge jointly when their finite-point
coercivity bounds hold with arbitrarily high probability. -/
theorem int_zero_soft_joint_of_coercive {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → intEpiSpace) (hE : ∀ j, Measurable (E j))
    (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j, (Ldisc j : Measure intEpiSpace) = P.map (E j))
    (hlim : Tendsto Ldisc atTop (𝓝 L))
    (I J Y : Set ℝ) (hI : I.Nonempty) (hJ : J.Nonempty) (hY : Y.Nonempty) (γ M : ℝ)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (e f : ℕ → ℝ → ℝ)
    (he : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ x, |x| ≤ R j → |e j x| ≤ δ)
    (hf : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ x, |x| ≤ R j → |f j x| ≤ δ)
    (U : ℕ → Ω → EReal × EReal) (hU : ∀ j, Measurable (U j))
    (hUeq : ∀ᶠ j in atTop, ∀ ω, U j ω =
      (intZeroSoftRestricted (E j ω) (intZeroSoftCost I Y γ M) (R j) (e j),
       intZeroSoftRestricted (E j ω) (intZeroSoftCost J Y γ M) (R j) (f j)))
    (hgood : ∀ η : ℝ≥0∞, 0 < η → ∃ D₁ D₂ : ℝ, ∀ᶠ j in atTop,
      P (E j ⁻¹' {E₀ | intZeroSoftCoercive E₀ (intZeroSoftCost I Y γ M) D₁ ∧
        intZeroSoftCoercive E₀ (intZeroSoftCost J Y γ M) D₂}ᶜ) ≤ η) :
    ∃ (V : ProbabilityMeasure (EReal × EReal)) (Vdisc : ℕ → ProbabilityMeasure (EReal × EReal)),
      (V : Measure (EReal × EReal)) = (L : Measure intEpiSpace).map
        (fun E₀ => (intZeroSoftValue E₀ I Y hI hY γ M, intZeroSoftValue E₀ J Y hJ hY γ M)) ∧
      (∀ j, (Vdisc j : Measure (EReal × EReal)) = P.map (U j)) ∧ Tendsto Vdisc atTop (𝓝 V) := by
  let c₁ := intZeroSoftCost I Y γ M
  let c₂ := intZeroSoftCost J Y γ M
  have hc₁ := int_zero_softCost_continuous I Y γ M
  have hc₂ := int_zero_softCost_continuous J Y γ M
  let v (E₀ : intEpiSpace) := (intZeroSoftValue E₀ I Y hI hY γ M,
    intZeroSoftValue E₀ J Y hJ hY γ M)
  have hv : Measurable v := (int_zero_softValue_measurable I Y hI hY γ M).prodMk
    (int_zero_softValue_measurable J Y hJ hY γ M)
  let V : ProbabilityMeasure (EReal × EReal) := ⟨(L : Measure intEpiSpace).map v,
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).2 inferInstance⟩
  let Vdisc (j : ℕ) : ProbabilityMeasure (EReal × EReal) := ⟨P.map (U j),
    (Measure.isProbabilityMeasure_map_iff (hU j).aemeasurable).2 inferInstance⟩
  refine ⟨V, Vdisc, rfl, fun _ => rfl, ?_⟩
  apply tendsto_of_forall_isClosed_limsup_le'
  intro K hK
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη _
  obtain ⟨D₁, D₂, hG⟩ := hgood η (by exact_mod_cast hη)
  let G₁ := {E₀ | intZeroSoftCoercive E₀ c₁ D₁}
  let G₂ := {E₀ | intZeroSoftCoercive E₀ c₂ D₂}
  let G := G₁ ∩ G₂
  have hGc : IsClosed G := (int_zero_softCoercive_isClosed c₁ hc₁ D₁).inter
    (int_zero_softCoercive_isClosed c₂ hc₂ D₂)
  let reg (E₀ : intEpiSpace) := (intZeroSoftRegular c₁ D₁ E₀, intZeroSoftRegular c₂ D₂ E₀)
  have hreg : Continuous reg := (int_zero_softRegular_continuous c₁ hc₁ D₁).prodMk
    (int_zero_softRegular_continuous c₂ hc₂ D₂)
  let C := G ∩ reg ⁻¹' K
  have hC : IsClosed C := hGc.inter (hK.preimage hreg)
  let u (j : ℕ) (E₀ : intEpiSpace) :=
    (intZeroSoftRestricted E₀ c₁ (R j) (e j), intZeroSoftRestricted E₀ c₂ (R j) (f j))
  let A (j : ℕ) := G ∩ u j ⁻¹' K
  have hcluster (φ : ℕ → ℕ) (x : ℕ → intEpiSpace) (y : intEpiSpace) (hφ : StrictMono φ)
      (hx : ∀ j, x j ∈ A (φ j)) (hxy : Tendsto x atTop (𝓝 y)) : y ∈ C := by
    have hφ' := hφ.tendsto_atTop
    have hlim₁ := int_zero_softRestricted_tendsto c₁ hc₁ D₁ x y hxy
      (fun j => (hx j).1.1) (R ∘ φ) (hR.comp hφ') (e ∘ φ)
      (fun δ hδ => hφ'.eventually (he δ hδ))
    have hlim₂ := int_zero_softRestricted_tendsto c₂ hc₂ D₂ x y hxy
      (fun j => (hx j).1.2) (R ∘ φ) (hR.comp hφ') (f ∘ φ)
      (fun δ hδ => hφ'.eventually (hf δ hδ))
    exact ⟨hGc.mem_of_tendsto hxy (Eventually.of_forall fun j => (hx j).1),
      hK.mem_of_tendsto (hlim₁.prodMk_nhds hlim₂) (Eventually.of_forall fun j => (hx j).2)⟩
  have hA : ∀ᶠ j in atTop, ∀ ω, U j ω ∈ K → E j ω ∈ G → E j ω ∈ A j := by
    filter_upwards [hUeq] with j hj ω hw hg
    refine ⟨hg, ?_⟩
    change u j (E j ω) ∈ K
    rw [show u j (E j ω) = U j ω from (hj ω).symm]
    exact hw
  have hCV : (L : Measure intEpiSpace) C ≤ (V : Measure (EReal × EReal)) K := by
    change (L : Measure intEpiSpace) C ≤ ((L : Measure intEpiSpace).map v) K
    rw [Measure.map_apply hv hK.measurableSet]
    apply measure_mono
    intro E₀ h₀
    have h₁ := int_zero_softRegular_eq_value E₀ I Y hI hY γ M D₁ h₀.1.1
    have h₂ := int_zero_softRegular_eq_value E₀ J Y hJ hY γ M D₂ h₀.1.2
    have hr : reg E₀ = v E₀ := Prod.ext h₁ h₂
    change v E₀ ∈ K
    rw [← hr]
    exact h₀.2
  exact (int_zero_soft_law_limsup P E hE L Ldisc hmap hlim U hU Vdisc (fun _ => rfl)
    K C hC G η hG A hA hcluster hK).trans (add_le_add hCV le_rfl)

end FPPLattice
