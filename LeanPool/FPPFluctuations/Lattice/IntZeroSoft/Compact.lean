/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntZeroSoft.Values
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith

/-! Compactification of coercive soft objectives and convergence of restricted infima. -/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace FPPLattice

/-- A size function on finite triples whose sublevels lie in compact boxes. -/
@[expose] def intZeroSoftSize (p : ℝ × ℝ × ℝ) : ℝ :=
  |p.1| + |p.2.1| + |p.2.2|

private theorem int_zero_softSize_continuous : Continuous intZeroSoftSize :=
  (continuous_fst.abs.add (continuous_fst.comp continuous_snd).abs).add
    (continuous_snd.comp continuous_snd).abs

/-- A lower bound on every finite triple in the epigraph. -/
@[expose] def intZeroSoftCoercive (E : intEpiSpace) (cost : ℝ × ℝ × ℝ → ℝ) (D : ℝ) : Prop :=
  ∀ p : ℝ × ℝ × ℝ, intEpiReach E p.1 p.2.1 p.2.2 → intZeroSoftSize p - D ≤ cost p

theorem int_zero_softCoercive_isClosed (cost : ℝ × ℝ × ℝ → ℝ) (hc : Continuous cost) (D : ℝ) :
    IsClosed {E : intEpiSpace | intZeroSoftCoercive E cost D} := by
  let U := {p | cost p < intZeroSoftSize p - D}
  have hU : IsOpen U := isOpen_lt hc (int_zero_softSize_continuous.sub continuous_const)
  let f : ℝ × ℝ × ℝ → OnePoint (ℝ × ℝ × ℝ) := (↑)
  have heq : {E : intEpiSpace | intZeroSoftCoercive E cost D}ᶜ =
      {E : intEpiSpace | ((E : Set (OnePoint (ℝ × ℝ × ℝ))) ∩ f '' U).Nonempty} := by
    ext E
    change (¬ intZeroSoftCoercive E cost D) ↔ _
    unfold intZeroSoftCoercive
    push Not
    constructor
    · rintro ⟨p, hp, hc⟩
      exact ⟨f p, hp, p, hc, rfl⟩
    · rintro ⟨_, hp, p, hc, rfl⟩
      exact ⟨p, hp, hc⟩
  rw [← isOpen_compl_iff, heq]
  exact NonemptyCompacts.isOpen_inter_nonempty_of_isOpen (OnePoint.isOpen_image_coe.mpr hU)

private noncomputable def intZeroSoftRegularCost (cost : ℝ × ℝ × ℝ → ℝ) (D : ℝ) :
    OnePoint (ℝ × ℝ × ℝ) → EReal :=
  OnePoint.rec ⊤ (fun p => (max (cost p) (intZeroSoftSize p - D) : ℝ))

private theorem int_zero_softRegularCost_continuous (cost : ℝ × ℝ × ℝ → ℝ)
    (hc : Continuous cost) (D : ℝ) :
    Continuous (intZeroSoftRegularCost cost D) := by
  apply (OnePoint.continuous_iff _).2
  constructor
  · change Tendsto _ _ (𝓝 (⊤ : EReal))
    apply EReal.tendsto_nhds_top_iff_real.2
    intro b
    let T := Icc (-(b + D)) (b + D) ×ˢ
      (Icc (-(b + D)) (b + D) ×ˢ Icc (-(b + D)) (b + D))
    have hT : IsCompact T := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hTc : IsClosed T := isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
    filter_upwards [hT.compl_mem_coclosedCompact_of_isClosed hTc] with p hp
    change (b : EReal) < (↑(max (cost p) (intZeroSoftSize p - D)) : EReal)
    apply EReal.coe_lt_coe_iff.mpr
    apply lt_max_of_lt_right
    by_contra! hle
    apply hp
    change _ ∧ _ ∧ _
    have hs : |p.1| + |p.2.1| + |p.2.2| ≤ b + D := by
      unfold intZeroSoftSize at hle
      linarith only [hle]
    exact ⟨abs_le.mp (by linarith only [hs, abs_nonneg p.2.1, abs_nonneg p.2.2]),
      abs_le.mp (by linarith only [hs, abs_nonneg p.1, abs_nonneg p.2.2]),
      abs_le.mp (by linarith only [hs, abs_nonneg p.1, abs_nonneg p.2.1])⟩
  · exact continuous_coe_real_ereal.comp
      (hc.max (int_zero_softSize_continuous.sub continuous_const))

/-- The soft infimum with a coercive floor added to the objective. -/
noncomputable def intZeroSoftRegular (cost : ℝ × ℝ × ℝ → ℝ) (D : ℝ) (E : intEpiSpace) : EReal :=
  sInf (intZeroSoftRegularCost cost D '' (E : Set (OnePoint (ℝ × ℝ × ℝ))))

theorem int_zero_softRegular_continuous (cost : ℝ × ℝ × ℝ → ℝ) (hc : Continuous cost) (D : ℝ) :
    Continuous (intZeroSoftRegular cost D) := by
  let f := intZeroSoftRegularCost cost D
  have hf : Continuous f := int_zero_softRegularCost_continuous cost hc D
  refine OrderTopology.continuous_iff.2 fun a => And.symm ⟨?_, ?_⟩
  · have heq : {E : intEpiSpace | intZeroSoftRegular cost D E < a} =
        {E : intEpiSpace | ((E : Set (OnePoint (ℝ × ℝ × ℝ))) ∩ f ⁻¹' Iio a).Nonempty} := by
      ext E
      change sInf (f '' (E : Set (OnePoint (ℝ × ℝ × ℝ)))) < a ↔ _
      rw [sInf_lt_iff]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, hpa⟩
        exact ⟨p, hp, hpa⟩
      · rintro ⟨p, hp, hpa⟩
        exact ⟨f p, ⟨p, hp, rfl⟩, hpa⟩
    change IsOpen {E | intZeroSoftRegular cost D E < a}
    rw [heq]
    exact NonemptyCompacts.isOpen_inter_nonempty_of_isOpen (isOpen_Iio.preimage hf)
  · have heq : {E : intEpiSpace | a < intZeroSoftRegular cost D E} =
        {E : intEpiSpace | (E : Set (OnePoint (ℝ × ℝ × ℝ))) ⊆ f ⁻¹' Ioi a} := by
      ext E
      change a < sInf (f '' (E : Set (OnePoint (ℝ × ℝ × ℝ)))) ↔ _
      exact E.isCompact.lt_sInf_iff_of_continuous E.nonempty hf.continuousOn a
    change IsOpen {E | a < intZeroSoftRegular cost D E}
    rw [heq]
    exact NonemptyCompacts.isOpen_subsets_of_isOpen (isOpen_Ioi.preimage hf)

private theorem int_zero_softRegular_lt_iff (E : intEpiSpace)
    (cost : ℝ × ℝ × ℝ → ℝ) (D : ℝ) (a : EReal) (hD : intZeroSoftCoercive E cost D) :
    intZeroSoftRegular cost D E < a ↔
      ∃ p : ℝ × ℝ × ℝ, intEpiReach E p.1 p.2.1 p.2.2 ∧ (cost p : EReal) < a := by
  unfold intZeroSoftRegular
  rw [sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hlt⟩
    induction p using OnePoint.rec with
    | infty => exact (not_top_lt hlt).elim
    | coe p =>
      change (↑(max (cost p) (intZeroSoftSize p - D)) : EReal) < a at hlt
      exact ⟨p, hp, (EReal.coe_le_coe_iff.mpr (le_max_left _ _)).trans_lt hlt⟩
  · rintro ⟨p, hp, hlt⟩
    refine ⟨_, ⟨(p : OnePoint (ℝ × ℝ × ℝ)), hp, rfl⟩, ?_⟩
    change (↑(max (cost p) (intZeroSoftSize p - D)) : EReal) < a
    rwa [max_eq_left (hD p hp)]

theorem int_zero_softRegular_eq_value (E : intEpiSpace)
    (I Y : Set ℝ) (hI : I.Nonempty) (hY : Y.Nonempty) (γ M D : ℝ)
    (hD : intZeroSoftCoercive E (intZeroSoftCost I Y γ M) D) :
    intZeroSoftRegular (intZeroSoftCost I Y γ M) D E = intZeroSoftValue E I Y hI hY γ M := by
  have heq (a : EReal) : intZeroSoftRegular (intZeroSoftCost I Y γ M) D E < a ↔
      intZeroSoftValue E I Y hI hY γ M < a := by
    rw [int_zero_softRegular_lt_iff _ _ _ _ hD, int_zero_softValue_lt_iff]
  exact le_antisymm (le_of_not_gt fun h => (lt_irrefl _ ((heq _).2 h)))
    (le_of_not_gt fun h => (lt_irrefl _ ((heq _).1 h)))

/-- Restrict entrances to a radius and add a finite entrance-dependent perturbation. -/
@[expose] noncomputable def intZeroSoftRestricted (E : intEpiSpace) (cost : ℝ × ℝ × ℝ → ℝ)
    (R : ℝ) (e : ℝ → ℝ) : EReal :=
  sInf {c | ∃ p : ℝ × ℝ × ℝ, intEpiReach E p.1 p.2.1 p.2.2 ∧ |p.1| ≤ R ∧
    c = ((cost p + e p.1 : ℝ) : EReal)}

private theorem int_zero_softRestricted_lt_iff (E : intEpiSpace)
    (cost : ℝ × ℝ × ℝ → ℝ) (R : ℝ) (e : ℝ → ℝ) (a : EReal) :
    intZeroSoftRestricted E cost R e < a ↔
      ∃ p : ℝ × ℝ × ℝ, intEpiReach E p.1 p.2.1 p.2.2 ∧ |p.1| ≤ R ∧
        ((cost p + e p.1 : ℝ) : EReal) < a := by
  rw [intZeroSoftRestricted, sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨p, hp, hR, rfl⟩, hlt⟩
    exact ⟨p, hp, hR, hlt⟩
  · rintro ⟨p, hp, hR, hlt⟩
    exact ⟨_, ⟨p, hp, hR, rfl⟩, hlt⟩

/-- Along a common coercivity class, diverging cutoffs and uniformly vanishing
perturbations preserve the limit of the soft infima. -/
theorem int_zero_softRestricted_tendsto
    (cost : ℝ × ℝ × ℝ → ℝ) (hc : Continuous cost) (D : ℝ)
    (E : ℕ → intEpiSpace) (E₀ : intEpiSpace) (hE : Tendsto E atTop (𝓝 E₀))
    (hco : ∀ j, intZeroSoftCoercive (E j) cost D)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (e : ℕ → ℝ → ℝ)
    (he : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ x, |x| ≤ R j → |e j x| ≤ δ) :
    Tendsto (fun j => intZeroSoftRestricted (E j) cost (R j) (e j)) atTop
      (𝓝 (intZeroSoftRegular cost D E₀)) := by
  have hlim := ((int_zero_softRegular_continuous cost hc D).tendsto E₀).comp hE
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨b, hab, hb⟩ := EReal.exists_rat_btwn_of_lt ha
    obtain ⟨c, hbc, hc'⟩ := EReal.exists_rat_btwn_of_lt hb
    have hδ : 0 < (c : ℝ) - (b : ℝ) := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hbc)
    filter_upwards [(tendsto_order.1 hlim).1 _ hc', he _ hδ] with j hj hpert
    apply hab.trans_le
    by_contra! hlt
    obtain ⟨p, hp, hpR, hpc⟩ := (int_zero_softRestricted_lt_iff _ _ _ _ _).1 hlt
    have hcost : cost p < (c : ℝ) := by
      have hh := (abs_le.mp (hpert p.1 hpR)).1
      have hh' := EReal.coe_lt_coe_iff.mp hpc
      linarith only [hh, hh']
    exact hj.not_gt ((int_zero_softRegular_lt_iff _ _ _ _ (hco j)).2
      ⟨p, hp, EReal.coe_lt_coe_iff.mpr hcost⟩)
  · intro a ha
    obtain ⟨b, hb, hba⟩ := EReal.exists_rat_btwn_of_lt ha
    obtain ⟨c, hbc, hca⟩ := EReal.exists_rat_btwn_of_lt hba
    have hδ : 0 < (c : ℝ) - (b : ℝ) := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hbc)
    filter_upwards [(tendsto_order.1 hlim).2 _ hb, he _ hδ,
      hR.eventually_ge_atTop ((b : ℝ) + D)] with j hj hpert hrad
    obtain ⟨p, hp, hpc⟩ := (int_zero_softRegular_lt_iff _ _ _ _ (hco j)).1 hj
    have hreal := EReal.coe_lt_coe_iff.mp hpc
    have hbound := hco j p hp
    have hpR : |p.1| ≤ R j := by
      unfold intZeroSoftSize at hbound
      linarith only [hbound, hreal, hrad, abs_nonneg p.2.1, abs_nonneg p.2.2]
    have hcost : cost p + e j p.1 < (c : ℝ) := by
      have hh := (abs_le.mp (hpert p.1 hpR)).2
      linarith only [hh, hreal]
    exact ((int_zero_softRestricted_lt_iff _ _ _ _ _).2
      ⟨p, hp, hpR, EReal.coe_lt_coe_iff.mpr hcost⟩).trans hca

end FPPLattice
