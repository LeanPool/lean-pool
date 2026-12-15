/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntEpigraph.Geometry
public import Mathlib.MeasureTheory.Measure.Prod
import LeanPool.FPPFluctuations.Lattice.IntEpiProps
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Compact projection and Fubini for the two-layer matching argument in
intrinsic.tex, line 507. -/

public section

open Filter MeasureTheory Set

namespace FPPLattice

private theorem int_isClosed_zero_match_window
    (I J K : Set ℝ) (hI : IsCompact I) (hJ : IsCompact J) (hK : IsCompact K) (γ : ℝ) :
    IsClosed {E : intEpiSpace × intEpiSpace | ∃ x ∈ I, ∃ y ∈ J, ∃ z ∈ K,
      intEpiReach E.1 x y (γ * (y - x)) ∧ intEpiReach E.2 y z (γ * (z - y))} := by
  let W := I ×ˢ (J ×ˢ K)
  let : CompactSpace W := isCompact_iff_compactSpace.mp (hI.prod (hJ.prod hK))
  let X := (intEpiSpace × intEpiSpace) × W
  let x (p : X) : ℝ := p.2.val.1
  let y (p : X) : ℝ := p.2.val.2.1
  let z (p : X) : ℝ := p.2.val.2.2
  have hw : Continuous (fun p : X => p.2.val) := continuous_subtype_val.comp continuous_snd
  have hx : Continuous x := continuous_fst.comp hw
  have hy : Continuous y := continuous_fst.comp (continuous_snd.comp hw)
  have hz : Continuous z := continuous_snd.comp (continuous_snd.comp hw)
  let left (p : X) : intEpiSpace × OnePoint (ℝ × ℝ × ℝ) :=
    (p.1.1, ↑((x p, y p, γ * (y p - x p)) : ℝ × ℝ × ℝ))
  let right (p : X) : intEpiSpace × OnePoint (ℝ × ℝ × ℝ) :=
    (p.1.2, ↑((y p, z p, γ * (z p - y p)) : ℝ × ℝ × ℝ))
  have hl : Continuous left := (continuous_fst.comp continuous_fst).prodMk
    (OnePoint.continuous_coe.comp (hx.prodMk (hy.prodMk (continuous_const.mul (hy.sub hx)))))
  have hr : Continuous right := (continuous_snd.comp continuous_fst).prodMk
    (OnePoint.continuous_coe.comp (hy.prodMk (hz.prodMk (continuous_const.mul (hz.sub hy)))))
  let S : Set X := {p | intEpiReach p.1.1 (x p) (y p) (γ * (y p - x p)) ∧
    intEpiReach p.1.2 (y p) (z p) (γ * (z p - y p))}
  have hS : IsClosed S :=
    (int_isClosed_epiIncidence.preimage hl).inter (int_isClosed_epiIncidence.preimage hr)
  have heq : Prod.fst '' S = {E : intEpiSpace × intEpiSpace |
      ∃ x ∈ I, ∃ y ∈ J, ∃ z ∈ K,
        intEpiReach E.1 x y (γ * (y - x)) ∧ intEpiReach E.2 y z (γ * (z - y))} := by
    ext E
    constructor
    · rintro ⟨⟨E, ⟨⟨a, b, c⟩, ha, hb, hc⟩⟩, h, rfl⟩
      exact ⟨a, ha, b, hb, c, hc, h⟩
    · rintro ⟨a, ha, b, hb, c, hc, h⟩
      exact ⟨(E, ⟨(a, b, c), ha, hb, hc⟩), h, rfl⟩
  rw [← heq]
  exact isClosedMap_fst_of_compactSpace S hS

/-- A compact-window match is null when the first terminal projection in the window
is almost surely finite and every fixed starting point in the second layer is null. -/
theorem int_ae_no_zero_match_in_windows
    (P Q : Measure intEpiSpace) [SFinite Q]
    (I J K : Set ℝ) (hI : IsCompact I) (hJ : IsCompact J) (hK : IsCompact K) (γ : ℝ)
    (hfinite : ∀ᵐ E ∂P, {y ∈ J | ∃ x ∈ I, intEpiReach E x y (γ * (y - x))}.Finite)
    (hnull : ∀ y : ℝ, Q {E : intEpiSpace | ∃ z ∈ K, intEpiReach E y z (γ * (z - y))} = 0) :
    ∀ᵐ E ∂(P.prod Q), ∀ x ∈ I, ∀ y ∈ J, ∀ z ∈ K,
      ¬ (intEpiReach E.1 x y (γ * (y - x)) ∧ intEpiReach E.2 y z (γ * (z - y))) := by
  classical
  let M := {E : intEpiSpace × intEpiSpace | ∃ x ∈ I, ∃ y ∈ J, ∃ z ∈ K,
    intEpiReach E.1 x y (γ * (y - x)) ∧ intEpiReach E.2 y z (γ * (z - y))}
  have hM : MeasurableSet M := (int_isClosed_zero_match_window I J K hI hJ hK γ).measurableSet
  have hae : ∀ᵐ E ∂(P.prod Q), E ∈ Mᶜ := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem hM.compl).mpr
    filter_upwards [hfinite] with E hE
    let T := {y ∈ J | ∃ x ∈ I, intEpiReach E x y (γ * (y - x))}
    let : Finite T := hE.to_subtype
    apply ae_iff.mpr
    refine measure_mono_null (t := ⋃ y : T,
      {F : intEpiSpace | ∃ z ∈ K, intEpiReach F y z (γ * (z - y))}) ?_
      (measure_iUnion_null fun y => hnull y)
    intro F hF
    have hm : (E, F) ∈ M := not_not.mp hF
    obtain ⟨x, hx, y, hy, z, hz, hleft, hright⟩ := hm
    exact mem_iUnion.mpr ⟨⟨y, hy, x, hx, hleft⟩, z, hz, hright⟩
  filter_upwards [hae] with E hE
  intro x hx y hy z hz h
  exact hE ⟨x, hx, y, hy, z, hz, h⟩

end FPPLattice
