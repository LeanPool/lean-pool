/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorContact.Measurable
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
import Mathlib.MeasureTheory.Measure.Prod

/-! Integrated corridor contact counts with local events and bounded charges. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace FPPLattice

open CurvatureVariance

theorem powRare_corContact_mono {N : ℤ} {I J : Finset ℤ} {G H f : ℤ → ℝ}
    {h h' c : ℝ} {ω : Config 1} {x : Vertex 1} (hh : h ≤ h')
    (hc : corContact 0 N I J G H f h c ω x) : corContact 0 N I J G H f h' c ω x := by
  obtain ⟨hp, hcost, y, z, hy, hz, hyD, hzD, hyA, hzA⟩ := hc
  have he := EReal.coe_le_coe_iff.mpr hh
  exact ⟨hp, hcost.trans (add_le_add_right he _), y, z, hy, hz, hyD.trans he, hzD.trans he, hyA,
    hzA⟩

/-- Integrated contact mass restricted to the site-dependent exceptional events. -/
@[expose] noncomputable def powRareContactMass (P : Measure (Config 1)) (N : ℤ)
    (I J : Finset ℤ) (G H f : ℤ → ℝ) (h : ℝ) (B : Vertex 1 → Set (Config 1)) : ℝ≥0∞ :=
  ∫⁻ c : ℝ, ∑' x : Vertex 1, P {ω | corContact 0 N I J G H f h c ω x ∧ ω ∈ B x}

private def powRareContactEvent (N : ℤ) (I J : Finset ℤ) (G H f : ℤ → ℝ) (h : ℝ)
    (B : Vertex 1 → Set (Config 1)) (x : Vertex 1) : Set (ℝ × Config 1) :=
  {z | corContact 0 N I J G H f h z.1 z.2 x ∧ z.2 ∈ B x}

private theorem powRareContactEvent_measurable (N : ℤ) (I J : Finset ℤ) (G H f : ℤ → ℝ) (h : ℝ)
    (B : Vertex 1 → Set (Config 1)) (hB : ∀ x, MeasurableSet (B x)) (x : Vertex 1) :
    MeasurableSet (powRareContactEvent N I J G H f h B x) :=
  (measurable_prodMk_left (measurableSet_corContact 0 N I J G H f x)).inter (measurable_snd (hB x))

private theorem powRare_measurable_lag_mass (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (N : ℤ) (I J : Finset ℤ) (G H f : ℤ → ℝ) (h : ℝ)
    (B : Vertex 1 → Set (Config 1)) (hB : ∀ x, MeasurableSet (B x)) :
    Measurable (fun c : ℝ => ∑' x : Vertex 1,
      P {ω | corContact 0 N I J G H f h c ω x ∧ ω ∈ B x}) :=
  Measurable.tsum fun x => measurable_measure_prodMk_left
    (powRareContactEvent_measurable N I J G H f h B hB x)

theorem powRare_contact_le_series (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (N : ℤ) (I J : Finset ℤ) (G H f : ℤ → ℝ) (h : ℝ)
    (A : Vertex 1 → Set (Config 1)) (r : ℕ → ℕ)
    (B : ℕ → Vertex 1 → Set (Config 1)) (hB : ∀ j x, MeasurableSet (B j x))
    (hr : ∀ j, 1 ≤ r j)
    (hcover : ∀ᵐ ω ∂P, ∀ (c : ℝ) (x : Vertex 1),
      corContact 0 N I J G H f h c ω x → ω ∈ A x →
        ∃ j, corContact 0 N I J G H f (r j) c ω x ∧ ω ∈ B j x) :
    powRareContactMass P N I J G H f h A ≤
      ∑' j, (r j : ℝ≥0∞) * powRareContactMass P N I J G H f (r j) (B j) := by
  unfold powRareContactMass
  refine (lintegral_mono (g := fun c : ℝ => ∑' j : ℕ, ∑' x : Vertex 1,
    P {ω | corContact 0 N I J G H f (r j) c ω x ∧ ω ∈ B j x}) fun c => ?_).trans ?_
  · calc
      _ ≤ ∑' x : Vertex 1, ∑' j : ℕ,
          P {ω | corContact 0 N I J G H f (r j) c ω x ∧ ω ∈ B j x} := by
        apply tsum_le_tsum
        intro x
        refine (measure_mono_ae ?_).trans (measure_iUnion_le _)
        filter_upwards [hcover] with ω hw hω
        exact mem_iUnion.mpr (hw c x hω.1 hω.2)
      _ = ∑' j : ℕ, ∑' x : Vertex 1,
          P {ω | corContact 0 N I J G H f (r j) c ω x ∧ ω ∈ B j x} := tsum_comm
  · rw [lintegral_tsum (fun j => (powRare_measurable_lag_mass P N I J G H f (r j) (B j)
      (hB j)).aemeasurable)]
    exact tsum_le_tsum fun j => le_mul_of_one_le_left' (by exact_mod_cast hr j)

theorem powRare_weight_le_series (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (N : ℤ) (I J : Finset ℤ) (G H f : ℤ → ℝ) (t : ℝ)
    (W : Vertex 1 → Config 1 → ℝ) (r : ℕ → ℕ)
    (B : ℕ → Vertex 1 → Set (Config 1)) (hB : ∀ j x, MeasurableSet (B j x))
    (hcover : ∀ᵐ ω ∂P, ∀ (c : ℝ) (x : Vertex 1),
      t < W x ω → corContact 0 N I J G H f (W x ω) c ω x →
        ∃ j, W x ω ≤ r j ∧ corContact 0 N I J G H f (r j) c ω x ∧ ω ∈ B j x) :
    open scoped Classical in
    (∫⁻ c : ℝ, ∫⁻ ω, ∑' x : Vertex 1,
      if t < W x ω ∧ corContact 0 N I J G H f (W x ω) c ω x then
        ENNReal.ofReal (W x ω) else 0 ∂P) ≤
      ∑' j, (r j : ℝ≥0∞) * powRareContactMass P N I J G H f (r j) (B j) := by
  classical
  let V (j : ℕ) (x : Vertex 1) (z : ℝ × Config 1) : ℝ≥0∞ :=
    (powRareContactEvent N I J G H f (r j) (B j) x).indicator (fun _ => 1) z
  let Q (j : ℕ) (z : ℝ × Config 1) := (r j : ℝ≥0∞) * ∑' x : Vertex 1, V j x z
  have hV (j : ℕ) (x : Vertex 1) : Measurable (V j x) :=
    measurable_const.indicator (powRareContactEvent_measurable N I J G H f (r j) (B j) (hB j) x)
  have hQ (j : ℕ) : Measurable (Q j) := measurable_const.mul (Measurable.tsum (hV j))
  have hpoint (c : ℝ) : ∀ᵐ ω ∂P, (∑' x : Vertex 1,
      if t < W x ω ∧ corContact 0 N I J G H f (W x ω) c ω x then
        ENNReal.ofReal (W x ω) else 0) ≤ ∑' j, Q j (c, ω) := by
    filter_upwards [hcover] with ω hw
    simp only [Q, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    apply tsum_le_tsum
    intro x
    dsimp only
    split_ifs with hc
    · obtain ⟨j, hW, hcont, hmem⟩ := hw c x hc.1 hc.2
      have hv : V j x (c, ω) = 1 := Set.indicator_of_mem (show (c, ω) ∈ powRareContactEvent N I J G
        H f (r j) (B j) x
        from ⟨hcont, hmem⟩) _
      refine le_trans ?_ (le_tsum (f := fun i => (r i : ℝ≥0∞) * V i x (c, ω)) j)
      rw [hv, mul_one, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hW
    · exact zero_le
  refine (lintegral_mono fun c => lintegral_mono_ae (hpoint c)).trans ?_
  rw [← lintegral_prod _ (Measurable.tsum hQ).aemeasurable,
    lintegral_tsum (fun j => (hQ j).aemeasurable)]
  apply tsum_le_tsum
  intro j
  dsimp only
  rw [lintegral_prod _ (hQ j).aemeasurable, powRareContactMass]
  have hinner (c : ℝ) :
      (∫⁻ ω, Q j (c, ω) ∂P) = (r j : ℝ≥0∞) * (∑' x : Vertex 1,
        P {ω | corContact 0 N I J G H f (r j) c ω x ∧ ω ∈ B j x}) := by
    have hm (x : Vertex 1) : Measurable (fun ω : Config 1 => V j x (c, ω)) :=
      (hV j x).comp (measurable_const.prodMk measurable_id)
    simp only [Q]
    rw [lintegral_const_mul _ (Measurable.tsum hm), lintegral_tsum (fun x => (hm x).aemeasurable)]
    congr 1
    apply tsum_congr
    intro x
    have hset : MeasurableSet {ω | corContact 0 N I J G H f (r j) c ω x ∧ ω ∈ B j x} :=
      measurable_prodMk_left (powRareContactEvent_measurable N I J G H f (r j) (B j) (hB j) x)
    change (∫⁻ ω, ({ω | corContact 0 N I J G H f (r j) c ω x ∧ ω ∈ B j x} :
      Set (Config 1)).indicator (fun _ => 1) ω ∂P) = _
    rw [lintegral_indicator_const hset, one_mul]
  simp_rw [hinner]
  exact (lintegral_const_mul _ (powRare_measurable_lag_mass P N I J G H f (r j) (B j) (hB j))).le

end FPPLattice
