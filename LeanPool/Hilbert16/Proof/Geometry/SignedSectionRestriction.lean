/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Restricting a signed section to a uniformly transverse patch

Source: §2.3, lines 239–250; PROOF_ROUTE Section 2, items 3–4.
DAG node: G05_SignedSectionRestriction. These local facts use only continuity,
and do not assume existence of continued separatrices.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

/-- Shorten the interval of a signed section, preserving its two coordinate functions.
Source: the fixed transverse sections of §2.3, lines 239–250. -/
def SignedSection.shorten (S : SignedSection) (r : ℝ) (hr : 0 < r) (hle : r ≤ S.radius) :
    SignedSection where
  radius := r
  radius_pos := hr
  parametrization := S.parametrization
  parametrization_smooth := S.parametrization_smooth.mono (Ioo_subset_Ioo (neg_le_neg hle) hle)
  coordinateDomain := S.coordinateDomain
  coordinateDomain_open := S.coordinateDomain_open
  coordinate := S.coordinate
  coordinate_smooth := S.coordinate_smooth
  image_in_domain s hs := S.image_in_domain s (Ioo_subset_Ioo (neg_le_neg hle) hle hs)
  left_inverse s hs := S.left_inverse s (Ioo_subset_Ioo (neg_le_neg hle) hle hs)
  regular s hs := S.regular s (Ioo_subset_Ioo (neg_le_neg hle) hle hs)

/-- Transversality at the center persists on a common parameter and section patch.
Source: §2.3, lines 239–250; PROOF_ROUTE Section 2, items 3–4.

Proof: the section parametrization and its derivative are continuous near zero. Compose
the continuous field with the parameter/section map. The determinant is continuous and
nonzero at the base point. Intersect its nonvanishing neighborhood with the inverse image
of the field domain and with the given parameter/section domains. A product neighborhood
contains an open parameter neighborhood and a symmetric positive interval. Shorten the
section to that interval. This works for either determinant sign and for zero-dimensional
parameter spaces; no orbit or saddle assumptions are needed. -/
theorem SignedSection.uniformlyTransverse
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (S : SignedSection) (U : Set Q) (hU : IsOpen U) (hzero : (0 : Q) ∈ U)
    (Ω : Set (Q × Plane)) (hΩ : IsOpen Ω)
    (V : Q → Plane → Plane)
    (hV : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ V p.1 p.2) Ω)
    (hbase : (0, S.parametrization 0) ∈ Ω)
    (htrans : (deriv S.parametrization 0) 0 * V 0 (S.parametrization 0) 1 -
      (deriv S.parametrization 0) 1 * V 0 (S.parametrization 0) 0 ≠ 0) :
    ∃ (W : Set Q) (R : SignedSection),
      IsOpen W ∧ (0 : Q) ∈ W ∧ W ⊆ U ∧ R.radius ≤ S.radius ∧
      R.parametrization = S.parametrization ∧ R.coordinate = S.coordinate ∧
      (∀ q ∈ W, ∀ s ∈ Ioo (-R.radius) R.radius, (q, R.parametrization s) ∈ Ω) ∧
      (∀ q ∈ W, ∀ s ∈ Ioo (-R.radius) R.radius,
        (deriv R.parametrization s) 0 * V q (R.parametrization s) 1 -
          (deriv R.parametrization s) 1 * V q (R.parametrization s) 0 ≠ 0) := by
  have h0 : (0 : ℝ) ∈ Ioo (-S.radius) S.radius :=
    ⟨neg_neg_of_pos S.radius_pos, S.radius_pos⟩
  have hS : ContinuousAt S.parametrization 0 :=
    S.parametrization_smooth.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0)
  have hdS : ContinuousAt (deriv S.parametrization) 0 :=
    (S.parametrization_smooth.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).continuousAt
      (isOpen_Ioo.mem_nhds h0)
  have hp : ContinuousAt (fun p : Q × ℝ ↦ (p.1, S.parametrization p.2)) (0, 0) :=
    continuousAt_fst.prodMk
      (ContinuousAt.comp (f := Prod.snd) (g := S.parametrization) hS continuousAt_snd)
  have hv : ContinuousAt (fun p : Q × ℝ ↦ V p.1 (S.parametrization p.2)) (0, 0) :=
    ContinuousAt.comp (f := fun p : Q × ℝ ↦ (p.1, S.parametrization p.2))
      (g := fun p : Q × Plane ↦ V p.1 p.2)
      (hV.continuousOn.continuousAt (hΩ.mem_nhds hbase)) hp
  have hds : ContinuousAt (fun p : Q × ℝ ↦ deriv S.parametrization p.2) (0, 0) :=
    ContinuousAt.comp (f := Prod.snd) (g := deriv S.parametrization) hdS continuousAt_snd
  have hd : ContinuousAt (fun p : Q × ℝ ↦
      (deriv S.parametrization p.2) 0 * V p.1 (S.parametrization p.2) 1 -
        (deriv S.parametrization p.2) 1 * V p.1 (S.parametrization p.2) 0) (0, 0) :=
    ((continuousAt_pi.mp hds 0).mul (continuousAt_pi.mp hv 1)).sub
      ((continuousAt_pi.mp hds 1).mul (continuousAt_pi.mp hv 0))
  have hgood : ∀ᶠ p : Q × ℝ in 𝓝 (0, 0),
      p.1 ∈ U ∧ p.2 ∈ Ioo (-S.radius) S.radius ∧
      (p.1, S.parametrization p.2) ∈ Ω ∧
      (deriv S.parametrization p.2) 0 * V p.1 (S.parametrization p.2) 1 -
        (deriv S.parametrization p.2) 1 * V p.1 (S.parametrization p.2) 0 ≠ 0 := by
    filter_upwards [continuousAt_fst (hU.mem_nhds hzero),
      continuousAt_snd (isOpen_Ioo.mem_nhds h0), hp (hΩ.mem_nhds hbase),
      hd.eventually_ne htrans] with p hpU hpI hpΩ hpD
    exact ⟨hpU, hpI, hpΩ, hpD⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hgood
  obtain ⟨W, hWA, hWopen, hW0⟩ := mem_nhds_iff.mp hA
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.mp hB
  let r := min ε S.radius
  have hr : 0 < r := lt_min hε S.radius_pos
  have hrS : r ≤ S.radius := min_le_right _ _
  have hrB : Ioo (-r) r ⊆ B := by
    intro s hs
    apply hεB
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1,
      lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  have hB0 : (0 : ℝ) ∈ B := mem_of_mem_nhds hB
  refine ⟨W, S.shorten r hr hrS, hWopen, hW0, ?_, hrS, rfl, rfl, ?_, ?_⟩
  · intro q hq
    exact (hAB (a := (q, 0)) ⟨hWA hq, hB0⟩).1
  · intro q hq s hs
    exact (hAB (a := (q, s)) ⟨hWA hq, hrB hs⟩).2.2.1
  · intro q hq s hs
    exact (hAB (a := (q, s)) ⟨hWA hq, hrB hs⟩).2.2.2

end Hilbert16.SeparatrixGap
