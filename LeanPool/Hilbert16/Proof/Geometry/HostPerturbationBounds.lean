/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSourceFamily
public import LeanPool.Hilbert16.Proof.Geometry.InvariantSaddles
public import LeanPool.Hilbert16.Proof.Geometry.EdgeSamples
public import LeanPool.Hilbert16.Proof.Geometry.HostInterpolationBounds

/-!
# Degree bounds for the specified source interpolants

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.2–2.3, lines 199–237.
DAG node: `G05_HostPerturbationBounds`.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.Perturbations
open Hilbert16Target (Plane fieldValue)
open HostSourceFamily

/-- The direction and full-field degree bounds for the actual source formulas.

Source: §§2.2–2.3, lines 199–237; DAG node `G05_HostPerturbationBounds`.
Proof: Identify SamplingData's A,B,C with the polynomial lifts in InvariantSaddles;
A and C unfold, and B agrees by ring identities. Each horizontal slice is a nonzero
polynomial of degree 2s. Polynomial.mem_roots therefore identifies rowRoots exactly
with the complete source rows. The geometry supplies 2s roots in every upper corner
row; the bottom union has four distinct roots, hence at most 2s since s≥2. There are
2s+1 corner rows. Each squared outer Lagrange basis has degree at most 4s, and each
squared inner basis at most 4s-2. Constants and sums preserve the resulting 8s-2
bound for each weight, for arbitrary nodal values and every real τ. For an empty row
the defined inner polynomial is 1, which also obeys the bound. This degree argument
uses the explicit interpolation formula, not the positivity hypothesis of G02.

G04's complete sample rows equal the actual root finsets by the same root membership
argument. Expand Lagrange.interpolate. Its values are zero or one according to the
entire edge sample set; in particular both samples on a double-sample edge are kept.
The outer unsquared degrees are s-1 and s, the inner degrees are 2s-1. Thus P_A and
P_B have degrees at most 3s-2 and 3s-1. P_C=1. The source factors A,B have degree at
most 2s, and C degree one. G03_PartialDegreeBound gives gradient degrees at most 2s-1
for A,B, while grad C=(0,-1). Products give direction bounds 9s-1, 9s and 8s.

For X0 the A/B summands have degree at most (8s-2)+(2s+1)+(2s-1)=12s-2,
and the C summand at most (8s-2)+4s=12s-2. G04's Z degree is 8s+2, so h_T has
degree at most 8s+2 for every T, including zero and negative T. Multiply to obtain
20s for h_T X0; every added direction is at most 20s. Constants q_e and finite
sums cannot increase the upper degree. These calculations also cover zero weights,
zero directions, vanishing coefficients and cancellations; they assert no equality
of the full-field degree and use no positivity of T,q,τ.
-/
theorem hostPerturbationBounds {s : ℕ} (d : HostSourceFamily.Data s) :
    let p := perturbationData d
    (∀ (e : Edge s) (j : Fin 2),
      (PerturbationFamily.direction p e j).totalDegree ≤
        match p.component e with
        | .A => 9 * s - 1
        | .B => 9 * s
        | .C => 8 * s) ∧
    (∀ (T τ : ℝ) (q : Edge s → ℝ) (j : Fin 2),
      (polynomialField d T q τ j).totalDegree ≤ 20 * s) := by
  classical
  dsimp only
  have hs := d.two_le
  obtain ⟨hA, hB, hC⟩ := sourceFactor_degrees hs
  obtain ⟨hw, hp⟩ := sourceInterpolation_degrees d
  have hgA (j : Fin 2) :
      (PerturbationFamily.gradient (SamplingData.APolynomial s) j).totalDegree ≤
        2 * s - 1 := (partialDegreeBound _ j).2 _ hA (by omega)
  have hgB (j : Fin 2) :
      (PerturbationFamily.gradient (SamplingData.BPolynomial s) j).totalDegree ≤
        2 * s - 1 := (partialDegreeBound _ j).2 _ hB (by omega)
  have hgC (j : Fin 2) :
      (PerturbationFamily.gradient SamplingData.CPolynomial j).totalDegree ≤ 0 :=
    (partialDegreeBound _ j).2 1 hC le_rfl
  have hkA : (PerturbationFamily.complementProduct (perturbationData d) .A).totalDegree ≤
      2 * s + 1 := (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hB hC)
  have hkB : (PerturbationFamily.complementProduct (perturbationData d) .B).totalDegree ≤
      2 * s + 1 := (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hA hC)
  have hkC : (PerturbationFamily.complementProduct (perturbationData d) .C).totalDegree ≤
      4 * s := (MvPolynomial.totalDegree_mul _ _).trans
        ((Nat.add_le_add hA hB).trans (by omega))
  have hdir (e : Edge s) (j : Fin 2) :
      (PerturbationFamily.direction (perturbationData d) e j).totalDegree ≤
        match component d.labeling.geometry e with
        | .A => 9 * s - 1
        | .B => 9 * s
        | .C => 8 * s := by
    have hpe := hp e
    unfold PerturbationFamily.direction
    change ((_ ^ 2 * sampler d e) * _).totalDegree ≤ _
    have hmul := MvPolynomial.totalDegree_mul
      (PerturbationFamily.complementProduct (perturbationData d)
        (component d.labeling.geometry e) ^ 2 * sampler d e)
      (PerturbationFamily.gradient
        (PerturbationFamily.componentPolynomial (perturbationData d)
          (component d.labeling.geometry e)) j)
    have hmul' := MvPolynomial.totalDegree_mul
      (PerturbationFamily.complementProduct (perturbationData d)
        (component d.labeling.geometry e) ^ 2) (sampler d e)
    have hpow := MvPolynomial.totalDegree_pow
      (PerturbationFamily.complementProduct (perturbationData d)
        (component d.labeling.geometry e)) 2
    cases he : component d.labeling.geometry e <;>
      simp only [he, perturbationData, PerturbationFamily.componentPolynomial] at *
    · change (sampler d e).totalDegree ≤ 3 * s - 2 at hpe
      have hg := hgA j
      change _ ≤ 9 * s - 1
      omega
    · change (sampler d e).totalDegree ≤ 3 * s - 1 at hpe
      have hg := hgB j
      change _ ≤ 9 * s
      omega
    · have hg := hgC j
      change _ ≤ 8 * s
      omega
  refine ⟨hdir, ?_⟩
  intro T τ q j
  have hrotA : (rotatedGradient (SamplingData.APolynomial s) j).totalDegree ≤ 2 * s - 1 := by
    by_cases hj : j = 0
    · simpa only [rotatedGradient, ite_eq_left hj, MvPolynomial.totalDegree_neg] using hgA 1
    · simpa only [rotatedGradient, ite_eq_right hj] using hgA 0
  have hrotB : (rotatedGradient (SamplingData.BPolynomial s) j).totalDegree ≤ 2 * s - 1 := by
    by_cases hj : j = 0
    · simpa only [rotatedGradient, ite_eq_left hj, MvPolynomial.totalDegree_neg] using hgB 1
    · simpa only [rotatedGradient, ite_eq_right hj] using hgB 0
  have hrotC : (rotatedGradient SamplingData.CPolynomial j).totalDegree ≤ 0 := by
    by_cases hj : j = 0
    · simpa only [rotatedGradient, ite_eq_left hj, MvPolynomial.totalDegree_neg] using hgC 1
    · simpa only [rotatedGradient, ite_eq_right hj] using hgC 0
  have hzero : (unperturbedField d τ j).totalDegree ≤ 12 * s - 2 := by
    unfold unperturbedField
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · have h := (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans
            (Nat.add_le_add (hw .A τ) hkA)) hrotA)
        exact h.trans (by omega)
      · have h := (MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans
            (Nat.add_le_add (hw .B τ) hkB)) hrotB)
        exact h.trans (by omega)
    · have h := (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add (hw .C τ) hkC)) hrotC)
      exact h.trans (by omega)
  have hUA : (SamplingData.heightProductA s).totalDegree ≤ s := by
    unfold SamplingData.heightProductA
    apply (MvPolynomial.totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _i : Fin s, 1 := by
        apply Finset.sum_le_sum
        intro i hi
        exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
      _ = s := by simp
  have hUB : (SamplingData.heightProductB s).totalDegree ≤ s + 1 := by
    unfold SamplingData.heightProductB
    apply (MvPolynomial.totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _i : Fin (s + 1), 1 := by
        apply Finset.sum_le_sum
        intro i hi
        exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
      _ = s + 1 := by simp
  have hz : (SamplingData.Z s).totalDegree ≤ 8 * s + 2 := by
    have ha2 := MvPolynomial.totalDegree_pow (SamplingData.APolynomial s) 2
    have hb2 := MvPolynomial.totalDegree_pow (SamplingData.BPolynomial s) 2
    have hc2 := MvPolynomial.totalDegree_pow SamplingData.CPolynomial 2
    have hua2 := MvPolynomial.totalDegree_pow (SamplingData.heightProductA s) 2
    have hub2 := MvPolynomial.totalDegree_pow (SamplingData.heightProductB s) 2
    have hx2 : ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree =
        2 := by simp
    unfold SamplingData.Z PerturbationFamily.concentrationPolynomial
    apply (MvPolynomial.totalDegree_mul _ _).trans
    apply le_trans (Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (MvPolynomial.totalDegree_add _ _) (MvPolynomial.totalDegree_add _ _)))
      (MvPolynomial.totalDegree_add _ _))
    omega
  have htime : (PerturbationFamily.timeFactor (perturbationData d) T).totalDegree ≤
      8 * s + 2 := by
    unfold PerturbationFamily.timeFactor
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le (by simp)
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by simpa [perturbationData, SamplingData.Z] using hz)
  unfold polynomialField PerturbationFamily.field
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · exact ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add htime hzero)).trans
      (by omega)
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro e he
    have h := hdir e j
    have hbound : (PerturbationFamily.direction (perturbationData d) e j).totalDegree ≤
        20 * s := by
      cases hc : component d.labeling.geometry e with
      | A =>
        rw [hc] at h
        exact h.trans (show 9 * s - 1 ≤ 20 * s by omega)
      | B =>
        rw [hc] at h
        exact h.trans (show 9 * s ≤ 20 * s by omega)
      | C =>
        rw [hc] at h
        exact h.trans (show 8 * s ≤ 20 * s by omega)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hbound)

end Hilbert16.Perturbations
