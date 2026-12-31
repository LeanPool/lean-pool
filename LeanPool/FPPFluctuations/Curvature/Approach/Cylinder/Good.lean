/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Cylinder.Pointwise
public import LeanPool.FPPFluctuations.Curvature.Approach.Cylinder.Grid
import LeanPool.FPPFluctuations.Curvature.Approach.Cylinder.Prices
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutVisits
import Mathlib.Tactic.Linarith

/-! From the finite band estimates to both pointwise conclusions of o:cylinder. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

variable {μ : PtNorm 1} {t : ℝ} {L m : ℕ} {κ : ℤ} {h : ℝ} {D : EReal} {φ : ℤ → ℤ → EReal}

/-- Every vertex in the indicated transverse window lies in the cylinder region. -/
def CylinderBoxFits (μ : PtNorm 1) (t : ℝ) (L m : ℕ) (κ : ℤ) (h : ℝ) (D : EReal)
    (a : ℤ) (s : ℕ) (center R : ℝ) : Prop :=
  ∀ x : Vertex 1, a ≤ x.1 → x.1 ≤ a + s → |lineOffset t center x| ≤ 2 * R * scaleW μ s t →
    x ∈ cylinderRegion μ t L m κ h D

/-- The comparison witness event when the transverse box fits inside the cylinder. -/
noncomputable def cylinderComparisonBad (μ : PtNorm 1) (t : ℝ) (L m : ℕ) (κ : ℤ)
    (h : ℝ) (D : EReal) (φ : ℤ → ℤ → EReal) (a : ℤ) (s : ℕ) (center R d : ℝ) : Set (Config 1) := by
  classical
  exact if CylinderBoxFits μ t L m κ h D a s center R then
    cylinderBandEvent μ t L m κ h D φ a s center R d else ∅

theorem cylinder_close_of_good {M K : ℕ} {H v C R d δ : ℝ} {ω : Config 1}
    (hL : 1 ≤ L) (hM : 0 < M) (hm : 2 * M ≤ m)
    (hW : 0 < scaleW μ (m * L) t) (hδ : 0 < δ)
    (hK : H * scaleW μ (m * L) t < (K : ℝ) * δ)
    (hmod : C * H * (M : ℝ) ^ (-(1 / 10 : ℝ)) * scaleW μ (m * L) t ≤ δ)
    (hlen : (((m / M) * L : ℕ) : ℝ) ≤ 2 * ((m * L : ℕ) : ℝ) / M)
    (hR : R * scaleW μ ((m / M) * L : ℕ) t = 10 * δ)
    (hroom : 21 * δ ≤ H⁻¹ * scaleW μ (m * L) t)
    (hcost : C * H * scaleR μ (m * L) t ≤ R * scaleR μ ((m / M) * L : ℕ) t)
    (hd : v * scaleR μ (m * L) t ≤ d) (hφ : ∀ a b, φ a b ≠ ⊥)
    (hω : ω ∈ visitControlEvent μ t h (κ * L) (m * L) M H C)
    (hmin : ∀ k : CylinderCandidate μ t L m κ h D φ,
      (cylinderValue μ t L m κ h D φ ω).toReal ≤ cylinderCandidateCost k ω)
    (hatt : ∃ k : CylinderCandidate μ t L m κ h D φ,
      (cylinderCandidateCost k ω : EReal) = cylinderValue μ t L m κ h D φ ω)
    (hgood : ∀ (i : Fin (2 * M + 1)) (j : Fin (2 * K + 1)),
      ω ∉ cylinderComparisonBad μ t L m κ h D φ
        (cylinderBandStart κ m (m / M) i.val * L) ((m / M) * L)
        (h + ((j.val : ℝ) - K) * δ) R d)
    (w w' : CylinderCandidate μ t L m κ h D φ)
    (hw : IsCylinderTestWalk μ t L m κ h D φ H v ω w.val.2.2)
    (hw' : IsCylinderTestWalk μ t L m κ h D φ H v ω w'.val.2.2)
    {z z' : Vertex 1} (hz : z ∈ w.val.2.2.support) (hz' : z' ∈ w'.val.2.2.support)
    (hzz' : z.1 = z'.1) :
    |((z.2 0 - z'.2 0 : ℤ) : ℝ)| ≤ 100 * δ := by
  classical
  rw [← cylinder_same_column_offset t h hzz']
  by_contra! hsep
  have hzreg := w.property.2.2.1 z hz
  obtain ⟨i, hi₀, hi₁⟩ := cylinder_band_cover hM hm hzreg.1 hzreg.2.1 hL
  let b := cylinderBandStart κ m (m / M) i.val
  have hb := cylinder_bandStart_bounds κ (Nat.div_le_self m M) i.val
  have hzg : |lineOffset t h z| < (K : ℝ) * δ := ((hw.2.2.2.2.2.1 z hz).1).trans_lt hK
  obtain ⟨j, hj⟩ := cylinder_height_grid hδ hzg
  let center := h + ((j.val : ℝ) - K) * δ
  have hcenter : |lineOffset t center z| ≤ δ := by
    have hh : lineOffset t center z = lineOffset t h z - ((j.val : ℝ) - K) * δ := by
      simp only [center, lineOffset]
      ring
    rwa [hh]
  obtain ⟨hfit, hbad⟩ := cylinder_band_of_separated hL (b := b) hb.1 hb.2 hW hδ hmod hlen hR
    hroom hcost hd hφ w w' hw hw' hω hmin hatt hz hz' hzz' hi₀ hi₁ hcenter hsep
  exact hgood i j (by
    unfold cylinderComparisonBad
    rw [ite_eq_left (show CylinderBoxFits μ t L m κ h D _ _ _ R from hfit)]
    exact hbad)

theorem cylinder_tight_from_bands {M Mt : ℕ} {n γ H v C B : ℝ} {ω : Config 1}
    (hL : 1 ≤ L) (hm : 2 * Mt ≤ m) (hMt : 0 < Mt)
    (hH : 0 < H) (hMlarge : 2 * H ≤ Mt)
    (hω : ω ∈ visitControlEvent μ t h (κ * L) (m * L) M H C)
    (hb : B ≤ scaleW μ (m * L) t / H)
    (hb' : B ≤ scaleW μ ((m / Mt) * L : ℕ) t / n ^ 2)
    (hpos : H * scaleW μ (m * L) t ≤ n ^ γ * scaleW μ ((m / Mt) * L : ℕ) t)
    (hcost : C * H * scaleR μ (m * L) t ≤ n ^ γ * scaleR μ ((m / Mt) * L : ℕ) t)
    (hclose : ∀ w w' : CylinderCandidate μ t L m κ h D φ,
      IsCylinderTestWalk μ t L m κ h D φ H v ω w.val.2.2 →
      IsCylinderTestWalk μ t L m κ h D φ H v ω w'.val.2.2 →
      ∀ z ∈ w.val.2.2.support, ∀ z' ∈ w'.val.2.2.support, z.1 = z'.1 →
        |((z.2 0 - z'.2 0 : ℤ) : ℝ)| ≤ B)
    (htwin : ∀ i : Fin (2 * Mt + 1), ω ∉ twinEvent μ t h
      (cylinderBandStart κ m (m / Mt) i.val * L) ((m / Mt) * L) n γ) :
    CylinderTight μ t L m κ h D φ H v ω := by
  intro a b a' b' p p' hp hp'
  obtain ⟨w, hw, hsub, hheight⟩ := cylinder_erase_test hL p hp
  obtain ⟨w', hw', hsub', hheight'⟩ := cylinder_erase_test hL p' hp'
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hMtp : (0 : ℝ) < Mt := by exact_mod_cast hMt
  have hspan : 0 ≤ (m : ℝ) * L / H := by positivity
  have hbounds {k : ℤ} :
      ((κ * L : ℤ) : ℝ) + (m * L : ℝ) / H ≤ ((k * L : ℤ) : ℝ) → κ ≤ k := by
    intro hk
    have hh : (κ : ℝ) * L ≤ (k : ℝ) * L := by push_cast at hk; linarith only [hk, hspan]
    exact_mod_cast le_of_mul_le_mul_right hh hLp
  have hbounds' {k : ℤ} :
      ((k * L : ℤ) : ℝ) ≤ ((κ * L : ℤ) : ℝ) + (m * L : ℝ) - (m * L : ℝ) / H →
      k ≤ κ + m := by
    intro hk
    have hh : (k : ℝ) * L ≤ ((κ : ℝ) + (m : ℝ)) * L := by
      push_cast at hk; rw [add_mul]; linarith only [hk, hspan]
    exact_mod_cast le_of_mul_le_mul_right hh hLp
  refine ⟨?_, ?_⟩
  · intro k hk hk'
    have h₀ := hbounds hk
    have h₁ := hbounds' hk'
    have ha := compact_walkCutHeight_mem_support hL h₀ h₁ w.val.2.2 w.property.1
    have ha' := compact_walkCutHeight_mem_support hL h₀ h₁ w'.val.2.2 w'.property.1
    have hle := hclose w w' hw hw' _ ha _ ha' rfl
    change |((walkCutHeight L k w.val.2.2 - walkCutHeight L k w'.val.2.2 : ℤ) : ℝ)| ≤ B at hle
    rw [hheight k h₀ h₁, hheight' k h₀ h₁] at hle
    exact hle.trans hb
  · intro a b ha hb'₁ hlen
    have h₀ := hbounds ha
    have h₁ := hbounds' hb'₁
    have hml : ((m / Mt : ℕ) : ℝ) ≤ m / Mt := by
      exact (le_div_iff₀ hMtp).mpr (by exact_mod_cast Nat.div_mul_le_self m Mt)
    have hlen' : 2 * ((m / Mt : ℕ) : ℝ) ≤ (b : ℝ) - a := by
      have hh := (le_div_iff₀ hH).mpr (show (2 * ((m / Mt : ℕ) : ℝ)) * H ≤ m by
        calc
          _ = ((m / Mt : ℕ) : ℝ) * (2 * H) := by ring
          _ ≤ _ := ((le_div_iff₀ hMtp).mp hml).trans' (mul_le_mul_of_nonneg_left hMlarge (by
            positivity)))
      have hh' : (m : ℝ) / H ≤ (b : ℝ) - a := by
        push_cast at hlen
        apply le_of_mul_le_mul_right _ hLp
        simpa only [div_mul_eq_mul_div, mul_comm (H⁻¹), mul_assoc, div_eq_mul_inv] using hlen
      exact hh.trans hh'
    have hlenZ : ((2 * (m / Mt) : ℕ) : ℤ) ≤ b - a := by
      have hh : (((2 * (m / Mt) : ℕ) : ℤ) : ℝ) ≤ ((b - a : ℤ) : ℝ) := by
        push_cast; exact hlen'
      exact Int.cast_le.mp hh
    obtain ⟨i, hi, hi'⟩ := cylinder_band_inside hMt hm h₀ h₁ hlenZ
    let c := cylinderBandStart κ m (m / Mt) i.val
    have hc := cylinder_bandStart_bounds κ (Nat.div_le_self m Mt) i.val
    by_contra hc'
    apply htwin i
    refine cylinder_twin_of_no_shared hL (b := c) hc.1 hc.2 w w' hw hw' hω hpos hcost ?_ ?_
    · intro z hz z' hz' hcol
      rcases List.mem_append.mp hz with hz | hz <;> rcases List.mem_append.mp hz' with hz' | hz'
      · exact (hclose w w hw hw z hz z' hz' hcol).trans hb'
      · exact (hclose w w' hw hw' z hz z' hz' hcol).trans hb'
      · exact (hclose w' w hw' hw z hz z' hz' hcol).trans hb'
      · exact (hclose w' w' hw' hw' z hz z' hz' hcol).trans hb'
    · rintro ⟨e, he, he', hel, her⟩
      exact hc' ⟨e, hsub he, hsub' he', hi.trans hel, her.trans_le hi'⟩

end FPPCurvature
