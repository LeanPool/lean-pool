/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.Geometry
public import LeanPool.OpaqueSets.Scalar

/-! # Opaque-barrier infima and basic comparisons -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set
open scoped ENNReal

/-- A common real bound for every finite competitor gives the same bound on
 the extended-real infimum. No compactness or existence of an optimizing
 barrier is required. Infinite-measure competitors are included. -/
theorem barrierInf_lower_of_finite {d : ℕ} {K : Set (Space d)} {g : ℝ}
    (hg : 0 ≤ g) (hS : hmeasure (d - 1) (frontier K) ≠ ∞)
    (h : ∀ B : Set (Space d), Rectifiable (d - 1) B → BlocksLines K B →
      hmeasure (d - 1) B ≠ ∞ →
      g ≤ (hmeasure (d - 1)).real B - (hmeasure (d - 1)).real (frontier K) / 2) :
    hmeasure (d - 1) (frontier K) / 2 + ENNReal.ofReal g ≤ barrierInf K := by
  apply le_sInf
  rintro z ⟨B, hr, hb, rfl⟩
  by_cases htop : hmeasure (d - 1) B = ∞
  · rw [htop]; exact le_top
  have hf : hmeasure (d - 1) (frontier K) / 2 ≠ ∞ := by finiteness
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hf, ENNReal.ofReal_ne_top⟩) htop).mp
  rw [ENNReal.toReal_add hf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hg,
      ENNReal.toReal_div, ENNReal.toReal_ofNat]
  have hm := h B hr hb htop
  simp only [Measure.real] at hm
  linarith

/-- The area of any one admissible barrier bounds the infimum from above. -/
theorem barrierInf_le_measure {d : ℕ} {K B : Set (Space d)}
    (hr : Rectifiable (d - 1) B) (hb : BlocksLines K B) :
    barrierInf K ≤ hmeasure (d - 1) B :=
  sInf_le ⟨B, hr, hb, rfl⟩

/-- Integrated graph-area inequality used for cones. The finite measure is
 the volume restricted to the graph domain. Its total mass is the base area. -/
theorem graphIntegralExcess {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (slope : X → ℝ) (M : ℝ)
    (hi : Integrable (fun x => Real.sqrt (1 + (slope x) ^ 2)) μ)
    (hs : ∀ᵐ x ∂μ, (slope x) ^ 2 ≤ M ^ 2) :
    ((∫ x, Real.sqrt (1 + (slope x) ^ 2) ∂μ) - μ.real univ) / 2 ≤
      μ.real univ * M ^ 2 / 4 := by
  have hle : ∀ᵐ x ∂μ, Real.sqrt (1 + (slope x) ^ 2) ≤ 1 + M ^ 2 / 2 := by
    filter_upwards [hs] with x hx
    linarith [sqrtOneAddBound ((slope x) ^ 2) (sq_nonneg _)]
  have h := integral_mono_ae hi (integrable_const (1 + M ^ 2 / 2)) hle
  rw [integral_const, smul_eq_mul] at h
  linarith

/-- Upper estimate for the actual infimum of an affinely stretched solid cone.
 The area formula, boundary decomposition and rectifiability are explicit
 inputs. Line opacity follows from the proved cone theorem. -/
theorem coneBarrierInf_upper {m : ℕ} (T : (Space (m + 1) × ℝ) ≃ₗ[ℝ] Space (m + 2))
    (p : Space (m + 2)) (ν : Measure (Space (m + 1))) [IsFiniteMeasure ν]
    (slope : Space (m + 1) → ℝ) (M : ℝ)
    (hi : Integrable (fun x => Real.sqrt (1 + (slope x) ^ 2)) ν)
    (hs : ∀ᵐ x ∂ν, (slope x) ^ 2 ≤ M ^ 2) :
    let K := (fun z => p + T z) '' unitSolidCone (Space (m + 1))
    let B := (fun z => p + T z) '' unitConeLateral (Space (m + 1))
    Rectifiable (m + 1) B → hmeasure (m + 1) B ≠ ∞ → hmeasure (m + 1) (frontier K) ≠ ∞ →
    (hmeasure (m + 1)).real B = (∫ x, Real.sqrt (1 + (slope x) ^ 2) ∂ν) →
    (hmeasure (m + 1)).real (frontier K) = (hmeasure (m + 1)).real B + ν.real univ →
    barrierInf K ≤ hmeasure (m + 1) (frontier K) / 2 + ENNReal.ofReal (ν.real univ * M ^ 2 / 4) :=
      by
  intro K B hr hb hsrf ha hpart
  have hd : m + 2 - 1 = m + 1 := by omega
  have hbar := barrierInf_le_measure (K := K) (B := B) (by simpa only [hd] using hr)
    (affineConeLateral_blocksLines T p)
  rw [hd] at hbar
  apply hbar.trans
  have hhalf : hmeasure (m + 1) (frontier K) / 2 ≠ ∞ := by finiteness
  apply (ENNReal.toReal_le_toReal hb (ENNReal.add_ne_top.mpr ⟨hhalf, ENNReal.ofReal_ne_top⟩)).mp
  rw [ENNReal.toReal_add hhalf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_div, ENNReal.toReal_ofNat]
  have h := graphIntegralExcess ν slope M hi hs
  rw [← ha] at h
  change (hmeasure (m + 1)).real B ≤ (hmeasure (m + 1)).real (frontier K) / 2 + _
  linarith

end OpaqueSets
