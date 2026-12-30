/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.NativeFullFamily
import LeanPool.LPPCommonDirection.Busemann.Geometry.DenseOrderedTilts
import LeanPool.LPPCommonDirection.Busemann.Geometry.SupportOrder
import LeanPool.LPPCommonDirection.LPP_Foundations.Analysis.AbsoluteMomentShape

/-!
# One-sided continuity along weakly ordered tilts

Strict-side limits extend to weakly ordered sequences by identifying repeated target tilts. The
minus and plus fields give the two limits used in the fixed-direction passage squeeze.
-/

@[expose] public section

open LPPDifferentiability MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace LPP.Busemann

/-- On the left, the minus field is continuous along weakly ordered tilts; on
the right, the plus field is continuous. At an equal first coordinate the whole
support tilt agrees with the target. Strict nearby supports fill only those
equality indices before applying the coupled family's strict-side limits. -/
theorem weak_tilt_continuity_of_strict_sides
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPPStatements.NotAPointMass μ)
    (hmoment : ∃ p : ℝ, 2 < p ∧
      (∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂μ) < ∞)
    (g : Quadrant → ℝ) (hg : IsExpectedRateShape μ g)
    (Bminus Bplus : SupportTilt g → Lattice → Lattice → ProcessSample → ℝ)
    (s : ProcessSample)
    (hLower : ∀ h : SupportTilt g, ∀ x y : Lattice,
      ∀ hs : ℕ → SupportTilt g,
        (∀ n, (hs n).val.1 < h.val.1) → Tendsto hs atTop (𝓝 h) →
          Tendsto (fun n => Bminus (hs n) x y s) atTop (𝓝 (Bminus h x y s)) ∧
          Tendsto (fun n => Bplus (hs n) x y s) atTop (𝓝 (Bminus h x y s)))
    (hUpper : ∀ h : SupportTilt g, ∀ x y : Lattice,
      ∀ hs : ℕ → SupportTilt g,
        (∀ n, h.val.1 < (hs n).val.1) → Tendsto hs atTop (𝓝 h) →
          Tendsto (fun n => Bminus (hs n) x y s) atTop (𝓝 (Bplus h x y s)) ∧
          Tendsto (fun n => Bplus (hs n) x y s) atTop (𝓝 (Bplus h x y s))) :
    (∀ h : SupportTilt g, ∀ x y : Lattice, ∀ hs : ℕ → SupportTilt g,
      (∀ n, (hs n).val.1 ≤ h.val.1) → Tendsto hs atTop (𝓝 h) →
        Tendsto (fun n => Bminus (hs n) x y s) atTop (𝓝 (Bminus h x y s))) ∧
    (∀ h : SupportTilt g, ∀ x y : Lattice, ∀ hs : ℕ → SupportTilt g,
      (∀ n, h.val.1 ≤ (hs n).val.1) → Tendsto hs atTop (𝓝 h) →
        Tendsto (fun n => Bplus (hs n) x y s) atTop (𝓝 (Bplus h x y s))) := by
  classical
  obtain ⟨D, _, happrox⟩ :=
    exists_dense_ordered_support_family_of_absolute_moment μ hmoment hμ g hg
  obtain ⟨_, hhom, _⟩ :=
    expected_rate_shape_geometry_of_absolute_moment μ g hmoment hg
  constructor
  · intro h x y v hv hlim
    obtain ⟨a, _, _, _, hab, hla, _, _, _, _⟩ := happrox h
    have ha : Tendsto (fun n => D (a n)) atTop (𝓝 h) :=
      tendsto_subtype_rng.mpr hla
    let lo : ℕ → SupportTilt g := fun n =>
      if (v n).val.1 < h.val.1 then v n else D (a n)
    have hloSide (n : ℕ) : (lo n).val.1 < h.val.1 := by
      dsimp only [lo]
      split_ifs with hn
      · exact hn
      · exact (hab n).1
    have hloLim : Tendsto lo atTop (𝓝 h) := hlim.if' ha
    have hLowerLimit := (hLower h x y lo hloSide hloLim).1
    rw [tendsto_def] at hLowerLimit ⊢
    intro U hU
    filter_upwards [hLowerLimit U hU] with n hn
    change Bminus (lo n) x y s ∈ U at hn
    change Bminus (v n) x y s ∈ U
    by_cases hstrict : (v n).val.1 < h.val.1
    · simpa only [lo, ite_eq_left hstrict] using hn
    · have hfirst : (v n).val.1 = h.val.1 :=
        le_antisymm (hv n) (le_of_not_gt hstrict)
      have hsame : v n = h := (supportTilt_coordinate_order g hhom (v n) h).2 hfirst
      rw [hsame]
      exact mem_of_mem_nhds hU
  · intro h x y v hv hlim
    obtain ⟨_, b, _, _, hab, _, hlb, _, _, _⟩ := happrox h
    have hb : Tendsto (fun n => D (b n)) atTop (𝓝 h) :=
      tendsto_subtype_rng.mpr hlb
    let hi : ℕ → SupportTilt g := fun n =>
      if h.val.1 < (v n).val.1 then v n else D (b n)
    have hhiSide (n : ℕ) : h.val.1 < (hi n).val.1 := by
      dsimp only [hi]
      split_ifs with hn
      · exact hn
      · exact (hab n).2
    have hhiLim : Tendsto hi atTop (𝓝 h) := hlim.if' hb
    have hUpperLimit := (hUpper h x y hi hhiSide hhiLim).2
    rw [tendsto_def] at hUpperLimit ⊢
    intro U hU
    filter_upwards [hUpperLimit U hU] with n hn
    change Bplus (hi n) x y s ∈ U at hn
    change Bplus (v n) x y s ∈ U
    by_cases hstrict : h.val.1 < (v n).val.1
    · simpa only [hi, ite_eq_left hstrict] using hn
    · have hfirst : h.val.1 = (v n).val.1 :=
        le_antisymm (hv n) (le_of_not_gt hstrict)
      have hsame : h = v n := (supportTilt_coordinate_order g hhom h (v n)).2 hfirst
      rw [← hsame]
      exact mem_of_mem_nhds hU

end LPP.Busemann
