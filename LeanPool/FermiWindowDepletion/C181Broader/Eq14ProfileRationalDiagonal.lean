/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Analysis.Normed.Group.Real

/-! # Eq14 Profile Rational Diagonal -/

public section
noncomputable section
open Set Filter Function
open scoped Topology

namespace C181Broader

/-- Exact rational diagonal compactness for a sequence of bounded monotone
profiles. The product is indexed by all rational depths; the extracted
subsequence is common to every rational coordinate. -/
theorem eq14_bounded_antitone_rational_subsequence (B : ℝ) (f : ℕ → ℝ → ℝ)
    (hB : ∀ j t, f j t ∈ Icc (0 : ℝ) B) (hf : ∀ j, Antitone (f j)) :
    ∃ (g : ℚ → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Antitone g ∧ (∀ q, g q ∈ Icc (0 : ℝ) B) ∧
      ∀ q : ℚ, Tendsto (fun j : ℕ => f (φ j) (q : ℝ)) atTop (𝓝 (g q)) := by
  let K := ℚ → ↥(Icc (0 : ℝ) B)
  let curve (j : ℕ) : K := fun q => ⟨f j (q : ℝ), hB j q⟩
  have hc : IsCompact (univ : Set K) := isCompact_univ
  obtain ⟨u, -, φ, hφ, hLim⟩ := hc.isSeqCompact (x := curve) (fun _ => mem_univ _)
  let g (q : ℚ) : ℝ := (u q).val
  have hq (q : ℚ) : Tendsto (fun j : ℕ => f (φ j) (q : ℝ)) atTop (𝓝 (g q)) :=
    (continuous_subtype_val.tendsto (u q)).comp ((tendsto_pi_nhds.mp hLim) q)
  refine ⟨g, φ, hφ, ?_, (fun q => (u q).property), hq⟩
  intro p q hpq
  have hle : (p : ℝ) ≤ (q : ℝ) := Rat.cast_le.mpr hpq
  exact le_of_tendsto_of_tendsto' (hq q) (hq p) (fun j => hf (φ j) hle)

end C181Broader
