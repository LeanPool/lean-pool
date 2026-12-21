/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Logic.Encodable.Basic

/-! # Basis partial sum -/

@[expose] public section



namespace GaussianAnalysis

/-- The first `n` terms of the Gaussian series in the encoded Hilbert basis. -/
noncomputable def basisPartialSum {H Ω ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Encodable ι] (b : HilbertBasis ι ℝ H)
    (W : H → Ω → ℝ) (n : ℕ) (h : H) (ω : Ω) : ℝ :=
  ∑ m ∈ Finset.range n,
    match Encodable.decode₂ ι m with
    | none => 0
    | some i => inner ℝ (b i) h * W (b i) ω

end GaussianAnalysis

end
