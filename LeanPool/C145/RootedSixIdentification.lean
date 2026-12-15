/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

/-
Attribution from the registered source NOTICE.
https://github.com/VanGogh7777/c145-lean/blob/089de25d19a3a637ab5dcd15afdb3ac1b59aac9f/rooted-six/NOTICE

C145 v0.7, Corollary 4
Copyright 2026 Mark Gladden

The C145 manuscript and AbPh-owned Lean code in this package are available
under the Apache License, Version 2.0. Mark Gladden (VanGogh7777) directs
the research and is the responsible maintainer. AI contributed to the
scientific development, formal proofs and verification. Preserve the
attribution for Lean, Mathlib and their respective dependencies.
-/

module

public import LeanPool.C145.RootedGraph

/-! The measured graph identification in C145 v0.7, Corollary 4. -/

@[expose] public section
noncomputable section

open Matrix C145.WeightedGraph C145.CyclicSpectral C145.ActualResponse
open C145.GraphSpectralRealization
open scoped BigOperators Topology ContDiff

namespace C145.RootedSix

/-- Corollary 4. A rooted source of at most six vertices is recovered
from ordinary terminal jets among normalized finite competitors. -/
theorem rootedSourceIdentification {m n : ℕ} {T : ℝ}
    (hT : 0 < T) (μ : ℝ) (hμ : 0 < μ)
    (W0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (W1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hs0 : W0.IsSymm) (hs1 : W1.IsSymm)
    (hn0 : ∀ v u, 0 ≤ W0 v u) (hn1 : ∀ v u, 0 ≤ W1 v u)
    (hc0 : (supportGraph W0 hs0).Connected) (hc1 : (supportGraph W1 hs1).Connected)
    (b0 : State m) (b1 : State n)
    (hcyc0 : KrylovCyclic (generator μ W0) b0)
    (hcyc1 : KrylovCyclic (generator μ W1) b1)
    (hm : m ≤ 5)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (r : Fin (m + 1))
    (hroot : ∀ v, b0 v = if v = r then σ else 0)
    (hnorm1 : (∑ v, b1 v ^ 2) = 1) :
    (∃ R0 : Input T → Path m T, IsGraphResponse hT μ W0 b0 R0 ∧ ContDiffAt ℝ 2 R0 0) ∧
    (∃ R1 : Input T → Path n T, IsGraphResponse hT μ W1 b1 R1 ∧ ContDiffAt ℝ 2 R1 0) ∧
    (∀ (R0 : Input T → Path m T) (R1 : Input T → Path n T),
      IsGraphResponse hT μ W0 b0 R0 → IsGraphResponse hT μ W1 b1 R1 →
      ContDiffAt ℝ 2 R0 0 → ContDiffAt ℝ 2 R1 0 →
      C145.PaperActualResponse.TerminalJetsAgree hT b0 R0 b1 R1 →
      m = n ∧ ∃ π : Fin (m + 1) ≃ Fin (n + 1),
        (∀ v u, generator μ W1 (π v) (π u) = generator μ W0 v u) ∧
        (∀ v, b1 (π v) = b0 v) ∧
        (∀ v u, laplacian W1 (π v) (π u) = laplacian W0 v u)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact C145.PaperActualResponse.exists_graph_C2_response hT μ hμ W0 hs0 hn0 hc0 b0 hcyc0
  · exact C145.PaperActualResponse.exists_graph_C2_response hT μ hμ W1 hs1 hn1 hc1 b1 hcyc1
  · intro R0 R1 hR0 hR1 hC0 hC1 hData
    exact C145.RootedSix.ordinary_jets_determine_rooted_graph hT μ hμ W0 W1
      hs0 hs1 hn0 hn1 hc0 hc1 b0 b1 hcyc0 hcyc1 hm σ hσ r hroot hnorm1
      R0 R1 hR0 hR1 hC0 hC1 hData.1 hData.2

end C145.RootedSix

end
