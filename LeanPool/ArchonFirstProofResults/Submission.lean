/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ArchonFirstProofResults.FirstProof4.Problem4
public import LeanPool.ArchonFirstProofResults.FirstProof6.Problem6
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_harmonic_mean_inequality_full :
    ∀ (n : ℕ),
      2 ≤ n →
        ∀ (p q : Polynomial ℝ),
          p.Monic →
            q.Monic →
              p.natDegree = n →
                q.natDegree = n →
                  (∀ (z : ℂ), (Polynomial.map (Algebra.algebraMap ℝ ℂ) p).IsRoot z → z.im = 0) →
                    (∀ (z : ℂ), (Polynomial.map (Algebra.algebraMap ℝ ℂ) q).IsRoot z → z.im = 0) →
                      Problem4.invPhiNPoly n (p ⊞[n] q) ≥
                        Problem4.invPhiNPoly n p + Problem4.invPhiNPoly n q :=
  _root_.Problem4.harmonic_mean_inequality_full

public theorem problem_exists_eps_light_subset.{u_1} :
    ∀ {V : Type u_1} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (ε : ℝ),
      0 < ε →
        ε ≤ 1 →
          ∃ (S : Finset V),
            Problem6.IsEpsLight G ε S ∧ ε / 256 * (↑(Fintype.card V) : ℝ) ≤ (↑S.card : ℝ) :=
  _root_.Problem6.exists_eps_light_subset
