/-
Copyright (c) 2026 Lasse Rempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lasse Rempe
-/

module

public import LeanPool.EremenkosConjecture.ContinuumCounterexample
public import LeanPool.EremenkosConjecture.Theorem71Equicont
public import LeanPool.EremenkosConjecture.PalomarDefinitions

/-!
# Counterexamples to Eremenko's conjecture

Source: arxiv:2108.10256v5, doi:10.1090/jams/1049, url:https://github.com/LR-UK/EremenkosConjecture
Authors: Lasse Rempe
Status: verified
Main declarations: `EremenkosConjecture.Palomar.theorem_1_2`,
  `EremenkosConjecture.Palomar.theorem_7_1`, `EremenkosConjecture.Palomar.eremenko_conjecture_false`
Tags: holomorphic-dynamics, entire-functions, escaping-set, complex-approximation
MSC: 37F10, 30D05, 37B45
-/

/-!
Theorem 1.2 of Martí-Pete, Rempe and Waterman realizes a full compact continuum as an
escaping component. Theorem 7.1 identifies a ray in the Julia set whose endpoint is
its only escaping point. The remaining points on the ray have unbounded, non-escaping
orbits, and the ray is one component of the union of the Julia, escaping and bungee sets.

Lasse Rempe directed the Lean formalization, using Codex to develop the proofs. The port
uses the pinned Tau Ceti modules for conformal mapping and polynomial Runge approximation,
and uses Álvaro Begué's Jordan–Schönflies formalization from Lean Pool. For the original
sources and third-party notices, see
<https://github.com/LR-UK/EremenkosConjecture/tree/b58a02f268523621b842ef306386e7b8903a9a42>.
-/

@[expose] public section

open Set Function Filter

namespace EremenkosConjecture.Palomar

/-- Eremenko's conjecture is false: an escaping set can have a bounded
connected component. -/
theorem eremenko_conjecture_false :
    ∃ f : ℂ → ℂ, IsTranscendentalEntire f ∧
      ∃ z ∈ escapingSet f, ∃ R > (0 : ℝ),
        ∀ w ∈ connectedComponentIn (escapingSet f) z, ‖w‖ ≤ R := by
  obtain ⟨f, hf, _, hz, _, _, hc⟩ := EremenkosConjecture.theorem7_1_equicont
  refine ⟨f, hf, (0 : ℂ), hz, 1, by norm_num, ?_⟩
  intro w hw
  change w ∈ connectedComponentIn (ComplexDynamics.escapingSet f) 0 at hw
  rw [hc] at hw
  have he : w = 0 := Set.mem_singleton_iff.mp hw
  subst w
  norm_num

/-- Theorem 1.2: every nonempty full compact continuum is a connected
component of the escaping set of a transcendental entire function. -/
theorem theorem_1_2 (K : Set ℂ) (hK : IsCompact K)
    (hconn : IsConnected K) (hfull : IsConnected Kᶜ) :
    ∃ f : ℂ → ℂ, IsTranscendentalEntire f ∧
      ∃ z ∈ escapingSet f, connectedComponentIn (escapingSet f) z = K := by
  exact EremenkosConjecture.theorem1_2 K hK hconn hfull

/-- Theorem 7.1: There exists a transcendental entire function where:
the closed positive real ray lies in its Julia set, its endpoint escapes,
and every other point of the ray has an unbounded, non-escaping orbit.
The ray is separated from all other points with unbounded orbits and all other points of the
Julia set, and its endpoint is a one-point connected component of the escaping set. -/
theorem theorem_7_1 :
    let ray : Set ℂ := {z | 0 ≤ z.re ∧ z.im = 0}
    ∃ f : ℂ → ℂ, IsTranscendentalEntire f ∧
      ray ⊆ juliaSet f ∧
      (0 : ℂ) ∈ escapingSet f ∧
      ray \ {0} ⊆ bungeeSet f ∧
      connectedComponentIn (juliaSet f ∪ escapingSet f ∪ bungeeSet f) 0 = ray ∧
      connectedComponentIn (escapingSet f) 0 = {0} := by
  exact EremenkosConjecture.theorem7_1_equicont

end EremenkosConjecture.Palomar
