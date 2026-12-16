/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Decoder.Packet
public import LeanPool.ABCConjecture.Decoder.GroupDefs
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Basic.Real.Basic

/-!
# Quantitative and interpolation predicates for packet families

Indexing by integral masks suffices. Along a simple-root line, any single
packet basis element at an integer node is the value of a low-degree
polynomial whose first few Taylor coefficients at all integer nodes lie
in prescribed (slightly larger) packets.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Decoder

open Polynomial

/-- Population, size, and interpolation conditions for a packet at one prime. -/
structure Packet.Strong {s p : ℕ} [Fact p.Prime] (P : Packet (G s ℤ) p)
    (a : ℝ) (q : ℕ) : Prop where
  dim : (Fintype.card P.V : ℝ) ≤ (8 * (s : ℝ)^2 / a)^(s^3 : ℕ) * Fintype.card P.B
  pop : Fintype.card P.V ≤ (4 * s^2 * q * p^s + 1)^(s^3)
  line : ∀ (σ : ℝ), 0 < σ → σ ≤ a / (2 * (s : ℝ)^3) → (s : ℝ)^3 ≤ σ * q →
    ∃ B : G s ℤ → Submodule (ZMod p) (P.V → ZMod p),
      (∀ g, LinearMap.range (P.F g).mulVecLin ≤ B g) ∧
      (∀ g, (Module.finrank (ZMod p) (B g) : ℝ) ≤
        (1 + 4 * (s : ℝ)^3 * σ / a) * Fintype.card P.B) ∧
      ∀ (g : G s ℤ) (i : Fin s) (t : ℤ) (b : P.B),
        ∃ w : P.V → Polynomial (ZMod p),
          (∀ v, (w v).natDegree ≤ 4 * s^2 * q) ∧
          (∀ v, (w v).eval (t : ZMod p) = P.F (g * simple i t) v b) ∧
          ∀ (x : ℤ) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
            (fun v => (taylor (x : ZMod p) (w v)).coeff h) ∈ B (g * simple i x)

/-- Strength of the packets at arbitrarily large primes with the same aperture parameters. -/
def PacketSys.Strong {s : ℕ} (P : PacketSys (G s ℤ))
    (a : ℝ) (q : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], (P p).Strong a q

end OAI.NumberTheory.ABC.Decoder
