/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.CentralDiff
public import LeanPool.OrdinaryChowla.PrimeTwist.CentralGraph

/-!
# Polynomial comparison edges

The left factors are degree-bounded but may vary with both labels.
Their bounds extend to the finite enlarged window by interpolation.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α : Type*} [Fintype α] {B : Bracket α} {N : ℕ}
  {vx vy : ℕ → α → ℝ} {zx zy : ℕ → ℝ} {p q : ℕ} {c : α → ℤ} {D : ℕ → ℤ}
  {K b r t Z : ℝ}

/-- Polynomial left factor and the exact group identity. The bound on
the left factor is imposed only on the original comparison window. -/
structure PolynomialEdge (B : Bracket α) (N : ℕ)
    (vx vy : ℕ → α → ℝ) (zx zy : ℕ → ℝ) (p q : ℕ)
    (c : α → ℤ) (D : ℕ → ℤ) (K b r : ℝ) where
  /-- Horizontal error polynomials on the edge. -/
  e : α → Polynomial ℝ
  /-- Central error polynomial on the edge. -/
  g : Polynomial ℝ
  edeg : ∀ i, (e i).natDegree ≤ N
  gdeg : g.natDegree ≤ N
  esmall : ∀ t : ℝ, |t - b| ≤ r → ∀ i, |(e i).eval t| ≤ K
  gsmall : ∀ t : ℝ, |t - b| ≤ r → |g.eval t| ≤ K
  horizontal : ∀ t : ℝ, vectorEval N vx (q * t) =
    (fun i => (e i).eval t) + vectorEval N vy (p * t) + fun i => (c i : ℝ)
  central : ∀ t : ℝ,
    coeffEval N zx (q * t) - coeffEval N zy (p * t) = rightEval N D t + g.eval t +
      B.apply (fun i => (e i).eval t) (vectorEval N vy (p * t)) +
      B.apply ((fun i => (e i).eval t) + vectorEval N vy (p * t)) (fun i => c i)

theorem PolynomialEdge.comparison
    (e : PolynomialEdge B N vx vy zx zy p q c D K b r) (ht : |t - b| ≤ r) :
    CentralComparison B N vx vy zx zy p q (fun i => c i) (rightEval N D t) K t :=
  ⟨_, _, e.esmall t ht, e.gsmall t ht, e.horizontal t, e.central t⟩

theorem PolynomialEdge.enlarge
    (e : PolynomialEdge B N vx vy zx zy p q c D K b r) (hK : 0 ≤ K) (hr : 0 < r)
    (ht : |t - b| ≤ Z * r) (hZ : 1 ≤ Z)
    {K' : ℝ} (hm : windowCost N * K * (((N : ℝ) + 1) * Z) ^ N ≤ K') :
    CentralComparison B N vx vy zx zy p q (fun i => c i) (rightEval N D t) K' t :=
  ⟨fun i => (e.e i).eval t, e.g.eval t,
    fun i => (window_extension (e.edeg i) hK hr (fun s hs => e.esmall s hs i) ht hZ).trans hm,
    (window_extension e.gdeg hK hr e.gsmall ht hZ).trans hm, e.horizontal t, e.central t⟩

end Chowla.PrimeTwist.Spectrum
