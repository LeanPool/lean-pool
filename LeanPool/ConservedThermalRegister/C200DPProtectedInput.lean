/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200DPProtectedRun
public import LeanPool.ConservedThermalRegister.C200DPRoutedNative

/-! # Charge-preserving use of the independent DP circuit at both physical inputs -/

@[expose] public section

namespace C200.Protected.Gates

open U3 C200.Coding C200.Coding.InnerBits Resource InnerScan Polynomial

/-- Synthesize the original Gaussian cells, distribute their bits with the
    already charged routing, and run the compact paid native DP. Neither the
    table of probabilities nor the final DP table is an input. -/
def paidSource {R k : Nat} (L b B : Nat) (boxes : Fin R → Box) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) :=
  let rows := Vector.ofFn fun j : Fin R => rowCircuit (Parameter.boxCells (boxes j) b B)
  let h := jointWidth b L R
  let a := Vector.ofFn fun j : Fin R => SiteArray.build (fun i => pad h (rows[j].rows.get i))
  let q := paidDP L h blank read (fun j => a[j].get) L
  (q.1, R * ((2 * b + 1) * (2 * h + 1)) + q.2)

/-- The two implementation-valued pairs agree exactly, not merely their
    rounded probabilities or final values taken as uncharged integers. -/
theorem paidSource_exact {R k : Nat} (L b B : Nat) (boxes : Fin R → Box) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) :
    paidSource L b B boxes blank read = sourceRouted L b B boxes blank read := by
  simp only [paidSource, sourceRouted, paidDP_exact]

/-- The existing original-depth polynomial now applies to the independently
    metered routed computation with no changed terms or hidden indexing. -/
theorem paidSource_native_poly {R k : Nat} (M prec D B : Nat) (boxes : Fin R → Box)
    (blank : Fin R) (read : Fin (k + 1) → Fin R) :
    let L := geom M D
    let b := 2 * (prec * L)
    (paidSource L b B boxes blank read).2 ≤ (routedNativePolynomial M prec k R).eval D :=
  by
  simp only [paidSource_exact]
  exact (routedNative_poly M prec D B boxes blank read).2

end C200.Protected.Gates
