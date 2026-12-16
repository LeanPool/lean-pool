/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

/-! Numerical degrees shared by the effective structure, covering, and embedding bounds. -/

@[expose] public section
namespace BGT

/-- Degree of the packing exponent at the integral doubling parameter. -/
def explicitPackingExponent : Nat := 260

/-- Degree of the rank and step bounds in the explicit structure theorem. -/
def explicitRankExponent : Nat := explicitPackingExponent + 1

/-- Degree in the singly exponential loss bound for the sharp local theorem. -/
def explicitLossExponent : Nat := 154 + 155

/-- Degree in the singly exponential coset covering bound. -/
def explicitCoverExponent : Nat := 9 + explicitPackingExponent * 2

/-- Degree in the group embedding's approximate-group bound. -/
def explicitEmbeddingCoverExponent : Nat := 10 + explicitPackingExponent

/-- Degree in the group embedding's volume bound. -/
def explicitEmbeddingVolumeExponent : Nat := 1100

/-- Degree of the word-length budget for monitoring the projected action. -/
def monitoringExponent : Nat := 1200

/-- Degree of the number of monitored scales. -/
def monitoringEndpointExponent : Nat := monitoringExponent + 1

/-- Degree of the upper word-length bound for the projected slab. -/
def slabExponent : Nat := 2500

/-- Degree of the power in the long-root density loss. -/
def longRootLossExponent : Nat := 3501

end BGT
