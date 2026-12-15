/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Dirac.MatterAdjoint

/-!
# The matter Clifford representation
-/

namespace ExoticFourSphere

public section
noncomputable section
namespace Yamabe.Dirac
open Manifolds Set Filter Topology
open scoped RealInnerProductSpace Yamabe.NormedInstances

open Monopole

/-- Spinor symbol. -/
@[expose, implicit_reducible]
def spinorCliffordPair : CliffordPair SpinGaugeGroup.rotRep Spinor Spinor where
  ρ := SpinGaugeGroup.pos
  τ := SpinGaugeGroup.neg
  σ := Spinor.cliff
  ς := Spinor.cliff'
  g := Gram.std Spinor
  h := Gram.std Spinor
  adj := matter_adj
  cliff := Spinor.cliff'_cliff
  cliff' := Spinor.cliff_cliff'

@[simp] lemma spinorCliffordPair_ρ : spinorCliffordPair.ρ = SpinGaugeGroup.pos := rfl
@[simp] lemma spinorCliffordPair_τ : spinorCliffordPair.τ = SpinGaugeGroup.neg := rfl
@[simp] lemma spinorCliffordPair_σ : spinorCliffordPair.σ = Spinor.cliff := rfl
@[simp] lemma spinorCliffordPair_ς : spinorCliffordPair.ς = Spinor.cliff' := rfl
@[simp] lemma spinorCliffordPair_g : spinorCliffordPair.g = Gram.std Spinor := rfl
@[simp] lemma spinorCliffordPair_h : spinorCliffordPair.h = Gram.std Spinor := rfl

end Yamabe.Dirac

end

end

end ExoticFourSphere
