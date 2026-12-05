/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Dirac.Symbol
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.ChiralAction
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.CliffordSymbol
import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeActions
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Gram.Basic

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

theorem matter_adj : AdjointSymbols SpinGaugeGroup.rotRep SpinGaugeGroup.pos SpinGaugeGroup.neg
    Spinor.cliff Spinor.cliff' (Gram.std Spinor) (Gram.std Spinor) := by
  have ho (k) (e f : E4) : ⟪SpinGaugeGroup.rotRep k e, SpinGaugeGroup.rotRep k f⟫ = ⟪e, f⟫ :=
    (SO4.val (SpinGaugeGroup.rot k)).inner_map_map _ _
  exact ⟨⟨ho, SpinGaugeGroup.cliff_pos⟩, ⟨ho, SpinGaugeGroup.cliff'_neg⟩, .std _, .std _,
    SpinGaugeGroup.inner_pos, SpinGaugeGroup.inner_neg, Spinor.inner_cliff⟩

end Yamabe.Dirac

end
end
end ExoticFourSphere
