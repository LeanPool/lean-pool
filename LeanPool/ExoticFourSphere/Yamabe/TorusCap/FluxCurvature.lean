/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.FluxCurl
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeAd
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.GaugeGroupLie
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.Connection
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.Curvature
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.FiniteProducts
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Lie.Bracket

/-! Curvature of the connection of a trace. -/

namespace ExoticFourSphere

public section
namespace Yamabe.TorusCap

open Set Manifolds Monopole
open scoped Yamabe.NormedInstances


lemma adj_bracket_eq (x y : GaugeAlgebra) :
    Lie.ad AdjointGaugeGroup x y = GaugeAlgebra.bracket x y := by
  have h := (AdjointGaugeGroup.proj.comp GaugeGroup.proj).dLie_ad x y
  rw [SmoothGroupHom.dLie_comp, AdjointGaugeGroup.dLie_proj, GaugeGroup.dLie_proj] at h
  exact h.symm

lemma curvature_sliceConnection {u : Tor3 → TangentialFiber} (hu : Smooth 1 u) (y : Tor3)
    (i j : Fin 3) :
    (1 : Bundle Tor3 AdjointGaugeGroup).curvature (sliceConnection u) y ![Hexagonal.e i,
      Hexagonal.e j] =
      (sliceDerivative i u y).connection j - (sliceDerivative j u y).connection i
        + GaugeAlgebra.bracket ((u y).connection i) ((u y).connection j) := by
  rw [Bundle.curvature, Bundle.one_curvatureWithin_apply, sliceConnection_e, sliceConnection_e,
    adj_bracket_eq]
  exact congrArg (· + _) (dr_sliceConnection hu y i j)

lemma curvature_hex {u : Tor3 → TangentialFiber} (hu : Smooth 1 u)
    {A : Connection Tor3 AdjointGaugeGroup}
    (ha : ∀ y i, A y (Hexagonal.e i) = (u y).connection i) (y : Tor3) (i j : Fin 3) :
    (1 : Bundle Tor3 AdjointGaugeGroup).curvature A y ![Hexagonal.e i, Hexagonal.e j] =
      (sliceDerivative i u y).connection j - (sliceDerivative j u y).connection i
        + GaugeAlgebra.bracket ((u y).connection i) ((u y).connection j) := by
  have h : A = sliceConnection u := funext fun x => Hexagonal.clm_ext fun k =>
    (ha x k).trans (sliceConnection_e u x k).symm
  rw [h]
  exact curvature_sliceConnection hu y i j

end Yamabe.TorusCap

end

end ExoticFourSphere
