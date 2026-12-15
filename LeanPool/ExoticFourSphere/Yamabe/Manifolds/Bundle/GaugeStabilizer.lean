/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Boundary
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Pullback
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.SmoothPaths
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.TransportLaws
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.ConnectionExistence
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import LeanPool.ExoticFourSphere.Yamabe.Monopole.ConfigurationJoin

/-!
PT proof of stabilizer uniqueness. Joining to a connection on the
combined bundle allows propagation of the gauge itself, not just
its image in the adjoint bundle.
-/

namespace ExoticFourSphere

namespace Yamabe.Manifolds.Bundle

open Monopole
open scoped Yamabe.NormedInstances
venues X E
variable [HasBoundaryCharts X ⊤] [PreconnectedSpace X]
variable {B : Bundle X SpinGaugeGroup} {z : Configuration X} {g : X → SpinGaugeGroup}

omit [MeasurableSpace X] [BorelSpace X] in
public theorem gauge_eq_one_of_act (hB : B.Regular ⊤)
    (hz : B.SmoothConfig 1 z) (hg : B.Gauge B 1 g) (h : B.act B g z = z)
    {x : X} (hx : g x = 1) : g = 1 := by
  -- Choose any connection on the rotation bundle, allowing us
  -- to regard the gauge connection as a genuine combined connection.
  obtain ⟨α, hα⟩ := hB.rotationBundle.exists_conn
  let A := joinConn α z.A
  have hB1 : B.Regular 1 := hB.of_le le_top
  have hA : B.SmoothConnection 1 A := (smoothConnection_joinConn_iff hB1).mpr ⟨hα.of_le le_top,
    hz.A⟩
  have he : B.gauge B g A = A := by
    refine (gauge_joinConn_fixed rfl hg α z.A).trans ?_
    change joinConn α (B.act B g z).A = A
    rw [h]
  funext y
  obtain ⟨γ, hγ, h0, h1⟩ := exists_smooth_path ⊤ x y
  have hγ1 : Smooth 1 γ := hγ.of_le le_top
  have hpt := parallelTransport_gauge hB1 hB1 hA hg.smoothBundleMap hγ1.smoothOn
  rw [he, h1, h0, hx, inv_one, mul_one] at hpt
  exact mul_right_cancel (hpt.symm.trans (one_mul _).symm)

end Yamabe.Manifolds.Bundle

end ExoticFourSphere

namespace ExoticFourSphere

/-!
# Gauge stabilizers

A stabilizing gauge that is the identity at a point is the identity.
A configuration witnessing pointwise freeness of its spinor somewhere is
therefore free.
-/

public section

namespace Yamabe.Manifolds.Bundle

open Monopole
open scoped Yamabe.NormedInstances
venues X E
variable [HasBoundaryCharts X ⊤] [PreconnectedSpace X]
variable {B : Bundle X SpinGaugeGroup} {z : Configuration X} {g : X → SpinGaugeGroup}

omit [MeasurableSpace X] [BorelSpace X] in
theorem gauge_eq_one_of_act_of_free (hB : B.Regular ⊤)
    (hz : B.SmoothConfig 1 z) (hg : B.Gauge B 1 g) (h : B.act B g z = z)
    (hf : ∃ x, ∀ u : SpinGaugeGroup, SpinGaugeGroup.rot u = 1 → SpinGaugeGroup.pos u (z.v x)
      = z.v x → u = 1) :
    g = 1 := by
  obtain ⟨x, hx⟩ := hf
  have he := congrArg (fun c : Configuration X => c.v x) h
  exact gauge_eq_one_of_act hB hz hg h (x := x) (hx (g x) (hg.2 x) he)

end Yamabe.Manifolds.Bundle

end

end ExoticFourSphere
