/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanRadiationPressureDerivation. -/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.AreaLongWave
public import LeanPool.LatticeDiracDerivation.Gauge.Noether

/-! # Exact planar reduction of the three-dimensional C19 update -/

@[expose] public section
namespace RadiationPressure

open LeanDirac C19Core.CoarseGraining
open scoped BigOperators
noncomputable section

/-- Longitudinal plane of the six-site periodic grid. -/
abbrev Plane := ZMod 6

/-- The C19 neighbors descend to the longitudinal coordinate of a uniform plane. -/
def geometry : C19Lattice Plane where
  neighbor z n := z + (c19Coord 2 n : Plane)
  neighbor_reverse z n := by simp [c19_reverse_coord]

theorem planarStencil (f : VectorLayer Plane) (z : Plane) :
    vectorStencil geometry f z =
      (12 : ℝ) • (f (z + 1) - f z) + (12 : ℝ) • (f (z - 1) - f z) := by
  norm_num [vectorStencil, geometry, c19Coord, c19Weight, Fin.sum_univ_succ, sub_eq_add_neg]
  module

/-- The test is on the ordinary cubic C19 lattice, with transverse uniformity. -/
def lift (q : State Plane) : State (PeriodicCubicSite 6) :=
  ⟨fun i => q.psi (i 2), fun i => q.chi (i 2)⟩

theorem lift_advance (h : ℝ) (old now : State Plane) :
    LeanGauge.advance h (c19Bond (periodicC19Geometry 6)) (lift old) (lift now) =
      lift (LeanGauge.advance h (c19Bond geometry) old now) := by
  rw [← stateOfLayer_vectorLayer (LeanGauge.advance h (c19Bond (periodicC19Geometry 6))
    (lift old) (lift now)),
    ← stateOfLayer_vectorLayer (lift (LeanGauge.advance h (c19Bond geometry) old now))]
  congr 1
  rw [native_vector_step]
  funext i
  have small := congrFun (native_vector_step geometry h old now) (i 2)
  change _ = vectorLayer (LeanGauge.advance h (c19Bond geometry) old now) (i 2)
  rw [small]
  rfl

/-- Both time layers are reflected together. This symmetry includes live chi. -/
def mirror (q : State Plane) : State Plane := ⟨fun i => q.psi (-i), fun i => q.chi (-i)⟩

theorem mirror_advance (h : ℝ) (old now : State Plane) :
    LeanGauge.advance h (c19Bond geometry) (mirror old) (mirror now) =
      mirror (LeanGauge.advance h (c19Bond geometry) old now) := by
  rw [← stateOfLayer_vectorLayer (LeanGauge.advance h (c19Bond geometry) (mirror old) (mirror now)),
    ← stateOfLayer_vectorLayer (mirror (LeanGauge.advance h (c19Bond geometry) old now))]
  congr 1
  rw [native_vector_step]
  funext i
  have small := congrFun (native_vector_step geometry h old now) (-i)
  change _ = vectorLayer (LeanGauge.advance h (c19Bond geometry) old now) (-i)
  rw [small]
  have st : vectorStencil geometry (channels ∘ vectorLayer (mirror now)) i =
      vectorStencil geometry (channels ∘ vectorLayer now) (-i) := by
    rw [planarStencil, planarStencil]
    simp only [Function.comp_apply]
    change (12 : ℝ) • (channels (vectorLayer now (-(i + 1))) - channels (vectorLayer now (-i))) +
        (12 : ℝ) • (channels (vectorLayer now (-(i - 1))) - channels (vectorLayer now (-i))) = _
    rw [show -(i + 1) = -i - 1 by ring, show -(i - 1) = -i + 1 by ring]
    exact add_comm _ _
  change 2 • vectorLayer now (-i) - vectorLayer old (-i) + h ^ 2 •
      (localForce (vectorLayer now (-i)) + transportResponse (vectorLayer now (-i))
        (vectorStencil geometry (channels ∘ vectorLayer (mirror now)) i)) = _
  rw [st]
  rfl

end
end RadiationPressure
