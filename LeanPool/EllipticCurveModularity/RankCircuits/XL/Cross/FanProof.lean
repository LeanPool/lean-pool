/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Cross.Fan
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Iw.Beam
import LeanPool.EllipticCurveModularity.RankCircuits.XL.Cross.Chart
import LeanPool.EllipticCurveModularity.RankCircuits.XL.Cross.Expand
import LeanPool.EllipticCurveModularity.RankCircuits.XL.Cross.Detection
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Iw.BeamProof

/-! # Proof of the fan detection property -/

public section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto

/-- Reconstruction probes with quadrant and approximation properties. -/
instance fan : Fan where
  detect := by
    intro p hp M B hB
    obtain ⟨L,w⟩ := exists_mesh hp M hB
    refine ⟨2*L, mul_ne_zero (by decide) w.ne, ?_⟩
    intro t d s hs
    obtain ⟨k,h⟩ := jumps_detect two hp d hs
    have aim := aimed_of_jumpN h
    exact ⟨{
      b := probe B k
      zero := probe_zero B k
      sparse := fun _ => probe_sparse
      hecke := fun _ hq => probe_hecke hq
      weight := weight B k
      expand := fun _ fix => probe_expand hp w.bound aim fix
      vanish := fun _ => w.vanish aim
      periodic := fun _ fix _ _ e => w.periodic k fix e
      approx := fun short => w.approx aim short
    }, probe_one_ne h⟩

end OAI.NumberTheory.RankCircuits.XL.Cross
