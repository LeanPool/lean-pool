/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Clutching.NullHomotopy
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.Basic
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.BumpExistence
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.Homotopy

/-!
# Clutching: Trivialization
-/

namespace ExoticFourSphere


@[expose] public section
noncomputable section

namespace Yamabe.Clutching.Classification

open Manifolds RoundSphere
open Set Filter Topology

venue X E4
variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [SmoothGroup G]
variable {B : Bundle X G} {s : Set X} {k : ℕ∞}

omit [MeasurableSpace X] [BorelSpace X] in
theorem SmoothlyContractible.frame (hs : SmoothlyContractible s) (hB : B.RegularOn k s) :
    ∃ f, B.SmoothFrameOn k f s := by
  obtain ⟨y, hy, h, hh, hm, h01⟩ := hs
  let : HasSmoothBumps k X := HasSmoothBumps.of_le le_top
  exact Bundle.frame_contractible (isLindelof_iff_lindelofSpace.mpr inferInstance) hB (hh.of_le
    le_top) hm hy
    (fun x hx => (h01 x hx).1) (fun x hx => (h01 x hx).2)

end Yamabe.Clutching.Classification

end

end

end ExoticFourSphere
