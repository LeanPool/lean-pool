/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.RoundSphere.Stereographic
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.LocalFrames
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.SmoothGroupHom.SmoothHom
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold
import LeanPool.ExoticFourSphere.Yamabe.Clutching.Trivialization
import LeanPool.ExoticFourSphere.Yamabe.RoundSphere.StereographicCharts

/-!
# Round Sphere: Punctured Frames
-/

namespace ExoticFourSphere


public section

namespace Yamabe.RoundSphere

open Manifolds
open Set Filter Topology

venue X E4

variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [SmoothGroup G]

variable {k : ℕ∞} {B : Bundle X G}

omit [MeasurableSpace X] [BorelSpace X] in
theorem StereographicCharts.frame (s : StereographicCharts X) (hB : B.RegularOn k s.region) :
    ∃ f, B.SmoothFrameOn k f s.region := by
  exact (Clutching.Classification.SmoothlyContractible.stereo s).frame hB

omit [MeasurableSpace X] [BorelSpace X] in
theorem DiffeomorphicSphere.frame_compl (hs : DiffeomorphicSphere X) (x : X)
    (hB : B.RegularOn k {x}ᶜ) :
    ∃ f, B.SmoothFrameOn k f {x}ᶜ := by
  obtain ⟨s,rfl⟩ := hs.punctured x
  exact s.frame hB

end Yamabe.RoundSphere

end
end ExoticFourSphere

namespace ExoticFourSphere


public section

namespace Yamabe.RoundSphere

open Manifolds
open Set Filter Topology

venue X E4

variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [SmoothGroup G]

variable {k : ℕ∞} {B : Bundle X G}

end Yamabe.RoundSphere

end

end ExoticFourSphere
