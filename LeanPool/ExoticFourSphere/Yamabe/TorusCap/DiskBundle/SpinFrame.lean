/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Shift
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.FramedBundle.Collar

/-!
# Disk Bundle: Spin Frame
-/

namespace ExoticFourSphere


@[expose] public section
noncomputable section
namespace Yamabe.TorusCap.DiskBundle
open Yamabe.Manifolds Yamabe.Monopole

/-- SO frame data on the cigar. -/
abbrev framedTangentBundle (p : Slope) : FramedBundle DiskBundle Tor3 SO4 :=
  ⟨1, fun z => shift p (z.2 1)⟩

end Yamabe.TorusCap.DiskBundle

end

end

end ExoticFourSphere
