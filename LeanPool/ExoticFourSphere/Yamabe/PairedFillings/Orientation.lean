/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.PairedFillings.Compatibility
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundleGeometry.CoframeIdentities

/-!
# Paired Fillings: Orientation
-/

namespace ExoticFourSphere

namespace Yamabe

open Manifolds TorusCap

/-- Repackage orientation hypotheses of a PairedFillings as positivity
of each gluing. -/
public theorem PairedFillings.Compatible.pos {a : PairedFillings} (h : a.Compatible) (p : Slope) :
    (a.glue p).Oriented a.exteriorOrientation DiskBundle.orient (a.orientation p)
      threeTorusOrientation where
  left := h.left p
  right := h.right p
  tube := h.positive_filling_collar p
  leftTube := by rw [h.left_collar]; exact h.positive_exterior_collar
  rightTube := by rw [h.right_collar]; exact coframe_identities.tube_pos p

end Yamabe

end ExoticFourSphere
