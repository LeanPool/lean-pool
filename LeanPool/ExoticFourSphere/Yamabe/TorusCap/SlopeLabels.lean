/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Basic
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Chambers.Labels

/-!
# Torus Cap: Slope Labels
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Slope
open Yamabe.Monopole Yamabe.TorusCap.Chambers

/-- Logs at which the surgery comparison needs both closed and cut-open counts. -/
def labels : Slope → Set TorusAngles
  | .old => labels₂
  | .new => labels₃

@[simp] theorem labels_old : old.labels = labels₂ := rfl
@[simp] theorem labels_new : new.labels = labels₃ := rfl

end Yamabe.TorusCap.Slope

end

end

end ExoticFourSphere
