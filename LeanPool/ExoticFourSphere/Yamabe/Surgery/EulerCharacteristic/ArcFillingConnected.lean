/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ArcTorus.Manifold
import LeanPool.ExoticFourSphere.Yamabe.Surgery.EulerCharacteristic.BlocksConnected
import LeanPool.ExoticFourSphere.Yamabe.Surgery.TorusSurgery.OperationConnected

/-!
# Euler Characteristic: Arc Filling Connected
-/

namespace ExoticFourSphere

public section

namespace Yamabe.Surgery.EulerCharacteristic

@[instance] theorem after_connected : ConnectedSpace arcFilling :=
  ArcTorus.operation.isMarking.connectedSpace ArcTorus.surgery_good TorusSurgery.thin_arc

end Yamabe.Surgery.EulerCharacteristic

end
end ExoticFourSphere
