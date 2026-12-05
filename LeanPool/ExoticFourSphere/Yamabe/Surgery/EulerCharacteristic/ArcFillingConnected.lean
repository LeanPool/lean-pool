/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ArcTorus.Manifold
import LeanPool.ExoticFourSphere.Yamabe.Surgery.EulerCharacteristic.BlocksConnected
import LeanPool.ExoticFourSphere.Yamabe.Surgery.TorusSurgery.OperationConnected

namespace OAI

public section

namespace Yamabe.Surgery.EulerCharacteristic

@[instance] theorem after_connected : ConnectedSpace arcFilling :=
  ArcTorus.operation.isMarking.connectedSpace ArcTorus.surgery_good TorusSurgery.thin_arc

end Yamabe.Surgery.EulerCharacteristic

end
end OAI
