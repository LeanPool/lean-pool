/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Decoder.Spec
import LeanPool.ABCConjecture.Decoder.OrbitProof
import LeanPool.ABCConjecture.Decoder.PacketRealize
import LeanPool.ABCConjecture.Decoder.Robust

/-!
# Decoder theorem

Here we combine orbit construction, packet/interpolation, and robust decoding
to obtain the specification used in Assembly.
-/

namespace OAI.NumberTheory.ABC.Decoder

/-- Strong packet systems with robust decoding exist for all sufficiently large `q`. -/
public theorem decoder : Spec :=
  spec_of_orbit_frame orbitStatement frame_realize

end OAI.NumberTheory.ABC.Decoder
