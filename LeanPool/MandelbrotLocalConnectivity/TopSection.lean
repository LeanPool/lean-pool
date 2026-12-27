/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.MovingC
public import LeanPool.MandelbrotLocalConnectivity.Transport

/-! # The top theorem with the marked motion and the dynamics at the root proved -/

public section

open Set Filter Topology Metric Complex

namespace MLC

/-- the two statements of Slodkowski's theorem in the library are the same -/
lemma transport_slodkowski (h : Moving.Slodkowski) : Transport.Slodkowski := fun S m h0 h1 h2 => by
  obtain ⟨M, hM⟩ := h S m h0 h1 h2
  exact ⟨⟨M.H, M.start, M.hol, M.cont, M.cont_symm⟩, hM⟩

end MLC
