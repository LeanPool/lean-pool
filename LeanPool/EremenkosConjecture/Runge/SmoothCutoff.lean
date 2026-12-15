/-
Copyright (c) 2026 Lasse Rempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lasse Rempe
-/
module

public import LeanPool.EremenkosConjecture.FunctionTheory.Smooth.Cutoff

/-!
# Compatibility names for smooth cutoff and compact extension

The original proofs now live in FunctionTheory.Smooth.Cutoff, so they can also
be reused by smooth conformal corrections. Both original Runge declarations
remain available with exactly their previous statements.
-/

@[expose] public section

namespace Runge

export FunctionTheory (exists_smooth_cutoff exists_smooth_compact_extension)

end Runge
