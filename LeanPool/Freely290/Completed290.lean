/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

module

public import LeanPool.Freely290.Strong290OfCandidate32

/-! # Completed 290 -/

@[expose] public section
namespace Freely290

/-- The Bhargava–Hanke 290 theorem for the critical set specified in Core. -/
theorem strong290 : Strong290 := strong290_of_freely_seeds

theorem weak290 : Weak290 := weak290_of_strong290 strong290

end Freely290
