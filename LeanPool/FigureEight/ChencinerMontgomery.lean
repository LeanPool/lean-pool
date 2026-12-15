/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Shooting.Chunks
import LeanPool.FigureEight.Certificate.Existence
import LeanPool.FigureEight.Shooting.FigureEight
import Mathlib.Tactic.IntervalCases

/-!
# The Chenciner–Montgomery figure-eight

Existence of a figure-eight choreography of three equal masses, by a computer-assisted
shooting argument whose interval computations are checked by the Lean kernel.
-/

@[expose] public section

namespace Fig8C

/-- The kernel-checked existence certificate: ten secant chunks and four point runs. -/
theorem cert : Cert := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    interval_cases k
    · exact cert_chunk_0
    · exact cert_chunk_1
    · exact cert_chunk_2
    · exact cert_chunk_3
    · exact cert_chunk_4
    · exact cert_chunk_5
    · exact cert_chunk_6
    · exact cert_chunk_7
    · exact cert_chunk_8
    · exact cert_chunk_9
  · change run hd (fun _ => true) (100 + 100) Xpt = some Ppt1
    rw [run_add, cert_point_1, Option.bind_some]
    exact cert_point_2
  · change run hd (fun _ => true) (100 + 100) Ppt1 = some Ppt2
    rw [run_add, cert_point_3, Option.bind_some]
    exact cert_point_4

end Fig8C

namespace Figure8

/-- There is a figure-eight choreography for three equal masses at some positive period.
The shooting proof gives the existence conclusion in the project’s formulation.
Chenciner–Montgomery (2000, §2) give a variational proof for any prescribed positive period
with explicit zero center of mass and zero angular momentum. -/
theorem chenciner_montgomery : ∃ x T, IsFigureEight 3 x T :=
  Fig8C.fig8_of_cert Fig8C.cert

end Figure8
