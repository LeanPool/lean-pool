/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage

/-! # The physical image of a centered section
Source: manuscript §2.4, lines 269–280, stable-hit recentering.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps

/-- A centered section coordinate still parametrizes the original physical section.
Source: the stable-hit recentering in §2.4. Add the center to both interval inequalities. -/
theorem centeredParametrization_mem_image {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : HostSectionGaps.Data d T) (p : Parameters s) (k : Edge s) {x : ℝ}
    (hx : x ∈ centeredInterval D p k) :
    centeredParametrization D p k x ∈ (D.localData k).crossSection.image := by
  refine ⟨movingCenter D p k + x, ?_, rfl⟩
  change -(D.localData k).crossSection.radius - movingCenter D p k < x ∧
    x < (D.localData k).crossSection.radius - movingCenter D p k at hx
  constructor <;> linarith [hx.1, hx.2]

end Hilbert16.HostCyclicPassage
