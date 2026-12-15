/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Transferring a smooth comparison gap to the actual source Jacobian

Source: §2.3, lines 239–249. This is only the calculus step after geometric
equality of gap germs has been proved. It assumes no equality outside a neighborhood.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.HostSectionGaps

open HostSourceFamily Filter
open scoped Topology

/-- Rowwise equality of germs transfers differentiability and every Jacobian entry.

Source: §2.3, lines 239–249; DAG `G08_SourceGapGermDerivative`.
Proof: equality of germs transfers differentiability and the scalar Frechet derivative
in each row. The finite-product derivative theorem assembles these into the derivative
of the gap vector. Evaluation at the coordinate vector gives the specified Jacobian.
No assertion that the geometric germs agree is hidden in this calculus lemma.
-/
theorem qDerivative_of_row_germs {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (H : Data d T) (g : Edge s → (Edge s → ℝ) → ℝ)
    (hg : ∀ e, DifferentiableAt ℝ (g e) 0)
    (heq : ∀ e, (fun q : Edge s → ℝ ↦ gap H (q, 0) e) =ᶠ[𝓝 0] g e) :
    HasFDerivAt (fun q : Edge s → ℝ ↦ gap H (q, 0)) (qDerivative H) 0 ∧
      ∀ e b, jacobian H e b = fderiv ℝ (g e) 0 (Pi.single b 1) := by
  have hrows (e : Edge s) : DifferentiableAt ℝ
      (fun q : Edge s → ℝ ↦ gap H (q, 0) e) 0 :=
    (heq e).differentiableAt_iff.mpr (hg e)
  have hall : DifferentiableAt ℝ (fun q : Edge s → ℝ ↦ gap H (q, 0)) 0 :=
    differentiableAt_pi.mpr hrows
  refine ⟨hall.hasFDerivAt, ?_⟩
  intro e b
  unfold jacobian qDerivative
  rw [fderiv_pi hrows]
  change fderiv ℝ (fun q : Edge s → ℝ ↦ gap H (q, 0) e) 0 (Pi.single b 1) = _
  rw [(heq e).fderiv_eq]

end Hilbert16.HostSectionGaps
