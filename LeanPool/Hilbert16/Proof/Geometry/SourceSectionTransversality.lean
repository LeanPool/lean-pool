/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.AffineNonvanishingBound
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps

/-!
# Uniform determinant bounds on every supplied source section

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.3, lines 217–250;
coord/PROOF_ROUTE.md, Section 2, item 3.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.HostSectionGaps

open Set Filter Hilbert16Target HostSourceFamily
open scoped Topology

/-- At fixed ratio, each source splitting parameter enters the field affinely. -/
theorem field_single {s : ℕ} (d : HostSourceFamily.Data s) (T t : ℝ)
    (b : Edge s) (z : Plane) :
    parameterField d T (Pi.single b t, 0) z =
      parameterField d T 0 z + t • fieldValue (PerturbationFamily.direction
        (perturbationData d) b) z := by
  classical
  ext i
  simp [parameterField, field, polynomialField, PerturbationFamily.field, fieldValue,
    Pi.single_apply, Finset.sum_ite_eq']

/-- Full-neighborhood transversality bounds every perturbation determinant, uniformly
on every supplied section. This is a necessary restriction on possible accumulation
at an excluded section endpoint; it does not prove hit-coordinate continuity. -/
theorem uniform_perturbation_det_bound {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (H : HostSectionGaps.Data d T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e b : Edge s, ∀ r ∈
      Ioo (-(H.localData e).crossSection.radius) (H.localData e).crossSection.radius,
      let v := deriv (H.localData e).crossSection.parametrization r
      let z := (H.localData e).crossSection.parametrization r
      let Y := fieldValue (PerturbationFamily.direction (perturbationData d) b) z
      let X := parameterField d T 0 z
      δ * |v 0 * Y 1 - v 1 * Y 0| ≤ |v 0 * X 1 - v 1 * X 0| := by
  classical
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((H.localData (last s)).parameters_open.mem_nhds (H.localData (last s)).zero_mem)
  refine ⟨δ, hδ, ?_⟩
  intro e b r hr
  dsimp only
  apply affine_abs_bound
  intro t ht
  have hp : (Pi.single b t, (0 : ℝ)) ∈ H.parameters := by
    apply hball
    simpa [Metric.mem_ball, dist_eq_norm, Pi.norm_single, Prod.norm_def] using ht
  have hn := (H.localData e).transverse (Pi.single b t, 0) hp r hr
  rw [field_single] at hn
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hn
  convert hn using 1
  ring

end Hilbert16.HostSectionGaps
