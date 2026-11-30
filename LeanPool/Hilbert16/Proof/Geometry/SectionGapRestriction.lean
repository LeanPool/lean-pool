/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Smooth gaps survive restrictions preserving the two branch coordinates

Source: manuscript §2.4, lines 269–280; `coord/PROOF_ROUTE.md`, Section 2 items 4–5.
This is the calculus part of retaining the same source gaps while shortening sections
and restricting parameters. It asserts no equality of actual passage maps or flight times.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.HostSectionGaps
open Set HostSourceFamily Filter
open scoped Topology ContDiff

/-- Preserving the two signed branch coordinates preserves the smooth gap and its
q derivative, even when the total extensions away from the new parameter domain differ.

Source: §2.4, lines 269–280, and G11_CompatibleHostPassages proof step 2.
DAG: G11_SectionGapRestriction.
Proof: subtract the two coordinate equalities pointwise. Restrict the old smooth gap
and use equality on the new set. Restriction preserves the zero q slice. The new
parameter set is open and contains zero by LocalData; pull this neighborhood back
along q ↦ (q,0) to obtain equality of the q-gap germs. Frechet derivatives and
HasFDerivAt are invariant under this germ equality. No global equality is needed.
-/
theorem gap_regular_of_restriction {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D₀ D : Data d T) (hsub : D.parameters ⊆ D₀.parameters)
    (hhits : ∀ k, ∀ p ∈ D.parameters,
      (D.localData k).stableCoordinate p = (D₀.localData k).stableCoordinate p ∧
      (D.localData k).unstableCoordinate p = (D₀.localData k).unstableCoordinate p)
    (hsmooth : ContDiffOn ℝ ∞ (gap D₀) D₀.parameters)
    (hzero : ∀ τ : ℝ, (0, τ) ∈ D₀.parameters → gap D₀ (0, τ) = 0)
    (hderiv : HasFDerivAt (fun q : Edge s → ℝ ↦ gap D₀ (q, 0)) (qDerivative D₀) 0) :
    EqOn (gap D) (gap D₀) D.parameters ∧
      ContDiffOn ℝ ∞ (gap D) D.parameters ∧
      (∀ τ : ℝ, (0, τ) ∈ D.parameters → gap D (0, τ) = 0) ∧
      HasFDerivAt (fun q : Edge s → ℝ ↦ gap D (q, 0)) (qDerivative D) 0 ∧
      qDerivative D = qDerivative D₀ := by
  have heq : EqOn (gap D) (gap D₀) D.parameters := by
    intro p hp
    funext k
    change (D.localData k).unstableCoordinate p - (D.localData k).stableCoordinate p = _
    rw [(hhits k p hp).1, (hhits k p hp).2]
    rfl
  have hnhds : D.parameters ∈ 𝓝 (0 : Parameters s) :=
    (D.localData (last s)).parameters_open.mem_nhds (D.localData (last s)).zero_mem
  have hpair : Tendsto (fun q : Edge s → ℝ ↦ (q, (0 : ℝ))) (𝓝 0)
      (𝓝 (0 : Parameters s)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hq : (fun q : Edge s → ℝ ↦ gap D (q, 0)) =ᶠ[𝓝 0]
      (fun q : Edge s → ℝ ↦ gap D₀ (q, 0)) :=
    (hpair.eventually hnhds).mono (fun q hq ↦ heq hq)
  have hqderiv : qDerivative D = qDerivative D₀ := hq.fderiv_eq
  refine ⟨heq, (hsmooth.mono hsub).congr heq, ?_, ?_, hqderiv⟩
  · intro τ hτ
    exact (heq hτ).trans (hzero τ (hsub hτ))
  · rw [hqderiv]
    exact hderiv.congr_of_eventuallyEq hq

end Hilbert16.HostSectionGaps
