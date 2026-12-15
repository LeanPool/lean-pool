/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.IncomingRegularPassage
public import LeanPool.Hilbert16.Proof.Geometry.NominalDomainInvariance
public import LeanPool.Hilbert16.Proof.Geometry.NominalIncomingFaceSide

/-! # Orientation of the nominal incoming regular passage

Source: §2.4, lines 269–280, positivity of the regular incoming factor.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily

/-- An inward physical section coordinate gives positive derivative on the
incoming saddle face. This assertion concerns only the nominal parameter.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4 lines 269–280;
PROOF_ROUTE Section 2 items 4–5, with the interior sector from §2.1 lines 187–193.

Proof: The nominal vector field preserves each of the three boundary factors:
the derivative of F_i along it is a smooth scalar cofactor times F_i. Along any
finite solution the scalar linear ODE formula multiplies its initial value by a
positive exponential. Thus each strict negative sign, and hence the source domain,
is preserved. For small positive inputs the initial section point is in that
domain by hinward, so the supplied finite path's endpoint is also in it.

The nominal positive chart axes are the incident boundary half-branches. Indeed
their scalar equations have nonzero speed off zero, their cut points are the given
edge cuts, and ODE uniqueness identifies them with those edges. At the incoming
cut the other two defining factors are strictly negative. The incident factor has
nonzero differential because the edge is regular. In chart coordinates it vanishes
on y=0 and has nonzero y derivative: invertibility of DH and its vanishing along
the x axis exclude zero transverse derivative. On the y>0 side its value is negative
by G.charts' positive-quadrant inclusion. Continuity of the nonzero transverse
derivative and the mean value theorem imply that on a neighborhood of the cut its
strict negative side is exactly y>0. Consequently P.map(0,x)>0 for all sufficiently
small positive x, since smoothness and P.map_zero put its endpoint in that patch.

If the nonzero derivative at zero were negative, the definition of derivative and
P.map(0,0)=0 would give P.map(0,x)/x<0 for sufficiently small positive x, contradicting
this positivity. The derivative is therefore strictly positive. This argument does
not identify moving stable centers, and uses no perturbed saddle crossing. -/
theorem incomingPassageOrientation {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (_hT : 0 < T) {D₀ : HostSectionGaps.Data d T} (G : NominalSupportGeometry D₀)
    (k : Edge s) (P : IncomingRegularPassage G k)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ x ∈ Ioo 0 a,
      (finTwoArrowEquiv ℝ) ((D₀.localData (previous k)).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    0 < deriv (P.map 0) 0 := open Filter in by
  clear _hT
  obtain ⟨a, ha, hin⟩ := hinward
  have hmap : DifferentiableAt ℝ (P.map 0) 0 := by
    have hmem : ((0 : Parameters s), (0 : ℝ)) ∈
        P.parameters ×ˢ Ioo (-P.radius) P.radius :=
      ⟨P.zero_mem, neg_neg_of_pos P.radius_pos, P.radius_pos⟩
    exact ((P.smooth.contDiffAt ((P.parameters_open.prod isOpen_Ioo).mem_nhds hmem)).comp
      0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hside : ∀ᶠ x in nhds (0 : ℝ),
      (finTwoArrowEquiv ℝ) (G.H k 0 (G.u k, P.map 0 x)) ∈ ChebyshevData.domain s →
        0 < P.map 0 x :=
    hmap.continuousAt.eventually (by
      simpa only [P.map_zero] using (nominalIncomingFaceSide G k))
  have hpositive : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), 0 < P.map 0 x := by
    filter_upwards [hside.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds P.radius_pos).filter_mono nhdsWithin_le_nhds]
      with x hx hxpos hxa hxr
    obtain ⟨time, path, htime, hpath, hstart, hend, _⟩ :=
      P.trajectory 0 P.zero_mem x ⟨lt_trans (neg_neg_of_pos P.radius_pos) hxpos, hxr⟩
    have hstartdomain : (finTwoArrowEquiv ℝ) (path 0) ∈ ChebyshevData.domain s := by
      rw [hstart, (G.sections (previous k)).2.1]
      exact hin x ⟨hxpos, hxa⟩
    have hfinish := nominalDomainInvariance d T hpath hstartdomain time ⟨htime.le, le_rfl⟩
    rw [hend] at hfinish
    exact hx hfinish
  have hnonneg : 0 ≤ deriv (P.map 0) 0 := by
    apply ge_of_tendsto hmap.hasDerivAt.tendsto_slope_zero_right
    filter_upwards [hpositive, self_mem_nhdsWithin] with x hx hxpos
    simp only [zero_add, P.map_zero, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hxpos)) hx.le
  exact lt_of_le_of_ne hnonneg P.deriv_ne_zero.symm

end Hilbert16.HostCyclicPassage
