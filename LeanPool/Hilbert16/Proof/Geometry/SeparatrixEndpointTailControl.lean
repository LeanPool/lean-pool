/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixBranchFamilies
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionEndpointLinearization
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixEndpointGraphEntry
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameGraphTrapping

/-!
# Uniform tail control for the actual selected separatrices

Source: §2.3, lines 232–249; PROOF_ROUTE Section 2, items 3–4.
This is the geometric continuation obligation, independent of any subsequently
prescribed invariant graph. Time is reversed at the outgoing endpoint.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- The actual selected tails enter any fixed endpoint neighborhood uniformly for
parameters near zero. The parameter neighborhood may depend on the requested state
neighborhood. Source: §2.3, lines 232–249; the selected-branch continuation omitted
in the source's stable-manifold argument. DAG: G06A_SeparatrixEndpointTailControl.

Proof: Work in forward time for the incoming endpoint and reverse time for the
outgoing endpoint. The divided field is jointly smooth on the open domain, and
the vanishing perturbation jets fix its equilibrium and saddle linearization.
Choose a constant diagonalizing frame. Apply parametricInvariantGraphs to its
zero-jet remainder. Its stable trajectories have the common bound
C*abs(b)*exp(-beta*t), with beta positive, on one parameter neighborhood. Choose
the local coordinate b sufficiently small that this bound confines the entire
tail in a smaller endpoint ball whose closure lies in the field domain and which
misses a closed central section patch. This ball can be chosen inside the given
neighborhood U by continuity of the affine frame.

The reference endpoint limit and graph confinement put a sufficiently remote
reference point on this graph. It is nonzero by reference regularity. Continuity
of its radial coordinate, convergence to zero and the intermediate value theorem
show that the reference tail fills a punctured graph ray. Choose a nonzero point
on this ray with radial coordinate b as small as above. The graph point with this
fixed b is smooth in the parameter. The zero graph jet, nonzero scalar speed
-mu*b+o(b), and uniqueness show that its forward orbit has the same normalized
eigenray as the reference tail. It cannot cross the equilibrium.

Continue the graph point along the finite reference passage toward the central
section. Smooth finite-time ODE dependence and transverse section transport
give a smooth nearby central crossing and a bounded flight time. Glue this
finite passage to the exponentially bounded local tail by ODE uniqueness.
This constructs one half-orbit from the continued crossing to the saddle.

The actual selector supplied by B is smooth and has a physical first-hit
witness, obtained from stable_unique or unstable_unique. On the compact local
tail and finite passage, the positive factor 1+T*Z is bounded above and away
from zero. Positive time change converts the actual witness and constructed
orbit to a common time convention, preserving limits, labeled rays and the
order of section intersections. ODE uniqueness identifies the converted actual
witness with the anchored eta orbit. Saddle half-orbit comparison orders its
central endpoint and the constructed central endpoint on the same labeled
branch. The actual first-hit condition excludes the order in which the actual
tail already contains the constructed central endpoint at a strict half-time.

For the remaining order, choose a small closed patch of the central section
around its zero coordinate. Remove a short interval about the terminal crossing
from the finite reference passage. The remaining compact segment avoids the
closed patch, since the reference first-hit witness has no earlier crossing.
The reference graph tail lies in the smaller saddle ball, which also avoids
that patch. Finite-time continuity preserves passage avoidance, while the
uniform local-tail bound preserves tail avoidance. The actual selector stays
inside the patch by its continuity. Thus the ordered actual endpoint must occur
in the terminal crossing interval. Transverse crossing uniqueness identifies
it with the constructed endpoint. Uniqueness then identifies their anchored
divided trajectories on the entire relevant half-line.

The continued central-to-local flight time is continuous and hence bounded
after shrinking parameters. After a single larger positive time R all these
identified orbits are in the local tail lying in U. This gives the displayed
quantifier order. For a non-open neighborhood U first use a smaller open ball
inside U. T is fixed, including T=0; the finite parameter type may be empty.
Pointwise endpoint convergence is used only to choose the reference point,
never as a substitute for this continuation and first-hit argument. -/
theorem separatrixEndpointTailControl {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (C : GapChoices D T)
    (etaU etaS : (I → ℝ) → ℝ → Plane)
    (B : SeparatrixBranchFamily D T C etaU etaS) (stable : Bool)
    (U : Set Plane)
    (hU : U ∈ 𝓝 (if stable then D.pointPlus else D.pointMinus)) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ q in 𝓝 (0 : I → ℝ), ∀ t : ℝ, R ≤ t →
      (if stable then etaS q t else etaU q (-t)) ∈ U := by
  let p := if stable then D.pointPlus else D.pointMinus
  let X : (I → ℝ) → Plane → Plane :=
    fun q x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x
  let O : Set Plane := D.domain ∩ interior U
  obtain ⟨mu, lam, L, hmu, hlam, hp, hX, hzero, hdiag⟩ :=
    D.endpoint_constant_frame T C.time_nonneg stable
  have hpO : p ∈ O := ⟨hp, mem_interior_iff_mem_nhds.mpr hU⟩
  have hO : IsOpen O := D.domain_open.inter isOpen_interior
  have hXO : ContDiffOn ℝ ∞ (fun z : (I → ℝ) × Plane ↦ X z.1 z.2)
      (univ ×ˢ O) := hX.mono (fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
  -- Construct the graph in a state domain already contained in the requested neighborhood.
  obtain ⟨W, a, r, g, G⟩ := fixedFrameStableGraph O hO X hXO p hpO hzero
    mu lam hmu hlam L hdiag
  obtain ⟨R, hR, hentry⟩ := separatrixEndpointGraphEntry D T C etaU etaS B stable
    mu lam hmu hlam L W a r g O inter_subset_left hdiag G
  refine ⟨R, hR, ?_⟩
  filter_upwards [hentry, C.parameters_open.mem_nhds C.zero_mem] with q hq hqC
  obtain ⟨hqW, b, hb, hinit⟩ := hq
  let γ : ℝ → Plane := fun t ↦ if stable then etaS q t else etaU q (-t)
  have hγ : ∀ t, R ≤ t → HasDerivAt γ (X q (γ t)) t := by
    intro t ht
    have htpos : 0 < t := hR.trans_le ht
    cases stable
    · have hd := ((B.unstable_orbit q hqC).1 (-t) (by simp; linarith)).hasDerivAt
        (Iic_mem_nhds (show -t < 0 by linarith))
      simpa only [γ, X, Bool.false_eq_true, ↓reduceIte, Function.comp_def] using
        hd.scomp t (hasDerivAt_neg t)
    · simpa only [γ, X, ↓reduceIte, one_smul] using
        ((B.stable_orbit q hqC).1 t htpos.le).hasDerivAt (Ici_mem_nhds htpos)
  have hγD : ∀ t, R ≤ t → γ t ∈ D.domain := by
    intro t ht
    have htpos := (hR.trans_le ht).le
    cases stable
    · exact (B.unstable_orbit q hqC).2.2.1 (-t) (by linarith)
    · exact (B.stable_orbit q hqC).2.2.1 t htpos
  have hXq : ContDiffOn ℝ 1 (X q) D.domain :=
    (hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hz ↦ ⟨mem_univ q, hz⟩)).of_le (by simp)
  intro t ht
  exact interior_subset (G.forward_mem_of_mem_graph D.domain D.domain_open
    inter_subset_left q hqW hXq γ R hγ hγD b hb hinit t ht).2

end Hilbert16.Melnikov
