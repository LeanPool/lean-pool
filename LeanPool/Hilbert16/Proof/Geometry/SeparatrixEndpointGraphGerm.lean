/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixBranchFamilies
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixEndpointReferenceRay
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameConfinedTail
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixEndpointTailControl

/-!
# Parameter germ identification of the selected endpoint tails

Source: §2.3, lines 232–249; PROOF_ROUTE Section 2 item 3. This isolates the
remaining continuation and first-hit argument after the reference graph ray is known.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- Actual anchored tails agree with the prescribed local graph near parameter zero
at each sufficiently remote fixed time.

Source: §2.3, lines 232–249; the selected-branch identification omitted in the
source's endpoint stable-manifold argument. DAG: G06A_SeparatrixEndpointGraphGerm.

Proof: Use forward time at the incoming saddle and reversed time at the outgoing
saddle. The fixed diagonal derivative and the zero graph jet give scalar speed
-mu*x + o(x). Shrink to an interval where this speed is nonzero on each punctured
ray. The reference-ray theorem puts every sufficiently remote reference point on
one ray of the graph and shows that it is nonzero.

Choose one such point and a transverse section through it. The smooth graph gives
nearby parameter-dependent initial points on the section; its half-orbits converge
to the fixed saddle. Their normalized endpoint direction is the fixed eigenray
selected by the reference point. The invariant graph and scalar speed prevent
changing that ray. Smooth finite-time ODE dependence transports these points along
the reference segment. Transversality of the central section and regular section
transport give a unique nearby crossing depending smoothly on the parameter.

The actual selector is smooth by B and has a physical hit witness. The factor
1+T*Z is positive by C.time_nonneg. It is bounded above and away from zero on
the compact tails and passage. Positive time change converts these witnesses and
the constructed half-orbits between physical and divided time, preserving rays,
section intersections, and their time order. ODE uniqueness identifies the
converted witness with the anchored eta orbit. The saddle half-orbit comparison
then orders the actual and continued crossing on the same labeled branch. The
actual first hit precedes or equals the continued crossing in the direction from
the saddle toward the section (reverse physical time in the stable case).

Choose a smaller saddle ball avoiding the central section. Outside that ball,
remove a short interval around the reference terminal crossing from the finite
reference passage. The remaining compact segment misses a small closed section
patch: at parameter zero the certified hit has no other section intersection.
This separation persists for nearby parameters by finite-time continuity. The
actual smooth selector stays in this patch, so its ordered hit must fall in the
terminal crossing interval. Transverse crossing uniqueness identifies it with
the continued crossing. Thus the actual and constructed anchored orbits agree.

Finally fix a sufficiently remote finite reference time t. Continue from this
identified section hit to time t by finite-time uniqueness and smooth dependence.
Local graph invariance keeps the continued point on the graph in a parameter
neighborhood allowed to depend on t. The inverse frame and its first projection
give exactly the displayed coordinate. The frame and graph domain remain fixed.
No uniform infinite-time confinement is inferred from pointwise endpoint limits. -/
theorem separatrixEndpointGraphGerm {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (C : GapChoices D T)
    (etaU etaS : (I → ℝ) → ℝ → Plane)
    (B : SeparatrixBranchFamily D T C etaU etaS) (stable : Bool)
    (mu lam : ℝ) (_hmu : 0 < mu) (_hlam : 0 < lam)
    (L : (ℝ × ℝ) ≃L[ℝ] Plane)
    (W : Set (I → ℝ)) (a r : ℝ) (g : (I → ℝ) → ℝ → ℝ)
    (hdiag : ∀ (q : I → ℝ) (z : ℝ × ℝ),
      fderiv ℝ (fun x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x)
        (if stable then D.pointPlus else D.pointMinus) (L z) =
          L (-mu * z.1, lam * z.2))
    (G : FixedFrameStableGraphData D.domain
      (fun q x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x)
      (if stable then D.pointPlus else D.pointMinus) L W a r g) :
    let l : Filter ℝ := if stable then atTop else atBot
    let p := if stable then D.pointPlus else D.pointMinus
    let eta := if stable then etaS else etaU
    ∀ᶠ t in l, ∀ᶠ q in 𝓝 (0 : I → ℝ),
      eta q t = p + L ((L.symm (eta q t - p)).1,
        g q (L.symm (eta q t - p)).1) := by
  let p := if stable then D.pointPlus else D.pointMinus
  let U : Set Plane := {x | L.symm (x - p) ∈ Metric.ball 0 r ∧
    (L.symm (x - p)).1 ∈ Ioo (-a) a}
  have hcoord : Continuous (fun x : Plane ↦ L.symm (x - p)) :=
    L.symm.continuous.comp (continuous_id.sub continuous_const)
  have hU : U ∈ 𝓝 p := by
    change (fun x : Plane ↦ L.symm (x - p)) ⁻¹'
      (Metric.ball 0 r ∩ Prod.fst ⁻¹' Ioo (-a) a) ∈ 𝓝 p
    apply hcoord.continuousAt.preimage_mem_nhds
    simpa using inter_mem (Metric.ball_mem_nhds (0 : ℝ × ℝ) G.ball_pos)
      (continuous_fst.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (by simpa using G.radius_pos) G.radius_pos))
  obtain ⟨R, hR, htail⟩ :=
    separatrixEndpointTailControl D T C etaU etaS B stable U hU
  have hparams := C.parameters_open.mem_nhds C.zero_mem
  have hW := G.parameter_open.mem_nhds G.parameter_zero
  cases stable
  · have hforward : ∀ᶠ t in atTop, ∀ᶠ q in 𝓝 (0 : I → ℝ),
        etaU q (-t) = D.pointMinus + L ((L.symm (etaU q (-t) - D.pointMinus)).1,
          g q (L.symm (etaU q (-t) - D.pointMinus)).1) := by
      filter_upwards [eventually_ge_atTop R] with t ht
      filter_upwards [htail, hparams, hW] with q hq hqC hqW
      have hsmall (s : ℝ) (hs : R ≤ s) :
          L.symm (etaU q (-s) - D.pointMinus) ∈ Metric.ball 0 r ∧
          (L.symm (etaU q (-s) - D.pointMinus)).1 ∈ Ioo (-a) a :=
        hq s hs
      apply G.mem_graph_of_confined_tail q hqW (fun s ↦ etaU q (-s)) t
      · intro s hs
        have hspos : 0 < s := lt_of_lt_of_le hR (ht.trans hs)
        have hd := ((B.unstable_orbit q hqC).1 (-s) (by simp; linarith)).hasDerivAt
          (Iic_mem_nhds (show -s < 0 by linarith))
        simpa only [Bool.false_eq_true, ↓reduceIte, Function.comp_def] using
          hd.scomp s (hasDerivAt_neg s)
      · intro s hs
        exact (hsmall s (ht.trans hs)).1
      · exact (hsmall t ht).2
    simpa only [Bool.false_eq_true, ↓reduceIte, neg_neg] using
      tendsto_neg_atBot_atTop.eventually hforward
  · filter_upwards [eventually_ge_atTop R] with t ht
    filter_upwards [htail, hparams, hW] with q hq hqC hqW
    have hsmall (s : ℝ) (hs : R ≤ s) :
        L.symm (etaS q s - D.pointPlus) ∈ Metric.ball 0 r ∧
        (L.symm (etaS q s - D.pointPlus)).1 ∈ Ioo (-a) a := hq s hs
    apply G.mem_graph_of_confined_tail q hqW (etaS q) t
    · intro s hs
      have hspos : 0 < s := lt_of_lt_of_le hR (ht.trans hs)
      simpa only [↓reduceIte, one_smul] using
        ((B.stable_orbit q hqC).1 s hspos.le).hasDerivAt (Ici_mem_nhds hspos)
    · intro s hs
      exact (hsmall s (ht.trans hs)).1
    · exact (hsmall t ht).2

end Hilbert16.Melnikov
