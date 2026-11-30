/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSaddleChartData
public import LeanPool.Hilbert16.Proof.Geometry.NormalizedPositiveCurve
public import LeanPool.Hilbert16.Proof.Geometry.ScalarBackwardSign
public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerAxisRays

/-! # Oriented physical tails in a supplied source corner chart
Source: manuscript §§2.3–2.4, lines 232–274.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16
open HostSourceFamily HostSectionGaps HostCyclicPassage

/-- Positive incident axes give the prescribed stable and unstable half-branches,
uniformly near zero parameters, and remain away from the original sections.

Source: manuscript §§2.3–2.4, lines 232–274; PROOF_ROUTE Section 2 items 4–5.
DAG: G11_SourceCornerAxisTails.
Proof to be formalized: Write L=DH(p,0) and M=DH(p).symm(H(p,0)). The smooth inverse
identities give ML=1 and LM=1. Differentiating the field conjugacy at zero gives
DX(H(0)) L(a,b)=L(-A(0)a,B(0)b). Pull the supplied stable unit eigenvector back by M.
Its second coordinate vanishes because its eigenvalue is negative and B(0)>0.
Its first coordinate is nonzero. Thus DH(p,0)(1,0) is a nonzero scalar multiple of
the supplied incoming ray. Pulling back the unstable ray similarly kills the first
coordinate and identifies DH(p,0)(0,1) with a nonzero multiple of the outgoing ray.

At p=0, hin and hout place the positive axes on the specified incident open edge
arcs. Compactness and injectivity of the closed edges show that their arc parameters
tend to the corresponding endpoints as the axis coordinate tends to zero. The
nonzero endpoint edge derivatives identify the normalized displacement limits with
the supplied rays, using incoming_direction and outgoing_direction. Therefore both
scalar multiples are positive at zero. Choose a linear functional taking value one
on each nominal ray. Continuity of the chart derivatives and of the supplied rays
keeps both projected values positive near zero, so both multiples remain positive.

Use the scalar axis solutions in C.valid. Uniqueness for their smooth scalar ODE
prevents a solution starting positive from reaching zero at finite time. Their
exponential estimates then put the stable solution in (0,u] for t>=0 and the
unstable solution in (0,v] for t<=0 and force convergence to zero. Compose with H;
C.valid supplies the actual physical ODE. Differentiability of the two axis curves
at zero, together with their positive tangent multiples, gives the asserted
normalized ray limits (normalizedPositiveCurve).

The closed axis segments [0,u] and [0,v] lie in the supplied open saddle balls at
p=0. For positive coordinates this follows directly from hin/hout and
incoming_local_arc/outgoing_local_arc; at zero it follows from radius_pos and
H(0)=vertex. Compact-product neighborhoods and joint continuity of H preserve
these containments near p=0. The branch ball_avoids_section clauses exclude the
entire section along both half-orbits, including their initial points. Intersect
the finitely many parameter neighborhoods with C.W. No finite regular leg or
first-hit assertion is used in this lemma. -/
theorem sourceCornerAxisTails {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (D₀ : HostSectionGaps.Data d T) (k : Edge s)
    (C : HostNominalSaddleChartData D₀ k)
    (hin : ∀ a ∈ Ioo 0 C.radius, C.H 0 (a, 0) ∈
      edgePoint d (previous k) '' Ioo (D₀.incomingCut (previous k)) 1)
    (hout : ∀ a ∈ Ioo 0 C.radius, C.H 0 (0, a) ∈
      edgePoint d k '' Ioo 0 (D₀.outgoingCut k))
    (u v : ℝ) (hu : u ∈ Ioo 0 C.radius) (hv : v ∈ Ioo 0 C.radius) :
    ∀ᶠ p in 𝓝 (0 : Parameters s), p ∈ C.W ∧
      (∃ β : ℝ → Hilbert16Target.Plane,
        IsIntegralCurveOn β (fun _ ↦ parameterField d T p) (Ici 0) ∧
        β 0 = C.H p (u, 0) ∧
        Tendsto β atTop (𝓝 ((D₀.localData (previous k)).incoming.equilibrium p)) ∧
        Tendsto (fun t ↦
          ‖β t - (D₀.localData (previous k)).incoming.equilibrium p‖⁻¹ •
            (β t - (D₀.localData (previous k)).incoming.equilibrium p))
          atTop (𝓝 ((D₀.localData (previous k)).incoming.ray p)) ∧
        ∀ t ≥ 0, β t ∉ (D₀.localData (previous k)).crossSection.image) ∧
      (∃ β : ℝ → Hilbert16Target.Plane,
        IsIntegralCurveOn β (fun _ ↦ parameterField d T p) (Iic 0) ∧
        β 0 = C.H p (0, v) ∧
        Tendsto β atBot (𝓝 ((D₀.localData k).outgoing.equilibrium p)) ∧
        Tendsto (fun t ↦
          ‖β t - (D₀.localData k).outgoing.equilibrium p‖⁻¹ •
            (β t - (D₀.localData k).outgoing.equilibrium p))
          atBot (𝓝 ((D₀.localData k).outgoing.ray p)) ∧
        ∀ t ≤ 0, β t ∉ (D₀.localData k).crossSection.image) := by
  obtain ⟨hW, h0W, hWD, hr, hc, hsource, hH, hHi, hA, hB, hfield,
    hstable, hunstable, hforward, hbackward⟩ := C.valid
  let box := Ioo (-C.radius) C.radius ×ˢ Ioo (-C.radius) C.radius
  have hopen : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
  have haxisIn (x : ℝ) (hx : x ∈ Icc (0 : ℝ) u) : (x, 0) ∈ box :=
    ⟨⟨by linarith [hx.1], hx.2.trans_lt hu.2⟩, ⟨by linarith, hr⟩⟩
  have haxisOut (x : ℝ) (hx : x ∈ Icc (0 : ℝ) v) : (0, x) ∈ box :=
    ⟨⟨by linarith, hr⟩, ⟨by linarith [hx.1], hx.2.trans_lt hv.2⟩⟩
  have hcenter (p : Parameters s) (hp : p ∈ C.W) :
      (D₀.localData (previous k)).incoming.equilibrium p = vertexPoint d k := by
    simpa only [next_previous] using D₀.incoming_endpoint (previous k) p (hWD hp)
  have hinBall (x : ℝ) (hx : x ∈ Icc (0 : ℝ) u) :
      C.H 0 (x, 0) ∈ Metric.ball (vertexPoint d k)
        (D₀.localData (previous k)).incoming.radius := by
    rcases hx.1.eq_or_lt with h | h
    · subst x
      rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, (hsource 0 h0W).2]
      exact Metric.mem_ball_self (D₀.localData (previous k)).incoming.radius_pos
    · obtain ⟨t, ht, he⟩ := hin x ⟨h, hx.2.trans_lt hu.2⟩
      rw [← he]
      simpa only [next_previous] using D₀.incoming_local_arc (previous k) t ⟨ht.1.le, ht.2⟩
  have houtBall (x : ℝ) (hx : x ∈ Icc (0 : ℝ) v) :
      C.H 0 (0, x) ∈ Metric.ball (vertexPoint d k)
        (D₀.localData k).outgoing.radius := by
    rcases hx.1.eq_or_lt with h | h
    · subst x
      rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, (hsource 0 h0W).2]
      exact Metric.mem_ball_self (D₀.localData k).outgoing.radius_pos
    · obtain ⟨t, ht, he⟩ := hout x ⟨h, hx.2.trans_lt hv.2⟩
      rw [← he]
      exact D₀.outgoing_local_arc k t ⟨ht.1, ht.2.le⟩
  have uniform (j : ℝ → ℝ × ℝ) (a R : ℝ) (hj : Continuous j)
      (hjb : ∀ x ∈ Icc (0 : ℝ) a, j x ∈ box)
      (hball : ∀ x ∈ Icc (0 : ℝ) a,
        C.H 0 (j x) ∈ Metric.ball (vertexPoint d k) R) :
      ∀ᶠ p in 𝓝 (0 : Parameters s), ∀ x ∈ Icc (0 : ℝ) a,
        C.H p (j x) ∈ Metric.ball (vertexPoint d k) R := by
    let S : Set (Parameters s × ℝ) :=
      {z | C.H z.1 (j z.2) ∈ Metric.ball (vertexPoint d k) R}
    have hlocal (x : ℝ) (hx : x ∈ Icc (0 : ℝ) a) : S ∈ 𝓝 (0, x) := by
      have hh : ContinuousAt (fun z : Parameters s × (ℝ × ℝ) ↦ C.H z.1 z.2)
          (0, j x) :=
        (hH.contDiffAt ((hW.prod hopen).mem_nhds ⟨h0W, hjb x hx⟩)).continuousAt
      have harg : ContinuousAt (fun z : Parameters s × ℝ ↦ (z.1, j z.2)) (0, x) :=
        continuousAt_fst.prodMk (hj.continuousAt.comp continuousAt_snd)
      have hjoint : ContinuousAt (fun z : Parameters s × ℝ ↦ C.H z.1 (j z.2)) (0, x) := by
        convert hh.comp (f := fun z : Parameters s × ℝ ↦ (z.1, j z.2)) harg using 1
        funext z; rfl
      exact hjoint.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hball x hx))
    have hprod : S ∈ (𝓝 (0 : Parameters s)) ×ˢ (𝓝ˢ (Icc (0 : ℝ) a)) :=
      isCompact_Icc.mem_prod_nhdsSet_of_forall (fun x hx ↦ by
        rw [← nhds_prod_eq]; exact hlocal x hx)
    obtain ⟨P, hP, J, hJ, hPJ⟩ := Filter.mem_prod_iff.mp hprod
    obtain ⟨U, _, hKU, hUJ⟩ := mem_nhdsSet_iff_exists.mp hJ
    exact Filter.Eventually.mono hP (fun p hp x hx ↦
      hPJ (show (p, x) ∈ P ×ˢ J from ⟨hp, hUJ (hKU hx)⟩))
  have hinUniform := uniform (fun x ↦ (x, 0)) u _
    (continuous_id.prodMk continuous_const) haxisIn hinBall
  have houtUniform := uniform (fun x ↦ (0, x)) v _
    (continuous_const.prodMk continuous_id) haxisOut houtBall
  have hrays := sourceCornerAxisRays d T D₀ k C hin hout
  filter_upwards [hW.mem_nhds h0W, hinUniform, houtUniform, hrays] with p hp hpin hpout hpray
  refine ⟨hp, ?_, ?_⟩
  · obtain ⟨a, ha0, ha, halim⟩ := hstable p hp u ⟨by linarith [hu.1], hu.2⟩
    have hacont : ContinuousOn a (Ici 0) := fun t ht ↦
      (ha t ht).2.1.continuousAt.continuousWithinAt
    have hacoeff : ContinuousOn (fun t ↦ C.A p (a t, 0)) (Ici 0) :=
      hA.continuousOn.comp
        (continuousOn_const.prodMk (hacont.prodMk continuousOn_const))
        (fun t ht ↦ ⟨hp, (ha t ht).1, ⟨by linarith, hr⟩⟩)
    have hrevcont : ContinuousOn (fun t ↦ C.A p (a (-t), 0)) (Iic 0) :=
      hacoeff.comp continuousOn_id.neg (by
        intro t ht
        change 0 ≤ -t
        change t ≤ 0 at ht
        linarith)
    have hrevder (t : ℝ) (ht : t ≤ 0) :
        HasDerivAt (fun t ↦ a (-t)) (a (-t) * C.A p (a (-t), 0)) t := by
      convert ((ha (-t) (neg_nonneg.mpr ht)).2.1.comp t (hasDerivAt_id t).neg) using 1 <;>
        first | rfl | ring
    have hrevpos := SeparatrixGap.scalarBackwardSign (fun t ↦ a (-t))
      (fun t ↦ C.A p (a (-t), 0)) hrevcont hrevder (by simpa only [neg_zero, ha0] using hu.1)
    have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < a t := by
      simpa only [neg_neg] using hrevpos (-t) (neg_nonpos.mpr ht)
    have hbound (t : ℝ) (ht : 0 ≤ t) : a t ≤ u * Real.exp (-C.c * t) := by
      simpa only [abs_of_pos (hpos t ht), abs_of_pos hu.1] using (ha t ht).2.2.2
    have hmem (t : ℝ) (ht : 0 ≤ t) : a t ∈ Icc (0 : ℝ) u := by
      refine ⟨(hpos t ht).le, (hbound t ht).trans ?_⟩
      exact mul_le_of_le_one_right hu.1.le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht))
    have hlim : Tendsto a atTop (𝓝 0) := by
      apply squeeze_zero' ((eventually_ge_atTop 0).mono (fun t ht ↦ (hpos t ht).le))
        ((eventually_ge_atTop 0).mono (fun t ht ↦ hbound t ht))
      have he := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
      simpa using he.const_mul u
    obtain ⟨b, hb, hder⟩ := hpray.1
    have hH0 : C.H p (0, 0) = (D₀.localData (previous k)).incoming.equilibrium p :=
      (hsource p hp).2.trans (hcenter p hp).symm
    refine ⟨fun t ↦ C.H p (a t, 0), ?_, by simp only [ha0], ?_, ?_, ?_⟩
    · intro t ht
      exact (ha t ht).2.2.1.hasDerivWithinAt
    · simpa only [hcenter p hp] using halim
    · exact SeparatrixGap.normalizedPositiveCurve hder hH0 hb
        ((D₀.localData (previous k)).incoming.ray_unit p (hWD hp)) hlim
        ((eventually_ge_atTop 0).mono (fun t ht ↦ hpos t ht))
    · intro t ht
      have hball := hpin (a t) (hmem t ht)
      rw [← hcenter p hp] at hball
      exact Set.disjoint_left.mp
        ((D₀.localData (previous k)).incoming.ball_avoids_section p (hWD hp)) hball
  · obtain ⟨a, ha0, ha, halim⟩ := hunstable p hp v ⟨by linarith [hv.1], hv.2⟩
    have hacont : ContinuousOn a (Iic 0) := fun t ht ↦
      (ha t ht).2.1.continuousAt.continuousWithinAt
    have hacoeff : ContinuousOn (fun t ↦ C.B p (0, a t)) (Iic 0) :=
      hB.continuousOn.comp
        (continuousOn_const.prodMk (continuousOn_const.prodMk hacont))
        (fun t ht ↦ ⟨hp, ⟨by linarith, hr⟩, (ha t ht).1⟩)
    have hpos := SeparatrixGap.scalarBackwardSign a (fun t ↦ C.B p (0, a t)) hacoeff
      (fun t ht ↦ (ha t ht).2.1) (by rw [ha0]; exact hv.1)
    have hbound (t : ℝ) (ht : t ≤ 0) : a t ≤ v * Real.exp (C.c * t) := by
      simpa only [abs_of_pos (hpos t ht), abs_of_pos hv.1] using (ha t ht).2.2.2
    have hmem (t : ℝ) (ht : t ≤ 0) : a t ∈ Icc (0 : ℝ) v := by
      refine ⟨(hpos t ht).le, (hbound t ht).trans ?_⟩
      exact mul_le_of_le_one_right hv.1.le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos hc.le ht))
    have hlim : Tendsto a atBot (𝓝 0) := by
      apply squeeze_zero' ((eventually_le_atBot 0).mono (fun t ht ↦ (hpos t ht).le))
        ((eventually_le_atBot 0).mono (fun t ht ↦ hbound t ht))
      have he := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc)
      simpa using he.const_mul v
    obtain ⟨b, hb, hder⟩ := hpray.2
    have hcenterOut := D₀.outgoing_endpoint k p (hWD hp)
    have hH0 : C.H p (0, 0) = (D₀.localData k).outgoing.equilibrium p :=
      (hsource p hp).2.trans hcenterOut.symm
    refine ⟨fun t ↦ C.H p (0, a t), ?_, by simp only [ha0], ?_, ?_, ?_⟩
    · intro t ht
      exact (ha t ht).2.2.1.hasDerivWithinAt
    · simpa only [hcenterOut] using halim
    · exact SeparatrixGap.normalizedPositiveCurve hder hH0 hb
        ((D₀.localData k).outgoing.ray_unit p (hWD hp)) hlim
        ((eventually_le_atBot 0).mono (fun t ht ↦ hpos t ht))
    · intro t ht
      have hball := hpout (a t) (hmem t ht)
      rw [← hcenterOut] at hball
      exact Set.disjoint_left.mp
        ((D₀.localData k).outgoing.ball_avoids_section p (hWD hp)) hball

end Hilbert16
