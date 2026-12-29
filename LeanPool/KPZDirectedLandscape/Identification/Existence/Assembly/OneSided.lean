/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Statements
public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.KernelConvergenceOn
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumFiniteMetricReconstruction
import LeanPool.KPZDirectedLandscape.Identification.Existence.Assembly.ScaleSeq
import LeanPool.KPZDirectedLandscape.Identification.Existence.Assembly.SeriesScale
import LeanPool.KPZDirectedLandscape.Identification.Existence.Assembly.CdfCompare
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Threshold.Continuity
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineBrownianEnvironment

/-!
# Statement M for one-sided wedges

For a finite wedge with sites in `(−∞, 0]`, Nica–Quastel–Remenik's finite-`N` formula (M2) and the
convergence of the rescaled kernels (M3) give the limit of the probabilities that reflected
Brownian motion started from the approximate narrow wedges lies above given thresholds
(`tendsto_gapProbability`). The same events are events for DOV's Brownian last passage field at
grid points (`gapEvent_eq_readoutEvent`), so DOV Theorem 11.1 identifies the limit
(`oneSided_marginal`). This is NQR Corollary 4.2 for one-sided finite wedges.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.DL PathLaws.DL.Draft
open KPZIdentification.BLPPLandscape KPZIdentification.RBM.TasepLimit
open KPZIdentification.RBM.LimitKernel
open scoped Topology

namespace KPZIdentification.Existence.Assembly

open KPZDirectedLandscape

/-- The centre `−2 N r + 2 N^{2/3} x` of NQR's coordinates, at scale `ε`. -/
private noncomputable def nqrCentre (ε : TASEP.Positive) (r x : ℝ) : ℝ :=
  -2 * ε.val ^ (-(3 / 2) : ℝ) * r + 2 * ε.val⁻¹ * x

private theorem nqrWedgeRows_eq_obsRow {m : ℕ} (h : FiniteWedge) (r : Ioi (0 : ℝ)) (x : Fin m → ℝ)
    (ε : TASEP.Positive) (i : Fin m) :
    nqrWedgeRows h r x ε i = nqrObsRow ε r.val (x i) + 1 - nqrWedgeFirstRow h ε :=
  nqrWedgeRows_eq h r x ε i

/-- The threshold for DOV's readout: `a − h(s)` plus the rounding error of the two rows. -/
private noncomputable def readoutThreshold (h : FiniteWedge) (r : ℝ) {m : ℕ} (x a : Fin m → ℝ)
    (N : ℕ) (j : Fin m × h.sites) : ℝ :=
  a j.1 - h.height j.2 + (((nqrWedgeRow (nqrEps N) j.2.val : ℝ) + 2 * nqrCube N ^ 2 * j.2.val) -
    ((nqrObsRow (nqrEps N) r (x j.1) : ℝ) - (N * r - 2 * nqrCube N ^ 2 * x j.1))) / nqrCube N

/-- The grid points between the block starts and the observation rows (with a dummy value while
the rows are not ordered). -/
private noncomputable def readoutPoint (h : FiniteWedge) {r : ℝ} (hr : 0 < r) {m : ℕ}
    (x : Fin m → ℝ) (N : ℕ) (j : Fin m × h.sites) : DirectedLandscapeDomain :=
  open Classical in
  if hlt : ((nqrWedgeRow (nqrEps N) j.2.val : ℕ) : ℝ) / N <
      ((nqrObsRow (nqrEps N) r (x j.1) : ℕ) : ℝ) / N then
    nqrGridPoint N r (nqrWedgeRow (nqrEps N) j.2.val) (nqrObsRow (nqrEps N) r (x j.1)) hlt
  else continuumMetricPoint j.2.val (x j.1) 0 r hr

private theorem rbmLastPassage_rows {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ)) {N : ℕ} (hN : 1 ≤ N)
    {r T : ℝ} (hr : 0 ≤ r) (hTr : T = N * r) (hT : 0 ≤ T) {l p q : ℕ} (hl : l ≤ p) (hpq : p < q)
    (h : (p : ℝ) / N < (q : ℝ) / N) (ω : Ω) :
    rbmLastPassage (fun j => nqrRowEnv W N l j ω) hT (p + 1 - l) (q + 1 - l) =
      nqrCube N * blppLandscapeReadout W N (nqrGridPoint N r p q h) ω + ((q : ℝ) - p) + N * r := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hl
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' (hl.trans hpq.le)
  have h1 : p' + l + 1 - l = p' + 1 := by omega
  have h2 : q' + l + 1 - l = q' + 1 := by omega
  rw [h1, h2]
  have hm := rbmLastPassage_nqrRowEnv W hN l hr hTr hT (ℓ := p' + 1) (n := q' + 1)
    (by omega) (by omega) (by simpa using h) ω
  simp only [Nat.add_sub_cancel] at hm
  rw [hm]
  unfold nqrCube
  push_cast
  ring

/-- At a good scale, the gap event of reflected Brownian motion is an event for DOV's readouts. -/
private theorem gapEvent_eq_readoutEvent {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ)) {m : ℕ}
    (h : FiniteWedge) {r : ℝ} (hr : 0 < r) (x a : Fin m → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (H : WedgeBlocksOrdered h (nqrEps N))
    (hrows : ∀ i, ∀ s ∈ h.sites, nqrWedgeRow (nqrEps N) s < nqrObsRow (nqrEps N) r (x i))
    (hT : 0 ≤ (nqrEps N).val ^ (-(3 / 2) : ℝ) * r) :
    {ω | ∀ j : Fin m, nqrCentre (nqrEps N) r (x j.rev) -
        (nqrEps N).val ^ (-(1 / 2) : ℝ) * a j.rev ≤
      rbmPosition (fun k => nqrRowEnv W N (nqrWedgeFirstRow h (nqrEps N)) k ω)
        (nqrWedgeData h (nqrEps N)) hT
        (nqrObsRow (nqrEps N) r (x j.rev) + 1 - nqrWedgeFirstRow h (nqrEps N))} =
    {ω | ∀ j, blppLandscapeReadout W N (readoutPoint h hr x N j) ω ≤
      readoutThreshold h r x a N j} := by
  have hB := nqrCube_pos hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  ext ω
  simp only [mem_ofPred_eq]
  rw [Fin.rev_surjective.forall, Prod.forall]
  refine forall_congr' fun i => ?_
  simp only [Fin.rev_rev]
  rw [le_rbmPosition_nqrWedgeData_iff H _ hT (fun s hs => by have := hrows i s hs; omega),
    Subtype.forall]
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  have hlt : ((nqrWedgeRow (nqrEps N) s : ℕ) : ℝ) / N <
      ((nqrObsRow (nqrEps N) r (x i) : ℕ) : ℝ) / N :=
    div_lt_div_of_pos_right (by exact_mod_cast hrows i s hs) hN0
  rw [rbmLastPassage_rows W hN hr.le (by rw [nqrEps_time hN]) hT (H.firstRow_le hs)
    (hrows i s hs) hlt ω]
  simp only [readoutPoint, hlt, dite_true, readoutThreshold]
  unfold nqrCentre wedgeBlockValue
  rw [nqrEps_time hN, nqrEps_inv hN, nqrEps_height hN, nqrWedgeHeight_of_mem h ⟨s, hs⟩,
    ← sub_le_iff_le_add', le_div_iff₀ hB]
  constructor <;> intro hle <;> linarith

/-- **Finite-`N` formula plus kernel convergence.** The probabilities of the readout events
converge to `mqrCdf`. -/
private theorem tendsto_gapProbability (hM2 : RbmGapHitting.{0}) (hM3 : NqrRbmKernelConvergence)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℤ → Ω → C(ℝ, ℝ)) (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    {m : ℕ} (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0) {r : ℝ} (hr : 0 < r)
    (x : Fin m → ℝ) (hx : StrictMono x) (a : Fin m → ℝ) :
    Tendsto (fun N => μ.real {ω | ∀ j, blppLandscapeReadout W N (readoutPoint h hr x N j) ω ≤
      readoutThreshold h r x a N j}) atTop (𝓝 (mqrCdf h ⟨r, hr⟩ x hx a)) := by
  refine ((tendsto_nqrRbmScaledKernel_mqrCdf hM3 h hh ⟨r, hr⟩ x hx a).comp tendsto_nqrEps).congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_wedgeBlocksOrdered h hh,
    eventually_nqrObsRow h hh hr x hx] with N hN H ⟨hrows, hanti, _⟩
  have hT : 0 < (nqrEps N).val ^ (-(3 / 2) : ℝ) * r :=
    mul_pos (Real.rpow_pos_of_pos (nqrEps N).property _) hr
  have hfirst (i : Fin m) : nqrWedgeFirstRow h (nqrEps N) < nqrObsRow (nqrEps N) r (x i) :=
    (H.firstRow_le (nqrRightmostSite_mem h)).trans_lt (hrows i _ (nqrRightmostSite_mem h))
  obtain ⟨hadm, hgap⟩ := hM2 μ (nqrRowEnv W N (nqrWedgeFirstRow h (nqrEps N)))
    (isTwoSidedBrownianReal_nqrRowEnv μ W hW hN _) (iIndepFun_nqrRowEnv μ W hind N _)
    (nqrWedgeData h (nqrEps N)) (fun i j _ hij => H.data_antitone i j hij) hT
    (fun j : Fin m => nqrWedgeRows h ⟨r, hr⟩ x (nqrEps N) j.rev)
    (fun i j hij => by
      have h1 := hanti _ _ (Fin.rev_lt_rev.mpr hij)
      have h2 := hfirst j.rev
      have h3 := hfirst i.rev
      simp only [nqrWedgeRows_eq_obsRow]
      omega)
    (fun i => by
      have := hfirst i.rev
      simp only [nqrWedgeRows_eq_obsRow]
      omega)
    (fun j => nqrCentre (nqrEps N) r (x j.rev) - (nqrEps N).val ^ (-(1 / 2) : ℝ) * a j.rev)
  have hdet := detOneSub_rbmHitKernel_eq_nqrFredholmSeries (nqrWedgeData h (nqrEps N))
    ((nqrEps N).val ^ (-(3 / 2) : ℝ) * r) (nqrWedgeRows h ⟨r, hr⟩ x (nqrEps N))
    (fun i => nqrCentre (nqrEps N) r (x i)) (Real.rpow_pos_of_pos (nqrEps N).property (-(1 / 2))) a
    (nqrRbmScaledKernel h ⟨r, hr⟩ x (nqrEps N))
    (fun p q => nqrRbmScaledKernel_eq h ⟨r, hr⟩ x (nqrEps N) p q) hadm
  rw [← gapEvent_eq_readoutEvent W h hr x a hN H hrows hT.le, Function.comp_apply, ← hdet, ← hgap]
  simp only [nqrWedgeRows_eq_obsRow]

private theorem tendsto_readoutThreshold {m : ℕ} (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0)
    {r : ℝ} (hr : 0 < r) (x : Fin m → ℝ) (hx : StrictMono x) (a : Fin m → ℝ)
    (j : Fin m × h.sites) :
    Tendsto (fun N => readoutThreshold h r x a N j) atTop (𝓝 (a j.1 - h.height j.2)) := by
  refine tendsto_of_abs_sub_le_div_nqrCube (C := 2) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_nqrObsRow h hh hr x hx] with N hN ⟨_, _, hq⟩
  have hB := nqrCube_pos hN
  unfold readoutThreshold
  rw [add_sub_cancel_left, abs_div, abs_of_pos hB]
  refine div_le_div_of_nonneg_right ?_ hB.le
  exact (abs_sub _ _).trans (by linarith [nqrWedgeRow_error hN (hh j.2), hq j.1])

/-- **Statement M for one-sided wedges.** For sites `s ≤ 0`, the probability that
`h(s) + L(s, 0; ξ_i, r) ≤ b_i` for all sites `s` and all `i` is `mqrCdf h r ξ b`. -/
theorem oneSided_marginal (hM2 : RbmGapHitting.{0}) (hM3 : NqrRbmKernelConvergence)
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hP : IsDirectedLandscapeLaw P) {m : ℕ}
    (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0) {r : ℝ} (hr : 0 < r) (ξ : Fin m → ℝ)
    (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    (P : Measure C(DirectedLandscapeDomain, ℝ)).real
        {g | ∀ i, ∀ s : h.sites, h.height s + g (continuumMetricPoint s (ξ i) 0 r hr) ≤ b i} =
      mqrCdf h ⟨r, hr⟩ ξ hξ b := by
  obtain ⟨β, hW, hind⟩ := airySheet_brownian_environment_exists
  have hset : {g : C(DirectedLandscapeDomain, ℝ) | ∀ i, ∀ s : h.sites,
      h.height s + g (continuumMetricPoint s (ξ i) 0 r hr) ≤ b i} =
      {g | ∀ j : Fin m × h.sites, g (continuumMetricPoint j.2 (ξ j.1) 0 r hr) ≤
        b j.1 - h.height j.2} := by
    ext g
    simp only [mem_ofPred_eq, Prod.forall, le_sub_iff_add_le']
  have hrow := eventually_nqrObsRow h hh hr ξ hξ
  have hpt (j : Fin m × h.sites) : ∀ᶠ N : ℕ in atTop,
      ∃ hlt : ((nqrWedgeRow (nqrEps N) j.2.val : ℕ) : ℝ) / N <
        ((nqrObsRow (nqrEps N) r (ξ j.1) : ℕ) : ℝ) / N,
      readoutPoint h hr ξ N j = nqrGridPoint N r (nqrWedgeRow (nqrEps N) j.2.val)
        (nqrObsRow (nqrEps N) r (ξ j.1)) hlt := by
    filter_upwards [eventually_ge_atTop 1, hrow] with N hN ⟨hrows, _, _⟩
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hlt : ((nqrWedgeRow (nqrEps N) j.2.val : ℕ) : ℝ) / N <
        ((nqrObsRow (nqrEps N) r (ξ j.1) : ℕ) : ℝ) / N :=
      div_lt_div_of_pos_right (by exact_mod_cast hrows j.1 _ j.2.property) hN0
    refine ⟨hlt, ?_⟩
    simp only [readoutPoint, hlt, dite_true]
  have hz (j : Fin m × h.sites) : Tendsto (fun N => readoutPoint h hr ξ N j) atTop
      (𝓝 (continuumMetricPoint j.2 (ξ j.1) 0 r hr)) :=
    tendsto_nqrGridPoint hr (hpt j)
      ((eventually_ge_atTop 1).mono fun N hN => nqrWedgeRow_error hN (hh j.2))
      (hrow.mono fun N hN => hN.2.2 j.1)
  have hgrid (j : Fin m × h.sites) : ∀ᶠ N : ℕ in atTop, ∃ p q : ℤ,
      (readoutPoint h hr ξ N j).val 2 = (p : ℝ) / N ∧
        (readoutPoint h hr ξ N j).val 3 = (q : ℝ) / N := by
    filter_upwards [hpt j] with N ⟨hlt, he⟩
    refine ⟨(nqrWedgeRow (nqrEps N) j.2.val : ℕ), (nqrObsRow (nqrEps N) r (ξ j.1) : ℕ), ?_⟩
    rw [he]
    exact ⟨by rw [Int.cast_natCast]; rfl, by rw [Int.cast_natCast]; rfl⟩
  rw [hset]
  refine le_antisymm ?_ ?_
  · have hcont : Tendsto (fun η : ℝ => mqrCdf h ⟨r, hr⟩ ξ hξ fun i => b i + η) (𝓝[>] 0)
        (𝓝 (mqrCdf h ⟨r, hr⟩ ξ hξ b)) := by
      have hc : Continuous fun η : ℝ => mqrCdf h ⟨r, hr⟩ ξ hξ fun i => b i + η :=
        (KPZFixedPoint.continuous_mqrCdf_thresholds h ⟨r, hr⟩ ξ hξ).comp (by fun_prop)
      have h0 := hc.tendsto 0
      simp only [add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hcont (eventually_mem_nhdsWithin.mono fun η hη => ?_)
    exact measureReal_le_of_tendsto_readout β.toMeasure _ hW hind P hP _ _ hz hgrid _
      (fun j => b j.1 + η - h.height j.2) _
      (tendsto_gapProbability hM2 hM3 β.toMeasure _ hW hind h hh hr ξ hξ fun i => b i + η)
      (tendsto_readoutThreshold h hh hr ξ hξ fun i => b i + η)
      fun j => by linarith [mem_Ioi.mp hη]
  · exact le_measureReal_of_tendsto_readout β.toMeasure _ hW hind P hP _ _ hz hgrid _ _
      (tendsto_gapProbability hM2 hM3 β.toMeasure _ hW hind h hh hr ξ hξ b)
      (tendsto_readoutThreshold h hh hr ξ hξ b)

end KPZIdentification.Existence.Assembly

end
