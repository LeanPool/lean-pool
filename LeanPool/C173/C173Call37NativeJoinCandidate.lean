/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call37NativeMixedPiecesCandidate
public import LeanPool.C173.C173LikelihoodSubsequence
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic.Ring

/-! # The hExtra join with the literal shifted initial potential -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Finset
open scoped NNReal Topology BigOperators

namespace C173.Call37
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P : Measure Ω} {K₀ : ι → ι → ℝ} {T : ℝ}

/-- An arbitrary per-cell row sums over the actual active prefix when
weighted by the literal bare left-alive indicator. -/
theorem unit_alive_sum_prefix (path : GibbsQuarticPath P K₀ 0 0 T)
    (R : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (w : Ω)
    (hc : ContinuousOn (fun s ↦ path.state s w) (Set.Icc 0 τ))
    {n : ℕ} {t : ℕ → ℝ≥0} (ht : Monotone t) (h0 : (t 0 : ℝ) = 0)
    (hend : (t n : ℝ) = τ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ∀ j < n, (t (j + 1) : ℝ) - t j ≤ δ) (f : ℕ → ℝ) :
    (∑ j ∈ range n, unitAlive path R τ (t j) w * f j) =
      ∑ j ∈ range (nativeStopPrefix path R τ t n w), f j := by
  classical
  obtain ⟨k, hk, hakt, _, _⟩ := radius_stop_grid_prefix path hτ hδ w hc ht h0 hend hm
  rw [nativeStopPrefix_eq path hk hakt]
  rw [← Finset.sum_subset (Finset.range_mono hk)]
  · apply sum_congr rfl
    intro j hj
    have hjk := mem_range.mp hj
    simp [unitAlive, (hakt j (hjk.le.trans hk)).2 hjk]
  · intro j hj hjk
    have hdead : w ∉ Call11.alive path R τ (t j) (t j).coe_nonneg := by
      intro he
      exact hjk (mem_range.mpr ((hakt j (mem_range.mp hj).le).1 he))
    simp [unitAlive, hdead]

/-- Signed graph Brownian variation on the original grid. The double sum
is over darts, so the half must be retained. Both terms use bare alive weights. -/
def brownianCentered (path : GibbsQuarticPath P K₀ 0 0 T)
    (G : SimpleGraph ι) [DecidableRel G.Adj] (da dk R τ : ℝ)
    (t : ℕ → ℝ≥0) (n : ℕ) (w : Ω) : ℝ :=
  da * (∑ i, Call12.rawQV path i t (fun j ↦ unitAlive path R τ (t j)) n w) +
    (dk/2) * (∑ i, ∑ l, if G.Adj i l then
      Call33.rawEdgeQV path i l t (fun j ↦ unitAlive path R τ (t j)) n w else 0)

/-- The signed finite graph sum converges a.s. on a further subsequence
of each prescribed subsequence. Only the already checked site and
edge convergence are used; edges sharing a site need not be independent. -/
theorem brownian_centered_subsequence [IsProbabilityMeasure P]
    (path : GibbsQuarticPath P K₀ 0 0 T) (hT : 0 < T)
    (G : SimpleGraph ι) [DecidableRel G.Adj] (da dk R τ : ℝ)
    {n : ℕ → ℕ} {t : ℕ → ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (ht : ∀ a, Monotone (t a)) (h0 : ∀ a, (t a 0 : ℝ) = 0)
    (hend : ∀ a, (t a (n a) : ℝ) = τ) (hδ : ∀ a, 0 ≤ δ a)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ atTop (𝓝 0)) (q : ℕ → ℕ) (hq : StrictMono q) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ w ∂P,
      Tendsto (fun j ↦ brownianCentered path G da dk R τ (t (q (r j))) (n (q (r j))) w)
        atTop (𝓝 0) := by
  classical
  let U (i : ι) (a : ℕ) (w : Ω) := Call12.rawQV path i (t a)
    (fun j ↦ unitAlive path R τ (t a j)) (n a) w
  let V (e : ι × ι) (a : ℕ) (w : Ω) := if G.Adj e.1 e.2 then
    Call33.rawEdgeQV path e.1 e.2 (t a) (fun j ↦ unitAlive path R τ (t a j)) (n a) w else 0
  let f : ι ⊕ (ι × ι) → ℕ → Ω → ℝ := Sum.elim U V
  have h (i : ι ⊕ (ι × ι)) : TendstoInMeasure P (f i) atTop (fun _ ↦ 0) := by
    cases i with
    | inl i => exact bare_site_qv_tendsto path hT R τ i ht h0 hend hδ hm hlim
    | inr e =>
      by_cases hadj : G.Adj e.1 e.2
      · simpa only [f, Sum.elim_inr, V, ite_eq_left hadj] using
          bare_edge_qv_tendsto path hT R τ hadj.ne ht h0 hend hδ hm hlim
      · simpa only [f, Sum.elim_inr, V, ite_eq_right hadj] using
          (tendstoInMeasure_of_tendsto_ae (μ := P) (fun _ : ℕ ↦ aestronglyMeasurable_const)
            (Eventually.of_forall fun _ : Ω ↦ tendsto_const_nhds (x := (0 : ℝ))))
  obtain ⟨r, hr, hrf⟩ := finite_likelihood_subsequence
    (univ : Finset (ι ⊕ (ι × ι))) (fun i _ ↦ h i) q hq
  refine ⟨r, hr, ?_⟩
  have hall : ∀ᵐ w ∂P, ∀ i : ι ⊕ (ι × ι),
      Tendsto (fun j ↦ f i (q (r j)) w) atTop (𝓝 0) :=
    ae_all_iff.mpr fun i ↦ hrf i (mem_univ _)
  filter_upwards [hall] with w hw
  have hU := tendsto_finsetSum univ (fun i (_ : i ∈ (univ : Finset ι)) ↦ hw (Sum.inl i))
  have hV := tendsto_finsetSum univ (fun i (_ : i ∈ (univ : Finset ι)) ↦
    tendsto_finsetSum univ (fun l (_ : l ∈ (univ : Finset ι)) ↦ hw (Sum.inr (i, l))))
  simpa only [f, Sum.elim_inl, Sum.elim_inr, U, V, brownianCentered, sum_const_zero,
    mul_zero, add_zero]
    using ((tendsto_const_nhds (x := da)).mul hU).add
      ((tendsto_const_nhds (x := dk/2)).mul hV)

/-- Exact added-log before the initial normalizer, literally the sequence
named in the checked Call33 premise hExtra. -/
def addedNativeLog (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R τ : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (w : Ω) : ℝ :=
  -Call33.quadShift K₀ K (path.state 0 w)/T +
    ∑ j ∈ range n, Call33.extraCell path K u R τ t j w

/-- Square correction for a site (c=0) or a difference of sites (c=1).
Here the second square uses the true native Brownian displacement scaled by
the site noise, not a rotated driver at the level of the state. -/
def projectedReplacement (path : GibbsQuarticPath P K₀ 0 0 T)
    (R τ : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (w : Ω) (i l : ι) (c : ℝ) : ℝ :=
  ∑ j ∈ range (nativeStopPrefix path R τ t n w),
      (((path.state (t (j + 1)) w i-c * path.state (t (j + 1)) w l) -
        (path.state (t j) w i-c * path.state (t j) w l)) ^ 2 -
      (Real.sqrt (2 * T) *
        ((nativeHarmonicCell path t w i j).dw-c * (nativeHarmonicCell path t w l j).dw)) ^ 2)

/-- The literal graph-form square correction, using directed adjacency with
a half. It is signed and need not be nonnegative. -/
def physicalReplacement (path : GibbsQuarticPath P K₀ 0 0 T)
    (G : SimpleGraph ι) [DecidableRel G.Adj] (da dk R τ : ℝ)
    (t : ℕ → ℝ≥0) (n : ℕ) (w : Ω) : ℝ :=
  da * (∑ i, projectedReplacement path R τ t n w i i 0) +
    (dk/2) * (∑ i, ∑ l, if G.Adj i l then projectedReplacement path R τ t n w i l 1 else 0)

/-- Replacing the full graph quadratic variation by the scaled Brownian
variation is an almost-sure error, without subsequencing or tightness. -/
theorem physical_replacement_ae (path : GibbsQuarticPath P K₀ 0 0 T)
    (G : SimpleGraph ι) [DecidableRel G.Adj] (da dk R : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {n : ℕ → ℕ} {t : ℕ → ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (ht : ∀ a, Monotone (t a)) (h0 : ∀ a, (t a 0 : ℝ) = 0)
    (hend : ∀ a, (t a (n a) : ℝ) = τ) (hδ : ∀ a, 0 ≤ δ a)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    ∀ᵐ w ∂P, Tendsto (fun a ↦ physicalReplacement path G da dk R τ (t a) (n a) w)
      atTop (𝓝 0) := by
  filter_upwards [path.pathwise τ hτ, ae_native_grid_displacement path hτ] with w hw hd
  have hshift : ContinuousOn (path.shifted w) (Set.Icc 0 τ) :=
    continuousOn_pi.2 fun i s hs ↦ (hw.2 s hs i).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun s ↦ path.state s w) (Set.Icc 0 τ) := hshift.add hw.1
  have hP (i l : ι) (c : ℝ) :
      Tendsto (fun a ↦ projectedReplacement path R τ (t a) (n a) w i l c) atTop (𝓝 0) := by
    apply native_projected_replacement_tendsto path R hτ.le w hc i l c ht h0 hend hδ hm hlim
    intro a j hj r
    apply hd (ht a (Nat.le_succ j)) _ r
    rw [← hend a]
    exact_mod_cast ht a hj
  have hs := tendsto_finsetSum univ
    (fun i (_ : i ∈ (univ : Finset ι)) ↦ hP i i 0)
  have he (i l : ι) : Tendsto (fun a ↦ if G.Adj i l then
      projectedReplacement path R τ (t a) (n a) w i l 1 else 0) atTop (𝓝 0) := by
    by_cases hadj : G.Adj i l
    · simpa only [ite_eq_left hadj] using hP i l 1
    · simp only [ite_eq_right hadj]
      exact tendsto_const_nhds
  have hes := tendsto_finsetSum univ (fun i (_ : i ∈ (univ : Finset ι)) ↦
    tendsto_finsetSum univ (fun l (_ : l ∈ (univ : Finset ι)) ↦ he i l))
  simpa only [physicalReplacement, sum_const_zero, mul_zero, add_zero] using
    ((tendsto_const_nhds (x := da)).mul hs).add ((tendsto_const_nhds (x := dk/2)).mul hes)

/-- Terminal hExtra adapter. The identity is the grid telescope and the
residual is strictly the physical-square/noise-square swap (not a
likelihood limit or a force-sampling limit). Deterministic bulk convergence
and native QV are called here, not supplied as assumptions. -/
theorem added_native_log_tendsto_of_telescope [IsProbabilityMeasure P]
    (path : GibbsQuarticPath P K₀ 0 0 T) (hT : 0 < T)
    (G : SimpleGraph ι) [DecidableRel G.Adj] (da dk : ℝ)
    (K : ι → ι → ℝ) (u R : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {n : ℕ → ℕ} {t : ℕ → ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (ht : ∀ a, Monotone (t a)) (h0 : ∀ a, (t a 0 : ℝ) = 0)
    (hend : ∀ a, (t a (n a) : ℝ) = τ) (hδ : ∀ a, 0 ≤ δ a)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ atTop (𝓝 0))
    (hmeas : ∀ a, AEStronglyMeasurable (addedNativeLog path K u R τ (t a) (n a)) P)
    (hgrid : ∀ᵐ w ∂P, ∀ a,
      addedNativeLog path K u R τ (t a) (n a) w =
      addedBulk path K u (t a) (nativeStopPrefix path R τ (t a) (n a) w) w +
        (2 * T * brownianCentered path G da dk R τ (t a) (n a) w +
          physicalReplacement path G da dk R τ (t a) (n a) w) / (4 * T)) :
    TendstoInMeasure P (fun a ↦ addedNativeLog path K u R τ (t a) (n a)) atTop
      (Call33.nativeQuadraticStoppedAction path K u R τ) := by
  rw [exists_seq_tendstoInMeasure_atTop_iff hmeas]
  intro q hq
  obtain ⟨r, hr, hBrown⟩ := brownian_centered_subsequence path hT G da dk R τ
    ht h0 hend hδ hm hlim q hq
  refine ⟨r, hr, ?_⟩
  have hres := physical_replacement_ae path G da dk R hτ ht h0 hend hδ hm hlim
  filter_upwards [path.pathwise τ hτ, hBrown, hres, hgrid] with w hw hB hR hF
  have hshift : ContinuousOn (path.shifted w) (Set.Icc 0 τ) :=
    continuousOn_pi.2 fun i s hs ↦ (hw.2 s hs i).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun s ↦ path.state s w) (Set.Icc 0 τ) := hshift.add hw.1
  have hbulk := (addedBulk_tendsto path K u R hτ.le w hc ht h0 hend hδ hm hlim).comp
    ((hq.comp hr).tendsto_atTop)
  have hres' := hR.comp ((hq.comp hr).tendsto_atTop)
  have hsum := hbulk.add ((((tendsto_const_nhds (x := 2 * T)).mul hB).add hres').div_const (4 * T))
  have he : (fun j ↦ addedNativeLog path K u R τ (t (q (r j))) (n (q (r j))) w) =
      fun j ↦ addedBulk path K u (t (q (r j)))
        (nativeStopPrefix path R τ (t (q (r j))) (n (q (r j))) w) w +
        (2 * T * brownianCentered path G da dk R τ (t (q (r j))) (n (q (r j))) w +
          physicalReplacement path G da dk R τ (t (q (r j))) (n (q (r j))) w) / (4 * T) :=
            funext fun j ↦ hF (q (r j))
  rw [he]
  simpa only [Function.comp_apply, mul_zero, add_zero, zero_div] using hsum

end C173.Call37
