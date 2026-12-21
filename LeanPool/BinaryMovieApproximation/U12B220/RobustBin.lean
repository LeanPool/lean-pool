/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B220.ProxyPrice
public import LeanPool.BinaryMovieApproximation.U12B220.BernoulliLimit
public import LeanPool.BinaryMovieApproximation.U12B216.DyadicWhole

/-! The original selected two-bin population inequality, for every
genuine finite native competitor sequence and over the two prescribed
limits. A missing early bin with positive later mass yields infinity. -/

@[expose] public section
namespace U12B220
open Set MeasureTheory Filter A62U12.Path
open A62U12.Ideal hiding Film
open U12B105 U12B182 U12B203 U12B206 U12B209 U12B213 U12B216 U12B136 U12B176
open scoped ENNReal NNReal Topology
noncomputable section




open scoped Classical in
theorem native_two_bin_frequent_budget {S : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, MeasurableSpace (S n)]
    [∀ n, MeasurableSingletonClass (S n)]
    (C : ∀ n, Rival (S n)) (d : ∀ n, S n → Bool) (seed : ∀ n, S n)
    (P : ∀ n, Measure (ℝ → S n)) (Q : ∀ _j n, Measure (RegularPath (S n)))
    [∀ n, IsProbabilityMeasure (P n)] [∀ j n, IsProbabilityMeasure (Q j n)]
    (lp : ∀ n, hiddenLaw (rivalSkeleton (C n)) (P n))
    (lq : ∀ j n, hiddenLaw (rivalSkeleton (retimedRival (C n) (mesh j) (mesh_pos j)))
      ((Q j n).map Subtype.val))
    (V : Measure Film) [IsProbabilityMeasure V] (st : lineStationary V)
    (fin : Integrable trueCount V) (pos : 0 < ∫ f, trueCount f ∂V)
    (wc : ∀ j, WordConverges (fun n => (P n).map (rivalGridWord (opp (d n)) (mesh j)))
      (V.map (sample (mesh j))))
    {k : ℕ} (hk : 0 < k) (proper : ∀ᵐ f ∂V, properPackets f (2 * k - 1) (2 * k))
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    {a b w : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) (w0 : 0 ≤ w)
    (nullI : (∫ f, fullNativeMarks (2 * k - 1) (2 * k) (frontier (symmetricBinGate hk G (Ioc a
      (a + w)))) f ∂V) = 0)
    (nullJ : (∫ f, fullNativeMarks (2 * k - 1) (2 * k) (frontier (symmetricBinGate hk G (Ioc b
      (b + w)))) f ∂V) = 0)
    {budget : ℝ} (bounded : ∃ᶠ n in atTop, dissipation (C n) ≤ budget) :
    let rate := ∫ f,trueCount f ∂V
    let x := observedBin V hk G (Ioc a (a+w)) rate
    let y := observedBin V hk G (Ioc b (b+w)) rate
    x<y→0<x ∧ rate*bernPrice y x≤(k:ℝ)*budget := by
  dsimp only
  intro targetInc
  let I := Ioc a (a+w)
  let J := Ioc b (b+w)
  let ρ := ∫ f,trueCount f ∂V
  let x := observedBin V hk G I ρ
  let y := observedBin V hk G J ρ
  let W (j : ℕ) := V.map (sample (mesh j))
  let r (j : ℕ) := (W j).real ingress/mesh j
  let s (j n : ℕ) := seenRate (P n) (opp (d n)) (mesh j)
  let Vn (j n : ℕ) := (Q j n).map (U12B213.colorFilm (opp (d n)))
  let mh (B : Set ℝ) (j : ℕ) :=
    (⨆ m : ℕ,epochMean (W j) (mesh j) (2*k-1) (2*k) m (symmetricBinGate hk G B))/r j
  let f (D : Set ℝ) (j n : ℕ) := observedBin (Vn j n) hk G D (s j n)
  have mI : MeasurableSet I := measurableSet_Ioc
  have mJ : MeasurableSet J := measurableSet_Ioc
  have stage (B : Set ℝ) (mB : MeasurableSet B)
      (zero : (∫ f,fullNativeMarks (2*k-1) (2*k) (frontier (symmetricBinGate hk G B)) f ∂V)=0) :
      (∀ j,0<(W j).real ingress→Tendsto (f B j) atTop (𝓝 (mh B j))) ∧
        (∀ᶠ j in atTop,0<(W j).real ingress) ∧
        Tendsto (mh B) atTop (𝓝 (observedBin V hk G B ρ)) := by
    have t := native_family_whole_two_stage C (fun n=>opp (d n)) seed P Q lp lq V st fin wc
      (2*k-1) (2*k) proper (symmetricBinGate_measurable hk mG mB) zero
    exact ⟨t.2.2.1,t.2.2.2 pos⟩
  have ix := stage I mI nullI
  have iy := stage J mJ nullJ
  have HB (j n : ℕ) : f I j n∈Icc 0 1 ∧ f J j n∈Icc 0 1 :=
    ⟨proxy_observedBin_bounds (C n) (d n) (P n) (Q j n) (lp n) (mesh_pos j) (lq j n) hk mG mI,
      proxy_observedBin_bounds (C n) (d n) (P n) (Q j n) (lp n) (mesh_pos j) (lq j n) hk mG mJ⟩
  have R : Tendsto r atTop (𝓝 ρ) := native_dyadic_intensity V st fin
  have rlim (j : ℕ) : Tendsto (s j) atTop (𝓝 (r j)) := by
    let _ (n : ℕ) : IsProbabilityMeasure ((P n).map (rivalGridWord (opp (d n)) (mesh j))) :=
      (Measure.isProbabilityMeasure_map_iff
        (rivalGridWord_measurable _ _).aemeasurable).mpr inferInstance
    let _ : IsProbabilityMeasure (W j) :=
      (Measure.isProbabilityMeasure_map_iff (sample_measurable _).aemeasurable).mpr inferInstance
    exact (crossing_from_words _ _ (wc j)).div_const _
  have large : ∀ᶠ j in atTop,(mh I j∈Icc 0 1 ∧ mh J j∈Icc 0 1) ∧
      (0<mh I j ∧ r j*bernPrice (mh J j) (mh I j)≤(k:ℝ)*budget) := by
    filter_upwards [ix.2.1,ix.2.2.eventually_lt iy.2.2 targetInc] with j hpos hinc
    have rp : 0<r j := div_pos hpos (mesh_pos j)
    have xlim := ix.1 j hpos
    have ylim := iy.1 j hpos
    have positive := (rlim j).eventually (Ioi_mem_nhds rp)
    have increase := xlim.eventually_lt ylim hinc
    have frequ : ∃ᶠ n in atTop,0<f I j n ∧ s j n*bernPrice (f J j n) (f I j n)≤(k:ℝ)*budget := by
      refine (bounded.and_eventually (positive.and increase)).mono ?_
      rintro n ⟨B,sp,inc⟩
      have h := native_proxy_bin_price (C n) (d n) (P n) (Q j n) (lp n) (mesh_pos j) (lq j n)
        (seed n) hk mG a0 ab w0 sp inc
      exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left B (Nat.cast_nonneg _))⟩
    exact ⟨⟨isClosed_Icc.mem_of_tendsto xlim (Eventually.of_forall fun n=>(HB j n).1),
      isClosed_Icc.mem_of_tendsto ylim (Eventually.of_forall fun n=>(HB j n).2)⟩,
      bern_budget_pass (rlim j) xlim ylim rp hinc (Eventually.of_forall (HB j)) frequ⟩
  exact bern_budget_pass R ix.2.2 iy.2.2 pos targetInc (large.mono (fun _ h=>h.1))
    (large.mono (fun _ h=>h.2)).frequently

open scoped Classical in
theorem frequently_cheap_of_raw_liminf (σ : ℕ → ℝ) (B : ℝ≥0)
    (low : liminf (fun n => ENNReal.ofReal (σ n)) atTop < (B : ℝ≥0∞)) :
    ∃ᶠ n in atTop,σ n≤(B:ℝ) := by
  have e : 0<(B:ℝ≥0∞) := (bot_le : (0:ℝ≥0∞)≤_).trans_lt low
  have p : 0<(B:ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp e)
  have fq := frequently_lt_of_liminf_lt (h:=low)
  refine fq.mono fun i h=>?_
  have w : ENNReal.ofReal (σ i)<ENNReal.ofReal (B:ℝ) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using h
  exact ((ENNReal.ofReal_lt_ofReal_iff p).mp w).le

open scoped Classical in
/-- Passage to the exact extended liminf, not a finite value with
an artificial convention for `log 0`. -/
theorem robust_liminf_from_frequent_budget (σ : ℕ → ℝ) {k r x y : ℝ} (kp : 0 < k)
    (witness : ∀ B : ℝ,(∃ᶠ n in atTop,σ n≤B)→0<x ∧ r*bernPrice y x≤k*B) :
    let L := liminf (fun n=>ENNReal.ofReal (σ n)) atTop
    (x=0→L=⊤ ∧ Tendsto σ atTop atTop) ∧ (0<x→ENNReal.ofReal (r*bernPrice y x/k)≤L) := by
  dsimp only
  let L := liminf (fun n=>ENNReal.ofReal (σ n)) atTop
  constructor
  · intro zero
    constructor
    · by_contra! ne
      have l : L<⊤ := lt_of_le_of_ne le_top ne
      obtain ⟨B,low,_⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp l
      have p := (witness B (frequently_cheap_of_raw_liminf σ B low)).1
      linarith
    · refine tendsto_atTop.mpr (fun B=>?_ )
      have N : ¬ (∃ᶠ n in atTop,σ n≤B) := by
        intro e
        exact (witness B e).1.ne' zero
      exact (not_frequently.mp N).mono (fun _ h=>(lt_of_not_ge h).le)
  · intro _
    by_contra! bad
    obtain ⟨B,low,high⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp bad
    have low' := (witness B (frequently_cheap_of_raw_liminf σ B low)).2
    have h : ENNReal.ofReal (B:ℝ)<ENNReal.ofReal (r*bernPrice y x/k) := by
      simpa only [ENNReal.ofReal_coe_nnreal] using high
    have q := (ENNReal.ofReal_lt_ofReal_iff'.mp h).1
    exact ((lt_div_iff₀ kp).mp q).not_ge (by simpa only [mul_comm] using low')

open scoped Classical in
/-- Original population two-bin inequality for every actual approximating
family, with exact robust liminf and the x=0<y divergence. The chart
can obtain finite-word convergence from local weak laws as in CP50. -/
theorem native_robust_bernoulli {S : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, MeasurableSpace (S n)]
    [∀ n, MeasurableSingletonClass (S n)]
    (C : ∀ n, Rival (S n)) (d : ∀ n, S n → Bool) (seed : ∀ n, S n)
    (P : ∀ n, Measure (ℝ → S n)) (Q : ∀ _j n, Measure (RegularPath (S n)))
    [∀ n, IsProbabilityMeasure (P n)] [∀ j n, IsProbabilityMeasure (Q j n)]
    (lp : ∀ n, hiddenLaw (rivalSkeleton (C n)) (P n))
    (lq : ∀ j n, hiddenLaw (rivalSkeleton (retimedRival (C n) (mesh j) (mesh_pos j)))
      ((Q j n).map Subtype.val))
    (V : Measure Film) [IsProbabilityMeasure V] (st : lineStationary V)
    (fin : Integrable trueCount V) (pos : 0 < ∫ f, trueCount f ∂V)
    (wc : ∀ j, WordConverges (fun n => (P n).map (rivalGridWord (opp (d n)) (mesh j)))
      (V.map (sample (mesh j))))
    {k : ℕ} (hk : 0 < k) (proper : ∀ᵐ f ∂V, properPackets f (2 * k - 1) (2 * k))
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    {a b w : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) (w0 : 0 ≤ w)
    (nullI : (∫ f, fullNativeMarks (2 * k - 1) (2 * k) (frontier (symmetricBinGate hk G (Ioc a
      (a + w)))) f ∂V) = 0)
    (nullJ : (∫ f, fullNativeMarks (2 * k - 1) (2 * k) (frontier (symmetricBinGate hk G (Ioc b
      (b + w)))) f ∂V) = 0) :
    let rate := ∫ f,trueCount f ∂V
    let x := observedBin V hk G (Ioc a (a+w)) rate
    let y := observedBin V hk G (Ioc b (b+w)) rate
    let L := liminf (fun n=>ENNReal.ofReal (dissipation (C n))) atTop
    x<y→(x=0→L=⊤ ∧ Tendsto (fun n=>dissipation (C n)) atTop atTop) ∧
      (0<x→ENNReal.ofReal (rate*bernPrice y x/(k:ℝ))≤L) := by
  dsimp only
  intro inc
  refine robust_liminf_from_frequent_budget (fun n=>dissipation (C n)) (Nat.cast_pos.mpr hk)
    (fun B hb=>?_ )
  exact native_two_bin_frequent_budget C d seed P Q lp lq V st fin pos wc hk proper mG a0 ab w0
    nullI nullJ hb inc

end
end U12B220
