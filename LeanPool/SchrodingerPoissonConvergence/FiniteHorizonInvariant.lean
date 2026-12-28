/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.LocalizedReference

/-! # Finite-horizon admissibility of the localized small-data witness -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Finset Filter LeanDirac Stage1Native.SharedAction
open scoped Topology
noncomputable section

/-- One-step coefficient used for the finite-window witness estimate. -/
def witnessStepRate (eps : ℝ) : ℝ := 3000 + 200 / eps

private theorem witnessStepRate_pos {eps : ℝ} (he : 0 < eps) : 0 < witnessStepRate eps := by
  unfold witnessStepRate
  positivity

private theorem witness_matter_rate {h eps K : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (he : 0 < eps) (hK : 0 ≤ K) :
    2 * h * K + h ^ 2 * (240 * K) + h ^ 2 * (38 * (2 * 1 * (2 * K / eps) + 1 * (15 * K)) +
      (22 * 1 * (15 * K) + (11 * 1 ^ 2 * (2 * K / eps) + 3 * 1 * (1 * (15 * K))) + K)) ≤ h *
        witnessStepRate eps * K := by
  have hsmall : h ^ 2 ≤ h := by
    rw [pow_two]
    exact mul_le_of_le_one_right hh.le hh₁
  have hx := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 1186 * K + 174 * (K / eps) by positivity)
  have hA : 0 ≤ h * K := mul_nonneg hh.le hK
  have hB : 0 ≤ h * (K / eps) := by positivity
  unfold witnessStepRate
  simp only [div_eq_mul_inv] at hx hB ⊢
  nlinarith only [hx, hA, hB]

private theorem witness_regulator_rate {h eps K : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (he : 0 < eps) (hK : 0 ≤ K) (hKs : 15 * K ≤ 1) :
    2 * h * K + h ^ 2 * (240 * K) + h ^ 2 * (57 * 1 * (2 * K / eps) +
      (7 * 1 * (15 * K) + (6 * 1 ^ 2 * (2 * K / eps) + 1 * (1 * (15 * K))) + 20 * 1 ^ 2 * (1 ^ 2 *
        (15 * K) + (15 * K) ^ 2 * (15 * K)) + K)) ≤
    h * witnessStepRate eps * K := by
  have hsmall : h ^ 2 ≤ h := by
    rw [pow_two]
    exact mul_le_of_le_one_right hh.le hh₁
  have hs : (15 * K) ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (show 0 ≤ 15 * K by positivity) hKs 2
  have ht := mul_le_mul_of_nonneg_right hs (show 0 ≤ 20 * h ^ 2 * (15 * K) by positivity)
  have hx := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 961 * K + 126 * (K / eps) by positivity)
  have hA : 0 ≤ h * K := mul_nonneg hh.le hK
  have hB : 0 ≤ h * (K / eps) := by positivity
  unfold witnessStepRate
  simp only [div_eq_mul_inv] at hx hB ⊢
  nlinarith only [ht, hx, hA, hB]

/-- Recover the next link's finite spatial norms from the current bond
    energies and both actual outgoing increments. -/
theorem incoming_bounds_of_outgoing_increments (h eps : ℝ) (z : ℂ) (u v : ℕ → Profile CubicSite)
  (n : ℕ)
    {K L : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (he : 0 < eps) (he₁ : eps ≤ 1) (hz : ‖z‖ = 1)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hin : IncomingEnergyBounds h eps z u v n K)
    (hp : SpatialBound 2 (fun i => u (n + 2) i - z * u (n + 1) i) (h * L * K))
    (hc : SpatialBound 2 (fun i => v (n + 2) i - v (n + 1) i) (h * L * K))
    (hfu : Tendsto (u (n + 2)) cofinite (𝓝 0)) (hfv : Tendsto (v (n + 2)) cofinite (𝓝 0)) :
    IncomingEnergyBounds h eps z u v (n + 1) ((10 * (L + 1)) * K) := by
  let K' := (10 * (L + 1)) * K
  have hK' : 0 ≤ K' := by dsimp only [K']; positivity
  have hinc : h * L * K ≤ 2 * h * K' := by
    have ha : 0 ≤ h * K := by positivity
    have hb : 0 ≤ h * L * K := by positivity
    dsimp only [K']
    nlinarith only [ha, hb]
  have hp1 : SpatialBound 2 (u (n + 2)) (2 * K / eps + h * L * K) := by
    have hu : SpatialBound 2 (fun i => z * u (n + 1) i) (2 * K / eps) := by
      simpa only [hz, one_mul] using hin.matterMiddle.mul_const z
    refine (hu.add_sq hp).of_site_norm_le ?_
    intro i
    exact (congrArg norm (show u (n + 2) i = z * u (n + 1) i + (u (n + 2) i - z * u (n + 1) i) by
      ring)).le
  have hAmp : 2 * K / eps + h * L * K ≤ 2 * K'/eps := by
    apply (le_div_iff₀ he).mpr
    rw [add_mul, div_mul_cancel₀ _ he.ne']
    have ht : h * eps ≤ 1 := (mul_le_of_le_one_right hh.le he₁).trans hh₁
    have ht' := mul_le_mul_of_nonneg_right ht (show 0 ≤ L * K by positivity)
    dsimp only [K']
    nlinarith only [ht', hK, mul_nonneg hL hK]
  have hphase (i : CubicSite) : bondPair infiniteC19 (fun j => z * u (n + 1) j) (fun j => z * u (n
    + 1) j) i =
      bondPair infiniteC19 (u (n + 1)) (u (n + 1)) i := by
    rw [bondPair_self, bondPair_self]
    apply sum_congr rfl
    intro d _
    simp only [edgeDifference, ← mul_sub, norm_mul, hz, one_mul]
  have hphaseS : Summable (fun i => bondPair infiniteC19 (fun j => z * u (n + 1) j) (fun j => z *
    u (n + 1) j) i) := by
    simp_rw [hphase]
    exact hin.matterBonds.1
  have hpNext := bond_next_bound (fun i => z * u (n + 1) i) (u (n + 2)) hphaseS hp.summable_power
  have hcNext := bond_next_bound (v (n + 1)) (v (n + 2)) hin.regulatorBonds.1 hc.summable_power
  have hgrow : 2 * ((5 * K) ^ 2 + 96 * (h * L * K) ^ 2) ≤ (5 * K') ^ 2 := by
    have hh₂ : h ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hh.le hh₁ 2
    have hx := mul_le_mul_of_nonneg_right hh₂ (show 0 ≤ (L * K) ^ 2 by positivity)
    have hy : 0 ≤ L * K ^ 2 := by positivity
    dsimp only [K']
    nlinarith only [hx, hy, sq_nonneg K, sq_nonneg (L * K)]
  have hBP : totalBondSq (u (n + 2)) ≤ (5 * K') ^ 2 := by
    refine hpNext.2.trans ?_
    have ht := Real.tsum_le_of_sum_le (fun i => sq_nonneg ‖u (n + 2) i - z * u (n + 1) i‖) hp.2
    unfold totalBondSq
    simp_rw [hphase]
    exact (mul_le_mul_of_nonneg_left (add_le_add hin.matterBonds.2
      (mul_le_mul_of_nonneg_left ht (by norm_num))) (by norm_num)).trans hgrow
  have hBC : totalBondSq (v (n + 2)) ≤ (5 * K') ^ 2 := by
    refine hcNext.2.trans ?_
    have ht := Real.tsum_le_of_sum_le (fun i => sq_nonneg ‖v (n + 2) i - v (n + 1) i‖) hc.2
    exact (mul_le_mul_of_nonneg_left (add_le_add hin.regulatorBonds.2
      (mul_le_mul_of_nonneg_left ht (by norm_num))) (by norm_num)).trans hgrow
  have h5 : 0 ≤ 5 * K' := by positivity
  have hKmul : 3 * (5 * K') = 15 * K' := by ring
  exact ⟨hp.mono hinc, hc.mono hinc, hp1.mono hAmp, ⟨hpNext.1, hBP⟩, ⟨hcNext.1, hBC⟩,
    by simpa only [hKmul] using sixth_bound_from_energy h5 hfu hpNext.1 hBP,
    by simpa only [hKmul] using sixth_bound_from_energy h5 hfv hcNext.1 hBC⟩

/-- One full small-data transition. Both outgoing norms follow from
    the native forces, and the next layer re-enters the spatial class. -/
theorem point_reference_step_admissible (h eps a : ℝ) (z : ℂ) (mu : ℝ) (carrier : Carrier h z mu)
    (hh : 0 < h) (hh₁ : h ≤ 1) (he : 0 < eps) (he₁ : eps ≤ 1)
    (p0 c0 p1 c1 : Profile CubicSite) (n : ℕ) {R K : ℝ}
    (hK : 0 < K) (hKR : R ≤ K) (hKs : 15 * K ≤ 1) (href : UniformPointReference h a z R) :
    let live := polarizedHistory h p0 c0 p1 c1
    let ref := pointCarrierReference a z
    let u := fun j i => (live j).1 i - (ref j).1 i
    let v := fun j i => (live j).2 i - (ref j).2 i
    IncomingEnergyBounds h eps z u v n K →
    Tendsto (u (n + 1)) cofinite (𝓝 0) → Tendsto (v (n + 1)) cofinite (𝓝 0) →
    Tendsto (u (n + 2)) cofinite (𝓝 0) → Tendsto (v (n + 2)) cofinite (𝓝 0) →
    IncomingEnergyBounds h eps z u v (n + 1) ((10 * (witnessStepRate eps + 1)) * K) := by
  intro live ref u v hin hfu hfv hnfu hnfv
  have hR₁ : R ≤ 1 := by linarith only [hKR, hKs, hK]
  have hMatter : (ref (n + 1)).1 = pointCarrier a z (n + 1) := rfl
  have hMP (i : CubicSite) : ‖(ref (n + 1)).1 i‖ ≤ 1 := by
    rw [hMatter]
    exact ((href.matter (n + 1)).site_le (by decide) i).trans hR₁
  have hCP (i : CubicSite) : ‖(ref (n + 1)).2 i - 19‖ ≤ 1 :=
    ((href.tail (n + 1)).site_le (by decide) i).trans hR₁
  have hArea : SpatialBound 3 (stencil infiniteC19
      (fun i => (19 + ((ref (n + 1)).2 i - 19)) * (ref (n + 1)).1 i)) 1 := by
    rw [show (fun i => (19 + ((ref (n + 1)).2 i - 19)) * (ref (n + 1)).1 i) =
        (fun i => (ref (n + 1)).2 i * pointCarrier a z (n + 1) i) by
      funext i
      rw [hMatter]
      ring]
    exact (href.area (n + 1)).mono hR₁
  have ⟨hp, hc, _⟩ := live_outgoing_from_reference h eps z mu carrier p0 c0 p1 c1 ref n
    (K := K) (P := 1) (A := 1) (B := 1) (Dp := K) (Dc := K)
    hh hK hKs (le_refl 1) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hin hMP hCP
    (fun d => (href.matterBonds (n + 1) d).mono hR₁) (fun d => (href.tailBonds (n + 1) d).mono hR₁)
    hArea ((href.matter (n + 1)).mono hR₁) ((href.tail (n + 1)).mono hR₁) hfu hfv
    ((href.matterDefect n).mono hKR) ((href.tailDefect n).mono hKR)
  exact incoming_bounds_of_outgoing_increments h eps z u v n hh hh₁ he he₁ carrier.unit hK.le
    (witnessStepRate_pos he).le hin
    (hp.mono (witness_matter_rate hh hh₁ he hK.le)) (hc.mono (witness_regulator_rate hh hh₁ he
      hK.le hKs)) hnfu hnfv

/-- Exact agreement of both prepared layers gives every initial link norm. -/
theorem zero_incoming_link (h eps : ℝ) (z : ℂ) (u v : ℕ → Profile CubicSite) {K : ℝ}
    (hh : 0 ≤ h) (he : 0 < eps) (hK : 0 ≤ K) (u₀ : u 0 = 0) (u₁ : u 1 = 0)
    (v₀ : v 0 = 0) (v₁ : v 1 = 0) : IncomingEnergyBounds h eps z u v 0 K := by
  have hz (p : ℕ) (hp : p ≠ 0) {M : ℝ} (hM : 0 ≤ M) : SpatialBound p (0 : Profile CubicSite) M := by
    refine ⟨hM, fun s => ?_⟩
    simp only [Pi.zero_apply, norm_zero, zero_pow hp, sum_const_zero]
    exact pow_nonneg hM _
  have hb : bondPair infiniteC19 (0 : Profile CubicSite) 0 = 0 := by
    funext i
    simp [bondPair, edgeDifference, realPair]
  have hs : Summable (bondPair infiniteC19 (0 : Profile CubicSite) 0) := by
    rw [hb]
    exact summable_zero
  have ht : totalBondSq 0 ≤ (5 * K) ^ 2 := by
    unfold totalBondSq
    rw [hb]
    simp only [Pi.zero_apply, tsum_zero]
    positivity
  constructor
  · simp only [Nat.zero_add, u₀, u₁, Pi.zero_apply, mul_zero, sub_self]
    exact hz 2 (by decide) (show 0 ≤ 2 * h * K by positivity)
  · simp only [Nat.zero_add, v₀, v₁, Pi.zero_apply, sub_self]
    exact hz 2 (by decide) (show 0 ≤ 2 * h * K by positivity)
  · simpa only [Nat.zero_add, u₁] using hz 2 (by decide) (show 0 ≤ 2 * K / eps by positivity)
  · simpa only [Nat.zero_add, u₁] using And.intro hs ht
  · simpa only [Nat.zero_add, v₁] using And.intro hs ht
  · simpa only [Nat.zero_add, u₁] using hz 6 (by decide) (show 0 ≤ 15 * K by positivity)
  · simpa only [Nat.zero_add, v₁] using hz 6 (by decide) (show 0 ≤ 15 * K by positivity)

/-- The actual native history initialized by the first two reference
    layers. In particular χ is never read back from the reference when
    advancing this history. -/
def pointCarrierLive (h a : ℝ) (z : ℂ) : History :=
  polarizedHistory h (pointCarrierReference a z 0).1 (pointCarrierReference a z 0).2
    (pointCarrierReference a z 1).1 (pointCarrierReference a z 1).2

theorem point_live_is_poisson_prepared (h a : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    pointCarrierLive h a z = poissonPreparedHistory h {0} {0}
      (pointCarrier a z 0) (pointCarrier a z 1) := by
  unfold pointCarrierLive poissonPreparedHistory
  rw [point_reference_initial a z hz 0, point_reference_initial a z hz 1]

/-- Widen a link budget while preserving the same spatial and time norms. -/
theorem incoming_budget_mono {h eps : ℝ} {z : ℂ} {u v : ℕ → Profile CubicSite} {n : ℕ}
    {K R : ℝ} (hh : 0 ≤ h) (he : 0 < eps) (hK : 0 ≤ K) (hKR : K ≤ R)
    (hs : IncomingEnergyBounds h eps z u v n K) : IncomingEnergyBounds h eps z u v n R := by
  refine ⟨hs.matterIncrement.mono ?_, hs.regulatorIncrement.mono ?_, hs.matterMiddle.mono ?_,
    ⟨hs.matterBonds.1, hs.matterBonds.2.trans ?_⟩, ⟨hs.regulatorBonds.1,
      hs.regulatorBonds.2.trans ?_⟩,
    hs.matterSixth.mono ?_, hs.regulatorSixth.mono ?_⟩
  · exact mul_le_mul_of_nonneg_left hKR (by positivity)
  · exact mul_le_mul_of_nonneg_left hKR (by positivity)
  · exact div_le_div_of_nonneg_right (by gcongr) he.le
  · exact pow_le_pow_left₀ (by positivity) (by gcongr) 2
  · exact pow_le_pow_left₀ (by positivity) (by gcongr) 2
  · exact mul_le_mul_of_nonneg_left hKR (by norm_num)
  · exact mul_le_mul_of_nonneg_left hKR (by norm_num)

/-- Fix any finite window. There is a single strictly positive reference
    amplitude, selected at initialization, with uniform reference defect
    bounds and an admissible weak live χ field on every link in the
    window. The launch may shrink as the window is lengthened. -/
theorem point_reference_finite_window (h eps : ℝ) (z : ℂ) (mu : ℝ) (carrier : Carrier h z mu)
    (hh : 0 < h) (hh₁ : h ≤ 1) (he : 0 < eps) (he₁ : eps ≤ 1)
    (N : ℕ) {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ eps ^ 2 / 30000) :
    ∃ a > 0, let live := pointCarrierLive h a z
      let ref := pointCarrierReference a z
      let u := fun j i => (live j).1 i - (ref j).1 i
      let v := fun j i => (live j).2 i - (ref j).2 i
      UniformPointReference h a z R ∧ (ref 0).1 0 ≠ 0 ∧
      (∀ n ≤ N, IncomingEnergyBounds h eps z u v n R) ∧
      (∀ n ≤ N + 1, ∀ i, ‖(live n).2 i - 19‖ ≤ eps ^ 2 / 608) := by
  let G := 10 * (witnessStepRate eps + 1)
  have hG₁ : 1 ≤ G := by
    dsimp only [G]
    linarith only [witnessStepRate_pos he]
  have hG : 0 < G := zero_lt_one.trans_le hG₁
  let eta := R / G ^ N
  let size (n : ℕ) := eta * G ^ n
  have heta : 0 < eta := div_pos hR (pow_pos hG _)
  have hsize (n : ℕ) : 0 < size n := mul_pos heta (pow_pos hG _)
  have hηsize (n : ℕ) : eta ≤ size n := by
    dsimp only [size]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hG₁) heta.le
  have hRcap (n : ℕ) (hn : n ≤ N) : size n ≤ R := by
    have hpow := pow_le_pow_right₀ hG₁ hn
    refine (mul_le_mul_of_nonneg_left hpow heta.le).trans_eq ?_
    exact div_mul_cancel₀ _ (pow_ne_zero _ hG.ne')
  have hηR : eta ≤ R := (hηsize N).trans (hRcap N le_rfl)
  have hε₂ : eps ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ he.le he₁ 2
  have hR₁ : R ≤ 1 := by linarith only [hRsmall, hε₂]
  obtain ⟨a, ha, href⟩ := exists_point_reference_budget h hh z mu carrier heta (hηR.trans hR₁)
  let ref := pointCarrierReference a z
  let live := pointCarrierLive h a z
  let u := fun j i => (live j).1 i - (ref j).1 i
  let v := fun j i => (live j).2 i - (ref j).2 i
  have hrf (j : ℕ) := point_reference_far_field a z j
  have hlf (j : ℕ) : Tendsto (live j).1 cofinite (𝓝 0) ∧ Tendsto (live j).2 cofinite (𝓝 19) :=
    live_quiet_far_field h (ref 0).1 (ref 0).2 (ref 1).1 (ref 1).2
      (hrf 0).1 (hrf 0).2 (hrf 1).1 (hrf 1).2 j
  have huf (j : ℕ) : Tendsto (u j) cofinite (𝓝 0) := by
    change Tendsto (fun i => (live j).1 i - pointCarrier a z j i) cofinite (𝓝 0)
    simpa only [sub_self] using (hlf j).1.sub (hrf j).1
  have hvf (j : ℕ) : Tendsto (v j) cofinite (𝓝 0) := by
    simpa only [sub_self] using (hlf j).2.sub (hrf j).2
  have u₀ : u 0 = 0 := by funext i; exact sub_self _
  have u₁ : u 1 = 0 := by funext i; exact sub_self _
  have v₀ : v 0 = 0 := by funext i; exact sub_self _
  have v₁ : v 1 = 0 := by funext i; exact sub_self _
  have hstate (n : ℕ) (hn : n ≤ N) : IncomingEnergyBounds h eps z u v n (size n) := by
    induction n with
    | zero => exact zero_incoming_link h eps z u v hh.le he (hsize 0).le u₀ u₁ v₀ v₁
    | succ n ih =>
      have hK := hRcap n (Nat.le_of_succ_le hn)
      have hKs : 15 * size n ≤ 1 := by
        linarith only [hK, hRsmall, hε₂]
      have ht := point_reference_step_admissible h eps a z mu carrier hh hh₁ he he₁
        (ref 0).1 (ref 0).2 (ref 1).1 (ref 1).2 n (hsize n) (hηsize n) hKs href
        (ih (Nat.le_of_succ_le hn)) (huf (n + 1)) (hvf (n + 1)) (huf (n + 2)) (hvf (n + 2))
      have heq : size (n + 1) = (10 * (witnessStepRate eps + 1)) * size n := by
        dsimp only [size, G]
        rw [pow_succ]
        ring
      rw [heq]
      exact ht
  have hpoint (j : ℕ) (hj : j ≤ N + 1) (i : CubicSite) : ‖v j i‖ ≤ 15 * R := by
    cases j with
    | zero => rw [v₀, Pi.zero_apply, norm_zero]; positivity
    | succ n =>
      have hn : n ≤ N := Nat.le_of_succ_le_succ hj
      exact ((hstate n hn).regulatorSixth.site_le (by decide) i).trans (by
        linarith only [hRcap n hn])
  have hweak (j : ℕ) (hj : j ≤ N + 1) (i : CubicSite) : ‖(live j).2 i - 19‖ ≤ eps ^ 2 / 608 := by
    have h : ‖(ref j).2 i - 19‖ ≤ R := ((href.tail j).site_le (by decide) i).trans hηR
    have heq : (live j).2 i - 19 = v j i + ((ref j).2 i - 19) := by dsimp only [v]; ring
    rw [heq]
    calc
      _ ≤ ‖v j i‖ + ‖(ref j).2 i - 19‖ := norm_add_le _ _
      _ ≤ 15 * R + R := add_le_add (hpoint j hj i) h
      _ = 16 * R := by ring
      _ ≤ 16 * (eps ^ 2 / 30000) := mul_le_mul_of_nonneg_left hRsmall (by norm_num)
      _ = eps ^ 2 / 1875 := by ring
      _ ≤ eps ^ 2 / 608 := div_le_div_of_nonneg_left (sq_nonneg eps) (by norm_num) (by norm_num)
  have hp : (ref 0).1 0 ≠ 0 := by
    change pointCarrier a z 0 0 ≠ 0
    simpa [pointCarrier] using ha.ne'
  have hRef : UniformPointReference h a z R :=
    ⟨fun n => (href.matter n).mono hηR, fun n => (href.tail n).mono hηR,
      fun n d => (href.matterBonds n d).mono hηR, fun n d => (href.tailBonds n d).mono hηR,
      fun n => (href.area n).mono hηR, fun n => (href.matterDefect n).mono hηR,
      fun n => (href.tailDefect n).mono hηR⟩
  exact ⟨a, ha, hRef, hp, fun n hn => incoming_budget_mono hh.le he (hsize n).le (hRcap n hn)
    (hstate n hn), hweak⟩

end
end C19SchrodingerPoisson
