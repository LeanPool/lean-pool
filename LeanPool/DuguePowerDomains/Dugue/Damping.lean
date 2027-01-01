/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import LeanPool.DuguePowerDomains.Dugue.Fourier
public import LeanPool.DuguePowerDomains.Dugue.Block
public import LeanPool.DuguePowerDomains.Dugue.Packing
public import LeanPool.DuguePowerDomains.Dugue.Cauchy

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

/-!
# Geometric damping and multiplicative Fourier evaluation
-/

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

open MvPowerSeries Set Filter Topology

namespace Dugue

variable {σ : Type} {d : ℕ}

/-- Coefficients of the series after scaling every variable by the same factor. -/
def damped (ρ : ℝ) (A : MvPowerSeries σ ℝ) (n : σ →₀ ℕ) :=
  coeff n A * ρ ^ n.sum (fun _ k ↦ k)

@[simp] theorem damped_at_zero (ρ : ℝ) (A : MvPowerSeries σ ℝ) :
    damped ρ A 0 = coeff 0 A := by simp [damped]

theorem damped_summable {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) {A : MvPowerSeries σ ℝ}
    (ha : Summable (fun n ↦ coeff n A)) : Summable (damped ρ A) := by
  refine Summable.of_norm_bounded ha.abs fun n ↦ ?_
  rw [damped, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hρ.1 _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hρ.1 hρ.2)

theorem damped_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) {A : MvPowerSeries σ ℝ} (ha : CoeffNonneg A)
    (n : σ →₀ ℕ) : 0 ≤ damped ρ A n := mul_nonneg (ha n) (pow_nonneg hρ _)

/-- Regroup the absolutely convergent product sum by total multi-index. -/
theorem latticeFourier_damped_mul (ω : σ → ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1)
    {A B : MvPowerSeries σ ℝ} (ha : Summable (fun n ↦ coeff n A))
    (hb : Summable (fun n ↦ coeff n B)) (u : ℝ) :
    latticeFourier ω (damped ρ (A * B)) u =
    latticeFourier ω (damped ρ A) u * latticeFourier ω (damped ρ B) u := by
  have hs := summable_atomicFourier_terms (frequency ω) _ (damped_summable hρ ha) u
  have ht := summable_atomicFourier_terms (frequency ω) _ (damped_summable hρ hb) u
  unfold latticeFourier atomicFourier
  have hmul := summable_mul_of_summable_norm hs.norm ht.norm
  have hprod := hs.tsum_mul_tsum_eq_tsum_sum_antidiagonal ht hmul
  refine Eq.trans ?_ hprod.symm
  refine tsum_congr fun n ↦ ?_
  simp only [damped, coeff_mul, Finset.sum_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hd : n.sum (fun _ k ↦ k) = p.1.sum (fun _ k ↦ k) + p.2.sum (fun _ k ↦ k) := by
    rw [← Finset.mem_antidiagonal.mp hp]
    exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hw : frequency ω n = frequency ω p.1 + frequency ω p.2 := by
    rw [← Finset.mem_antidiagonal.mp hp, frequency_add]
  simp only [hd, hw, pow_add, Complex.ofReal_mul, Complex.ofReal_add, mul_add, add_mul,
    Complex.exp_add]
  simp only [mul_assoc, mul_left_comm, mul_comm]

theorem latticeFourier_zero (ω : σ → ℝ) (a : (σ →₀ ℕ) → ℝ) :
    latticeFourier ω a 0 = ((∑' n, a n : ℝ) : ℂ) := by
  simp [latticeFourier, atomicFourier, Complex.ofReal_tsum]

@[simp] theorem latticeFourier_damped_one (ω : σ → ℝ) (ρ u : ℝ) :
    latticeFourier ω (damped ρ 1) u = 1 := by
  unfold latticeFourier atomicFourier
  rw [tsum_eq_single 0]
  · simp [coeff_one]
  · intro n hn
    simp [damped, coeff_one, hn]

namespace Block

variable (F : Block d σ) (ω : σ → ℝ) {ρ : ℝ}

theorem summable_damped (hρ : ρ ∈ Icc (0 : ℝ) 1) (q : Fin d → ℝ) :
    Summable (damped ρ (F.a q)) := damped_summable hρ (F.mass q).summable

theorem fourier_add (hρ : ρ ∈ Icc (0 : ℝ) 1) (q t : Fin d → ℝ) (u : ℝ) :
    latticeFourier ω (damped ρ (F.a (q + t))) u =
      latticeFourier ω (damped ρ (F.a q)) u * latticeFourier ω (damped ρ (F.a t)) u := by
  rw [F.add, latticeFourier_damped_mul ω hρ (F.mass q).summable (F.mass t).summable]

theorem fourier_ne_zero (hρ : ρ ∈ Icc (0 : ℝ) 1) (q : Fin d → ℝ) (u : ℝ) :
    latticeFourier ω (damped ρ (F.a q)) u ≠ 0 := by
  have h := F.fourier_add ω hρ q (-q) u
  rw [add_neg_cancel, F.zero, latticeFourier_damped_one] at h
  exact left_ne_zero_of_mul_eq_one h.symm

theorem damped_mass_add (hρ : ρ ∈ Icc (0 : ℝ) 1) (q t : Fin d → ℝ) :
    (∑' n, damped ρ (F.a (q + t)) n) =
      (∑' n, damped ρ (F.a q) n) * (∑' n, damped ρ (F.a t) n) := by
  apply Complex.ofReal_inj.mp
  simpa only [latticeFourier_zero, Complex.ofReal_mul] using
    F.fourier_add (fun _ ↦ 0) hρ q t 0

theorem damped_mass_pos (hρ : ρ ∈ Icc (0 : ℝ) 1) (q : Fin d → ℝ) :
    0 < ∑' n, damped ρ (F.a q) n := by
  have hn : (∑' n, damped ρ (F.a q) n) ≠ 0 := by
    simpa only [latticeFourier_zero, Complex.ofReal_ne_zero] using
      F.fourier_ne_zero (fun _ ↦ 0) hρ q 0
  have hq := F.damped_mass_add hρ ((2 : ℝ)⁻¹ • q) ((2 : ℝ)⁻¹ • q)
  rw [← add_smul, show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul] at hq
  exact lt_of_le_of_ne (hq.symm ▸ mul_self_nonneg _) hn.symm


private theorem entire_major (K : Set (Fin d → ℝ)) (hK : IsCompact K) :
    ∃ g : (σ →₀ ℕ) → ℝ, Summable g ∧ (∀ n, 0 ≤ g n) ∧
      ∀ t ∈ K, ∀ n, |coeff n (F.a t)| ≤ g n := by
  obtain ⟨G, hG, hE, h⟩ := F.major K hK
  refine ⟨fun n ↦ coeff n G, ?_, hG, h⟩
  simpa [abs_of_nonneg (hG _)] using hE 1 zero_le_one

theorem continuous_fourier_q (hρ : ρ ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    Continuous (fun q ↦ latticeFourier ω (damped ρ (F.a q)) u) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  let K := Metric.closedBall q 1
  obtain ⟨g, hg, _, h⟩ := F.entire_major K (isCompact_closedBall _ _)
  have hc : ContinuousOn (fun t ↦ latticeFourier ω (damped ρ (F.a t)) u) K := by
    unfold latticeFourier atomicFourier
    refine continuousOn_tsum ?_ hg ?_
    · intro n
      exact ((Complex.continuous_ofReal.comp ((F.cont n).mul continuous_const)).mul
        continuous_const).continuousOn
    intro n t ht
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, damped, abs_mul, abs_of_nonneg (pow_nonneg hρ.1 _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hρ.1 hρ.2)).trans (h t ht n)
  exact hc.continuousAt (Metric.closedBall_mem_nhds _ one_pos)

theorem continuous_fourier_u (hρ : ρ ∈ Icc (0 : ℝ) 1) (q : Fin d → ℝ) :
    Continuous (latticeFourier ω (damped ρ (F.a q))) := by
  unfold latticeFourier atomicFourier
  refine continuous_tsum (fun n ↦ ?_) (F.summable_damped hρ q).norm ?_
  · fun_prop
  intro n u
  rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]

/-- Normalized damped coefficient or phase logarithm. -/
def normalized (ρ : ℝ) (q : Fin d → ℝ) (n : σ →₀ ℕ) : ℝ :=
  damped ρ (F.a q) n / (∑' m, damped ρ (F.a q) m)

/-- Normalized damped coefficient or phase logarithm. -/
def phaseLog (ρ : ℝ) (q : Fin d → ℝ) (u : ℝ) : ℝ :=
  Real.log (‖latticeFourier ω (damped ρ (F.a q)) u‖ ^ 2) -
    Real.log (‖latticeFourier ω (damped ρ (F.a q)) 0‖ ^ 2)

theorem phaseLog_zero (ρ : ℝ) (q : Fin d → ℝ) : F.phaseLog ω ρ q 0 = 0 := sub_self _

theorem phaseLog_add (hρ : ρ ∈ Icc (0 : ℝ) 1) (u : ℝ) (q t : Fin d → ℝ) :
    F.phaseLog ω ρ (q + t) u = F.phaseLog ω ρ q u + F.phaseLog ω ρ t u := by
  have h (s : Fin d → ℝ) (v : ℝ) :
      ‖latticeFourier ω (damped ρ (F.a s)) v‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (F.fourier_ne_zero ω hρ s v))
  simp only [phaseLog, F.fourier_add ω hρ, norm_mul, mul_pow, Real.log_mul (h _ _) (h _ _)]
  abel

theorem continuous_phaseLog_q (hρ : ρ ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    Continuous (fun q ↦ F.phaseLog ω ρ q u) := by
  have h (v : ℝ) := ((F.continuous_fourier_q ω hρ v).norm.pow 2).log
    (fun q ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (F.fourier_ne_zero ω hρ q v)))
  exact (h u).sub (h 0)

theorem continuous_phaseLog_u (hρ : ρ ∈ Icc (0 : ℝ) 1) (q : Fin d → ℝ) :
    Continuous (F.phaseLog ω ρ q) :=
  (((F.continuous_fourier_u ω hρ q).norm.pow 2).log
    (fun u ↦
      pow_ne_zero _ (norm_ne_zero_iff.mpr (F.fourier_ne_zero ω hρ q u)))).sub continuous_const


theorem normalized_summable (hρ : ρ ∈ Icc (0 : ℝ) 1) (q : Fin d → ℝ) :
    Summable (F.normalized ρ q) := (F.summable_damped hρ q).div_const _

theorem normalized_mass (hρ : ρ ∈ Icc (0 : ℝ) 1) (q : Fin d → ℝ) :
    (∑' n, F.normalized ρ q n) = 1 := by
  unfold normalized
  rw [tsum_div_const, div_self (F.damped_mass_pos hρ q).ne']

theorem normalized_fourier (ρ : ℝ) (q : Fin d → ℝ) (u : ℝ) :
    latticeFourier ω (F.normalized ρ q) u =
    latticeFourier ω (damped ρ (F.a q)) u / latticeFourier ω (damped ρ (F.a q)) 0 := by
  rw [latticeFourier_zero]
  unfold latticeFourier atomicFourier normalized
  rw [← tsum_div_const]
  exact tsum_congr fun n ↦ by rw [Complex.ofReal_div, div_mul_eq_mul_div]

theorem exp_phaseLog (hρ : ρ ∈ Icc (0 : ℝ) 1) (q : Fin d → ℝ) (u : ℝ) :
    Real.exp (F.phaseLog ω ρ q u) = ‖latticeFourier ω (F.normalized ρ q) u‖ ^ 2 := by
  have hp (v : ℝ) : 0 < ‖latticeFourier ω (damped ρ (F.a q)) v‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (F.fourier_ne_zero ω hρ q v)) _
  rw [phaseLog, Real.exp_sub, Real.exp_log (hp _), Real.exp_log (hp _),
    F.normalized_fourier, norm_div, div_pow]

theorem normalized_good (hρ : ρ ∈ Icc (0 : ℝ) 1) {q : Fin d → ℝ} (hq : q ∈ F.pass) :
    IsCharacteristic (fun u ↦ ((‖latticeFourier ω (F.normalized ρ q) u‖ ^ 2 : ℝ) : ℂ)) :=
  latticeFourier_sq_characteristic _ _ (F.normalized_summable hρ q)
    (fun n ↦ div_nonneg (damped_nonneg hρ.1 hq n) (F.damped_mass_pos hρ q).le)
    (F.normalized_mass hρ q)


/-- The leading term of a damped correlation is isolated by factoring out
the power of the damping radius corresponding to the shift. -/
def correlation (b : σ →₀ ℕ) (ρ : ℝ) (q : Fin d → ℝ) : ℝ :=
  ∑' n, coeff (b + n) (F.a q) * coeff n (F.a q) * (ρ ^ 2) ^ n.sum (fun _ k ↦ k)

private theorem weight_ne_zero {n : σ →₀ ℕ} (hn : n ≠ 0) : n.sum (fun _ k ↦ k) ≠ 0 := by
  apply Nat.ne_of_gt
  exact Finset.sum_pos (fun _ hi ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    (Finsupp.support_nonempty_iff.mpr hn)

theorem correlation_zero (b : σ →₀ ℕ) (q : Fin d → ℝ) :
    F.correlation b 0 q = coeff b (F.a q) * coeff 0 (F.a q) := by
  unfold correlation
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow (weight_ne_zero hn)]

theorem correlation_continuousAt (b : σ →₀ ℕ) (q : Fin d → ℝ) :
    ContinuousAt (fun z : ℝ × (Fin d → ℝ) ↦ F.correlation b z.1 z.2) (0, q) := by
  let K := Metric.closedBall q 1
  let E := Icc (-1 : ℝ) 1 ×ˢ K
  obtain ⟨g, hg, hp, h⟩ := F.entire_major K (isCompact_closedBall _ _)
  have hm : Summable (fun n ↦ g (b+n) * g n) := by
    have hj : Function.Injective (fun n : σ →₀ ℕ ↦ (b+n, n)) := fun _ _ he ↦ congrArg Prod.snd he
    have hall := hg.mul_of_nonneg hg (fun n ↦ hp n) (fun n ↦ hp n)
    have hsub := hall.comp_injective hj
    exact hsub
  have hc : ContinuousOn (fun z : ℝ × (Fin d → ℝ) ↦ F.correlation b z.1 z.2) E := by
    unfold correlation
    refine continuousOn_tsum ?_ hm ?_
    · intro n
      exact (((F.cont (b+n)).comp continuous_snd).mul ((F.cont n).comp continuous_snd) |>.mul
        ((continuous_fst.pow 2).pow _)).continuousOn
    rintro n ⟨r, t⟩ ⟨hr, ht⟩
    have hr' : r ^ 2 ≤ 1 := by
      change -1 ≤ r ∧ r ≤ 1 at hr
      nlinarith [hr.1, hr.2]
    have hrp : 0 ≤ (r ^ 2) ^ n.sum (fun _ k ↦ k) := pow_nonneg (sq_nonneg r) _
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrp]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (pow_le_one₀ (sq_nonneg r) hr')).trans
      (mul_le_mul (h t ht _) (h t ht _) (abs_nonneg _) (hp _))
  exact hc.continuousAt (prod_mem_nhds (Icc_mem_nhds (by norm_num) one_pos)
    (Metric.closedBall_mem_nhds _ one_pos))

theorem eventual_negative {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hd : Disjoint K F.pass) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ K, ∃ b, F.correlation b r q < 0 := by
  apply hK.eventually_forall_of_forall_eventually
  intro q hq
  have hn : ¬ ∀ n, 0 ≤ coeff n (F.a q) := fun hh ↦ disjoint_left.mp hd hq hh
  push Not at hn
  obtain ⟨b, hb⟩ := hn
  have h : F.correlation b 0 q < 0 := by
    rw [F.correlation_zero]
    exact mul_neg_of_neg_of_pos hb (F.pos q)
  filter_upwards [(F.correlation_continuousAt b q).eventually (gt_mem_nhds h)] with z hz
  exact ⟨b, hz⟩

theorem normalized_correlation (q : Fin d → ℝ) (b : σ →₀ ℕ) (r : ℝ) :
    (∑' n, F.normalized r q (b+n) * F.normalized r q n) =
      (r ^ b.sum (fun _ k ↦ k) * F.correlation b r q) /
        (∑' m, damped r (F.a q) m) ^ 2 := by
  unfold normalized correlation
  rw [← tsum_mul_left, ← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  have hd : (b + n).sum (fun _ k ↦ k) = b.sum (fun _ k ↦ k) + n.sum (fun _ k ↦ k) :=
    Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  rw [div_mul_div_comm, ← sq]
  simp only [damped, hd, pow_add, sq, mul_pow]
  simp only [mul_assoc, mul_comm, mul_left_comm]

theorem normalized_bad (hω : Function.Injective (frequency ω)) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    {q : Fin d → ℝ} (hbad : ∃ b, F.correlation b ρ q < 0) :
    ¬ IsCharacteristic (fun u ↦ ((‖latticeFourier ω (F.normalized ρ q) u‖ ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨b, hb⟩ := hbad
  have hρ' : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2⟩
  apply latticeFourier_sq_not_characteristic ω _ hω (F.normalized_summable hρ' q)
  refine ⟨b, ?_⟩
  rw [F.normalized_correlation]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos hρ.1 _) hb)
    (pow_pos (F.damped_mass_pos hρ' q) _)


private theorem fourier_dist (hρ : ρ ∈ Icc (0 : ℝ) 1) (q : Fin d → ℝ) (u : ℝ) :
    dist (latticeFourier ω (damped ρ (F.a q)) u) ((coeff 0 (F.a q) : ℝ) : ℂ) ≤
      ρ * ∑' n, |coeff n (F.a q)| := by
  have hs := summable_atomicFourier_terms (frequency ω) _ (F.summable_damped hρ q) u
  have ht := hasSum_ite_eq (0 : σ →₀ ℕ) ((coeff 0 (F.a q) : ℝ) : ℂ)
  let y := fun n ↦ (damped ρ (F.a q) n : ℂ) *
    Complex.exp ((u : ℂ) * frequency ω n * Complex.I) -
    (if n = 0 then ((coeff 0 (F.a q) : ℝ) : ℂ) else 0)
  have hy : HasSum y (latticeFourier ω (damped ρ (F.a q)) u - ((coeff 0 (F.a q) : ℝ) : ℂ)) :=
    hs.hasSum.sub ht
  rw [dist_eq_norm, ← hy.tsum_eq, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hy.summable.norm).trans
    (hy.summable.norm.tsum_le_tsum ?_ ((F.mass q).summable.abs.mul_left ρ))
  intro n
  by_cases hn : n = 0
  · simp [y, hn, mul_nonneg hρ.1 (abs_nonneg _)]
  simp only [y, ite_eq_right hn, sub_zero]
  rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, damped, abs_mul, abs_of_nonneg (pow_nonneg hρ.1 _), mul_comm ρ]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hρ.1 hρ.2 (weight_ne_zero hn)) (abs_nonneg _)

theorem phaseLog_small (q : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u, ‖F.phaseLog ω r q u‖ ≤ ε := by
  let z : ℂ := (coeff 0 (F.a q) : ℝ)
  let g (w : ℂ) := Real.log (‖w‖ ^ 2)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (F.pos q).ne'
  have hc : ContinuousAt g z :=
    (continuousAt_id.norm.pow 2).log (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos hε)
  have ht : Tendsto (fun r : ℝ ↦ r * ∑' n, |coeff n (F.a q)|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hi : Tendsto (fun r : ℝ ↦ r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.mul_const (∑' n, |coeff n (F.a q)|)
  filter_upwards [ht.eventually (gt_mem_nhds hδ), Ioc_mem_nhdsGT one_pos] with r hr hr'
  have h (v : ℝ) : dist (g (latticeFourier ω (damped r (F.a q)) v)) (g z) < ε/2 :=
    hnear ((F.fourier_dist ω ⟨hr'.1.le, hr'.2⟩ q v).trans_lt hr)
  intro u
  unfold phaseLog
  rw [← dist_eq_norm]
  exact (dist_triangle_right _ _ (g z)).trans ((add_le_add (h u).le (h 0).le).trans_eq
    (add_halves ε))


theorem small_block [Finite σ] {K : Set (Fin d → ℝ)} (hk : IsCompact K)
    (hd : Disjoint K F.pass) : Packing.SmallBlock F.pass K := by
  intro ε hε
  obtain ⟨ω, hω⟩ := exists_injective_frequency σ
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : Fin d,
      ∀ u, ‖F.phaseLog ω r (Pi.single i 1) u‖ ≤ ε/2 :=
    eventually_all.mpr fun i ↦ F.phaseLog_small ω _ (half_pos hε)
  have hbad := (F.eventual_negative hk hd).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 1 := Ioc_mem_nhdsGT one_pos
  obtain ⟨r, hsmall', hneg, hr'⟩ := (hsmall.and (hbad.and hr)).exists
  have hρ : r ∈ Icc (0 : ℝ) 1 := ⟨hr'.1.le, hr'.2⟩
  let L : Packing.Logs d := fun i ↦ BoundedContinuousFunction.mkOfBound
    ⟨F.phaseLog ω r (Pi.single i 1), F.continuous_phaseLog_u ω hρ _⟩ ε
    (fun u v ↦ by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans ((add_le_add (hsmall' i u) (hsmall' i v)).trans_eq
        (add_halves ε)))
  have hj (q : Fin d → ℝ) :
      Packing.joint L q = fun u ↦ ((‖latticeFourier ω (F.normalized r q) u‖ ^ 2 : ℝ) : ℂ) := by
    funext u
    rw [← F.exp_phaseLog ω hρ]
    exact exp_sum_basis (fun t ↦ F.phaseLog ω r t u) (F.phaseLog_add ω hρ u)
      (F.continuous_phaseLog_q ω hρ u) q
  refine ⟨L, ⟨fun i ↦ F.phaseLog_zero ω r _, ?_⟩, ?_, ?_⟩
  · intro q hq
    rw [hj]
    exact F.normalized_good ω hρ hq
  · apply lt_of_le_of_lt _ (half_lt_self hε)
    exact (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun i ↦
      (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr (hsmall' i)
  · intro q hq
    rw [hj]
    exact F.normalized_bad ω hω hr' (hneg q hq)

end Block

/-- Every compact part of the complement of a finite block's pass set can be
excluded by arbitrarily small bounded real logarithms. -/
theorem small_block_of_finite {U K : Set (Fin d → ℝ)} (hU : FinitePass U)
    (hk : IsCompact K) (hd : Disjoint K U) : Packing.SmallBlock U K := by
  obtain ⟨σ, hσ, F, rfl⟩ := hU
  exact F.small_block hk hd

end Dugue

