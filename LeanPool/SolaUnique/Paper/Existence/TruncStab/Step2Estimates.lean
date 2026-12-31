/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.TruncStab.Step1
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation
public import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Continuity
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.NullPreimage
public import LeanPool.SolaUnique.Paper.Existence.TruncStab.CompactLoads
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ProductTests
import all LeanPool.SolaUnique.Paper.Existence.TruncStab.Step1
import LeanPool.SolaUnique.Library.DMOP.DiffuseData.Split
public import LeanPool.SolaUnique.Library.Sobolev.Product.Multiplier
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec

/-!
# Small Sobolev factors in the compact-value identity

`lem:trunc-stab#step2`, also used in Step 3.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PLaplace.Paper.lem_trunc_stab

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
  {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]

local notation "X" => (Fin n → ℝ)
local notation "E₂" => (EuclideanSpace ℝ (Fin n))
local notation "mΩ" => volume.restrict (Ω : Set X)
local notation "MΩ" => (Subtype (· ∈ Problem.neumann.carrier Ω))
local notation "VΩ" => (Subtype (· ∈ Problem.neumann.testSubmodule Ω p))

private theorem trunc_jet {v : X → ℝ} {D : X → X} (hv : MemSobolev Ω 1 le_rfl v D)
    {k : ℝ} (hk : 0 < k) {w : SobolevSpace Ω p}
    (hw : w.value =ᵐ[mΩ] fun x => trunc k hk (v x)) :
    ∀ᵐ x ∂mΩ, w.grad x = WithLp.toLp 2 (if |v x| < k then D x else 0) := by
  have ht := trunc_locJet le_rfl k hk (jet_one hv)
  have hc := memSobolev_of_sobolevSpace w
  have hj : MemSobolevLoc Ω p Fact.out (fun x => trunc k hk (v x))
      (fun x => WithLp.ofLp (w.grad x)) :=
    ⟨fun _ _ hV => (hc.1.ae_eq hw).mono_measure (Measure.restrict_mono
        (subset_closure.trans hV) le_rfl),
      fun _ _ hV => hc.2.1.mono_measure (Measure.restrict_mono
        (subset_closure.trans hV) le_rfl), hasWeakGradient_congr_ae hc.2.2 hw .rfl⟩
  filter_upwards [weakGradient_ae_eq_of_memLpLoc hj ht] with x hx
  exact congrArg (WithLp.toLp 2) hx

private theorem level_zero {v : X → ℝ} {D : X → X} (hv : MemSobolev Ω 1 le_rfl v D)
    (k : ℝ) : ∀ᵐ x ∂mΩ, |v x| = k → D x = 0 := by
  have hz : volume ({k, -k} : Set ℝ) = 0 :=
    ((Set.finite_singleton (-k)).insert k).countable.measure_zero volume
  filter_upwards [grad_zero_on_null_preimage le_rfl (jet_one hv) hz] with x hx he
  apply hx
  rcases le_total 0 (v x) with h | h
  · exact Or.inl ((abs_of_nonneg h).symm.trans he)
  · exact Or.inr (neg_eq_iff_eq_neg.mp ((abs_of_nonpos h).symm.trans he))

private theorem strip_to_trunc {v : X → ℝ} {D : X → X} (hv : MemSobolev Ω 1 le_rfl v D)
    {k : ℝ} (hk : 0 < k) {w : SobolevSpace Ω p}
    (hw : w.value =ᵐ[mΩ] fun x => trunc k hk (v x)) {B : ℝ}
    (hb : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let Y := {y | 0 < σ * v y ∧ σ * v y < 0 + k}.indicator (fun y => len (D y) ^ p)
      Integrable Y mΩ ∧ (∫ x, Y x ∂mΩ) ≤ B * (1 + k)) :
    ‖w.grad‖ ^ p ≤ 2 * B * (1 + k) := by
  obtain ⟨hi, h1⟩ := hb 1 (Or.inl rfl)
  obtain ⟨hj, h2⟩ := hb (-1) (Or.inr rfl)
  rw [two_mul, add_mul, ← integral_Lp_norm_rpow]
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  rw [← integral_add hi hj]
  refine integral_congr_ae ?_
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  filter_upwards [trunc_jet hv hk hw, level_zero hv 0] with x hx hz
  rw [hx, norm_toLp_eq_len]
  simp only [Set.indicator, Set.mem_ofPred_eq, one_mul, neg_one_mul, zero_add]
  rcases lt_trichotomy (v x) 0 with h | h | h
  · rw [abs_of_neg h, ite_eq_right (by simp [h.not_gt] : ¬ (0 < v x ∧ v x < k)), zero_add]
    simp only [neg_pos.mpr h, true_and]
    split <;> simp [len_zero, Real.zero_rpow hp0.ne']
  · have hh := hz (by rw [h, abs_zero])
    simp [h, hh, len_zero, Real.zero_rpow hp0.ne']
  · rw [abs_of_pos h, ite_eq_right (by simp [h.not_gt] : ¬ (0 < -v x ∧ -v x < k)), add_zero]
    simp only [h, true_and]
    split <;> simp [len_zero, Real.zero_rpow hp0.ne']


private theorem same_split (hp : 1 < p) {μ d d' : SignedMeasure MΩ} {a c a' c' : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    (hd' : IsCapacitaryDecomposition p .neumann Ω hΩb μ d' a' c') :
    d = d' ∧ a = a' ∧ c = c' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  obtain ⟨g1, g2, g3, g4, g5⟩ := hd'
  refine DMOP.DD1_unique_split (fun S : Set MΩ => IsPolar p (Subtype.val '' S))
    ?_ (fun _ _ h => isPolar_mono (Set.image_mono h)) h1 h2 h3 h4 h5 g1 g2 g3 g4 g5
  intro S T hS hT
  rw [Set.image_union]
  exact isPolar_union hp hS hT

private theorem continuous_precomp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ι : E →L[ℝ] F) :
    Continuous (fun A : F →L[ℝ] ℝ => A.comp ι) :=
  ((ContinuousLinearMap.compL ℝ E F ℝ).flip ι).continuous

private theorem load_limit (hΩb : Bornology.IsBounded (Ω : Set X))
    (hΩc : IsConnected (Ω : Set X)) (hΩL : IsLipschitzDomain (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) {K : Set (VΩ →L[ℝ] ℝ)} (hK : IsCompact K)
    {L : ℕ → VΩ →L[ℝ] ℝ} (hL : ∀ i, L i ∈ K) {z : ℕ → SobolevSpace Ω p}
    (hz : ∃ M : ℝ, ∀ i, ‖z i‖ ≤ M)
    (hz0 : Tendsto (fun i => ‖(z i).value‖) atTop (𝓝 0)) :
    Tendsto (fun i => L i ⟨z i, Submodule.mem_top⟩) atTop (𝓝 0) := by
  let ι : SobolevSpace Ω p →L[ℝ] VΩ :=
    (ContinuousLinearMap.id ℝ (SobolevSpace Ω p)).codRestrict
      (Problem.neumann.testSubmodule Ω p) (fun _ => Submodule.mem_top)
  let F : (VΩ →L[ℝ] ℝ) → StrongDual ℝ (SobolevSpace Ω p) := fun A => A.comp ι
  let ambient : NormedSpace ℝ (SobolevSpace Ω p) := inferInstance
  let test : NormedSpace ℝ VΩ := Submodule.normedSpace (Problem.neumann.testSubmodule Ω p)
  have hc : Continuous F := @continuous_precomp (SobolevSpace Ω p) VΩ _ ambient _ test ι
  exact compact_loads Ω hΩb hΩc hΩL p hp hpn _ (hK.image hc) z hz hz0 (F ∘ L)
    (fun i => Set.mem_image_of_mem _ (hL i))

private theorem product_bound {f : ℝ → ℝ} {M : NNReal} {C : ℝ} (hl : LipschitzWith M f)
    (hf : ∀ t, |f t| ≤ C) (T w z : SobolevSpace Ω p) (hw : ∀ᵐ x ∂mΩ, |w.value x| ≤ 1)
    (hz : z.value =ᵐ[mΩ] fun x => f (T.value x) * w.value x)
    (hg : (fun x => WithLp.ofLp (z.grad x)) =ᵐ[mΩ] fun x =>
      f (T.value x) • WithLp.ofLp (w.grad x) +
        w.value x • (deriv f (T.value x) • WithLp.ofLp (T.grad x))) :
    ‖z.value‖ ≤ C * ‖w.value‖ ∧ ‖z.grad‖ ≤ C * ‖w.grad‖ + M * ‖T.grad‖ := by
  have hC := (abs_nonneg _).trans (hf 0)
  constructor
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hz] with x hx
    rw [hx, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)
  have he : ∀ᵐ x ∂mΩ, ‖z.grad x‖ ≤ ‖C * ‖w.grad x‖ + M * ‖T.grad x‖‖ := by
    filter_upwards [hg, hw] with x hx hy
    rw [Real.norm_of_nonneg (by positivity)]
    change ‖WithLp.toLp 2 (WithLp.ofLp (z.grad x))‖ ≤ _
    rw [hx, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul, WithLp.toLp_smul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)
    · rw [norm_smul, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (by positivity) hy).trans
        (mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hl) (norm_nonneg _))
  have hb := (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) he).trans
    (eLpNorm_add_le (f := fun x => C * ‖w.grad x‖) (g := fun x => M * ‖T.grad x‖)
      (ENNReal.one_le_ofReal.2 (show 1 ≤ p from Fact.out)))
  have H (a : ℝ) (W : SobolevSpace Ω p) :
      eLpNorm (fun x => a * ‖W.grad x‖) (ENNReal.ofReal p) mΩ =
        ‖a‖ₑ * eLpNorm W.grad (ENNReal.ofReal p) mΩ := by
    rw [← eLpNorm_norm _ (Lp.aestronglyMeasurable W.grad)]
    exact eLpNorm_const_smul a (fun x => ‖W.grad x‖) _ _
  rw [H, H] at hb
  have := Lp.eLpNorm_ne_top w.grad
  have := Lp.eLpNorm_ne_top T.grad
  rw [Lp.norm_def]
  refine (ENNReal.toReal_mono (by finiteness) hb).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ← Lp.norm_def, ← Lp.norm_def, toReal_eNorm, toReal_eNorm,
    Real.norm_of_nonneg hC, Real.norm_of_nonneg (by positivity)]


private theorem bounded_rep (hΩc : IsConnected (Ω : Set X)) (hp : 2 < p) (hpn : p < n)
    {d : SignedMeasure MΩ}
    (hd : ∀ E : Set MΩ, MeasurableSet E → IsPolar p (Subtype.val '' E) → d.totalVariation E = 0)
    {w : SobolevSpace Ω p} {a : X → ℝ} (ha : IsQuasiRepOn p .neumann Ω hΩb hΩL w a)
    (hw : ∀ᵐ x ∂mΩ, |w.value x| ≤ 1) :
    ∀ᵐ x : MΩ ∂d.totalVariation, |a x| ≤ 1 := by
  have hw' : ∀ᵐ x ∂mΩ, ‖w.value x‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hw
  have htop := memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 hw'
  have hg := (lem_qc p hp hpn).2.2.2.2.2.1 Ω hΩb hΩc hΩL w w a a ha ha
  have hle : eLpNorm w.value ⊤ mΩ ≤ 1 := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    simpa using eLpNormEssSup_le_of_ae_bound hw'
  filter_upwards [ae_diffuse hd (hg.2.2.2.1 htop)] with x hx
  exact hx.trans ((ENNReal.toReal_mono ENNReal.one_ne_top hle).trans (by simp))

private theorem small_diffuse (hΩb : Bornology.IsBounded (Ω : Set X))
    (hΩc : IsConnected (Ω : Set X)) (hΩL : IsLipschitzDomain (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) {d : SignedMeasure MΩ}
    (hd : ∀ E : Set MΩ, MeasurableSet E → IsPolar p (Subtype.val '' E) → d.totalVariation E = 0)
    {w : ℕ → SobolevSpace Ω p} (hw : Tendsto w atTop (𝓝 0))
    (hb : ∀ i, ∀ᵐ x ∂mΩ, |(w i).value x| ≤ 1) {a : ℕ → X → ℝ}
    (ha : ∀ i, IsQuasiRepOn p .neumann Ω hΩb hΩL (w i) (a i))
    {f : ℕ → MΩ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i x, |f i x| ≤ C * |a i x|)
    (hi : ∀ i, d.Integrable (f i)) :
    Tendsto (fun i => ∫ᵛ x, f i x ∂<•d) atTop (𝓝 0) := by
  have hq := lem_qc p hp hpn
  obtain ⟨hreps, hcont⟩ := hq.2.1 Ω hΩb hΩc hΩL
  obtain ⟨z, hz, -⟩ := hreps 0
  have hz0 : ∀ᵐ (x : MΩ) ∂d.totalVariation, z x = 0 := by
    refine ae_diffuse hd (hcont 0 (fun _ => 0) continuousOn_const ?_ z hz)
    exact (Lp.coeFn_zero ℝ (ENNReal.ofReal p) mΩ).symm
  refine Filter.tendsto_of_subseq_tendsto fun σ hσ => ?_
  obtain ⟨τ, -, ht⟩ := hq.2.2.2.1 Ω hΩb hΩc hΩL 0 (w ∘ σ) (hw.comp hσ)
  have hl := ae_diffuse hd (ht z (a ∘ σ) hz (fun i => ha (σ i)))
  refine ⟨τ, ?_⟩
  have hlim : Tendsto (fun j => ∫ᵛ x, f (σ (τ j)) x ∂<•d) atTop
      (𝓝 (∫ᵛ _ : MΩ, (0 : ℝ) ∂<•d)) := by
    refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun j => (hi _).aestronglyMeasurable) ?_ ?_ ?_
    · rw [← SignedMeasure.totalVariation_eq_variation]
      exact integrable_const _
    · intro j
      rw [← SignedMeasure.totalVariation_eq_variation]
      filter_upwards [bounded_rep hΩc hp hpn hd (ha (σ (τ j))) (hb _)] with x hx
      rw [Real.norm_eq_abs]
      exact (hf _ _).trans (mul_le_of_le_one_right hC hx)
    · rw [← SignedMeasure.totalVariation_eq_variation]
      filter_upwards [hl, hz0] with x hx hz'
      rw [hz'] at hx
      exact squeeze_zero_norm (fun j => (Real.norm_eq_abs _).le.trans (hf _ x))
        (by simpa using (hx.abs.const_mul C))
  rw [VectorMeasure.integral_zero] at hlim
  exact hlim


private theorem holder_error (hp : 2 < p) (T w : SobolevSpace Ω p)
    {A C : ℝ} (hT : ‖T.grad‖ ^ p ≤ A) (hC : 0 ≤ C)
    (g : X → ℝ) (hg : ∀ᵐ x ∂mΩ, ‖g x‖ ≤ C * (‖T.grad x‖ ^ (p - 1) * ‖w.grad x‖)) :
    ‖∫ x, g x ∂mΩ‖ ≤ C * (A ^ (1 / (p / (p - 1))) * ‖w.grad‖) := by
  have hp0 : 0 < p := by linarith
  have hpq : (p / (p - 1)).HolderConjugate p :=
    (Real.HolderConjugate.conjExponent (show 1 < p by linarith)).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) := hpq.ennrealOfReal
  have hpow : MemLp (fun x => ‖T.grad x‖ ^ (p - 1)) (ENNReal.ofReal (p / (p - 1))) mΩ := by
    have h := (Lp.memLp T.grad).norm_rpow_div (q := ENNReal.ofReal (p - 1))
      (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (by linarith), ← ENNReal.ofReal_div_of_pos (by linarith)] at h
  have hm := (Lp.memLp w.grad).norm
  refine (norm_integral_le_of_norm_le ((hpow.integrable_mul hm).const_mul C) hg).trans ?_
  rw [integral_const_mul]
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg (T.grad x)) (p - 1))
    (Eventually.of_forall fun x => norm_nonneg (w.grad x)) hpow hm
  have he (x : X) : (‖T.grad x‖ ^ (p - 1)) ^ (p / (p - 1)) = ‖T.grad x‖ ^ p := by
    rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ (by linarith : p - 1 ≠ 0)]
  simp only [he, integral_Lp_norm_rpow] at hH
  rw [← Real.rpow_mul (norm_nonneg w.grad), mul_one_div_cancel hp0.ne', Real.rpow_one] at hH
  exact mul_le_mul_of_nonneg_left (hH.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) hT (div_nonneg zero_le_one (div_nonneg hp0.le (by
        linarith))))
    (norm_nonneg _))) hC

private theorem truncate_inside {k : ℝ} (hk : 0 < k) {s : ℝ} (hs : |s| < k) :
    trunc k hk s = s := by
  rw [trunc, min_eq_left (abs_lt.mp hs).2.le, max_eq_right (abs_lt.mp hs).1.le]

private theorem truncate_outside {k : ℝ} (hk : 0 < k) {s : ℝ} (hs : ¬ |s| < k) :
    |trunc k hk s| = k := by
  rw [not_lt, le_abs] at hs
  rcases hs with h | h
  · rw [trunc, min_eq_right h, max_eq_right (by linarith), abs_of_pos hk]
  · rw [trunc, min_eq_left (by linarith), max_eq_left (by linarith), abs_neg, abs_of_pos hk]

private theorem small_test_point {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {v : X → ℝ} {D : X → X} (hv : MemSobolev Ω 1 le_rfl v D)
    {k : ℝ} (hk : 0 < k) {T : SobolevSpace Ω p}
    (hT : T.value =ᵐ[mΩ] fun x => trunc k hk (v x))
    {f : ℝ → ℝ} {C : ℝ} (hf : ∀ t, |f t| ≤ C) (hfk : ∀ t, k ≤ |t| → f t = 0)
    (w z : SobolevSpace Ω p)
    (hg : (fun x => WithLp.ofLp (z.grad x)) =ᵐ[mΩ] fun x =>
      f (T.value x) • WithLp.ofLp (w.grad x) +
        w.value x • (deriv f (T.value x) • WithLp.ofLp (T.grad x))) {J : X → ℝ}
    (hJ : ∀ᵐ x ∂mΩ, J x = if |v x| < k then w.value x * (deriv f (v x) *
      dot (b x (D x)) (D x)) else 0) :
    ∀ᵐ x ∂mΩ, ‖dot (b x (D x)) (WithLp.ofLp (z.grad x)) - J x‖ ≤
      C * Λ * (‖T.grad x‖ ^ (p - 1) * ‖w.grad x‖) := by
  have hC := (abs_nonneg _).trans (hf 0)
  have hΛ := zero_le_one.trans hb.2.2.2.1
  filter_upwards [hb.2.2.2.2, hT, trunc_jet hv hk hT, hg, hJ] with x hx ht hgt hz hj
  rw [hz, ht, hj, dot_add_right, dot_smul, dot_smul, dot_smul]
  by_cases h : |v x| < k
  · rw [truncate_inside hk h, ite_eq_left h, hgt, ite_eq_left h, WithLp.ofLp_toLp,
      add_sub_cancel_right,
      Real.norm_eq_abs, abs_mul, norm_toLp_eq_len, norm_ofLp_eq_len (w.grad x)]
    have hu := (abs_dot_le (b x (D x)) (WithLp.ofLp (w.grad x))).trans
      (mul_le_mul_of_nonneg_right (hx (D x) 0 0).1 (len_nonneg _))
    exact (mul_le_mul (hf _) hu (abs_nonneg _) hC).trans_eq (by ring)
  · rw [hfk _ (truncate_outside hk h).ge, ite_eq_right h, hgt, ite_eq_right h, WithLp.ofLp_toLp]
    simp only [dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_mul, add_zero, sub_zero,
      norm_zero]
    positivity

private theorem r4_witness {hp : 2 < p} {hpn : p < n} {b : X → X → X}
    {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    {L : VΩ →L[ℝ] ℝ} {v : X → ℝ} {D : X → X}
    (hs : IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ L v)
    (hv : MemSobolev Ω 1 le_rfl v D) :
    ∃ ut : X → ℝ, (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (v x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut x))) ∧
    ∀ f : ℝ → ℝ, (∃ K, LipschitzWith K f) → HasCompactSupport f →
      ∀ w : SobolevSpace Ω p, MemLp w.value ⊤ mΩ →
      ∀ z : VΩ, (z : SobolevSpace Ω p).value =ᵐ[mΩ] (fun x => f (v x) * w.value x) →
      ∀ r : X → ℝ, IsQuasiRepOn p .neumann Ω hΩb hΩL w r →
        Integrable (fun x => dot (b x (D x)) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x))) mΩ ∧
        d.Integrable (fun x : MΩ => f (ut x) * r x) ∧
        (∫ x, dot (b x (D x)) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) ∂mΩ) =
          (∫ᵛ x : MΩ, f (ut x) * r x ∂<•d) + L z := by
  obtain ⟨-, G, ut, d', a', c', hd', hG, -, hr, h4, -⟩ := hs
  obtain ⟨rfl, rfl, rfl⟩ := same_split (one_lt_two.trans hp) hd hd'
  have h1 : 1 < sStar n p hp hpn := lt_trans (by linarith) (sStar_spec n p hp hpn).1
  have he := weakGradient_ae_eq_of_memLpLoc (jet_one (hG 1 le_rfl h1)) (jet_one hv)
  refine ⟨ut, hr, ?_⟩
  intro f hL hfc w hw z hz r hq
  obtain ⟨hi, hj, heq⟩ := h4 f hL hfc w hw z hz r hq
  have he' : (fun x => dot (b x (G x)) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x))) =ᵐ[mΩ]
      fun x => dot (b x (D x)) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) :=
    he.mono fun x hx => by simp only [hx]
  exact ⟨hi.congr he', hj, (integral_congr_ae he').symm.trans heq⟩


private theorem product_limit (hΩb : Bornology.IsBounded (Ω : Set X))
    (hΩc : IsConnected (Ω : Set X)) (hΩL : IsLipschitzDomain (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) {K : Set (VΩ →L[ℝ] ℝ)} (hK : IsCompact K)
    {L : ℕ → VΩ →L[ℝ] ℝ} (hL : ∀ i, L i ∈ K) {w z T : ℕ → SobolevSpace Ω p}
    (hw : Tendsto w atTop (𝓝 0)) {A C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hT : ∀ i, ‖(T i).grad‖ ^ p ≤ A)
    (hz : ∀ i, ‖(z i).value‖ ≤ C * ‖(w i).value‖ ∧
      ‖(z i).grad‖ ≤ C * ‖(w i).grad‖ + M * ‖(T i).grad‖) :
    Tendsto (fun i => L i ⟨z i, Submodule.mem_top⟩) atTop (𝓝 0) := by
  have hwv : Tendsto (fun i => (w i).value) atTop (𝓝 0) :=
    (continuous_sobolev_value.tendsto 0).comp hw
  have hwg : Tendsto (fun i => (w i).grad) atTop (𝓝 0) :=
    (continuous_sobolev_grad.tendsto 0).comp hw
  apply load_limit hΩb hΩc hΩL hp hpn hK hL
  · obtain ⟨U, hU⟩ := hwv.norm.bddAbove_range
    obtain ⟨V, hV⟩ := hwg.norm.bddAbove_range
    refine ⟨C * U + (C * V + M * A ^ p⁻¹), fun i => (sobolev_norm_le_add _).trans ?_⟩
    refine (add_le_add (hz i).1 (hz i).2).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hU (Set.mem_range_self i)) hC) (add_le_add
        (mul_le_mul_of_nonneg_left (hV (Set.mem_range_self i)) hC)
        (mul_le_mul_of_nonneg_left ?_ hM)))
    have hh := Real.rpow_le_rpow (by positivity) (hT i) (inv_nonneg.mpr (show 0 ≤ p by linarith))
    rwa [Real.rpow_rpow_inv (norm_nonneg _) (by linarith : p ≠ 0)] at hh
  · exact squeeze_zero (fun i => norm_nonneg _) (fun i => (hz i).1)
      (by simpa using hwv.norm.const_mul C)

private theorem small_test
    (hΩc : IsConnected (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    {L : ℕ → VΩ →L[ℝ] ℝ} {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hs : ∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (L i) (v i))
    (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i))
    {K : Set (VΩ →L[ℝ] ℝ)} (hK : IsCompact K) (hL : ∀ i, L i ∈ K)
    {B : ℝ} (hstrip : ∀ i (k : ℝ), 0 < k → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let Y := {y | 0 < σ * v i y ∧ σ * v i y < 0 + k}.indicator (fun y => len (D i y) ^ p)
      Integrable Y mΩ ∧ (∫ x, Y x ∂mΩ) ≤ B * (1 + k))
    {k : ℝ} (hk : 0 < k) {f : ℝ → ℝ} {M : NNReal} {C : ℝ}
    (hl : LipschitzWith M f) (hf : ∀ t, |f t| ≤ C) (hfk : ∀ t, k ≤ |t| → f t = 0)
    {w : ℕ → SobolevSpace Ω p} (hw : Tendsto w atTop (𝓝 0))
    (hw' : ∀ i, ∀ᵐ x ∂mΩ, |(w i).value x| ≤ 1) {J : ℕ → X → ℝ}
    (hi : ∀ i, Integrable (J i) mΩ)
    (hJ : ∀ i, ∀ᵐ x ∂mΩ, J i x = if |v i x| < k then (w i).value x * (deriv f (v i x) *
      dot (b x (D i x)) (D i x)) else 0) :
    Tendsto (fun i => ∫ x, J i x ∂mΩ) atTop (𝓝 0) := by
  have hC := (abs_nonneg _).trans (hf 0)
  have hΛ := zero_le_one.trans hb.2.2.2.1
  have hfc : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -k) (b := k)) fun t ht => hfk t ?_
    exact le_of_not_gt fun h => ht ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
  have ht (i : ℕ) : ∃ T : SobolevSpace Ω p, T.value =ᵐ[mΩ] fun x => trunc k hk (v i x) := by
    obtain ⟨-, _, _, _, _, _, -, -, h, -⟩ := hs i
    exact h k hk
  choose T hT using ht
  have hA (i : ℕ) := strip_to_trunc (hv i) hk (hT i) (hstrip i k hk)
  have htop (i : ℕ) : MemLp (w i).value ⊤ mΩ :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 (by simpa only [Real.norm_eq_abs] using hw' i)
  choose z hz hg using fun i => DMOP.DE1_comp_mul_jet hΩb hl hf
    (memSobolev_of_sobolevSpace (w i)) (htop i) (T i)
  have hz' (i : ℕ) : (z i).value =ᵐ[mΩ] fun x => f (v i x) * (w i).value x := by
    filter_upwards [hz i, hT i] with x hx h
    rw [hx, h]
    by_cases h' : |v i x| < k
    · rw [truncate_inside hk h']
    · rw [hfk _ (truncate_outside hk h').ge, hfk _ (le_of_not_gt h')]
  choose r hr _ using fun i => (lem_qc p hp hpn).2.1 Ω hΩb hΩc hΩL |>.1 (w i)
  choose ut _ h4 using fun i => r4_witness hd (hs i) (hv i)
  let Z (i : ℕ) : VΩ := ⟨z i, Submodule.mem_top⟩
  have H (i : ℕ) := h4 i f ⟨M, hl⟩ hfc (w i) (htop i) (Z i) (hz' i) (r i) (hr i)
  have hl0 := product_limit hΩb hΩc hΩL hp hpn hK hL hw hC M.coe_nonneg hA
    (fun i => product_bound hl hf (T i) (w i) (z i) (hw' i) (hz i) (hg i))
  have hd0 := small_diffuse hΩb hΩc hΩL hp hpn hd.2.1 hw hw' hr
    (f := fun i x => f (ut i x) * r i x) hC (fun i x => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)) (fun i => (H i).2.1)
  let F := fun i x => dot (b x (D i x)) (WithLp.ofLp ((z i).grad x))
  have hg0 : Tendsto (fun i => (w i).grad) atTop (𝓝 0) :=
    (continuous_sobolev_grad.tendsto 0).comp hw
  have he0 : Tendsto (fun i => ∫ x, F i x - J i x ∂mΩ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i => holder_error hp _ (w i) (hA i)
      (mul_nonneg hC hΛ) _ (small_test_point hb (hv i) hk (hT i) hf hfk _ _ (hg i) (hJ i))) ?_
    simpa using (hg0.norm.const_mul ((2 * B * (1 + k)) ^ (1 / (p / (p - 1))))).const_mul (C * Λ)
  have hlim := (hd0.add hl0).sub he0
  rw [zero_add, sub_zero] at hlim
  refine hlim.congr fun i => ?_
  have hiF : Integrable (F i) mΩ := (H i).1
  rw [integral_sub hiF (hi i)]
  change _ + L i (Z i) - ((∫ x, F i x ∂mΩ) - _) = _
  have eq : (∫ x, F i x ∂mΩ) = _ := (H i).2.2
  rw [eq, sub_sub_cancel]


open Set in
private theorem weak_c1 {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ 1 f (Ω : Set (Fin n → ℝ))) :
    HasWeakGradient Ω f (fun x i => fderiv ℝ f x (Pi.single i 1)) := by
  intro i φ hφ hφc hφΩ
  set e : Fin n → ℝ := Pi.single i 1 with he
  have hΩ : IsOpen (Ω : Set (Fin n → ℝ)) := Ω.isOpen
  have hfd : ∀ x ∈ (Ω : Set (Fin n → ℝ)), DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn (by simp) x hx).differentiableAt (hΩ.mem_nhds hx)
  have hfc : ContinuousOn f Ω := hf.continuousOn
  have hf'c : ContinuousOn (fun x => fderiv ℝ f x e) Ω :=
    (hf.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const
  have hdφ : Continuous fun x => fderiv ℝ φ x e :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have key : ∀ g : (Fin n → ℝ) → ℝ, ContinuousOn g Ω → ∀ h : (Fin n → ℝ) → ℝ, Continuous h →
      tsupport h ⊆ tsupport φ → Integrable (fun x => g x * h x) volume := by
    intro g hg h hh hhs
    have hc : Continuous (fun x => g x * h x) := by
      refine (hg.mul hh.continuousOn).continuous_of_tsupport_subset hΩ ?_
      exact tsupport_mul_subset_right.trans (hhs.trans hφΩ)
    refine hc.integrable_of_hasCompactSupport (hφc.mono' fun x hx => ?_)
    exact hhs (subset_tsupport _ (Function.support_mul_subset_right _ _ hx))
  have I1 := key f hfc _ hdφ (tsupport_directionalDerivative_subset φ e)
  have I2 := key _ hf'c φ hφ.continuous subset_rfl
  have I3 := key f hfc φ hφ.continuous subset_rfl
  have hφ0 : ∀ x, x ∉ (Ω : Set (Fin n → ℝ)) → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφΩ h)
  have hdφ0 : ∀ x, x ∉ (Ω : Set (Fin n → ℝ)) → fderiv ℝ φ x e = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ φ x e)
      fun h => hx (hφΩ (tsupport_directionalDerivative_subset φ e h))
  refine ⟨I1.integrableOn, I2.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hdφ0 x hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hφ0 x hx])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable I2 I1 I3
    (fun x hx => hfd x (hφΩ hx)) (fun x _ => hφ.differentiable (by simp) x)

private theorem smooth_factor (hΩb : Bornology.IsBounded (Ω : Set X))
    {φ : X → ℝ} (hφ : IsC1OnClosure Ω φ) :
    (∃ M : SobolevSpace Ω p →L[ℝ] SobolevSpace Ω p,
      ∀ w, (M w).value =ᵐ[mΩ] fun x => w.value x * φ x) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂mΩ, len (fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ C := by
  obtain ⟨O, ho, hs, hc⟩ := hφ
  let G := fun x i => fderiv ℝ φ x (Pi.single i 1)
  have hG : ContinuousOn G (closure (Ω : Set X)) := continuousOn_pi.mpr fun i =>
    ((hc.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const).mono hs
  have hK := hΩb.isCompact_closure
  have hmem {E : Type} [NormedAddCommGroup E] {f : X → E}
      (hf : ContinuousOn f (closure (Ω : Set X))) : MemLp f ⊤ mΩ := by
    obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hf
    exact memLp_top_of_bound ((hf.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet)
      A ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => hA x (subset_closure hx))
  obtain ⟨M, hM, -⟩ := exists_mul_w1infty (r := p) (hmem (hc.continuousOn.mono hs)) (hmem hG)
    (weak_c1 (hc.mono (subset_closure.trans hs)))
  refine ⟨⟨M, fun w => ((hM w).1).mono fun x hx => hx.trans (mul_comm _ _)⟩, ?_⟩
  have he := (PiLp.continuous_toLp 2 _).comp_continuousOn hG
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn he
  refine ⟨max A 0, le_max_right _ _, ?_⟩
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [← norm_toLp_eq_len]
  exact (hA x (subset_closure hx)).trans (le_max_left _ _)

private theorem ramp_vanish {ℓ κ t : ℕ → ℝ}
    (hκ : ∀ i, 0 ≤ κ i) (hℓ : ∀ i, 0 < ℓ i) (hinf : Tendsto ℓ atTop atTop)
    {r : ℝ} (ht : Tendsto t atTop (𝓝 r)) :
    Tendsto (fun i => ramp (κ i) (ℓ i) (hℓ i) (t i)) atTop (𝓝 0) := by
  refine squeeze_zero (fun i => (ramp_bounds (hℓ i) _ _).1) (fun i =>
    (min_le_right _ _).trans (div_le_div_of_nonneg_right
      (max_le ((sub_le_self _ (hκ i)).trans (le_abs_self (t i))) (abs_nonneg _)) (hℓ i).le)) ?_
  exact ht.abs.div_atTop hinf

private theorem weighted_flux_zero {F : ℕ → X → X} {G H : X → X}
    (hf : ∀ i, MemLp (fun x => WithLp.toLp 2 (F i x)) 1 mΩ)
    (hg : MemLp (fun x => WithLp.toLp 2 (G x)) 1 mΩ)
    (ht : Tendsto (fun i => eLpNorm ((fun x => WithLp.toLp 2 (F i x)) -
      (fun x => WithLp.toLp 2 (G x))) 1 mΩ) atTop (𝓝 0))
    {C : ℝ} (_hC : 0 ≤ C) (hH : ∀ᵐ x ∂mΩ, len (H x) ≤ C)
    {r : ℕ → X → ℝ} (hr : ∀ i, AEStronglyMeasurable (r i) mΩ)
    (hr1 : ∀ i x, 0 ≤ r i x ∧ r i x ≤ 1) (hr0 : ∀ᵐ x ∂mΩ, Tendsto (fun i => r i x) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, r i x * dot (F i x) (H x) ∂mΩ) atTop (𝓝 0) := by
  let U := fun i x => WithLp.toLp 2 (F i x)
  let V := fun x => WithLp.toLp 2 (G x)
  have hV : Integrable V mΩ := memLp_one_iff_integrable.mp hg
  have hi (i : ℕ) : Integrable (U i - V) mΩ := (memLp_one_iff_integrable.mp (hf i)).sub hV
  have he : Tendsto (fun i => ∫ x, ‖(U i - V) x‖ ∂mΩ) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      h.congr (f₂ := fun i => ∫ x, ‖(U i - V) x‖ ∂mΩ) fun i => by
        rw [integral_norm_eq_lintegral_eNorm (hi i).aestronglyMeasurable]
        exact congrArg ENNReal.toReal (eLpNorm_one_eq_lintegral_eNorm (hi i).aestronglyMeasurable)
  have hb (i : ℕ) : ∀ᵐ x ∂mΩ, ‖r i x * ‖V x‖‖ ≤ ‖V x‖ := by
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hr1 i x).1, norm_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (hr1 i x).2
  have hme (i : ℕ) := (hr i).mul hV.norm.aestronglyMeasurable
  have hrV : Tendsto (fun i => ∫ x, r i x * ‖V x‖ ∂mΩ) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (μ := mΩ) (f := fun _ => (0 : ℝ))
      (fun x => ‖V x‖) hme hV.norm hb (hr0.mono fun x hx => by simpa using hx.mul_const ‖V x‖)
    rwa [integral_zero] at hlim
  have hlim := (he.add hrV).mul_const C
  rw [zero_add, zero_mul] at hlim
  refine squeeze_zero_norm (fun i => ?_) hlim
  have hj : Integrable (fun x => r i x * ‖V x‖) mΩ := hV.norm.mono' (hme i) (hb i)
  rw [← integral_add (hi i).norm hj, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (((hi i).norm.add hj).mul_const _) ?_
  filter_upwards [hH] with x hx
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr1 i x).1]
  have hle : r i x * len (F i x) ≤ ‖U i x - V x‖ + r i x * ‖V x‖ := by
    rw [← norm_toLp_eq_len]
    refine (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (U i x) (V x)) (hr1 i x).1).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hr1 i x).2) le_rfl
  refine (mul_le_mul_of_nonneg_left (abs_dot_le _ _) (hr1 i x).1).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul hle hx (len_nonneg _) (add_nonneg (norm_nonneg _)
    (mul_nonneg (hr1 i x).1 (norm_nonneg _)))


private theorem weighted_diffuse_zero {α : Type*} [MeasurableSpace α] {d : SignedMeasure α}
    {r : ℕ → α → ℝ} {φ : α → ℝ} (hφ : ∀ x, |φ x| ≤ 1) (hr : ∀ i x, 0 ≤ r i x)
    (hi : ∀ i, Integrable (r i) d.totalVariation)
    (hj : ∀ i, d.Integrable (fun x => r i x * φ x))
    (hr0 : Tendsto (fun i => ∫ x, r i x ∂d.totalVariation) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ᵛ x, r i x * φ x ∂<•d) atTop (𝓝 0) := by
  let A := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip
  have ht := hr0.const_mul ‖A‖
  rw [mul_zero] at ht
  refine squeeze_zero_norm (fun i => ?_) ht
  refine VectorMeasure.norm_integral_le_integral_norm.trans (mul_le_mul_of_nonneg_left ?_
    (norm_nonneg A))
  rw [← SignedMeasure.totalVariation_eq_variation]
  have h : Integrable (fun x => r i x * φ x) d.totalVariation := by
    rw [SignedMeasure.totalVariation_eq_variation]
    exact hj i
  apply integral_mono h.norm (hi i)
  intro x
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr i x)]
  exact mul_le_of_le_one_right (hr i x) (hφ x)

private theorem scaled_limit
    (hΩc : IsConnected (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    {L : ℕ → VΩ →L[ℝ] ℝ} {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hs : ∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (L i) (v i))
    (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i))
    {K : Set (VΩ →L[ℝ] ℝ)} (hK : IsCompact K) (hL : ∀ i, L i ∈ K)
    {ut : ℕ → X → ℝ}
    (hr : ∀ i (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (v i x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut i x)))
    {u : X → ℝ} {G : X → X}
    (ha : ∀ᵐ x ∂mΩ, Tendsto (fun i => v i x) atTop (𝓝 (u x)))
    (hf : ∀ i, MemLp (fun x => WithLp.toLp 2 (b x (D i x))) 1 mΩ)
    (hg : MemLp (fun x => WithLp.toLp 2 (b x (G x))) 1 mΩ)
    (ht : Tendsto (fun i => eLpNorm ((fun x => WithLp.toLp 2 (b x (D i x))) -
      (fun x => WithLp.toLp 2 (b x (G x)))) 1 mΩ) atTop (𝓝 0))
    (hdecay : ∀ (i : ℕ → ℕ) (κ ℓ : ℕ → ℝ) (σ : ℝ), (∀ j, 0 ≤ κ j) →
      ∀ hℓ : ∀ j, 0 < ℓ j, Tendsto ℓ atTop atTop → σ = 1 ∨ σ = -1 →
      (∀ w : ℕ → SobolevSpace Ω p,
        (∀ j, (w j).value =ᵐ[mΩ] fun x => ramp (κ j) (ℓ j) (hℓ j) (σ * v (i j) x)) →
        Tendsto w atTop (𝓝 0)) ∧
      Tendsto (fun j => ∫ x : MΩ, ramp (κ j) (ℓ j) (hℓ j) (σ * ut (i j) x)
        ∂d.totalVariation) atTop (𝓝 0))
    {φ : X → ℝ} (hφ : IsC1OnClosure Ω φ) (hφ1 : ∀ x, |φ x| ≤ 1)
    {i : ℕ → ℕ} (hi : Tendsto i atTop atTop) {κ ℓ : ℕ → ℝ} {σ : ℝ}
    (hκ : ∀ j, 0 ≤ κ j) (hℓ : ∀ j, 0 < ℓ j) (hinf : Tendsto ℓ atTop atTop)
    (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun j => (ℓ j)⁻¹ * ∫ x, {y | κ j < σ * v (i j) y ∧
      σ * v (i j) y < κ j + ℓ j}.indicator (fun y =>
        φ y * dot (b y (D (i j) y)) (D (i j) y)) x ∂mΩ) atTop
      (𝓝 (∫ x : MΩ, φ x ∂(if σ = 1 then (a : Measure MΩ) else (c : Measure MΩ)))) := by
  let R (j : ℕ) (x : X) := ramp (κ j) (ℓ j) (hℓ j) (σ * v (i j) x)
  let Rt (j : ℕ) (x : MΩ) := ramp (κ j) (ℓ j) (hℓ j) (σ * ut (i j) x)
  have tail (j : ℕ) := ((lem_tail .neumann Ω hΩb hΩc hΩL p hp hpn ν (Λ + 1) hb.2.1 _
    b hb.1 (centered_growth hb) μ (L (i j)) (v (i j)) (hs (i j))).2.2.1 _
    (hv (i j)) _ (hr (i j)) d a c hd φ hφ).2.2 (κ j) (ℓ j) (hℓ j) (hκ j) σ hσ
  have H (j : ℕ) := tail_one hΩc hb hd (hs (i j)) (hv (i j)) (hr (i j)) (hκ j) (hℓ j) hσ
  choose w hw using fun j => (H j).2.2.1
  obtain ⟨hw0, hd0⟩ := hdecay i κ ℓ σ hκ hℓ hinf hσ
  obtain ⟨⟨M, hM⟩, C, hC, hD⟩ := smooth_factor (p := p) hΩb hφ
  let z := fun j => M (w j)
  have hz0 : Tendsto z atTop (𝓝 0) := by
    simpa only [map_zero, z, Function.comp_def] using (M.continuous.tendsto 0).comp (hw0 _ hw)
  have hv0 : Tendsto (fun j => (z j).value) atTop (𝓝 0) :=
    (continuous_sobolev_value.tendsto 0).comp hz0
  obtain ⟨A, hA⟩ := hz0.norm.bddAbove_range
  have hload := load_limit hΩb hΩc hΩL hp hpn hK (L := L ∘ i) (fun j => hL (i j))
    (z := z) ⟨A, fun j => hA (Set.mem_range_self j)⟩ (by simpa using hv0.norm)
  have hdif := weighted_diffuse_zero (d := d) (r := Rt) (φ := fun x => φ x) (fun x => hφ1 _)
    (fun j _ => (ramp_bounds (hℓ j) _ _).1) (fun j => (H j).2.1)
    (fun j => (tail j).2.2.1) hd0
  have hflux := weighted_flux_zero (F := fun j x => b x (D (i j) x)) (G := fun x => b x (G x))
    (fun j => hf _) hg (ht.comp hi) hC hD (r := R)
    (fun j => (Lp.aestronglyMeasurable _).congr (hw j))
    (fun j _ => ramp_bounds (hℓ j) _ _)
    (ha.mono fun x hx => ramp_vanish hκ hℓ hinf ((hx.comp hi).const_mul σ))
  have hlim := ((tendsto_const_nhds (x := ∫ x : MΩ, φ x ∂(if σ = 1 then (a : Measure MΩ)
    else (c : Measure MΩ)))).add (hdif.const_mul σ) |>.add (hload.const_mul σ)).sub
      (hflux.const_mul σ)
  simp only [mul_zero, add_zero, sub_zero] at hlim
  refine hlim.congr fun j => ?_
  refine ((tail j).2.2.2.2 ⟨z j, Submodule.mem_top⟩ ?_).symm
  filter_upwards [(hM (w j)), hw j] with x hx hy
  exact hx.trans (congrArg (· * φ x) hy)


private theorem iterated_upper {f : ℝ → ℕ → ℝ} {a : ℝ}
    (ht : ∀ (ℓ : ℕ → ℝ), (∀ j, 0 < ℓ j) → Tendsto ℓ atTop atTop →
      ∀ i : ℕ → ℕ, Tendsto i atTop atTop → Tendsto (fun j => f (ℓ j) (i j)) atTop (𝓝 a))
    {b : ℝ} (hb : a < b) : ∀ᶠ ℓ in atTop, ∀ᶠ i in atTop, f ℓ i ≤ b := by
  by_contra hn
  simp only [eventually_atTop] at hn
  push Not at hn
  choose ℓ hℓ hbad using fun j : ℕ => hn (j + 1)
  choose i hi he using fun j => hbad j j
  have htℓ : Tendsto ℓ atTop atTop :=
    tendsto_atTop_mono (fun j => le_trans (le_add_of_nonneg_right zero_le_one) (hℓ j))
      tendsto_natCast_atTop_atTop
  have h := ht ℓ (fun j => lt_of_lt_of_le (by positivity) (hℓ j)) htℓ i
    (tendsto_atTop_mono hi tendsto_id)
  obtain ⟨j, hj⟩ := (h.eventually (gt_mem_nhds hb)).exists
  exact (he j).not_ge hj.le

private theorem energy_le {p Λ : ℝ} (hp : 2 < p) {z F : X}
    (h : len F ≤ Λ * len z ^ (p - 1)) : |dot F z| ≤ Λ * len z ^ p := by
  refine (abs_dot_le _ _).trans ((mul_le_mul_of_nonneg_right h (len_nonneg _)).trans_eq ?_)
  by_cases hz : len z = 0
  · rw [hz, mul_zero, Real.zero_rpow (by linarith : p ≠ 0), mul_zero]
  rw [mul_assoc, ← Real.rpow_add_one hz, sub_add_cancel]

omit [Fact (1 ≤ p)] in
private theorem energy_nonneg {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b) (D : X → X) :
    ∀ᵐ x ∂mΩ, 0 ≤ dot (b x (D x)) (D x) := by
  filter_upwards [(fieldlem Ω p hp hpn ν Λ b hb).1] with x hx
  exact (mul_nonneg hb.2.1.le (Real.rpow_nonneg (len_nonneg _) _)).trans (hx.2 _)

theorem local_energy {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {v : X → ℝ} {D : X → X} (hv : MemSobolev Ω 1 le_rfl v D)
    {k : ℝ} (hk : 0 < k) {T : SobolevSpace Ω p}
    (hT : T.value =ᵐ[mΩ] fun x => trunc k hk (v x))
    {S : Set X} (hS : NullMeasurableSet S mΩ) (hs : ∀ x ∈ S, |v x| < k)
    {ψ : X → ℝ} (hψ : AEStronglyMeasurable ψ mΩ) (hψ1 : ∀ᵐ x ∂mΩ, |ψ x| ≤ 1) :
    let E := S.indicator (fun x => ψ x * dot (b x (D x)) (D x))
    Integrable E mΩ ∧ |∫ x, E x ∂mΩ| ≤ Λ * ‖T.grad‖ ^ p := by
  intro E
  have hΛ := zero_le_one.trans hb.2.2.2.1
  have hDm := hv.2.1.aestronglyMeasurable
  have hme : AEStronglyMeasurable E mΩ := (hψ.mul (continuous_dot.comp_aestronglyMeasurable
    ((aestronglyMeasurable_flux hb.1 hDm).prodMk hDm))).indicator₀ hS
  have hi := (integrable_norm_rpow T.grad).const_mul Λ
  have he : ∀ᵐ x ∂mΩ, ‖E x‖ ≤ Λ * ‖T.grad x‖ ^ p := by
    filter_upwards [trunc_jet hv hk hT, hb.2.2.2.2, hψ1] with x hx hg hw
    by_cases h : x ∈ S
    · rw [show E x = _ from Set.indicator_of_mem h _, Real.norm_eq_abs, abs_mul,
        hx, ite_eq_left (hs x h), norm_toLp_eq_len]
      exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans (energy_le hp (hg (D x) 0 0).1)
    · rw [show E x = 0 from Set.indicator_of_notMem h _, norm_zero]
      positivity
  refine ⟨hi.mono' hme he, ?_⟩
  rw [← Real.norm_eq_abs, ← integral_Lp_norm_rpow, ← integral_const_mul]
  exact norm_integral_le_of_norm_le hi he


private theorem ramp_slope {κ R σ t : ℝ} (hR : 0 < R)
    (h₁ : σ * t ≠ κ) (h₂ : σ * t ≠ κ + R) :
    HasDerivAt (fun s => ramp κ R hR (σ * s))
      (if κ < σ * t ∧ σ * t < κ + R then 1 / R * σ else 0) t := by
  have hc : Continuous (fun s : ℝ => σ * s) := continuous_const.mul continuous_id
  split_ifs with h
  · exact ((ramp_spec κ R hR).2.2 _ h.1 h.2).comp t
      ((hasDerivAt_id' t).const_mul σ |>.congr_deriv (mul_one σ))
  rcases h₁.lt_or_gt with h' | h'
  · refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(hc.tendsto t).eventually (gt_mem_nhds h')] with s hs
    exact (ramp_spec κ R hR).1 _ hs.le
  · have h'' : κ + R < σ * t := lt_of_le_of_ne (le_of_not_gt (fun e => h ⟨h', e⟩)) h₂.symm
    refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(hc.tendsto t).eventually (lt_mem_nhds h'')] with s hs
    exact (ramp_spec κ R hR).2.1 _ hs.le

private theorem trunc_slope {k t : ℝ} (hk : 0 < k) (ht : |t| ≠ k) :
    HasDerivAt (trunc k hk) (if |t| < k then 1 else 0) t := by
  split_ifs with h
  · refine (hasDerivAt_id' t).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_abs.tendsto t).eventually (gt_mem_nhds h)] with s hs
    exact truncate_inside hk hs
  rcases lt_abs.mp (lt_of_le_of_ne (le_of_not_gt h) ht.symm) with h' | h'
  · refine (hasDerivAt_const t k).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h'] with s hs
    rw [trunc, min_eq_right hs.le, max_eq_right (by linarith)]
  · refine (hasDerivAt_const t (-k)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (show t < -k by linarith)] with s hs
    rw [trunc, min_eq_left (by linarith), max_eq_left hs.le]

private noncomputable def profile {k R : ℝ} (hk : 0 < k) (κ : ℝ) (hR : 0 < R) (a t : ℝ) :=
  trunc k hk t - a - (k - a) * ramp κ R hR (1 * t) + (k + a) * ramp κ R hR (-1 * t)

private theorem profile_spec {k κ R : ℝ} (hk : 0 < k) (hκ : k ≤ κ) (hR : 0 < R) (a : ℝ) :
    (∃ M, LipschitzWith M (profile hk κ hR a)) ∧
    (∀ t, |profile hk κ hR a t| ≤ k + |a| + |k - a| + |k + a|) ∧
    (∀ t, κ + R ≤ |t| → profile hk κ hR a t = 0) := by
  have h₁ := ramp_lip (κ := κ) hR (Or.inl (rfl : (1 : ℝ) = 1))
  have h₂ := ramp_lip (κ := κ) hR (Or.inr (rfl : (-1 : ℝ) = -1))
  have H (z : ℝ) {f : ℝ → ℝ} {M : NNReal} (hf : LipschitzWith M f) :
      LipschitzWith (‖z‖₊ * M) (fun x => z * f x) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_mul, coe_nnNorm, Real.dist_eq, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hf.dist_le_mul x y)
      (abs_nonneg z)
  refine ⟨⟨_, (((T4_lipschitzWith_trunc k hk).sub (LipschitzWith.const a)).sub
    (H (k - a) h₁)).add (H (k + a) h₂)⟩, ?_, ?_⟩
  · intro t
    have hu (z s : ℝ) : |z * ramp κ R hR s| ≤ |z| := by
      rw [abs_mul, abs_of_nonneg (ramp_bounds hR κ s).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (ramp_bounds hR κ s).2
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (abs_trunc_le_height k hk t) le_rfl)) (hu _ _))) (hu _ _))
  · intro t ht
    obtain ⟨hz, ho, -⟩ := ramp_spec κ R hR
    unfold profile trunc
    rcases le_abs.mp ht with h | h
    · rw [ho _ (by linarith), hz _ (by linarith), min_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring
    · rw [hz _ (by linarith), ho _ (by linarith), min_eq_left (by linarith),
        max_eq_left (by linarith)]
      ring

private theorem profile_slope {k κ R t : ℝ} (hk : 0 < k) (hκ : k ≤ κ) (hR : 0 < R) (a : ℝ)
    (h : |t| ≠ k) (h' : |t| ≠ κ) (h'' : |t| ≠ κ + R) :
    deriv (profile hk κ hR a) t =
      (if |t| < k then 1 else 0) -
        (k - a) * (if κ < 1 * t ∧ 1 * t < κ + R then 1 / R * 1 else 0) +
        (k + a) * (if κ < -1 * t ∧ -1 * t < κ + R then 1 / R * -1 else 0) := by
  have hn {s r : ℝ} (hs : s = 1 ∨ s = -1) (hr : 0 < r) (ht : |t| ≠ r) : s * t ≠ r := by
    intro he
    apply ht
    have h₀ : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    simpa only [abs_mul, h₀, one_mul, abs_of_pos hr] using congrArg abs he
  have hk' := hk.trans_le hκ
  have hp := ramp_slope hR (hn (Or.inl rfl) hk' h') (hn (Or.inl rfl) (by positivity) h'')
  have hm := ramp_slope hR (hn (Or.inr rfl) hk' h') (hn (Or.inr rfl) (by positivity) h'')
  exact ((((trunc_slope hk h).sub_const a).sub (hp.const_mul (k - a))).add
    (hm.const_mul (k + a))).deriv


private noncomputable def core (b : X → X → X) (v : X → ℝ) (D : X → X) (ψ : X → ℝ)
    (k : ℝ) : X → ℝ :=
  {x | |v x| < k}.indicator (fun x => ψ x * dot (b x (D x)) (D x))

private noncomputable def band (b : X → X → X) (v : X → ℝ) (D : X → X) (ψ : X → ℝ)
    (κ R σ : ℝ) : X → ℝ :=
  {x | κ < σ * v x ∧ σ * v x < κ + R}.indicator (fun x => ψ x * dot (b x (D x)) (D x))

omit [Fact (1 ≤ p)] in
private theorem comparison_point {v : X → ℝ} {D : X → X} (hv : MemSobolev Ω 1 le_rfl v D)
    {k κ R : ℝ} (hk : 0 < k) (hκ : k ≤ κ) (hR : 0 < R) (a : ℝ) (b : X → X → X)
    {w : SobolevSpace Ω p} {ψ : X → ℝ} (hw : w.value =ᵐ[mΩ] ψ) :
    ∀ᵐ x ∂mΩ, core b v D ψ k x - ((k - a) * (R⁻¹ * band b v D ψ κ R 1 x) +
        (k + a) * (R⁻¹ * band b v D ψ κ R (-1) x)) =
      if |v x| < κ + R then w.value x * (deriv (profile hk κ hR a) (v x) *
        dot (b x (D x)) (D x)) else 0 := by
  filter_upwards [level_zero hv k, level_zero hv κ, level_zero hv (κ + R), hw]
    with x h1 h2 h3 hw'
  rw [hw']
  simp only [core, band, Set.indicator, Set.mem_ofPred_eq]
  by_cases hd : D x = 0
  · simp [hd, dot]
  have h := profile_slope hk hκ hR a (mt h1 hd) (mt h2 hd) (mt h3 hd)
  rw [h]
  by_cases hx : |v x| < κ + R
  · rw [ite_eq_left hx]
    split_ifs <;> ring
  · have hn : ¬ |v x| < k := fun he => hx (he.trans (by linarith))
    have no : ¬ (κ < 1 * v x ∧ 1 * v x < κ + R) :=
      fun h' => hx (abs_lt.mpr ⟨by linarith [h'.1], by linarith [h'.2]⟩)
    have no' : ¬ (κ < -1 * v x ∧ -1 * v x < κ + R) :=
      fun h' => hx (abs_lt.mpr ⟨by linarith [h'.2], by linarith [h'.1]⟩)
    simp only [ite_eq_right hx, ite_eq_right hn, ite_eq_right no, ite_eq_right no', mul_zero,
      add_zero, sub_zero]


private theorem has_trunc {hp : 2 < p} {hpn : p < n} {b : X → X → X}
    {μ : SignedMeasure MΩ} {L : VΩ →L[ℝ] ℝ} {v : X → ℝ}
    (hs : IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ L v)
    {k : ℝ} (hk : 0 < k) : ∃ T : SobolevSpace Ω p, T.value =ᵐ[mΩ] fun x => trunc k hk (v x) := by
  obtain ⟨-, _, _, _, _, _, -, -, h, -⟩ := hs
  exact h k hk

private theorem comparison_limit
    (hΩc : IsConnected (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    {L : ℕ → VΩ →L[ℝ] ℝ} {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hs : ∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (L i) (v i))
    (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i))
    {K : Set (VΩ →L[ℝ] ℝ)} (hK : IsCompact K) (hL : ∀ i, L i ∈ K)
    {B : ℝ} (hstrip : ∀ i (k : ℝ), 0 < k → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let Y := {y | 0 < σ * v i y ∧ σ * v i y < 0 + k}.indicator (fun y => len (D i y) ^ p)
      Integrable Y mΩ ∧ (∫ x, Y x ∂mΩ) ≤ B * (1 + k))
    {k κ R : ℝ} (hk : 0 < k) (hκ : k ≤ κ) (hR : 0 < R) (q : ℝ)
    {w : ℕ → SobolevSpace Ω p} (hw : Tendsto w atTop (𝓝 0)) {ψ : ℕ → X → ℝ}
    (hw' : ∀ i, (w i).value =ᵐ[mΩ] ψ i) (hψ : ∀ i x, |ψ i x| ≤ 1) :
    Tendsto (fun i => (∫ x, core b (v i) (D i) (ψ i) k x ∂mΩ) -
      ((k - q) * (R⁻¹ * ∫ x, band b (v i) (D i) (ψ i) κ R 1 x ∂mΩ) +
       (k + q) * (R⁻¹ * ∫ x, band b (v i) (D i) (ψ i) κ R (-1) x ∂mΩ))) atTop (𝓝 0) := by
  have hkR : 0 < κ + R := by linarith
  choose T hT using fun i => has_trunc (hs i) hkR
  have hm (i : ℕ) := (Lp.aestronglyMeasurable _).congr (hw' i)
  have he (i : ℕ) := local_energy hb (hv i) hkR (hT i)
    (S := {x | |v i x| < k}) (nullMeasurableSet_lt (continuous_abs.measurable.comp_aemeasurable
        (hv i).1.aemeasurable) aemeasurable_const)
    (fun x hx => lt_trans hx (by linarith)) (hm i) (Eventually.of_forall (hψ i))
  have hi (i : ℕ) : Integrable (core b (v i) (D i) (ψ i) k) mΩ := (he i).1
  have hj (i : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      Integrable (band b (v i) (D i) (ψ i) κ R σ) mΩ := by
    have H := (hv i).1.aemeasurable.const_mul σ
    refine (local_energy hb (hv i) hkR (hT i)
      ((nullMeasurableSet_lt aemeasurable_const H).inter
        (nullMeasurableSet_lt H aemeasurable_const)) ?_ (hm i) (Eventually.of_forall (hψ i))).1
    rintro x ⟨h1, h2⟩
    change κ < σ * v i x at h1
    change σ * v i x < κ + R at h2
    rcases hσ with rfl | rfl <;> apply abs_lt.mpr <;> constructor <;> linarith only [hk, hκ, hR,
        h1, h2]
  let J := fun i x => core b (v i) (D i) (ψ i) k x -
    ((k - q) * (R⁻¹ * band b (v i) (D i) (ψ i) κ R 1 x) +
      (k + q) * (R⁻¹ * band b (v i) (D i) (ψ i) κ R (-1) x))
  have hP (i : ℕ) := ((hj i 1 (Or.inl rfl)).const_mul R⁻¹).const_mul (k - q)
  have hM (i : ℕ) := ((hj i (-1) (Or.inr rfl)).const_mul R⁻¹).const_mul (k + q)
  obtain ⟨⟨M, hl⟩, hf, hfk⟩ := profile_spec hk hκ hR q
  have ht := small_test hΩc hb hd hs hv hK hL hstrip hkR hl hf hfk hw
    (fun i => (hw' i).mono fun x hx => by rw [hx]; exact hψ i x) (J := J)
    (fun i => (hi i).sub ((hP i).add (hM i))) (fun i =>
      comparison_point (hv i) hk hκ hR q b (hw' i))
  refine ht.congr fun i => ?_
  unfold J
  refine (integral_sub (hi i) ((hP i).add (hM i))).trans ?_
  rw [integral_add' (hP i) (hM i)]
  simp only [integral_const_mul]


omit [Fact (1 ≤ p)] in
private theorem band_mono {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {v : X → ℝ} {D : X → X} {ψ φ : X → ℝ} {κ R σ : ℝ}
    (hψ : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ φ x)
    (hi : Integrable (band b v D φ κ R σ) mΩ) :
    (∫ x, band b v D ψ κ R σ x ∂mΩ) ≤ ∫ x, band b v D φ κ R σ x ∂mΩ := by
  refine integral_mono_of_nonneg ?_ hi ?_
  · filter_upwards [energy_nonneg hb D] with x hx
    change 0 ≤ band b v D ψ κ R σ x
    simp only [band, Set.indicator]
    split <;> [exact mul_nonneg (hψ x).1 hx; exact le_rfl]
  · filter_upwards [energy_nonneg hb D] with x hx
    simp only [band, Set.indicator]
    split <;> [exact mul_le_mul_of_nonneg_right (hψ x).2 hx; exact le_rfl]

private theorem weighted_band
    (hΩc : IsConnected (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    {L : ℕ → VΩ →L[ℝ] ℝ} {v : ℕ → X → ℝ} {D : ℕ → X → X}
    (hs : ∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (L i) (v i))
    (hv : ∀ i, MemSobolev Ω 1 le_rfl (v i) (D i))
    {ut : ℕ → X → ℝ}
    (hr : ∀ i (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (v i x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut i x)))
    {φ : X → ℝ} (hφ : IsC1OnClosure Ω φ) {κ R σ : ℝ}
    (hκ : 0 ≤ κ) (hR : 0 < R) (hσ : σ = 1 ∨ σ = -1) (i : ℕ) :
    Integrable (band b (v i) (D i) φ κ R σ) mΩ := by
  exact (((lem_tail .neumann Ω hΩb hΩc hΩL p hp hpn ν (Λ + 1) hb.2.1 _
    b hb.1 (centered_growth hb) μ (L i) (v i) (hs i)).2.2.1 _
    (hv i) _ (hr i) d a c hd φ hφ).2.2 κ R hR hκ σ hσ).1

private theorem mass_bound {α : Type*} [MeasurableSpace α] {m : Measure α} [IsFiniteMeasure m]
    {φ : α → ℝ} (hf : AEStronglyMeasurable φ m) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    {S : Set α} (hs : MeasurableSet S) (hz : ∀ x, x ∉ S → φ x = 0)
    {ε : ℝ} (he : m S ≤ ENNReal.ofReal ε) (hε : 0 < ε) : (∫ x, φ x ∂m) ≤ ε := by
  have hi := (integrable_const (μ := m) (1 : ℝ)).indicator hs
  have hh : ∀ x, φ x ≤ S.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h]; exact (hφ x).2
    · rw [Set.indicator_of_notMem h, hz x h]
  have hi' := hi.mono' hf (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ x).1]; exact hh x)
  refine (integral_mono hi' hi hh).trans ?_
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans (ENNReal.toReal_ofReal hε.le).le


end PLaplace.Paper.lem_trunc_stab

end
