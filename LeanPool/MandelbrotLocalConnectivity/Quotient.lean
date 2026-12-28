/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.AbsMax
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.FunProp
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Push
meta import Mathlib.Tactic.Ring

/-! # Weighted maximum over charts: the core of [Jas26a, Proposition 9.1]

`Ξ i` is the quotient of a Riemann map by the equation of chart `i`, `J i` the vector of scaled
Taylor
coefficients, `e i` its value at the centre of the chart, `P i = ‖J i - e i‖²`. The paper maximizes
`log |Ξ i| + β (Σ - P i + |c|²)` over all charts. We prove the statement from the two facts that
the paper supplies: `P i ≥ 3` on `∂ O i` (8.3), and the transfer property, that a large quotient
in one
chart is nearly attained in another chart `l` where `P l < 1`. The bound depends only on the
constants.
The paper uses strict subharmonicity; here an interior maximum is excluded by the maximum modulus
principle
for one holomorphic function. -/

public section

open Set Filter Topology Metric
open scoped ComplexConjugate

namespace MLC.Quot

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `‖f‖² = ‖f₀‖² + 2 Re (conj f₀ (f - f₀)) + ‖f - f₀‖²` -/
lemma sq_expand (a b : ℂ) : ‖a‖ ^ 2 = ‖b‖ ^ 2 + 2 * (conj b * (a - b)).re + ‖a - b‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

/--
A function `|G| exp(β (∑ ‖f k‖² + ‖z‖²))` with `G`, `f k` holomorphic has no local maximum with a
nonzero value. -/
lemma no_local_max {G : ℂ → ℂ} {f : κ → ℂ → ℂ} {c : ℂ} {β : ℝ} (hβ : 0 < β)
    (hG : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ G z)
    (hf : ∀ k, ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ (f k) z) (h0 : G c ≠ 0) :
    ¬IsLocalMax (fun z => ‖G z‖ * Real.exp (β * (∑ k, ‖f k z‖ ^ 2 + ‖z‖ ^ 2))) c :=
  by
  intro hmax
  set E : ℂ → ℂ := fun z =>
    2 * β * (∑ k, conj (f k c) * (f k z - f k c) + conj c * (z - c)) with hE
  set F : ℂ → ℂ := fun z => G z * Complex.exp (E z) with hF
  have hEc : E c = 0 := by simp [hE]
  have hFc : F c = G c := by simp [hF, hEc]
  have key :
    ∀ z,
      ∑ k, ‖f k z‖ ^ 2 + ‖z‖ ^ 2 =
        (∑ k, ‖f k c‖ ^ 2 + ‖c‖ ^ 2) +
            2 * (∑ k, conj (f k c) * (f k z - f k c) + conj c * (z - c)).re +
          (∑ k, ‖f k z - f k c‖ ^ 2 + ‖z - c‖ ^ 2) :=
    by
    intro z
    rw [sq_expand z c, Finset.sum_congr rfl fun k _ => sq_expand (f k z) (f k c),
      Finset.sum_add_distrib, Finset.sum_add_distrib, Complex.add_re, Complex.re_sum, ←
      Finset.mul_sum]
    ring
  have hle : ∀ᶠ z in 𝓝 c, ‖F z‖ * Real.exp (β * ‖z - c‖ ^ 2) ≤ ‖F c‖ :=
    by
    filter_upwards [hmax] with z hz
    have hre :
      (E z).re = β * (2 * (∑ k, conj (f k c) * (f k z - f k c) + conj c * (z - c)).re) :=
      by
      have : (2 * β : ℂ) = ((2 * β : ℝ) : ℂ) := by push_cast; ring
      simp only [hE]; rw [this, Complex.re_ofReal_mul]; ring
    have hs : 0 ≤ ∑ k, ‖f k z - f k c‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    set S := ∑ k, ‖f k c‖ ^ 2 + ‖c‖ ^ 2
    have h1 :
      ‖G z‖ * Real.exp (β * (∑ k, ‖f k z‖ ^ 2 + ‖z‖ ^ 2)) ≤ ‖G c‖ * Real.exp (β * S) := hz
    rw [hFc]
    have h2 :
      ‖F z‖ * Real.exp (β * ‖z - c‖ ^ 2) * Real.exp (β * S) ≤
        ‖G z‖ * Real.exp (β * (∑ k, ‖f k z‖ ^ 2 + ‖z‖ ^ 2)) :=
      by
      rw [hF, norm_mul, Complex.norm_exp, hre, mul_assoc, mul_assoc, ← Real.exp_add, ←
        Real.exp_add, key z]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      nlinarith
    exact le_of_mul_le_mul_right (h2.trans h1) (Real.exp_pos _)
  have hFd : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ F z :=
    by
    filter_upwards [hG, eventually_all.2 hf] with z h1 h2
    refine h1.mul (DifferentiableAt.cexp ?_)
    refine (DifferentiableAt.add ?_ (by fun_prop)).const_mul _
    exact DifferentiableAt.fun_sum fun k _ => ((h2 k).sub_const _).const_mul _
  have hm : IsLocalMax (norm ∘ F) c :=
    by
    filter_upwards [hle] with z hz
    refine le_trans ?_ hz
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))
  have hconst := Complex.eventually_eq_of_isLocalMax_norm hFd hm
  have : ∀ᶠ z in 𝓝[≠] c, False :=
    by
    filter_upwards [(hconst.and hle).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hne
    obtain ⟨h1, h2⟩ := hz
    rw [h1] at h2
    have hpos : 0 < ‖F c‖ := by rw [hFc]; exact norm_pos_iff.2 h0
    have : 1 < Real.exp (β * ‖z - c‖ ^ 2) :=
      Real.one_lt_exp_iff.2 (mul_pos hβ (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) 2))
    nlinarith
  exact this.exists.elim fun _ h => h

/-- **Core of [Jas26a, Proposition 9.1].** The constant depends only on `Ms`, `S` and `R`. -/
theorem quotient_bound {n : ι → Type*} [∀ i, Fintype (n i)] {Ms S R : ℝ} (hMs : 1 < Ms) :
    ∃ C : ℝ, ∀ (O : ι → Set ℂ) (Ω : Set ℂ) (Ξ : ι → ℂ → ℂ) (J : ∀ i, n i → ℂ → ℂ) (e : ∀ i,
        n i → ℂ),
      (∀ i, IsOpen (O i)) → IsOpen Ω → (∀ i, IsCompact (closure (O i) ∩ Ω)) →
      (∀ i, ∀ c ∈ closure (O i) ∩ Ω, DifferentiableAt ℂ (Ξ i) c) →
      (∀ i, ∀ c ∈ O i ∩ Ω, ∀ l k, DifferentiableAt ℂ (J l k) c) →
      (∀ i, ∀ c ∈ closure (O i) ∩ Ω, ∀ l k, ContinuousAt (J l k) c) →
      (∀ i, ∀ c ∈ closure (O i) ∩ Ω, ‖c‖ ≤ R) →
      (∀ i, ∀ c ∈ closure (O i) ∩ Ω, ∑ l, ∑ k, ‖J l k c‖ ^ 2 ≤ S ∧ ∑ k, ‖J i k c - e i k‖ ^ 2 ≤ S) →
      -- (8.3)
      (∀ i, ∀ c ∈ frontier (O i) ∩ Ω, 3 ≤ ∑ k, ‖J i k c - e i k‖ ^ 2) →
      -- a large quotient is nearly attained well inside another chart
      (∀ i, ∀ c ∈ closure (O i) ∩ Ω, Ms < ‖Ξ i c‖ →
        ∃ l, c ∈ O l ∧ ∑ k, ‖J l k c - e l k‖ ^ 2 < 1 ∧ ‖Ξ i c‖ / Ms ≤ ‖Ξ l c‖) →
      ∀ i, ∀ c ∈ closure (O i) ∩ Ω, ‖Ξ i c‖ ≤ C := by
  classical
  have hlog : 0 < Real.log Ms := Real.log_pos hMs
  set β := Real.log Ms with hβ
  refine ⟨Ms * Real.exp (β * (S + R ^ 2)) * Real.exp (β * S), ?_⟩
  intro O Ω Ξ J e hO hΩ hQ hΞ hJ hJc hR hSb hb ht i₀ c₀ hc₀
  -- the weight
  let w : ι → ℂ → ℝ := fun i c =>
    β * ((∑ l, ∑ k, ‖J l k c‖ ^ 2) - ∑ k, ‖J i k c - e i k‖ ^ 2 + ‖c‖ ^ 2)
  let u : ι → ℂ → ℝ := fun i c => ‖Ξ i c‖ * Real.exp (w i c)
  have hucont : ∀ i, ContinuousOn (u i) (closure (O i) ∩ Ω) := by
    intro i c hc
    have hj := hJc i c hc
    refine ContinuousAt.continuousWithinAt ((hΞ i c hc).continuousAt.norm.mul
      (Real.continuous_exp.continuousAt.comp (ContinuousAt.mul continuousAt_const
        (ContinuousAt.add (ContinuousAt.sub ?_ ?_) (continuous_norm.continuousAt.pow 2)))))
    · exact tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun k _ => ((hj l k).norm.pow 2)
    · exact tendsto_finsetSum _ fun k _ => (((hj i k).sub continuousAt_const).norm.pow 2)
  -- a maximum over all charts
  obtain ⟨i, c, hc, hmax⟩ : ∃ i, ∃ c ∈ closure (O i) ∩ Ω, ∀ i', ∀ c' ∈ closure (O i') ∩ Ω,
      u i' c' ≤ u i c := by
    have hne : (Finset.univ.filter fun i => (closure (O i) ∩ Ω).Nonempty).Nonempty :=
      ⟨i₀, by simpa using ⟨c₀, hc₀⟩⟩
    choose! m hm1 hm2 using fun i (h : (closure (O i) ∩ Ω).Nonempty) =>
      (hQ i).exists_isMaxOn h (hucont i)
    obtain ⟨i, hi, him⟩ := Finset.exists_max_image _ (fun i => u i (m i)) hne
    have hi' := (Finset.mem_filter.1 hi).2
    refine ⟨i, m i, hm1 i hi', fun i' c' hc' => ?_⟩
    exact (hm2 i' ⟨c', hc'⟩ hc').trans (him i' (by simpa using ⟨c', hc'⟩))
  have hwle : ∀ i, ∀ c ∈ closure (O i) ∩ Ω, w i c ≤ β * (S + R ^ 2) := by
    intro i c hc
    refine mul_le_mul_of_nonneg_left ?_ hlog.le
    have h1 := (hSb i c hc).1
    have h2 : 0 ≤ ∑ k, ‖J i k c - e i k‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have h3 : ‖c‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR i c hc) 2
    linarith
  have hwge : ∀ i, ∀ c ∈ closure (O i) ∩ Ω, -(β * S) ≤ w i c := by
    intro i c hc
    have h1 := (hSb i c hc).2
    have h2 : 0 ≤ ∑ l, ∑ k, ‖J l k c‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have : β * (-S) ≤ w i c := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖c‖]) hlog.le
    linarith
  -- the quotient at the maximum is at most `Ms`
  have hsmall : ‖Ξ i c‖ ≤ Ms := by
    by_contra hbig
    push Not at hbig
    have hΞ0 : Ξ i c ≠ 0 := norm_pos_iff.1 (by linarith)
    by_cases hin : c ∈ O i
    · -- interior maximum
      have hnhds : O i ∩ Ω ∈ 𝓝 c := ((hO i).inter hΩ).mem_nhds ⟨hin, hc.2⟩
      -- the harmonic part `‖J i‖² - ‖J i - e i‖² = Re (2 conj e J) - ‖e‖²`
      let H : ℂ → ℂ := fun z => β * (2 * ∑ k, conj (e i k) * J i k z)
      let G : ℂ → ℂ := fun z => Ξ i z * Complex.exp (H z)
      let f : (Σ l : {l // l ≠ i}, n l) → ℂ → ℂ := fun k => J k.1 k.2
      have hsplit : ∀ z, w i z = (H z).re + β * (∑ k, ‖f k z‖ ^ 2 + ‖z‖ ^ 2)
          - β * ∑ k, ‖e i k‖ ^ 2 := by
        intro z
        have h1 : ∑ l, ∑ k, ‖J l k z‖ ^ 2 = ∑ k, ‖J i k z‖ ^ 2 + ∑ k, ‖f k z‖ ^ 2 := by
          rw [Fintype.sum_sigma, Fintype.sum_eq_add_sum_subtype_ne _ i]
        have h2 : ∑ k, ‖J i k z‖ ^ 2 = ∑ k, ‖e i k‖ ^ 2 + 2 * (∑ k, conj (e i k) * J i k z).re
            - 2 * ∑ k, ‖e i k‖ ^ 2 + ∑ k, ‖J i k z - e i k‖ ^ 2 := by
          rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq_expand (J i k z) (e i k), mul_sub, Complex.sub_re, mul_comm (conj (e i k)) (e i k),
            Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
          ring
        have h3 : (H z).re = β * (2 * (∑ k, conj (e i k) * J i k z).re) := by
          simp only [H]
          rw [Complex.re_ofReal_mul]
          congr 1
          rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
        simp only [w]; rw [h1, h2, h3]; ring
      have hG : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ G z := by
        filter_upwards [hnhds] with z hz
        have hz' : z ∈ closure (O i) ∩ Ω := ⟨subset_closure hz.1, hz.2⟩
        refine (hΞ i z hz').mul (DifferentiableAt.cexp (DifferentiableAt.const_mul
          (DifferentiableAt.const_mul ?_ _) _))
        exact DifferentiableAt.fun_sum fun k _ => (hJ i z hz i k).const_mul _
      have hf : ∀ k, ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ (f k) z := by
        intro k
        filter_upwards [hnhds] with z hz using hJ i z hz _ _
      refine no_local_max (β := β) hlog hG hf (mul_ne_zero hΞ0 (Complex.exp_ne_zero _)) ?_
      filter_upwards [hnhds] with z hz
      have hz' : z ∈ closure (O i) ∩ Ω := ⟨subset_closure hz.1, hz.2⟩
      have := hmax i z hz'
      have hrew : ∀ z, ‖G z‖ * Real.exp (β * (∑ k, ‖f k z‖ ^ 2 + ‖z‖ ^ 2))
          = u i z * Real.exp (β * ∑ k, ‖e i k‖ ^ 2) := by
        intro z
        simp only [G, u]
        rw [norm_mul, Complex.norm_exp, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
            hsplit]
        congr 2; ring
      simp only [hrew]
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    · -- boundary maximum: another chart has a larger value
      have hfr : c ∈ frontier (O i) ∩ Ω := by
        refine ⟨?_, hc.2⟩
        rw [(hO i).frontier_eq]; exact ⟨hc.1, hin⟩
      obtain ⟨l, hl, hl1, hl2⟩ := ht i c hc hbig
      have h3 := hb i c hfr
      have hlc : c ∈ closure (O l) ∩ Ω := ⟨subset_closure hl, hc.2⟩
      have hw : w i c + 2 * β < w l c := by
        simp only [w]; nlinarith
      have hcon := hmax l c hlc
      have : u i c < u l c := by
        have hpos : 0 < ‖Ξ i c‖ := norm_pos_iff.2 hΞ0
        calc u i c = ‖Ξ i c‖ / Ms * Real.exp (w i c + β) := by
              rw [Real.exp_add, hβ, Real.exp_log (by linarith)]
              simp only [u]; field_simp
          _ < ‖Ξ i c‖ / Ms * Real.exp (w l c) :=
              mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) (by positivity)
          _ ≤ u l c := mul_le_mul_of_nonneg_right hl2 (Real.exp_pos _).le
      linarith
  -- conclusion
  have h1 := hmax i₀ c₀ hc₀
  have h2 : u i c ≤ Ms * Real.exp (β * (S + R ^ 2)) :=
    mul_le_mul hsmall (Real.exp_le_exp.2 (hwle i c hc)) (Real.exp_pos _).le (by linarith)
  have h3 : ‖Ξ i₀ c₀‖ * Real.exp (-(β * S)) ≤ u i₀ c₀ :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hwge i₀ c₀ hc₀)) (norm_nonneg _)
  have h4 : ‖Ξ i₀ c₀‖ = ‖Ξ i₀ c₀‖ * Real.exp (-(β * S)) * Real.exp (β * S) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  rw [h4]
  exact mul_le_mul_of_nonneg_right (h3.trans (h1.trans h2)) (Real.exp_pos _).le

end MLC.Quot
