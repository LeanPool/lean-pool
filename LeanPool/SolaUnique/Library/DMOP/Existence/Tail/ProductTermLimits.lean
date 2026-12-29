/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Classical.Vitali.Strong
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ApproximateData
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ProductIdentity
public import LeanPool.SolaUnique.Library.Common.Sobolev.CarrierMeasures
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergySolutions
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.ScalarComposition
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation

/-!
# Flux, derivative, and singular terms

Use Vitali convergence and weak compactness for the flux and derivative
terms. Narrow convergence and concentration give the singular terms.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

/-- Under the growth bound `|a(x, ξ)| ≤ Λ (k₀(x) + |ξ|^{p-1})`, `k₀ ∈ Lᵖ'`, the flux
`|a(x, DT)|` of every `T ∈ W^{1,p}(Ω)` lies in `Lᵖ'`. -/
theorem DE1_memLp_flux {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    (hp : 1 < p) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    (T : SobolevSpace Ω p) :
    MemLp (fun x => len (a x (WithLp.ofLp (T.grad x)))) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have hp1 : 0 < p - 1 := by linarith
  have hAm : AEStronglyMeasurable (fun x => a x (WithLp.ofLp (T.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_caratheodory_comp ha ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable T.grad))
  have hpow : MemLp (fun x => ‖T.grad x‖ ^ (p - 1)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have h := (Lp.memLp T.grad).norm_rpow_div (q := ENNReal.ofReal (p - 1))
      (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp1.le, ← ENNReal.ofReal_div_of_pos hp1] at h
    exact h
  have hbd : MemLp (fun x => Λ * (k₀ x + ‖T.grad x‖ ^ (p - 1))) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := (hk₀.add hpow).const_mul Λ
  refine hbd.of_le (DE1_continuous_len.comp_aestronglyMeasurable hAm) ?_
  filter_upwards [hgrow] with x hx
  have h1 : len (a x (WithLp.ofLp (T.grad x))) ≤ Λ * (k₀ x + ‖T.grad x‖ ^ (p - 1)) := by
    rw [norm_ofLp_eq_len]
    exact hx.2 _
  exact (norm_len _).trans_le (h1.trans (Real.le_norm_self _))

/-- The dot product is homogeneous in its first slot. -/
theorem DE1_dot_smul_left {n : ℕ} (ξ η : Fin n → ℝ) (c : ℝ) : dot (c • ξ) η = c * dot ξ η := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The frozen length is absolutely homogeneous. -/
theorem DE1_len_smul {n : ℕ} (c : ℝ) (ξ : Fin n → ℝ) : len (c • ξ) = |c| * len ξ := by
  rw [← norm_toLp_eq_len, ← norm_toLp_eq_len, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-- The frozen length is subadditive on differences. -/
theorem DE1_len_sub_le {n : ℕ} (ξ η : Fin n → ℝ) : len (ξ - η) ≤ len ξ + len η := by
  rw [← norm_toLp_eq_len, ← norm_toLp_eq_len, ← norm_toLp_eq_len, WithLp.toLp_sub]
  exact norm_sub_le _ _

/-- The flux term of the product identities passes to the limit (Vitali). If `w_j → u` and
`Dw_j → G` a.e., the truncations of `w_j` satisfy `‖D T_k w_j‖ₚ^p ≤ C k`,
`|a(x, ξ)| ≤ Λ (k₀(x) + |ξ|^{p-1})` with `k₀ ∈ Lᵖ'`, `h` is bounded and continuous and
`Dφ ∈ L^r`, `r > n`, then `h(u) a(x, G)·Dφ` is integrable and
`∫ h(w_j) a(x, Dw_j)·Dφ → ∫ h(u) a(x, G)·Dφ`: the fields `h(w_j) a(x, Dw_j)` are bounded in
`L^{r₀}` for an `r₀ < n/(n-1)` by the uniform moments (`DE1_moments_bound`), so they converge in
`Lˢ`, `r' < s < r₀` by Vitali’s theorem, and Hölder pairs them with `Dφ ∈ L^{s'}`. -/
theorem DE1_tendsto_flux {n : ℕ} (hn : 2 ≤ n) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ)) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} (hΛ : 0 < Λ) {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ)))) (hgrow
    : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧ ∀ z : Fin n → ℝ, len (a x z) ≤ Λ *
    (k₀ x + len z ^ (p - 1))) {w : ℕ → SobolevSpace Ω p} {C : ℝ} (hC : ∀ j (k : ℝ) (hk : 0 < k), ∃
    v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧ v.value
    =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧ ⇑v.grad
    =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
    (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧ ‖v.grad‖ ^ p ≤ C * k)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} (hu : ∀ᵐ x
    ∂(volume.restrict (Ω : Set (Fin n → ℝ))), Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), Tendsto
    (fun j => WithLp.ofLp ((w j).grad x)) atTop (𝓝 (G x))) {h : ℝ → ℝ} (hh : Continuous h)
    {Ch : ℝ} (hCh : ∀ t, |h t| ≤ Ch) {r : ℝ} (hr : (n : ℝ) < r) {Gφ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hGφ : MemLp Gφ (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ)))) : Integrable
    (fun x => h (u x) * dot (a x (G x)) (Gφ x)) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧ Tendsto
    (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), h ((w j).value x) * dot
    (a x (WithLp.ofLp ((w j).grad x))) (Gφ x)) atTop
    (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), h (u x) * dot (a x (G x)) (Gφ x))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hr1 : (0 : ℝ) < r - 1 := by linarith
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hCh0 : 0 ≤ Ch := (abs_nonneg _).trans (hCh 0)
  -- the exponents `r' < s < r₀ < n/(n-1) ≤ p'`
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (n : ℝ) / ((n : ℝ) - 1) := ⟨_, rfl⟩
  obtain ⟨rc, hrc⟩ : ∃ rc : ℝ, rc = r / (r - 1) := ⟨_, rfl⟩
  have hrcq : rc < q := by
    rw [hrc, hq, div_lt_div_iff₀ hr1 hn1]
    nlinarith
  have hrc1 : 1 < rc := by
    rw [hrc, lt_div_iff₀ hr1]
    linarith
  have hqp : q ≤ p / (p - 1) := by
    rw [hq, div_le_div_iff₀ hn1 hp1]
    nlinarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (rc + q) / 2 := ⟨_, rfl⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = (s + q) / 2 := ⟨_, rfl⟩
  have hrcs : rc < s := by rw [hs]; linarith
  have hsr₀ : s < r₀ := by rw [hr₀, hs]; linarith
  have hr₀q : r₀ < q := by rw [hr₀, hs]; linarith
  have hs1 : 1 < s := by linarith
  have hr₀1 : 1 < r₀ := by linarith
  have hs0 : 0 < s := by linarith
  have hr₀0 : 0 < r₀ := by linarith
  -- the uniform moment bound at `r₀`
  obtain ⟨B, hB, hbound⟩ := DE1_moments_bound hn hΩ hp hpn hC r₀ hr₀1.le (hq ▸ hr₀q)
  -- the fields `F_j = h(w_j) a(x, Dw_j)` and `F = h(u) a(x, G)`
  have hDw : ∀ j, AEStronglyMeasurable (fun x => WithLp.ofLp ((w j).grad x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hmeas : ∀ j, AEStronglyMeasurable
      (fun x => h ((w j).value x) • a x (WithLp.ofLp ((w j).grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    (hh.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).smul
        (aestronglyMeasurable_caratheodory_comp ha (hDw j))
  have hc : TendstoInMeasure (volume.restrict (Ω : Set (Fin n → ℝ)))
      (fun j x => h ((w j).value x) • a x (WithLp.ofLp ((w j).grad x))) atTop
      (fun x => h (u x) • a x (G x)) := by
    refine tendstoInMeasure_of_tendsto_ae hmeas ?_
    filter_upwards [hu, hG, ha.2] with x h1 h2 h3
    exact ((hh.tendsto _).comp h1).smul ((h3.tendsto _).comp h2)
  -- the uniform `L^{r₀}` bound
  have hk₀r : MemLp k₀ (ENNReal.ofReal r₀) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hk₀.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
  have hpowm : ∀ j, AEStronglyMeasurable (fun x => len (WithLp.ofLp ((w j).grad x)) ^ (p - 1))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    (DE1_continuous_len.rpow_const fun _ => Or.inr hp1.le).comp_aestronglyMeasurable (hDw j)
  have hpowb : ∀ j, eLpNorm (fun x => len (WithLp.ofLp ((w j).grad x)) ^ (p - 1))
      (ENNReal.ofReal r₀) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ B ^ (1 / r₀) := by
    intro j
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr₀0).ne'
      ENNReal.ofReal_ne_top (hpowm j), ENNReal.toReal_ofReal hr₀0.le]
    refine ENNReal.rpow_le_rpow (le_trans (le_of_eq ?_) (hbound j)) (by positivity)
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (len_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (len_nonneg _) _) hr₀0.le,
      ← Real.rpow_mul (len_nonneg _)]
  obtain ⟨E, hEd⟩ : ∃ E : ENNReal, E = ‖Ch * Λ‖ₑ * eLpNorm k₀ (ENNReal.ofReal r₀)
      (volume.restrict (Ω : Set (Fin n → ℝ))) + ‖Ch * Λ‖ₑ * B ^ (1 / r₀) := ⟨_, rfl⟩
  have hE : E ≠ ⊤ := by
    rw [hEd]
    have h1 := hk₀r.eLpNorm_ne_top
    have h2 : B ^ (1 / r₀) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hB
    finiteness
  have hb : ∀ j, eLpNorm (fun x => len (h ((w j).value x) • a x (WithLp.ofLp ((w j).grad x))))
      (ENNReal.ofReal r₀) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ (E.toNNReal : ENNReal) := by
    intro j
    rw [ENNReal.coe_toNNReal hE, hEd]
    have hpt : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        ‖len (h ((w j).value x) • a x (WithLp.ofLp ((w j).grad x)))‖ ≤
          ‖Ch * Λ * k₀ x + Ch * Λ * len (WithLp.ofLp ((w j).grad x)) ^ (p - 1)‖ := by
      filter_upwards [hgrow] with x hx
      have h0 : 0 ≤ Ch * Λ * k₀ x + Ch * Λ * len (WithLp.ofLp ((w j).grad x)) ^ (p - 1) := by
        have := Real.rpow_nonneg (len_nonneg (WithLp.ofLp ((w j).grad x))) (p - 1)
        have := hx.1
        have : 0 ≤ Ch * Λ := mul_nonneg hCh0 hΛ.le
        positivity
      rw [norm_len, Real.norm_of_nonneg h0, DE1_len_smul]
      calc |h ((w j).value x)| * len (a x (WithLp.ofLp ((w j).grad x)))
          ≤ Ch * (Λ * (k₀ x + len (WithLp.ofLp ((w j).grad x)) ^ (p - 1))) :=
            mul_le_mul (hCh _) (hx.2 _) (len_nonneg _) hCh0
        _ = _ := by ring
    refine (eLpNorm_mono_ae (DE1_continuous_len.comp_aestronglyMeasurable (hmeas j)) hpt).trans
      ((eLpNorm_add_le (f := fun x => Ch * Λ * k₀ x)
        (g := fun x => Ch * Λ * len (WithLp.ofLp ((w j).grad x)) ^ (p - 1))
        (ENNReal.one_le_ofReal.2 hr₀1.le)).trans ?_)
    have e1 : eLpNorm (fun x => Ch * Λ * k₀ x) (ENNReal.ofReal r₀)
        (volume.restrict (Ω : Set (Fin n → ℝ))) = ‖Ch * Λ‖ₑ * eLpNorm k₀ (ENNReal.ofReal r₀)
          (volume.restrict (Ω : Set (Fin n → ℝ))) := eLpNorm_const_smul (Ch * Λ) k₀ _ _
    have e2 : eLpNorm (fun x => Ch * Λ * len (WithLp.ofLp ((w j).grad x)) ^ (p - 1))
        (ENNReal.ofReal r₀) (volume.restrict (Ω : Set (Fin n → ℝ))) =
        ‖Ch * Λ‖ₑ * eLpNorm (fun x => len (WithLp.ofLp ((w j).grad x)) ^ (p - 1))
          (ENNReal.ofReal r₀) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      eLpNorm_const_smul (Ch * Λ) (fun x => len (WithLp.ofLp ((w j).grad x)) ^ (p - 1)) _ _
    rw [e1, e2]
    exact add_le_add le_rfl (mul_le_mul' le_rfl (hpowb j))
  -- convergence in `Lˢ` by Vitali’s theorem
  obtain ⟨hFj, ⟨-, hFs⟩, hlim⟩ := vec_vitali_below_exponent Ω.isOpen.measurableSet.nullMeasurableSet
    (measure_lt_top _ _) _ _ hmeas hc r₀ hr₀1 E.toNNReal hb s hs1.le hsr₀
  -- `|Dφ| ∈ L^{s'}`
  have hss : s.HolderConjugate (s / (s - 1)) := Real.HolderConjugate.conjExponent hs1
  have : (ENNReal.ofReal s).HolderConjugate (ENNReal.ofReal (s / (s - 1))) := hss.ennrealOfReal
  have hs'r : s / (s - 1) ≤ r := by
    have hs10 : 0 < s - 1 := by linarith
    rw [div_le_iff₀ hs10]
    have h1 : r / (r - 1) < s := hrc ▸ hrcs
    rw [div_lt_iff₀ hr1] at h1
    nlinarith
  have hGφl : MemLp (fun x => len (Gφ x)) (ENNReal.ofReal (s / (s - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have hE' := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp' hGφ
    exact (hE'.norm.ae_eq (Eventually.of_forall fun x => norm_ofLp_eq_len _)).mono_exponent
      (ENNReal.ofReal_le_ofReal hs'r)
  have hGφm : AEStronglyMeasurable Gφ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hGφ.aestronglyMeasurable
  -- integrability of the pairings
  have hint : ∀ {V : (Fin n → ℝ) → (Fin n → ℝ)},
      AEStronglyMeasurable V (volume.restrict (Ω : Set (Fin n → ℝ))) →
      MemLp (fun x => len (V x)) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) →
      Integrable (fun x => dot (V x) (Gφ x)) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    intro V hVm hV
    refine (hV.integrable_mul hGφl).mono' (continuous_dot.comp_aestronglyMeasurable
      (hVm.prodMk hGφm)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_dot_le _ _
  have hFm : AEStronglyMeasurable (fun x => h (u x) • a x (G x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := hc.aestronglyMeasurable hmeas
  have hI : Integrable (fun x => dot (h (u x) • a x (G x)) (Gφ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := hint hFm hFs
  have hIj : ∀ j, Integrable (fun x => dot (h ((w j).value x) • a x (WithLp.ofLp ((w j).grad x)))
      (Gφ x)) (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => hint (hmeas j) (hFj j).2
  have e : ∀ (c : ℝ) (ξ η : Fin n → ℝ), c * dot ξ η = dot (c • ξ) η := fun c ξ η =>
    (DE1_dot_smul_left ξ η c).symm
  simp only [e]
  refine ⟨hI, ?_⟩
  -- Hölder against `Dφ`
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = (∫ x in (Ω : Set (Fin n → ℝ)), len (Gφ x) ^ (s / (s - 1))) ^
      (1 / (s / (s - 1))) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hKd]
    exact Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (len_nonneg _) _) _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim' : Tendsto (fun j => (eLpNorm (fun x => len (h ((w j).value x) •
      a x (WithLp.ofLp ((w j).grad x)) - h (u x) • a x (G x))) (ENNReal.ofReal s)
      (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal * K) atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).mul_const K
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) hlim'
  have hDm : AEStronglyMeasurable (fun x => h ((w j).value x) •
      a x (WithLp.ofLp ((w j).grad x)) - h (u x) • a x (G x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := (hmeas j).sub hFm
  have hDl : MemLp (fun x => len (h ((w j).value x) • a x (WithLp.ofLp ((w j).grad x)) -
      h (u x) • a x (G x))) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine ((hFj j).2.add hFs).of_le (DE1_continuous_len.comp_aestronglyMeasurable hDm)
      (Eventually.of_forall fun x => ?_)
    rw [norm_len]
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (add_nonneg (len_nonneg _) (len_nonneg _))]
    exact DE1_len_sub_le _ _
  rw [← integral_sub (hIj j) hI]
  calc ‖∫ x in (Ω : Set (Fin n → ℝ)), (dot (h ((w j).value x) • a x (WithLp.ofLp ((w j).grad x)))
          (Gφ x) - dot (h (u x) • a x (G x)) (Gφ x))‖
      ≤ ∫ x in (Ω : Set (Fin n → ℝ)), len (h ((w j).value x) • a x (WithLp.ofLp ((w j).grad x)) -
          h (u x) • a x (G x)) * len (Gφ x) := by
        refine norm_integral_le_of_norm_le (hDl.integrable_mul hGφl)
          (Eventually.of_forall fun x => ?_)
        rw [← dot_sub_left, Real.norm_eq_abs]
        exact abs_dot_le _ _
    _ ≤ (∫ x in (Ω : Set (Fin n → ℝ)), len (h ((w j).value x) •
          a x (WithLp.ofLp ((w j).grad x)) - h (u x) • a x (G x)) ^ s) ^ (1 / s) * K := by
        rw [hKd]
        exact integral_mul_le_Lp_mul_Lq_of_nonneg hss (Eventually.of_forall fun x => len_nonneg _)
          (Eventually.of_forall fun x => len_nonneg _) hDl hGφl
    _ = _ := by
        congr 1
        rw [hDl.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hs0).ne' ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hs0.le, ENNReal.toReal_ofReal (Real.rpow_nonneg
            (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _), one_div]
        simp only [norm_len]

/-- The energy integrand of the limit is integrable: `h'(u)` vanishes off `{|u| < M}`, where `G`
is the gradient of `T_M u ∈ W^{1,p}(Ω)`, so `|h'(u) φ a(x, G)·G| ≤ L ‖φ‖_∞ |a(x, DT_M u)| |DT_M u|`
with `|a(x, DT_M u)| ∈ Lᵖ'` (`DE1_memLp_flux`). -/
theorem DE1_integrable_energy {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    (hp : 1 < p) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsCaratheodory Ω a) {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hum : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hGm : AEStronglyMeasurable G (volume.restrict (Ω : Set (Fin n → ℝ))))
    {M : ℝ} (V : SobolevSpace Ω p)
    (hVg : (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < M}.indicator G)
    {h : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L h)
    (hhM : ∀ t, M ≤ t → h t = h M) (hhm : ∀ t, t ≤ -M → h t = h (-M))
    {φ : (Fin n → ℝ) → ℝ} (hφb : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    Integrable (fun x => deriv h (u x) * φ x * dot (a x (G x)) (G x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    hpq.ennrealOfReal
  obtain ⟨Cφ, hCφ0, hCφ⟩ : ∃ Cφ : ℝ, 0 ≤ Cφ ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |φ x| ≤ Cφ :=
    ⟨_, lpNorm_nonneg, (ae_le_lpNorm_exponent_top hφb).mono fun x hx => by
      rwa [Real.norm_eq_abs] at hx⟩
  have hA := DE1_memLp_flux hp ha hk₀ hgrow V
  have hgV : MemLp (fun x => ‖V.grad x‖) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := (Lp.memLp V.grad).norm
  refine ((hA.integrable_mul hgV).const_mul (L * Cφ)).mono' ?_ ?_
  · exact (((measurable_deriv h).comp_aemeasurable hum).aestronglyMeasurable.mul
      hφb.aestronglyMeasurable).mul
      (continuous_dot.comp_aestronglyMeasurable ((aestronglyMeasurable_caratheodory_comp ha
          hGm).prodMk hGm))
  · filter_upwards [hCφ, hVg] with x hx hxV
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hux : |u x| < M
    · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < M} from hux)] at hxV
      have h1 : |deriv h (u x)| ≤ L := by
        rw [← Real.norm_eq_abs]
        exact norm_deriv_le_of_lipschitz hL
      have h2 : |dot (a x (G x)) (G x)| ≤ len (a x (WithLp.ofLp (V.grad x))) * ‖V.grad x‖ := by
        rw [norm_ofLp_eq_len, hxV]
        exact abs_dot_le _ _
      exact mul_le_mul (mul_le_mul h1 hx (abs_nonneg _) L.val_nonneg) h2 (abs_nonneg _)
        (mul_nonneg L.val_nonneg hCφ0)
    · rw [deriv_eq_zero_of_constOutside hhM hhm (not_lt.1 hux), abs_zero, zero_mul, zero_mul]
      exact mul_nonneg (mul_nonneg L.val_nonneg hCφ0)
        (mul_nonneg (len_nonneg _) (norm_nonneg _))

/-- Pairings `∫ A·Dz_j`, `|A| ∈ Lᵖ'`, converge along a bounded sequence `z_j` in `W^{1,p}_0(Ω)`
whose values are uniformly bounded and converge a.e. to the value of `Z ∈ W^{1,p}_0(Ω)`: every
subsequence has a weakly convergent subsequence by reflexivity, whose limit has the value of `Z`
(dominated convergence on indicator functionals), hence its gradient (the truncation
representative theorem). -/
theorem DE1_tendsto_grad_pairing {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {A : (Fin n → ℝ) → (Fin n → ℝ)}
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hA : MemLp (fun x => len (A x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (z : ℕ → SobolevSpace Ω p) (hz0 : ∀ j, z j ∈ zeroTraceSubspace Ω p)
    (Z : SobolevSpace Ω p) {K c : ℝ} (hK : ∀ j, ‖z j‖ ≤ K)
    (hc : ∀ j, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |(z j).value x| ≤ c)
    (hlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (z j).value x) atTop (𝓝 (Z.value x))) :
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp ((z j).grad x)))
      atTop (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp (Z.grad x)))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  obtain ⟨ℓ, hℓ⟩ := exists_dual_of_vectorField hp A hAm hA
  let iN : NormedAddCommGroup (zeroTraceSubspace Ω p) := inferInstance
  let iS : NormedSpace ℝ (zeroTraceSubspace Ω p) := inferInstance
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨V0, σ, hσ, hweak⟩ := exists_weakly_convergent_subseq (reflexive_w1pZero Ω p hp)
    (fun m => (⟨z (ns m), hz0 (ns m)⟩ : zeroTraceSubspace Ω p)) ⟨K, fun m => hK (ns m)⟩
  refine ⟨σ, ?_⟩
  -- the weak limit has the value of `Z`
  have hval : (V0 : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] Z.value := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun B _ _ => ((Lp.memLp (V0 : SobolevSpace Ω p).value).integrable
        (ENNReal.one_le_ofReal.2 hp1)).integrableOn)
      (fun B _ _ => ((Lp.memLp Z.value).integrable (ENNReal.one_le_ofReal.2 hp1)).integrableOn)
      fun B hB _ => ?_
    have hind : MemLp (B.indicator fun _ => (1 : ℝ)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (memLp_top_of_bound (measurable_const.indicator hB).aestronglyMeasurable 1
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ B <;> simp [hx])).mono_exponent le_top
    have hsint : ∀ f : (Fin n → ℝ) → ℝ,
        ∫ x in (Ω : Set (Fin n → ℝ)), B.indicator (fun _ => (1 : ℝ)) x * f x =
          ∫ x in B, f x ∂(volume.restrict (Ω : Set (Fin n → ℝ))) := fun f => by
      rw [← integral_indicator hB]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ B <;> simp [hx]
    obtain ⟨ℓB, hℓB⟩ := DE1_exists_dual_value hp _ hind
    have h1 : Tendsto (fun m => ∫ x in B, (z (ns (σ m))).value x
        ∂(volume.restrict (Ω : Set (Fin n → ℝ)))) atTop
        (𝓝 (∫ x in B, (V0 : SobolevSpace Ω p).value x
          ∂(volume.restrict (Ω : Set (Fin n → ℝ))))) := by
      rw [← hsint, (hℓB V0).2]
      exact (hweak ℓB).congr fun m => by
        rw [← hsint, (hℓB ⟨z (ns (σ m)), hz0 (ns (σ m))⟩).2]
    have h2 : Tendsto (fun m => ∫ x in B, (z (ns (σ m))).value x
        ∂(volume.restrict (Ω : Set (Fin n → ℝ)))) atTop
        (𝓝 (∫ x in B, Z.value x ∂(volume.restrict (Ω : Set (Fin n → ℝ))))) :=
      tendsto_integral_of_dominated_convergence (fun _ => c)
        (fun m => (Lp.aestronglyMeasurable _).restrict) (integrable_const c)
        (fun m => ae_restrict_of_ae ((hc (ns (σ m))).mono fun x hx => by
          rwa [Real.norm_eq_abs]))
        (ae_restrict_of_ae (hlim.mono fun x hx => hx.comp (hns.comp hσ.tendsto_atTop)))
    exact tendsto_nhds_unique h1 h2
  have hgr := sobolev_ofLp_grad_ae_eq hval
  have e : ℓ V0 = ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp (Z.grad x)) := by
    rw [← (hℓ V0).2]
    exact integral_congr_ae (hgr.mono fun x hx => by
      simp only at hx ⊢
      rw [hx])
  have h3 := hweak ℓ
  rw [e] at h3
  exact h3.congr fun m => ((hℓ _).2).symm

/-- The limit of the term `∫ g·φ h'(w_j) Dw_j` of the approximate product identities. With
`h̃ = h - h(0)` and `v_j = T_M w_j`, `φ h'(w_j) Dw_j = D(h̃(v_j) φ) - h̃(v_j) Dφ`. The elements
`h̃(v_j) φ ∈ W^{1,p}_0(Ω)` are bounded (`‖DT_M w_j‖ₚ^p ≤ C M`), with values converging a.e. to
`h̃(T_M u) φ` (`DE1_tendsto_grad_pairing`), and the second term converges by dominated
convergence. -/
theorem DE1_tendsto_dot_deriv {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {w : ℕ → SobolevSpace Ω p} {M : ℝ} (hM : 0 < M) {C : ℝ}
    (hC : ∀ j, ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc M hM ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < M then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * M)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    (V : SobolevSpace Ω p) (hV0 : V ∈ zeroTraceSubspace Ω p)
    (hVv : V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc M hM (u x)))
    (hVg : (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < M}.indicator G)
    {φ : (Fin n → ℝ) → ℝ} {Gφ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : MemSobolev Ω p Fact.out φ Gφ)
    (hφb : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    {h : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L h)
    (hhM : ∀ t, M ≤ t → h t = h M) (hhm : ∀ t, t ≤ -M → h t = h (-M)) :
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (g x) (φ x • (deriv h ((w j).value x) • WithLp.ofLp ((w j).grad x)))) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (φ x • (deriv h (u x) • G x)))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  obtain ⟨Cφ, hCφ0, hCφ⟩ : ∃ Cφ : ℝ, 0 ≤ Cφ ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |φ x| ≤ Cφ :=
    ⟨_, lpNorm_nonneg, (ae_le_lpNorm_exponent_top hφb).mono fun x hx => by
      rwa [Real.norm_eq_abs] at hx⟩
  -- `h̃ = h - h(0)`
  obtain ⟨h', hh'⟩ : ∃ h' : ℝ → ℝ, h' = fun t => h t - h 0 := ⟨_, rfl⟩
  have hL' : LipschitzWith L h' := LipschitzWith.of_dist_le_mul fun s t => by
    rw [hh', dist_sub_right]
    exact hL.dist_le_mul s t
  have h'0 : h' 0 = 0 := by
    rw [hh']
    exact sub_self _
  have hb : ∀ t, |h' t| ≤ L * M := fun t => by
    have e1 := hL.dist_le_mul (trunc M hM t) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, comp_trunc_eq_of_constOutside hM hhM hhm] at e1
    rw [hh']
    exact e1.trans (mul_le_mul_of_nonneg_left (abs_trunc_le_both M hM t).2 L.val_nonneg)
  have hLM : (0 : ℝ) ≤ L * M := mul_nonneg L.val_nonneg hM.le
  have hd' : ∀ t, deriv h' t = deriv h t := fun t => by
    rw [hh']
    exact deriv_sub_const _
  -- the truncations `v_j = T_M w_j`
  choose v hv0 hvv hvg hvb using hC
  -- the elements `h̃(v_j) φ` and `h̃(T_M u) φ` of `W^{1,p}_0(Ω)` with their gradients
  have hjet : ∀ y : SobolevSpace Ω p, y ∈ zeroTraceSubspace Ω p → ∃ z : SobolevSpace Ω p,
      z ∈ zeroTraceSubspace Ω p ∧
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h' (y.value x) * φ x) ∧
      (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => h' (y.value x) • Gφ x +
          φ x • (deriv h' (y.value x) • WithLp.ofLp (y.grad x))) := by
    intro y hy
    obtain ⟨z, hz0, hzv⟩ := DE1_comp_mul_mem_zero hΩ hp hL' h'0 hb hφ hφb y hy
    obtain ⟨Z, hZv, hZg⟩ := DE1_comp_mul_jet hΩ hL' hb hφ hφb y
    exact ⟨z, hz0, hzv, (sobolev_ofLp_grad_ae_eq (hzv.trans hZv.symm)).trans hZg⟩
  choose H hH0 hHv hHg using fun j => hjet (v j) (hv0 j)
  obtain ⟨H0, -, hH0v, hH0g⟩ := hjet V hV0
  -- `φ h'(w_j) Dw_j = D(h̃(v_j) φ) - h̃(v_j) Dφ`
  have hid : ∀ j, (fun x => dot (g x) (φ x • (deriv h ((w j).value x) •
      WithLp.ofLp ((w j).grad x)))) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => dot (g x) (WithLp.ofLp ((H j).grad x)) -
        dot (g x) (h' ((v j).value x) • Gφ x)) := by
    intro j
    filter_upwards [hHg j, hvv j, hvg j] with x h1 h2 h3
    rw [h1, dot_add_right, add_sub_cancel_left, hd', h2]
    have h3' : WithLp.ofLp ((v j).grad x) =
        if |(w j).value x| < M then WithLp.ofLp ((w j).grad x) else 0 := by
      rw [h3]
      split_ifs <;> rfl
    rw [h3']
    split_ifs with hw
    · rw [DE1_trunc_of_abs_le hM hw.le]
    · rw [deriv_eq_zero_of_constOutside hhM hhm (not_lt.1 hw)]
      simp only [smul_zero, zero_smul]
  -- the pairing with `D(h̃(v_j) φ)` (weak compactness)
  obtain ⟨c₁, c₂, hnorm⟩ := DE1_comp_mul_norm_le hΩ hL' hb hφ hφb
  have hgv : ∀ j, ‖(v j).grad‖ ≤ max 1 (C * M) := fun j => by
    by_cases hle : ‖(v j).grad‖ ≤ 1
    · exact hle.trans (le_max_left _ _)
    · have h1 : (1 : ℝ) ≤ ‖(v j).grad‖ := (not_le.1 hle).le
      have h2 : ‖(v j).grad‖ ≤ ‖(v j).grad‖ ^ p := by
        calc ‖(v j).grad‖ = ‖(v j).grad‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ‖(v j).grad‖ ^ p := Real.rpow_le_rpow_of_exponent_le h1 hp1
      exact (h2.trans (hvb j)).trans (le_max_right _ _)
  have hK : ∀ j, ‖H j‖ ≤ c₁ + |c₂| * max 1 (C * M) := fun j => by
    refine (hnorm (v j) (H j) (hHv j) (hHg j)).trans ?_
    have h1 : c₂ * ‖(v j).grad‖ ≤ |c₂| * ‖(v j).grad‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    have h2 : |c₂| * ‖(v j).grad‖ ≤ |c₂| * max 1 (C * M) :=
      mul_le_mul_of_nonneg_left (hgv j) (abs_nonneg _)
    linarith
  have hc : ∀ j, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |(H j).value x| ≤ L * M * Cφ :=
    fun j => by
      filter_upwards [hHv j, hCφ] with x h1 h2
      rw [h1, abs_mul]
      exact mul_le_mul (hb _) h2 (abs_nonneg _) hLM
  have hvl : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (v j).value x) atTop (𝓝 (V.value x)) := by
    filter_upwards [hu, hVv, ae_all_iff.2 hvv] with x h1 h2 h3
    rw [h2]
    simp only [h3]
    exact ((continuous_trunc M hM).tendsto _).comp h1
  have hlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (H j).value x) atTop (𝓝 (H0.value x)) := by
    filter_upwards [hvl, hH0v, ae_all_iff.2 hHv] with x h1 h2 h3
    rw [h2]
    simp only [h3]
    exact ((hL'.continuous.tendsto _).comp h1).mul tendsto_const_nhds
  have hgl : MemLp (fun x => len (g x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have hE' := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp' hg
    exact hE'.norm.ae_eq (Eventually.of_forall fun x => norm_ofLp_eq_len _)
  have hP := DE1_tendsto_grad_pairing hΩ hp hg.aestronglyMeasurable hgl H hH0 H0 hK hc hlim
  -- the term `h̃(v_j) Dφ` (dominated convergence)
  have hGφp : ∀ y : SobolevSpace Ω p, MemLp (fun x => h' (y.value x) • Gφ x) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun y => by
    refine (hφ.2.1.const_smul ((L : ℝ) * M)).of_le ?_ (Eventually.of_forall fun x => ?_)
    · exact (hL'.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).smul
        hφ.2.1.aestronglyMeasurable
    · simp only [Pi.smul_apply, norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hLM]
      exact hb _
  have hQ : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (h' ((v j).value x) • Gφ x))
      atTop (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (h' (V.value x) • Gφ x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => L * M * |dot (g x) (Gφ x)|)
      (fun j => (DE1_integrable_dot hp hg (hGφp (v j))).aestronglyMeasurable)
      ((DE1_integrable_dot hp hg hφ.2.1).abs.const_mul _) (fun j => ?_) ?_
    · refine Eventually.of_forall fun x => ?_
      rw [dot_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
    · filter_upwards [hvl] with x h1
      simp only [dot_smul]
      exact ((hL'.continuous.tendsto _).comp h1).mul tendsto_const_nhds
  -- assembly
  have hIH : ∀ y : SobolevSpace Ω p, Integrable (fun x => dot (g x) (WithLp.ofLp (y.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun y =>
    DE1_integrable_dot hp hg (memSobolev_of_sobolevSpace y).2.1
  have hseq : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (φ x • (deriv h ((w j).value x) •
      WithLp.ofLp ((w j).grad x))) =
      (∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp ((H j).grad x))) -
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (h' ((v j).value x) • Gφ x) := fun j => by
    rw [integral_congr_ae (hid j), integral_sub (hIH (H j))
      (DE1_integrable_dot hp hg (hGφp (v j)))]
  have hlimit : (∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (H0.grad x))) -
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (h' (V.value x) • Gφ x) =
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (φ x • (deriv h (u x) • G x)) := by
    rw [← integral_sub (hIH H0) (DE1_integrable_dot hp hg (hGφp V))]
    refine integral_congr_ae ?_
    filter_upwards [hH0g, hVv, hVg] with x h1 h2 h3
    rw [h1, dot_add_right, add_sub_cancel_left, hd', h2, h3]
    by_cases hux : |u x| < M
    · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < M} from hux),
        DE1_trunc_of_abs_le hM hux.le]
    · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < M} from hux),
        deriv_eq_zero_of_constOutside hhM hhm (not_lt.1 hux)]
      simp only [smul_zero, zero_smul]
  rw [← hlimit]
  exact (hP.sub hQ).congr fun j => (hseq j).symm

/-- The singular term from the concentration of the densities: if `ρ_j dx → μ₀` narrowly on `Ω` and
the mass of `ρ_j` on `{w_j < M}` tends to `0`, then `∫ ρ_j h(w_j) φ → h(M) ∫ φ dμ₀` for every
bounded `h` constant on `[M, ∞)` and every bounded continuous `φ` on `Ω`. -/
theorem DE1_tendsto_singular {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {ρ : ℕ → (Fin n → ℝ) → NNReal} (hρm : ∀ j, Measurable (ρ j))
    (hi : ∀ j, Integrable (fun x => (ρ j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {μ₀ : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    (hlim : Tendsto (fun j => de1DensityMeasure (ρ j) (hi j)) atTop (𝓝 μ₀))
    {w : ℕ → (Fin n → ℝ) → ℝ} (hwm : ∀ j, Measurable (w j)) {M : ℝ}
    (hconc : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      {x | w j x < M}.indicator (fun x => (ρ j x : ℝ)) x) atTop (𝓝 0))
    {h : ℝ → ℝ} (hh : Continuous h) {Ch : ℝ} (hCh : ∀ t, |h t| ≤ Ch)
    (hhM : ∀ t, M ≤ t → h t = h M)
    {φ : (Fin n → ℝ) → ℝ} (hφc : ContinuousOn φ (Ω : Set (Fin n → ℝ)))
    (hφb : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), (ρ j x : ℝ) * (h (w j x) * φ x)) atTop
      (𝓝 (h M * ∫ x, φ (x : Fin n → ℝ) ∂(μ₀ : Measure ↥(Problem.dirichlet.carrier Ω)))) := by
  obtain ⟨Cφ, hCφ⟩ := abs_le_of_continuousOn_memLp_top hφc hφb
  have hCh0 : 0 ≤ Ch := (abs_nonneg _).trans (hCh 0)
  have hCφ0 : ∀ x ∈ (Ω : Set (Fin n → ℝ)), 0 ≤ Cφ := fun x hx => (abs_nonneg _).trans (hCφ x hx)
  -- `∫ ρ_j φ → ∫ φ dμ₀` (narrow convergence)
  have hcont : Continuous (fun x : ↥(Problem.dirichlet.carrier Ω) => φ x) :=
    continuousOn_iff_continuous_domRestrict.1 hφc
  have hnarrow : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), (ρ j x : ℝ) * φ x) atTop
      (𝓝 (∫ x, φ (x : Fin n → ℝ) ∂(μ₀ : Measure ↥(Problem.dirichlet.carrier Ω)))) := by
    let fb : BoundedContinuousFunction ↥(Problem.dirichlet.carrier Ω) ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun x : ↥(Problem.dirichlet.carrier Ω) => φ (x : Fin n → ℝ), hcont⟩ (2 * Cφ) fun x y => by
        have h1 := hCφ x x.property
        have h2 := hCφ y y.property
        change dist (φ x) (φ y) ≤ 2 * Cφ
        rw [Real.dist_eq]
        have := abs_sub (φ x) (φ y)
        linarith
    have h1 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) fb
    refine h1.congr fun j => ?_
    exact DE1_integral_density (ρ j) (hρm j) φ
  -- the error `∫ ρ_j (h(w_j) - h(M)) φ` lives on `{w_j < M}`
  have hφae : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |φ x| ≤ Cφ :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).2 (Eventually.of_forall fun x hx => hCφ x hx)
  have hsub : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (ρ j x : ℝ) * (h (w j x) * φ x) =
      h M * (∫ x in (Ω : Set (Fin n → ℝ)), (ρ j x : ℝ) * φ x) +
        ∫ x in (Ω : Set (Fin n → ℝ)), (ρ j x : ℝ) * ((h (w j x) - h M) * φ x) := by
    intro j
    have hφm := hφb.aestronglyMeasurable
    have i1 : Integrable (fun x => (ρ j x : ℝ) * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (hi j).mul_bdd hφm (c := Cφ) (hφae.mono fun x hx => by rwa [Real.norm_eq_abs])
    have i2 : Integrable (fun x => (ρ j x : ℝ) * ((h (w j x) - h M) * φ x))
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (hi j).mul_bdd (((hh.comp_aestronglyMeasurable (hwm j).aestronglyMeasurable).sub
        aestronglyMeasurable_const).mul hφm) (c := 2 * Ch * Cφ) (hφae.mono fun x hx => by
          rw [Real.norm_eq_abs, abs_mul]
          have := abs_sub (h (w j x)) (h M)
          have := hCh (w j x)
          have := hCh M
          exact mul_le_mul (by linarith) hx (abs_nonneg _) (by positivity))
    rw [← integral_const_mul, ← integral_add (i1.const_mul _) i2]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have herr : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      (ρ j x : ℝ) * ((h (w j x) - h M) * φ x)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun j => 2 * Ch * Cφ * ∫ x in (Ω : Set (Fin n → ℝ)),
        {x | w j x < M}.indicator (fun x => (ρ j x : ℝ)) x) atTop (𝓝 0) := by
      simpa using hconc.const_mul (2 * Ch * Cφ)
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) hb
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun x => norm_nonneg _)
      (((hi j).indicator (measurableSet_lt (hwm j) measurable_const)).const_mul _) ?_)
    filter_upwards [hφae] with x hx
    by_cases hxw : w j x < M
    · rw [Set.indicator_of_mem (show x ∈ {x | w j x < M} from hxw), Real.norm_eq_abs, abs_mul,
        abs_mul, abs_of_nonneg (NNReal.coe_nonneg (ρ j x))]
      have := abs_sub (h (w j x)) (h M)
      have := hCh (w j x)
      have := hCh M
      have hρ0 : (0 : ℝ) ≤ ρ j x := (ρ j x).val_nonneg
      calc (ρ j x : ℝ) * (|h (w j x) - h M| * |φ x|) ≤ (ρ j x : ℝ) * ((2 * Ch) * Cφ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hx (abs_nonneg _)
              (by positivity)) hρ0
        _ = _ := by ring
    · rw [Set.indicator_of_notMem (show x ∉ {x | w j x < M} from hxw),
        hhM _ (not_lt.1 hxw), sub_self, zero_mul, mul_zero, norm_zero, mul_zero]
  have := (hnarrow.const_mul (h M)).add herr
  rw [add_zero] at this
  exact this.congr fun j => (hsub j).symm

end PLaplace.DMOP

end
