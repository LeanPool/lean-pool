/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.ZeroCritical
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.GradientConvergence
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.TruncationCompactness
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
public import LeanPool.SolaUnique.Library.Common.WeakGradient

/-!
# Gradient moments

Level and gradient tail estimates give Boccardo–Gallouët bounds for the
approximants and moments of the limiting gradient.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

/-- `(2^m)^s = (2^s)^m`. -/
theorem DE1_two_pow_rpow (m : ℕ) (s : ℝ) : ((2 : ℝ) ^ m) ^ s = ((2 : ℝ) ^ s) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

/-- Moments from dyadic tails: a nonnegative measurable `f` with
`μ{f ≥ 2^m} ≤ A (2^m)^{-γ}` for all `m` satisfies `∫ f^t ≤ μ(univ) + A 2^t / (1 - 2^{t-γ})`
for `0 < t < γ` (layer decomposition `f^t ≤ 1 + ∑ₘ 2^{(m+1)t} 1_{f ≥ 2^m}`). -/
theorem DE1_lintegral_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {t γ A : ℝ} (ht : 0 < t)
    (htγ : t < γ) (hA : 0 ≤ A)
    (htail : ∀ m : ℕ, μ {x | (2 : ℝ) ^ m ≤ f x} ≤ ENNReal.ofReal (A * ((2 : ℝ) ^ m) ^ (-γ))) :
    ∫⁻ x, ENNReal.ofReal (f x ^ t) ∂μ ≤
      μ Set.univ + ENNReal.ofReal (A * 2 ^ t * (1 - (2 : ℝ) ^ (t - γ))⁻¹) := by
  set c : ℕ → ENNReal := fun m => ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ t) with hc
  have hS : ∀ m : ℕ, MeasurableSet {x | (2 : ℝ) ^ m ≤ f x} := fun m =>
    measurableSet_le measurable_const hf
  have hpt : ∀ x, ENNReal.ofReal (f x ^ t) ≤
      1 + ∑' m : ℕ, {x | (2 : ℝ) ^ m ≤ f x}.indicator (fun _ => c m) x := by
    intro x
    by_cases h1 : f x < 1
    · refine le_trans ?_ le_self_add
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one (hf0 x) h1.le ht.le)
    · obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (not_lt.1 h1) (by norm_num : (1 : ℝ) < 2)
      refine le_trans ?_ (le_trans (le_tsum m) le_add_self)
      rw [Set.indicator_of_mem (show x ∈ {x | (2 : ℝ) ^ m ≤ f x} from hm1)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hf0 x) hm2.le ht.le)
  have hr0 : 0 ≤ (2 : ℝ) ^ (t - γ) := by positivity
  have hr1 : (2 : ℝ) ^ (t - γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hterm : ∀ m : ℕ, c m * μ {x | (2 : ℝ) ^ m ≤ f x} ≤
      ENNReal.ofReal (A * 2 ^ t * ((2 : ℝ) ^ (t - γ)) ^ m) := by
    intro m
    refine (mul_le_mul_right (htail m) _).trans ?_
    rw [hc, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num), DE1_two_pow_rpow,
      DE1_two_pow_rpow, sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_pow]
    ring
  calc ∫⁻ x, ENNReal.ofReal (f x ^ t) ∂μ
      ≤ ∫⁻ x, (1 + ∑' m : ℕ, {x | (2 : ℝ) ^ m ≤ f x}.indicator (fun _ => c m) x) ∂μ :=
        lintegral_mono hpt
    _ = μ Set.univ + ∑' m : ℕ, c m * μ {x | (2 : ℝ) ^ m ≤ f x} := by
        rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
          lintegral_tsum fun m => (measurable_const.indicator (hS m)).aemeasurable]
        congr 1
        exact tsum_congr fun m => lintegral_indicator_const (hS m) _
    _ ≤ μ Set.univ + ∑' m : ℕ, ENNReal.ofReal (A * 2 ^ t * ((2 : ℝ) ^ (t - γ)) ^ m) :=
        add_le_add le_rfl (tsum_le_tsum hterm)
    _ = μ Set.univ + ENNReal.ofReal (A * 2 ^ t * (1 - (2 : ℝ) ^ (t - γ))⁻¹) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
          ((summable_geometric_of_lt_one hr0 hr1).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one hr0 hr1]

/-- The level-set estimate behind the gradient moments: if `|{|w| ≥ k}| ≤ A₁ k^{-β}` and
`|{λ ≤ g, |w| < k}| ≤ C k λ^{-p}` for `k ≥ 1`, then `|{λ ≤ g}| ≤ (A₁ + C) λ^{-pβ/(β+1)}` for
`λ ≥ 1` (choose `k = λ^{p/(β+1)}`). -/
theorem DE1_grad_tail {α : Type*} [MeasurableSpace α] {μ : Measure α} {wv gl : α → ℝ}
    {A₁ C β p : ℝ} (hβ : 0 < β) (hp : 0 < p) (hA₁ : 0 ≤ A₁) (hC : 0 ≤ C)
    (h1 : ∀ k : ℝ, 1 ≤ k → μ {x | k ≤ |wv x|} ≤ ENNReal.ofReal (A₁ * k ^ (-β)))
    (h2 : ∀ k : ℝ, 1 ≤ k → ∀ lam : ℝ, 0 < lam →
      μ {x | lam ≤ gl x ∧ |wv x| < k} ≤ ENNReal.ofReal (C * k * lam ^ (-p)))
    (lam : ℝ) (hlam : 1 ≤ lam) :
    μ {x | lam ≤ gl x} ≤ ENNReal.ofReal ((A₁ + C) * lam ^ (-(p * β / (β + 1)))) := by
  have hlam0 : 0 < lam := lt_of_lt_of_le one_pos hlam
  set k : ℝ := lam ^ (p / (β + 1)) with hk
  have hk1 : 1 ≤ k := Real.one_le_rpow hlam (by positivity)
  have hsub : {x | lam ≤ gl x} ⊆ {x | k ≤ |wv x|} ∪ {x | lam ≤ gl x ∧ |wv x| < k} := by
    intro x hx
    by_cases h : k ≤ |wv x|
    · exact Or.inl h
    · exact Or.inr ⟨hx, not_le.1 h⟩
  have e1 : k ^ (-β) = lam ^ (-(p * β / (β + 1))) := by
    rw [hk, ← Real.rpow_mul hlam0.le]
    congr 1
    ring
  have e2 : k * lam ^ (-p) = lam ^ (-(p * β / (β + 1))) := by
    rw [hk, ← Real.rpow_add hlam0]
    congr 1
    field_simp
    ring
  calc μ {x | lam ≤ gl x} ≤ μ ({x | k ≤ |wv x|} ∪ {x | lam ≤ gl x ∧ |wv x| < k}) :=
        measure_mono hsub
    _ ≤ μ {x | k ≤ |wv x|} + μ {x | lam ≤ gl x ∧ |wv x| < k} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (A₁ * k ^ (-β)) + ENNReal.ofReal (C * k * lam ^ (-p)) :=
        add_le_add (h1 k hk1) (h2 k hk1 lam hlam0)
    _ = ENNReal.ofReal ((A₁ + C) * lam ^ (-(p * β / (β + 1)))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), mul_assoc C, e1, e2]
        ring_nf

/-- On a bounded open set, `W^{1,p}_0(Ω) ⊆ W^{1,s}_0(Ω)` for `1 ≤ s ≤ p`, with the same value and
gradient: the copy map `W^{1,p}(Ω) → W^{1,s}(Ω)` is continuous and linear and sends the classes of
smooth compactly supported functions to such classes, hence the closure into the closure. -/
theorem DE1_zeroTrace_lower {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p s : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ s)]
    (hsp : s ≤ p) (v : SobolevSpace Ω p) (hv : v ∈ zeroTraceSubspace Ω p) :
    ∃ v' : SobolevSpace Ω s, v' ∈ zeroTraceSubspace Ω s ∧
      ⇑v'.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ⇑v.value ∧
      ⇑v'.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ⇑v.grad := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hs1 : (1 : ℝ) ≤ s := Fact.out
  have hexp : ENNReal.ofReal s ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hsp
  have hvm : ∀ w : SobolevSpace Ω p, MemLp (⇑w.value) (ENNReal.ofReal s)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun w => (Lp.memLp _).mono_exponent hexp
  have hgm : ∀ w : SobolevSpace Ω p, MemLp (⇑w.grad) (ENNReal.ofReal s)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun w => (Lp.memLp _).mono_exponent hexp
  have hmem : ∀ w : SobolevSpace Ω p,
      WithLp.toLp (ENNReal.ofReal s) ((hvm w).toLp _, (hgm w).toLp _) ∈ sobolevSubmodule Ω s := by
    intro w
    change HasWeakGradient Ω _ _
    refine hasWeakGradient_congr_ae w.2 ?_ ?_
    · exact (MemLp.coeFn_toLp (hvm w)).symm
    · filter_upwards [MemLp.coeFn_toLp (hgm w)] with x hx
      funext i
      exact (congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hx).symm
  let ι : SobolevSpace Ω p → SobolevSpace Ω s := fun w => ⟨_, hmem w⟩
  have hιv : ∀ w, ⇑(ι w).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ⇑w.value := fun w =>
    MemLp.coeFn_toLp (hvm w)
  have hιg : ∀ w, ⇑(ι w).grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ⇑w.grad := fun w =>
    MemLp.coeFn_toLp (hgm w)
  have hext : ∀ a b : SobolevSpace Ω s,
      ⇑a.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ⇑b.value →
      ⇑a.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ⇑b.grad → a = b := by
    intro a b h1 h2
    have e1 : a.value = b.value := Lp.ext h1
    have e2 : a.grad = b.grad := Lp.ext h2
    apply Subtype.ext
    exact WithLp.ofLp_injective _ (Prod.ext e1 e2)
  let L : SobolevSpace Ω p →ₗ[ℝ] SobolevSpace Ω s :=
    { toFun := ι
      map_add' := fun w w' => by
        refine hext _ _ ?_ ?_
        · have e1 : (w + w').value = w.value + w'.value := rfl
          have e2 : (ι w + ι w').value = (ι w).value + (ι w').value := rfl
          rw [e2]
          filter_upwards [hιv (w + w'), hιv w, hιv w', Lp.coeFn_add (ι w).value (ι w').value,
            e1 ▸ Lp.coeFn_add w.value w'.value] with x h1 h2 h3 h4 h5
          rw [h1, h4, Pi.add_apply, h2, h3, ← Pi.add_apply, ← h5, e1]
        · have e1 : (w + w').grad = w.grad + w'.grad := rfl
          have e2 : (ι w + ι w').grad = (ι w).grad + (ι w').grad := rfl
          rw [e2]
          filter_upwards [hιg (w + w'), hιg w, hιg w', Lp.coeFn_add (ι w).grad (ι w').grad,
            e1 ▸ Lp.coeFn_add w.grad w'.grad] with x h1 h2 h3 h4 h5
          rw [h1, h4, Pi.add_apply, h2, h3, ← Pi.add_apply, ← h5, e1]
      map_smul' := fun c w => by
        refine hext _ _ ?_ ?_
        · have e1 : (c • w).value = c • w.value := rfl
          have e2 : (c • ι w).value = c • (ι w).value := rfl
          rw [RingHom.id_apply, e2]
          filter_upwards [hιv (c • w), hιv w, Lp.coeFn_smul c (ι w).value,
            e1 ▸ Lp.coeFn_smul c w.value] with x h1 h2 h3 h4
          rw [h1, h3, Pi.smul_apply, h2, ← Pi.smul_apply, ← h4, e1]
        · have e1 : (c • w).grad = c • w.grad := rfl
          have e2 : (c • ι w).grad = c • (ι w).grad := rfl
          rw [RingHom.id_apply, e2]
          filter_upwards [hιg (c • w), hιg w, Lp.coeFn_smul c (ι w).grad,
            e1 ▸ Lp.coeFn_smul c w.grad] with x h1 h2 h3 h4
          rw [h1, h3, Pi.smul_apply, h2, ← Pi.smul_apply, ← h4, e1] }
  -- the norm bound of the copy map
  set c : ℝ := (volume.restrict (Ω : Set (Fin n → ℝ)) Set.univ ^ (1 / s - 1 / p)).toReal with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hcfin : volume.restrict (Ω : Set (Fin n → ℝ)) Set.univ ^ (1 / s - 1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by linarith) hsp) (measure_ne_top _ _)
  have hcmp : ∀ {E : Type} [NormedAddCommGroup E]
      (f : Lp E (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))))
      (g : Lp E (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ)))),
      ⇑f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ⇑g → ‖f‖ ≤ c * ‖g‖ := by
    intro E _ f g hfg
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hexp (Lp.aestronglyMeasurable g)
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)] at h
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hfg, hc, mul_comm,
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top g) hcfin) h
  have hLb : ∀ w : SobolevSpace Ω p, ‖L w‖ ≤ (c + c) * ‖w‖ := by
    intro w
    have h1 := sobolev_norm_le_add (L w)
    have h2 := hcmp (L w).value w.value (hιv w)
    have h3 := hcmp (L w).grad w.grad (hιg w)
    have h4 := sobolev_norm_value_le w
    have h5 := DE1_norm_grad_le w
    nlinarith [mul_le_mul_of_nonneg_left h4 hc0, mul_le_mul_of_nonneg_left h5 hc0]
  let Lc : SobolevSpace Ω p →L[ℝ] SobolevSpace Ω s := L.mkContinuous (c + c) hLb
  -- the tests are sent to tests
  have hspan : Submodule.map L (Submodule.span ℝ {w : SobolevSpace Ω p | ∃ φ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) ∧
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1)}) ≤
      Submodule.span ℝ {w : SobolevSpace Ω s | ∃ φ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) ∧
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1)} := by
    refine (Submodule.map_span_le _ _ _).2 fun w hw => Submodule.subset_span ?_
    obtain ⟨φ, hφ, hc, hs, hwv, hwg⟩ := hw
    refine ⟨φ, hφ, hc, hs, (hιv w).trans hwv, ?_⟩
    filter_upwards [hιg w, hwg] with x h1 h2
    rw [← h2]
    change WithLp.ofLp ((ι w).grad x) = WithLp.ofLp (w.grad x)
    rw [h1]
  refine ⟨Lc v, ?_, hιv v, hιg v⟩
  unfold zeroTraceSubspace at hv ⊢
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hv ⊢
  refine closure_mono ?_ (image_closure_subset_closure_image Lc.continuous ⟨v, hv, rfl⟩)
  rintro _ ⟨w, hw, rfl⟩
  exact hspan ⟨w, hw, rfl⟩

/-- Level-set decay from truncation energies and a Sobolev inequality at an exponent `s ≤ p`:
if `‖w‖_{L^q} ≤ S ‖Dw‖_{L^s}` on `W^{1,s}_0(Ω)` and the truncations `T_k w ∈ W^{1,p}_0(Ω)` satisfy
`‖D T_k w‖ₚ^p ≤ C k`, then `|{|w| ≥ k}| ≤ A₁ k^{-(q - q/p)}` for `k ≥ 1`, with `A₁` independent of
`w` (exponent change `DE1_zeroTrace_lower`, Hölder, Chebyshev). -/
theorem DE1_level_decay {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p s : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ s)]
    (hsp : s ≤ p) {q : ℝ} (hq : 1 ≤ q) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ w : SobolevSpace Ω s, w ∈ zeroTraceSubspace Ω s →
      eLpNorm (⇑w.value) (ENNReal.ofReal q) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
        ENNReal.ofReal S * eLpNorm (⇑w.grad) (ENNReal.ofReal s)
          (volume.restrict (Ω : Set (Fin n → ℝ))))
    {C : ℝ} (hC0 : 0 ≤ C) :
    ∃ A₁ : ℝ, 0 ≤ A₁ ∧ ∀ wv : (Fin n → ℝ) → ℝ,
      (∀ (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
        v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (wv x)) ∧
        ‖v.grad‖ ^ p ≤ C * k) →
      ∀ k : ℝ, 1 ≤ k → volume.restrict (Ω : Set (Fin n → ℝ)) {x | k ≤ |wv x|} ≤
        ENNReal.ofReal (A₁ * k ^ (-(q - q / p))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  have hs1 : (1 : ℝ) ≤ s := Fact.out
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hexp : ENNReal.ofReal s ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hsp
  set cH : ℝ := (volume.restrict (Ω : Set (Fin n → ℝ)) Set.univ ^ (1 / s - 1 / p)).toReal with hcH
  have hcH0 : 0 ≤ cH := ENNReal.toReal_nonneg
  have hcfin : volume.restrict (Ω : Set (Fin n → ℝ)) Set.univ ^ (1 / s - 1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by linarith) hsp) (measure_ne_top _ _)
  refine ⟨(S * cH) ^ q * C ^ (q / p), by positivity, fun wv hT k hk => ?_⟩
  have hk0 : 0 < k := by linarith
  obtain ⟨v, hv0, hvv, hvg⟩ := hT k hk0
  obtain ⟨v', hv'0, hv'v, hv'g⟩ := DE1_zeroTrace_lower hΩ hsp v hv0
  -- `‖T_k w‖_{L^q} ≤ R := S cH (C k)^{1/p}`
  have hgp : eLpNorm (⇑v.grad) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal ((C * k) ^ (1 / p)) := by
    rw [← Lp.eNorm_def, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖v.grad‖ = (‖v.grad‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ (C * k) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hvg (by positivity)
  set R : ℝ := S * cH * (C * k) ^ (1 / p) with hR
  have hR0 : 0 ≤ R := by positivity
  have hval : eLpNorm (⇑v'.value) (ENNReal.ofReal q) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal R := by
    refine (hS v' hv'0).trans ?_
    rw [eLpNorm_congr_ae hv'g]
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hexp (Lp.aestronglyMeasurable v.grad)
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)] at h
    calc ENNReal.ofReal S * eLpNorm (⇑v.grad) (ENNReal.ofReal s)
          (volume.restrict (Ω : Set (Fin n → ℝ)))
        ≤ ENNReal.ofReal S * (ENNReal.ofReal ((C * k) ^ (1 / p)) *
            volume.restrict (Ω : Set (Fin n → ℝ)) Set.univ ^ (1 / s - 1 / p)) :=
          mul_le_mul' le_rfl (h.trans (mul_le_mul' hgp le_rfl))
      _ = ENNReal.ofReal R := by
          rw [hR, ← ENNReal.ofReal_toReal hcfin, ← hcH, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hS0]
          ring_nf
  -- Chebyshev at exponent `q`
  have hsub : {x | k ≤ |wv x|} ≤ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | ENNReal.ofReal k ≤ ‖v'.value x‖ₑ} := by
    filter_upwards [hv'v, hvv] with x h1 h2 hx
    change ENNReal.ofReal k ≤ ‖v'.value x‖ₑ
    rw [h1, h2, ← ofReal_norm, Real.norm_eq_abs, DE1_abs_trunc_eq hk0 hx]
  have hcheb := meas_ge_le_mul_pow_eLpNorm_eNorm (volume.restrict (Ω : Set (Fin n → ℝ)))
    (p := ENNReal.ofReal q) (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
    (f := ⇑v'.value) (ε := ENNReal.ofReal k) (ENNReal.ofReal_pos.2 hk0).ne'
    (fun h => absurd h ENNReal.ofReal_ne_top)
  rw [ENNReal.toReal_ofReal hq0.le] at hcheb
  refine (measure_mono_ae hsub).trans (hcheb.trans ?_)
  calc (ENNReal.ofReal k)⁻¹ ^ q *
        eLpNorm (⇑v'.value) (ENNReal.ofReal q) (volume.restrict (Ω : Set (Fin n → ℝ))) ^ q
      ≤ (ENNReal.ofReal k)⁻¹ ^ q * ENNReal.ofReal R ^ q :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hval hq0.le)
    _ = ENNReal.ofReal ((S * cH) ^ q * C ^ (q / p) * k ^ (-(q - q / p))) := by
        rw [← ENNReal.ofReal_inv_of_pos hk0, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
          ENNReal.ofReal_rpow_of_nonneg hR0 hq0.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hR, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC0 hk0.le,
          Real.mul_rpow (Real.rpow_nonneg hC0 (1 / p)) (Real.rpow_nonneg hk0.le (1 / p)),
          ← Real.rpow_mul hC0, ← Real.rpow_mul hk0.le, Real.inv_rpow hk0.le,
          ← Real.rpow_neg hk0.le, show 1 / p * q = q / p by ring]
        rw [show -(q - q / p) = -q + q / p by ring, Real.rpow_add hk0]
        ring

/-- Uniform gradient moments (Boccardo–Gallouët), for a Sobolev exponent `s` chosen by the
caller: if the truncations of `w_j` satisfy `‖D T_k w_j‖ₚ^p ≤ C k` (with gradients
`1_{|w_j|<k} Dw_j`), then `∫ |Dw_j|^{(p-1)q}` is bounded uniformly in `j` as soon as
`(p - 1) q < p β / (β + 1)` with `β = s* - s*/p`, `s* = ns/(n - s)`, `1 ≤ s ≤ p`, `s < n`. The
level sets of `w_j` decay like `k^{-β}` (`DE1_level_decay`, the Sobolev inequality), those of
`Dw_j` like
`λ^{-pβ/(β+1)}` (`DE1_grad_tail`), uniformly in `j`, and `DE1_lintegral_rpow_le` sums the
dyadic layers. -/
theorem DE1_moments_bound_of_exponent {n : ℕ} (hn : 2 ≤ n)
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {w : ℕ → SobolevSpace Ω p} {C : ℝ}
    (hC : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k)
    {s : ℝ} (hs1 : 1 ≤ s) (hsp : s ≤ p) (hsn : s < (n : ℝ)) {q : ℝ} (hq1 : 1 ≤ q)
    (hqγ : (p - 1) * q < p * ((n : ℝ) * s / ((n : ℝ) - s) - (n : ℝ) * s / ((n : ℝ) - s) / p) /
      (((n : ℝ) * s / ((n : ℝ) - s) - (n : ℝ) * s / ((n : ℝ) - s) / p) + 1)) :
    ∃ B : ENNReal, B ≠ ⊤ ∧ ∀ j, ∫⁻ x, ENNReal.ofReal (len (WithLp.ofLp ((w j).grad x)) ^
      ((p - 1) * q)) ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤ B := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have : Fact (1 ≤ s) := ⟨hs1⟩
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hns : 0 < (n : ℝ) - s := by linarith
  set ss : ℝ := (n : ℝ) * s / ((n : ℝ) - s) with hss
  have hss1 : 1 ≤ ss := by
    rw [hss, le_div_iff₀ hns]
    nlinarith
  set β : ℝ := ss - ss / p with hβ
  have hβ0 : 0 < β := by
    rw [hβ, sub_pos, div_lt_iff₀ hp0]
    nlinarith
  set t : ℝ := (p - 1) * q with ht
  have ht0 : 0 < t := by positivity
  have hC0 : 0 ≤ C := by
    obtain ⟨v, -, -, -, hv⟩ := hC 0 1 one_pos
    have h := (Real.rpow_nonneg (norm_nonneg v.grad) p).trans hv
    linarith
  -- the Sobolev inequality and the level decay
  obtain ⟨S, hS0, hS⟩ := sobolev_zero hn s hsn
  obtain ⟨A₁, hA₁, hdec⟩ := DE1_level_decay hΩ hsp (q := ss) hss1 hS0.le
    (fun v hv => (hS Ω ⟨v, hv⟩).2) hC0
  -- the gradient tails, uniformly in `j`
  have htail : ∀ j (lam : ℝ), 1 ≤ lam → volume.restrict (Ω : Set (Fin n → ℝ))
      {x | lam ≤ len (WithLp.ofLp ((w j).grad x))} ≤
        ENNReal.ofReal ((A₁ + C) * lam ^ (-(p * β / (β + 1)))) := by
    intro j
    refine DE1_grad_tail (wv := fun x => (w j).value x) hβ0 hp0 hA₁ hC0
      (hdec _ fun k hk => ?_) (fun k hk lam hlam => ?_)
    · obtain ⟨v, hv0, hvv, -, hvg⟩ := hC j k hk
      exact ⟨v, hv0, hvv, hvg⟩
    · obtain ⟨v, -, -, hvgr, hvg⟩ := hC j k (by linarith)
      have hlp : 0 < lam ^ p := Real.rpow_pos_of_pos hlam p
      have h1 := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg (v.grad x)) p)
        (integrable_norm_rpow v.grad) (lam ^ p)
      rw [integral_Lp_norm_rpow] at h1
      calc volume.restrict (Ω : Set (Fin n → ℝ))
            {x | lam ≤ len (WithLp.ofLp ((w j).grad x)) ∧ |(w j).value x| < k}
          ≤ volume.restrict (Ω : Set (Fin n → ℝ)) {x | lam ^ p ≤ ‖v.grad x‖ ^ p} := by
            refine measure_mono_ae ?_
            filter_upwards [hvgr] with x hx hxs
            obtain ⟨h1, h2⟩ := hxs
            change lam ^ p ≤ ‖v.grad x‖ ^ p
            rw [hx]
            simp only [h2, ↓reduceIte]
            rw [norm_ofLp_eq_len]
            exact Real.rpow_le_rpow hlam.le h1 hp0.le
        _ = ENNReal.ofReal ((volume.restrict (Ω : Set (Fin n → ℝ))).real
            {x | lam ^ p ≤ ‖v.grad x‖ ^ p}) := (ofReal_measureReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (C * k * lam ^ (-p)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.rpow_neg hlam.le, ← div_eq_mul_inv, le_div_iff₀ hlp, mul_comm]
            exact h1.trans hvg
  -- the uniform moment bound
  set γ : ℝ := p * β / (β + 1) with hγ
  have hfm : ∀ j, Measurable fun x => len (WithLp.ofLp ((w j).grad x)) := fun j =>
    DE1_continuous_len.measurable.comp
      ((PiLp.continuous_ofLp 2 _).measurable.comp (Lp.stronglyMeasurable _).measurable)
  have hbound : ∀ j, ∫⁻ x, ENNReal.ofReal (len (WithLp.ofLp ((w j).grad x)) ^ t)
      ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      volume.restrict (Ω : Set (Fin n → ℝ)) Set.univ +
        ENNReal.ofReal ((A₁ + C) * 2 ^ t * (1 - (2 : ℝ) ^ (t - γ))⁻¹) := fun j =>
    DE1_lintegral_rpow_le (hfm j) (fun x => len_nonneg _) ht0 hqγ (by positivity)
      fun m => htail j _ (one_le_pow₀ (by norm_num))
  exact ⟨_, ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩, hbound⟩

/-- Gradient moments of the limit for every `1 ≤ q < n/(n-1)` (`1 < p ≤ n`), uniformly along the
sequence: the exponent of `DE1_moments_bound_of_exponent` is `s = p` when `p < n`, and for `p = n`
an `s < n` with `s > t n / ((n-1)(n-t) + t)`, `t = (n-1) q`. -/
theorem DE1_moments_bound {n : ℕ} (hn : 2 ≤ n) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ)) {w : ℕ → SobolevSpace Ω p} {C : ℝ}
    (hC : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k) :
    ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      ∃ B : ENNReal, B ≠ ⊤ ∧ ∀ j, ∫⁻ x, ENNReal.ofReal (len (WithLp.ofLp ((w j).grad x)) ^
        ((p - 1) * q)) ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤ B := by
  intro q hq1 hq
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hqn : q * ((n : ℝ) - 1) < n := (lt_div_iff₀ hn1).1 hq
  rcases lt_or_eq_of_le hpn with hlt | heq
  · -- `p < n`: the Sobolev exponent `s = p`
    refine DE1_moments_bound_of_exponent hn hΩ hp hC (s := p) hp.le le_rfl hlt hq1 ?_
    have hnp : (n : ℝ) - p ≠ 0 := (sub_pos.2 hlt).ne'
    have hp0 : p ≠ 0 := by linarith
    have hn1' : (n : ℝ) - 1 ≠ 0 := hn1.ne'
    have key : p * ((n : ℝ) * p / ((n : ℝ) - p) - (n : ℝ) * p / ((n : ℝ) - p) / p) /
        (((n : ℝ) * p / ((n : ℝ) - p) - (n : ℝ) * p / ((n : ℝ) - p) / p) + 1) =
        (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by
      have hden : ((n : ℝ) * p / ((n : ℝ) - p) - (n : ℝ) * p / ((n : ℝ) - p) / p) + 1 =
          p * ((n : ℝ) - 1) / ((n : ℝ) - p) := by
        field_simp
        ring
      have hnum : (n : ℝ) * p / ((n : ℝ) - p) - (n : ℝ) * p / ((n : ℝ) - p) / p =
          (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by
        field_simp
      rw [hden, hnum]
      field_simp
    rw [key, lt_div_iff₀ hn1]
    nlinarith
  · -- `p = n`: a Sobolev exponent `s < n` close to `n`
    subst heq
    set t : ℝ := ((n : ℝ) - 1) * q with ht
    have ht0 : 0 < t := by positivity
    have htn : t < n := by rw [ht]; linarith
    set D : ℝ := ((n : ℝ) - 1) * ((n : ℝ) - t) + t with hD
    have hD0 : 0 < D := by
      have : 0 < ((n : ℝ) - 1) * ((n : ℝ) - t) := mul_pos hn1 (by linarith)
      linarith
    set s0 : ℝ := t * n / D with hs0
    have hs00 : 0 ≤ s0 := by positivity
    have hs0n : s0 < n := by
      rw [hs0, div_lt_iff₀ hD0, hD]
      have : 0 < ((n : ℝ) - 1) * ((n : ℝ) - t) := mul_pos hn1 (by linarith)
      nlinarith
    set s : ℝ := ((n : ℝ) + s0) / 2 with hs
    have hss0 : s0 < s := by rw [hs]; linarith
    have hsn : s < n := by rw [hs]; linarith
    have hs1 : 1 ≤ s := by rw [hs]; linarith
    refine DE1_moments_bound_of_exponent hn hΩ hp hC (s := s) hs1 hsn.le hsn hq1 ?_
    have hns : (n : ℝ) - s ≠ 0 := (sub_pos.2 hsn).ne'
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hβ : (n : ℝ) * s / ((n : ℝ) - s) - (n : ℝ) * s / ((n : ℝ) - s) / n =
        s * ((n : ℝ) - 1) / ((n : ℝ) - s) := by
      field_simp
    rw [hβ]
    have hnsp : 0 < (n : ℝ) - s := sub_pos.2 hsn
    have hb : 0 < s * ((n : ℝ) - 1) / ((n : ℝ) - s) := by positivity
    rw [lt_div_iff₀ (by linarith)]
    have h1 : t * n < s * D := (div_lt_iff₀ hD0).1 hss0
    have h2 : t * ((n : ℝ) - s) < s * ((n : ℝ) - 1) * ((n : ℝ) - t) := by
      rw [hD] at h1
      nlinarith
    rw [← ht]
    have e : t * (s * ((n : ℝ) - 1) / ((n : ℝ) - s) + 1) =
        (t * s * ((n : ℝ) - 1) + t * ((n : ℝ) - s)) / ((n : ℝ) - s) := by
      field_simp
    have e2 : (n : ℝ) * (s * ((n : ℝ) - 1) / ((n : ℝ) - s)) =
        ((n : ℝ) * s * ((n : ℝ) - 1)) / ((n : ℝ) - s) := by
      field_simp
    rw [e, e2, div_lt_div_iff_of_pos_right hnsp]
    nlinarith

/-- Gradient moments of the limit for every `1 ≤ q < n/(n-1)` (`1 < p ≤ n`): Fatou applied to
the uniform bound `DE1_moments_bound`. -/
theorem DE1_moments {n : ℕ} (hn : 2 ≤ n) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ)) {w : ℕ → SobolevSpace Ω p} {C : ℝ}
    (hC : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k)
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((w j).grad x)) atTop (𝓝 (G x)))
    (hGm : AEStronglyMeasurable G (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      MemLp (fun x => len (G x) ^ (p - 1)) (ENNReal.ofReal q)
        (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  intro q hq1 hq
  obtain ⟨B, hB, hbound⟩ := DE1_moments_bound hn hΩ hp hpn hC q hq1 hq
  have hp1 : 0 < p - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have ht0 : 0 < (p - 1) * q := by positivity
  have hfm : ∀ j, Measurable fun x => len (WithLp.ofLp ((w j).grad x)) := fun j =>
    DE1_continuous_len.measurable.comp
      ((PiLp.continuous_ofLp 2 _).measurable.comp (Lp.stronglyMeasurable _).measurable)
  -- Fatou for the limit
  have hfatou : ∫⁻ x, ENNReal.ofReal (len (G x) ^ ((p - 1) * q))
      ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≤ B := by
    calc ∫⁻ x, ENNReal.ofReal (len (G x) ^ ((p - 1) * q))
          ∂(volume.restrict (Ω : Set (Fin n → ℝ)))
        = ∫⁻ x, liminf (fun j => ENNReal.ofReal (len (WithLp.ofLp ((w j).grad x)) ^
            ((p - 1) * q))) atTop ∂(volume.restrict (Ω : Set (Fin n → ℝ))) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hG] with x hx
          have hc : Continuous fun ξ : Fin n → ℝ => ENNReal.ofReal (len ξ ^ ((p - 1) * q)) :=
            ENNReal.continuous_ofReal.comp
              (DE1_continuous_len.rpow_const fun _ => Or.inr ht0.le)
          exact ((hc.tendsto _).comp hx).liminf_eq.symm
      _ ≤ liminf (fun j => ∫⁻ x, ENNReal.ofReal (len (WithLp.ofLp ((w j).grad x)) ^
            ((p - 1) * q)) ∂(volume.restrict (Ω : Set (Fin n → ℝ)))) atTop :=
          lintegral_liminf_le' fun j => (ENNReal.measurable_ofReal.comp
            ((hfm j).pow_const _)).aemeasurable
      _ ≤ _ := liminf_le_of_frequently_le' (Eventually.of_forall hbound).frequently
  -- `|G|^{p-1} ∈ L^q`
  have hGlm : AEStronglyMeasurable (fun x => len (G x) ^ (p - 1))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_continuous_len.rpow_const fun _ => Or.inr hp1.le).comp_aestronglyMeasurable hGm
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hq0).ne'
    ENNReal.ofReal_ne_top hGlm, ENNReal.toReal_ofReal hq0.le]
  refine lt_of_le_of_lt (le_of_eq ?_) (hfatou.trans_lt (lt_top_iff_ne_top.2 hB))
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (len_nonneg _) _),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (len_nonneg _) _) hq0.le,
    ← Real.rpow_mul (len_nonneg _)]

end PLaplace.DMOP

end
