/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.ZeroTraceTruncation
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Continuity

/-!
# Zero trace and weak limits of truncations

Truncation preserves zero trace and satisfies the strip energy bound.
Compactness and identification by values give the weak limits of the caps.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Testing

variable {n : ℕ}

section

open Set

/-! ### Truncation preserves the zero-trace space -/

/-- The gradient `∇ψ` as a field with values in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def rr4D (ψ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) := smoothGradient ψ x

/-- For every `k > 0` the truncation of an element of `W^{1,r}_0(Ω)` lies in `W^{1,r}_0(Ω)`. -/
theorem RR4_truncW_mem_zero {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    [Fact (1 ≤ r)] (k : ℝ) (hk : 0 < k) {w z : SobolevSpace Ω r}
    (hw : w ∈ zeroTraceSubspace Ω r) (hz : IsTruncationOf k hk w z) :
    z ∈ zeroTraceSubspace Ω r := by
  obtain ⟨T, hTc, hT⟩ := continuous_truncW (Ω := Ω) (r := r) k hk
  rw [(exists_truncation k hk w).unique hz (hT w)]
  have hw' : w ∈ closure (smoothSobolevTests Ω r) := by
    rw [zeroTraceSubspace_eq_closure_span_tests, ← SetLike.mem_coe,
        Submodule.topologicalClosure_coe] at hw
    exact closure_mono span_smoothSobolevTests_subset hw
  obtain ⟨v, hvS, hvlim⟩ := mem_closure_iff_seq_limit.1 hw'
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto ((hTc.tendsto w).comp hvlim)
    (Eventually.of_forall fun j => truncation_mem_zeroTrace_of_smoothTest k hk (hvS j) (hT (v j)))

end

/-! ### Elementary energy estimates -/

/-- Truncation energy estimate: if `w` solves `-div a(x, D w) = g - div F` tested with its
truncation `z = T_k w`, and `a` is coercive with constants `c₀`, `a₀`, then
`c₀ ∫ |D z|^p ≤ 2 (k ∫ |g| + ∫ a₀ + K ∫ |F|^{p'})`, with `K` depending only on `p` and `c₀`. -/
theorem RR4_energy {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (a₀ : (Fin n → ℝ) → ℝ),
      Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧
        ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ) →
      ∀ (k : ℝ) (hk : 0 < k) (w z : SobolevSpace Ω p), IsTruncationOf k hk w z →
      ∀ (g : (Fin n → ℝ) → ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ)),
      Integrable g (volume.restrict (Ω : Set (Fin n → ℝ))) →
      MemLp (fun x => len (F x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) →
      Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) →
      Integrable (fun x => g x * z.value x) (volume.restrict (Ω : Set (Fin n → ℝ))) →
      Integrable (fun x => dot (F x) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), g x * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (F x) (WithLp.ofLp (z.grad x)) →
      c₀ * ∫ x in (Ω : Set (Fin n → ℝ)), ‖z.grad x‖ ^ p ≤
        2 * (k * ∫ x in (Ω : Set (Fin n → ℝ)), |g x|) + 2 * (∫ x in (Ω : Set (Fin n → ℝ)), a₀ x) +
          2 * (K * ∫ x in (Ω : Set (Fin n → ℝ)), len (F x) ^ (p / (p - 1))) := by
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  obtain ⟨K, hK, hY⟩ := young_mul_le_with_constant hpq (half_pos hc₀)
  refine ⟨K, hK, fun a a₀ ha₀ hcoer k hk w z hz g F hg hF h1 h2 h3 heq => ?_⟩
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < p / (p - 1) := hpq.symm.pos
  have hX : Integrable (fun x => ‖z.grad x‖ ^ p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    integrable_norm_rpow z.grad
  have hYi : Integrable (fun x => len (F x) ^ (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have h := hF.integrable_norm_rpow (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq0.le] at h
    simpa only [norm_len] using h
  have hlow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), c₀ * ‖z.grad x‖ ^ p - a₀ x ≤
      dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) := by
    filter_upwards [hcoer, hz.2] with x hx hzx
    rw [hzx]
    split_ifs with hlt
    · rw [norm_ofLp_eq_len]
      exact hx.2 _
    · have h0 : dot (a x (WithLp.ofLp (w.grad x)))
          (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin n))) = 0 := by
        simp [dot]
      rw [norm_zero, Real.zero_rpow hp0.ne', mul_zero, zero_sub, h0]
      linarith [hx.1]
  have hgz : ∫ x in (Ω : Set (Fin n → ℝ)), g x * z.value x ≤
      k * ∫ x in (Ω : Set (Fin n → ℝ)), |g x| := by
    have hb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ‖g x * z.value x‖ ≤ k * |g x| := by
      filter_upwards [hz.1] with x hzx
      rw [hzx, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm k]
      exact mul_le_mul_of_nonneg_left (abs_trunc_le_height k hk _) (abs_nonneg _)
    calc ∫ x in (Ω : Set (Fin n → ℝ)), g x * z.value x
        ≤ ‖∫ x in (Ω : Set (Fin n → ℝ)), g x * z.value x‖ := Real.le_norm_self _
      _ ≤ ∫ x in (Ω : Set (Fin n → ℝ)), k * |g x| :=
          norm_integral_le_of_norm_le (hg.abs.const_mul k) hb
      _ = k * ∫ x in (Ω : Set (Fin n → ℝ)), |g x| := integral_const_mul _ _
  have hFz : ∀ x, dot (F x) (WithLp.ofLp (z.grad x)) ≤
      c₀ / 2 * ‖z.grad x‖ ^ p + K * len (F x) ^ (p / (p - 1)) := by
    intro x
    calc dot (F x) (WithLp.ofLp (z.grad x))
        ≤ len (F x) * len (WithLp.ofLp (z.grad x)) := dot_le _ _
      _ = ‖z.grad x‖ * len (F x) := by rw [norm_ofLp_eq_len, mul_comm]
      _ ≤ _ := hY _ _ (norm_nonneg _) (len_nonneg _)
  have hFint : ∫ x in (Ω : Set (Fin n → ℝ)), dot (F x) (WithLp.ofLp (z.grad x)) ≤
      ∫ x in (Ω : Set (Fin n → ℝ)), (c₀ / 2 * ‖z.grad x‖ ^ p + K * len (F x) ^ (p / (p - 1))) :=
    integral_mono h3 ((hX.const_mul _).add (hYi.const_mul _)) hFz
  rw [integral_add (hX.const_mul _) (hYi.const_mul _), integral_const_mul,
    integral_const_mul] at hFint
  have hlowint : ∫ x in (Ω : Set (Fin n → ℝ)), (c₀ * ‖z.grad x‖ ^ p - a₀ x) ≤
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) :=
    integral_mono_ae ((hX.const_mul c₀).sub ha₀) h1 hlow
  rw [integral_sub (hX.const_mul c₀) ha₀, integral_const_mul] at hlowint
  linarith

/-! ### Strip energy -/

/-- `|T_{k'} t - T_k t| ≤ k' - k` for `k ≤ k'`. -/
theorem RR4_abs_trunc_sub_le {k k' : ℝ} (hk : 0 < k) (hk' : 0 < k') (hkk : k ≤ k') (t : ℝ) :
    |trunc k' hk' t - trunc k hk t| ≤ k' - k := by
  unfold trunc
  rw [abs_le]
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- The gradient of `T_{k'} w - T_k w` is `1_{k ≤ |w| < k'} D w`. -/
theorem RR4_strip_grad {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {k k' : ℝ} (hk : 0 < k) (hk' : 0 < k') (hkk : k ≤ k') {w z z' : SobolevSpace Ω p}
    (hz : IsTruncationOf k hk w z) (hz' : IsTruncationOf k' hk' w z') :
    ⇑(z' - z).grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => if k ≤ |w.value x| ∧ |w.value x| < k' then w.grad x else 0 := by
  have e : (z' - z).grad = z'.grad - z.grad := rfl
  rw [e]
  filter_upwards [Lp.coeFn_sub z'.grad z.grad, hz.2, hz'.2] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]
  by_cases h : |w.value x| < k
  · have h' : |w.value x| < k' := h.trans_le hkk
    simp [h, h', not_le.2 h]
  · by_cases h' : |w.value x| < k'
    · simp [h, h', not_lt.1 h]
    · simp [h, h']

/-- The value of `T_{k'} w - T_k w` is `T_{k'} ∘ w - T_k ∘ w`. -/
theorem RR4_strip_value {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {k k' : ℝ} (hk : 0 < k) (hk' : 0 < k') {w z z' : SobolevSpace Ω p}
    (hz : IsTruncationOf k hk w z) (hz' : IsTruncationOf k' hk' w z') :
    ⇑(z' - z).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => trunc k' hk' (w.value x) - trunc k hk (w.value x) := by
  have e : (z' - z).value = z'.value - z.value := rfl
  rw [e]
  filter_upwards [Lp.coeFn_sub z'.value z.value, hz.1, hz'.1] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

/-- Strip-energy estimate (route step 3; DMM, proof of Theorem 3.1): testing the equation
`-div a(x, D w) = g - div F` with `T_{k'} w - T_k w` gives
`∫_{k ≤ |w| < k'} a(x, D w)·D w ≤ (k' - k) ∫ |g| + ∫ F·D(T_{k'} w - T_k w)`. -/
theorem RR4_strip_energy {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    {k k' : ℝ} (hk : 0 < k) (hk' : 0 < k') (hkk : k ≤ k') {w z z' : SobolevSpace Ω p}
    (hz : IsTruncationOf k hk w z) (hz' : IsTruncationOf k' hk' w z')
    (g : (Fin n → ℝ) → ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hg : Integrable g (volume.restrict (Ω : Set (Fin n → ℝ))))
    (h1 : Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x)))
      (WithLp.ofLp ((z' - z).grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (h2 : Integrable (fun x => g x * (z' - z).value x) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (heq : ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp ((z' - z).grad x)) =
      (∫ x in (Ω : Set (Fin n → ℝ)), g x * (z' - z).value x) +
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (F x) (WithLp.ofLp ((z' - z).grad x))) :
    ∫ x in (Ω : Set (Fin n → ℝ)),
        (if k ≤ |w.value x| ∧ |w.value x| < k' then
          dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) else 0) ≤
      (k' - k) * (∫ x in (Ω : Set (Fin n → ℝ)), |g x|) +
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (F x) (WithLp.ofLp ((z' - z).grad x)) := by
  have hL : ∫ x in (Ω : Set (Fin n → ℝ)),
      (if k ≤ |w.value x| ∧ |w.value x| < k' then
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) else 0) =
      ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp ((z' - z).grad x)) := by
    refine integral_congr_ae ?_
    filter_upwards [RR4_strip_grad hk hk' hkk hz hz'] with x hx
    rw [hx]
    split_ifs
    · rfl
    · simp [dot]
  have hgz : ∫ x in (Ω : Set (Fin n → ℝ)), g x * (z' - z).value x ≤
      (k' - k) * ∫ x in (Ω : Set (Fin n → ℝ)), |g x| := by
    have hb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        ‖g x * (z' - z).value x‖ ≤ (k' - k) * |g x| := by
      filter_upwards [RR4_strip_value hk hk' hz hz'] with x hzx
      rw [hzx, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm (k' - k)]
      exact mul_le_mul_of_nonneg_left (RR4_abs_trunc_sub_le hk hk' hkk _) (abs_nonneg _)
    calc ∫ x in (Ω : Set (Fin n → ℝ)), g x * (z' - z).value x
        ≤ ‖∫ x in (Ω : Set (Fin n → ℝ)), g x * (z' - z).value x‖ := Real.le_norm_self _
      _ ≤ ∫ x in (Ω : Set (Fin n → ℝ)), (k' - k) * |g x| :=
          norm_integral_le_of_norm_le (hg.abs.const_mul _) hb
      _ = (k' - k) * ∫ x in (Ω : Set (Fin n → ℝ)), |g x| := integral_const_mul _ _
  have _h1 := h1
  have _h2 := h2
  rw [hL, heq]
  linarith

/-! ### The truncations of the limit -/

/-- The truncation at height `k` commutes with the embedding `ℝ → EReal`. -/
theorem RR4_coe_trunc (k : ℝ) (hk : 0 < k) (t : ℝ) :
    ((trunc k hk t : ℝ) : EReal) = max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) (t : EReal))
        := by
  unfold trunc
  rw [EReal.coe_strictMono.monotone.map_max, EReal.coe_strictMono.monotone.map_min,
    EReal.coe_neg, min_comm]

/-- The extended-real truncation is finite. -/
theorem RR4_trunc_ne_top_bot (k : ℝ) (e : EReal) :
    max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) e) ≠ ⊤ ∧
      max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) e) ≠ ⊥ := by
  constructor
  · refine ne_top_of_le_ne_top (EReal.coe_ne_top (max (-k) k)) ?_
    rw [EReal.coe_strictMono.monotone.map_max, EReal.coe_neg]
    exact max_le_max le_rfl (min_le_left _ _)
  · refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-k)) ?_
    rw [EReal.coe_neg]
    exact le_max_left _ _

/-- The norm of `W^{1,p}_0(Ω)` is at most the sum of the `Lᵖ` norms of value and gradient. -/
theorem RR4_norm_le_value_grad {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (y : zeroTraceSubspace Ω p) :
    ‖y‖ ≤ ‖(y : SobolevSpace Ω p).value‖ + ‖(y : SobolevSpace Ω p).grad‖ :=
  withLp_ofReal_norm_le_add (p := p) ((y : SobolevSpace Ω p) : WithLp (ENNReal.ofReal p)
    (Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
      Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ)))))

/-- The value map `W^{1,p}_0(Ω) → Lᵖ(Ω)` as a continuous linear map. -/
@[expose] noncomputable def rr4ValueL (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1
    ≤ p)] :
    zeroTraceSubspace Ω p →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
  (WithLp.fstL _ ℝ _ _).comp
    ((sobolevSubmodule Ω p).subtypeL.comp (zeroTraceSubspace Ω p).subtypeL)

theorem RR4_valueL_apply {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (y : zeroTraceSubspace Ω p) : rr4ValueL Ω p y = (y : SobolevSpace Ω p).value :=
  rfl

/-- A continuous linear map sends a weak limit to the strong limit of the images, when the
latter exists. -/
theorem RR4_eq_of_weak {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (V : X →L[ℝ] Y) {Z : ℕ → X} {w : X} {f : Y}
    (hconv : ∀ ℓ : StrongDual ℝ X, Tendsto (fun j => ℓ (Z j)) atTop (𝓝 (ℓ w)))
    (hlim : Tendsto (fun j => V (Z j)) atTop (𝓝 f)) : V w = f := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ => ?_
  have h1 := hconv (ℓ.comp V)
  have h2 := (ℓ.continuous.tendsto _).comp hlim
  exact tendsto_nhds_unique h1 h2

/-- An element of `W^{1,p}(Ω)` is determined by its value: weak gradients are unique. -/
theorem RR4_ext_of_value {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {y y' : SobolevSpace Ω p}
    (h : ⇑y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ⇑y'.value) : y = y' := by
  have hp : 1 ≤ p := Fact.out
  have hv : y.value = y'.value := Lp.ext h
  have hloc : ∀ (w : SobolevSpace Ω p) (i : Fin n),
      LocallyIntegrableOn (fun x => w.grad x i) (Ω : Set (Fin n → ℝ)) volume := fun w i => by
    have hm : MemLp (fun x => w.grad x i) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp_memLp w.grad
    exact locallyIntegrableOn_of_locallyIntegrable_restrict
      (hm.locallyIntegrable (ENNReal.one_le_ofReal.2 hp))
  have hg := weakGradient_ae_eq (G := fun x i => y.grad x i) (H := fun x i => y'.grad x i)
    (fun i => hloc y i) (fun i => hloc y' i) fun i φ hφ hc hs => by
      have h1 : ∫ x in (Ω : Set (Fin n → ℝ)), y.value x * fderiv ℝ φ x (Pi.single i 1) =
          -∫ x in (Ω : Set (Fin n → ℝ)), y.grad x i * φ x := (y.property i φ hφ hc hs).2.2
      have h2 : ∫ x in (Ω : Set (Fin n → ℝ)), y'.value x * fderiv ℝ φ x (Pi.single i 1) =
          -∫ x in (Ω : Set (Fin n → ℝ)), y'.grad x i * φ x := (y'.property i φ hφ hc hs).2.2
      rw [hv] at h1
      linarith
  have hgr : y.grad = y'.grad := by
    refine Lp.ext ?_
    filter_upwards [hg] with x hx
    ext i
    exact congrFun hx i
  exact Subtype.ext (WithLp.ofLp_injective _ (Prod.ext hv hgr))

/-- If `w j → u` a.e. in the extended reals, the values of the truncations `T_k w j` converge in
`Lᵖ(Ω)` (dominated by `k`) to a class whose points are the extended-real truncations of `u`. -/
theorem RR4_trunc_values {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    (u : (Fin n → ℝ) → EReal) (w z : ℕ → SobolevSpace Ω p) (k : ℝ) (hk : 0 < k)
    (hz : ∀ j, IsTruncationOf k hk (w j) (z j))
    (hlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (((w j).value x : ℝ) : EReal)) atTop (𝓝 (u x))) :
    ∃ f : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (z j).value) atTop (𝓝 f) ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        ((f x : ℝ) : EReal) = max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) (u x)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨τ, hτ⟩ : ∃ τ : (Fin n → ℝ) → ℝ, τ = fun x =>
      (max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) (u x))).toReal := ⟨_, rfl⟩
  have hτcoe : ∀ x, ((τ x : ℝ) : EReal) =
      max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) (u x)) := fun x => by
    rw [hτ]
    exact EReal.coe_toReal (RR4_trunc_ne_top_bot k (u x)).1 (RR4_trunc_ne_top_bot k (u x)).2
  have hcont : Continuous fun e : EReal => max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) e) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hpt : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (z j).value x) atTop (𝓝 (τ x)) := by
    filter_upwards [hlim, ae_all_iff.2 fun j => (hz j).1] with x hx hzx
    have h := (hcont.tendsto (u x)).comp hx
    rw [← hτcoe] at h
    refine EReal.tendsto_coe.1 (h.congr fun j => ?_)
    simp only [Function.comp_apply]
    rw [hzx j, RR4_coe_trunc]
  have hτm : AEStronglyMeasurable τ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => Lp.aestronglyMeasurable (z j).value) hpt
  have hzb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ j, |(z j).value x| ≤ k := by
    filter_upwards [ae_all_iff.2 fun j => (hz j).1] with x hzx j
    rw [hzx j]
    exact abs_trunc_le_height k hk _
  have hτb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |τ x| ≤ k := by
    filter_upwards [hpt, hzb] with x hx hb
    exact le_of_tendsto' ((continuous_abs.tendsto _).comp hx) fun j => hb j
  have hτL : MemLp τ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    MemLp.of_bound hτm k (hτb.mono fun x hx => by rwa [Real.norm_eq_abs])
  have hkL : MemLp (fun _ : Fin n → ℝ => k) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := memLp_const k
  refine ⟨hτL.toLp τ, ?_, ?_⟩
  · refine tendsto_Lp_of_dominated _ _ (hkL.toLp _) ?_ ?_
    · filter_upwards [hzb, hτb, hτL.coeFn_toLp, hkL.coeFn_toLp] with x hb hτx h1 h2
      refine ⟨fun j => ?_, ?_⟩
      · rw [h2, Real.norm_eq_abs]
        exact hb j
      · rw [h1, h2, Real.norm_eq_abs]
        exact hτx
    · filter_upwards [hpt, hτL.coeFn_toLp] with x hx h1
      rw [h1]
      exact hx
  · filter_upwards [hτL.coeFn_toLp] with x hx
    rw [hx, hτcoe]

/-- Route step 2: under the energy bounds of a reaching sequence, the truncation `T_k u` of the
extended-real a.e. limit `u` is (the value of) an element of `W^{1,p}_0(Ω)`. The truncations
`T_k v j` are bounded in `W^{1,p}_0(Ω)` (`RR4_energy`), a subsequence converges weakly by
reflexivity,
and the values converge in `Lᵖ` to `T_k u` by dominated convergence, which identifies the weak
limit. -/
theorem RR4_trunc_limit {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {a₀ : (Fin n → ℝ) → ℝ} (ha₀ : Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧
      ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ)
    (u : (Fin n → ℝ) → EReal) (v : ℕ → zeroTraceSubspace Ω p)
    (g : ℕ → (Fin n → ℝ) → ℝ) (F : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hgi : ∀ j, Integrable (g j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {M : ℝ} (hM : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), |g j x| ≤ M)
    (hFm : ∀ j, MemLp (fun x => len (F j x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1)) ≤ 1)
    (hv : ∀ j, ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => g j x * (z : SobolevSpace Ω p).value x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), g j x * (z : SobolevSpace Ω p).value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
    (hlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (((v j : SobolevSpace Ω p).value x : ℝ) : EReal)) atTop (𝓝 (u x)))
    (k : ℝ) (hk : 0 < k) :
    ∃ T : zeroTraceSubspace Ω p, (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      (((T : SobolevSpace Ω p).value x : ℝ) : EReal) =
        max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) (u x))) ∧
      ∃ C : ℝ, ∀ Z : ℕ → zeroTraceSubspace Ω p,
        (∀ j, IsTruncationOf k hk (v j : SobolevSpace Ω p) (Z j : SobolevSpace Ω p)) →
        (∀ j, ‖Z j‖ ≤ C) ∧ ∀ ℓ : StrongDual ℝ (zeroTraceSubspace Ω p),
          Tendsto (fun j => ℓ (Z j)) atTop (𝓝 (ℓ T)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨K, hK0, hE⟩ := RR4_energy (Ω := Ω) hp hc₀
  -- the truncations `T_k v j` and their energy bound
  choose z hz using fun j => (exists_truncation k hk (v j : SobolevSpace Ω p)).exists
  have hz0 : ∀ j, z j ∈ zeroTraceSubspace Ω p :=
      fun j => RR4_truncW_mem_zero k hk (v j).property (hz j)
  let Z : ℕ → zeroTraceSubspace Ω p := fun j => ⟨z j, hz0 j⟩
  have hA₀ : 0 ≤ ∫ x in (Ω : Set (Fin n → ℝ)), a₀ x :=
    integral_nonneg_of_ae (hcoer.mono fun x hx => hx.1)
  set B : ℝ := 2 / c₀ * (k * M + (∫ x in (Ω : Set (Fin n → ℝ)), a₀ x) + K) with hB
  have hgradB : ∀ j, ‖(z j).grad‖ ^ p ≤ B := by
    intro j
    obtain ⟨h1, h2, h3, h4⟩ := hv j (Z j)
    have hen := hE a a₀ ha₀ hcoer k hk _ (z j) (hz j) (g j) (F j) (hgi j) (hFm j).1 h1 h2 h3 h4
    have e1 := mul_le_mul_of_nonneg_left (hM j) hk.le
    have e2 := mul_le_mul_of_nonneg_left (hFm j).2 hK0
    rw [← integral_Lp_norm_rpow, hB, div_mul_eq_mul_div, le_div_iff₀ hc₀]
    linarith
  have hgrad : ∀ j, ‖(z j).grad‖ ≤ max 1 B := by
    intro j
    rcases le_or_gt ‖(z j).grad‖ 1 with h | h
    · exact le_max_of_le_left h
    · refine le_max_of_le_right (le_trans ?_ (hgradB j))
      calc ‖(z j).grad‖ = ‖(z j).grad‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ‖(z j).grad‖ ^ p := Real.rpow_le_rpow_of_exponent_le h.le hp.le
  have hval : ∀ j, ‖(z j).value‖ ≤
      (measureUnivNNReal (volume.restrict (Ω : Set (Fin n → ℝ))) : ℝ) ^
        (ENNReal.ofReal p).toReal⁻¹ * k := by
    intro j
    refine Lp.norm_le_of_ae_bound hk.le ?_
    filter_upwards [(hz j).1] with x hx
    rw [hx, Real.norm_eq_abs]
    exact abs_trunc_le_height k hk _
  set C : ℝ := (measureUnivNNReal (volume.restrict (Ω : Set (Fin n → ℝ))) : ℝ) ^
        (ENNReal.ofReal p).toReal⁻¹ * k + max 1 B with hC
  have hbdd : ∀ j, ‖Z j‖ ≤ C :=
    fun j => (RR4_norm_le_value_grad (Z j)).trans (add_le_add (hval j) (hgrad j))
  -- the values converge in `Lᵖ` to the truncated limit
  obtain ⟨f, hfL, hf⟩ := RR4_trunc_values hΩ u (fun j => (v j : SobolevSpace Ω p)) z k hk hz hlim
  -- every weak subsequential limit has value `f`, hence is one element `T`
  have hlimit : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ (w : zeroTraceSubspace Ω p)
      (ψ : ℕ → ℕ), (w : SobolevSpace Ω p).value = f ∧ StrictMono ψ ∧
      ∀ ℓ : StrongDual ℝ (zeroTraceSubspace Ω p),
        Tendsto (fun j => ℓ (Z (ns (ψ j)))) atTop (𝓝 (ℓ w)) := by
    intro ns hns
    obtain ⟨w, ψ, hψ, hconv⟩ := @exists_weakly_convergent_subseq (zeroTraceSubspace Ω p)
      inferInstance inferInstance (reflexive_w1pZero Ω p hp) (fun j => Z (ns j))
      ⟨C, fun j => hbdd (ns j)⟩
    exact ⟨w, ψ, @RR4_eq_of_weak (zeroTraceSubspace Ω p) _ inferInstance inferInstance _ _
      (rr4ValueL Ω p) (fun j => Z (ns (ψ j))) w _ hconv
      ((hfL.comp hns).comp hψ.tendsto_atTop), hψ, hconv⟩
  obtain ⟨T, -, hTf, -, -⟩ := hlimit id tendsto_id
  refine ⟨T, ?_, C, fun Z' hZ' => ?_⟩
  · rw [hTf]
    exact hf
  have hZZ : ∀ j, Z' j = Z j := fun j =>
    Subtype.ext ((exists_truncation k hk (v j : SobolevSpace Ω p)).unique (hZ' j) (hz j))
  refine ⟨fun j => (hZZ j).symm ▸ hbdd j, fun ℓ => ?_⟩
  simp only [hZZ]
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨w, ψ, hwf, -, hconv⟩ := hlimit ns hns
  have hwT : w = T := Subtype.ext (RR4_ext_of_value (by rw [hwf, hTf]))
  exact ⟨ψ, hwT ▸ hconv ℓ⟩

/-! ### The flux functional -/

theorem RR4_dot_zero_right (ξ : Fin n → ℝ) : dot ξ 0 = 0 := by
  simp [dot]

/-! ### Hölder bounds for fluxes -/

/-- Hölder for an `L^{p'}` field against an `Lᵖ` gradient field. -/
theorem RR4_holder {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) {A : (Fin n → ℝ) → (Fin n → ℝ)}
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hA : MemLp (fun x => len (A x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (G : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    Integrable (fun x => dot (A x) (WithLp.ofLp (G x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      |∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp (G x))| ≤
        (∫ x in (Ω : Set (Fin n → ℝ)), len (A x) ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) * ‖G‖ := by
  have hp0 : 0 < p := by linarith
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    hpq.ennrealOfReal
  have hm : AEStronglyMeasurable (fun x => dot (A x) (WithLp.ofLp (G x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    continuous_dot.comp_aestronglyMeasurable
      (hAm.prodMk ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable G)))
  have hg : MemLp (fun x => ‖G x‖) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := (Lp.memLp G).norm
  have hbound : ∀ x, ‖dot (A x) (WithLp.ofLp (G x))‖ ≤ len (A x) * ‖G x‖ := by
    intro x
    rw [Real.norm_eq_abs, norm_ofLp_eq_len]
    exact abs_dot_le _ _
  have hprod : Integrable (fun x => len (A x) * ‖G x‖)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := hA.integrable_mul hg
  refine ⟨hprod.mono' hm (Eventually.of_forall hbound), ?_⟩
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun x => len_nonneg (A x))
    (Eventually.of_forall fun x => norm_nonneg (G x)) hA (by simpa using hg)
  have hgnorm : (∫ x in (Ω : Set (Fin n → ℝ)), ‖G x‖ ^ p) ^ (1 / p) = ‖G‖ := by
    rw [integral_Lp_norm_rpow, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne',
      Real.rpow_one]
  rw [hgnorm] at hH
  calc |∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp (G x))|
      = ‖∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp (G x))‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in (Ω : Set (Fin n → ℝ)), len (A x) * ‖G x‖ :=
        norm_integral_le_of_norm_le hprod (Eventually.of_forall hbound)
    _ ≤ _ := hH

/-- The flux `a(x, G)` of an `Lᵖ` gradient field is a.e. strongly measurable, with
`|a(x, G)| ≤ c₁ |G|^{p-1} + a₁ ∈ L^{p'}`. -/
theorem RR4_flux_memLp {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    (hp : 1 < p) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {c₁ : ℝ} (hc₁ : 0 < c₁) {a₁ : (Fin n → ℝ) → ℝ}
    (ha₁ : MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₁ x ∧
      ∀ ξ : Fin n → ℝ, len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (G : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    AEStronglyMeasurable (fun x => a x (WithLp.ofLp (G x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      MemLp (fun x => len (a x (WithLp.ofLp (G x)))) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have hp1 : 0 < p - 1 := by linarith
  have hAm : AEStronglyMeasurable (fun x => a x (WithLp.ofLp (G x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_caratheodory_comp ha ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable G))
  have hlenm : AEStronglyMeasurable (fun x => len (a x (WithLp.ofLp (G x))))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have hc : Continuous fun ξ : Fin n → ℝ => len ξ := by
      unfold len dot
      fun_prop
    exact hc.comp_aestronglyMeasurable hAm
  have hpow : MemLp (fun x => ‖G x‖ ^ (p - 1)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have h := (Lp.memLp G).norm_rpow_div (q := ENNReal.ofReal (p - 1))
      (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp1.le, ← ENNReal.ofReal_div_of_pos hp1] at h
    exact h
  have hbd : MemLp (fun x => c₁ * ‖G x‖ ^ (p - 1) + a₁ x) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := (hpow.const_mul c₁).add ha₁
  refine ⟨hAm, hbd.of_le hlenm ?_⟩
  filter_upwards [hgrow] with x hx
  rw [norm_len, Real.norm_eq_abs, abs_of_nonneg (by
    have := Real.rpow_nonneg (norm_nonneg (G x)) (p - 1)
    nlinarith [hx.1]), norm_ofLp_eq_len]
  exact hx.2 _

/-! ### Gradients of truncations of the limit -/

/-- The gradient vanishes a.e. on the level sets `{|w| = k}` (vanishing of the weak gradient on
null preimages). -/
theorem RR4_grad_zero_level {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (w : SobolevSpace Ω p) (k : ℝ) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |w.value x| = k → w.grad x = 0 := by
  have hp : 1 ≤ p := Fact.out
  have hZ : volume ({-k, k} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  filter_upwards [grad_zero_on_null_preimage hp (memSobolevLoc_of_sobolevSpace hp w) hZ] with x
      hx habs
  have hk0 : 0 ≤ k := habs ▸ abs_nonneg _
  have hmem : w.value x ∈ ({-k, k} : Set ℝ) := by
    rcases (abs_eq hk0).1 habs with h | h
    · exact Or.inr h
    · exact Or.inl h
  have h' := hx hmem
  ext i
  simpa using congrFun h' i

/-- If `y' = T_k y` a.e. (values), then `D y' = D y` a.e. on `{|y| < k}` (the interior truncation
gradient formula and uniqueness). -/
theorem RR4_grad_eq_of_trunc {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (k : ℝ) (hk : 0 < k) {y y' : SobolevSpace Ω p}
    (h : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), y'.value x = trunc k hk (y.value x)) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |y.value x| < k → y'.grad x = y.grad x := by
  obtain ⟨t, ht⟩ := (exists_truncation k hk y).exists
  have h' : (fun x => trunc k hk (y.value x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      y'.value := h.mono fun x hx => hx.symm
  have hty : t = y' := RR4_ext_of_value (ht.1.trans h')
  subst hty
  filter_upwards [ht.2] with x hx hlt
  rw [hx]
  simp [hlt]

/-- Nested truncations in a linear order: `T_k ∘ T_{k'} = T_k` for `k ≤ k'`. -/
theorem RR4_max_min_nested {α : Type*} [LinearOrder α] {l l' r r' : α} (hl : l' ≤ l)
    (hlr : l ≤ r) (hr : r ≤ r') (e : α) :
    max l (min r (max l' (min r' e))) = max l (min r e) := by
  simp only [max_def, min_def]
  split_ifs <;> first | rfl | order

/-- If the extended-real truncation of `e` at height `k` is a real number of modulus `< k`, then
`e` is that number. -/
theorem RR4_eq_of_trunc_lt {k τ : ℝ} {e : EReal}
    (h : ((τ : ℝ) : EReal) = max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) e)) (hτ : |τ| < k) :
    e = (τ : EReal) := by
  have h1 : -((k : ℝ) : EReal) < (τ : EReal) := by
    rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
    linarith [neg_abs_le τ]
  have h2 : (τ : EReal) < ((k : ℝ) : EReal) := by
    rw [EReal.coe_lt_coe_iff]
    linarith [le_abs_self τ]
  have hkk : -((k : ℝ) : EReal) < ((k : ℝ) : EReal) := h1.trans h2
  rcases le_or_gt e (-((k : ℝ) : EReal)) with hle | hgt
  · rw [min_eq_right (hle.trans hkk.le), max_eq_left hle] at h
    rw [h] at h1
    exact absurd h1 (lt_irrefl _)
  · rcases le_or_gt ((k : ℝ) : EReal) e with hge | hlt
    · rw [min_eq_left hge, max_eq_right hkk.le] at h
      rw [h] at h2
      exact absurd h2 (lt_irrefl _)
    · rw [min_eq_right hlt.le, max_eq_right hgt.le] at h
      exact h.symm

/-! ### Weak limits identified by their values -/

/-- A bounded sequence in `W^{1,p}_0(Ω)` whose values converge in `Lᵖ` to `f` converges weakly
(the whole sequence) to the element with value `f` by weak subsequence compactness and uniqueness
of weak gradients. -/
theorem RR4_weak_of_value {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) (Y : ℕ → zeroTraceSubspace Ω p) {C : ℝ} (hC : ∀ j, ‖Y j‖ ≤ C)
    {f : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ)))}
    (hf : Tendsto (fun j => (Y j : SobolevSpace Ω p).value) atTop (𝓝 f)) :
    ∃ Y₀ : zeroTraceSubspace Ω p, (Y₀ : SobolevSpace Ω p).value = f ∧
      ∀ ℓ : StrongDual ℝ (zeroTraceSubspace Ω p), Tendsto (fun j => ℓ (Y j)) atTop (𝓝 (ℓ Y₀)) := by
  have hlimit : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ (w : zeroTraceSubspace Ω p)
      (ψ : ℕ → ℕ), (w : SobolevSpace Ω p).value = f ∧
      ∀ ℓ : StrongDual ℝ (zeroTraceSubspace Ω p),
        Tendsto (fun j => ℓ (Y (ns (ψ j)))) atTop (𝓝 (ℓ w)) := by
    intro ns hns
    obtain ⟨w, ψ, hψ, hconv⟩ := @exists_weakly_convergent_subseq (zeroTraceSubspace Ω p)
      inferInstance inferInstance (reflexive_w1pZero Ω p hp) (fun j => Y (ns j))
      ⟨C, fun j => hC (ns j)⟩
    exact ⟨w, ψ, @RR4_eq_of_weak (zeroTraceSubspace Ω p) _ inferInstance inferInstance _ _
      (rr4ValueL Ω p) (fun j => Y (ns (ψ j))) w _ hconv
      ((hf.comp hns).comp hψ.tendsto_atTop), hconv⟩
  obtain ⟨T, -, hTf, -⟩ := hlimit id tendsto_id
  refine ⟨T, hTf, fun ℓ => Filter.tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨w, ψ, hwf, hconv⟩ := hlimit ns hns
  have hwT : w = T := Subtype.ext (RR4_ext_of_value (by rw [hwf, hTf]))
  exact ⟨ψ, hwT ▸ hconv ℓ⟩

end PLaplace.Testing
