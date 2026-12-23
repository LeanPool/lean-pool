/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Reflexivity of the Sobolev graphs

Reflexivity of a real normed space `X` is surjectivity of
`NormedSpace.inclusionInDoubleDual ℝ X`.

* `W5_reflexive_of_continuousLinearEquiv`, `W5_reflexive_prod`,
  `W5_reflexive_of_isClosed_submodule`: reflexivity passes to isomorphic spaces, to products and
  to closed subspaces (Hahn–Banach extension and separation).
* `W5_helly`, `W5_exists_near_of_uniformConvex`, `W5_reflexive_of_uniformConvex`:
  **Milman–Pettis**. A two-functional Helly lemma (separation in `ℝ × ℝ`) and uniform convexity
  give, for each `ξ` in the bidual and `ε > 0`, an `x₀` with `|ξ g - g x₀| ≤ ε ‖g‖` for all `g`;
  these `x₀` form a Cauchy sequence whose limit `x` has `ξ = J x`. Only norms of elements of `X`
  and of real numbers are used, never the norm or topology of the bidual.
* `W5_scalar_gap`, `W5_pointwise`, `W5_uniformConvexSpace_Lp`, `W5_reflexive_Lp`: `Lᵖ(μ; E)` is
  uniformly convex for `1 < p < ∞` and uniformly convex `E` (here `ℝ` and `EuclideanSpace`, inner
  product spaces). The pointwise inequality
  `‖a + b‖ᵖ + (1 - c) max (‖a - b‖ᵖ - η (‖a‖ᵖ + ‖b‖ᵖ)) 0 ≤ 2^(p-1) (‖a‖ᵖ + ‖b‖ᵖ)` comes from
  uniform convexity of `E` and a compactness gap for `t ↦ tᵖ` on `[0, 1]`; integrating it gives
  the uniform convexity of `Lᵖ`. No Clarkson or Hanner inequality is needed.
* `reflexive_w1p`: `W^{1,r}(Ω)` is a closed subspace (the closed Sobolev graph theorem) of the
`r`-product
  `Lʳ(Ω) × Lʳ(Ω; ℝⁿ)`, which is isomorphic to the product of two reflexive `Lʳ` spaces.
  `reflexive_w1pZero`: `W^{1,r}_0(Ω)` is closed in `W^{1,r}(Ω)`.
  `reflexive_of_isClosed_submodule`: the public closed-subspace statement.
-/

public section

open Filter Topology

namespace PLaplace

section General

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- Reflexivity passes to a space isomorphic to a reflexive one. -/
theorem W5_reflexive_of_continuousLinearEquiv (e : X ≃L[ℝ] Y)
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) := by
  intro Φ
  obtain ⟨y, hy⟩ :=
    hY (Φ.comp ((ContinuousLinearMap.compL ℝ X Y ℝ).flip (e : X →L[ℝ] Y)))
  refine ⟨e.symm y, ContinuousLinearMap.ext fun f => ?_⟩
  have h : (f.comp (e.symm : Y →L[ℝ] X)) y =
      Φ ((f.comp (e.symm : Y →L[ℝ] X)).comp (e : X →L[ℝ] Y)) :=
    congrArg (fun ψ : StrongDual ℝ (StrongDual ℝ Y) => ψ (f.comp (e.symm : Y →L[ℝ] X))) hy
  have hf : (f.comp (e.symm : Y →L[ℝ] X)).comp (e : X →L[ℝ] Y) = f := by
    ext x
    simp
  rw [hf] at h
  rw [NormedSpace.dual_def, ← h]
  simp

/-- The product of two reflexive spaces is reflexive. -/
theorem W5_reflexive_prod
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (X × Y)) := by
  intro Φ
  obtain ⟨a, ha⟩ := hX (Φ.comp ((ContinuousLinearMap.compL ℝ (X × Y) X ℝ).flip
    (ContinuousLinearMap.fst ℝ X Y)))
  obtain ⟨b, hb⟩ := hY (Φ.comp ((ContinuousLinearMap.compL ℝ (X × Y) Y ℝ).flip
    (ContinuousLinearMap.snd ℝ X Y)))
  refine ⟨(a, b), ContinuousLinearMap.ext fun F => ?_⟩
  have hF : F = (F.comp (ContinuousLinearMap.inl ℝ X Y)).comp (ContinuousLinearMap.fst ℝ X Y) +
      (F.comp (ContinuousLinearMap.inr ℝ X Y)).comp (ContinuousLinearMap.snd ℝ X Y) := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [← map_add]
    simp
  have h1 : (F.comp (ContinuousLinearMap.inl ℝ X Y)) a =
      Φ ((F.comp (ContinuousLinearMap.inl ℝ X Y)).comp (ContinuousLinearMap.fst ℝ X Y)) :=
    congrArg (fun ψ : StrongDual ℝ (StrongDual ℝ X) =>
      ψ (F.comp (ContinuousLinearMap.inl ℝ X Y))) ha
  have h2 : (F.comp (ContinuousLinearMap.inr ℝ X Y)) b =
      Φ ((F.comp (ContinuousLinearMap.inr ℝ X Y)).comp (ContinuousLinearMap.snd ℝ X Y)) :=
    congrArg (fun ψ : StrongDual ℝ (StrongDual ℝ Y) =>
      ψ (F.comp (ContinuousLinearMap.inr ℝ X Y))) hb
  rw [NormedSpace.dual_def]
  conv_rhs => rw [hF]
  rw [map_add, ← h1, ← h2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]
  rw [← map_add]
  simp

/-- A closed subspace of a reflexive space is reflexive. -/
theorem W5_reflexive_of_isClosed_submodule
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (S : Submodule ℝ X) (hS : IsClosed (S : Set X)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ S) := by
  intro Φ
  obtain ⟨x, hx⟩ :=
    hX (Φ.comp ((ContinuousLinearMap.compL ℝ S X ℝ).flip S.subtypeL))
  have hval : ∀ f : StrongDual ℝ X, f x = Φ (f.comp S.subtypeL) := fun f =>
    congrArg (fun ψ : StrongDual ℝ (StrongDual ℝ X) => ψ f) hx
  have hxS : x ∈ S := by
    by_contra hxS
    obtain ⟨f, u, hfx, hfS⟩ := geometric_hahn_banach_point_closed S.convex hS hxS
    have hzero : f.comp S.subtypeL = 0 := by
      refine ContinuousLinearMap.ext fun b => ?_
      by_contra hne'
      have hne : f b ≠ 0 := by simpa using hne'
      have hb := hfS (((u - 1) / f b) • (b : X)) (S.smul_mem _ b.2)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hb
      linarith
    have h0 := hfS 0 S.zero_mem
    have h1 := hval f
    rw [hzero, map_zero] at h1
    rw [map_zero] at h0
    linarith
  refine ⟨⟨x, hxS⟩, ContinuousLinearMap.ext fun g => ?_⟩
  obtain ⟨f, hf, -⟩ := exists_extension_norm_eq S g
  have hfg : f.comp S.subtypeL = g := ContinuousLinearMap.ext fun y => hf y
  rw [NormedSpace.dual_def]
  calc g ⟨x, hxS⟩ = f x := (hf _).symm
    _ = Φ (f.comp S.subtypeL) := hval f
    _ = Φ g := by rw [hfg]

/-- Helly-type approximation: an element of norm at most `R` of the bidual is approximated, on two
given functionals, by an element of the closed ball of radius `R`. -/
theorem W5_helly (ξ : StrongDual ℝ (StrongDual ℝ X)) {R : ℝ} (hR : 0 < R) (hξ : ‖ξ‖ ≤ R)
    (f g : StrongDual ℝ X) {η : ℝ} (hη : 0 < η) :
    ∃ x : X, ‖x‖ ≤ R ∧ |f x - ξ f| < η ∧ |g x - ξ g| < η := by
  set T : X →L[ℝ] ℝ × ℝ := f.prod g with hT
  have hconv : Convex ℝ (closure (T '' Metric.closedBall (0 : X) R)) :=
    ((convex_closedBall (0 : X) R).linear_image T.toLinearMap).closure
  by_cases hp : (ξ f, ξ g) ∈ closure (T '' Metric.closedBall (0 : X) R)
  · obtain ⟨y, ⟨x, hx, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hp η hη
    rw [Prod.dist_eq, max_lt_iff] at hd
    obtain ⟨hd1, hd2⟩ := hd
    simp only [Real.dist_eq, hT, ContinuousLinearMap.prod_apply] at hd1 hd2
    exact ⟨x, by simpa using hx, by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩
  · obtain ⟨φ, u, hφ, hu⟩ := geometric_hahn_banach_closed_point hconv isClosed_closure hp
    set h : StrongDual ℝ X := φ.comp T with hh
    have hlt : ∀ x : X, ‖x‖ ≤ R → h x < u := fun x hx =>
      hφ _ (subset_closure ⟨x, by simpa using hx, rfl⟩)
    have hu0 : 0 < u := by simpa using hlt 0 (by simpa using hR.le)
    have hnorm : ‖h‖ ≤ u / R := by
      refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_pos hu0 hR).le fun x hx => ?_
      have hRx : ‖R • x‖ ≤ R := by
        rw [norm_smul, hx, Real.norm_eq_abs, abs_of_pos hR, mul_one]
      have hRx' : ‖-(R • x)‖ ≤ R := by rwa [norm_neg]
      have h1 := hlt _ hRx
      have h2 := hlt _ hRx'
      rw [map_smul, smul_eq_mul] at h1
      rw [map_neg, map_smul, smul_eq_mul] at h2
      rw [Real.norm_eq_abs, le_div_iff₀ hR]
      rcases abs_cases (h x) with ⟨h', -⟩ | ⟨h', -⟩
      · rw [h', mul_comm]
        exact h1.le
      · rw [h', neg_mul, mul_comm]
        exact h2.le
    have hdecomp : ∀ a b : ℝ, φ (a, b) = a * φ (1, 0) + b * φ (0, 1) := by
      intro a b
      have : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by simp
      rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hh' : h = φ (1, 0) • f + φ (0, 1) • g := by
      refine ContinuousLinearMap.ext fun x => ?_
      rw [hh]
      simp only [ContinuousLinearMap.comp_apply, hT, ContinuousLinearMap.prod_apply,
        add_apply, smul_apply, smul_eq_mul]
      rw [hdecomp (f x) (g x)]
      ring
    have hξh : ξ h = φ (ξ f, ξ g) := by
      rw [hh', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hdecomp (ξ f) (ξ g)]
      ring
    have hle : ξ h ≤ u := by
      calc ξ h ≤ ‖ξ h‖ := Real.le_norm_self _
        _ ≤ ‖ξ‖ * ‖h‖ := ξ.le_opNorm h
        _ ≤ R * (u / R) := mul_le_mul hξ hnorm (norm_nonneg _) hR.le
        _ = u := mul_div_cancel₀ _ hR.ne'
    linarith

/-- In a uniformly convex space every element of the bidual is a norm limit of canonical images:
the approximation step of **Milman–Pettis**, stated through the functionals. -/
theorem W5_exists_near_of_uniformConvex [UniformConvexSpace X]
    (ξ : StrongDual ℝ (StrongDual ℝ X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : X, ∀ g : StrongDual ℝ X, |ξ g - g x₀| ≤ ε * ‖g‖ := by
  rcases (norm_nonneg ξ).eq_or_lt with h0 | hR
  · refine ⟨0, fun g => ?_⟩
    rw [map_zero, sub_zero, ← Real.norm_eq_abs]
    calc ‖ξ g‖ ≤ ‖ξ‖ * ‖g‖ := ξ.le_opNorm g
      _ = 0 := by rw [← h0, zero_mul]
      _ ≤ ε * ‖g‖ := mul_nonneg hε.le (norm_nonneg g)
  set R := ‖ξ‖ with hRdef
  obtain ⟨δ, hδ, hUC⟩ := exists_forall_closed_ball_dist_add_le_two_mul_sub X hε R
  obtain ⟨f, hf1, hf2⟩ : ∃ f : StrongDual ℝ X, ‖f‖ ≤ 1 ∧ R - δ / 2 < ξ f := by
    obtain ⟨f, hf1, hf2⟩ :=
      ξ.exists_lt_apply_of_lt_opNorm (r := R - δ / 2) (by linarith)
    rcases le_or_gt 0 (ξ f) with h | h
    · exact ⟨f, hf1.le, by rwa [Real.norm_eq_abs, abs_of_nonneg h] at hf2⟩
    · refine ⟨-f, by rw [norm_neg]; exact hf1.le, ?_⟩
      rw [map_neg]
      rwa [Real.norm_eq_abs, abs_of_neg h] at hf2
  have hκ0 : 0 < ξ f - (R - δ / 2) := by linarith
  obtain ⟨x₀, hx₀, hfx₀, -⟩ := W5_helly ξ hR le_rfl f f hκ0
  have hfx₀' : R - δ / 2 < f x₀ := by
    have := (abs_lt.1 hfx₀).1
    linarith
  have hclose : ∀ x : X, ‖x‖ ≤ R → R - δ / 2 < f x → ‖x - x₀‖ < ε := by
    intro x hx hfx
    by_contra hcon
    rw [not_lt] at hcon
    have h1 := hUC hx hx₀ hcon
    have h2 : f (x + x₀) ≤ ‖x + x₀‖ := by
      calc f (x + x₀) ≤ ‖f (x + x₀)‖ := Real.le_norm_self _
        _ ≤ ‖f‖ * ‖x + x₀‖ := f.le_opNorm _
        _ ≤ 1 * ‖x + x₀‖ := by gcongr
        _ = ‖x + x₀‖ := one_mul _
    rw [map_add] at h2
    linarith
  refine ⟨x₀, fun g => ?_⟩
  refine le_of_forall_pos_lt_add fun η hη => ?_
  obtain ⟨x, hx, hfx, hgx⟩ := W5_helly ξ hR le_rfl f g (lt_min hη hκ0)
  have hfx' : R - δ / 2 < f x := by
    have := (abs_lt.1 hfx).1
    have := min_le_right η (ξ f - (R - δ / 2))
    linarith
  have hxx := hclose x hx hfx'
  have hgx' : |g x - ξ g| < η := hgx.trans_le (min_le_left _ _)
  have hgxx : ‖g (x - x₀)‖ ≤ ‖g‖ * ‖x - x₀‖ := g.le_opNorm _
  have hm : ‖g‖ * ‖x - x₀‖ ≤ ‖g‖ * ε :=
    mul_le_mul_of_nonneg_left hxx.le (norm_nonneg g)
  rw [map_sub, Real.norm_eq_abs] at hgxx
  have htri : |ξ g - g x₀| ≤ |g x - ξ g| + |g x - g x₀| := by
    calc |ξ g - g x₀| = |(ξ g - g x) + (g x - g x₀)| := by ring_nf
      _ ≤ |ξ g - g x| + |g x - g x₀| := abs_add_le _ _
      _ = |g x - ξ g| + |g x - g x₀| := by rw [abs_sub_comm (ξ g)]
  linarith [mul_comm ε ‖g‖]

/-- **Milman–Pettis**: a uniformly convex real Banach space is reflexive. -/
theorem W5_reflexive_of_uniformConvex [CompleteSpace X] [UniformConvexSpace X] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) := by
  intro ξ
  have hk : ∀ k : ℕ, ∃ x : X,
      ∀ g : StrongDual ℝ X, |ξ g - g x| ≤ 1 / ((k : ℝ) + 1) * ‖g‖ := fun k =>
    W5_exists_near_of_uniformConvex ξ Nat.one_div_pos_of_nat
  choose x hx using hk
  have hdist : ∀ k m : ℕ, dist (x k) (x m) ≤ 1 / ((k : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by
    intro k m
    rw [dist_eq_norm]
    refine NormedSpace.norm_le_dual_bound ℝ _ (by positivity) fun g => ?_
    rw [map_sub, Real.norm_eq_abs]
    have h1 := hx k g
    have h2 := hx m g
    calc |g (x k) - g (x m)| = |(ξ g - g (x m)) - (ξ g - g (x k))| := by ring_nf
      _ ≤ |ξ g - g (x m)| + |ξ g - g (x k)| := abs_sub _ _
      _ ≤ _ := by linarith
  have hcauchy : CauchySeq x := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hdist n N
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    linarith
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨y, ContinuousLinearMap.ext fun g => ?_⟩
  rw [NormedSpace.dual_def]
  have hlim1 : Tendsto (fun k => g (x k)) atTop (𝓝 (g y)) :=
    (g.continuous.tendsto y).comp hy
  have hlim2 : Tendsto (fun k => g (x k)) atTop (𝓝 (ξ g)) := by
    have h0 : Tendsto (fun k : ℕ => ‖g‖ * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ‖g‖
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
      (fun k => ?_) h0)
    rw [Real.norm_eq_abs, abs_sub_comm, mul_comm]
    exact hx k g
  exact tendsto_nhds_unique hlim1 hlim2

end General

section UniformConvexLp

/-- Convexity of `t ↦ tᵠ`: `(s + t)ᵠ ≤ 2^(q-1) (sᵠ + tᵠ)`. -/
theorem W5_add_rpow_le {q : ℝ} (hq : 1 ≤ q) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s + t) ^ q ≤ 2 ^ (q - 1) * (s ^ q + t ^ q) := by
  have hc := (convexOn_rpow hq).2 (Set.mem_Ici.2 hs) (Set.mem_Ici.2 ht)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have hst : s + t = 2 * (1 / 2 * s + 1 / 2 * t) := by ring
  rw [hst, Real.mul_rpow (by norm_num) (by positivity)]
  calc (2 : ℝ) ^ q * (1 / 2 * s + 1 / 2 * t) ^ q
      ≤ 2 ^ q * (1 / 2 * s ^ q + 1 / 2 * t ^ q) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 2 ^ (q - 1) * (s ^ q + t ^ q) := by
        rw [Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]
        ring

/-- Strict convexity of `t ↦ tᵠ` for `1 < q`: `(1 + t)ᵠ < 2^(q-1) (1 + tᵠ)` for `t ≠ 1`. -/
theorem W5_one_add_rpow_lt {q : ℝ} (hq : 1 < q) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≠ 1) :
    (1 + t) ^ q < 2 ^ (q - 1) * (1 + t ^ q) := by
  have hc := (strictConvexOn_rpow hq).2 (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 ht)
    (Ne.symm ht1) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at hc
  have hst : 1 + t = 2 * (1 / 2 + 1 / 2 * t) := by ring
  rw [hst, Real.mul_rpow (by norm_num) (by positivity)]
  calc (2 : ℝ) ^ q * (1 / 2 + 1 / 2 * t) ^ q
      < 2 ^ q * (1 / 2 + 1 / 2 * t ^ q) :=
        mul_lt_mul_of_pos_left hc (by positivity)
    _ = 2 ^ (q - 1) * (1 + t ^ q) := by
        rw [Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]
        ring

/-- The scalar gap behind uniform convexity of `Lᵠ`, by compactness of `[0, 1]`. -/
theorem W5_scalar_gap {q : ℝ} (hq : 1 < q) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (min (2 - δ₀) (1 + t)) ^ q ≤ c * (2 ^ (q - 1) * (1 + t ^ q)) := by
  have hq0 : 0 < q := by linarith
  have hden : ∀ t : ℝ, 0 ≤ t → 0 < 2 ^ (q - 1) * (1 + t ^ q) := fun t ht => by positivity
  have hmin : ∀ t : ℝ, 0 ≤ t → 0 ≤ min (2 - δ₀) (1 + t) := fun t ht =>
    le_min (by linarith) (by linarith)
  set φ : ℝ → ℝ := fun t => (min (2 - δ₀) (1 + t)) ^ q / (2 ^ (q - 1) * (1 + t ^ q)) with hφ
  have hcont : ContinuousOn φ (Set.Icc 0 1) := by
    refine ContinuousOn.div ?_ ?_ (fun t ht => (hden t ht.1).ne')
    · exact ((continuous_const.min (continuous_const.add continuous_id)).continuousOn).rpow_const
        (fun t _ => Or.inr hq0.le)
    · exact continuousOn_const.mul (continuousOn_const.add
        (continuousOn_id.rpow_const fun t _ => Or.inr hq0.le))
  obtain ⟨t₀, ht₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one) hcont
  refine ⟨φ t₀, div_nonneg (Real.rpow_nonneg (hmin t₀ ht₀.1) _) (hden t₀ ht₀.1).le, ?_,
    fun t ht => ?_⟩
  · rw [hφ, div_lt_one (hden t₀ ht₀.1)]
    rcases ht₀.2.lt_or_eq with hlt | heq
    · calc (min (2 - δ₀) (1 + t₀)) ^ q ≤ (1 + t₀) ^ q :=
            Real.rpow_le_rpow (hmin t₀ ht₀.1) (min_le_right _ _) hq0.le
        _ < 2 ^ (q - 1) * (1 + t₀ ^ q) := W5_one_add_rpow_lt hq ht₀.1 hlt.ne
    · rw [heq]
      calc (min (2 - δ₀) (1 + 1)) ^ q ≤ (2 - δ₀) ^ q :=
            Real.rpow_le_rpow (hmin 1 zero_le_one) (min_le_left _ _) hq0.le
        _ < 2 ^ q := Real.rpow_lt_rpow (by linarith) (by linarith) hq0
        _ = 2 ^ (q - 1) * (1 + 1 ^ q) := by
            rw [Real.one_rpow, Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]
            ring
  · have h := isMaxOn_iff.1 hmax t ht
    rw [hφ, div_le_iff₀ (hden t ht.1)] at h
    exact h

/-- The scalar gap, homogeneous form: for `0 ≤ t ≤ s`,
`min ((2 - δ₀) s) (s + t) ^ q ≤ c 2^(q-1) (sᵠ + tᵠ)`. -/
theorem W5_scalar_gap_hom {q : ℝ} (hq : 1 < q) {δ₀ c : ℝ}
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (min (2 - δ₀) (1 + t)) ^ q ≤ c * (2 ^ (q - 1) * (1 + t ^ q)))
    (hδ₁ : δ₀ ≤ 1) {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    (min ((2 - δ₀) * s) (s + t)) ^ q ≤ c * (2 ^ (q - 1) * (s ^ q + t ^ q)) := by
  have hq0 : 0 < q := by linarith
  rcases (ht.trans hts).eq_or_lt with hs | hs
  · have ht0 : t = 0 := le_antisymm (hs ▸ hts) ht
    rw [← hs, ht0]
    simp [Real.zero_rpow hq0.ne']
  have hτ0 : 0 ≤ t / s := div_nonneg ht hs.le
  have hτ1 : t / s ≤ 1 := (div_le_one hs).2 hts
  have ht' : t = t / s * s := by field_simp
  have h := hc (t / s) ⟨hτ0, hτ1⟩
  have hm : 0 ≤ min (2 - δ₀) (1 + t / s) := le_min (by linarith) (by linarith)
  have e1 : min ((2 - δ₀) * s) (s + t) = min (2 - δ₀) (1 + t / s) * s := by
    rw [min_mul_of_nonneg _ _ hs.le, add_mul, one_mul, ← ht']
  have e2 : s ^ q + t ^ q = (1 + (t / s) ^ q) * s ^ q := by
    conv_lhs => rw [ht']
    rw [Real.mul_rpow hτ0 hs.le]
    ring
  rw [e1, e2, Real.mul_rpow hm hs.le]
  calc (min (2 - δ₀) (1 + t / s)) ^ q * s ^ q
      ≤ (c * (2 ^ (q - 1) * (1 + (t / s) ^ q))) * s ^ q :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = c * (2 ^ (q - 1) * ((1 + (t / s) ^ q) * s ^ q)) := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pointwise uniform-convexity inequality for `‖·‖ᵠ` on a uniformly convex space, with the
defect `max (‖a - b‖ᵠ - η (‖a‖ᵠ + ‖b‖ᵠ)) 0` that integrates to the `Lᵠ` statement. -/
theorem W5_pointwise [UniformConvexSpace E] {q : ℝ} (hq : 1 < q) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ a b : E,
      ‖a + b‖ ^ q + (1 - c) * max (‖a - b‖ ^ q - η * (‖a‖ ^ q + ‖b‖ ^ q)) 0 ≤
        2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q) := by
  have hq0 : 0 < q := by linarith
  have hε₁ : 0 < η ^ q⁻¹ := Real.rpow_pos_of_pos hη _
  obtain ⟨δ, hδ, hUC⟩ := exists_forall_closed_ball_dist_add_le_two_sub E hε₁
  set δ₀ := min δ 1 with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min hδ one_pos
  obtain ⟨c, hc0, hc1, hc⟩ := W5_scalar_gap hq hδ₀0 (min_le_right _ _)
  -- the case `‖b‖ ≤ ‖a‖` of the gap
  have key : ∀ a b : E, ‖b‖ ≤ ‖a‖ → η * (‖a‖ ^ q + ‖b‖ ^ q) ≤ ‖a - b‖ ^ q →
      ‖a + b‖ ^ q ≤ c * (2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q)) := by
    intro a b hba hD
    have hab : ‖a + b‖ ≤ (2 - δ₀) * ‖a‖ := by
      rcases (norm_nonneg a).eq_or_lt with ha | ha
      · have hb : ‖b‖ = 0 := le_antisymm (ha ▸ hba) (norm_nonneg b)
        calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
          _ = (2 - δ₀) * ‖a‖ := by rw [← ha, hb]; ring
      set s := ‖a‖ with hs
      have hDs : η ^ q⁻¹ * s ≤ ‖a - b‖ := by
        have h1 : (η ^ q⁻¹ * s) ^ q = η * s ^ q := by
          rw [Real.mul_rpow hε₁.le ha.le, ← Real.rpow_mul hη.le, inv_mul_cancel₀ hq0.ne',
            Real.rpow_one]
        have h2 : η * s ^ q ≤ ‖a - b‖ ^ q := by
          have : 0 ≤ η * ‖b‖ ^ q := by positivity
          nlinarith
        rw [← h1] at h2
        exact (Real.rpow_le_rpow_iff (by positivity) (norm_nonneg _) hq0).1 h2
      have hna : ‖s⁻¹ • a‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha, inv_mul_cancel₀ ha.ne']
      have hnb : ‖s⁻¹ • b‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha, inv_mul_le_iff₀ ha, mul_one]
        exact hba
      have hnd : η ^ q⁻¹ ≤ ‖s⁻¹ • a - s⁻¹ • b‖ := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha, le_inv_mul_iff₀ ha,
          mul_comm]
        exact hDs
      have h := hUC hna hnb hnd
      rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha, inv_mul_le_iff₀ ha]
        at h
      have : δ₀ ≤ δ := min_le_left _ _
      nlinarith
    have hmin : ‖a + b‖ ≤ min ((2 - δ₀) * ‖a‖) (‖a‖ + ‖b‖) := le_min hab (norm_add_le _ _)
    calc ‖a + b‖ ^ q ≤ (min ((2 - δ₀) * ‖a‖) (‖a‖ + ‖b‖)) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) hmin hq0.le
      _ ≤ c * (2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q)) :=
          W5_scalar_gap_hom hq hc (min_le_right _ _) (norm_nonneg b) hba
  have key' : ∀ a b : E, η * (‖a‖ ^ q + ‖b‖ ^ q) ≤ ‖a - b‖ ^ q →
      ‖a + b‖ ^ q ≤ c * (2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q)) := by
    intro a b hD
    rcases le_total ‖b‖ ‖a‖ with h | h
    · exact key a b h hD
    · have := key b a h (by rw [norm_sub_rev, add_comm]; exact hD)
      rwa [add_comm b a, add_comm (‖b‖ ^ q)] at this
  refine ⟨c, hc0, hc1, fun a b => ?_⟩
  have hS : ‖a + b‖ ^ q ≤ 2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q) :=
    (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le a b) hq0.le).trans
      (W5_add_rpow_le hq.le (norm_nonneg a) (norm_nonneg b))
  have hD : ‖a - b‖ ^ q ≤ 2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q) :=
    (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le a b) hq0.le).trans
      (W5_add_rpow_le hq.le (norm_nonneg a) (norm_nonneg b))
  rcases le_or_gt (‖a - b‖ ^ q - η * (‖a‖ ^ q + ‖b‖ ^ q)) 0 with h | h
  · rw [max_eq_right h, mul_zero, add_zero]
    exact hS
  · rw [max_eq_left h.le]
    have h1 := key' a b (by linarith)
    have h2 : 0 ≤ η * (‖a‖ ^ q + ‖b‖ ^ q) := by positivity
    have h3 : (1 - c) * (‖a - b‖ ^ q - η * (‖a‖ ^ q + ‖b‖ ^ q)) ≤
        (1 - c) * (2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

/-- `Lᵖ(μ; E)` is uniformly convex for `1 < p < ∞` and a uniformly convex `E`. -/
theorem W5_uniformConvexSpace_Lp {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    [UniformConvexSpace E] (p : ENNReal) [Fact (1 ≤ p)] (hp : 1 < p.toReal) :
    UniformConvexSpace (MeasureTheory.Lp E p μ) := by
  set q := p.toReal with hqdef
  have hq0 : 0 < q := by linarith
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, ENNReal.toReal_zero] at hqdef
    linarith
  have hpt : p ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at hqdef
    linarith
  have hnorm : ∀ f : MeasureTheory.Lp E p μ, ‖f‖ ^ q = ∫ x, ‖f x‖ ^ q ∂μ := by
    intro f
    rw [MeasureTheory.Lp.norm_def, MeasureTheory.toReal_eLpNorm,
      MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal hp0 hpt
        (MeasureTheory.Lp.aestronglyMeasurable f),
      ← Real.rpow_mul (MeasureTheory.integral_nonneg fun x => by positivity),
      inv_mul_cancel₀ hq0.ne', Real.rpow_one]
  have hint : ∀ f : MeasureTheory.Lp E p μ, MeasureTheory.Integrable (fun x => ‖f x‖ ^ q) μ :=
    fun f => (MeasureTheory.Lp.memLp f).integrable_norm_rpow hp0 hpt
  refine ⟨fun ε hε => ?_⟩
  set η := ε ^ q / 4 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨c, hc0, hc1, hpw⟩ := W5_pointwise (E := E) hp hη
  set κ := (1 - c) * (ε ^ q / 2) with hκdef
  have hκ : 0 < κ := mul_pos (by linarith) (by positivity)
  set M := max (2 ^ q - κ) 0 with hM
  have h2q : (0 : ℝ) < 2 ^ q := by positivity
  have hMlt : M ^ q⁻¹ < 2 := by
    have hM2 : M < 2 ^ q := max_lt (by linarith) h2q
    calc M ^ q⁻¹ < ((2 : ℝ) ^ q) ^ q⁻¹ :=
          Real.rpow_lt_rpow (le_max_right _ _) hM2 (inv_pos.2 hq0)
      _ = 2 := by
          rw [← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hq0.ne', Real.rpow_one]
  refine ⟨2 - M ^ q⁻¹, by linarith, fun f hf g hg hfg => ?_⟩
  have hFi := hint f
  have hGi := hint g
  have hSi : MeasureTheory.Integrable (fun x => ‖f x + g x‖ ^ q) μ := by
    refine (hint (f + g)).congr ?_
    filter_upwards [MeasureTheory.Lp.coeFn_add f g] with x hx
    rw [hx, Pi.add_apply]
  have hDi : MeasureTheory.Integrable (fun x => ‖f x - g x‖ ^ q) μ := by
    refine (hint (f - g)).congr ?_
    filter_upwards [MeasureTheory.Lp.coeFn_sub f g] with x hx
    rw [hx, Pi.sub_apply]
  set W : α → ℝ := fun x => max (‖f x - g x‖ ^ q - η * (‖f x‖ ^ q + ‖g x‖ ^ q)) 0 with hW
  have hWi : MeasureTheory.Integrable W μ :=
    (hDi.sub ((hFi.add hGi).const_mul η)).pos_part
  have hIS : ‖f + g‖ ^ q = ∫ x, ‖f x + g x‖ ^ q ∂μ := by
    rw [hnorm]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Lp.coeFn_add f g] with x hx
    rw [hx, Pi.add_apply]
  have hID : ‖f - g‖ ^ q = ∫ x, ‖f x - g x‖ ^ q ∂μ := by
    rw [hnorm]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Lp.coeFn_sub f g] with x hx
    rw [hx, Pi.sub_apply]
  have hIF : ∫ x, ‖f x‖ ^ q ∂μ = 1 := by rw [← hnorm, hf, Real.one_rpow]
  have hIG : ∫ x, ‖g x‖ ^ q ∂μ = 1 := by rw [← hnorm, hg, Real.one_rpow]
  -- first integrated inequality
  have hI1 : ∫ x, ‖f x + g x‖ ^ q ∂μ + (1 - c) * ∫ x, W x ∂μ ≤ 2 ^ (q - 1) * 2 := by
    have h := MeasureTheory.integral_mono
      (f := fun x => ‖f x + g x‖ ^ q + (1 - c) * W x)
      (g := fun x => 2 ^ (q - 1) * (‖f x‖ ^ q + ‖g x‖ ^ q))
      (hSi.add (hWi.const_mul (1 - c))) ((hFi.add hGi).const_mul (2 ^ (q - 1)))
      (fun x => hpw (f x) (g x))
    have hL : ∫ x, (‖f x + g x‖ ^ q + (1 - c) * W x) ∂μ =
        ∫ x, ‖f x + g x‖ ^ q ∂μ + (1 - c) * ∫ x, W x ∂μ := by
      rw [MeasureTheory.integral_add hSi (hWi.const_mul (1 - c)),
        MeasureTheory.integral_const_mul]
    have hR : ∫ x, 2 ^ (q - 1) * (‖f x‖ ^ q + ‖g x‖ ^ q) ∂μ = 2 ^ (q - 1) * 2 := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hFi hGi, hIF, hIG]
      norm_num
    linarith
  -- second integrated inequality
  have hI2 : ∫ x, ‖f x - g x‖ ^ q ∂μ ≤ η * 2 + ∫ x, W x ∂μ := by
    have h := MeasureTheory.integral_mono
      (f := fun x => ‖f x - g x‖ ^ q)
      (g := fun x => η * (‖f x‖ ^ q + ‖g x‖ ^ q) + W x)
      hDi (((hFi.add hGi).const_mul η).add hWi) (fun x => by
        have := le_max_left (‖f x - g x‖ ^ q - η * (‖f x‖ ^ q + ‖g x‖ ^ q)) 0
        simp only [hW]
        linarith)
    have hR : ∫ x, (η * (‖f x‖ ^ q + ‖g x‖ ^ q) + W x) ∂μ = η * 2 + ∫ x, W x ∂μ := by
      have hFG : MeasureTheory.Integrable (fun x => η * (‖f x‖ ^ q + ‖g x‖ ^ q)) μ :=
        (hFi.add hGi).const_mul η
      rw [MeasureTheory.integral_add hFG hWi, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add hFi hGi, hIF, hIG]
      norm_num
    linarith
  have hεq : ε ^ q ≤ ‖f - g‖ ^ q := Real.rpow_le_rpow hε.le hfg hq0.le
  have h2q' : (2 : ℝ) ^ (q - 1) * 2 = 2 ^ q := by
    rw [Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have hWlow : ε ^ q / 2 ≤ ∫ x, W x ∂μ := by
    rw [hID] at hεq
    linarith
  have hSup : ‖f + g‖ ^ q ≤ M := by
    rw [hIS]
    refine le_trans ?_ (le_max_left _ _)
    have : (1 - c) * (ε ^ q / 2) ≤ (1 - c) * ∫ x, W x ∂μ :=
      mul_le_mul_of_nonneg_left hWlow (by linarith)
    linarith
  have hfin : ‖f + g‖ ≤ M ^ q⁻¹ := by
    calc ‖f + g‖ = (‖f + g‖ ^ q) ^ q⁻¹ := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hq0.ne', Real.rpow_one]
      _ ≤ M ^ q⁻¹ := Real.rpow_le_rpow (by positivity) hSup (inv_pos.2 hq0).le
  linarith

/-- `Lᵖ(μ; E)` is reflexive for `1 < p < ∞` and a complete uniformly convex `E`. -/
theorem W5_reflexive_Lp {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    [CompleteSpace E] [UniformConvexSpace E] (p : ENNReal) [Fact (1 ≤ p)] (hp : 1 < p.toReal) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (MeasureTheory.Lp E p μ)) := by
  have := W5_uniformConvexSpace_Lp (E := E) μ p hp
  exact W5_reflexive_of_uniformConvex

end UniformConvexLp

/-- `W^{1,r}(Ω)` is reflexive for `1 < r`. -/
theorem reflexive_w1p {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ)
    [Fact (1 ≤ r)] (hr : 1 < r) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (SobolevSpace Ω r)) := by
  have hr' : 1 < (ENNReal.ofReal r).toReal := by
    rw [ENNReal.toReal_ofReal (by linarith)]
    exact hr
  have hA := W5_reflexive_Lp (E := ℝ)
    (MeasureTheory.volume.restrict (Ω : Set (Fin n → ℝ))) (ENNReal.ofReal r) hr'
  have hB := W5_reflexive_Lp (E := EuclideanSpace ℝ (Fin n))
    (MeasureTheory.volume.restrict (Ω : Set (Fin n → ℝ))) (ENNReal.ofReal r) hr'
  have hP := W5_reflexive_of_continuousLinearEquiv
    (WithLp.prodContinuousLinearEquiv (ENNReal.ofReal r) ℝ _ _) (W5_reflexive_prod hA hB)
  exact W5_reflexive_of_isClosed_submodule hP (sobolevSubmodule Ω r)
    (W1_isClosed_sobolevSubmodule Ω r)

/-- `W^{1,r}_0(Ω)` is reflexive for `1 < r`. -/
theorem reflexive_w1pZero {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ)
    [Fact (1 ≤ r)] (hr : 1 < r) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (zeroTraceSubspace Ω r)) := by
  exact W5_reflexive_of_isClosed_submodule (reflexive_w1p Ω r hr) (zeroTraceSubspace Ω r)
    (Submodule.isClosed_topologicalClosure _)

/-- A closed subspace of a reflexive real Banach space is reflexive. This applies to the
closed subspace of zero-mean functions. -/
theorem reflexive_of_isClosed_submodule {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (S : Submodule ℝ X) (hS : IsClosed (S : Set X)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ S) := by
  exact W5_reflexive_of_isClosed_submodule hX S hS

end PLaplace

end
