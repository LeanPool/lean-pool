/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SlodA
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Tactic.TypeStar

/-! # The integral equation `w = z + T (Φ(·, w))`

Chirka's proof of Słodkowski's theorem rests on the equation `∂Bar w = Φ(c, w)`, `w(∞) = z`, with
`Φ` Lipschitz in `w` and supported in `|c| ≤ 1`. We solve it by
continuation in a parameter and Banach's fixed point theorem (`continuation`); the a priori
estimate is variation of constants (`voc`). For each `c`
the value `w(c)` is a bijective function of `z` (`Coef.exists_solution`). -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real NNReal BoundedContinuousFunction

namespace MLC.Slod

/-! ## 1. Continuation -/

/--
**Continuation in a parameter.** If `K` is Lipschitz and the maps `x ↦ x - t K x`, `0 ≤ t ≤ 1`,
expand distances at least by a common factor `1 / N`,
then `x ↦ x - K x` is bijective. -/
theorem continuation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {K : X → X} {Λ N : ℝ} (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hK : ∀ x y, ‖K x - K y‖ ≤ Λ * ‖x - y‖)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, ‖x - y‖ ≤ N * ‖(x - t • K x) - (y - t • K y)‖) :
    Function.Bijective fun x => x - K x :=
  by
  obtain ⟨n, hn⟩ := exists_nat_gt (N * Λ)
  have hn0 : 0 < (n : ℝ) := (mul_nonneg hN hΛ).trans_lt hn
  have key : ∀ k : ℕ, k ≤ n → Function.Surjective fun x => x - ((k : ℝ) / n) • K x :=
    by
    intro k
    induction k with
    | zero => intro _ x; exact ⟨x, by simp⟩
    | succ k ih =>
      intro hk y
      obtain ⟨G, hG⟩ := (ih (by omega)).hasRightInverse
      have hG' : ∀ x, G x - ((k : ℝ) / n) • K (G x) = x := hG
      have ht : (k : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, by rw [div_le_one hn0]; exact_mod_cast (by omega : k ≤ n)⟩
      let S : X → X := fun x => G (y + ((1 : ℝ) / n) • K x)
      have hq : ((N * Λ / n).toNNReal : ℝ) = N * Λ / n :=
        Real.coe_toNNReal _ (by positivity)
      have hc : ContractingWith (N * Λ / n).toNNReal S :=
        by
        refine
          ⟨by rw [← NNReal.coe_lt_coe, hq, NNReal.coe_one, div_lt_one hn0]; exact hn,
            LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
        rw [dist_eq_norm, dist_eq_norm, hq]
        have h1 := h _ ht (S x) (S x')
        rw [hG', hG', add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (by positivity)] at h1
        calc
          _ ≤ _ := h1
          _ ≤ N * (1 / n * (Λ * ‖x - x'‖)) := by gcongr; exact hK x x'
          _ = _ := by ring
      obtain ⟨x, hx, -⟩ := hc.exists_fixedPoint 0 (edist_ne_top _ _)
      refine ⟨x, ?_⟩
      have h2 := hG' (y + ((1 : ℝ) / n) • K x)
      have h3 : G (y + ((1 : ℝ) / n) • K x) = x := hx
      rw [h3] at h2
      have h4 : (((k + 1 : ℕ) : ℝ) / n) • K x = ((k : ℝ) / n) • K x + ((1 : ℝ) / n) • K x :=
        by rw [← add_smul]; congr 1; push_cast; ring
      change x - _ = y
      rw [h4, ← sub_sub, h2]; abel
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · have h1 := h 1 ⟨zero_le_one, le_rfl⟩ x y
    simp only [one_smul] at h1
    rw [show x - K x = y - K y from hxy, sub_self, norm_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  · obtain ⟨x, hx⟩ := key n le_rfl y
    exact ⟨x, by simpa [div_self hn0.ne'] using hx⟩

/-! ## 2. A priori estimates -/

variable {B L : ℝ} {ψ φ η : ℂ → ℂ} {A E : ℝ}

/-- the size of the correction term in `voc` -/
lemma corr_le (h : Den L ψ) (hη : Measurable η) (hE : ∀ z, ‖η z‖ ≤ E) (z : ℂ) :
    ‖T (fun ζ => ψ ζ * (η ζ * exp (-T ψ ζ))) z‖ ≤ 3 * L * Real.exp (3 * L) * E :=
  by
  have h0 : Den (L * (E * Real.exp (3 * L))) fun ζ => ψ ζ * (η ζ * exp (-T ψ ζ)) :=
    h.mul (f := fun ζ => η ζ * exp (-T ψ ζ)) (hη.mul (measurable_exp.comp h.T_meas.neg))
      fun ζ => by
      rw [norm_mul]
      exact
        mul_le_mul (hE ζ) (norm_exp_le (by rw [norm_neg]; exact h.T_le ζ)) (norm_nonneg _)
          ((norm_nonneg _).trans (hE ζ))
  exact (h0.T_le z).trans (le_of_eq (by ring))

lemma apriori (h : Den L ψ) (hφ : Measurable φ) (hη : Measurable η) (hA : ∀ z, ‖φ z‖ ≤ A)
    (hE : ∀ z, ‖η z‖ ≤ E)
    (he : ∀ z, φ z = η z + T (fun ζ => ψ ζ * φ ζ) z) (z : ℂ) : ‖φ z‖ ≤ (1 + 3 * L * Real.exp (3 *
        L) * Real.exp (3 * L)) * E := by
  have h1 := corr_le h hη hE z
  rw [voc h hφ hη hA hE he z]
  calc _ ≤ ‖η z‖ + ‖exp (T ψ z)‖ * ‖T (fun ζ => ψ ζ * (η ζ * exp (-T ψ ζ))) z‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ E + Real.exp (3 * L) * (3 * L * Real.exp (3 * L) * E) :=
      add_le_add (hE z) (mul_le_mul (norm_exp_le (h.T_le z)) h1 (norm_nonneg _) (Real.exp_pos _).le)
    _ = _ := by ring

lemma apriori' (h : Den L ψ) (hφ : Measurable φ) (hη : Measurable η) (hA : ∀ z, ‖φ z‖ ≤ A)
    (hE : ∀ z, ‖η z‖ ≤ E) (c₀ : ℂ)
    (he : ∀ z, φ z = η z + (T (fun ζ => ψ ζ * φ ζ) z - T (fun ζ => ψ ζ * φ ζ) c₀)) (z : ℂ) :
    ‖φ z‖ ≤ (1 + 6 * L * Real.exp (3 * L) * Real.exp (3 * L)) * E :=
  by
  set κ := T (fun ζ => ψ ζ * φ ζ) c₀
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0)
  have hL := h.nonneg
  have h1 :
    ∀ z,
      φ z =
        η z + exp (T ψ z) * T (fun ζ => ψ ζ * (η ζ * exp (-T ψ ζ))) z - κ * exp (T ψ z) :=
    fun z =>
    by
    have h2 :=
      voc h hφ (hη.sub_const κ) hA (B := E + ‖κ‖)
        (fun z => (norm_sub_le _ _).trans (add_le_add_left (hE z) _))
        (fun z => by rw [he z]; ring) z
    have h3 := exp_id h.neg z
    simp only [T_neg, neg_mul] at h3
    have h4 :
      T (fun ζ => ψ ζ * ((η ζ - κ) * exp (-T ψ ζ))) z =
        T (fun ζ => ψ ζ * (η ζ * exp (-T ψ ζ))) z - κ * (1 - exp (-T ψ z)) :=
      by
      have hEm : Measurable fun ζ => exp (-T ψ ζ) := measurable_exp.comp h.T_meas.neg
      have hEb : ∀ ζ, ‖exp (-T ψ ζ)‖ ≤ Real.exp (3 * L) := fun ζ =>
        norm_exp_le (by rw [norm_neg]; exact h.T_le ζ)
      have k1 : Den (L * (E * Real.exp (3 * L))) fun ζ => ψ ζ * (η ζ * exp (-T ψ ζ)) :=
        h.mul (f := fun ζ => η ζ * exp (-T ψ ζ)) (hη.mul hEm) fun ζ => by
          rw [norm_mul]
          exact mul_le_mul (hE ζ) (hEb ζ) (norm_nonneg _) hE0
      have k2 : Den (L * (‖κ‖ * Real.exp (3 * L))) fun ζ => ψ ζ * (-κ * exp (-T ψ ζ)) :=
        h.mul (f := fun ζ => -κ * exp (-T ψ ζ)) (hEm.const_mul _) fun ζ => by
          rw [norm_mul, norm_neg]; exact mul_le_mul_of_nonneg_left (hEb ζ) (norm_nonneg _)
      have k3 := k1.T_add k2 z
      have k4 :
        T (fun ζ => ψ ζ * (-κ * exp (-T ψ ζ))) z = -κ * T (fun ζ => ψ ζ * exp (-T ψ ζ)) z :=
        by rw [← T_const_mul]; congr 1; funext ζ; ring
      rw [show
          (fun ζ => ψ ζ * ((η ζ - κ) * exp (-T ψ ζ))) = fun ζ =>
            ψ ζ * (η ζ * exp (-T ψ ζ)) + ψ ζ * (-κ * exp (-T ψ ζ))
          by funext ζ; ring,
        k3, k4, h3]
      ring
    have h6 : exp (T ψ z) * exp (-T ψ z) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [h2, h4]; linear_combination κ * h6
  have h2 : κ = T (fun ζ => ψ ζ * (η ζ * exp (-T ψ ζ))) c₀ :=
    by
    have h3 := h1 c₀
    have h4 : φ c₀ = η c₀ := by rw [he c₀, sub_self, add_zero]
    rw [h4] at h3
    refine mul_left_cancel₀ (exp_ne_zero (T ψ c₀)) ?_
    linear_combination h3
  have h3 := corr_le h hη hE z
  have h4 := corr_le h hη hE c₀
  rw [← h2] at h4
  have h5 := norm_exp_le (h.T_le z)
  rw [h1 z]
  calc
    _ ≤
        ‖η z‖ + ‖exp (T ψ z)‖ * ‖T (fun ζ => ψ ζ * (η ζ * exp (-T ψ ζ))) z‖ +
          ‖κ‖ * ‖exp (T ψ z)‖ :=
      by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul κ, ← norm_mul (exp _)]
      exact add_le_add_left (norm_add_le _ _) _
    _ ≤
        E + Real.exp (3 * L) * (3 * L * Real.exp (3 * L) * E) +
          (3 * L * Real.exp (3 * L) * E) * Real.exp (3 * L) :=
      by
      gcongr
      exact hE z
    _ = _ := by ring

/-! ## 3. The equation -/

/-- the right side of the equation `∂Bar w = Φ(c, w)` -/
structure Coef (B L : ℝ) (Φ : ℂ → ℂ → ℂ) : Prop where
  cont : Continuous fun p : ℂ × ℂ => Φ p.1 p.2
  bd : ∀ c w, ‖Φ c w‖ ≤ B
  supp : ∀ c w, 1 < ‖c‖ → Φ c w = 0
  lip : ∀ c w w', ‖Φ c w - Φ c w'‖ ≤ L * ‖w - w'‖

variable {Φ : ℂ → ℂ → ℂ}

lemma Coef.L_nonneg (h : Coef B L Φ) : 0 ≤ L := by
  have := (norm_nonneg _).trans (h.lip 0 1 0)
  simpa using this

lemma Coef.den (h : Coef B L Φ) {w : ℂ → ℂ} (hw : Continuous w) : Den B fun c => Φ c (w c) :=
  ⟨(h.cont.comp (continuous_id.prodMk hw)).measurable, fun _ => h.bd _ _, fun _ hc => h.supp _ _ hc⟩

/-- the operator `w ↦ T (Φ(·, w))` -/
noncomputable def Coef.K (h : Coef B L Φ) (w : ℂ →ᵇ ℂ) : ℂ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (T fun c => Φ c (w c))
    (h.den w.continuous).T_cont (3 * B) (h.den w.continuous).T_le

lemma Coef.K_apply (h : Coef B L Φ) (w : ℂ →ᵇ ℂ) (c : ℂ) : h.K w c = T (fun c => Φ c (w c)) c := rfl

/-- the difference quotient of `t Φ` along two functions -/
lemma Coef.quot (h : Coef B L Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {w w' : ℂ → ℂ}
    (hw : Continuous w) (hw' : Continuous w') :
    ∃ ψ, Den L ψ ∧ ∀ ζ, ψ ζ * (w ζ - w' ζ) = t * (Φ ζ (w ζ) - Φ ζ (w' ζ)) :=
  by
  refine
    ⟨fun ζ => t * (Φ ζ (w ζ) - Φ ζ (w' ζ)) / (w ζ - w' ζ),
      ⟨?_, fun ζ => ?_, fun ζ hζ => ?_⟩, fun ζ => ?_⟩
  · exact
      (((h.den hw).meas.sub (h.den hw').meas).const_mul _).div
        (hw.measurable.sub hw'.measurable)
  · rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    refine div_le_of_le_mul₀ (norm_nonneg _) h.L_nonneg ?_
    calc
      _ ≤ 1 * ‖Φ ζ (w ζ) - Φ ζ (w' ζ)‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h.lip _ _ _
  · rw [h.supp ζ _ hζ, h.supp ζ _ hζ]; simp
  · by_cases h0 : w ζ - w' ζ = 0
    · rw [sub_eq_zero.1 h0]; simp
    · field_simp

lemma Coef.K_sub (h : Coef B L Φ) {t : ℝ} (w w' : ℂ →ᵇ ℂ) {ψ : ℂ → ℂ}
    (hψ : ∀ ζ, ψ ζ * (w ζ - w' ζ) = t * (Φ ζ (w ζ) - Φ ζ (w' ζ))) (z : ℂ) :
    T (fun ζ => ψ ζ * (w ζ - w' ζ)) z = t * (h.K w z - h.K w' z) :=
  by
  simp only [hψ, T_const_mul]
  rw [h.K_apply, h.K_apply, sub_eq_add_neg, ← T_neg, ←
    (h.den w.continuous).T_add (h.den w'.continuous).neg]
  simp only [sub_eq_add_neg]

lemma Coef.K_lip (h : Coef B L Φ) (w w' : ℂ →ᵇ ℂ) (z : ℂ) :
    ‖h.K w z - h.K w' z‖ ≤ 3 * L * ‖w - w'‖ :=
  by
  obtain ⟨ψ, h1, h2⟩ := h.quot (t := 1) ⟨zero_le_one, le_rfl⟩ w.continuous w'.continuous
  have h3 := h.K_sub w w' h2 z
  rw [ofReal_one, one_mul] at h3
  rw [← h3]
  have h4 : Den (L * ‖w - w'‖) fun ζ => ψ ζ * (w ζ - w' ζ) :=
    h1.mul (w.continuous.sub w'.continuous).measurable fun ζ => (w - w').norm_coe_le_norm ζ
  exact (h4.T_le z).trans (le_of_eq (by ring))

/-- the operator is `1 - K`-bijective -/
theorem Coef.bij (h : Coef B L Φ) : Function.Bijective fun w : ℂ →ᵇ ℂ => w - h.K w :=
  by
  have hL := h.L_nonneg
  refine
    continuation (Λ := 3 * L) (N := 1 + 3 * L * Real.exp (3 * L) * Real.exp (3 * L))
      (by positivity) (by positivity) (fun w w' => ?_) fun t ht w w' => ?_
  · exact (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => h.K_lip w w' z
  · obtain ⟨ψ, h1, h2⟩ := h.quot ht w.continuous w'.continuous
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => ?_
    refine
      apriori (φ := fun z => w z - w' z) (η := fun z =>
        (w - t • h.K w - (w' - t • h.K w')) z) h1
        (w.continuous.sub w'.continuous).measurable
        (BoundedContinuousFunction.continuous _).measurable
        (fun z => (w - w').norm_coe_le_norm z)
        (fun z => BoundedContinuousFunction.norm_coe_le_norm _ z) (fun z => ?_) z
    rw [h.K_sub w w' h2 z]
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, real_smul];
    ring

/-- the operator with value `0` at `c₀` -/
theorem Coef.bij' (h : Coef B L Φ) (c₀ : ℂ) :
    Function.Bijective fun w : ℂ →ᵇ ℂ =>
      w - (h.K w - BoundedContinuousFunction.const ℂ (h.K w c₀)) :=
  by
  have hL := h.L_nonneg
  refine
    continuation (K := fun w : ℂ →ᵇ ℂ =>
      h.K w - BoundedContinuousFunction.const ℂ (h.K w c₀)) (Λ := 6 * L) (N :=
      1 + 6 * L * Real.exp (3 * L) * Real.exp (3 * L)) (by positivity) (by positivity)
      (fun w w' => ?_) fun t ht w w' => ?_
  · refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => ?_
    have e :
      (h.K w - BoundedContinuousFunction.const ℂ (h.K w c₀) -
            (h.K w' - BoundedContinuousFunction.const ℂ (h.K w' c₀)))
          z =
        (h.K w z - h.K w' z) - (h.K w c₀ - h.K w' c₀) := by
      simp only [FunLike.coe_sub, Pi.sub_apply, BoundedContinuousFunction.const_apply]; ring
    rw [e]
    have h1 := h.K_lip w w' z
    have h2 := h.K_lip w w' c₀
    have h3 := norm_sub_le (h.K w z - h.K w' z) (h.K w c₀ - h.K w' c₀)
    linarith
  · obtain ⟨ψ, h1, h2⟩ := h.quot ht w.continuous w'.continuous
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => ?_
    refine
      apriori' (φ := fun z => w z - w' z) (η := fun z =>
        (w - t • (h.K w - BoundedContinuousFunction.const ℂ (h.K w c₀)) -
            (w' - t • (h.K w' - BoundedContinuousFunction.const ℂ (h.K w' c₀))))
          z)
        h1 (w.continuous.sub w'.continuous).measurable
        (BoundedContinuousFunction.continuous _).measurable
        (fun z => (w - w').norm_coe_le_norm z)
        (fun z => BoundedContinuousFunction.norm_coe_le_norm _ z) c₀ (fun z => ?_) z
    rw [h.K_sub w w' h2 z, h.K_sub w w' h2 c₀]
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, real_smul,
      BoundedContinuousFunction.const_apply];
    ring

/--
**The equation `w = z + T (Φ(·, w))`** has for each `z` exactly one bounded continuous solution `W
z`, and for each `c` the map `z ↦ W z c` is a bijection of
the plane. -/
theorem Coef.exists_solution (h : Coef B L Φ) :
    ∃ W : ℂ → ℂ → ℂ,
      (∀ z, Continuous (W z)) ∧
        (∀ z c, W z c = z + T (fun ζ => Φ ζ (W z ζ)) c) ∧
          (∀ c, Function.Bijective fun z => W z c) ∧
            ∀ (z : ℂ) (f : ℂ → ℂ),
              Continuous f →
                (∃ M : ℝ, ∀ c, ‖f c‖ ≤ M) →
                  (∀ c, f c = z + T (fun ζ => Φ ζ (f ζ)) c) → f = W z :=
  by
  choose W hW using fun z : ℂ => h.bij.2 (BoundedContinuousFunction.const ℂ z)
  have hW1 : ∀ z c, W z c = z + T (fun ζ => Φ ζ (W z ζ)) c := fun z c =>
    by
    have h1 := congrArg (fun f : ℂ →ᵇ ℂ => f c) (hW z)
    simp only [FunLike.coe_sub, Pi.sub_apply, BoundedContinuousFunction.const_apply] at h1
    rw [← h.K_apply]; linear_combination h1
  have huniq :
    ∀ (z : ℂ) (w : ℂ →ᵇ ℂ), (∀ c, w c = z + T (fun ζ => Φ ζ (w ζ)) c) → w = W z :=
    fun z w hw => by
    refine h.bij.1 ((?_ : w - h.K w = _).trans (hW z).symm)
    ext c
    simp only [FunLike.coe_sub, Pi.sub_apply, BoundedContinuousFunction.const_apply]
    rw [h.K_apply, hw c]; ring
  refine
    ⟨fun z => W z, fun z => (W z).continuous, hW1, fun c =>
      ⟨fun z z' hz => ?_, fun ω => ?_⟩, fun z f hf ⟨M, hM⟩ he => ?_⟩
  · have hz' : W z c = W z' c := hz
    obtain ⟨ψ, h1, h2⟩ :=
      h.quot (t := 1) ⟨zero_le_one, le_rfl⟩ (W z).continuous (W z').continuous
    have h3 :=
      voc_const (φ := fun c => W z c - W z' c) (δ := z - z') h1
        ((W z).continuous.sub (W z').continuous).measurable
        (fun c => (W z - W z').norm_coe_le_norm c)
        (fun c =>
          by
          rw [h.K_sub (W z) (W z') h2 c, ofReal_one, one_mul, h.K_apply, h.K_apply]
          linear_combination hW1 z c - hW1 z' c)
        c
    simp only [hz', sub_self] at h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3.symm).resolve_right (exp_ne_zero _))
  · obtain ⟨w, hw⟩ := (h.bij' c).2 (BoundedContinuousFunction.const ℂ ω)
    have h1 : ∀ x, w x = ω - h.K w c + T (fun ζ => Φ ζ (w ζ)) x := fun x =>
      by
      have h1 := congrArg (fun f : ℂ →ᵇ ℂ => f x) hw
      simp only [FunLike.coe_sub, Pi.sub_apply, BoundedContinuousFunction.const_apply] at h1
      rw [← h.K_apply]; linear_combination h1
    refine ⟨ω - h.K w c, ?_⟩
    change W (ω - h.K w c) c = ω
    rw [← huniq _ w h1, h1 c, ← h.K_apply]; ring
  · exact
      congrArg (fun w : ℂ →ᵇ ℂ => (w : ℂ → ℂ))
        (huniq z (BoundedContinuousFunction.ofNormedAddCommGroup f hf M hM) he)

end MLC.Slod
