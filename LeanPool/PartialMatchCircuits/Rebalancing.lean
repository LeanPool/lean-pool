/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.PartialMatchCircuits.Defs
public import LeanPool.PartialMatchCircuits.Preliminaries
public import LeanPool.PartialMatchCircuits.BaseCircuits
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Mixed-Slice Rebalancing and Random-Permutation Block Balancing

This module formalizes Section 3 of Le’s research note, supporting the strict exponent
comparison in Ye’s Question 12.28 (`arXiv:2612.05835v1`):

1. **Indexed Kronecker products (`kronFamily`)** and circuit combinators (empty Kronecker
   base circuit and colored concatenation-product step).
2. **Lemma 4 (`uniform_mixed_slice_rebalancing`)**: elementary finite-sum Gaussian potential
   `Φ(λ) = ∑_{r=0}^T λ^{1 - r/T} exp(-(K₀/2)(r/T)²)` with exact quadratic decay, producing
   balanced `PM1` circuits for arbitrary mixed Kronecker products `⨂_{t=1}^d N^{(S_t)}` of
   degree `≤ C₀ M^d`.
3. **Lemma 5 (`exists_block_balanced_circuit`)**: binomial-product smoothing, uniform
   permutation fibers, and probabilistic covering yielding `PM1` circuits for `P_{kd, K}`
   from circuits for `⨂_{t=1}^d P_{k, sched(t)}` with `deg_L` overhead `kd (k + 1)^d` and
   no `deg_R` overhead.
-/

@[expose] public section

namespace Ye2612

/-! ## Indexed Kronecker Products and Circuit Combinators -/

/-- The `d`-fold Kronecker product `⨂_{t : Fin d} N (S t)` over an indexed matrix family. -/
def kronFamily {ι : Type*} {X Y : ι → Type*}
    (N : ∀ s : ι, Matrix (X s) (Y s) ℤ) {d : ℕ} (S : Fin d → ι) :
    Matrix (∀ t : Fin d, X (S t)) (∀ t : Fin d, Y (S t)) ℤ :=
  Matrix.of fun x y => ∏ t : Fin d, N (S t) (x t) (y t)

/-- Base `d = 0` identity `PM1` circuit for the empty Kronecker product (`[1]`). -/
private def kronEmptyCircuit {ι : Type*} {X Y : ι → Type*}
    [∀ s, Fintype (X s)] [∀ s, Fintype (Y s)]
    (N : ∀ s : ι, Matrix (X s) (Y s) ℤ) (S : Fin 0 → ι) :
    PM1Circuit (kronFamily N S) :=
  { sub :=
      { m := 1
        L := Matrix.of fun _ _ => 1
        R := Matrix.of fun _ _ => 1
        L_pm1 := fun _ _ => by norm_num
        R_pm1 := fun _ _ => by norm_num }
    mul_eq := by ext x y; simp [kronFamily, Matrix.mul_apply] }

private lemma kronEmptyCircuit_deg {ι : Type*} {X Y : ι → Type*}
    [∀ s, Fintype (X s)] [∀ s, Fintype (Y s)]
    (N : ∀ s : ι, Matrix (X s) (Y s) ℤ) (S : Fin 0 → ι) :
    (kronEmptyCircuit N S).maxDegL ≤ 1 ∧ (kronEmptyCircuit N S).maxDegR ≤ 1 := by
  constructor
  · apply PM1Subcircuit.maxDegL_le
    intro x
    unfold PM1Subcircuit.degL
    calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (kronEmptyCircuit N
      S).sub.m)).card :=
          Finset.card_filter_le _ _
      _ = 1 := by rw [Finset.card_univ, Fintype.card_fin]; rfl
  · apply PM1Subcircuit.maxDegR_le
    intro y
    unfold PM1Subcircuit.degR
    calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (kronEmptyCircuit N
      S).sub.m)).card :=
          Finset.card_filter_le _ _
      _ = 1 := by rw [Finset.card_univ, Fintype.card_fin]; rfl

/-- Concatenation-Kronecker step: combine the used colors of a `ColoredPM1Circuit (N (S 0))`
with tail circuits `E' ζ` for `kronFamily N (Fin.tail S)` to obtain a `PM1Circuit` for
`kronFamily N S` with additive-multiplicative degree bounds. -/
private noncomputable def kronStepCircuit {ι : Type*} {X Y : ι → Type*}
    [∀ s, Fintype (X s)] [∀ s, Fintype (Y s)]
    (N : ∀ s : ι, Matrix (X s) (Y s) ℤ) {d : ℕ} (S : Fin (d + 1) → ι)
    (B0 : ColoredPM1Circuit (N (S 0)))
    (E' : ∀ _ : B0.usedColors, PM1Circuit (kronFamily N (Fin.tail S))) :
    PM1Circuit (kronFamily N S) :=
  { sub :=
      PM1Subcircuit.ofFintype
        (Matrix.of fun (x : ∀ t : Fin (d + 1), X (S t))
          (g : Σ ζ : B0.usedColors, Fin (B0.parts ζ.1).m × Fin (E' ζ).sub.m) =>
          (B0.parts g.1.1).L (x 0) g.2.1 * (E' g.1).sub.L (Fin.tail x) g.2.2)
        (Matrix.of fun (g : Σ ζ : B0.usedColors, Fin (B0.parts ζ.1).m × Fin (E' ζ).sub.m)
          (y : ∀ t : Fin (d + 1), Y (S t)) =>
          (B0.parts g.1.1).R g.2.1 (y 0) * (E' g.1).sub.R g.2.2 (Fin.tail y))
        (fun x g => by
          dsimp only [Matrix.of_apply]; rw [abs_mul]
          calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right ((B0.parts g.1.1).L_pm1 _ _) (abs_nonneg _)
            _ ≤ 1 := by simpa using (E' g.1).sub.L_pm1 _ _)
        (fun g y => by
          dsimp only [Matrix.of_apply]; rw [abs_mul]
          calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right ((B0.parts g.1.1).R_pm1 _ _) (abs_nonneg _)
            _ ≤ 1 := by simpa using (E' g.1).sub.R_pm1 _ _)
    mul_eq := by
      classical
      rw [PM1Subcircuit.ofFintype_mul]
      ext x y
      simp only [Matrix.mul_apply, Matrix.of_apply, kronFamily]
      rw [Fintype.sum_sigma]
      have hterm : ∀ ζ : B0.usedColors,
          (∑ p : Fin (B0.parts ζ.1).m × Fin (E' ζ).sub.m,
            ((B0.parts ζ.1).L (x 0) p.1 * (E' ζ).sub.L (Fin.tail x) p.2) *
              ((B0.parts ζ.1).R p.1 (y 0) * (E' ζ).sub.R p.2 (Fin.tail y))) =
          ((B0.parts ζ.1).L * (B0.parts ζ.1).R) (x 0) (y 0) *
            kronFamily N (Fin.tail S) (Fin.tail x) (Fin.tail y) := by
        intro ζ
        have h1 : ((B0.parts ζ.1).L * (B0.parts ζ.1).R) (x 0) (y 0) =
            ∑ u : Fin (B0.parts ζ.1).m, (B0.parts ζ.1).L (x 0) u * (B0.parts ζ.1).R u (y 0) :=
          Matrix.mul_apply
        have h2 : kronFamily N (Fin.tail S) (Fin.tail x) (Fin.tail y) =
            ∑ v : Fin (E' ζ).sub.m, (E' ζ).sub.L (Fin.tail x) v * (E' ζ).sub.R v (Fin.tail y) :=
          (congr_fun (congr_fun (E' ζ).mul_eq.symm (Fin.tail x)) (Fin.tail y)).trans
            Matrix.mul_apply
        rw [h1, h2, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      simp_rw [hterm]
      rw [← Finset.sum_mul, Finset.univ_eq_attach, Finset.sum_attach B0.usedColors
        (fun ζ => ((B0.parts ζ).L * (B0.parts ζ).R) (x 0) (y 0))]
      have hsumB := congr_fun (congr_fun B0.sum_used_mul_eq (x 0)) (y 0)
      rw [Matrix.sum_apply] at hsumB
      rw [hsumB]
      change N (S 0) (x 0) (y 0) * (∏ t : Fin d, N (Fin.tail S t) (Fin.tail x t) (Fin.tail y t)) =
        ∏ t : Fin (d + 1), N (S t) (x t) (y t)
      exact (Fin.prod_univ_succ (fun t : Fin (d + 1) => N (S t) (x t) (y t))).symm }

private lemma kronStepCircuit_deg {ι : Type*} {X Y : ι → Type*}
    [∀ s, Fintype (X s)] [∀ s, Fintype (Y s)]
    (N : ∀ s : ι, Matrix (X s) (Y s) ℤ) {d : ℕ} (S : Fin (d + 1) → ι)
    (B0 : ColoredPM1Circuit (N (S 0)))
    (E' : ∀ _ : B0.usedColors, PM1Circuit (kronFamily N (Fin.tail S))) :
    (kronStepCircuit N S B0 E').maxDegL ≤
      ∑ ζ : B0.usedColors, (B0.parts ζ.1).maxDegL * (E' ζ).maxDegL ∧
    (kronStepCircuit N S B0 E').maxDegR ≤
      ∑ ζ : B0.usedColors, (B0.parts ζ.1).maxDegR * (E' ζ).maxDegR := by
  classical
  constructor
  · apply PM1Subcircuit.maxDegL_le
    intro x
    dsimp only [kronStepCircuit]
    rw [PM1Subcircuit.ofFintype_degL, Finset.card_filter]
    have hcongr : (∑ g : Σ ζ : B0.usedColors, Fin (B0.parts ζ.1).m × Fin (E' ζ).sub.m,
        if (Matrix.of fun (x : ∀ t : Fin (d + 1), X (S t))
            (g : Σ ζ : B0.usedColors, Fin (B0.parts ζ.1).m × Fin (E' ζ).sub.m) =>
            (B0.parts g.1.1).L (x 0) g.2.1 * (E' g.1).sub.L (Fin.tail x) g.2.2) x g ≠ 0 then 1
              else 0) =
        ∑ g : Σ ζ : B0.usedColors, Fin (B0.parts ζ.1).m × Fin (E' ζ).sub.m,
        if (B0.parts g.1.1).L (x 0) g.2.1 * (E' g.1).sub.L (Fin.tail x) g.2.2 ≠ 0 then 1 else 0 :=
      Finset.sum_congr rfl fun g _ => by
        by_cases h : (B0.parts g.1.1).L (x 0) g.2.1 * (E' g.1).sub.L (Fin.tail x) g.2.2 ≠ 0 <;>
          simp [Matrix.of_apply, h]
    rw [hcongr, Fintype.sum_sigma]
    refine Finset.sum_le_sum fun ζ _ => ?_
    rw [Fintype.sum_prod_type]
    have hprod :
        (∑ u : Fin (B0.parts ζ.1).m, ∑ v : Fin (E' ζ).sub.m,
          if (B0.parts ζ.1).L (x 0) u * (E' ζ).sub.L (Fin.tail x) v ≠ 0 then 1 else 0) =
        (B0.parts ζ.1).degL (x 0) * (E' ζ).sub.degL (Fin.tail x) := by
      unfold PM1Subcircuit.degL
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h1 : (B0.parts ζ.1).L (x 0) u = 0 <;> by_cases h2 : (E' ζ).sub.L
        (Fin.tail x) v = 0 <;>
        simp [h1, h2]
    rw [hprod]
    exact Nat.mul_le_mul ((B0.parts ζ.1).degL_le_maxDegL _) ((E' ζ).sub.degL_le_maxDegL _)
  · apply PM1Subcircuit.maxDegR_le
    intro y
    dsimp only [kronStepCircuit]
    rw [PM1Subcircuit.ofFintype_degR, Finset.card_filter]
    have hcongr : (∑ g : Σ ζ : B0.usedColors, Fin (B0.parts ζ.1).m × Fin (E' ζ).sub.m,
        if (Matrix.of fun (g : Σ ζ : B0.usedColors, Fin (B0.parts ζ.1).m × Fin (E' ζ).sub.m)
            (y : ∀ t : Fin (d + 1), Y (S t)) =>
            (B0.parts g.1.1).R g.2.1 (y 0) * (E' g.1).sub.R g.2.2 (Fin.tail y)) g y ≠ 0 then 1
              else 0) =
        ∑ g : Σ ζ : B0.usedColors, Fin (B0.parts ζ.1).m × Fin (E' ζ).sub.m,
        if (B0.parts g.1.1).R g.2.1 (y 0) * (E' g.1).sub.R g.2.2 (Fin.tail y) ≠ 0 then 1 else 0 :=
      Finset.sum_congr rfl fun g _ => by
        by_cases h : (B0.parts g.1.1).R g.2.1 (y 0) * (E' g.1).sub.R g.2.2 (Fin.tail y) ≠ 0 <;>
          simp [Matrix.of_apply, h]
    rw [hcongr, Fintype.sum_sigma]
    refine Finset.sum_le_sum fun ζ _ => ?_
    rw [Fintype.sum_prod_type]
    have hprod :
        (∑ u : Fin (B0.parts ζ.1).m, ∑ v : Fin (E' ζ).sub.m,
          if (B0.parts ζ.1).R u (y 0) * (E' ζ).sub.R v (Fin.tail y) ≠ 0 then 1 else 0) =
        (B0.parts ζ.1).degR (y 0) * (E' ζ).sub.degR (Fin.tail y) := by
      unfold PM1Subcircuit.degR
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h1 : (B0.parts ζ.1).R u (y 0) = 0 <;> by_cases h2 : (E' ζ).sub.R v
        (Fin.tail y) = 0 <;>
        simp [h1, h2]
    rw [hprod]
    exact Nat.mul_le_mul ((B0.parts ζ.1).degR_le_maxDegR _) ((E' ζ).sub.degR_le_maxDegR _)

/-! ## Lemma 4: Uniform Mixed-Slice Rebalancing -/

private lemma continuous_finset_inf' {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x => s.inf' hs (fun a => f a x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_cons_self a t)
    have h2 : Continuous (fun x => t.inf' ht (fun b => f b x)) :=
      ih (fun b hb => hf b (Finset.mem_cons_of_mem hb))
    have heq : (fun x => (Finset.cons a t ha).inf' (Finset.cons_nonempty ha) (fun b => f b x)) =
        fun x => min (f a x) (t.inf' ht (fun b => f b x)) := by
      ext x; exact Finset.inf'_cons (f := fun b => f b x) ht
    rw [heq]; exact h1.min h2

private lemma continuous_finset_sup' {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x => s.sup' hs (fun a => f a x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_cons_self a t)
    have h2 : Continuous (fun x => t.sup' ht (fun b => f b x)) :=
      ih (fun b hb => hf b (Finset.mem_cons_of_mem hb))
    have heq : (fun x => (Finset.cons a t ha).sup' (Finset.cons_nonempty ha) (fun b => f b x)) =
        fun x => max (f a x) (t.sup' ht (fun b => f b x)) := by
      ext x; exact Finset.sup'_cons (f := fun b => f b x) ht
    rw [heq]; exact h1.max h2

private lemma rpow_term_lipschitz {a b A_max τ₁ τ₂ : ℝ}
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (haA : a ≤ A_max) (hbA : b ≤ A_max)
    (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1) :
    |a ^ τ₁ * b ^ (1 - τ₁) - a ^ τ₂ * b ^ (1 - τ₂)| ≤
      A_max * Real.log A_max * |τ₁ - τ₂| := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hA1 : 1 ≤ A_max := le_trans ha1 haA
  let g : ℝ → ℝ := fun τ => a ^ τ * b ^ (1 - τ)
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g (g τ * (Real.log a - Real.log b)) τ := by
    intro τ
    have h1 : HasDerivAt (fun x => a ^ x) (a ^ τ * Real.log a) τ := by
      have heq : (fun x : ℝ => a ^ x) = fun x => Real.exp (Real.log a * x) := by
        ext x; exact Real.rpow_def_of_pos ha_pos x
      rw [heq]
      have hd : HasDerivAt (fun x => Real.exp (Real.log a * x))
          (Real.exp (Real.log a * τ) * (Real.log a * 1)) τ := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_exp (Real.log a * τ)).comp τ ((hasDerivAt_id τ).const_mul (Real.log a))
      refine hd.congr_deriv ?_
      rw [← Real.rpow_def_of_pos ha_pos τ]; ring
    have h2 : HasDerivAt (fun x => b ^ (1 - x)) (b ^ (1 - τ) * Real.log b * (-1)) τ := by
      have heq : (fun x : ℝ => b ^ (1 - x)) = fun x => Real.exp (Real.log b * (1 - x)) := by
        ext x; exact Real.rpow_def_of_pos hb_pos (1 - x)
      rw [heq]
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) τ := by
        simpa using (hasDerivAt_id τ).const_sub 1
      have hd : HasDerivAt (fun x => Real.exp (Real.log b * (1 - x)))
          (Real.exp (Real.log b * (1 - τ)) * (Real.log b * (-1))) τ := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_exp (Real.log b * (1 - τ))).comp τ (hsub.const_mul (Real.log b))
      refine hd.congr_deriv ?_
      rw [← Real.rpow_def_of_pos hb_pos (1 - τ)]; ring
    have hmul := h1.mul h2
    refine hmul.congr_deriv ?_
    dsimp [g]; ring
  have hbound : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖g τ * (Real.log a - Real.log b)‖ ≤ A_max * Real.log
    A_max := by
    intro τ hτ
    rw [Real.norm_eq_abs, abs_mul]
    have hg_le : |g τ| ≤ A_max := by
      rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos ha_pos τ) (Real.rpow_pos_of_pos hb_pos
        (1 - τ)))]
      calc a ^ τ * b ^ (1 - τ) ≤ A_max ^ τ * A_max ^ (1 - τ) :=
            mul_le_mul (Real.rpow_le_rpow ha_pos.le haA hτ.1)
              (Real.rpow_le_rpow hb_pos.le hbA (sub_nonneg.mpr hτ.2))
              (by positivity) (by positivity)
        _ = A_max := by rw [← Real.rpow_add (by linarith), add_sub_cancel, Real.rpow_one]
    have hlog_le : |Real.log a - Real.log b| ≤ Real.log A_max := by
      have hlog_a0 : 0 ≤ Real.log a := Real.log_nonneg ha1
      have hlog_b0 : 0 ≤ Real.log b := Real.log_nonneg hb1
      have hlog_aA : Real.log a ≤ Real.log A_max := Real.log_le_log ha_pos haA
      have hlog_bA : Real.log b ≤ Real.log A_max := Real.log_le_log hb_pos hbA
      rw [abs_le]; constructor <;> linarith
    exact mul_le_mul hg_le hlog_le (abs_nonneg _) (by linarith)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
    (f' := fun τ => g τ * (Real.log a - Real.log b)) (s := Set.Icc (0 : ℝ) 1)
    (fun τ _ => (hg_deriv τ).hasDerivWithinAt) hbound (convex_Icc 0 1) hτ₂ hτ₁
  simpa only [Real.norm_eq_abs, g] using hmv

/-- Finite-sum Gaussian potential `Φ(λ) = ∑_{r=0}^T λ^{1 - r/T} exp(-(K₀/2)(r/T)²)` used in
Lemma 4 (uniform mixed-slice rebalancing). -/
private noncomputable def gaussianPot (T : ℕ) (K₀ lam : ℝ) : ℝ :=
  ∑ r : Fin (T + 1), lam ^ (1 - (r.val : ℝ) / (T : ℝ)) *
    Real.exp (-(K₀ / 2) * ((r.val : ℝ) / (T : ℝ)) ^ 2)

private lemma gaussianPot_pos {T : ℕ} {K₀ lam : ℝ} (hlam : 0 < lam) :
    0 < gaussianPot T K₀ lam :=
  Finset.sum_pos
    (fun _ _ => mul_pos (Real.rpow_pos_of_pos hlam _) (Real.exp_pos _))
    Finset.univ_nonempty

/-- One-step contraction of the Gaussian potential `gaussianPot T K₀` under `τ`-volume
hypotheses. -/
private lemma gaussianPot_contract
    {ι : Type*} {X Y : ι → Type*} [∀ s, Fintype (X s)] [∀ s, Fintype (Y s)]
    {N : ∀ s : ι, Matrix (X s) (Y s) ℤ} {h : ℕ}
    (B : ∀ s : ι, Fin h → ColoredPM1Circuit (N s))
    {M A_max L_max ε δ K₀ : ℝ} {T : ℕ}
    (hA1 : 1 ≤ A_max) (hL1 : 1 ≤ L_max) (_hε_pos : 0 < ε) (hε_le_M : ε ≤ M)
    (hδ_pos : 0 < δ) (hδ_lip : L_max * A_max * Real.log A_max * δ ≤ ε)
    (hT_pos : (0 : ℝ) < T) (hδT_ge2 : 2 ≤ δ * (T : ℝ)) (hK₀_pos : 0 < K₀)
    (htail_bound : ((T : ℝ) + 1) * L_max * A_max * Real.exp (-K₀ * δ ^ 2 / 4) ≤ ε)
    (hmin_le : ∀ s : ι, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ i : Fin h, (B s i).tauVolume τ ≤ M - 2 * ε)
    (hvol_ub : ∀ s i, ∀ τ ∈ Set.Icc (0 : ℝ) 1, (B s i).tauVolume τ ≤ L_max * A_max)
    (hvol_lip : ∀ s i, ∀ τ₁ ∈ Set.Icc (0 : ℝ) 1, ∀ τ₂ ∈ Set.Icc (0 : ℝ) 1,
      |(B s i).tauVolume τ₁ - (B s i).tauVolume τ₂| ≤
        L_max * A_max * Real.log A_max * |τ₁ - τ₂|)
    (s : ι) {lam : ℝ} (hlam : 0 < lam) :
    ∃ i : Fin h,
      ∑ ζ ∈ (B s i).usedColors,
        (((B s i).parts ζ).maxDegL : ℝ) *
          gaussianPot T K₀ (lam * (((B s i).parts ζ).maxDegR : ℝ) / (((B s i).parts ζ).maxDegL :
            ℝ)) ≤
        M * gaussianPot T K₀ lam := by
  have hlogA_nn : 0 ≤ Real.log A_max := Real.log_nonneg hA1
  have hΦ_term_eq : ∀ (r : Fin (T + 1)),
      lam ^ (1 - (r.val : ℝ) / (T : ℝ)) * Real.exp (-(K₀ / 2) * ((r.val : ℝ) / (T : ℝ)) ^ 2) =
        Real.exp ((1 - (r.val : ℝ) / (T : ℝ)) * Real.log lam -
          (K₀ / (2 * (T : ℝ) ^ 2)) * (r.val : ℝ) ^ 2) := by
    intro r
    rw [Real.rpow_def_of_pos hlam, ← Real.exp_add]
    congr 1; field_simp [hT_pos.ne']; ring
  let β : ℝ := K₀ / (2 * (T : ℝ) ^ 2)
  let g : Fin (T + 1) → ℝ := fun r =>
    (1 - (r.val : ℝ) / (T : ℝ)) * Real.log lam - β * (r.val : ℝ) ^ 2
  have hΦ_eq_g : gaussianPot T K₀ lam = ∑ r : Fin (T + 1), Real.exp (g r) :=
    Finset.sum_congr rfl fun r _ => hΦ_term_eq r
  obtain ⟨r_star, _, hr_max⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  have hr_mem : ((r_star.val : ℝ) / (T : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [div_le_one hT_pos]; exact_mod_cast Nat.lt_succ_iff.mp r_star.isLt
  obtain ⟨i, hi_le⟩ := hmin_le s ((r_star.val : ℝ) / (T : ℝ)) hr_mem
  refine ⟨i, ?_⟩
  have hlhs_eq :
      (∑ ζ ∈ (B s i).usedColors,
        (((B s i).parts ζ).maxDegL : ℝ) *
          gaussianPot T K₀ (lam * (((B s i).parts ζ).maxDegR : ℝ) / (((B s i).parts ζ).maxDegL :
            ℝ))) =
      ∑ r : Fin (T + 1), (B s i).tauVolume ((r.val : ℝ) / (T : ℝ)) * Real.exp (g r) := by
    simp_rw [gaussianPot, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← hΦ_term_eq r]
    unfold ColoredPM1Circuit.tauVolume
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ζ hζ => ?_
    have hused := (Finset.mem_filter.mp hζ).2
    have ha_pos : (0 : ℝ) < ((B s i).parts ζ).maxDegL := Nat.cast_pos.mpr (by omega)
    have hb_pos : (0 : ℝ) < ((B s i).parts ζ).maxDegR := Nat.cast_pos.mpr (by omega)
    set a : ℝ := (((B s i).parts ζ).maxDegL : ℝ)
    set b : ℝ := (((B s i).parts ζ).maxDegR : ℝ)
    set τ : ℝ := (r.val : ℝ) / (T : ℝ)
    have hba : a * (lam * b / a) ^ (1 - τ) = a ^ τ * b ^ (1 - τ) * lam ^ (1 - τ) := by
      rw [Real.div_rpow (mul_nonneg hlam.le hb_pos.le) ha_pos.le,
        Real.mul_rpow hlam.le hb_pos.le, mul_div_assoc',
        div_eq_mul_inv, ← Real.rpow_neg ha_pos.le]
      calc a * (lam ^ (1 - τ) * b ^ (1 - τ)) * a ^ (-(1 - τ))
          = (a ^ (1 : ℝ) * a ^ (-(1 - τ))) * b ^ (1 - τ) * lam ^ (1 - τ) := by
            rw [Real.rpow_one]; ring
        _ = a ^ τ * b ^ (1 - τ) * lam ^ (1 - τ) := by
            rw [← Real.rpow_add ha_pos, show (1 : ℝ) + -(1 - τ) = τ by ring]
    calc a * ((lam * b / a) ^ (1 - τ) * Real.exp (-(K₀ / 2) * τ ^ 2))
        = (a * (lam * b / a) ^ (1 - τ)) * Real.exp (-(K₀ / 2) * τ ^ 2) := by ring
      _ = a ^ τ * b ^ (1 - τ) * (lam ^ (1 - τ) * Real.exp (-(K₀ / 2) * τ ^ 2)) := by
          rw [hba]; ring
  rw [hlhs_eq]
  have hfar_exp : ∀ r : Fin (T + 1),
      δ ≤ |(r.val : ℝ) / (T : ℝ) - (r_star.val : ℝ) / (T : ℝ)| →
      Real.exp (g r) ≤ Real.exp (-K₀ * δ ^ 2 / 4) * gaussianPot T K₀ lam := by
    intro r hfar
    have hne : r ≠ r_star := by
      intro heq; subst heq; simp only [sub_self, abs_zero] at hfar; linarith
    set m : ℝ := |(r.val : ℝ) - (r_star.val : ℝ)|
    have hm_ge_δT : δ * (T : ℝ) ≤ m := by
      have h1 : |(r.val : ℝ) / (T : ℝ) - (r_star.val : ℝ) / (T : ℝ)| = m / (T : ℝ) := by
        rw [← sub_div, abs_div, abs_of_pos hT_pos]
      rw [h1, le_div_iff₀ hT_pos] at hfar
      exact hfar
    have hm_ge2 : 2 ≤ m := le_trans hδT_ge2 hm_ge_δT
    have hquad : g r - g r_star ≤ -β * m * (m - 1) := by
      by_cases hgt : r_star.val < r.val
      · let r_adj : Fin (T + 1) := ⟨r_star.val + 1, by omega⟩
        have hle_adj : g r_adj ≤ g r_star := hr_max r_adj (Finset.mem_univ _)
        have hm_eq : m = (r.val : ℝ) - (r_star.val : ℝ) :=
          abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))
        have hident : g r - g r_star = m * (g r_adj - g r_star) - β * m * (m - 1) := by
          dsimp [g, r_adj]
          rw [Nat.cast_add, Nat.cast_one, hm_eq]
          ring
        nlinarith
      · have hlt : r.val < r_star.val := by
          have : r.val ≠ r_star.val := fun h => hne (Fin.ext h)
          omega
        let r_adj : Fin (T + 1) := ⟨r_star.val - 1, by omega⟩
        have hle_adj : g r_adj ≤ g r_star := hr_max r_adj (Finset.mem_univ _)
        have hm_eq : m = (r_star.val : ℝ) - (r.val : ℝ) := by
          dsimp [m]; rw [abs_sub_comm]; exact abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt))
        have hident : g r - g r_star = m * (g r_adj - g r_star) - β * m * (m - 1) := by
          dsimp [g, r_adj]
          rw [Nat.cast_sub (by omega : 1 ≤ r_star.val), Nat.cast_one, hm_eq]
          ring
        nlinarith
    have hdecay : K₀ * δ ^ 2 / 4 ≤ β * m * (m - 1) := by
      have hm1 : m / 2 ≤ m - 1 := by linarith
      have hstep1 : (δ * (T : ℝ)) * (δ * (T : ℝ) / 2) ≤ m * (m - 1) := by
        have : δ * (T : ℝ) / 2 ≤ m - 1 := by linarith
        nlinarith [mul_pos hδ_pos hT_pos]
      have hβ_nn : 0 ≤ β := by dsimp [β]; positivity
      have h2 : β * ((δ * (T : ℝ)) * (δ * (T : ℝ) / 2)) ≤ β * (m * (m - 1)) :=
        mul_le_mul_of_nonneg_left hstep1 hβ_nn
      have hsimp : β * ((δ * (T : ℝ)) * (δ * (T : ℝ) / 2)) = K₀ * δ ^ 2 / 4 := by
        dsimp [β]; field_simp [hT_pos.ne']; ring
      linarith
    have hgr_le : g r ≤ g r_star + (-K₀ * δ ^ 2 / 4) := by linarith
    have hexp_star : Real.exp (g r_star) ≤ gaussianPot T K₀ lam := by
      rw [hΦ_eq_g]
      exact Finset.single_le_sum (fun r _ => (Real.exp_pos _).le) (Finset.mem_univ r_star)
    calc Real.exp (g r) ≤ Real.exp (g r_star + (-K₀ * δ ^ 2 / 4)) := Real.exp_le_exp.mpr hgr_le
      _ = Real.exp (-K₀ * δ ^ 2 / 4) * Real.exp (g r_star) := by rw [Real.exp_add, mul_comm]
      _ ≤ Real.exp (-K₀ * δ ^ 2 / 4) * gaussianPot T K₀ lam :=
          mul_le_mul_of_nonneg_left hexp_star (Real.exp_pos _).le
  have hterm_bound : ∀ r : Fin (T + 1),
      (B s i).tauVolume ((r.val : ℝ) / (T : ℝ)) * Real.exp (g r) ≤
        (M - ε) * Real.exp (g r) +
          L_max * A_max * Real.exp (-K₀ * δ ^ 2 / 4) * gaussianPot T K₀ lam := by
    intro r
    have hr_Icc : ((r.val : ℝ) / (T : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one hT_pos]; exact_mod_cast Nat.lt_succ_iff.mp r.isLt
    by_cases hnear : |(r.val : ℝ) / (T : ℝ) - (r_star.val : ℝ) / (T : ℝ)| < δ
    · have hdiff := hvol_lip s i ((r.val : ℝ) / (T : ℝ)) hr_Icc ((r_star.val : ℝ) / (T : ℝ)) hr_mem
      have hvol_near : (B s i).tauVolume ((r.val : ℝ) / (T : ℝ)) ≤ M - ε := by
        have h1 : (B s i).tauVolume ((r.val : ℝ) / (T : ℝ)) - (B s i).tauVolume
          ((r_star.val : ℝ) / (T : ℝ)) ≤
            L_max * A_max * Real.log A_max * δ := by
          have := le_trans (le_abs_self _) hdiff
          have hmul : L_max * A_max * Real.log A_max * |(r.val : ℝ) / (T : ℝ) - (r_star.val : ℝ) /
            (T : ℝ)| ≤
              L_max * A_max * Real.log A_max * δ :=
            mul_le_mul_of_nonneg_left hnear.le (by positivity)
          linarith
        linarith
      have htail_nn : 0 ≤ L_max * A_max * Real.exp (-K₀ * δ ^ 2 / 4) * gaussianPot T K₀ lam :=
        mul_nonneg (by positivity) (gaussianPot_pos hlam).le
      have hmain := mul_le_mul_of_nonneg_right hvol_near (Real.exp_pos (g r)).le
      linarith
    · push Not at hnear
      have hf := hfar_exp r hnear
      have hub := hvol_ub s i ((r.val : ℝ) / (T : ℝ)) hr_Icc
      have hprod1 : (B s i).tauVolume ((r.val : ℝ) / (T : ℝ)) * Real.exp (g r) ≤
          L_max * A_max * Real.exp (-K₀ * δ ^ 2 / 4) * gaussianPot T K₀ lam := by
        calc (B s i).tauVolume ((r.val : ℝ) / (T : ℝ)) * Real.exp (g r)
            ≤ (L_max * A_max) * (Real.exp (-K₀ * δ ^ 2 / 4) * gaussianPot T K₀ lam) :=
              mul_le_mul hub hf (Real.exp_pos _).le (by positivity)
          _ = L_max * A_max * Real.exp (-K₀ * δ ^ 2 / 4) * gaussianPot T K₀ lam := by ring
      have hmain_nn : 0 ≤ (M - ε) * Real.exp (g r) := mul_nonneg (sub_nonneg.mpr hε_le_M)
        (Real.exp_pos _).le
      linarith
  calc ∑ r : Fin (T + 1), (B s i).tauVolume ((r.val : ℝ) / (T : ℝ)) * Real.exp (g r)
      ≤ ∑ r : Fin (T + 1), ((M - ε) * Real.exp (g r) +
          L_max * A_max * Real.exp (-K₀ * δ ^ 2 / 4) * gaussianPot T K₀ lam) :=
        Finset.sum_le_sum fun r _ => hterm_bound r
    _ = (M - ε) * gaussianPot T K₀ lam +
          ((T : ℝ) + 1) * L_max * A_max * Real.exp (-K₀ * δ ^ 2 / 4) * gaussianPot T K₀ lam := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hΦ_eq_g, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
    _ ≤ (M - ε) * gaussianPot T K₀ lam + ε * gaussianPot T K₀ lam := by
        have hpos := (gaussianPot_pos (T := T) (K₀ := K₀) hlam).le
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right htail_bound hpos)
    _ = M * gaussianPot T K₀ lam := by ring

/-- Induction on Kronecker depth `d` from one-step Gaussian potential contraction. -/
private lemma gaussianPot_rebalance_of_contract
    {ι : Type*} {X Y : ι → Type*} [∀ s, Fintype (X s)] [∀ s, Fintype (Y s)]
    (N : ∀ s : ι, Matrix (X s) (Y s) ℤ) {h : ℕ}
    (B : ∀ s : ι, Fin h → ColoredPM1Circuit (N s))
    {M K₀ : ℝ} {T : ℕ} (hM : 0 < M) (hT2 : 2 ≤ T) (hK₀_pos : 0 < K₀)
    (hcontract : ∀ (s : ι) (lam : ℝ), 0 < lam →
      ∃ i : Fin h,
        ∑ ζ ∈ (B s i).usedColors,
          (((B s i).parts ζ).maxDegL : ℝ) *
            gaussianPot T K₀ (lam * (((B s i).parts ζ).maxDegR : ℝ) / (((B s i).parts ζ).maxDegL :
              ℝ)) ≤
          M * gaussianPot T K₀ lam) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (d : ℕ) (S : Fin d → ι),
        ∃ E : PM1Circuit (kronFamily N S), (E.maxDeg : ℝ) ≤ C₀ * M ^ d := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hind : ∀ (d : ℕ) (S : Fin d → ι) (lam : ℝ), 0 < lam →
      ∃ E : PM1Circuit (kronFamily N S),
        (E.maxDegL : ℝ) + lam * (E.maxDegR : ℝ) ≤ Real.exp (K₀ / 2) * M ^ d * gaussianPot T K₀ lam
          := by
    intro d
    induction d with
    | zero =>
      intro S lam hlam
      refine ⟨kronEmptyCircuit N S, ?_⟩
      have hdeg := kronEmptyCircuit_deg N S
      have hL1 : ((kronEmptyCircuit N S).maxDegL : ℝ) ≤ 1 := by exact_mod_cast hdeg.1
      have hR1 : ((kronEmptyCircuit N S).maxDegR : ℝ) ≤ 1 := by exact_mod_cast hdeg.2
      let r0 : Fin (T + 1) := ⟨0, by omega⟩
      let rT : Fin (T + 1) := ⟨T, by omega⟩
      have hne0T : r0 ≠ rT := fun h => by
        have := congr_arg Fin.val h; dsimp [r0, rT] at this; omega
      have hterm0 : lam ^ (1 - (r0.val : ℝ) / (T : ℝ)) *
          Real.exp (-(K₀ / 2) * ((r0.val : ℝ) / (T : ℝ)) ^ 2) = lam := by
        simp [r0]
      have htermT : lam ^ (1 - (rT.val : ℝ) / (T : ℝ)) *
          Real.exp (-(K₀ / 2) * ((rT.val : ℝ) / (T : ℝ)) ^ 2) = Real.exp (-(K₀ / 2)) := by
        simp [rT, div_self hT_pos.ne']
      have hΦ_ge : lam + Real.exp (-(K₀ / 2)) ≤ gaussianPot T K₀ lam := by
        let f : Fin (T + 1) → ℝ := fun r =>
          lam ^ (1 - (r.val : ℝ) / (T : ℝ)) * Real.exp (-(K₀ / 2) * ((r.val : ℝ) / (T : ℝ)) ^ 2)
        calc lam + Real.exp (-(K₀ / 2)) = f r0 + f rT := by dsimp only [f]; rw [hterm0, htermT]
          _ = ∑ r ∈ ({r0, rT} : Finset (Fin (T + 1))), f r := (Finset.sum_pair hne0T).symm
          _ ≤ ∑ r : Fin (T + 1), f r :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun r _ _ => mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.exp_pos _).le)
      have hexp_ge1 : 1 ≤ Real.exp (K₀ / 2) := Real.one_le_exp (by linarith)
      have h1_eq : Real.exp (K₀ / 2) * Real.exp (-(K₀ / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hcomb : 1 + lam ≤ Real.exp (K₀ / 2) * (lam + Real.exp (-(K₀ / 2))) := by
        rw [mul_add, h1_eq]
        have := mul_le_mul_of_nonneg_right hexp_ge1 hlam.le
        linarith
      have hL_R : ((kronEmptyCircuit N S).maxDegL : ℝ) + lam * ((kronEmptyCircuit N S).maxDegR :
        ℝ) ≤ 1 + lam := by
        have := mul_le_mul_of_nonneg_left hR1 hlam.le
        linarith
      simp only [pow_zero, mul_one]
      exact le_trans (le_trans hL_R hcomb) (mul_le_mul_of_nonneg_left hΦ_ge (Real.exp_pos
        (K₀ / 2)).le)
    | succ d ih =>
      intro S lam hlam
      obtain ⟨i, hi_contract⟩ := hcontract (S 0) lam hlam
      let B0 := B (S 0) i
      have hchild : ∀ ζ : B0.usedColors,
          ∃ E' : PM1Circuit (kronFamily N (Fin.tail S)),
            (E'.maxDegL : ℝ) +
              (lam * (((B0.parts ζ.1).maxDegR : ℝ) / ((B0.parts ζ.1).maxDegL : ℝ))) *
                (E'.maxDegR : ℝ) ≤
            Real.exp (K₀ / 2) * M ^ d *
              gaussianPot T K₀ (lam * (((B0.parts ζ.1).maxDegR : ℝ) / ((B0.parts ζ.1).maxDegL :
                ℝ))) := by
        intro ζ
        have hused := (Finset.mem_filter.mp ζ.2).2
        have ha_pos : (0 : ℝ) < ((B0.parts ζ.1).maxDegL : ℝ) := Nat.cast_pos.mpr (by omega)
        have hb_pos : (0 : ℝ) < ((B0.parts ζ.1).maxDegR : ℝ) := Nat.cast_pos.mpr (by omega)
        exact ih (Fin.tail S) (lam * (((B0.parts ζ.1).maxDegR : ℝ) / ((B0.parts ζ.1).maxDegL : ℝ)))
          (by positivity)
      let E' : ∀ _ : B0.usedColors, PM1Circuit (kronFamily N (Fin.tail S)) :=
        fun ζ => Classical.choose (hchild ζ)
      have hE' : ∀ ζ : B0.usedColors,
          ((E' ζ).maxDegL : ℝ) +
            (lam * (((B0.parts ζ.1).maxDegR : ℝ) / ((B0.parts ζ.1).maxDegL : ℝ))) *
              ((E' ζ).maxDegR : ℝ) ≤
          Real.exp (K₀ / 2) * M ^ d *
            gaussianPot T K₀ (lam * (((B0.parts ζ.1).maxDegR : ℝ) / ((B0.parts ζ.1).maxDegL : ℝ)))
              :=
        fun ζ => Classical.choose_spec (hchild ζ)
      let E := kronStepCircuit N S B0 E'
      refine ⟨E, ?_⟩
      have hdeg := kronStepCircuit_deg N S B0 E'
      have hL_le : (E.maxDegL : ℝ) ≤
          ∑ ζ : B0.usedColors, (((B0.parts ζ.1).maxDegL : ℝ) * ((E' ζ).maxDegL : ℝ)) := by
        exact_mod_cast hdeg.1
      have hR_le : (E.maxDegR : ℝ) ≤
          ∑ ζ : B0.usedColors, (((B0.parts ζ.1).maxDegR : ℝ) * ((E' ζ).maxDegR : ℝ)) := by
        exact_mod_cast hdeg.2
      calc (E.maxDegL : ℝ) + lam * (E.maxDegR : ℝ)
          ≤ (∑ ζ : B0.usedColors, (((B0.parts ζ.1).maxDegL : ℝ) * ((E' ζ).maxDegL : ℝ))) +
              lam * (∑ ζ : B0.usedColors, (((B0.parts ζ.1).maxDegR : ℝ) * ((E' ζ).maxDegR : ℝ)))
                := by
            gcongr
        _ = ∑ ζ : B0.usedColors,
              ((B0.parts ζ.1).maxDegL : ℝ) *
                (((E' ζ).maxDegL : ℝ) +
                  (lam * (((B0.parts ζ.1).maxDegR : ℝ) / ((B0.parts ζ.1).maxDegL : ℝ))) *
                    ((E' ζ).maxDegR : ℝ)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun ζ _ => ?_
            have hused := (Finset.mem_filter.mp ζ.2).2
            have ha_ne : ((B0.parts ζ.1).maxDegL : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
            field_simp [ha_ne]
        _ ≤ ∑ ζ : B0.usedColors,
              ((B0.parts ζ.1).maxDegL : ℝ) *
                (Real.exp (K₀ / 2) * M ^ d *
                  gaussianPot T K₀ (lam * (((B0.parts ζ.1).maxDegR : ℝ) / ((B0.parts ζ.1).maxDegL
                    : ℝ)))) := by
            refine Finset.sum_le_sum fun ζ _ =>
              mul_le_mul_of_nonneg_left (hE' ζ) (Nat.cast_nonneg _)
        _ = Real.exp (K₀ / 2) * M ^ d *
              ∑ ζ ∈ B0.usedColors,
                ((B0.parts ζ).maxDegL : ℝ) *
                  gaussianPot T K₀ (lam * ((B0.parts ζ).maxDegR : ℝ) / ((B0.parts ζ).maxDegL : ℝ))
                    := by
            rw [Finset.mul_sum, Finset.univ_eq_attach, Finset.sum_attach B0.usedColors
              (fun ζ => ((B0.parts ζ).maxDegL : ℝ) *
                (Real.exp (K₀ / 2) * M ^ d *
                  gaussianPot T K₀ (lam * (((B0.parts ζ).maxDegR : ℝ) / ((B0.parts ζ).maxDegL :
                    ℝ)))))]
            refine Finset.sum_congr rfl fun ζ _ => ?_
            rw [mul_div_assoc]
            ring
        _ ≤ Real.exp (K₀ / 2) * M ^ d * (M * gaussianPot T K₀ lam) :=
            mul_le_mul_of_nonneg_left hi_contract (by positivity)
        _ = Real.exp (K₀ / 2) * M ^ (d + 1) * gaussianPot T K₀ lam := by rw [pow_succ]; ring
  refine ⟨((T : ℝ) + 1) * Real.exp (K₀ / 2), by positivity, fun d S => ?_⟩
  obtain ⟨E, hE⟩ := hind d S 1 (by norm_num)
  refine ⟨E, ?_⟩
  have hΦ1 : gaussianPot T K₀ 1 ≤ (T : ℝ) + 1 := by
    calc gaussianPot T K₀ 1 = ∑ r : Fin (T + 1), Real.exp (-(K₀ / 2) * ((r.val : ℝ) /
      (T : ℝ)) ^ 2) := by
            unfold gaussianPot
            refine Finset.sum_congr rfl fun r _ => by rw [Real.one_rpow, one_mul]
      _ ≤ ∑ _r : Fin (T + 1), (1 : ℝ) := by
            refine Finset.sum_le_sum fun r _ => Real.exp_le_one_iff.mpr ?_
            rw [neg_mul]
            exact neg_nonpos.mpr (mul_nonneg (div_nonneg hK₀_pos.le (by norm_num)) (sq_nonneg _))
      _ = (T : ℝ) + 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
              Nat.cast_add, Nat.cast_one]
  have hmax : (E.maxDeg : ℝ) ≤ (E.maxDegL : ℝ) + 1 * (E.maxDegR : ℝ) := by
    unfold PM1Circuit.maxDeg PM1Subcircuit.maxDeg
    rw [Nat.cast_max, one_mul]
    exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) E.maxDegR])
      (by linarith [Nat.cast_nonneg (α := ℝ) E.maxDegL])
  calc (E.maxDeg : ℝ) ≤ Real.exp (K₀ / 2) * M ^ d * gaussianPot T K₀ 1 := le_trans hmax hE
    _ ≤ Real.exp (K₀ / 2) * M ^ d * ((T : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hΦ1 (by positivity)
    _ = ((T : ℝ) + 1) * Real.exp (K₀ / 2) * M ^ d := by ring

/-- **Lemma 4 (Uniform mixed-slice rebalancing).** Given a finite family of matrices `N^{(S)}`
(`S ∈ ι`) and `h ≥ 1` colored `PM1` circuits `B_{S, 1}, …, B_{S, h}` for each `N^{(S)}` whose
pointwise minimum `τ`-volume is strictly less than `M` on `[0, 1]`, there exists a constant
`C₀ > 0` (independent of `d`) such that for every `d ≥ 0` and every tuple `(S₁, …, S_d) ∈ ι^d`,
there is a `PM1` circuit computing `⨂_{t=1}^d N^{(S_t)}` of maximum degree at most `C₀ · M^d`. -/
theorem uniform_mixed_slice_rebalancing
    {ι : Type*} [Finite ι] [Nonempty ι]
    {X Y : ι → Type*} [∀ s, Fintype (X s)] [∀ s, Fintype (Y s)]
    (N : ∀ s : ι, Matrix (X s) (Y s) ℤ)
    {h : ℕ} (hh : 1 ≤ h)
    (B : ∀ s : ι, Fin h → ColoredPM1Circuit (N s))
    {M : ℝ} (hM : 0 < M)
    (hvol : ∀ s : ι, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ i : Fin h, (B s i).tauVolume τ < M) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (d : ℕ) (S : Fin d → ι),
        ∃ E : PM1Circuit (kronFamily N S), (E.maxDeg : ℝ) ≤ C₀ * M ^ d := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  -- Step 1: Uniform bounds `A_max ≥ 1`, `L_max ≥ 1`, and compactness margin `ε > 0`
  let A_max_nat : ℕ :=
    max 1 (Finset.univ.sup fun s : ι =>
      Finset.univ.sup fun i : Fin h =>
        (B s i).usedColors.sup fun ζ => max ((B s i).parts ζ).maxDegL ((B s i).parts ζ).maxDegR)
  let L_max_nat : ℕ :=
    max 1 (Finset.univ.sup fun s : ι =>
      Finset.univ.sup fun i : Fin h => (B s i).usedColors.card)
  set A_max : ℝ := (A_max_nat : ℝ)
  set L_max : ℝ := (L_max_nat : ℝ)
  have hA1 : 1 ≤ A_max := by dsimp [A_max, A_max_nat]; exact_mod_cast le_max_left 1 _
  have hL1 : 1 ≤ L_max := by dsimp [L_max, L_max_nat]; exact_mod_cast le_max_left 1 _
  have hdeg_le_A : ∀ s i, ∀ ζ ∈ (B s i).usedColors,
      (((B s i).parts ζ).maxDegL : ℝ) ≤ A_max ∧ (((B s i).parts ζ).maxDegR : ℝ) ≤ A_max := by
    intro s i ζ hζ
    have hnat : max ((B s i).parts ζ).maxDegL ((B s i).parts ζ).maxDegR ≤ A_max_nat := by
      refine le_trans ?_ (le_max_right 1 _)
      refine le_trans ?_ (Finset.le_sup (f := fun s : ι => Finset.univ.sup fun i : Fin h =>
        (B s i).usedColors.sup fun ζ => max ((B s i).parts ζ).maxDegL ((B s i).parts ζ).maxDegR)
          (Finset.mem_univ s))
      refine le_trans ?_ (Finset.le_sup (f := fun i : Fin h =>
        (B s i).usedColors.sup fun ζ => max ((B s i).parts ζ).maxDegL ((B s i).parts ζ).maxDegR)
          (Finset.mem_univ i))
      exact Finset.le_sup (f := fun ζ => max ((B s i).parts ζ).maxDegL ((B s i).parts ζ).maxDegR) hζ
    constructor
    · dsimp [A_max]; exact_mod_cast le_trans (le_max_left _ _) hnat
    · dsimp [A_max]; exact_mod_cast le_trans (le_max_right _ _) hnat
  have hcard_le_L : ∀ s i, ((B s i).usedColors.card : ℝ) ≤ L_max := by
    intro s i
    have hnat : (B s i).usedColors.card ≤ L_max_nat := by
      refine le_trans ?_ (le_max_right 1 _)
      refine le_trans ?_ (Finset.le_sup (f := fun s : ι => Finset.univ.sup fun i : Fin h =>
        (B s i).usedColors.card) (Finset.mem_univ s))
      exact Finset.le_sup (f := fun i : Fin h => (B s i).usedColors.card) (Finset.mem_univ i)
    dsimp [L_max]; exact_mod_cast hnat
  -- Continuity of `τ ↦ tauVolume (B s i) τ`
  have hcont_vol : ∀ s i, Continuous (fun τ : ℝ => (B s i).tauVolume τ) := by
    intro s i
    unfold ColoredPM1Circuit.tauVolume
    apply continuous_finsetSum
    intro ζ hζ
    have hused := (Finset.mem_filter.mp hζ).2
    have ha_pos : (0 : ℝ) < ((B s i).parts ζ).maxDegL := Nat.cast_pos.mpr (by omega)
    have hb_pos : (0 : ℝ) < ((B s i).parts ζ).maxDegR := Nat.cast_pos.mpr (by omega)
    exact (continuous_const.rpow continuous_id (fun _ => Or.inl ha_pos.ne')).mul
      (continuous_const.rpow (continuous_const.sub continuous_id) (fun _ => Or.inl hb_pos.ne'))
  -- Compactness on `[0, 1]` yields `ε > 0`
  let fmax : ℝ → ℝ := fun τ =>
    Finset.univ.sup' Finset.univ_nonempty fun s : ι =>
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin h => (B s i).tauVolume τ
  have hfmax_cont : Continuous fmax :=
    continuous_finset_sup' Finset.univ Finset.univ_nonempty _ fun s _ =>
      continuous_finset_inf' Finset.univ Finset.univ_nonempty _ fun i _ => hcont_vol s i
  obtain ⟨τ₀, hτ₀_mem, hτ₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hfmax_cont.continuousOn
  have hfmax_lt : fmax τ₀ < M := by
    rw [Finset.sup'_lt_iff]
    intro s _
    obtain ⟨i, hi⟩ := hvol s τ₀ hτ₀_mem
    exact lt_of_le_of_lt (Finset.inf'_le (fun i : Fin h => (B s i).tauVolume τ₀)
      (Finset.mem_univ i)) hi
  set ε : ℝ := (M - fmax τ₀) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hmin_le : ∀ s : ι, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ i : Fin h, (B s i).tauVolume τ ≤ M - 2 * ε
    := by
    intro s τ hτ
    have h1 : fmax τ ≤ fmax τ₀ := hτ₀_max hτ
    have h2 : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin h => (B s i).tauVolume τ) ≤ fmax
      τ :=
      Finset.le_sup' (f := fun s : ι => Finset.univ.inf' Finset.univ_nonempty fun i : Fin h =>
        (B s i).tauVolume τ)
        (Finset.mem_univ s)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin h =>
      (B s i).tauVolume τ)
    refine ⟨i, ?_⟩
    dsimp [ε]
    linarith
  -- Uniform upper bound and Lipschitz bound on `tauVolume`
  have hvol_ub : ∀ s i, ∀ τ ∈ Set.Icc (0 : ℝ) 1, (B s i).tauVolume τ ≤ L_max * A_max := by
    intro s i τ hτ
    unfold ColoredPM1Circuit.tauVolume
    calc ∑ ζ ∈ (B s i).usedColors,
            (((B s i).parts ζ).maxDegL : ℝ) ^ τ * (((B s i).parts ζ).maxDegR : ℝ) ^ (1 - τ)
        ≤ ∑ _ζ ∈ (B s i).usedColors, A_max := by
          refine Finset.sum_le_sum fun ζ hζ => ?_
          have hdeg := hdeg_le_A s i ζ hζ
          calc (((B s i).parts ζ).maxDegL : ℝ) ^ τ * (((B s i).parts ζ).maxDegR : ℝ) ^ (1 - τ)
              ≤ A_max ^ τ * A_max ^ (1 - τ) :=
                mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hdeg.1 hτ.1)
                  (Real.rpow_le_rpow (Nat.cast_nonneg _) hdeg.2 (sub_nonneg.mpr hτ.2))
                  (by positivity) (by positivity)
            _ = A_max := by rw [← Real.rpow_add (by linarith), add_sub_cancel, Real.rpow_one]
      _ = ((B s i).usedColors.card : ℝ) * A_max := by simp [Finset.sum_const]
      _ ≤ L_max * A_max := mul_le_mul_of_nonneg_right (hcard_le_L s i) (by linarith)
  have hvol_lip : ∀ s i, ∀ τ₁ ∈ Set.Icc (0 : ℝ) 1, ∀ τ₂ ∈ Set.Icc (0 : ℝ) 1,
      |(B s i).tauVolume τ₁ - (B s i).tauVolume τ₂| ≤
        L_max * A_max * Real.log A_max * |τ₁ - τ₂| := by
    intro s i τ₁ hτ₁ τ₂ hτ₂
    unfold ColoredPM1Circuit.tauVolume
    rw [← Finset.sum_sub_distrib]
    calc |∑ ζ ∈ (B s i).usedColors,
            ((((B s i).parts ζ).maxDegL : ℝ) ^ τ₁ * (((B s i).parts ζ).maxDegR : ℝ) ^ (1 - τ₁) -
             (((B s i).parts ζ).maxDegL : ℝ) ^ τ₂ * (((B s i).parts ζ).maxDegR : ℝ) ^ (1 - τ₂))|
        ≤ ∑ ζ ∈ (B s i).usedColors,
            |(((B s i).parts ζ).maxDegL : ℝ) ^ τ₁ * (((B s i).parts ζ).maxDegR : ℝ) ^ (1 - τ₁) -
             (((B s i).parts ζ).maxDegL : ℝ) ^ τ₂ * (((B s i).parts ζ).maxDegR : ℝ) ^ (1 - τ₂)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ζ ∈ (B s i).usedColors, A_max * Real.log A_max * |τ₁ - τ₂| := by
          refine Finset.sum_le_sum fun ζ hζ => ?_
          have hused := (Finset.mem_filter.mp hζ).2
          have hdeg := hdeg_le_A s i ζ hζ
          exact rpow_term_lipschitz (by exact_mod_cast hused.1) (by exact_mod_cast hused.2)
            hdeg.1 hdeg.2 hτ₁ hτ₂
      _ = ((B s i).usedColors.card : ℝ) * (A_max * Real.log A_max * |τ₁ - τ₂|) := by
          simp [Finset.sum_const]
      _ ≤ L_max * (A_max * Real.log A_max * |τ₁ - τ₂|) := by
          have hlogA : 0 ≤ Real.log A_max := Real.log_nonneg hA1
          exact mul_le_mul_of_nonneg_right (hcard_le_L s i) (by positivity)
      _ = L_max * A_max * Real.log A_max * |τ₁ - τ₂| := by ring
  -- Step 2: Choose parameters `δ`, `T`, `K₀` for the finite-sum Gaussian potential `Φ(λ)`
  have hlogA_nn : 0 ≤ Real.log A_max := Real.log_nonneg hA1
  set δ : ℝ := ε / (L_max * A_max * Real.log A_max + 1)
  have hδ_pos : 0 < δ := div_pos hε_pos (by positivity)
  set T : ℕ := max 2 (Nat.ceil (2 / δ))
  have hT2 : 2 ≤ T := le_max_left 2 _
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hδT_ge2 : 2 ≤ δ * (T : ℝ) := by
    have hceil : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil (2 / δ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (le_max_right 2 _)
    have h1 := mul_le_mul_of_nonneg_left (le_trans hceil hle) hδ_pos.le
    rwa [mul_div_cancel₀ _ hδ_pos.ne'] at h1
  set K₀ : ℝ := max 1 ((4 / δ ^ 2) * Real.log (((T : ℝ) + 1) * L_max * A_max / ε + 1))
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
  have htail_bound : ((T : ℝ) + 1) * L_max * A_max * Real.exp (-K₀ * δ ^ 2 / 4) ≤ ε := by
    have h1 : (4 / δ ^ 2) * Real.log (((T : ℝ) + 1) * L_max * A_max / ε + 1) ≤ K₀ :=
      le_max_right 1 _
    have h2 : Real.log (((T : ℝ) + 1) * L_max * A_max / ε + 1) ≤ K₀ * δ ^ 2 / 4 := by
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ δ ^ 2 / 4)
      have hsimp : (4 / δ ^ 2) * Real.log (((T : ℝ) + 1) * L_max * A_max / ε + 1) * (δ ^ 2 / 4) =
          Real.log (((T : ℝ) + 1) * L_max * A_max / ε + 1) := by field_simp [hδ_pos.ne']
      linarith
    have hexp_le : Real.exp (-K₀ * δ ^ 2 / 4) ≤ (((T : ℝ) + 1) * L_max * A_max / ε + 1)⁻¹ := by
      have hpos_arg : 0 < ((T : ℝ) + 1) * L_max * A_max / ε + 1 := by positivity
      calc Real.exp (-K₀ * δ ^ 2 / 4) = Real.exp (-(K₀ * δ ^ 2 / 4)) := by ring_nf
        _ ≤ Real.exp (-Real.log (((T : ℝ) + 1) * L_max * A_max / ε + 1)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (((T : ℝ) + 1) * L_max * A_max / ε + 1)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log hpos_arg]
    have hle_inv : (((T : ℝ) + 1) * L_max * A_max / ε + 1)⁻¹ ≤
        (((T : ℝ) + 1) * L_max * A_max / ε)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    have hcomb := le_trans hexp_le hle_inv
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ ((T : ℝ) + 1) * L_max
      * A_max)
    have hrhs : ((T : ℝ) + 1) * L_max * A_max * (((T : ℝ) + 1) * L_max * A_max / ε)⁻¹ = ε := by
      have hne : ((T : ℝ) + 1) * L_max * A_max ≠ 0 := by positivity
      field_simp [hne, hε_pos.ne']
    linarith
  have hε_le_M : ε ≤ M := by
    have h0 : 0 ≤ fmax τ₀ := by
      obtain ⟨s0⟩ := ‹Nonempty ι›
      have h1 : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin h => (B s0 i).tauVolume τ₀) ≤
        fmax τ₀ :=
        Finset.le_sup' (f := fun s : ι => Finset.univ.inf' Finset.univ_nonempty fun i : Fin h =>
          (B s i).tauVolume τ₀)
          (Finset.mem_univ s0)
      have h2 : 0 ≤ Finset.univ.inf' Finset.univ_nonempty fun i : Fin h => (B s0 i).tauVolume τ₀
        := by
        rw [Finset.le_inf'_iff]; intro i _
        exact Finset.sum_nonneg fun _ _ => by positivity
      linarith
    dsimp [ε]; linarith
  have hδ_lip : L_max * A_max * Real.log A_max * δ ≤ ε := by
    dsimp [δ]
    have hden : 0 < L_max * A_max * Real.log A_max + 1 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden]
    nlinarith
  exact gaussianPot_rebalance_of_contract N B hM hT2 hK₀_pos fun s lam hlam =>
    gaussianPot_contract B hA1 hL1 hε_pos hε_le_M hδ_pos hδ_lip hT_pos hδT_ge2 hK₀_pos
      htail_bound hmin_le hvol_ub hvol_lip s hlam

/-! ## Lemma 5: Random-Permutation Block Balancing -/

/-- Balanced block-size schedule for splitting `K` specified coordinates across `d` blocks:
the first `d - (K % d)` blocks have size `K / d`, and the last `K % d` blocks have size `K / d +
1`. -/
def balSched (d K : ℕ) (t : Fin d) : ℕ :=
  if t.val < d - K % d then K / d else K / d + 1

lemma balSched_sum {d K : ℕ} (hd : 1 ≤ d) : ∑ t : Fin d, balSched d K t = K := by
  have hw : K % d < d := Nat.mod_lt K (by omega)
  unfold balSched
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hc1 : (Finset.univ.filter fun t : Fin d => t.val < d - K % d).card = d - K % d := by
    calc (Finset.univ.filter fun t : Fin d => t.val < d - K % d).card
        = (Finset.univ : Finset (Fin (d - K % d))).card := by
          refine Finset.card_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro t₁ _ t₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
          · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            j.isLt⟩, rfl⟩
      _ = d - K % d := by simp
  have hc2 : (Finset.univ.filter fun t : Fin d => ¬t.val < d - K % d).card = K % d := by
    have hdisj : Disjoint (Finset.univ.filter fun t : Fin d => t.val < d - K % d)
        (Finset.univ.filter fun t : Fin d => ¬t.val < d - K % d) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : (Finset.univ.filter fun t : Fin d => t.val < d - K % d) ∪
        (Finset.univ.filter fun t : Fin d => ¬t.val < d - K % d) = Finset.univ := by
      ext t
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hc1] at h
    omega
  rw [hc1, hc2]
  have hdiv := Nat.div_add_mod K d
  have h1 : (d - K % d) * (K / d) + K % d * (K / d + 1) = d * (K / d) + K % d := by
    zify [show K % d ≤ d by omega]
    ring
  omega

lemma balSched_le {k d K : ℕ} (_hd : 1 ≤ d) (hK : K ≤ k * d) (t : Fin d) :
    balSched d K t ≤ k := by
  unfold balSched
  split_ifs with h
  · exact Nat.div_le_of_le_mul (by rwa [mul_comm])
  · have hw : K % d ≠ 0 := by intro hw0; rw [hw0, Nat.sub_zero] at h; exact h t.isLt
    have hdiv := Nat.div_add_mod K d
    have : d * (K / d) < k * d := by omega
    have hlt : K / d < k := by nlinarith
    omega

/-- Elementary binomial smoothing step: if `a + 2 ≤ b ≤ k`, then
`C(k, a) * C(k, b) ≤ C(k, a + 1) * C(k, b - 1)`. -/
private lemma choose_mul_choose_smooth {k a b : ℕ} (hab : a + 2 ≤ b) (hbk : b ≤ k) :
    k.choose a * k.choose b ≤ k.choose (a + 1) * k.choose (b - 1) := by
  have ha1 : (a + 1) * k.choose (a + 1) = (k - a) * k.choose a := by
    have h := Nat.choose_succ_right_eq k a; linarith
  have hb1 : b * k.choose b = (k - (b - 1)) * k.choose (b - 1) := by
    have h := Nat.choose_succ_right_eq k (b - 1)
    have hb_eq : b - 1 + 1 = b := by omega
    rw [hb_eq] at h; linarith
  have hpos : 0 < (a + 1) * (k - (b - 1)) := by
    have : 1 ≤ k - (b - 1) := by omega
    positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  have hlhs : (a + 1) * (k - (b - 1)) * (k.choose a * k.choose b) =
      ((a + 1) * (k - (b - 1))) * (k.choose a * k.choose b) := rfl
  have hrhs : (a + 1) * (k - (b - 1)) * (k.choose (a + 1) * k.choose (b - 1)) =
      ((a + 1) * k.choose (a + 1)) * ((k - (b - 1)) * k.choose (b - 1)) := by ring
  rw [hrhs, ha1, ← hb1]
  have hrhs2 : (k - a) * k.choose a * (b * k.choose b) =
      ((k - a) * b) * (k.choose a * k.choose b) := by ring
  rw [hrhs2]
  apply Nat.mul_le_mul_right
  zify [show a ≤ k by omega, show b - 1 ≤ k by omega, show 1 ≤ b by omega]
  nlinarith

/-- Any tuple `c : Fin d → ℕ` with `c t ≤ k` and `∑ c = K` has `∏ C(k, c t) ≤ ∏ C(k,
balSched d K t)`. -/
private lemma prod_choose_le_balSched {k d K : ℕ} (hd : 1 ≤ d) (_hK : K ≤ k * d) :
    ∀ c : Fin d → ℕ, (∀ t, c t ≤ k) → (∑ t : Fin d, c t = K) →
      ∏ t : Fin d, k.choose (c t) ≤ ∏ t : Fin d, k.choose (balSched d K t) := by
  intro c
  -- Strong induction on the energy `∑ t, (c t) ^ 2`
  generalize hE : (∑ t : Fin d, (c t) ^ 2) = E
  induction E using Nat.strong_induction_on generalizing c with
  | ind E ih =>
    intro hck hcsum
    by_cases hex : ∃ u v : Fin d, c u + 2 ≤ c v
    · obtain ⟨u, v, huv⟩ := hex
      have hne : u ≠ v := fun h => by subst h; omega
      let c' : Fin d → ℕ := fun t =>
        if t = u then c u + 1 else if t = v then c v - 1 else c t
      have hc'k : ∀ t, c' t ≤ k := by
        intro t; dsimp [c']; split_ifs <;> have := hck t <;> have := hck u <;> have
          := hck v <;> omega
      have hpair_sum : ∀ f : Fin d → ℕ,
          ∑ t : Fin d, f t = f u + f v + ∑ t ∈ (Finset.univ.erase u).erase v, f t := by
        intro f
        have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
          ← Finset.add_sum_erase _ _ hv_mem]
        ring
      have hrest_eq : ∑ t ∈ (Finset.univ.erase u).erase v, c' t =
          ∑ t ∈ (Finset.univ.erase u).erase v, c t := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have htv : t ≠ v := (Finset.mem_erase.mp ht).1
        have htu : t ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        simp [c', htu, htv]
      have hc'sum : ∑ t : Fin d, c' t = K := by
        rw [hpair_sum c', hrest_eq, ← hcsum, hpair_sum c]
        simp only [c', ite_true, hne.symm, ite_false]
        omega
      have hrest_sq : ∑ t ∈ (Finset.univ.erase u).erase v, (c' t) ^ 2 =
          ∑ t ∈ (Finset.univ.erase u).erase v, (c t) ^ 2 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have htv : t ≠ v := (Finset.mem_erase.mp ht).1
        have htu : t ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        simp [c', htu, htv]
      have hE_lt : ∑ t : Fin d, (c' t) ^ 2 < E := by
        rw [← hE, hpair_sum (fun t => (c' t) ^ 2), hpair_sum (fun t => (c t) ^ 2), hrest_sq]
        simp only [c', ite_true, hne.symm, ite_false]
        have hsq : (c u + 1) ^ 2 + (c v - 1) ^ 2 < (c u) ^ 2 + (c v) ^ 2 := by
          zify [show 1 ≤ c v by omega]
          nlinarith
        omega
      have hprod_le : ∏ t : Fin d, k.choose (c t) ≤ ∏ t : Fin d, k.choose (c' t) := by
        have hpair_prod : ∀ f : Fin d → ℕ,
            ∏ t : Fin d, f t = f u * f v * ∏ t ∈ (Finset.univ.erase u).erase v, f t := by
          intro f
          have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hne.symm,
            Finset.mem_univ v⟩
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
            ← Finset.mul_prod_erase _ _ hv_mem]
          ring
        rw [hpair_prod (fun t => k.choose (c t)), hpair_prod (fun t => k.choose (c' t))]
        have hrest_p : ∏ t ∈ (Finset.univ.erase u).erase v, k.choose (c' t) =
            ∏ t ∈ (Finset.univ.erase u).erase v, k.choose (c t) := by
          refine Finset.prod_congr rfl fun t ht => ?_
          have htv : t ≠ v := (Finset.mem_erase.mp ht).1
          have htu : t ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          simp [c', htu, htv]
        rw [hrest_p]
        simp only [c', ite_true, hne.symm, ite_false]
        exact Nat.mul_le_mul_right _ (choose_mul_choose_smooth huv (hck v))
      exact le_trans hprod_le (ih _ hE_lt c' rfl hc'k hc'sum)
    · -- No pair differs by `≥ 2`, so every `c t ∈ {K/d, K/d + 1}` with the exact same
      -- multiplicity as `balSched`
      push Not at hex
      set S := K / d
      set w := K % d
      have hdiv : d * S + w = K := Nat.div_add_mod K d
      have hw : w < d := Nat.mod_lt K (by omega)
      have hbound : ∀ t : Fin d, c t = S ∨ c t = S + 1 := by
        intro t
        have h1 : ∀ u : Fin d, c u ≤ c t + 1 := fun u => by have := hex t u; omega
        have h2 : ∀ u : Fin d, c t ≤ c u + 1 := fun u => by have := hex u t; omega
        have hsum_ub : K ≤ d * (c t + 1) := by
          rw [← hcsum]
          calc ∑ u : Fin d, c u ≤ ∑ _u : Fin d, (c t + 1) := Finset.sum_le_sum fun u _ => h1 u
            _ = d * (c t + 1) := by simp [Finset.sum_const]
        have hsum_lb : d * c t ≤ K + d := by
          have : ∑ u : Fin d, c t ≤ ∑ u : Fin d, (c u + 1) := Finset.sum_le_sum fun u _ => h2 u
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            Finset.sum_add_distrib, hcsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one] at this
          exact this
        -- Check `c t < S` impossible and `c t ≥ S + 2` impossible
        have hge : S ≤ c t := by
          by_contra hlt
          have hct_le : c t + 1 ≤ S := by omega
          have hlt2 : ∀ u, c u ≤ S := fun u => le_trans (h1 u) hct_le
          have hsum_le : ∑ u : Fin d, c u ≤ d * S := by
            calc ∑ u : Fin d, c u ≤ ∑ _u : Fin d, S := Finset.sum_le_sum fun u _ => hlt2 u
              _ = d * S := by simp [Finset.sum_const]
          have hlt_strict : c t < S := by omega
          have hstrict : ∑ u : Fin d, c u < d * S := by
            have := Finset.sum_lt_sum (f := c) (g := fun _ => S) (fun u _ => hlt2 u) ⟨t,
              Finset.mem_univ t, hlt_strict⟩
            simpa [Finset.sum_const] using this
          omega
        have hle : c t ≤ S + 1 := by
          by_contra hgt
          have hct_ge : S + 2 ≤ c t := by omega
          have hge2 : ∀ u, S + 1 ≤ c u := fun u => by have := h2 u; omega
          have hsum_ge : d * (S + 1) ≤ ∑ u : Fin d, c u := by
            calc d * (S + 1) = ∑ _u : Fin d, (S + 1) := by simp [Finset.sum_const]
              _ ≤ ∑ u : Fin d, c u := Finset.sum_le_sum fun u _ => hge2 u
          have : d * (S + 1) = d * S + d := by ring
          omega
        omega
      -- Count how many `t` have `c t = S + 1`: must equal `w`
      let hi := Finset.univ.filter fun t : Fin d => c t = S + 1
      let lo := Finset.univ.filter fun t : Fin d => c t ≠ S + 1
      have hdisj : Disjoint hi lo := by
        rw [Finset.disjoint_left]; intro t h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : hi ∪ lo = Finset.univ := by
        ext t; by_cases h : c t = S + 1 <;> simp [hi, lo, h]
      have hcard_sum : hi.card + lo.card = d := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have hlo_eq : ∀ t ∈ lo, c t = S := by
        intro t ht
        have hne := (Finset.mem_filter.mp ht).2
        exact (hbound t).resolve_right hne
      have hsum_split : ∑ t : Fin d, c t = hi.card * (S + 1) + lo.card * S := by
        rw [← hunion, Finset.sum_union hdisj]
        have s1 : ∑ t ∈ hi, c t = hi.card * (S + 1) := by
          calc ∑ t ∈ hi, c t = ∑ _t ∈ hi, (S + 1) := Finset.sum_congr rfl fun t ht =>
            (Finset.mem_filter.mp ht).2
            _ = hi.card * (S + 1) := by simp [Finset.sum_const]
        have s2 : ∑ t ∈ lo, c t = lo.card * S := by
          calc ∑ t ∈ lo, c t = ∑ _t ∈ lo, S := Finset.sum_congr rfl fun t ht => hlo_eq t ht
            _ = lo.card * S := by simp [Finset.sum_const]
        rw [s1, s2]
      have hhi_card : hi.card = w := by
        have h1 : hi.card * (S + 1) + lo.card * S = (hi.card + lo.card) * S + hi.card := by ring
        rw [hcard_sum] at h1
        rw [hsum_split, h1] at hcsum
        omega
      have hlo_card : lo.card = d - w := by omega
      have hprod_c : ∏ t : Fin d, k.choose (c t) = k.choose S ^ (d - w) * k.choose (S + 1) ^ w := by
        rw [← hunion, Finset.prod_union hdisj, mul_comm]
        have p1 : ∏ t ∈ hi, k.choose (c t) = k.choose (S + 1) ^ w := by
          calc ∏ t ∈ hi, k.choose (c t) = ∏ _t ∈ hi, k.choose (S + 1) :=
                Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
            _ = k.choose (S + 1) ^ w := by rw [Finset.prod_const, hhi_card]
        have p2 : ∏ t ∈ lo, k.choose (c t) = k.choose S ^ (d - w) := by
          calc ∏ t ∈ lo, k.choose (c t) = ∏ _t ∈ lo, k.choose S :=
                Finset.prod_congr rfl fun t ht => by rw [hlo_eq t ht]
            _ = k.choose S ^ (d - w) := by rw [Finset.prod_const, hlo_card]
        rw [p1, p2]
      have hprod_bal : ∏ t : Fin d, k.choose (balSched d K t) =
          k.choose S ^ (d - w) * k.choose (S + 1) ^ w := by
        let bLo := Finset.univ.filter fun t : Fin d => t.val < d - w
        let bHi := Finset.univ.filter fun t : Fin d => ¬t.val < d - w
        have hbdisj : Disjoint bLo bHi := by
          rw [Finset.disjoint_left]; intro t h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hbunion : bLo ∪ bHi = Finset.univ := by
          ext t
          simp only [bLo, bHi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          exact em _
        have hbLo_card : bLo.card = d - w := by
          calc bLo.card = (Finset.univ : Finset (Fin (d - w))).card := by
                refine Finset.card_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro t₁ _ t₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
                · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  j.isLt⟩, rfl⟩
            _ = d - w := by simp
        have hbHi_card : bHi.card = w := by
          have h := Finset.card_union_of_disjoint hbdisj
          rw [hbunion, Finset.card_univ, Fintype.card_fin, hbLo_card] at h; omega
        rw [← hbunion, Finset.prod_union hbdisj]
        have p1 : ∏ t ∈ bLo, k.choose (balSched d K t) = k.choose S ^ (d - w) := by
          calc ∏ t ∈ bLo, k.choose (balSched d K t) = ∏ _t ∈ bLo, k.choose S :=
                Finset.prod_congr rfl fun t ht => by
                  have ht' := (Finset.mem_filter.mp ht).2
                  simp only [balSched, S]
                  split_ifs
                  · rfl
                  · exact absurd ht' ‹_›
            _ = k.choose S ^ (d - w) := by rw [Finset.prod_const, hbLo_card]
        have p2 : ∏ t ∈ bHi, k.choose (balSched d K t) = k.choose (S + 1) ^ w := by
          calc ∏ t ∈ bHi, k.choose (balSched d K t) = ∏ _t ∈ bHi, k.choose (S + 1) :=
                Finset.prod_congr rfl fun t ht => by
                  have ht' := (Finset.mem_filter.mp ht).2
                  simp only [balSched, S]
                  split_ifs
                  · exact absurd ‹_› ht'
                  · rfl
            _ = k.choose (S + 1) ^ w := by rw [Finset.prod_const, hbHi_card]
        rw [p1, p2]
      rw [hprod_c, hprod_bal]

/-- Canonical block equivalence `Fin d × Fin k ≃ Fin (k * d)`. -/
private def blockEquiv (k d : ℕ) : Fin d × Fin k ≃ Fin (k * d) :=
  finProdFinEquiv.trans (finCongr (mul_comm d k))

/-- Count of subsets `W ⊆ Fin (k * d)` having exact block-intersection sizes `c : Fin d → ℕ`. -/
private lemma card_subsets_with_profile {k d : ℕ} (c : Fin d → ℕ) :
    (Finset.univ.filter fun W : Finset (Fin (k * d)) =>
      ∀ t : Fin d, (Finset.univ.filter fun j : Fin k => blockEquiv k d (t, j) ∈ W).card = c
        t).card =
    ∏ t : Fin d, k.choose (c t) := by
  classical
  have hrhs : ∏ t : Fin d, k.choose (c t) =
      Fintype.card (∀ t : Fin d, {A : Finset (Fin k) // A ∈ (Finset.univ : Finset
        (Fin k)).powersetCard (c t)}) := by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hrhs]
  refine Finset.card_bij
    (fun W hW => fun t : Fin d =>
      ⟨Finset.univ.filter fun j : Fin k => blockEquiv k d (t, j) ∈ W,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hW).2 t⟩⟩)
    ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro W₁ _ W₂ _ heq
    ext x
    obtain ⟨⟨t, j⟩, rfl⟩ := (blockEquiv k d).surjective x
    have ht := congr_arg Subtype.val (congr_fun heq t)
    have hmem := Finset.ext_iff.mp ht j
    simpa using hmem
  · intro f _
    let W : Finset (Fin (k * d)) :=
      Finset.univ.filter fun x => ((blockEquiv k d).symm x).2 ∈ (f ((blockEquiv k d).symm x).1).1
    have hprof : ∀ t : Fin d,
        (Finset.univ.filter fun j : Fin k => blockEquiv k d (t, j) ∈ W) = (f t).1 := by
      intro t; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, W]
      rw [Equiv.symm_apply_apply]
    refine ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => by
      rw [hprof t]; exact (Finset.mem_powersetCard.mp (f t).2).2⟩, ?_⟩
    ext t j
    have := Finset.ext_iff.mp (hprof t) j
    simpa using this

private lemma blockBalancedPermutation_density {k d K : ℕ}
    (isBal : Finset (Fin (k * d)) → Prop) [DecidablePred isBal]
    (hbal_sub_K : ∀ W, isBal W → W.card = K)
    (hNchoose_le : (k * d).choose K ≤ (k + 1) ^ d * (Finset.univ.filter isBal).card) :
    ∀ U : {U : Finset (Fin (k * d)) // U.card = K},
      (((k + 1) ^ d : ℕ) : ℝ)⁻¹ * (Fintype.card (Equiv.Perm (Fin (k * d))) : ℝ) ≤
        ((Finset.univ.filter fun ι : Equiv.Perm (Fin (k * d)) =>
          isBal (U.1.map ι.toEmbedding)).card : ℝ) := by
  classical
  let N := k * d
  let KSub := {U : Finset (Fin N) // U.card = K}
  have hcard_KSub : Fintype.card KSub = N.choose K := by
    simpa only [KSub, Fintype.card_fin] using
      (Fintype.card_finset_len (α := Fin N) K)
  have hfiber_eq : ∀ (U : KSub) (W₁ W₂ : KSub),
      (Finset.univ.filter fun ι : Equiv.Perm (Fin N) => U.1.map ι.toEmbedding = W₁.1).card =
      (Finset.univ.filter fun ι : Equiv.Perm (Fin N) => U.1.map ι.toEmbedding = W₂.1).card := by
    intro U W₁ W₂
    -- Build `σ : Equiv.Perm (Fin N)` mapping `W₁` to `W₂`
    have heq1 : Fintype.card W₁.1 = Fintype.card W₂.1 := by
      rw [Fintype.card_coe, Fintype.card_coe, W₁.2, W₂.2]
    have heq2 : Fintype.card {x : Fin N // x ∉ W₁.1} = Fintype.card {x : Fin N // x ∉ W₂.1} := by
      have hc : ∀ W : KSub, Fintype.card {x : Fin N // x ∉ W.1} = N - K := by
        intro W
        rw [Fintype.card_subtype]
        have : (Finset.univ.filter fun x : Fin N => x ∉ W.1) = Finset.univ \ W.1 := by
          ext x; simp
        rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, W.2]
      rw [hc W₁, hc W₂]
    let eIn : {x : Fin N // x ∈ W₁.1} ≃ {x : Fin N // x ∈ W₂.1} := Fintype.equivOfCardEq heq1
    let eOut : {x : Fin N // x ∉ W₁.1} ≃ {x : Fin N // x ∉ W₂.1} := Fintype.equivOfCardEq heq2
    let σ : Equiv.Perm (Fin N) :=
      (Equiv.sumCompl (· ∈ W₁.1)).symm.trans ((Equiv.sumCongr eIn eOut).trans (Equiv.sumCompl
        (· ∈ W₂.1)))
    have hσ_map : W₁.1.map σ.toEmbedding = W₂.1 := by
      ext x
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have h1 : (Equiv.sumCompl (· ∈ W₁.1)).symm a = Sum.inl ⟨a, ha⟩ := by
          apply (Equiv.sumCompl (· ∈ W₁.1)).injective; simp
        simp [σ, h1]
      · intro hx
        let y := eIn.symm ⟨x, hx⟩
        refine ⟨y.1, y.2, ?_⟩
        have h1 : (Equiv.sumCompl (· ∈ W₁.1)).symm y.1 = Sum.inl y := by
          apply (Equiv.sumCompl (· ∈ W₁.1)).injective; simp
        simp [σ, h1, y]
    refine Finset.card_bij (fun ι _ => σ * ι) ?_ ?_ ?_
    · intro ι hι
      rw [Finset.mem_filter] at hι ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hcomp : U.1.map (σ * ι).toEmbedding = (U.1.map ι.toEmbedding).map σ.toEmbedding := by
        rw [Finset.map_map]; rfl
      rw [hcomp, hι.2, hσ_map]
    · intro ι₁ _ ι₂ _ h; exact mul_left_cancel h
    · intro ι hι
      rw [Finset.mem_filter] at hι
      refine ⟨σ⁻¹ * ι, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      have hcomp : U.1.map (σ⁻¹ * ι).toEmbedding = (U.1.map ι.toEmbedding).map σ⁻¹.toEmbedding := by
        rw [Finset.map_map]; rfl
      rw [hcomp, hι.2, ← hσ_map, Finset.map_map]
      have hid : σ.toEmbedding.trans σ⁻¹.toEmbedding = Function.Embedding.refl _ := by
        ext x; simp [Equiv.Perm.inv_def]
      rw [hid, Finset.map_refl]
  let BalSet := Finset.univ.filter isBal
  set q : ℝ := (((k + 1) ^ d : ℕ) : ℝ)⁻¹
  intro U
  let f_map : Equiv.Perm (Fin N) → KSub := fun ι => ⟨U.1.map ι.toEmbedding, by simp [U.2]⟩
  have htot := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := (Finset.univ : Finset
    KSub))
    (f := f_map) (fun _ _ => Finset.mem_univ _)
  have hbal_fib := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun ι : Equiv.Perm (Fin N) => isBal (U.1.map ι.toEmbedding))
    (t := Finset.univ.filter fun W : KSub => isBal W.1)
    (f := f_map) (fun ι hι => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp
      hι).2⟩)
  set c0 : ℕ := (Finset.univ.filter fun ι : Equiv.Perm (Fin N) => U.1.map ι.toEmbedding =
    U.1).card
  have hfib_c0 : ∀ W : KSub, (Finset.univ.filter fun ι : Equiv.Perm (Fin N) =>
    f_map ι = W).card = c0 := by
    intro W
    have heq : (Finset.univ.filter fun ι : Equiv.Perm (Fin N) => f_map ι = W) =
        Finset.univ.filter fun ι : Equiv.Perm (Fin N) => U.1.map ι.toEmbedding = W.1 := by
      ext ι
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f_map]
      exact Subtype.ext_iff
    rw [heq]; exact hfiber_eq U W U
  have htot_eq : Fintype.card (Equiv.Perm (Fin N)) = N.choose K * c0 := by
    rw [← Finset.card_univ, htot]
    calc ∑ W : KSub, (Finset.univ.filter fun ι => f_map ι = W).card
        = ∑ _W : KSub, c0 := Finset.sum_congr rfl fun W _ => hfib_c0 W
      _ = Fintype.card KSub * c0 := by simp [Finset.sum_const]
      _ = N.choose K * c0 := by rw [hcard_KSub]
  have hBalSub_card : (Finset.univ.filter fun W : KSub => isBal W.1).card = BalSet.card := by
    refine Finset.card_bij (fun W _ => W.1) ?_ ?_ ?_
    · intro W hW; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hW).2⟩
    · intro W₁ _ W₂ _ h; exact Subtype.ext h
    · intro W hW
      have hb := (Finset.mem_filter.mp hW).2
      exact ⟨⟨W, hbal_sub_K W hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  have hbal_eq : (Finset.univ.filter fun ι : Equiv.Perm (Fin N) => isBal (U.1.map
    ι.toEmbedding)).card =
      BalSet.card * c0 := by
    rw [hbal_fib]
    calc ∑ W ∈ Finset.univ.filter (fun W : KSub => isBal W.1),
            ((Finset.univ.filter fun ι => isBal (U.1.map ι.toEmbedding)).filter fun ι =>
              f_map ι = W).card
        = ∑ W ∈ Finset.univ.filter (fun W : KSub => isBal W.1),
            (Finset.univ.filter fun ι => f_map ι = W).card := by
          refine Finset.sum_congr rfl fun W hW => ?_
          congr 1; ext ι
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact fun h => h.2
          · intro h; refine ⟨?_, h⟩
            have heq := congr_arg Subtype.val h
            dsimp [f_map] at heq; rw [heq]; exact (Finset.mem_filter.mp hW).2
      _ = ∑ _W ∈ Finset.univ.filter (fun W : KSub => isBal W.1), c0 :=
          Finset.sum_congr rfl fun W _ => hfib_c0 W
      _ = BalSet.card * c0 := by rw [Finset.sum_const, smul_eq_mul, hBalSub_card]
  rw [htot_eq, hbal_eq]
  dsimp [q]
  have hkd_pos : (0 : ℝ) < ((k + 1) ^ d : ℕ) := by positivity
  rw [inv_mul_le_iff₀ hkd_pos]
  have hnat : N.choose K * c0 ≤ (k + 1) ^ d * (BalSet.card * c0) := by
    calc N.choose K * c0 ≤ ((k + 1) ^ d * BalSet.card) * c0 := Nat.mul_le_mul_right c0 hNchoose_le
      _ = (k + 1) ^ d * (BalSet.card * c0) := by ring
  exact_mod_cast hnat

/-- **Lemma 5 (Random-permutation block balancing).** For integers `k, d ≥ 1` and `0 ≤ K ≤ k d`,
given any `PM1` circuit `E` computing `⨂_{t : Fin d} P_{k, balSched d K t}`, there exists a
`PM1` circuit `C` computing `P_{k d, K}` with `deg_L(C) ≤ k d (k + 1)^d deg_L(E)` and
`deg_R(C) ≤ deg_R(E)`. -/
theorem exists_block_balanced_circuit {k d K : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (hK : K ≤ k * d)
    (E : PM1Circuit (kronFamily (sliceMat k) (balSched d K))) :
    ∃ C : PM1Circuit (sliceMat (k * d) K),
      C.maxDegL ≤ k * d * (k + 1) ^ d * E.maxDegL ∧
      C.maxDegR ≤ E.maxDegR := by
  classical
  set N := k * d
  have hN_pos : 0 < N := Nat.mul_pos hk hd
  let sched := balSched d K
  let isBal : Finset (Fin N) → Prop := fun W =>
    ∀ t : Fin d, (Finset.univ.filter fun j : Fin k => blockEquiv k d (t, j) ∈ W).card = sched t
  -- Step 1: Total `K`-subsets is at most `(k + 1)^d` times the number of balanced `K`-subsets
  have hbal_sub_K : ∀ W : Finset (Fin N), isBal W → W.card = K := by
    intro W hW
    have hcard_W : W.card = ∑ t : Fin d, (Finset.univ.filter fun j : Fin k => blockEquiv k d (t,
      j) ∈ W).card := by
      have hmap : W.card = (Finset.univ.filter fun p : Fin d × Fin k => blockEquiv k d p ∈ W).card
        := by
        refine Finset.card_bij (fun x _ => (blockEquiv k d).symm x) ?_ ?_ ?_
        · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩
        · intro x₁ _ x₂ _ h; exact (blockEquiv k d).symm.injective h
        · intro p hp
          exact ⟨blockEquiv k d p, (Finset.mem_filter.mp hp).2, by simp⟩
      rw [hmap, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => by rw [Finset.card_filter]
    rw [hcard_W]
    calc ∑ t : Fin d, (Finset.univ.filter fun j : Fin k => blockEquiv k d (t, j) ∈ W).card
        = ∑ t : Fin d, sched t := Finset.sum_congr rfl fun t _ => hW t
      _ = K := balSched_sum hd
  let BalSet := Finset.univ.filter isBal
  have hBal_card : BalSet.card = ∏ t : Fin d, k.choose (sched t) :=
    card_subsets_with_profile sched
  have hBal_pos : 0 < BalSet.card := by
    rw [hBal_card]
    exact Finset.prod_pos fun t _ => Nat.choose_pos (balSched_le hd hK t)
  have hNchoose_le : N.choose K ≤ (k + 1) ^ d * BalSet.card := by
    let prof : Finset (Fin N) → (Fin d → Fin (k + 1)) := fun W t =>
      ⟨(Finset.univ.filter fun j : Fin k => blockEquiv k d (t, j) ∈ W).card,
        Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩
    have hK_card : N.choose K = (Finset.univ.powersetCard K : Finset (Finset (Fin N))).card := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hK_card, Finset.card_eq_sum_card_fiberwise (f := prof) (t := Finset.univ) (fun _ _ =>
      Finset.mem_univ _)]
    calc ∑ c : Fin d → Fin (k + 1), ((Finset.univ.powersetCard K).filter fun W => prof W = c).card
        ≤ ∑ _c : Fin d → Fin (k + 1), BalSet.card := by
          refine Finset.sum_le_sum fun c _ => ?_
          by_cases hsum : ∑ t : Fin d, (c t).val = K
          · have hsub : ((Finset.univ.powersetCard K).filter fun W => prof W = c) ⊆
                Finset.univ.filter fun W : Finset (Fin N) =>
                  ∀ t : Fin d, (Finset.univ.filter fun j : Fin k => blockEquiv k d (t,
                    j) ∈ W).card = (c t).val := by
              intro W hW
              rw [Finset.mem_filter] at hW ⊢
              exact ⟨Finset.mem_univ _, fun t => congr_arg Fin.val (congr_fun hW.2 t)⟩
            calc ((Finset.univ.powersetCard K).filter fun W => prof W = c).card
                ≤ (Finset.univ.filter fun W : Finset (Fin N) =>
                    ∀ t : Fin d, (Finset.univ.filter fun j : Fin k => blockEquiv k d (t,
                      j) ∈ W).card = (c t).val).card :=
                  Finset.card_le_card hsub
              _ = ∏ t : Fin d, k.choose (c t).val := card_subsets_with_profile (fun t => (c t).val)
              _ ≤ ∏ t : Fin d, k.choose (sched t) :=
                  prod_choose_le_balSched hd hK (fun t => (c t).val)
                    (fun t => Nat.lt_succ_iff.mp (c t).isLt) hsum
              _ = BalSet.card := hBal_card.symm
          · have hempty : ((Finset.univ.powersetCard K).filter fun W => prof W = c) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro W hW hprof
              apply hsum
              rw [Finset.mem_powersetCard] at hW
              have hcard_W : W.card = ∑ t : Fin d, (Finset.univ.filter fun j : Fin k =>
                blockEquiv k d (t, j) ∈ W).card := by
                have hmap : W.card = (Finset.univ.filter fun p : Fin d × Fin k =>
                  blockEquiv k d p ∈ W).card := by
                  refine Finset.card_bij (fun x _ => (blockEquiv k d).symm x) ?_ ?_ ?_
                  · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩
                  · intro x₁ _ x₂ _ h; exact (blockEquiv k d).symm.injective h
                  · intro p hp; exact ⟨blockEquiv k d p, (Finset.mem_filter.mp hp).2, by simp⟩
                rw [hmap, Finset.card_filter, Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun t _ => by rw [Finset.card_filter]
              have hprof_val : ∀ t : Fin d,
                  (c t).val = (Finset.univ.filter fun j : Fin k => blockEquiv k d (t, j) ∈ W).card
                    :=
                fun t => (congr_arg Fin.val (congr_fun hprof t)).symm
              calc ∑ t : Fin d, (c t).val = W.card := by simp_rw [hprof_val]; exact hcard_W.symm
                _ = K := hW.2
            rw [hempty, Finset.card_empty]; exact Nat.zero_le _
      _ = (k + 1) ^ d * BalSet.card := by
          simp [Finset.sum_const, Fintype.card_fin]
  -- Step 2: Uniformity of permutation action on `K`-subsets
  let KSub := {U : Finset (Fin N) // U.card = K}
  have hcard_KSub : Fintype.card KSub = N.choose K := by
    simpa only [KSub, Fintype.card_fin] using
      (Fintype.card_finset_len (α := Fin N) K)
  set q : ℝ := (((k + 1) ^ d : ℕ) : ℝ)⁻¹
  have hq_pos : 0 < q := by positivity
  have hcov := blockBalancedPermutation_density isBal hbal_sub_K hNchoose_le
  -- Step 3: Probabilistic covering with `M = k * d * (k + 1)^d` permutations
  set M : ℕ := N * (k + 1) ^ d
  have hlog_lt : Real.log (Fintype.card KSub : ℝ) < q * (M : ℝ) := by
    have hle2N : (Fintype.card KSub : ℝ) ≤ (2 : ℝ) ^ N := by
      rw [hcard_KSub]; exact_mod_cast Nat.choose_le_two_pow N K
    have hKSub_pos : 0 < Fintype.card KSub := by rw [hcard_KSub]; exact Nat.choose_pos hK
    have hlog1 : Real.log (Fintype.card KSub : ℝ) ≤ (N : ℝ) * Real.log 2 := by
      calc Real.log (Fintype.card KSub : ℝ)
          ≤ Real.log ((2 : ℝ) ^ N) := Real.log_le_log (Nat.cast_pos.mpr hKSub_pos) hle2N
        _ = (N : ℝ) * Real.log 2 := Real.log_pow 2 N
    have hqM : q * (M : ℝ) = (N : ℝ) := by
      dsimp [q, M]
      rw [Nat.cast_mul]
      have hne : (((k + 1) ^ d : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rw [hqM]
    have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    nlinarith [log_two_lt_one]
  have hKSub_pos : 0 < Fintype.card KSub := by rw [hcard_KSub]; exact Nat.choose_pos hK
  obtain ⟨perms, hperms⟩ := exists_cover_of_log_lt
    (fun (ι : Equiv.Perm (Fin N)) (U : KSub) => isBal (U.1.map ι.toEmbedding))
    hq_pos hcov hKSub_pos hlog_lt
  -- Step 4: Build circuit `C` on gates `Fin E.sub.m × Fin M`
  let owner : QuerySlice N K → Fin M := fun y => Classical.choose (hperms ⟨specSet y.1, y.2⟩)
  have howner : ∀ y : QuerySlice N K, isBal ((specSet y.1).map (perms (owner y)).toEmbedding) :=
    fun y => Classical.choose_spec (hperms ⟨specSet y.1, y.2⟩)
  let splitX : Equiv.Perm (Fin N) → BinStr N → (Fin d → BinStr k) :=
    fun ι x t j => x (ι.symm (blockEquiv k d (t, j)))
  let splitY : ∀ y : QuerySlice N K, ∀ t : Fin d, QuerySlice k (sched t) :=
    fun y t =>
      ⟨fun j => y.1 ((perms (owner y)).symm (blockEquiv k d (t, j))), by
        have hspec : specSet (fun j : Fin k => y.1 ((perms (owner y)).symm (blockEquiv k d (t,
          j)))) =
            Finset.univ.filter fun j : Fin k =>
              blockEquiv k d (t, j) ∈ (specSet y.1).map (perms (owner y)).toEmbedding := by
          ext j
          simp only [specSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Equiv.toEmbedding_apply]
          constructor
          · intro hne
            exact ⟨(perms (owner y)).symm (blockEquiv k d (t, j)), hne, by simp⟩
          · rintro ⟨a, ha, heq⟩
            have hsymm : (perms (owner y)).symm (blockEquiv k d (t, j)) = a := by
              rw [← heq]; simp
            rw [hsymm]; exact ha
        rw [hspec]; exact howner y t⟩
  let G := Fin E.sub.m × Fin M
  let L : Matrix (BinStr N) G ℤ :=
    Matrix.of fun x g => E.sub.L (splitX (perms g.2) x) g.1
  let R : Matrix G (QuerySlice N K) ℤ :=
    Matrix.of fun g y => if g.2 = owner y then E.sub.R g.1 (splitY y) else 0
  have hL : ∀ x g, |L x g| ≤ 1 := fun x g => E.sub.L_pm1 _ _
  have hR : ∀ g y, |R g y| ≤ 1 := by
    intro g y
    dsimp [R]
    split_ifs
    · exact E.sub.R_pm1 _ _
    · norm_num
  let sub := PM1Subcircuit.ofFintype L R hL hR
  have hmul : sub.L * sub.R = sliceMat N K := by
    rw [PM1Subcircuit.ofFintype_mul]
    ext x y
    simp only [L, R, Matrix.mul_apply, Matrix.of_apply, sliceMat]
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single (owner y)]
    · simp only [ite_true]
      have hE := congr_fun (congr_fun E.mul_eq (splitX (perms (owner y)) x)) (splitY y)
      rw [Matrix.mul_apply] at hE
      rw [hE]
      unfold kronFamily sliceMat partialMatchKron
      simp only [Matrix.of_apply, splitX, splitY]
      rw [← Fintype.prod_prod_type']
      exact Fintype.prod_equiv ((blockEquiv k d).trans (perms (owner y)).symm) _ _ fun p => rfl
    · intro i _ hne
      apply Finset.sum_eq_zero; intro m _; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨⟨sub, hmul⟩, ?_, ?_⟩
  · apply PM1Subcircuit.maxDegL_le
    intro x
    change sub.degL x ≤ M * E.maxDegL
    dsimp only [sub]
    rw [PM1Subcircuit.ofFintype_degL, Finset.card_filter]
    have hcongr : (∑ g : G, if L x g ≠ 0 then 1 else 0) =
        ∑ g : G, if E.sub.L (splitX (perms g.2) x) g.1 ≠ 0 then 1 else 0 :=
      Finset.sum_congr rfl fun g _ => by
        by_cases h : E.sub.L (splitX (perms g.2) x) g.1 ≠ 0 <;> simp [L, Matrix.of_apply, h]
    rw [hcongr, Fintype.sum_prod_type_right]
    calc ∑ i : Fin M, ∑ m : Fin E.sub.m, (if E.sub.L (splitX (perms i) x) m ≠ 0 then 1 else 0)
        = ∑ i : Fin M, E.sub.degL (splitX (perms i) x) :=
          Finset.sum_congr rfl fun i _ => by rw [← Finset.card_filter]; rfl
      _ ≤ ∑ _i : Fin M, E.maxDegL := Finset.sum_le_sum fun i _ => E.sub.degL_le_maxDegL _
      _ = M * E.maxDegL := by simp [Finset.sum_const]
  · apply PM1Subcircuit.maxDegR_le
    intro y
    change sub.degR y ≤ E.maxDegR
    dsimp only [sub]
    rw [PM1Subcircuit.ofFintype_degR, Finset.card_filter]
    have hcongr : (∑ g : G, if R g y ≠ 0 then 1 else 0) =
        ∑ g : G, if (if g.2 = owner y then E.sub.R g.1 (splitY y) else 0) ≠ 0 then 1 else 0 :=
      Finset.sum_congr rfl fun g _ => by
        by_cases h : (if g.2 = owner y then E.sub.R g.1 (splitY y) else 0) ≠ 0 <;>
          simp [R, Matrix.of_apply, h]
    rw [hcongr, Fintype.sum_prod_type_right, Finset.sum_eq_single (owner y)]
    · simp only [ite_true, ← Finset.card_filter]
      exact E.sub.degR_le_maxDegR (splitY y)
    · intro i _ hne
      apply Finset.sum_eq_zero; intro m _; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

end Ye2612

end
