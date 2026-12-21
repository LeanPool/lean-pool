/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Dictionary
public import LeanPool.OrdinaryChowla.Entropy.Incidence
public import LeanPool.OrdinaryChowla.Entropy.Paired
public import LeanPool.OrdinaryChowla.Entropy.Residual
public import LeanPool.OrdinaryChowla.Law.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Entropy bound for a fixed tuple of bins

The input assumptions are numerical caps, mass and window bounds, and
the finite alphabets of the preceding stage. Both the posterior estimate
and the bound on intersections are proved for the actual incidences.
-/

@[expose] public section
noncomputable section

/-! ## Weighted label tables for the ordinary cutoff law

The finite conditional entropy argument only needs the masses of the
joint public and private labels. The target can be any bounded observation.
-/

section

open Finset Chowla.Law
namespace Chowla.Entropy.Ordinary

variable (u : Cut) (k : ℕ)

section Moments

variable {W Y : Obs}

/-- The mean of a bounded observation with a nonnegative weight. -/
def wmean (W Y : Obs) : ℝ := I u k (fun X n => W X n * Y X n) / I u k W

theorem wmean_mul (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n) (hY : Bdd Y) :
    I u k W * wmean u k W Y = I u k (fun X n => W X n * Y X n) := by
  by_cases h : I u k W = 0
  · rw [h, zero_mul]
    obtain ⟨C, hC⟩ := hY
    have hle := (abs_I_le u k (hW.mul (show Bdd Y from ⟨C, hC⟩))).trans
      (I_mono u k (hW.mul (show Bdd Y from ⟨C, hC⟩)).abs (hW.mul (bdd_const C))
        (fun X n => by
          rw [abs_mul, abs_of_nonneg (hW₀ X n)]
          exact mul_le_mul_of_nonneg_left (hC X n) (hW₀ X n)))
    rw [I_mul_const u k hW, h, zero_mul] at hle
    exact (abs_nonpos_iff.mp hle).symm
  · exact mul_div_cancel₀ _ h

theorem weighted_shift_sq (hW : Bdd W) (hY : Bdd Y) (a : ℝ) :
    I u k (fun X n => W X n * (Y X n - a) ^ 2) =
      I u k (fun X n => W X n * (Y X n) ^ 2) -
        I u k (fun X n => W X n * Y X n) * (2 * a) + I u k W * a ^ 2 := by
  have h₁ := hW.mul hY.sq
  have h₂ := (hW.mul hY).mul (bdd_const (2 * a))
  have h₃ := hW.mul (bdd_const (a ^ 2))
  rw [← I_mul_const u k (hW.mul hY), ← I_mul_const u k hW,
    ← I_sub u k h₁ h₂, ← I_add u k (h₁.sub h₂) h₃]
  exact I_congr u k fun _ _ _ _ => by ring

theorem weighted_shift_mean (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (hY : Bdd Y) (a : ℝ) :
    I u k (fun X n => W X n * (Y X n - a) ^ 2) =
      I u k W * (wmean u k W Y - a) ^ 2 +
        I u k (fun X n => W X n * (Y X n - wmean u k W Y) ^ 2) := by
  rw [weighted_shift_sq u k hW hY, weighted_shift_sq u k hW hY,
    ← wmean_mul u k hW hW₀ hY]
  ring

variable {K : Type*} [DecidableEq K]

/-- A bounded weight restricted to one joint label. -/
def onLabel (W : Obs) (s : ℕ → ℕ → K) (j : K) : Obs :=
  fun X n => if s X n = j then W X n else 0

theorem bdd_onLabel (hW : Bdd W) (s : ℕ → ℕ → K) (j : K) : Bdd (onLabel W s j) := by
  obtain ⟨C, hC⟩ := hW
  refine ⟨C, fun X n => ?_⟩
  unfold onLabel
  split
  · exact hC X n
  · simpa using (abs_nonneg (W X n)).trans (hC X n)

theorem onLabel_nonneg (hW₀ : ∀ X n, 0 ≤ W X n) (s : ℕ → ℕ → K) (j : K) (X n : ℕ) :
    0 ≤ onLabel W s j X n := by
  unfold onLabel
  split
  · exact hW₀ X n
  · exact le_rfl

theorem I_lookup [Fintype K] (hW : Bdd W) (s : ℕ → ℕ → K) (f : K → Obs)
    (hf : ∀ j, Bdd (f j)) :
    I u k (fun X n => W X n * f (s X n) X n) =
      ∑ j, I u k (fun X n => onLabel W s j X n * f j X n) := by
  rw [← I_sum u k univ (fun j X n => onLabel W s j X n * f j X n)
    (fun j _ => (bdd_onLabel hW s j).mul (hf j))]
  refine I_congr u k fun X n _ _ => ?_
  simp [onLabel, ite_mul]

end Moments

section Labels

variable {B Ω D V : Type*} [Fintype B] [Fintype Ω] [Fintype D] [Fintype V]
  [DecidableEq B] [DecidableEq Ω]

/-- Joint masses in the ordinary cutoff law. -/
def labelMass (W : Obs) (s : ℕ → ℕ → B × Ω) (b : B) (i : Ω) : ℝ :=
  I u k (onLabel W s (b, i))

/-- The target mean within each joint label. -/
def targetMean (W : Obs) (s : ℕ → ℕ → B × Ω) (Y : V → Obs) (b : B) (v : V) (i : Ω) : ℝ :=
  wmean u k (onLabel W s (b, i)) (Y v)

/-- The part of the error common to all readings determined by the two labels. -/
def residualRisk (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (Y : V → Obs) : ℝ :=
  ∑ b, ∑ v, ∑ i, rowMass (w b v) *
    I u k (fun X n => onLabel W s (b, i) X n * (Y v X n - targetMean u k W s Y b v i) ^ 2)

/-- Integrated squared error across all rows. -/
def risk (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (Y : V → Obs)
    (a : B → V → D → Ω → ℝ) : ℝ :=
  I u k (fun X n => W X n * ∑ v, ∑ d,
    w (s X n).1 v d * (Y v X n - a (s X n).1 v d (s X n).2) ^ 2)

/-- Integrated squared error of the decoder. -/
def singleRisk (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (Y : V → Obs)
    (z : B → V → Ω → ℝ) : ℝ :=
  I u k (fun X n => W X n * ∑ v,
    rowMass (w (s X n).1 v) * (Y v X n - z (s X n).1 v (s X n).2) ^ 2)

variable {W : Obs} {Y : V → Obs} {w : B → V → D → ℝ}

omit [Fintype B] [Fintype Ω] in
theorem labelMass_nonneg (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (b : B) (i : Ω) : 0 ≤ labelMass u k W s b i :=
  I_nonneg u k (bdd_onLabel hW s (b, i)) (onLabel_nonneg hW₀ s (b, i))

theorem residualRisk_nonneg (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hw : ∀ b v d, 0 ≤ w b v d)
    (hY : ∀ v, Bdd (Y v)) : 0 ≤ residualRisk u k W s w Y :=
  sum_nonneg fun b _ => sum_nonneg fun v _ => sum_nonneg fun i _ =>
    mul_nonneg (rowMass_nonneg (hw b v))
      (I_nonneg u k ((bdd_onLabel hW s (b, i)).mul
        ((hY v).sub (bdd_const (targetMean u k W s Y b v i))).sq)
        (fun X n => mul_nonneg (onLabel_nonneg hW₀ s (b, i) X n) (sq_nonneg _)))

private theorem at_label {Y : Obs} (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (hY : Bdd Y) (w a : D → ℝ) :
    I u k (fun X n => W X n * ∑ d, w d * (Y X n - a d) ^ 2) =
        I u k W * (∑ d, w d * (wmean u k W Y - a d) ^ 2) +
        rowMass w * I u k (fun X n => W X n * (Y X n - wmean u k W Y) ^ 2) := by
  let f (d : D) (X n : ℕ) := W X n * (Y X n - a d) ^ 2
  have hf (d : D) : Bdd (f d) := hW.mul (hY.sub (bdd_const _)).sq
  calc
    _ = I u k (fun X n => ∑ d, w d * f d X n) := by
      refine I_congr u k fun X n _ _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun d _ => mul_left_comm _ _ _
    _ = _ := by
      rw [I_sum u k univ (fun d X n => w d * f d X n) (fun d _ => (bdd_const _).mul (hf d)),
        mul_sum, rowMass, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [I_const_mul u k (w d) (hf d)]
      unfold f
      rw [weighted_shift_mean u k hW hW₀ hY]
      ring

theorem risk_eq_rowMse_add (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hY : ∀ v, Bdd (Y v))
    (w : B → V → D → ℝ) (a : B → V → D → Ω → ℝ) :
    risk u k W s w Y a =
      rowMse (labelMass u k W s) w (targetMean u k W s Y) a + residualRisk u k W s w Y := by
  let f (j : B × Ω) (v : V) (X n : ℕ) :=
    ∑ d, w j.1 v d * (Y v X n - a j.1 v d j.2) ^ 2
  have hf (j : B × Ω) (v : V) : Bdd (f j v) :=
    bdd_sum univ (fun d X n => w j.1 v d * (Y v X n - a j.1 v d j.2) ^ 2)
      fun d _ => (bdd_const _).mul ((hY v).sub (bdd_const _)).sq
  have hf' (j : B × Ω) : Bdd (fun X n => ∑ v, f j v X n) :=
    bdd_sum univ (f j) fun v _ => hf j v
  unfold risk
  rw [I_lookup u k hW s (fun j X n => ∑ v, f j v X n) hf', Fintype.sum_prod_type]
  unfold rowMse residualRisk
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [← sum_add_distrib]
  rw [sum_comm (f := fun v i =>
    labelMass u k W s b i * (∑ d, w b v d * (targetMean u k W s Y b v i - a b v d i) ^ 2) +
      rowMass (w b v) * I u k (fun X n =>
        onLabel W s (b, i) X n * (Y v X n - targetMean u k W s Y b v i) ^ 2))]
  refine sum_congr rfl fun i _ => ?_
  have hWi := bdd_onLabel hW s (b, i)
  calc
    _ = I u k (fun X n => ∑ v, onLabel W s (b, i) X n * f (b, i) v X n) :=
      I_congr u k fun _ _ _ _ => mul_sum _ _ _
    _ = _ := by
      rw [I_sum u k univ (fun v X n => onLabel W s (b, i) X n * f (b, i) v X n)
        (fun v _ => hWi.mul (hf (b, i) v))]
      exact sum_congr rfl fun v _ => at_label u k hWi (onLabel_nonneg hW₀ s (b, i))
        (hY v) (w b v) (fun d => a b v d i)

end Labels
end Chowla.Entropy.Ordinary

end

/-! ## Row entropy contraction directly on an ordinary cutoff law -/

section

open Finset Chowla.Law
namespace Chowla.Entropy.Ordinary

variable {B Ω D V : Type*} [Fintype B] [Fintype Ω] [Fintype D] [Fintype V]
  [DecidableEq B] [DecidableEq Ω]
  (u : Cut) (k : ℕ) {W : Obs} {Y : V → Obs} {w : B → V → D → ℝ}

theorem singleRisk_eq_mse_add (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hY : ∀ v, Bdd (Y v)) (w : B → V → D → ℝ)
    (z : B → V → Ω → ℝ) :
    singleRisk u k W s w Y z =
      mse (labelMass u k W s) w (targetMean u k W s Y) z + residualRisk u k W s w Y := by
  simpa only [singleRisk, risk, rowMse, mse, rowMass, ← sum_mul, mul_assoc] using
    (risk_eq_rowMse_add u k hW hW₀ s hY w (fun b v _ i => z b v i))

theorem sum_labelMass_mul (hW : Bdd W) (s : ℕ → ℕ → B × Ω) (f : B → ℝ) :
    (∑ b, (∑ i, labelMass u k W s b i) * f b) =
      I u k (fun X n => W X n * f (s X n).1) := by
  rw [I_lookup u k hW s (fun j _ _ => f j.1) (fun _ => bdd_const _),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i _ => (I_mul_const u k (bdd_onLabel hW s (b, i)) (f b)).symm

theorem totalWeight_eq_I (hW : Bdd W) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) :
    totalWeight (labelMass u k W s) w =
      I u k (fun X n => W X n * ∑ v, rowMass (w (s X n).1 v)) := by
  rw [← sum_labelMass_mul u k hW s (fun b => ∑ v, rowMass (w b v))]
  unfold totalWeight
  exact sum_congr rfl fun b _ => by rw [← sum_mul, mul_comm]

theorem charge_eq_I (hW : Bdd W) (s : ℕ → ℕ → B × Ω) (μ : B → D → ℝ) (c : D → ℝ)
    (θ : ℝ) :
    charge (labelMass u k W s) μ c θ =
      I u k (fun X n => W X n * ∑ d, μ (s X n).1 d * c d) / θ :=
  congrArg (· / θ) (sum_labelMass_mul u k hW s fun b => ∑ d, μ b d * c d)

theorem transfer_risk_bound (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hY : ∀ v, Bdd (Y v))
    (hw : ∀ b v d, 0 ≤ w b v d) {a : B → V → D → Ω → ℝ}
    {z : B → V → Ω → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ y, √(mse (labelMass u k W s) w y z) ≤ √(rowMse (labelMass u k W s) w y a) + δ) :
    √(singleRisk u k W s w Y z) ≤ √(risk u k W s w Y a) + δ := by
  rw [singleRisk_eq_mse_add u k hW hW₀ s hY, risk_eq_rowMse_add u k hW hW₀ s hY]
  exact transfer_residual_bound (labelMass_nonneg u k hW hW₀ s) hw
    (residualRisk_nonneg u k hW hW₀ s hw hY) hδ h _

variable [DecidableEq D] {M : B → D → Type*} [∀ b d, Fintype (M b d)]
  [∀ b d, DecidableEq (M b d)]

/-- Weighted Lemma 10 in the ordinary law. The sole sample data passed to
the decoder are the public label and one retained tuple. All dependence on
the cutoff and sample in the dictionary is through those finite data. -/
theorem cut_contraction_with_overlap_bound
    (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (μ : B → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (c : D → ℝ) (θ β : ℝ)
    (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (hw : ∀ b v d, 0 ≤ w b v d)
    (hmass : I u k (fun X n => W X n * ∑ v, rowMass (w (s X n).1 v)) ≤ 1)
    (hb : 0 ≤ β) (hβ : ∀ b v d, post (w b v) d ≤ β)
    (hμ : ∀ b d, 0 ≤ μ b d)
    (hover : ∀ b d e, d ≠ e → (∑ v, w b v d * post (w b v) e) ≤ μ b d)
    (hc : ∀ d, 0 ≤ c d) (hθ : 0 < θ)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (c d))
    (hf : ∀ b v d x, |f b v d x| ≤ 1) :
    ∃ S : Finset D, (∑ d ∈ S, c d) ≤ θ * ∑ d, c d ∧
      (∀ b r v, |decodeRows (labelMass u k W s) w A f S b r v| ≤ 1) ∧
      ((dictionary (labelMass u k W s) w A f S).card : ℝ) ≤
        Fintype.card B * Real.exp (θ * ∑ d, c d) ∧
      ∀ Y : V → Obs, (∀ v, Bdd (Y v)) →
        √(singleRisk u k W s w Y (decoded (labelMass u k W s) w A f S)) ≤
          √(risk u k W s w Y (readRows A f)) + 2*√β +
            √(√(8 * (I u k (fun X n => W X n * ∑ d, μ (s X n).1 d * c d) / θ))) := by
  have hm : totalWeight (labelMass u k W s) w ≤ 1 :=
    (totalWeight_eq_I u k hW s w).le.trans hmass
  have hc' (b : B) (d : D) : Real.log (Fintype.card (M b d)) ≤ c d := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (M b d))).eq_or_lt with h | h
    · rw [← h, Real.log_zero]
      exact hc d
    · exact (Real.log_le_iff_le_exp h).mpr (hcard b d)
  obtain ⟨S, hs, hbound, hfin⟩ :=
    contraction_with_overlap_bound (labelMass u k W s) w μ A f c θ β
      (labelMass_nonneg u k hW hW₀ s) hw hm hb hβ hμ hover hc hθ hc' hf
  refine ⟨S, hs, hbound, dictionary_card_le hcard hs, ?_⟩
  intro Y hY
  rw [← charge_eq_I u k hW s μ c θ, add_assoc]
  refine transfer_risk_bound u k hW hW₀ s hY hw (by positivity) (fun y => ?_)
  rw [← add_assoc]
  exact hfin y

end Chowla.Entropy.Ordinary

end

/-! ## One step of row compression

At fixed bins the public labels determine the incidence weights.
The input readings are arbitrary functions of the row messages.
The retained subset is fixed simultaneously for all samples and targets.
-/

section

open Finset Chowla.Law
namespace Chowla.Entropy.Ordinary

section Numerical

variable {D : Type*} [Fintype D]

/-- Control the information charge by the upper bound on the ratio dH/N.
The previous weight cap cancels the normalization of the message cost. -/
theorem charge_bound_of_window (η step : D → ℝ) {N H B₀ R β ρ θ L : ℝ}
    (hη : ∀ d, 0 ≤ η d) (hnorm : ∑ d, η d = 1)
    (hN : 0 < N) (hB : 0 < B₀)
    (hR : 0 ≤ R) (hb : 0 ≤ β) (hρ : 0 ≤ ρ) (hθ : 0 < θ)
    (hwin : ∀ d, step d * H / N ≤ L) :
    (∑ d, η d * step d / N * B₀ * R * β * (H * ρ / B₀)) / θ ≤ L * β * ρ * R / θ := by
  refine div_le_div_of_nonneg_right ?_ hθ.le
  calc
    _ = ∑ d, η d * (step d * H / N * β * ρ * R) := by
      refine sum_congr rfl fun d _ => ?_
      field_simp
    _ ≤ ∑ d, η d * (L * β * ρ * R) :=
      sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hwin d) hb) hρ) hR) (hη d)
    _ = _ := by rw [← sum_mul, hnorm, one_mul]

end Numerical

variable {B Ω D V : Type*} [Fintype B] [Fintype Ω] [Fintype D] [Fintype V]
  [DecidableEq B] [DecidableEq Ω] [DecidableEq D]
  {M : B → D → Type*} [∀ b d, Fintype (M b d)] [∀ b d, DecidableEq (M b d)]
  (u : Cut) (k : ℕ)

/-- One deterministic subset of the messages gives a bounded dictionary
and the stated root mean square error for every bounded target. -/
def StageOutput (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (C θ β J : ℝ) : Prop :=
  ∃ S : Finset D, (S.card : ℝ) * C ≤ θ * (Fintype.card D * C) ∧
    (∀ word ∈ dictionary (labelMass u k W s) w A f S, ∀ v, |word v| ≤ 1) ∧
    ((dictionary (labelMass u k W s) w A f S).card : ℝ) ≤
      Fintype.card B * Real.exp (θ * (Fintype.card D * C)) ∧
    ∀ Y : V → Obs, (∀ v, Bdd (Y v)) →
      √(singleRisk u k W s w Y (decoded (labelMass u k W s) w A f S)) ≤
        √(risk u k W s w Y (readRows A f)) + 2*√β + √(√(8 * J))

/-- Sparse row intersections turn pointwise weight bounds into an
information estimate. The ambient law may be a subprobability. -/
theorem sparse_contraction
    (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (κ : D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (C θ β J : ℝ)
    (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n) (hWnorm : I u k W ≤ 1)
    (hw : ∀ b v d, 0 ≤ w b v d)
    (hmass : I u k (fun X n => W X n * ∑ v, rowMass (w (s X n).1 v)) ≤ 1)
    (hb : 0 ≤ β) (hβ : ∀ b v d, post (w b v) d ≤ β)
    (hκ : ∀ d, 0 ≤ κ d) (hcap : ∀ b v d, w b v d ≤ κ d)
    (hs : SingleIntersections w)
    (hC : 0 ≤ C) (hθ : 0 < θ)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp C)
    (hf : ∀ b v d x, |f b v d x| ≤ 1)
    (hJ : (∑ d, κ d * β * C) / θ ≤ J) :
    StageOutput u k W s w A f C θ β J := by
  obtain ⟨S, hcost, _, hd, herr⟩ :=
    cut_contraction_with_overlap_bound u k W s w (fun _ d => κ d * β) A f (fun _ => C)
      θ β hW hW₀ hw hmass hb hβ (fun _ d => mul_nonneg (hκ d) hb)
      (hs.overlap_le hκ hcap hw hb hβ) (fun _ => hC) hθ hcard hf
  simp only [sum_const, card_univ, nsmul_eq_mul] at hcost hd
  refine ⟨S, hcost, (fun _ h => abs_le_one_of_mem_dictionary
    (labelMass_nonneg u k hW hW₀ s) hw hf h), hd, ?_⟩
  intro Y hY
  refine (herr Y hY).trans (add_le_add le_rfl (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))))
  rw [I_mul_const u k hW]
  refine le_trans (div_le_div_of_nonneg_right ?_ hθ.le) hJ
  exact mul_le_of_le_one_left (sum_nonneg fun d _ => mul_nonneg (mul_nonneg (hκ d) hb) hC) hWnorm

end Chowla.Entropy.Ordinary

end

open Finset Chowla.Law
namespace Chowla.Entropy.Ordinary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → Type*} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  {B Ω : Type*} [Fintype B] [DecidableEq B] [Fintype Ω] [DecidableEq Ω]
  {M : B → (∀ i, T i) → Type*} [∀ b d, Fintype (M b d)] [∀ b d, DecidableEq (M b d)]
  {N H : ℕ} (u : Cut) (k : ℕ)

/-- One application of the entropy lemma at fixed bins. Here W belongs
to the cutoff law, while a denotes the old residue weight. -/
theorem prime_stage
    (W : Obs) (s : ℕ → ℕ → B × Ω) (r : ∀ i, T i → ℕ) (z : B → ℕ) (a : B → Fin N → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, Fin N → ∀ d, M b d → ℝ)
    (B₀ L ρ θ : ℝ) (R : ι → ℝ)
    (hp : ∀ i t, (r i t).Prime) (hH : ∀ i t, H ≤ r i t)
    (hinj : ∀ i, Function.Injective (r i))
    (hsep : ∀ i j t u, r i t = r j u → i = j)
    (hN : 0 < N) (hsize : ∀ d, N ≤ step r d * H)
    (hwin : ∀ d, (step r d : ℝ) * H / N ≤ L)
    (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n) (hWnorm : I u k W ≤ 1)
    (hB : 0 < B₀) (ha : ∀ b v, 0 ≤ a b v) (hA : ∀ b v, a b v ≤ B₀)
    (hR : ∀ i t y, extra (r i) y t ≤ R i)
    (hmass : I u k (fun X n => W X n * ∑ v : Fin N,
      (a (s X n).1 v * ∏ i, binWeight (r i) (z (s X n).1 + v)) / N) ≤ 1)
    (hρ : 0 ≤ ρ) (hθ : 0 < θ)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (H * ρ / B₀))
    (hf : ∀ b v d x, |f b v d x| ≤ 1) :
    StageOutput u k W s (incidence r z a) A f (H * ρ / B₀) θ
      ((2 : ℝ) ^ Fintype.card ι)⁻¹
      (L * ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ρ * (∏ i, R i) / θ) := by
  let η (_ : ∀ i, T i) := (Fintype.card (∀ i, T i) : ℝ)⁻¹
  have hη (d) : 0 ≤ η d := by unfold η; positivity
  have hnorm : ∑ d, η d = 1 := by
    simp only [η, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hr : 0 ≤ ∏ i, R i := by
    refine prod_nonneg fun i _ => ?_
    obtain ⟨t⟩ := ‹∀ i, Nonempty (T i)› i
    exact (extra_nonneg (hp i) 0 t).trans (hR i t 0)
  refine sparse_contraction u k W s (incidence r z a)
    (fun d => η d * step r d / N * B₀ * ∏ i, R i) A f _ _ _ _ hW hW₀ hWnorm
    (incidence_nonneg r z a hp ha) ?_ (by positivity) (incidence_post r z a hp hsep ha)
    (fun d => mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (hη d)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hB.le) hr)
    (incidence_cap r z a hp ha hA hR) (incidence_sparse r z a hp hsep hH hinj hsize)
    (by positivity) hθ hcard hf ?_
  · simpa only [incidence_mass r z a hp hsep] using hmass
  · exact charge_bound_of_window η (fun d => step r d) hη hnorm
      (by exact_mod_cast hN) hB hr (by positivity) hρ hθ hwin

end Chowla.Entropy.Ordinary
