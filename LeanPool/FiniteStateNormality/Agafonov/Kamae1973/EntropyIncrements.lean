/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteEntropy
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EmpiricalLaw
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Entropy increments of stationary block families

Finite strong subadditivity implies that the successive block-entropy increments of a
stationary finite-alphabet block family decrease. Subadditivity and Fekete's lemma then
identify the entropy rate as a lower bound for every increment.
-/

@[expose] public section



namespace Agafonov
namespace Kamae1973

open Filter Topology
open scoped BigOperators

private theorem finiteLawEntropy_scale {X : Type*} [Fintype X]
    (r : ℝ) (q : X → ℝ) (hq : ∑ x, q x = 1) :
    finiteLawEntropy (fun x => r * q x) =
      Real.negMulLog r + r * finiteLawEntropy q := by
  classical
  unfold finiteLawEntropy
  simp_rw [Real.negMulLog_mul]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hq, one_mul]

private theorem finiteLawEntropy_comp_equiv {X Y : Type*}
    [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → ℝ) :
    finiteLawEntropy (fun x => p (e x)) = finiteLawEntropy p := by
  classical
  unfold finiteLawEntropy
  exact Equiv.sum_comp e (fun y => Real.negMulLog (p y))

private theorem finiteLawEntropy_subnormalized_le_add_marginals
    {A D : Type*} [Fintype A] [Fintype D]
    (p : A × D → ℝ) (h0 : ∀ x, 0 ≤ p x) :
    finiteLawEntropy p + Real.negMulLog (∑ x, p x) ≤
      finiteLawEntropy (finiteFstMarginal p) +
        finiteLawEntropy (finiteSndMarginal p) := by
  classical
  let r : ℝ := ∑ x, p x
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun x _ => h0 x
  by_cases hr : r = 0
  · have hpzero : ∀ x, p x = 0 := by
      intro x
      apply le_antisymm
      · calc
          p x ≤ ∑ y, p y := Finset.single_le_sum
            (f := p) (fun y _ => h0 y) (Finset.mem_univ x)
          _ = 0 := hr
      · exact h0 x
    simp [hpzero, finiteLawEntropy, finiteFstMarginal, finiteSndMarginal]
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    let q : A × D → ℝ := fun x => p x / r
    have hq0 : ∀ x, 0 ≤ q x := fun x => div_nonneg (h0 x) hrpos.le
    have hqsum : ∑ x, q x = 1 := by
      simp only [q, div_eq_mul_inv]
      rw [← Finset.sum_mul, show (∑ x, p x) = r from rfl, mul_inv_cancel₀ hr]
    have hp_scale : (fun x => r * q x) = p := by
      funext x
      simp only [q, div_eq_mul_inv]
      calc
        r * (p x * r⁻¹) = p x * (r * r⁻¹) := by ring
        _ = p x := by rw [mul_inv_cancel₀ hr, mul_one]
    have hfst_scale : (fun a => r * finiteFstMarginal q a) = finiteFstMarginal p := by
      funext a
      unfold finiteFstMarginal
      calc
        r * ∑ d, q (a, d) = ∑ d, r * q (a, d) := by rw [Finset.mul_sum]
        _ = ∑ d, p (a, d) := by
          apply Finset.sum_congr rfl
          intro d _
          exact congrFun hp_scale (a, d)
    have hsnd_scale : (fun d => r * finiteSndMarginal q d) = finiteSndMarginal p := by
      funext d
      unfold finiteSndMarginal
      calc
        r * ∑ a, q (a, d) = ∑ a, r * q (a, d) := by rw [Finset.mul_sum]
        _ = ∑ a, p (a, d) := by
          apply Finset.sum_congr rfl
          intro a _
          exact congrFun hp_scale (a, d)
    have hscale_joint := finiteLawEntropy_scale r q hqsum
    rw [hp_scale] at hscale_joint
    have hscale_fst := finiteLawEntropy_scale r (finiteFstMarginal q)
      (finiteFstMarginal_sum q hqsum)
    rw [hfst_scale] at hscale_fst
    have hscale_snd := finiteLawEntropy_scale r (finiteSndMarginal q)
      (finiteSndMarginal_sum q hqsum)
    rw [hsnd_scale] at hscale_snd
    have hmi := finiteLawEntropy_le_add_marginals q hq0 hqsum
    have hmul :
        r * finiteLawEntropy q ≤
          r * finiteLawEntropy (finiteFstMarginal q) +
            r * finiteLawEntropy (finiteSndMarginal q) := by
      simpa only [mul_add] using mul_le_mul_of_nonneg_left hmi hr0
    calc
      finiteLawEntropy p + Real.negMulLog r =
          2 * Real.negMulLog r + r * finiteLawEntropy q := by
        rw [hscale_joint]
        ring
      _ ≤ 2 * Real.negMulLog r +
          (r * finiteLawEntropy (finiteFstMarginal q) +
            r * finiteLawEntropy (finiteSndMarginal q)) :=
        add_le_add le_rfl hmul
      _ = finiteLawEntropy (finiteFstMarginal p) +
          finiteLawEntropy (finiteSndMarginal p) := by
        rw [hscale_fst, hscale_snd]
        ring

/-- Finite Shannon entropy satisfies strong subadditivity for three finite variables. -/
theorem finiteLawEntropy_strong_subadditive
    {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    (p : A × B × D → ℝ) (h0 : ∀ x, 0 ≤ p x)
    (_h1 : ∑ x, p x = 1) :
    finiteLawEntropy p +
        finiteLawEntropy (fun b : B => ∑ a : A, ∑ d : D, p (a, b, d)) ≤
      finiteLawEntropy (fun ab : A × B => ∑ d : D, p (ab.1, ab.2, d)) +
        finiteLawEntropy (fun bd : B × D => ∑ a : A, p (a, bd.1, bd.2)) := by
  classical
  let fiber : B → A × D → ℝ := fun b ad => p (ad.1, b, ad.2)
  have hfiber (b : B) :
      finiteLawEntropy (fiber b) +
          Real.negMulLog (∑ a : A, ∑ d : D, p (a, b, d)) ≤
        finiteLawEntropy (fun a : A => ∑ d : D, p (a, b, d)) +
          finiteLawEntropy (fun d : D => ∑ a : A, p (a, b, d)) := by
    have h := finiteLawEntropy_subnormalized_le_add_marginals (fiber b)
      (fun ad => h0 (ad.1, b, ad.2))
    unfold finiteFstMarginal finiteSndMarginal at h
    simpa only [fiber, Fintype.sum_prod_type] using h
  have hsum := Finset.sum_le_sum fun b (_hb : b ∈ (Finset.univ : Finset B)) => hfiber b
  have hjoint : (∑ b : B, finiteLawEntropy (fiber b)) = finiteLawEntropy p := by
    unfold finiteLawEntropy
    simp only [fiber, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have hab :
      (∑ b : B, finiteLawEntropy (fun a : A => ∑ d : D, p (a, b, d))) =
        finiteLawEntropy (fun ab : A × B => ∑ d : D, p (ab.1, ab.2, d)) := by
    unfold finiteLawEntropy
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have hbd :
      (∑ b : B, finiteLawEntropy (fun d : D => ∑ a : A, p (a, b, d))) =
        finiteLawEntropy (fun bd : B × D => ∑ a : A, p (a, bd.1, bd.2)) := by
    unfold finiteLawEntropy
    simp only [Fintype.sum_prod_type]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hjoint, hab, hbd] at hsum
  exact hsum

private def snocWordEquiv {C : Type*} (n : ℕ) :
    (Fin n → C) × C ≃ (Fin (n + 1) → C) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (n + 1) => C))

@[simp] private theorem snocWordEquiv_apply {C : Type*} (n : ℕ)
    (w : Fin n → C) (c : C) :
    snocWordEquiv n (w, c) = Fin.snoc w c := by
  rfl

private def tripleWordEquiv {C : Type*} (n : ℕ) :
    C × ((Fin n → C) × C) ≃ (Fin (n + 2) → C) :=
  (Equiv.prodCongr (Equiv.refl C) (snocWordEquiv n)).trans
    (Fin.consEquiv (fun _ : Fin (n + 2) => C))

@[simp] private theorem tripleWordEquiv_apply {C : Type*} (n : ℕ)
    (a : C) (w : Fin n → C) (d : C) :
    tripleWordEquiv n (a, w, d) = Fin.cons a (Fin.snoc w d) := by
  rfl

private theorem blockEntropy_zero {C : Type*} [Fintype C]
    (μ : BlockFamily C) :
    μ.blockEntropy 0 = 0 := by
  classical
  have hmass : μ.law 0 (default : Fin 0 → C) = 1 := by
    simpa using μ.normalized 0
  simp [BlockFamily.blockEntropy, finiteLawEntropy, hmass]

private theorem blockEntropy_nonneg {C : Type*} [Fintype C]
    (μ : BlockFamily C) (n : ℕ) :
    0 ≤ μ.blockEntropy n :=
  finiteLawEntropy_nonneg (μ.law n) (μ.nonneg n) (μ.normalized n)

/-- The increments of block entropy form a nonincreasing sequence. -/
theorem blockEntropy_increment_antitone {C : Type*} [Fintype C]
    (μ : BlockFamily C) (n : ℕ) :
    μ.blockEntropy (n + 2) - μ.blockEntropy (n + 1) ≤
      μ.blockEntropy (n + 1) - μ.blockEntropy n := by
  classical
  let p : C × ((Fin n → C) × C) → ℝ :=
    fun x => μ.law (n + 2) (tripleWordEquiv n x)
  have hp0 : ∀ x, 0 ≤ p x := fun x => μ.nonneg (n + 2) (tripleWordEquiv n x)
  have hp1 : ∑ x, p x = 1 := by
    calc
      (∑ x, p x) = ∑ w, μ.law (n + 2) w := by
        simpa [p] using Equiv.sum_comp (tripleWordEquiv n) (μ.law (n + 2))
      _ = 1 := μ.normalized (n + 2)
  have hpab (ab : C × (Fin n → C)) :
      (∑ d : C, p (ab.1, ab.2, d)) =
        μ.law (n + 1) (Fin.cons ab.1 ab.2) := by
    simp only [p, tripleWordEquiv_apply]
    simp_rw [Fin.cons_snoc_eq_snoc_cons]
    simpa [Nat.add_assoc] using
      μ.prefix_consistent (n + 1) (Fin.cons ab.1 ab.2)
  have hpbd (bd : (Fin n → C) × C) :
      (∑ a : C, p (a, bd.1, bd.2)) =
        μ.law (n + 1) (Fin.snoc bd.1 bd.2) := by
    simp only [p, tripleWordEquiv_apply]
    simpa [Nat.add_assoc] using
      μ.shift_invariant (n + 1) (Fin.snoc bd.1 bd.2)
  have hpb (w : Fin n → C) :
      (∑ a : C, ∑ d : C, p (a, w, d)) = μ.law n w := by
    calc
      (∑ a : C, ∑ d : C, p (a, w, d)) =
          ∑ a : C, μ.law (n + 1) (Fin.cons a w) := by
        apply Finset.sum_congr rfl
        intro a _
        exact hpab (a, w)
      _ = μ.law n w := μ.shift_invariant n w
  have hjoint : finiteLawEntropy p = μ.blockEntropy (n + 2) := by
    simpa [p, BlockFamily.blockEntropy] using
      finiteLawEntropy_comp_equiv (tripleWordEquiv n) (μ.law (n + 2))
  have hpab_fun :
      (fun ab : C × (Fin n → C) => ∑ d : C, p (ab.1, ab.2, d)) =
        fun ab => μ.law (n + 1) (Fin.cons ab.1 ab.2) :=
    funext hpab
  have hpbd_fun :
      (fun bd : (Fin n → C) × C => ∑ a : C, p (a, bd.1, bd.2)) =
        fun bd => μ.law (n + 1) (Fin.snoc bd.1 bd.2) :=
    funext hpbd
  have hpb_fun :
      (fun w : Fin n → C => ∑ a : C, ∑ d : C, p (a, w, d)) = μ.law n :=
    funext hpb
  have habEntropy :
      finiteLawEntropy (fun ab : C × (Fin n → C) =>
        ∑ d : C, p (ab.1, ab.2, d)) = μ.blockEntropy (n + 1) := by
    rw [hpab_fun]
    change finiteLawEntropy (fun ab : C × (Fin n → C) =>
      μ.law (n + 1) (Fin.cons ab.1 ab.2)) = finiteLawEntropy (μ.law (n + 1))
    have hcons :
        (fun ab : C × (Fin n → C) =>
          μ.law (n + 1) ((Fin.consEquiv (fun _ : Fin (n + 1) => C)) ab)) =
        (fun ab : C × (Fin n → C) =>
          μ.law (n + 1) (Fin.cons ab.1 ab.2)) := by
      funext ab
      rcases ab with ⟨a, w⟩
      rfl
    rw [← hcons]
    exact finiteLawEntropy_comp_equiv
      (Fin.consEquiv (fun _ : Fin (n + 1) => C)) (μ.law (n + 1))
  have hbdEntropy :
      finiteLawEntropy (fun bd : (Fin n → C) × C =>
        ∑ a : C, p (a, bd.1, bd.2)) = μ.blockEntropy (n + 1) := by
    rw [hpbd_fun]
    change finiteLawEntropy (fun bd : (Fin n → C) × C =>
      μ.law (n + 1) (Fin.snoc bd.1 bd.2)) = finiteLawEntropy (μ.law (n + 1))
    have hsnoc :
        (fun bd : (Fin n → C) × C =>
          μ.law (n + 1) (snocWordEquiv n bd)) =
        (fun bd : (Fin n → C) × C =>
          μ.law (n + 1) (Fin.snoc bd.1 bd.2)) := by
      funext bd
      rcases bd with ⟨w, c⟩
      rfl
    rw [← hsnoc]
    exact finiteLawEntropy_comp_equiv (snocWordEquiv n) (μ.law (n + 1))
  have hbEntropy :
      finiteLawEntropy (fun w : Fin n → C =>
        ∑ a : C, ∑ d : C, p (a, w, d)) = μ.blockEntropy n := by
    rw [hpb_fun]
    rfl
  have hssa := finiteLawEntropy_strong_subadditive p hp0 hp1
  rw [hjoint, hbEntropy, habEntropy, hbdEntropy] at hssa
  linarith

private theorem blockEntropy_subadditive {C : Type*} [Fintype C]
    (μ : BlockFamily C) (m n : ℕ) :
    μ.blockEntropy (m + n) ≤ μ.blockEntropy m + μ.blockEntropy n := by
  let H : ℕ → ℝ := μ.blockEntropy
  let d : ℕ → ℝ := fun k => H (k + 1) - H k
  have hdanti : Antitone d := by
    apply antitone_nat_of_succ_le
    intro k
    simpa [d, H] using blockEntropy_increment_antitone μ k
  induction n with
  | zero =>
      simp [blockEntropy_zero μ]
  | succ n ih =>
      have hinc : d (m + n) ≤ d n := hdanti (Nat.le_add_left n m)
      calc
        H (m + (n + 1)) = H (m + n) + d (m + n) := by
          dsimp [d]
          rw [Nat.add_assoc]
          ring
        _ ≤ (H m + H n) + d n := add_le_add ih hinc
        _ = H m + H (n + 1) := by
          dsimp [d]
          ring

/-- The entropy rate is no larger than any one-step block-entropy increment. -/
theorem entropyRate_le_increment {C : Type*} [Fintype C]
    (μ : BlockFamily C) (n : ℕ) :
    μ.entropyRate ≤ μ.blockEntropy (n + 1) - μ.blockEntropy n := by
  let H : ℕ → ℝ := μ.blockEntropy
  let d : ℕ → ℝ := fun k => H (k + 1) - H k
  have hH0 : ∀ k, 0 ≤ H k := fun k => blockEntropy_nonneg μ k
  have hHsub : ∀ m k, H (m + k) ≤ H m + H k :=
    fun m k => blockEntropy_subadditive μ m k
  have ht :
      Tendsto (fun k : ℕ => H (k + 1) / ((k + 1 : ℕ) : ℝ)) atTop
        (𝓝 μ.entropyRate) := by
    simpa [H, BlockFamily.entropyRate] using
      tendsto_div_of_subadditive H hH0 hHsub
  have hdanti : Antitone d := by
    apply antitone_nat_of_succ_le
    intro k
    simpa [d, H] using blockEntropy_increment_antitone μ k
  have hlinear : ∀ k : ℕ, H (n + k) ≤ H n + (k : ℝ) * d n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          H (n + (k + 1)) = H (n + k) + d (n + k) := by
            dsimp [d]
            rw [Nat.add_assoc]
            ring
          _ ≤ (H n + (k : ℝ) * d n) + d n :=
            add_le_add ih (hdanti (Nat.le_add_right n k))
          _ = H n + ((k + 1 : ℕ) : ℝ) * d n := by
            simp only [Nat.cast_add, Nat.cast_one]
            ring
  have htShift :
      Tendsto (fun k : ℕ => H (n + k + 1) / ((n + k + 1 : ℕ) : ℝ)) atTop
        (𝓝 μ.entropyRate) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (tendsto_add_atTop_iff_nat
        (f := fun k : ℕ => H (k + 1) / ((k + 1 : ℕ) : ℝ)) n).2 ht
  have hinv :
      Tendsto (fun k : ℕ => (1 : ℝ) / ((n + k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (tendsto_add_atTop_iff_nat
        (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) (n + 1)).2
          tendsto_one_div_atTop_nhds_zero_nat
  have hcorr :
      Tendsto
        (fun k : ℕ =>
          (H n - (n : ℝ) * d n) * ((1 : ℝ) / ((n + k + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hinv
  have hupperPrime :
      Tendsto
        (fun k : ℕ =>
          d n + (H n - (n : ℝ) * d n) *
            ((1 : ℝ) / ((n + k + 1 : ℕ) : ℝ)))
        atTop (𝓝 (d n)) := by
    simpa using tendsto_const_nhds.add hcorr
  have hupper :
      Tendsto
        (fun k : ℕ =>
          (H n + ((k + 1 : ℕ) : ℝ) * d n) / ((n + k + 1 : ℕ) : ℝ))
        atTop (𝓝 (d n)) := by
    apply hupperPrime.congr'
    exact Filter.Eventually.of_forall fun k => by
      have hden : ((n + k + 1 : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.add_one_ne_zero (n + k))
      simp only [Nat.cast_add, Nat.cast_one] at hden ⊢
      field_simp [hden]
      ring
  have hcompare (k : ℕ) :
      H (n + k + 1) / ((n + k + 1 : ℕ) : ℝ) ≤
        (H n + ((k + 1 : ℕ) : ℝ) * d n) / ((n + k + 1 : ℕ) : ℝ) := by
    have hden : 0 < ((n + k + 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.add_one_pos (n + k))
    apply (div_le_div_iff_of_pos_right hden).2
    simpa [Nat.add_assoc] using hlinear (k + 1)
  have hrate : μ.entropyRate ≤ d n :=
    le_of_tendsto_of_tendsto' htShift hupper hcompare
  simpa [d, H] using hrate

/-- The entropy rate of a finite-alphabet block family is nonnegative. -/
theorem entropyRate_nonneg {C : Type*} [Fintype C]
    (μ : BlockFamily C) :
    0 ≤ μ.entropyRate := by
  rw [BlockFamily.entropyRate]
  refine le_ciInf fun k => ?_
  exact div_nonneg (blockEntropy_nonneg μ (k + 1)) (Nat.cast_nonneg (k + 1))

end Kamae1973
end Agafonov
