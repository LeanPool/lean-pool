/-
Copyright (c) 2026 Toru Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toru Tanaka, The-Anh Vu-Le
-/

/-
Modified from Toru Tanaka's MIT-licensed planar-opaque-set-bounds,
commit e8b63244eae652bdfc34d297c5c00a1f73c2118e.
The original copyright and permission notice follows.

MIT License

Copyright (c) 2026 Toru Tanaka

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module


public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import LeanPool.OpaqueSets.External.Tanaka.CroftonEngine

/-!
# Asymmetric Weighted Crossing Lemma and Multi-Interval Crofton Combiner

This module formalizes the Asymmetric Weighted Crossing Lemma (Kawamura–Moriyama–Otachi–Pach
Lemma 7, extended to asymmetric region weights `W_A, W_B` and sharp one-sided directional slope
bounds `D`) together with the additive Crofton combiner used by all three shape bounds
(`UnitSquare`, `UnitDisk`, `EquilateralTriangle`).

## Proof architecture

1. **Order statistics (`sortVal`)**: the `k`-th smallest value of `f : Fin n → ℝ → ℝ` is defined
   by the min-max formula over `(k + 1)`-element subsets of `Fin n`. This makes monotonicity,
   one-sided increment preservation, continuity, and permutation equivalence (`Tuple.sort`)
   completely elementary.
2. **Upward push (`pushUp`)**: pushes sorted curves `h_0 ≤ ⋯ ≤ h_{n-1}` upwards to enforce
   minimum spacing `w`, while preserving one-sided slope bounds and covering
   `⋃ k, [h_k, h_k + w)` with pairwise-disjoint half-open bands `[f'_k, f'_k + w)`.
3. **One-sided tent integral (`lintegral_tent_ge`)**: any continuous `φ` on `[α_L, α_R]` with
   `φ(α_L) ≤ -w`, `w ≤ φ(α_R)`, and one-sided upper slope bound `φ(α₂) - φ(α₁) ≤ D (α₂ - α₁)`
   satisfies `∫⁻ [α_L, α_R] ofReal (w - |φ|) ≥ ofReal (w² / D)`.
4. **Asymmetric Weighted Crossing Lemma (`asymmetric_weighted_crossing`)**: subdivides each
   segment into `⌊w'_s / w⌋₊` bands of width `w` whose excess cancels identically against
   `volume (U ∪ V) + volume (U ∩ V) = volume U + volume V`, then passes `w → 0⁺`.
5. **Crofton combiner (`matching_interval_waste`, `crofton_disjoint_intervals_waste`)**: adds
   pairwise crossing savings inside disjoint-sublist matchings across pairwise-disjoint angle
   intervals simultaneously with the Exterior Waste Lemma.
-/

open MeasureTheory Set Function
open scoped ENNReal


@[expose] public section

namespace PlanarOpaqueSets

/-! ## Derivative of `proj α p` -/

lemma hasDerivAt_proj (p : E2) (α : ℝ) :
    HasDerivAt (fun θ => proj θ p) (proj (α + Real.pi / 2) p) α := by
  have h1 : HasDerivAt (fun θ => p 0 * Real.cos θ) (p 0 * (-Real.sin α)) α :=
    (Real.hasDerivAt_cos α).const_mul (p 0)
  have h2 : HasDerivAt (fun θ => p 1 * Real.sin θ) (p 1 * Real.cos α) α :=
    (Real.hasDerivAt_sin α).const_mul (p 1)
  have h := h1.add h2
  have hfn : (fun θ => proj θ p) = fun θ => p 0 * Real.cos θ + p 1 * Real.sin θ := rfl
  rw [hfn]
  have hd : proj (α + Real.pi / 2) p = p 0 * -Real.sin α + p 1 * Real.cos α := by
    simp only [proj, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  rw [hd]
  exact h

lemma proj_sub_eq_integral (p : E2) (α₁ α₂ : ℝ) :
    proj α₂ p - proj α₁ p = ∫ β in α₁..α₂, proj (β + Real.pi / 2) p := by
  have hderiv : ∀ β ∈ Set.uIcc α₁ α₂,
      HasDerivAt (fun θ => proj θ p) (proj (β + Real.pi / 2) p) β :=
    fun β _ => hasDerivAt_proj p β
  have hint : IntervalIntegrable (fun β => proj (β + Real.pi / 2) p) MeasureTheory.volume α₁ α₂ :=
    by
    have hcont : Continuous (fun β => proj (β + Real.pi / 2) p) := by
      unfold proj; fun_prop
    exact hcont.intervalIntegrable α₁ α₂
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

lemma proj_deriv_le_dist (p q : E2) (β : ℝ) :
    proj (β + Real.pi / 2) p - proj (β + Real.pi / 2) q ≤ dist p q := by
  rw [← proj_sub]
  have hnorm := abs_proj_le_norm (β + Real.pi / 2) (p - q)
  exact (le_abs_self _).trans (by simpa [dist_eq_norm] using hnorm)

/-! ## Order statistics via min-max over `powersetCard` -/

/-- The `k`-th order statistic (0-indexed) of `f : Fin n → ℝ → ℝ` at `α`. -/
noncomputable def sortVal {n : ℕ} (f : Fin n → ℝ → ℝ) (k : Fin n) (α : ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin n)).powersetCard (k.val + 1)).attach.inf'
    (Finset.attach_nonempty_iff.mpr
      (Finset.powersetCard_nonempty.mpr (by simp [Nat.succ_le_of_lt k.isLt])))
    (fun S => S.val.sup' (Finset.card_pos.mp (by
      have hcard := (Finset.mem_powersetCard.mp S.property).2
      omega))
      (fun i => f i α))

lemma sortVal_mono {n : ℕ} (f : Fin n → ℝ → ℝ) {k₁ k₂ : Fin n} (hk : k₁ ≤ k₂) (α : ℝ) :
    sortVal f k₁ α ≤ sortVal f k₂ α := by
  unfold sortVal
  refine Finset.le_inf' _ _ fun S₂ hS₂ => ?_
  have hcard₂ : S₂.val.card = k₂.val + 1 := (Finset.mem_powersetCard.mp S₂.property).2
  have hle : k₁.val + 1 ≤ S₂.val.card := by
    rw [hcard₂]; exact Nat.succ_le_succ hk
  obtain ⟨S₁, hS₁sub, hS₁card⟩ := Finset.exists_subset_card_eq hle
  have hS₁mem : S₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard (k₁.val + 1) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₁card⟩
  refine (Finset.inf'_le (f := fun S : {x // x ∈ (Finset.univ : Finset (Fin n)).powersetCard
    (k₁.val + 1)} =>
    S.val.sup' (Finset.card_pos.mp (by have := (Finset.mem_powersetCard.mp S.property).2; omega))
        (fun i =>
      f i α))
    (Finset.mem_attach _ ⟨S₁, hS₁mem⟩)).trans ?_
  exact Finset.sup'_le _ _ fun i hi => Finset.le_sup' (fun j => f j α) (hS₁sub hi)

lemma sortVal_le_add_of_le_add {n : ℕ} (f : Fin n → ℝ → ℝ) (k : Fin n) {α₁ α₂ C : ℝ}
    (h : ∀ i : Fin n, f i α₂ ≤ f i α₁ + C) :
    sortVal f k α₂ ≤ sortVal f k α₁ + C := by
  unfold sortVal
  have hle : ∀ S : {x // x ∈ (Finset.univ : Finset (Fin n)).powersetCard (k.val + 1)},
      ((Finset.univ : Finset (Fin n)).powersetCard (k.val + 1)).attach.inf'
        (Finset.attach_nonempty_iff.mpr
          (Finset.powersetCard_nonempty.mpr (by simp [Nat.succ_le_of_lt k.isLt])))
        (fun T => T.val.sup' (Finset.card_pos.mp (by
          have := (Finset.mem_powersetCard.mp T.property).2
          omega)) (fun i => f i α₂)) ≤
      S.val.sup' (Finset.card_pos.mp (by have := (Finset.mem_powersetCard.mp S.property).2; omega))
        (fun i => f i α₁) + C := fun S => by
    refine (Finset.inf'_le (f := fun T : {x // x ∈ (Finset.univ : Finset (Fin n)).powersetCard
      (k.val + 1)} =>
      T.val.sup' (Finset.card_pos.mp (by have := (Finset.mem_powersetCard.mp T.property).2; omega))
        (fun i => f i α₂)) (Finset.mem_attach _ S)).trans ?_
    refine Finset.sup'_le _ _ fun i hi => (h i).trans ?_
    gcongr
    exact Finset.le_sup' (fun j => f j α₁) hi
  have hsub : ((Finset.univ : Finset (Fin n)).powersetCard (k.val + 1)).attach.inf'
      (Finset.attach_nonempty_iff.mpr
        (Finset.powersetCard_nonempty.mpr (by simp [Nat.succ_le_of_lt k.isLt])))
      (fun T => T.val.sup' (Finset.card_pos.mp (by have :=
          (Finset.mem_powersetCard.mp T.property).2; omega))
        (fun i => f i α₂)) - C ≤
      ((Finset.univ : Finset (Fin n)).powersetCard (k.val + 1)).attach.inf'
      (Finset.attach_nonempty_iff.mpr
        (Finset.powersetCard_nonempty.mpr (by simp [Nat.succ_le_of_lt k.isLt])))
      (fun T => T.val.sup' (Finset.card_pos.mp (by have :=
          (Finset.mem_powersetCard.mp T.property).2; omega))
        (fun i => f i α₁)) :=
    Finset.le_inf' _ _ fun S _ => sub_le_iff_le_add.mpr (hle S)
  linarith

lemma add_le_sortVal_of_add_le {n : ℕ} (f : Fin n → ℝ → ℝ) (k : Fin n) {α₁ α₂ C : ℝ}
    (h : ∀ i : Fin n, f i α₁ + C ≤ f i α₂) :
    sortVal f k α₁ + C ≤ sortVal f k α₂ := by
  have h' : ∀ i : Fin n, f i α₁ ≤ f i α₂ + (-C) := fun i => by linarith [h i]
  linarith [sortVal_le_add_of_le_add f k h']

lemma sortVal_lipschitz {n : ℕ} (f : Fin n → ℝ → ℝ) (k : Fin n) {L : ℝ}
    (hL : ∀ i : Fin n, ∀ α₁ α₂ : ℝ, |f i α₁ - f i α₂| ≤ L * |α₁ - α₂|)
    (α₁ α₂ : ℝ) :
    |sortVal f k α₁ - sortVal f k α₂| ≤ L * |α₁ - α₂| := by
  rw [abs_le]
  constructor
  · have h : ∀ i : Fin n, f i α₂ ≤ f i α₁ + L * |α₁ - α₂| := fun i => by
      have hi := abs_le.mp (hL i α₁ α₂); linarith
    linarith [sortVal_le_add_of_le_add f k h]
  · have h : ∀ i : Fin n, f i α₁ ≤ f i α₂ + L * |α₁ - α₂| := fun i => by
      have hi := abs_le.mp (hL i α₁ α₂); linarith
    linarith [sortVal_le_add_of_le_add f k h]

lemma sortVal_continuous {n : ℕ} (f : Fin n → ℝ → ℝ) (k : Fin n) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ i : Fin n, ∀ α₁ α₂ : ℝ, |f i α₁ - f i α₂| ≤ L * |α₁ - α₂|) :
    Continuous (sortVal f k) := by
  refine Metric.continuous_iff.mpr fun α ε hε => ?_
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun β hβ => ?_⟩
  rw [Real.dist_eq] at hβ ⊢
  calc
    |sortVal f k β - sortVal f k α| ≤ L * |β - α| := sortVal_lipschitz f k hL β α
    _ ≤ L * (ε / (L + 1)) := by gcongr
    _ < (L + 1) * (ε / (L + 1)) := by
      have hpos : 0 < ε / (L + 1) := div_pos hε (by linarith)
      nlinarith
    _ = ε := mul_div_cancel₀ ε (by linarith)

lemma sortVal_eq_tupleSort {n : ℕ} (f : Fin n → ℝ → ℝ) (α : ℝ) (k : Fin n) :
    sortVal f k α = f (Tuple.sort (fun i => f i α) k) α := by
  set σ := Tuple.sort (fun i => f i α)
  have hmono : Monotone (fun j => f (σ j) α) := Tuple.monotone_sort (fun i => f i α)
  apply le_antisymm
  · let S : Finset (Fin n) := (Finset.Iic k).image σ
    have hScard : S.card = k.val + 1 := by
      rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iic]
    have hSmem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k.val + 1) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
    unfold sortVal
    refine (Finset.inf'_le (f := fun T : {x // x ∈ (Finset.univ : Finset (Fin n)).powersetCard
      (k.val + 1)} =>
      T.val.sup' (Finset.card_pos.mp (by have := (Finset.mem_powersetCard.mp T.property).2; omega))
        (fun i => f i α)) (Finset.mem_attach _ ⟨S, hSmem⟩)).trans ?_
    refine Finset.sup'_le _ _ fun i hi => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact hmono (Finset.mem_Iic.mp hj)
  · unfold sortVal
    refine Finset.le_inf' _ _ fun S _ => ?_
    have hScard : S.val.card = k.val + 1 := (Finset.mem_powersetCard.mp S.property).2
    let T : Finset (Fin n) := S.val.image σ.symm
    have hTcard : T.card = k.val + 1 := by
      rw [Finset.card_image_of_injective _ σ.symm.injective, hScard]
    have hnot_sub : ¬ T ⊆ Finset.Iio k := by
      intro hsub
      have := Finset.card_le_card hsub
      rw [hTcard, Fin.card_Iio] at this
      omega
    obtain ⟨j, hjT, hjnot⟩ := Finset.not_subset.mp hnot_sub
    have hkj : k ≤ j := not_lt.mp (by simpa [Finset.mem_Iio] using hjnot)
    obtain ⟨i, hiS, hij⟩ := Finset.mem_image.mp hjT
    have hσj : σ j = i := by rw [← hij, Equiv.apply_symm_apply]
    calc
      f (σ k) α ≤ f (σ j) α := hmono hkj
      _ = f i α := by rw [hσj]
      _ ≤ S.val.sup' _ (fun m => f m α) := Finset.le_sup' (fun m => f m α) hiS

lemma sortVal_le_of_all_le {n : ℕ} (f : Fin n → ℝ → ℝ) (k : Fin n) (α M : ℝ)
    (h : ∀ i : Fin n, f i α ≤ M) :
    sortVal f k α ≤ M := by
  rw [sortVal_eq_tupleSort]
  exact h _

lemma le_sortVal_of_all_le {n : ℕ} (f : Fin n → ℝ → ℝ) (k : Fin n) (α m : ℝ)
    (h : ∀ i : Fin n, m ≤ f i α) :
    m ≤ sortVal f k α := by
  rw [sortVal_eq_tupleSort]
  exact h _

/-! ## Upward push (`pushUp`) -/

/-- Recursive auxiliary definition for pushing `h : Fin n → ℝ → ℝ` upwards with minimum spacing
`w`. -/
noncomputable def pushUpAux {n : ℕ} (h : Fin n → ℝ → ℝ) (w : ℝ) (α : ℝ) : (k : ℕ) → k < n → ℝ
  | 0, hk => h ⟨0, hk⟩ α
  | k + 1, hk => max (h ⟨k + 1, hk⟩ α) (pushUpAux h w α k (Nat.lt_of_succ_lt hk) + w)

/-- Upward-pushed curve `k` with spacing `w`. -/
noncomputable def pushUp {n : ℕ} (h : Fin n → ℝ → ℝ) (w : ℝ) (k : Fin n) (α : ℝ) : ℝ :=
  pushUpAux h w α k.val k.isLt

lemma le_pushUp {n : ℕ} (h : Fin n → ℝ → ℝ) (w : ℝ) (k : Fin n) (α : ℝ) :
    h k α ≤ pushUp h w k α := by
  rcases k with ⟨k, hk⟩
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_left _ _

lemma pushUp_step {n : ℕ} (h : Fin n → ℝ → ℝ) (w : ℝ) (α : ℝ) {k : ℕ} (hk : k + 1 < n) :
    pushUp h w ⟨k, Nat.lt_of_succ_lt hk⟩ α + w ≤ pushUp h w ⟨k + 1, hk⟩ α :=
  le_max_right _ _

lemma pushUp_add_le_of_lt {n : ℕ} (h : Fin n → ℝ → ℝ) {w : ℝ} (hw : 0 ≤ w) (α : ℝ)
    {j k : Fin n} (hjk : j < k) :
    pushUp h w j α + w ≤ pushUp h w k α := by
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  change j < k at hjk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
    · have h1 := ih (Nat.lt_of_succ_lt hk) hlt
      have h2 := pushUp_step h w α hk
      linarith
    · exact pushUp_step h w α hk

lemma pushUp_pairwiseDisjoint_Ico {n : ℕ} (h : Fin n → ℝ → ℝ) {w : ℝ} (hw : 0 ≤ w) (α : ℝ) :
    Pairwise (Disjoint on fun k : Fin n => Set.Ico (pushUp h w k α) (pushUp h w k α + w)) := by
  intro j k hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hxj hxk
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [pushUp_add_le_of_lt h hw α hlt, hxj.2, hxk.1]
  · linarith [pushUp_add_le_of_lt h hw α hgt, hxk.2, hxj.1]

lemma pushUp_le_add_idx {n : ℕ} (h : Fin n → ℝ → ℝ) {w : ℝ} (hw : 0 ≤ w) (α : ℝ)
    (hmono : ∀ j k : Fin n, j ≤ k → h j α ≤ h k α) (k : Fin n) :
    pushUp h w k α ≤ h k α + (k.val : ℝ) * w := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => simp [pushUp, pushUpAux]
  | succ k ih =>
    change max (h ⟨k + 1, hk⟩ α) (pushUp h w ⟨k, Nat.lt_of_succ_lt hk⟩ α + w) ≤
      h ⟨k + 1, hk⟩ α + ((k + 1 : ℕ) : ℝ) * w
    have hstep : h ⟨k, Nat.lt_of_succ_lt hk⟩ α ≤ h ⟨k + 1, hk⟩ α :=
      hmono ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ (Nat.le_succ k)
    have hih := ih (Nat.lt_of_succ_lt hk)
    refine max_le ?_ ?_
    · have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * w := by positivity
      linarith
    · push_cast
      linarith

lemma pushUp_le_add_of_le_add {n : ℕ} (h : Fin n → ℝ → ℝ) (w : ℝ) (k : Fin n) {α₁ α₂ C : ℝ}
    (hle : ∀ i : Fin n, h i α₂ ≤ h i α₁ + C) :
    pushUp h w k α₂ ≤ pushUp h w k α₁ + C := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => exact hle ⟨0, hk⟩
  | succ k ih =>
    change max (h ⟨k + 1, hk⟩ α₂) (pushUp h w ⟨k, Nat.lt_of_succ_lt hk⟩ α₂ + w) ≤
      max (h ⟨k + 1, hk⟩ α₁) (pushUp h w ⟨k, Nat.lt_of_succ_lt hk⟩ α₁ + w) + C
    have h1 := hle ⟨k + 1, hk⟩
    have h2 := ih (Nat.lt_of_succ_lt hk)
    have hmax1 := le_max_left (h ⟨k + 1, hk⟩ α₁) (pushUp h w ⟨k, Nat.lt_of_succ_lt hk⟩ α₁ + w)
    have hmax2 := le_max_right (h ⟨k + 1, hk⟩ α₁) (pushUp h w ⟨k, Nat.lt_of_succ_lt hk⟩ α₁ + w)
    exact max_le (by linarith) (by linarith)

lemma add_le_pushUp_of_add_le {n : ℕ} (h : Fin n → ℝ → ℝ) (w : ℝ) (k : Fin n) {α₁ α₂ C : ℝ}
    (hle : ∀ i : Fin n, h i α₁ + C ≤ h i α₂) :
    pushUp h w k α₁ + C ≤ pushUp h w k α₂ := by
  have h' : ∀ i : Fin n, h i α₁ ≤ h i α₂ + (-C) := fun i => by linarith [hle i]
  linarith [pushUp_le_add_of_le_add h w k h']

lemma pushUp_continuous {n : ℕ} (h : Fin n → ℝ → ℝ) (w : ℝ)
    (hcont : ∀ i : Fin n, Continuous (h i)) (k : Fin n) :
    Continuous (pushUp h w k) := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => exact hcont ⟨0, hk⟩
  | succ k ih =>
    change Continuous (fun α => max (h ⟨k + 1, hk⟩ α) (pushUp h w ⟨k, Nat.lt_of_succ_lt hk⟩ α + w))
    exact (hcont ⟨k + 1, hk⟩).max ((ih (Nat.lt_of_succ_lt hk)).add continuous_const)

lemma pushUp_cover_aux {n : ℕ} (h : Fin n → ℝ → ℝ) {w : ℝ} (α : ℝ)
    (hmono : ∀ j k : Fin n, j ≤ k → h j α ≤ h k α) :
    ∀ k : Fin n, ∀ x : ℝ, h k α ≤ x → x < pushUp h w k α + w →
      ∃ j : Fin n, j ≤ k ∧ x ∈ Set.Ico (pushUp h w j α) (pushUp h w j α + w) := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    intro x hlo hhi
    exact ⟨⟨0, hk⟩, le_rfl, hlo, hhi⟩
  | succ k ih =>
    intro x hlo hhi
    by_cases hx : pushUp h w ⟨k + 1, hk⟩ α ≤ x
    · exact ⟨⟨k + 1, hk⟩, le_rfl, hx, hhi⟩
    · push Not at hx
      have hlt_prev : x < pushUp h w ⟨k, Nat.lt_of_succ_lt hk⟩ α + w := by
        change x < max (h ⟨k + 1, hk⟩ α) (pushUp h w ⟨k, Nat.lt_of_succ_lt hk⟩ α + w) at hx
        rcases max_choice (h ⟨k + 1, hk⟩ α) (pushUp h w ⟨k, Nat.lt_of_succ_lt hk⟩ α + w) with hm |
          hm
        · rw [hm] at hx; linarith
        · rw [hm] at hx; exact hx
      have hlo_prev : h ⟨k, Nat.lt_of_succ_lt hk⟩ α ≤ x :=
        (hmono ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ (Nat.le_succ k)).trans hlo
      obtain ⟨j, hjk, hjmem⟩ := ih (Nat.lt_of_succ_lt hk) x hlo_prev hlt_prev
      exact ⟨j, le_trans hjk (Nat.le_succ k), hjmem⟩

lemma pushUp_cover {n : ℕ} (h : Fin n → ℝ → ℝ) (w : ℝ) (α : ℝ)
    (hmono : ∀ j k : Fin n, j ≤ k → h j α ≤ h k α) (k : Fin n) :
    Set.Ico (h k α) (h k α + w) ⊆
      ⋃ j : Fin n, Set.Ico (pushUp h w j α) (pushUp h w j α + w) := by
  intro x hx
  have hhi : x < pushUp h w k α + w := by linarith [hx.2, le_pushUp h w k α]
  obtain ⟨j, _, hjmem⟩ := pushUp_cover_aux h α hmono k x hx.1 hhi
  exact Set.mem_iUnion.mpr ⟨j, hjmem⟩

/-! ## One-sided tent integral -/

/-- If `φ` is continuous on `[α_L, α_R]`, crosses from `≤ -w` to `≥ w`, and satisfies the
one-sided upper slope bound `φ α₂ - φ α₁ ≤ D * (α₂ - α₁)`, then
`∫⁻ α ∈ [α_L, α_R], ENNReal.ofReal (w - |φ α|) ≥ ENNReal.ofReal (w^2 / D)`. -/
lemma lintegral_tent_ge {α_L α_R w D : ℝ} (hα : α_L ≤ α_R) (hw : 0 < w) (hD : 0 < D)
    {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Icc α_L α_R))
    (hslope : ∀ α₁ ∈ Set.Icc α_L α_R, ∀ α₂ ∈ Set.Icc α_L α_R, α₁ ≤ α₂ →
      φ α₂ - φ α₁ ≤ D * (α₂ - α₁))
    (hL : φ α_L ≤ -w) (hR : w ≤ φ α_R) :
    ENNReal.ofReal (w ^ 2 / D) ≤
      ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (w - |φ α|) := by
  -- Earliest point α_pos ∈ [α_L, α_R] with φ(α) ≥ 0
  let S_pos : Set ℝ := {α ∈ Set.Icc α_L α_R | 0 ≤ φ α}
  have hSpos_ne : S_pos.Nonempty := ⟨α_R, ⟨hα, le_rfl⟩, by linarith⟩
  have hSpos_closed : IsClosed S_pos :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSpos_compact : IsCompact S_pos :=
    isCompact_Icc.of_isClosed_subset hSpos_closed (fun _ hx => hx.1)
  obtain ⟨α_pos, hα_pos_mem, hα_pos_min⟩ := hSpos_compact.exists_isMinOn hSpos_ne continuousOn_id
  have hα_pos_Icc : α_pos ∈ Set.Icc α_L α_R := hα_pos_mem.1
  have hα_pos_gt_L : α_L < α_pos := lt_of_le_of_ne hα_pos_Icc.1 (by
    intro heq; rw [← heq] at hα_pos_mem; linarith [hα_pos_mem.2])
  have hφ_pos_zero : φ α_pos = 0 := by
    apply le_antisymm _ hα_pos_mem.2
    by_contra hgt; push Not at hgt
    have hnhds := Metric.continuousWithinAt_iff.mp (hcont α_pos hα_pos_Icc) (φ α_pos) hgt
    obtain ⟨δ, hδpos, hδ⟩ := hnhds
    let β := max α_L (α_pos - δ / 2)
    have hβ_lt : β < α_pos := max_lt hα_pos_gt_L (by linarith)
    have hβ_Icc : β ∈ Set.Icc α_L α_R := ⟨le_max_left _ _, hβ_lt.le.trans hα_pos_Icc.2⟩
    have hβ_dist : dist β α_pos < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : α_pos - δ / 2 ≤ β := le_max_right _ _
      linarith
    have hφβ_dist := hδ hβ_Icc hβ_dist
    rw [Real.dist_eq] at hφβ_dist
    have hφβ_pos : 0 ≤ φ β := by linarith [(abs_lt.mp hφβ_dist).1]
    have hle := hα_pos_min ⟨hβ_Icc, hφβ_pos⟩
    exact not_lt_of_ge hle hβ_lt
  have hφ_le_zero_left : ∀ α ∈ Set.Icc α_L α_pos, φ α ≤ 0 := fun α hαI => by
    rcases hαI.2.eq_or_lt with rfl | hlt
    · exact hφ_pos_zero.le
    · by_contra hpos; push Not at hpos
      have hmem : α ∈ S_pos := ⟨⟨hαI.1, hlt.le.trans hα_pos_Icc.2⟩, hpos.le⟩
      exact not_lt_of_ge (hα_pos_min hmem) hlt
  have hL_gap : α_L ≤ α_pos - w / D := by
    have h1 := hslope α_L ⟨le_rfl, hα⟩ α_pos hα_pos_Icc hα_pos_Icc.1
    rw [hφ_pos_zero] at h1
    have h2 : w ≤ D * (α_pos - α_L) := by linarith
    have h3 : w / D ≤ α_pos - α_L := (div_le_iff₀ hD).mpr (by linarith)
    linarith
  -- Latest point α_neg ∈ [α_L, α_R] with φ(α) ≤ 0
  let S_neg : Set ℝ := {α ∈ Set.Icc α_L α_R | φ α ≤ 0}
  have hSneg_ne : S_neg.Nonempty := ⟨α_L, ⟨le_rfl, hα⟩, by linarith⟩
  have hSneg_closed : IsClosed S_neg :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSneg_compact : IsCompact S_neg :=
    isCompact_Icc.of_isClosed_subset hSneg_closed (fun _ hx => hx.1)
  obtain ⟨α_neg, hα_neg_mem, hα_neg_max⟩ := hSneg_compact.exists_isMaxOn hSneg_ne continuousOn_id
  have hα_neg_Icc : α_neg ∈ Set.Icc α_L α_R := hα_neg_mem.1
  have hα_pos_le_neg : α_pos ≤ α_neg := hα_neg_max ⟨hα_pos_Icc, hφ_pos_zero.le⟩
  have hα_neg_lt_R : α_neg < α_R := lt_of_le_of_ne hα_neg_Icc.2 (by
    intro heq; rw [heq] at hα_neg_mem; linarith [hα_neg_mem.2])
  have hφ_neg_zero : φ α_neg = 0 := by
    apply le_antisymm hα_neg_mem.2
    by_contra hlt; push Not at hlt
    have hnhds := Metric.continuousWithinAt_iff.mp (hcont α_neg hα_neg_Icc) (-φ α_neg) (by linarith)
    obtain ⟨δ, hδpos, hδ⟩ := hnhds
    let β := min α_R (α_neg + δ / 2)
    have hβ_gt : α_neg < β := lt_min hα_neg_lt_R (by linarith)
    have hβ_Icc : β ∈ Set.Icc α_L α_R := ⟨hα_neg_Icc.1.trans hβ_gt.le, min_le_left _ _⟩
    have hβ_dist : dist β α_neg < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : β ≤ α_neg + δ / 2 := min_le_right _ _
      linarith
    have hφβ_dist := hδ hβ_Icc hβ_dist
    rw [Real.dist_eq] at hφβ_dist
    have hφβ_neg : φ β ≤ 0 := by linarith [(abs_lt.mp hφβ_dist).2]
    have hge := hα_neg_max ⟨hβ_Icc, hφβ_neg⟩
    exact not_lt_of_ge hge hβ_gt
  have hφ_ge_zero_right : ∀ α ∈ Set.Icc α_neg α_R, 0 ≤ φ α := fun α hαI => by
    rcases hαI.1.eq_or_lt with rfl | hgt
    · exact hφ_neg_zero.ge
    · by_contra hneg; push Not at hneg
      have hmem : α ∈ S_neg := ⟨⟨hα_neg_Icc.1.trans hgt.le, hαI.2⟩, hneg.le⟩
      exact not_lt_of_ge (hα_neg_max hmem) hgt
  have hR_gap : α_neg + w / D ≤ α_R := by
    have h1 := hslope α_neg hα_neg_Icc α_R ⟨hα, le_rfl⟩ hα_neg_Icc.2
    rw [hφ_neg_zero] at h1
    have h2 : w ≤ D * (α_R - α_neg) := by linarith
    have h3 : w / D ≤ α_R - α_neg := (div_le_iff₀ hD).mpr (by linarith)
    linarith
  -- Two disjoint half-tent intervals inside [α_L, α_R]
  let I_L : Set ℝ := Set.Ioo (α_pos - w / D) α_pos
  let I_R : Set ℝ := Set.Ioo α_neg (α_neg + w / D)
  have hIL_sub : I_L ⊆ Set.Icc α_L α_R := fun α h =>
    ⟨by linarith [h.1], h.2.le.trans hα_pos_Icc.2⟩
  have hIR_sub : I_R ⊆ Set.Icc α_L α_R := fun α h =>
    ⟨hα_neg_Icc.1.trans h.1.le, by linarith [h.2]⟩
  have hdisj : Disjoint I_L I_R := by
    rw [Set.disjoint_left]
    intro α h1 h2
    linarith [h1.2, h2.1]
  have hIL_ge : ENNReal.ofReal (w ^ 2 / (2 * D)) ≤
      ∫⁻ α in I_L, ENNReal.ofReal (w - |φ α|) := by
    have hpt : ∀ α ∈ I_L, ENNReal.ofReal (w - D * (α_pos - α)) ≤ ENNReal.ofReal (w - |φ α|) :=
      fun α h => by
        refine ENNReal.ofReal_le_ofReal ?_
        have hIcc_α : α ∈ Set.Icc α_L α_pos := ⟨by linarith [h.1], h.2.le⟩
        have hnp := hφ_le_zero_left α hIcc_α
        have hsl := hslope α (hIL_sub h) α_pos hα_pos_Icc h.2.le
        rw [hφ_pos_zero] at hsl
        rw [abs_of_nonpos hnp]
        linarith
    refine le_trans ?_ (setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall hpt))
    rw [setLIntegral_congr Ioo_ae_eq_Ioc]
    have hcont_L : Continuous (fun α => w - D * (α_pos - α)) := by fun_prop
    have hnn_L : ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Ioc (α_pos - w / D) α_pos)),
        0 ≤ w - D * (α_pos - α) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
      have h1 : α_pos - α ≤ w / D := by linarith [hα.1]
      have h2 : D * (α_pos - α) ≤ w := (le_div_iff₀' hD).mp h1
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont_L.integrableOn_Ioc) hnn_L,
      ← intervalIntegral.integral_of_le (by linarith [div_pos hw hD])]
    have hftc : ∫ α in (α_pos - w / D)..α_pos, (w - D * (α_pos - α)) = w ^ 2 / (2 * D) := by
      have hderiv : ∀ x ∈ Set.uIcc (α_pos - w / D) α_pos,
          HasDerivAt (fun x => w * x + (D / 2) * (α_pos - x) ^ 2) (w - D * (α_pos - x)) x :=
        fun x _ => by
          have hd1 : HasDerivAt (fun x => w * x) (w * 1) x := (hasDerivAt_id x).const_mul w
          have hd2 : HasDerivAt (fun x => α_pos - x) (0 - 1) x :=
            (hasDerivAt_const x α_pos).sub (hasDerivAt_id x)
          have hd3 := (hd2.pow 2).const_mul (D / 2)
          exact (hd1.add hd3).congr_deriv (by norm_num; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_L.intervalIntegrable _ _)]
      field_simp [hD.ne']
      ring
    rw [hftc]
  have hIR_ge : ENNReal.ofReal (w ^ 2 / (2 * D)) ≤
      ∫⁻ α in I_R, ENNReal.ofReal (w - |φ α|) := by
    have hpt : ∀ α ∈ I_R, ENNReal.ofReal (w - D * (α - α_neg)) ≤ ENNReal.ofReal (w - |φ α|) :=
      fun α h => by
        refine ENNReal.ofReal_le_ofReal ?_
        have hIcc_α : α ∈ Set.Icc α_neg α_R := ⟨h.1.le, by linarith [h.2]⟩
        have hnn := hφ_ge_zero_right α hIcc_α
        have hsl := hslope α_neg hα_neg_Icc α (hIR_sub h) h.1.le
        rw [hφ_neg_zero] at hsl
        rw [abs_of_nonneg hnn]
        linarith
    refine le_trans ?_ (setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall hpt))
    rw [setLIntegral_congr Ioo_ae_eq_Ioc]
    have hcont_R : Continuous (fun α => w - D * (α - α_neg)) := by fun_prop
    have hnn_R : ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Ioc α_neg (α_neg + w / D))),
        0 ≤ w - D * (α - α_neg) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
      have h1 : α - α_neg ≤ w / D := by linarith [hα.2]
      have h2 : D * (α - α_neg) ≤ w := (le_div_iff₀' hD).mp h1
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont_R.integrableOn_Ioc) hnn_R,
      ← intervalIntegral.integral_of_le (by linarith [div_pos hw hD])]
    have hftc : ∫ α in α_neg..(α_neg + w / D), (w - D * (α - α_neg)) = w ^ 2 / (2 * D) := by
      have hderiv : ∀ x ∈ Set.uIcc α_neg (α_neg + w / D),
          HasDerivAt (fun x => w * (x - α_neg) - (D / 2) * (x - α_neg) ^ 2)
            (w - D * (x - α_neg)) x := fun x _ => by
          have hd0 : HasDerivAt (fun x => x - α_neg) (1 - 0) x :=
            (hasDerivAt_id x).sub (hasDerivAt_const x α_neg)
          have hd1 := hd0.const_mul w
          have hd2 := (hd0.pow 2).const_mul (D / 2)
          exact (hd1.sub hd2).congr_deriv (by norm_num; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_R.intervalIntegrable _ _)]
      field_simp [hD.ne']
      ring
    rw [hftc]
  have hhalf_nn : 0 ≤ w ^ 2 / (2 * D) := by positivity
  calc
    ENNReal.ofReal (w ^ 2 / D)
        = ENNReal.ofReal (w ^ 2 / (2 * D) + w ^ 2 / (2 * D)) := by congr 1; ring
    _ = ENNReal.ofReal (w ^ 2 / (2 * D)) + ENNReal.ofReal (w ^ 2 / (2 * D)) :=
      ENNReal.ofReal_add hhalf_nn hhalf_nn
    _ ≤ (∫⁻ α in I_L, ENNReal.ofReal (w - |φ α|)) +
          (∫⁻ α in I_R, ENNReal.ofReal (w - |φ α|)) := add_le_add hIL_ge hIR_ge
    _ = ∫⁻ α in I_L ∪ I_R, ENNReal.ofReal (w - |φ α|) :=
      (lintegral_union measurableSet_Ioo hdisj).symm
    _ ≤ ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (w - |φ α|) :=
      lintegral_mono_set (Set.union_subset hIL_sub hIR_sub)

/-! ## Multi-band crossing integral -/

lemma volume_Ico_inter_Ico_eq (a b w : ℝ) :
    MeasureTheory.volume (Set.Ico a (a + w) ∩ Set.Ico b (b + w)) =
      ENNReal.ofReal (w - |a - b|) := by
  rw [Set.Ico_inter_Ico, Real.volume_Ico]
  congr 1
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, min_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left hba, min_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring

/-- Discrete multi-band crossing bound: `n` bands anchored at `p : Fin n → E2` and `m` bands
anchored at `q : Fin m → E2`, pushed upwards to width `w`, overlap by at least
`((n * w) * (m * w)) / D` integrated over `[α_L, α_R]`. -/
lemma crossing_bands_lintegral {n m : ℕ} (p : Fin n → E2) (q : Fin m → E2)
    {α_L α_R w D gap : ℝ} (hα : α_L ≤ α_R) (hw : 0 < w) (hD : 0 < D)
    (hgapL : ∀ i j, proj α_L (p i) + gap ≤ proj α_L (q j))
    (hgapR : ∀ i j, proj α_R (q j) + gap ≤ proj α_R (p i))
    (hD_slope : ∀ β ∈ Set.Icc α_L α_R, ∀ i j,
      proj (β + Real.pi / 2) (p i) - proj (β + Real.pi / 2) (q j) ≤ D)
    (hnw : (n : ℝ) * w ≤ gap) (hmw : (m : ℝ) * w ≤ gap) :
    let f' := pushUp (sortVal fun i α => proj α (p i)) w
    let g' := pushUp (sortVal fun j α => proj α (q j)) w
    let U : ℝ → Set ℝ := fun α => ⋃ k : Fin n, Set.Ico (f' k α) (f' k α + w)
    let V : ℝ → Set ℝ := fun α => ⋃ l : Fin m, Set.Ico (g' l α) (g' l α + w)
    (∀ α, MeasureTheory.volume (U α) = ENNReal.ofReal ((n : ℝ) * w)) ∧
    (∀ α, MeasureTheory.volume (V α) = ENNReal.ofReal ((m : ℝ) * w)) ∧
    ENNReal.ofReal (((n : ℝ) * w) * ((m : ℝ) * w) / D) ≤
      ∫⁻ α in Set.Icc α_L α_R, MeasureTheory.volume (U α ∩ V α) := by
  intro f' g' U V
  have hvolU : ∀ α, MeasureTheory.volume (U α) = ENNReal.ofReal ((n : ℝ) * w) := fun α => by
    rw [measure_iUnion (pushUp_pairwiseDisjoint_Ico _ hw.le α) (fun _ => measurableSet_Ico)]
    simp only [Real.volume_Ico, add_sub_cancel_left, tsum_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  have hvolV : ∀ α, MeasureTheory.volume (V α) = ENNReal.ofReal ((m : ℝ) * w) := fun α => by
    rw [measure_iUnion (pushUp_pairwiseDisjoint_Ico _ hw.le α) (fun _ => measurableSet_Ico)]
    simp only [Real.volume_Ico, add_sub_cancel_left, tsum_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
  refine ⟨hvolU, hvolV, ?_⟩
  by_cases hn0 : n = 0
  · subst hn0; simp
  by_cases hm0 : m = 0
  · subst hm0; simp
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
  -- Lipschitz constants for continuity of sortVal and pushUp
  let Lp : ℝ := (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun i => ‖p i‖)
  have hLp0 : 0 ≤ Lp := le_trans (norm_nonneg (p ⟨0, Nat.pos_of_ne_zero hn0⟩))
    (Finset.le_sup' (fun i => ‖p i‖) (Finset.mem_univ _))
  have hLip_p : ∀ i : Fin n, ∀ α₁ α₂ : ℝ, |proj α₁ (p i) - proj α₂ (p i)| ≤ Lp * |α₁ - α₂| :=
    fun i α₁ α₂ => by
      have h1 := proj_sub_eq_integral (p i) α₂ α₁
      have hbound : ∀ β : ℝ, |proj (β + Real.pi / 2) (p i)| ≤ Lp := fun β =>
        (abs_proj_le_norm _ _).trans (Finset.le_sup' (fun j => ‖p j‖) (Finset.mem_univ i))
      rw [h1]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := α₂) (b := α₁) (f := fun β => proj (β + Real.pi / 2) (p i)) (C := Lp)
        (fun β _ => by simpa [Real.norm_eq_abs] using hbound β)
      simpa [Real.norm_eq_abs, abs_sub_comm] using hle
  let Lq : ℝ := (Finset.univ : Finset (Fin m)).sup' Finset.univ_nonempty (fun j => ‖q j‖)
  have hLq0 : 0 ≤ Lq := le_trans (norm_nonneg (q ⟨0, Nat.pos_of_ne_zero hm0⟩))
    (Finset.le_sup' (fun j => ‖q j‖) (Finset.mem_univ _))
  have hLip_q : ∀ j : Fin m, ∀ α₁ α₂ : ℝ, |proj α₁ (q j) - proj α₂ (q j)| ≤ Lq * |α₁ - α₂| :=
    fun j α₁ α₂ => by
      have h1 := proj_sub_eq_integral (q j) α₂ α₁
      have hbound : ∀ β : ℝ, |proj (β + Real.pi / 2) (q j)| ≤ Lq := fun β =>
        (abs_proj_le_norm _ _).trans (Finset.le_sup' (fun l => ‖q l‖) (Finset.mem_univ j))
      rw [h1]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := α₂) (b := α₁) (f := fun β => proj (β + Real.pi / 2) (q j)) (C := Lq)
        (fun β _ => by simpa [Real.norm_eq_abs] using hbound β)
      simpa [Real.norm_eq_abs, abs_sub_comm] using hle
  have hcont_f' : ∀ k : Fin n, Continuous (f' k) := fun k =>
    pushUp_continuous _ w (fun i => sortVal_continuous _ i hLp0 hLip_p) k
  have hcont_g' : ∀ l : Fin m, Continuous (g' l) := fun l =>
    pushUp_continuous _ w (fun j => sortVal_continuous _ j hLq0 hLip_q) l
  -- Simultaneous upper/lower derivative envelopes M(β) and m_env(β)
  let M_env : ℝ → ℝ := fun β =>
    (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun i => proj (β + Real.pi / 2) (p i))
  let m_env : ℝ → ℝ := fun β =>
    (Finset.univ : Finset (Fin m)).inf' Finset.univ_nonempty (fun j => proj (β + Real.pi / 2) (q j))
  have hM_cont : Continuous M_env := by
    have hsup : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
        Continuous (fun β => s.sup' hs fun i => proj (β + Real.pi / 2) (p i)) := fun s hs => by
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
        simp only [Finset.sup'_singleton]; unfold proj; fun_prop
      | cons a t ha ht ih =>
        have heq : (fun β => (Finset.cons a t ha).sup' (Finset.cons_nonempty ha)
            fun i => proj (β + Real.pi / 2) (p i)) =
            fun β => max (proj (β + Real.pi / 2) (p a))
              (t.sup' ht fun i => proj (β + Real.pi / 2) (p i)) := by
          ext β; exact Finset.sup'_cons ht _
        rw [heq]
        exact (by unfold proj; fun_prop : Continuous fun β => proj (β + Real.pi / 2) (p a)).max ih
    exact hsup Finset.univ Finset.univ_nonempty
  have hm_cont : Continuous m_env := by
    have hinf : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
        Continuous (fun β => s.inf' hs fun j => proj (β + Real.pi / 2) (q j)) := fun s hs => by
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
        simp only [Finset.inf'_singleton]; unfold proj; fun_prop
      | cons a t ha ht ih =>
        have heq : (fun β => (Finset.cons a t ha).inf' (Finset.cons_nonempty ha)
            fun j => proj (β + Real.pi / 2) (q j)) =
            fun β => min (proj (β + Real.pi / 2) (q a))
              (t.inf' ht fun j => proj (β + Real.pi / 2) (q j)) := by
          ext β; exact Finset.inf'_cons ht _
        rw [heq]
        exact (by unfold proj; fun_prop : Continuous fun β => proj (β + Real.pi / 2) (q a)).min ih
    exact hinf Finset.univ Finset.univ_nonempty
  have hMm_le : ∀ β ∈ Set.Icc α_L α_R, M_env β - m_env β ≤ D := fun β hβ => by
    have h1 : M_env β ≤ m_env β + D := by
      refine Finset.sup'_le _ _ fun i _ => ?_
      have h2 : M_env β - D ≤ m_env β := by
        refine Finset.le_inf' _ _ fun j _ => ?_
        have h3 : M_env β ≤ proj (β + Real.pi / 2) (q j) + D :=
          Finset.sup'_le _ _ fun i' _ => by linarith [hD_slope β hβ i' j]
        linarith
      linarith [Finset.le_sup' (fun i' => proj (β + Real.pi / 2) (p i')) (Finset.mem_univ i)]
    linarith
  -- Pairwise overlap lower bound for every (k, l)
  have hpair : ∀ k : Fin n, ∀ l : Fin m, ENNReal.ofReal (w ^ 2 / D) ≤
        ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (w - |f' k α - g' l α|) := fun k l => by
    refine lintegral_tent_ge hα hw hD ((hcont_f' k).sub (hcont_g' l)).continuousOn ?_ ?_ ?_
    · intro α₁ hα₁ α₂ hα₂ h12
      have hC_f : ∀ i : Fin n, proj α₂ (p i) ≤ proj α₁ (p i) + ∫ β in α₁..α₂, M_env β := fun i => by
        rw [← sub_le_iff_le_add', proj_sub_eq_integral]
        refine intervalIntegral.integral_mono_on h12
          ((by unfold proj; fun_prop : Continuous fun β => proj (β + Real.pi / 2)
            (p i)).intervalIntegrable _ _)
          (hM_cont.intervalIntegrable _ _) fun β _ => ?_
        exact Finset.le_sup' (fun i' => proj (β + Real.pi / 2) (p i')) (Finset.mem_univ i)
      have hC_g : ∀ j : Fin m, proj α₁ (q j) + ∫ β in α₁..α₂, m_env β ≤ proj α₂ (q j) := fun j => by
        rw [← le_sub_iff_add_le', proj_sub_eq_integral]
        refine intervalIntegral.integral_mono_on h12 (hm_cont.intervalIntegrable _ _)
          ((by unfold proj; fun_prop : Continuous fun β => proj (β + Real.pi / 2)
            (q j)).intervalIntegrable _ _)
          fun β _ => ?_
        exact Finset.inf'_le (fun j' => proj (β + Real.pi / 2) (q j')) (Finset.mem_univ j)
      have hf'_step : f' k α₂ ≤ f' k α₁ + ∫ β in α₁..α₂, M_env β :=
        pushUp_le_add_of_le_add _ w k fun i => sortVal_le_add_of_le_add _ i hC_f
      have hg'_step : g' l α₁ + ∫ β in α₁..α₂, m_env β ≤ g' l α₂ :=
        add_le_pushUp_of_add_le _ w l fun j => add_le_sortVal_of_add_le _ j hC_g
      have hint_D : (∫ β in α₁..α₂, M_env β) - (∫ β in α₁..α₂, m_env β) ≤ D * (α₂ - α₁) := by
        rw [← intervalIntegral.integral_sub (hM_cont.intervalIntegrable _ _)
          (hm_cont.intervalIntegrable _ _)]
        calc
          ∫ β in α₁..α₂, (M_env β - m_env β) ≤ ∫ _ in α₁..α₂, D :=
            intervalIntegral.integral_mono_on h12 ((hM_cont.sub hm_cont).intervalIntegrable _ _)
              intervalIntegrable_const
              fun β hβ => hMm_le β ⟨hα₁.1.trans hβ.1, hβ.2.trans hα₂.2⟩
          _ = D * (α₂ - α₁) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      linarith
    · -- At α_L: f' k α_L - g' l α_L ≤ -w
      have hfk : f' k α_L ≤ sortVal (fun i α => proj α (p i)) k α_L + (k.val : ℝ) * w :=
        pushUp_le_add_idx _ hw.le α_L (fun _ _ hjk => sortVal_mono _ hjk α_L) k
      have hgl : sortVal (fun j α => proj α (q j)) l α_L ≤ g' l α_L := le_pushUp _ w l α_L
      have hsep : sortVal (fun i α => proj α (p i)) k α_L + gap ≤
          sortVal (fun j α => proj α (q j)) l α_L := by
        rw [sortVal_eq_tupleSort, sortVal_eq_tupleSort]
        exact hgapL _ _
      have hk_lt : (k.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
      nlinarith
    · -- At α_R: w ≤ f' k α_R - g' l α_R
      have hgl : g' l α_R ≤ sortVal (fun j α => proj α (q j)) l α_R + (l.val : ℝ) * w :=
        pushUp_le_add_idx _ hw.le α_R (fun _ _ hjk => sortVal_mono _ hjk α_R) l
      have hfk : sortVal (fun i α => proj α (p i)) k α_R ≤ f' k α_R := le_pushUp _ w k α_R
      have hsep : sortVal (fun j α => proj α (q j)) l α_R + gap ≤
          sortVal (fun i α => proj α (p i)) k α_R := by
        rw [sortVal_eq_tupleSort, sortVal_eq_tupleSort]
        exact hgapR _ _
      have hl_lt : (l.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt l.isLt
      nlinarith
  -- Decompose U α ∩ V α into n * m pairwise-disjoint intersections
  have hvol_inter : ∀ α, MeasureTheory.volume (U α ∩ V α) =
      ∑ x : Fin n × Fin m, ENNReal.ofReal (w - |f' x.1 α - g' x.2 α|) := fun α => by
    have hset : U α ∩ V α =
        ⋃ x : Fin n × Fin m,
          (Set.Ico (f' x.1 α) (f' x.1 α + w) ∩ Set.Ico (g' x.2 α) (g' x.2 α + w)) := by
      ext t; simp [U, V, Prod.exists]
    have hdisj : Pairwise (Disjoint on fun x : Fin n × Fin m =>
        Set.Ico (f' x.1 α) (f' x.1 α + w) ∩ Set.Ico (g' x.2 α) (g' x.2 α + w)) := by
      intro x y hxy
      rw [Function.onFun]
      by_cases h1 : x.1 = y.1
      · have h2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h1 h2)
        exact (pushUp_pairwiseDisjoint_Ico _ hw.le α h2).mono Set.inter_subset_right
          Set.inter_subset_right
      · exact (pushUp_pairwiseDisjoint_Ico _ hw.le α h1).mono
          Set.inter_subset_left Set.inter_subset_left
    rw [hset, measure_iUnion hdisj (fun _ => measurableSet_Ico.inter measurableSet_Ico),
      tsum_fintype]
    refine Finset.sum_congr rfl fun x _ => volume_Ico_inter_Ico_eq _ _ _
  have hmeas_term : ∀ x : Fin n × Fin m,
      Measurable (fun α => ENNReal.ofReal (w - |f' x.1 α - g' x.2 α|)) := fun x =>
    ENNReal.measurable_ofReal.comp
      (measurable_const.sub (((hcont_f' x.1).sub (hcont_g' x.2)).abs.measurable))
  have hsum_eq : (∫⁻ α in Set.Icc α_L α_R, MeasureTheory.volume (U α ∩ V α)) =
      ∑ x : Fin n × Fin m, ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (w - |f' x.1 α - g' x.2 α|) := by
    simp_rw [hvol_inter]
    exact lintegral_finsetSum _ fun x _ => hmeas_term x
  rw [hsum_eq]
  have hsum_ge : ∑ _x : Fin n × Fin m, ENNReal.ofReal (w ^ 2 / D) ≤
      ∑ x : Fin n × Fin m, ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (w - |f' x.1 α - g' x.2 α|) :=
    Finset.sum_le_sum fun x _ => hpair x.1 x.2
  refine le_trans ?_ hsum_ge
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  push_cast
  ring

/-! ## Asymmetric Weighted Crossing Lemma for finite segment lists -/

/-- Decompose a single segment's projection on `[α_L, α_R]` into `k` bands of width `w` anchored at
points of `s.toSet` plus an excess set of measure `≤ ofReal (s.projLen α - k * w)`. -/
private lemma seg_decompose_bands {s : Seg} {α_L α_R w : ℝ} (hα : α_L ≤ α_R) (hw : 0 < w)
    {k : ℕ} (hk : ∀ α ∈ Set.Icc α_L α_R, (k : ℝ) * w ≤ s.projLen α) :
    ∃ (pts : List E2),
      pts.length = k ∧
      (∀ p ∈ pts, p ∈ s.toSet) ∧
      ∀ α ∈ Set.Icc α_L α_R, ∃ E : Set ℝ,
        s.projInterval α ⊆ (⋃ p ∈ pts, Set.Ico (proj α p) (proj α p + w)) ∪ E ∧
        MeasureTheory.volume E ≤ ENNReal.ofReal (s.projLen α - (k : ℝ) * w) := by
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨[], rfl, by simp, fun α _ => ⟨s.projInterval α, by simp, ?_⟩⟩
    simp [Seg.volume_projInterval]
  have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
  have hdiff_ne : ∀ α ∈ Set.Icc α_L α_R, proj α s.b - proj α s.a ≠ 0 := fun α hαI h0 => by
    have h1 := hk α hαI
    have h2 : s.projLen α = 0 := by simp [Seg.projLen, h0]
    nlinarith
  have hdiff_cont : Continuous (fun α => proj α s.b - proj α s.a) := by
    unfold proj; fun_prop
  -- Because proj α s.b - proj α s.a never vanishes on [α_L, α_R], it has constant sign
  have hsign : (∀ α ∈ Set.Icc α_L α_R, 0 < proj α s.b - proj α s.a) ∨
      (∀ α ∈ Set.Icc α_L α_R, proj α s.b - proj α s.a < 0) := by
    have hneL := hdiff_ne α_L ⟨le_rfl, hα⟩
    rcases lt_or_gt_of_ne hneL with hnegL | hposL
    · right
      intro α hαI
      by_contra hge; push Not at hge
      have h0mem : (0 : ℝ) ∈ Set.Icc (proj α_L s.b - proj α_L s.a) (proj α s.b - proj α s.a) :=
        ⟨hnegL.le, hge⟩
      obtain ⟨β, hβI, hβ0⟩ := intermediate_value_Icc hαI.1 hdiff_cont.continuousOn h0mem
      exact hdiff_ne β ⟨hβI.1, hβI.2.trans hαI.2⟩ hβ0
    · left
      intro α hαI
      by_contra hle; push Not at hle
      have h0mem : (0 : ℝ) ∈ Set.Icc (proj α s.b - proj α s.a) (proj α_L s.b - proj α_L s.a) :=
        ⟨hle, hposL.le⟩
      obtain ⟨β, hβI, hβ0⟩ := intermediate_value_Icc' hαI.1 hdiff_cont.continuousOn h0mem
      exact hdiff_ne β ⟨hβI.1, hβI.2.trans hαI.2⟩ hβ0
  rcases hsign with hpos | hneg
  · -- Positive sign: proj α s.a < proj α s.b on all of [α_L, α_R]
    let pts : List E2 := (List.range k).map fun (j : ℕ) => s.pt ((j : ℝ) / (k : ℝ))
    refine ⟨pts, by simp [pts], ?_, ?_⟩
    · intro p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hjlt : j < k := List.mem_range.mp hj
      exact s.pt_mem_toSet (by positivity) ((div_le_one hkpos).mpr (by exact_mod_cast hjlt.le))
    · intro α hαI
      set d := proj α s.b - proj α s.a
      have hd : 0 < d := hpos α hαI
      have hlen : s.projLen α = d := by simp [Seg.projLen, d, abs_of_pos hd]
      have hstep : w ≤ d / (k : ℝ) := (le_div_iff₀ hkpos).mpr (by linarith [hk α hαI])
      let E : Set ℝ := ⋃ j ∈ Finset.range k,
        Set.Icc (proj α s.a + (j : ℝ) / (k : ℝ) * d + w)
          (proj α s.a + ((j + 1 : ℕ) : ℝ) / (k : ℝ) * d)
      refine ⟨E, ?_, ?_⟩
      · intro x hx
        have hIcc : s.projInterval α = Set.Icc (proj α s.a) (proj α s.b) := by
          simp [Seg.projInterval, min_eq_left (by linarith : proj α s.a ≤ proj α s.b),
            max_eq_right (by linarith : proj α s.a ≤ proj α s.b)]
        rw [hIcc] at hx
        have hlin : ∀ t : ℝ, proj α (s.pt t) = proj α s.a + t * d := fun t => by
          simp only [Seg.pt, proj_add, proj_smul, d]; ring
        -- Find subinterval index j ∈ {0, ..., k-1} containing x
        rcases hx.2.eq_or_lt with rfl | hxlt
        · right
          refine Set.mem_iUnion₂.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
          · have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
              have : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
              exact_mod_cast this
            have hdiv : ((k - 1 : ℕ) : ℝ) / (k : ℝ) * d + d / (k : ℝ) = d := by
              field_simp [hkpos.ne']; linarith
            linarith
          · have hk1 : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by
              exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
            rw [hk1, div_self hkpos.ne', one_mul]; dsimp only [d]; linarith
        · let j : ℕ := ⌊(x - proj α s.a) / d * (k : ℝ)⌋₊
          have hratio_nn : 0 ≤ (x - proj α s.a) / d * (k : ℝ) :=
            mul_nonneg (div_nonneg (by linarith [hx.1]) hd.le) hkpos.le
          have hratio_lt : (x - proj α s.a) / d * (k : ℝ) < (k : ℝ) := by
            have h1 : (x - proj α s.a) / d < 1 := (div_lt_one hd).mpr (by dsimp only [d]; linarith)
            nlinarith
          have hj_lt : j < k := (Nat.floor_lt hratio_nn).mpr hratio_lt
          have hj_lo : (j : ℝ) ≤ (x - proj α s.a) / d * (k : ℝ) := Nat.floor_le hratio_nn
          have hj_hi : (x - proj α s.a) / d * (k : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
          have hx_lo : proj α s.a + (j : ℝ) / (k : ℝ) * d ≤ x := by
            have h1 : (j : ℝ) / (k : ℝ) ≤ (x - proj α s.a) / d :=
              (div_le_iff₀ hkpos).mpr (by linarith)
            have h2 : (j : ℝ) / (k : ℝ) * d ≤ x - proj α s.a := (le_div_iff₀ hd).mp h1
            linarith
          have hx_hi : x ≤ proj α s.a + ((j + 1 : ℕ) : ℝ) / (k : ℝ) * d := by
            have h1 : (x - proj α s.a) / d ≤ ((j + 1 : ℕ) : ℝ) / (k : ℝ) := by
              push_cast; exact (le_div_iff₀ hkpos).mpr (by linarith)
            have h2 : x - proj α s.a ≤ ((j + 1 : ℕ) : ℝ) / (k : ℝ) * d := (div_le_iff₀ hd).mp h1
            linarith
          by_cases hxw : x < proj α s.a + (j : ℝ) / (k : ℝ) * d + w
          · left
            refine Set.mem_iUnion₂.mpr ⟨s.pt ((j : ℝ) / (k : ℝ)),
              List.mem_map.mpr ⟨j, List.mem_range.mpr hj_lt, rfl⟩, ?_⟩
            rw [hlin]
            exact ⟨hx_lo, hxw⟩
          · right
            exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, not_lt.mp hxw, hx_hi⟩
      · calc
          MeasureTheory.volume E
              ≤ ∑ j ∈ Finset.range k, MeasureTheory.volume
                  (Set.Icc (proj α s.a + (j : ℝ) / (k : ℝ) * d + w)
                    (proj α s.a + ((j + 1 : ℕ) : ℝ) / (k : ℝ) * d)) :=
            measure_biUnion_finset_le _ _
          _ = ∑ _j ∈ Finset.range k, ENNReal.ofReal (d / (k : ℝ) - w) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Real.volume_Icc]
            congr 1; push_cast; field_simp [hkpos.ne']; ring
          _ = ENNReal.ofReal (s.projLen α - (k : ℝ) * w) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg k), hlen]
            congr 1; field_simp [hkpos.ne']
  · -- Negative sign: proj α s.b < proj α s.a on all of [α_L, α_R]
    let pts : List E2 := (List.range k).map fun (j : ℕ) => s.pt (((j + 1 : ℕ) : ℝ) / (k : ℝ))
    refine ⟨pts, by simp [pts], ?_, ?_⟩
    · intro p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hjlt : j < k := List.mem_range.mp hj
      exact s.pt_mem_toSet (by positivity)
        ((div_le_one hkpos).mpr (by exact_mod_cast Nat.succ_le_of_lt hjlt))
    · intro α hαI
      set d := proj α s.a - proj α s.b
      have hd : 0 < d := by linarith [hneg α hαI]
      have hlen : s.projLen α = d := by
        simp only [Seg.projLen, d]
        rw [abs_of_neg (hneg α hαI)]; ring
      have hstep : w ≤ d / (k : ℝ) := (le_div_iff₀ hkpos).mpr (by linarith [hk α hαI])
      let E : Set ℝ := ⋃ j ∈ Finset.range k,
        Set.Icc (proj α s.a - ((j + 1 : ℕ) : ℝ) / (k : ℝ) * d + w)
          (proj α s.a - (j : ℝ) / (k : ℝ) * d)
      refine ⟨E, ?_, ?_⟩
      · intro x hx
        have hIcc : s.projInterval α = Set.Icc (proj α s.b) (proj α s.a) := by
          simp [Seg.projInterval, min_eq_right (by linarith : proj α s.b ≤ proj α s.a),
            max_eq_left (by linarith : proj α s.b ≤ proj α s.a)]
        rw [hIcc] at hx
        have hlin : ∀ t : ℝ, proj α (s.pt t) = proj α s.a - t * d := fun t => by
          simp only [Seg.pt, proj_add, proj_smul, d]; ring
        rcases hx.1.eq_or_lt with rfl | hxgt
        · left
          refine Set.mem_iUnion₂.mpr ⟨s.pt (((k - 1 + 1 : ℕ) : ℝ) / (k : ℝ)),
            List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
          rw [hlin]
          have hk1 : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
          rw [hk1, div_self hkpos.ne', one_mul]
          exact ⟨by dsimp only [d]; linarith, by dsimp only [d]; linarith⟩
        · let j : ℕ := ⌊(proj α s.a - x) / d * (k : ℝ)⌋₊
          have hratio_nn : 0 ≤ (proj α s.a - x) / d * (k : ℝ) :=
            mul_nonneg (div_nonneg (by linarith [hx.2]) hd.le) hkpos.le
          have hratio_lt : (proj α s.a - x) / d * (k : ℝ) < (k : ℝ) := by
            have h1 : (proj α s.a - x) / d < 1 := (div_lt_one hd).mpr (by dsimp only [d]; linarith)
            nlinarith
          have hj_lt : j < k := (Nat.floor_lt hratio_nn).mpr hratio_lt
          have hj_lo : (j : ℝ) ≤ (proj α s.a - x) / d * (k : ℝ) := Nat.floor_le hratio_nn
          have hj_hi : (proj α s.a - x) / d * (k : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
          have hx_hi : x ≤ proj α s.a - (j : ℝ) / (k : ℝ) * d := by
            have h1 : (j : ℝ) / (k : ℝ) ≤ (proj α s.a - x) / d :=
              (div_le_iff₀ hkpos).mpr (by linarith)
            have h2 : (j : ℝ) / (k : ℝ) * d ≤ proj α s.a - x := (le_div_iff₀ hd).mp h1
            linarith
          have hx_lo : proj α s.a - ((j + 1 : ℕ) : ℝ) / (k : ℝ) * d ≤ x := by
            have h1 : (proj α s.a - x) / d ≤ ((j + 1 : ℕ) : ℝ) / (k : ℝ) := by
              push_cast; exact (le_div_iff₀ hkpos).mpr (by linarith)
            have h2 : proj α s.a - x ≤ ((j + 1 : ℕ) : ℝ) / (k : ℝ) * d := (div_le_iff₀ hd).mp h1
            linarith
          by_cases hxw : x < proj α s.a - ((j + 1 : ℕ) : ℝ) / (k : ℝ) * d + w
          · left
            refine Set.mem_iUnion₂.mpr ⟨s.pt (((j + 1 : ℕ) : ℝ) / (k : ℝ)),
              List.mem_map.mpr ⟨j, List.mem_range.mpr hj_lt, rfl⟩, ?_⟩
            rw [hlin]
            exact ⟨hx_lo, hxw⟩
          · right
            exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, not_lt.mp hxw, hx_hi⟩
      · calc
          MeasureTheory.volume E
              ≤ ∑ j ∈ Finset.range k, MeasureTheory.volume
                  (Set.Icc (proj α s.a - ((j + 1 : ℕ) : ℝ) / (k : ℝ) * d + w)
                    (proj α s.a - (j : ℝ) / (k : ℝ) * d)) :=
            measure_biUnion_finset_le _ _
          _ = ∑ _j ∈ Finset.range k, ENNReal.ofReal (d / (k : ℝ) - w) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Real.volume_Icc]
            congr 1; push_cast; field_simp [hkpos.ne']; ring
          _ = ENNReal.ofReal (s.projLen α - (k : ℝ) * w) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg k), hlen]
            congr 1; field_simp [hkpos.ne']

/-- Decompose a list of segments `F` with weight lower bounds `w_fn s ≤ s.projLen α` on `[α_L, α_R]`
into `n` bands of width `w` with `(n : ℝ) * w ≤ (F.map w_fn).sum` and
`(F.map w_fn).sum - F.length * w ≤ (n : ℝ) * w`. -/
private lemma list_decompose_bands {F : List Seg} {R : Set E2} {w_fn : Seg → ℝ}
    {α_L α_R w : ℝ} (hα : α_L ≤ α_R) (hw : 0 < w)
    (hFR : ∀ s ∈ F, s.toSet ⊆ R)
    (hw_fn : ∀ s ∈ F, 0 ≤ w_fn s ∧ ∀ α ∈ Set.Icc α_L α_R, w_fn s ≤ s.projLen α) :
    ∃ (pts : List E2),
      (∀ p ∈ pts, p ∈ R) ∧
      (pts.length : ℝ) * w ≤ (F.map w_fn).sum ∧
      (F.map w_fn).sum - (F.length : ℝ) * w ≤ (pts.length : ℝ) * w ∧
      ∀ α ∈ Set.Icc α_L α_R, ∃ E : Set ℝ,
        unionProj F α ⊆ (⋃ p ∈ pts, Set.Ico (proj α p) (proj α p + w)) ∪ E ∧
        MeasureTheory.volume E ≤
          ENNReal.ofReal ((F.map fun s => s.projLen α).sum - (pts.length : ℝ) * w) := by
  induction F with
  | nil =>
    refine ⟨[], by simp, by simp, by simp, fun α _ => ⟨∅, by simp [unionProj], by simp⟩⟩
  | cons s tl ih =>
    have hs_R := hFR s List.mem_cons_self
    have hs_w := hw_fn s List.mem_cons_self
    obtain ⟨pts_tl, htl_R, htl_le, htl_ge, htl_cov⟩ :=
      ih (fun t ht => hFR t (List.mem_cons_of_mem s ht))
        (fun t ht => hw_fn t (List.mem_cons_of_mem s ht))
    let k : ℕ := ⌊w_fn s / w⌋₊
    have hk_le : (k : ℝ) * w ≤ w_fn s := by
      have h1 : (k : ℝ) ≤ w_fn s / w := Nat.floor_le (div_nonneg hs_w.1 hw.le)
      exact (le_div_iff₀ hw).mp h1
    have hk_ge : w_fn s - w ≤ (k : ℝ) * w := by
      have h1 : w_fn s / w < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : w_fn s < ((k : ℝ) + 1) * w := (div_lt_iff₀ hw).mp h1
      linarith
    obtain ⟨pts_s, hs_len, hs_in, hs_cov⟩ := seg_decompose_bands hα hw (k := k)
      (fun α hαI => hk_le.trans (hs_w.2 α hαI))
    refine ⟨pts_s ++ pts_tl, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hs_R (hs_in p h1)
      · exact htl_R p h2
    · simp only [List.length_append, Nat.cast_add, List.map_cons, List.sum_cons, hs_len]
      linarith
    · simp only [List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one,
        List.map_cons, List.sum_cons, hs_len]
      linarith
    · intro α hαI
      obtain ⟨E_s, hEs_sub, hEs_vol⟩ := hs_cov α hαI
      obtain ⟨E_tl, hEtl_sub, hEtl_vol⟩ := htl_cov α hαI
      refine ⟨E_s ∪ E_tl, ?_, ?_⟩
      · rw [unionProj_cons]
        intro x hx
        rcases hx with hx1 | hx2
        · rcases hEs_sub hx1 with hband | hE
          · left
            obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hband
            exact Set.mem_iUnion₂.mpr ⟨p, List.mem_append.mpr (Or.inl hp), hxp⟩
          · exact Or.inr (Or.inl hE)
        · rcases hEtl_sub hx2 with hband | hE
          · left
            obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hband
            exact Set.mem_iUnion₂.mpr ⟨p, List.mem_append.mpr (Or.inr hp), hxp⟩
          · exact Or.inr (Or.inr hE)
      · have htl_sum_ge : (pts_tl.length : ℝ) * w ≤ (tl.map fun t => t.projLen α).sum := by
          refine htl_le.trans ?_
          have hle_sum : ∀ L : List Seg, (∀ t ∈ L, w_fn t ≤ t.projLen α) →
              (L.map w_fn).sum ≤ (L.map fun t => t.projLen α).sum := fun L hL => by
            induction L with
            | nil => simp
            | cons a b ihb =>
              simp only [List.map_cons, List.sum_cons]
              linarith [hL a List.mem_cons_self, ihb fun t ht => hL t (List.mem_cons_of_mem a ht)]
          exact hle_sum tl fun t ht => (hw_fn t (List.mem_cons_of_mem s ht)).2 α hαI
        have hnn1 : 0 ≤ s.projLen α - (k : ℝ) * w := by linarith [hk_le.trans (hs_w.2 α hαI)]
        have hnn2 : 0 ≤ (tl.map fun t => t.projLen α).sum - (pts_tl.length : ℝ) * w := by linarith
        calc
          MeasureTheory.volume (E_s ∪ E_tl)
              ≤ MeasureTheory.volume E_s + MeasureTheory.volume E_tl := measure_union_le _ _
          _ ≤ ENNReal.ofReal (s.projLen α - (k : ℝ) * w) +
                ENNReal.ofReal ((tl.map fun t => t.projLen α).sum - (pts_tl.length : ℝ) * w) :=
            add_le_add hEs_vol hEtl_vol
          _ = ENNReal.ofReal (((s :: tl).map fun t => t.projLen α).sum -
                ((pts_s ++ pts_tl).length : ℝ) * w) := by
            rw [← ENNReal.ofReal_add hnn1 hnn2]
            simp only [List.map_cons, List.sum_cons, List.length_append, Nat.cast_add, hs_len]
            congr 1; ring

private lemma weighted_crossing_discretized {F_A F_B : List Seg} {R_A R_B : Set E2}
    {wA' wB' : Seg → ℝ} {α_L α_R gap D WA WB : ℝ}
    (hα : α_L ≤ α_R) (hD : 0 < D)
    (hFA : ∀ s ∈ F_A, s.toSet ⊆ R_A) (hFB : ∀ s ∈ F_B, s.toSet ⊆ R_B)
    (hwA' : ∀ s ∈ F_A, 0 ≤ wA' s ∧ ∀ α ∈ Set.Icc α_L α_R, wA' s ≤ s.projLen α)
    (hwB' : ∀ s ∈ F_B, 0 ≤ wB' s ∧ ∀ α ∈ Set.Icc α_L α_R, wB' s ≤ s.projLen α)
    (hgapL : ∀ p ∈ R_A, ∀ q ∈ R_B, proj α_L p + gap ≤ proj α_L q)
    (hgapR : ∀ p ∈ R_A, ∀ q ∈ R_B, proj α_R q + gap ≤ proj α_R p)
    (hD_slope : ∀ β ∈ Set.Icc α_L α_R, ∀ p ∈ R_A, ∀ q ∈ R_B,
      proj (β + Real.pi / 2) p - proj (β + Real.pi / 2) q ≤ D)
    (hWA'_sum : (F_A.map wA').sum = min WA gap) (hWB'_sum : (F_B.map wB').sum = min WB gap)
    (hsum_lint : ∀ L : List Seg,
      (L.map fun s ↦ ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (s.projLen α)).sum =
      ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (L.map fun s ↦ s.projLen α).sum)
    (w : ℝ) (hw : 0 < w) :
    (∫⁻ α in Set.Icc α_L α_R,
        MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) +
      ENNReal.ofReal (max 0 (min WA gap - (F_A.length : ℝ) * w) *
        max 0 (min WB gap - (F_B.length : ℝ) * w) / D) ≤
    (F_A.map fun s => ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (s.projLen α)).sum +
    (F_B.map fun s => ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (s.projLen α)).sum := by
  obtain ⟨ptsA, hptsA_R, hptsA_le, hptsA_ge, hptsA_cov⟩ := list_decompose_bands hα hw hFA hwA'
  obtain ⟨ptsB, hptsB_R, hptsB_le, hptsB_ge, hptsB_cov⟩ := list_decompose_bands hα hw hFB hwB'
  let n := ptsA.length
  let m := ptsB.length
  let p : Fin n → E2 := fun i => ptsA.get i
  let q : Fin m → E2 := fun j => ptsB.get j
  have hpR : ∀ i : Fin n, p i ∈ R_A := fun i => hptsA_R _ (List.get_mem ptsA i)
  have hqR : ∀ j : Fin m, q j ∈ R_B := fun j => hptsB_R _ (List.get_mem ptsB j)
  have hnw_le : (n : ℝ) * w ≤ gap := hptsA_le.trans (hWA'_sum ▸ min_le_right _ _)
  have hmw_le : (m : ℝ) * w ≤ gap := hptsB_le.trans (hWB'_sum ▸ min_le_right _ _)
  have hband := crossing_bands_lintegral p q hα hw hD
    (fun i j => hgapL (p i) (hpR i) (q j) (hqR j))
    (fun i j => hgapR (p i) (hpR i) (q j) (hqR j))
    (fun β hβ i j => hD_slope β hβ (p i) (hpR i) (q j) (hqR j))
    hnw_le hmw_le
  dsimp only at hband
  obtain ⟨hvolU, hvolV, hinter_ge⟩ := hband
  set f' := pushUp (sortVal fun i α => proj α (p i)) w
  set g' := pushUp (sortVal fun j α => proj α (q j)) w
  let U : ℝ → Set ℝ := fun α => ⋃ k : Fin n, Set.Ico (f' k α) (f' k α + w)
  let V : ℝ → Set ℝ := fun α => ⋃ l : Fin m, Set.Ico (g' l α) (g' l α + w)
  -- Pointwise inequality at every α ∈ [α_L, α_R]
  have hpt : ∀ α ∈ Set.Icc α_L α_R,
      MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α) +
        MeasureTheory.volume (U α ∩ V α) ≤
      ENNReal.ofReal (F_A.map fun s => s.projLen α).sum +
      ENNReal.ofReal (F_B.map fun s => s.projLen α).sum := fun α hαI => by
    obtain ⟨EA, hEA_sub, hEA_vol⟩ := hptsA_cov α hαI
    obtain ⟨EB, hEB_sub, hEB_vol⟩ := hptsB_cov α hαI
    have hcovA : (⋃ x ∈ ptsA, Set.Ico (proj α x) (proj α x + w)) ⊆ U α := by
      intro t ht
      obtain ⟨x, hx, htx⟩ := Set.mem_iUnion₂.mp ht
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
      let σ := Tuple.sort (fun r : Fin n => proj α (p r))
      let k : Fin n := σ.symm i
      have hsort_eq : sortVal (fun r β => proj β (p r)) k α = proj α (p i) := by
        rw [sortVal_eq_tupleSort]; simp [k, σ]
      rw [← hsort_eq] at htx
      exact pushUp_cover _ w α (fun _ _ hjk => sortVal_mono _ hjk α) k htx
    have hcovB : (⋃ x ∈ ptsB, Set.Ico (proj α x) (proj α x + w)) ⊆ V α := by
      intro t ht
      obtain ⟨x, hx, htx⟩ := Set.mem_iUnion₂.mp ht
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
      let σ := Tuple.sort (fun r : Fin m => proj α (q r))
      let l : Fin m := σ.symm j
      have hsort_eq : sortVal (fun r β => proj β (q r)) l α = proj α (q j) := by
        rw [sortVal_eq_tupleSort]; simp [l, σ]
      rw [← hsort_eq] at htx
      exact pushUp_cover _ w α (fun _ _ hjk => sortVal_mono _ hjk α) l htx
    have hsub_all : unionProj F_A α ∪ unionProj F_B α ⊆ (U α ∪ V α) ∪ (EA ∪ EB) := by
      intro t ht
      rcases ht with htA | htB
      · rcases hEA_sub htA with h1 | h2
        · exact Or.inl (Or.inl (hcovA h1))
        · exact Or.inr (Or.inl h2)
      · rcases hEB_sub htB with h1 | h2
        · exact Or.inl (Or.inr (hcovB h1))
        · exact Or.inr (Or.inr h2)
    have hV_meas : MeasurableSet (V α) := MeasurableSet.iUnion fun _ => measurableSet_Ico
    have hUV_add : MeasureTheory.volume (U α ∪ V α) + MeasureTheory.volume (U α ∩ V α) =
        MeasureTheory.volume (U α) + MeasureTheory.volume (V α) :=
      measure_union_add_inter (U α) hV_meas
    have hsumA_ge : (n : ℝ) * w ≤ (F_A.map fun s => s.projLen α).sum := by
      refine hptsA_le.trans ?_
      have hle : ∀ L : List Seg, (∀ s ∈ L, wA' s ≤ s.projLen α) →
          (L.map wA').sum ≤ (L.map fun s => s.projLen α).sum := fun L hL => by
        induction L with
        | nil => simp
        | cons a b ih =>
          simp only [List.map_cons, List.sum_cons]
          linarith [hL a List.mem_cons_self, ih fun t ht => hL t (List.mem_cons_of_mem a ht)]
      exact hle F_A fun s hs => (hwA' s hs).2 α hαI
    have hsumB_ge : (m : ℝ) * w ≤ (F_B.map fun s => s.projLen α).sum := by
      refine hptsB_le.trans ?_
      have hle : ∀ L : List Seg, (∀ s ∈ L, wB' s ≤ s.projLen α) →
          (L.map wB').sum ≤ (L.map fun s => s.projLen α).sum := fun L hL => by
        induction L with
        | nil => simp
        | cons a b ih =>
          simp only [List.map_cons, List.sum_cons]
          linarith [hL a List.mem_cons_self, ih fun t ht => hL t (List.mem_cons_of_mem a ht)]
      exact hle F_B fun s hs => (hwB' s hs).2 α hαI
    have hvol_bound : MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α) ≤
        MeasureTheory.volume (U α ∪ V α) + MeasureTheory.volume EA + MeasureTheory.volume EB :=
      (measure_mono hsub_all).trans
        ((measure_union_le _ _).trans (by
          rw [add_assoc]; gcongr; exact measure_union_le _ _))
    calc
      MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α) + MeasureTheory.volume (U α ∩ V α)
          ≤ (MeasureTheory.volume (U α ∪ V α) + MeasureTheory.volume EA + MeasureTheory.volume
            EB) +
              MeasureTheory.volume (U α ∩ V α) := by gcongr
      _ = (MeasureTheory.volume (U α ∪ V α) + MeasureTheory.volume (U α ∩ V α)) +
            MeasureTheory.volume EA + MeasureTheory.volume EB := by ac_rfl
      _ = (MeasureTheory.volume (U α) + MeasureTheory.volume EA) +
            (MeasureTheory.volume (V α) + MeasureTheory.volume EB) := by
        rw [hUV_add]; ac_rfl
      _ ≤ (ENNReal.ofReal ((n : ℝ) * w) +
            ENNReal.ofReal ((F_A.map fun s => s.projLen α).sum - (n : ℝ) * w)) +
          (ENNReal.ofReal ((m : ℝ) * w) +
            ENNReal.ofReal ((F_B.map fun s => s.projLen α).sum - (m : ℝ) * w)) := by
        rw [hvolU α, hvolV α]; gcongr
      _ = ENNReal.ofReal (F_A.map fun s => s.projLen α).sum +
            ENNReal.ofReal (F_B.map fun s => s.projLen α).sum := by
        rw [← ENNReal.ofReal_add (by positivity) (by linarith),
          ← ENNReal.ofReal_add (by positivity) (by linarith),
          add_sub_cancel, add_sub_cancel]
  have hmeas_AB : Measurable fun α => MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)
    := by
    have heq : (fun α => MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) =
        fun α => MeasureTheory.volume (unionProj (F_A ++ F_B) α) := by
      ext α; rw [unionProj_append]
    rw [heq]
    exact measurable_volume_unionProj (F_A ++ F_B)
  have hmono_int : (∫⁻ α in Set.Icc α_L α_R,
        MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) +
      (∫⁻ α in Set.Icc α_L α_R, MeasureTheory.volume (U α ∩ V α)) ≤
      (F_A.map fun s => ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (s.projLen α)).sum +
      (F_B.map fun s => ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (s.projLen α)).sum := by
    rw [← lintegral_add_left hmeas_AB, hsum_lint F_A, hsum_lint F_B]
    have hmeas_sumA : Measurable fun α => ENNReal.ofReal (F_A.map fun s => s.projLen α).sum := by
      have hmeas_list : ∀ L : List Seg, Measurable fun α => (L.map fun s => s.projLen α).sum :=
        fun L => by
        induction L with
        | nil => simp [measurable_const]
        | cons s tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (measurable_seg_projLen s).add ih
      exact ENNReal.measurable_ofReal.comp (hmeas_list F_A)
    rw [← lintegral_add_left hmeas_sumA]
    exact setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall hpt)
  have hprod_le : max 0 (min WA gap - (F_A.length : ℝ) * w) *
        max 0 (min WB gap - (F_B.length : ℝ) * w) / D ≤
      ((n : ℝ) * w) * ((m : ℝ) * w) / D := by
    have hA_le : max 0 (min WA gap - (F_A.length : ℝ) * w) ≤ (n : ℝ) * w :=
      max_le (by positivity) (by linarith [hptsA_ge, hWA'_sum])
    have hB_le : max 0 (min WB gap - (F_B.length : ℝ) * w) ≤ (m : ℝ) * w :=
      max_le (by positivity) (by linarith [hptsB_ge, hWB'_sum])
    have hmul : max 0 (min WA gap - (F_A.length : ℝ) * w) *
        max 0 (min WB gap - (F_B.length : ℝ) * w) ≤ ((n : ℝ) * w) * ((m : ℝ) * w) :=
      mul_le_mul hA_le hB_le (le_max_left _ _) (by positivity)
    exact div_le_div_of_nonneg_right hmul hD.le
  calc
    (∫⁻ α in Set.Icc α_L α_R,
        MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) +
      ENNReal.ofReal (max 0 (min WA gap - (F_A.length : ℝ) * w) *
        max 0 (min WB gap - (F_B.length : ℝ) * w) / D)
        ≤ (∫⁻ α in Set.Icc α_L α_R,
            MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) +
          ENNReal.ofReal (((n : ℝ) * w) * ((m : ℝ) * w) / D) := by
      gcongr
    _ ≤ (∫⁻ α in Set.Icc α_L α_R,
          MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) +
        (∫⁻ α in Set.Icc α_L α_R, MeasureTheory.volume (U α ∩ V α)) := by
      gcongr
    _ ≤ _ := hmono_int

/-- **Asymmetric Weighted Crossing Lemma**:
If `F_A` lies in `R_A`, `F_B` lies in `R_B`, every segment `s ∈ F_A` has projection length at least
`w_A s` on `[α_L, α_R]` (similarly `w_B` for `F_B`), `R_A` lies at least `gap` below `R_B` at `α_L`
and at least `gap` above `R_B` at `α_R`, and the directional relative derivative satisfies
`proj (β + π / 2) p - proj (β + π / 2) q ≤ D` on `[α_L, α_R]`, then
```
  ∫⁻ [α_L, α_R] volume (unionProj F_A α ∪ unionProj F_B α)
    + ofReal (min W_A gap * min W_B gap / D)
  ≤ ∑_{s ∈ F_A} ∫⁻ [α_L, α_R] ofReal (s.projLen α)
    + ∑_{s ∈ F_B} ∫⁻ [α_L, α_R] ofReal (s.projLen α).
```
-/
theorem asymmetric_weighted_crossing {F_A F_B : List Seg} {R_A R_B : Set E2}
    {w_A w_B : Seg → ℝ} {α_L α_R gap D : ℝ}
    (hα : α_L ≤ α_R) (hgap : 0 ≤ gap) (hD : 0 < D)
    (hFA : ∀ s ∈ F_A, s.toSet ⊆ R_A) (hFB : ∀ s ∈ F_B, s.toSet ⊆ R_B)
    (hwA : ∀ s ∈ F_A, 0 ≤ w_A s ∧ ∀ α ∈ Set.Icc α_L α_R, w_A s ≤ s.projLen α)
    (hwB : ∀ s ∈ F_B, 0 ≤ w_B s ∧ ∀ α ∈ Set.Icc α_L α_R, w_B s ≤ s.projLen α)
    (hgapL : ∀ p ∈ R_A, ∀ q ∈ R_B, proj α_L p + gap ≤ proj α_L q)
    (hgapR : ∀ p ∈ R_A, ∀ q ∈ R_B, proj α_R q + gap ≤ proj α_R p)
    (hD_slope : ∀ β ∈ Set.Icc α_L α_R, ∀ p ∈ R_A, ∀ q ∈ R_B,
      proj (β + Real.pi / 2) p - proj (β + Real.pi / 2) q ≤ D) :
    (∫⁻ α in Set.Icc α_L α_R,
        MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) +
      ENNReal.ofReal (min (F_A.map w_A).sum gap * min (F_B.map w_B).sum gap / D) ≤
    (F_A.map fun s => ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (s.projLen α)).sum +
    (F_B.map fun s => ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (s.projLen α)).sum := by
  set WA := (F_A.map w_A).sum
  set WB := (F_B.map w_B).sum
  have hWA_nn : 0 ≤ WA := List.sum_nonneg fun x hx => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact (hwA s hs).1
  have hWB_nn : 0 ≤ WB := List.sum_nonneg fun x hx => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact (hwB s hs).1
  -- Scale w_A, w_B down to sum to min WA gap and min WB gap
  let sA : ℝ := if WA ≤ gap then 1 else gap / WA
  let sB : ℝ := if WB ≤ gap then 1 else gap / WB
  have hsA0 : 0 ≤ sA := by
    dsimp only [sA]; split_ifs with h
    · exact zero_le_one
    · exact div_nonneg hgap (by linarith)
  have hsA1 : sA ≤ 1 := by
    dsimp only [sA]; split_ifs with h
    · exact le_rfl
    · exact (div_le_one (by linarith)).mpr (le_of_not_ge h)
  have hsB0 : 0 ≤ sB := by
    dsimp only [sB]; split_ifs with h
    · exact zero_le_one
    · exact div_nonneg hgap (by linarith)
  have hsB1 : sB ≤ 1 := by
    dsimp only [sB]; split_ifs with h
    · exact le_rfl
    · exact (div_le_one (by linarith)).mpr (le_of_not_ge h)
  let wA' : Seg → ℝ := fun s => sA * w_A s
  let wB' : Seg → ℝ := fun s => sB * w_B s
  have hsum_scale : ∀ (L : List Seg) (c : ℝ) (f : Seg → ℝ),
      (L.map fun s => c * f s).sum = c * (L.map f).sum := fun L c f => by
    induction L with
    | nil => simp
    | cons a b ih => simp [ih, mul_add]
  have hWA'_sum : (F_A.map wA').sum = min WA gap := by
    rw [hsum_scale]
    dsimp only [sA]
    split_ifs with h
    · rw [one_mul, min_eq_left h]
    · push Not at h
      rw [div_mul_cancel₀ gap (by linarith), min_eq_right h.le]
  have hWB'_sum : (F_B.map wB').sum = min WB gap := by
    rw [hsum_scale]
    dsimp only [sB]
    split_ifs with h
    · rw [one_mul, min_eq_left h]
    · push Not at h
      rw [div_mul_cancel₀ gap (by linarith), min_eq_right h.le]
  have hwA' : ∀ s ∈ F_A, 0 ≤ wA' s ∧ ∀ α ∈ Set.Icc α_L α_R, wA' s ≤ s.projLen α := fun s hs =>
    ⟨mul_nonneg hsA0 (hwA s hs).1, fun α hαI =>
      (mul_le_of_le_one_left (hwA s hs).1 hsA1).trans ((hwA s hs).2 α hαI)⟩
  have hwB' : ∀ s ∈ F_B, 0 ≤ wB' s ∧ ∀ α ∈ Set.Icc α_L α_R, wB' s ≤ s.projLen α := fun s hs =>
    ⟨mul_nonneg hsB0 (hwB s hs).1, fun α hαI =>
      (mul_le_of_le_one_left (hwB s hs).1 hsB1).trans ((hwB s hs).2 α hαI)⟩
  -- Helper: sum of lintegrals equals lintegral of sum for a segment list
  have hsum_lint : ∀ L : List Seg,
      (L.map fun s => ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (s.projLen α)).sum =
      ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (L.map fun s => s.projLen α).sum := fun L => by
    induction L with
    | nil => simp
    | cons s tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have htl_nn : ∀ α, 0 ≤ (tl.map fun t => t.projLen α).sum := fun α =>
        List.sum_nonneg fun x hx => by
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
          exact t.projLen_nonneg α
      have hmeas_s : Measurable fun α => ENNReal.ofReal (s.projLen α) :=
        ENNReal.measurable_ofReal.comp (measurable_seg_projLen s)
      rw [ih, ← lintegral_add_left hmeas_s]
      refine setLIntegral_congr_fun measurableSet_Icc fun α _ => ?_
      rw [ENNReal.ofReal_add (s.projLen_nonneg α) (htl_nn α)]
  -- For every w > 0, prove the discretized bound with error O(w)
  have hdisc : ∀ w : ℝ, 0 < w →
      (∫⁻ α in Set.Icc α_L α_R,
          MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) +
        ENNReal.ofReal (max 0 (min WA gap - (F_A.length : ℝ) * w) *
          max 0 (min WB gap - (F_B.length : ℝ) * w) / D) ≤
      (F_A.map fun s => ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (s.projLen α)).sum +
      (F_B.map fun s => ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (s.projLen α)).sum := fun w hw ↦
    weighted_crossing_discretized hα hD hFA hFB hwA' hwB' hgapL hgapR hD_slope
      hWA'_sum hWB'_sum hsum_lint w hw
  -- Pass w → 0⁺ via ENNReal.le_of_forall_pos_le_add
  let LHS_int := ∫⁻ α in Set.Icc α_L α_R, MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)
  let RHS_int := (F_A.map fun s => ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (s.projLen α)).sum +
    (F_B.map fun s => ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (s.projLen α)).sum
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  -- Choose w > 0 small enough so the product defect is ≤ ε
  set a := min WA gap
  set b := min WB gap
  have ha0 : 0 ≤ a := le_min hWA_nn hgap
  have hb0 : 0 ≤ b := le_min hWB_nn hgap
  let C : ℝ := (a * (F_B.length : ℝ) + b * (F_A.length : ℝ) + 1) / D
  have hCpos : 0 < C := div_pos (by positivity) hD
  let w : ℝ := (ε : ℝ) / (2 * C)
  have hwpos : 0 < w := div_pos (NNReal.coe_pos.mpr hε) (by linarith)
  have hdefect : a * b / D ≤
      max 0 (a - (F_A.length : ℝ) * w) * max 0 (b - (F_B.length : ℝ) * w) / D + (ε : ℝ) := by
    have h1 : (a - (F_A.length : ℝ) * w) ≤ max 0 (a - (F_A.length : ℝ) * w) := le_max_right _ _
    have h2 : (b - (F_B.length : ℝ) * w) ≤ max 0 (b - (F_B.length : ℝ) * w) := le_max_right _ _
    have hprod_lb : a * b - (a * (F_B.length : ℝ) + b * (F_A.length : ℝ)) * w ≤
        max 0 (a - (F_A.length : ℝ) * w) * max 0 (b - (F_B.length : ℝ) * w) := by
      by_cases hA0 : a - (F_A.length : ℝ) * w ≤ 0
      · have hle0 : a * b - (a * (F_B.length : ℝ) + b * (F_A.length : ℝ)) * w ≤ 0 := by
          have : a * (F_B.length : ℝ) * w ≥ 0 := by positivity
          nlinarith
        exact hle0.trans (mul_nonneg (le_max_left _ _) (le_max_left _ _))
      · by_cases hB0 : b - (F_B.length : ℝ) * w ≤ 0
        · have hle0 : a * b - (a * (F_B.length : ℝ) + b * (F_A.length : ℝ)) * w ≤ 0 := by
            have : b * (F_A.length : ℝ) * w ≥ 0 := by positivity
            nlinarith
          exact hle0.trans (mul_nonneg (le_max_left _ _) (le_max_left _ _))
        · push Not at hA0 hB0
          rw [max_eq_right hA0.le, max_eq_right hB0.le]
          have hnn : 0 ≤ (F_A.length : ℝ) * (F_B.length : ℝ) * w ^ 2 := by positivity
          nlinarith
    have hCw : (a * (F_B.length : ℝ) + b * (F_A.length : ℝ)) * w / D ≤ (ε : ℝ) := by
      have h1' : (a * (F_B.length : ℝ) + b * (F_A.length : ℝ)) / D ≤ C := by
        dsimp only [C]; exact div_le_div_of_nonneg_right (by linarith) hD.le
      have h2' : (a * (F_B.length : ℝ) + b * (F_A.length : ℝ)) * w / D ≤ C * w := by
        calc
          (a * (F_B.length : ℝ) + b * (F_A.length : ℝ)) * w / D
              = ((a * (F_B.length : ℝ) + b * (F_A.length : ℝ)) / D) * w := by ring
          _ ≤ C * w := mul_le_mul_of_nonneg_right h1' hwpos.le
      have hCw_eq : C * w = (ε : ℝ) / 2 := by
        dsimp only [w]; field_simp [hCpos.ne']
      linarith [NNReal.coe_nonneg ε]
    have hdiv := div_le_div_of_nonneg_right hprod_lb hD.le
    have hsub_eq : (a * b - (a * (F_B.length : ℝ) + b * (F_A.length : ℝ)) * w) / D =
        a * b / D - (a * (F_B.length : ℝ) + b * (F_A.length : ℝ)) * w / D := sub_div _ _ _
    linarith
  have hofReal_le : ENNReal.ofReal (a * b / D) ≤
      ENNReal.ofReal (max 0 (a - (F_A.length : ℝ) * w) *
        max 0 (b - (F_B.length : ℝ) * w) / D) + (ε : ℝ≥0∞) := by
    have hε_eq : (ε : ℝ≥0∞) = ENNReal.ofReal (ε : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    rw [hε_eq, ← ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg ε)]
    exact ENNReal.ofReal_le_ofReal hdefect
  calc
    LHS_int + ENNReal.ofReal (a * b / D)
        ≤ LHS_int + (ENNReal.ofReal (max 0 (a - (F_A.length : ℝ) * w) *
            max 0 (b - (F_B.length : ℝ) * w) / D) + (ε : ℝ≥0∞)) := by gcongr
    _ = (LHS_int + ENNReal.ofReal (max 0 (a - (F_A.length : ℝ) * w) *
            max 0 (b - (F_B.length : ℝ) * w) / D)) + (ε : ℝ≥0∞) := by rw [add_assoc]
    _ ≤ RHS_int + (ε : ℝ≥0∞) := by gcongr; exact hdisc w hwpos

/-- Convenience corollary of `asymmetric_weighted_crossing` using pairwise Euclidean distance
`dist p q ≤ D`. -/
theorem asymmetric_weighted_crossing_of_dist {F_A F_B : List Seg} {R_A R_B : Set E2}
    {w_A w_B : Seg → ℝ} {α_L α_R gap D : ℝ}
    (hα : α_L ≤ α_R) (hgap : 0 ≤ gap) (hD : 0 < D)
    (hFA : ∀ s ∈ F_A, s.toSet ⊆ R_A) (hFB : ∀ s ∈ F_B, s.toSet ⊆ R_B)
    (hwA : ∀ s ∈ F_A, 0 ≤ w_A s ∧ ∀ α ∈ Set.Icc α_L α_R, w_A s ≤ s.projLen α)
    (hwB : ∀ s ∈ F_B, 0 ≤ w_B s ∧ ∀ α ∈ Set.Icc α_L α_R, w_B s ≤ s.projLen α)
    (hgapL : ∀ p ∈ R_A, ∀ q ∈ R_B, proj α_L p + gap ≤ proj α_L q)
    (hgapR : ∀ p ∈ R_A, ∀ q ∈ R_B, proj α_R q + gap ≤ proj α_R p)
    (hdist : ∀ p ∈ R_A, ∀ q ∈ R_B, dist p q ≤ D) :
    (∫⁻ α in Set.Icc α_L α_R,
        MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) +
      ENNReal.ofReal (min (F_A.map w_A).sum gap * min (F_B.map w_B).sum gap / D) ≤
    (F_A.map fun s => ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (s.projLen α)).sum +
    (F_B.map fun s => ∫⁻ α in Set.Icc α_L α_R, ENNReal.ofReal (s.projLen α)).sum :=
  asymmetric_weighted_crossing hα hgap hD hFA hFB hwA hwB hgapL hgapR
    (fun β _ p hp q hq => (proj_deriv_le_dist p q β).trans (hdist p hp q hq))

/-! ## Multi-pair matching & multi-interval Crofton combiner -/

/-- Additive combination of a matching of segment pairs `pairs` plus remainder `F_rem` on a single
angle interval `I`: if `F_in` is covered by `F_rem` and the pairs, and the `I`-integrated
projection lengths of `F_rem` and the pairs do not exceed those of `F_in`, then the crossing
savings of all pairs add on `I`. -/
lemma matching_interval_waste {I : Set ℝ} {F_in F_rem : List Seg}
    (pairs : List (List Seg × List Seg)) (saving : List Seg × List Seg → ℝ)
    (hsav_nn : ∀ p ∈ pairs, 0 ≤ saving p)
    (hcov : ∀ α, unionProj F_in α ⊆
      unionProj F_rem α ∪ ⋃ p ∈ pairs, (unionProj p.1 α ∪ unionProj p.2 α))
    (hbudget : (F_rem.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum +
        (pairs.map fun p =>
          (p.1.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum +
          (p.2.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum).sum ≤
        (F_in.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum)
    (hpairs : ∀ p ∈ pairs,
      (∫⁻ α in I, MeasureTheory.volume (unionProj p.1 α ∪ unionProj p.2 α)) +
        ENNReal.ofReal (saving p) ≤
      (p.1.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum +
      (p.2.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum) :
    (∫⁻ α in I, MeasureTheory.volume (unionProj F_in α)) +
        ENNReal.ofReal (pairs.map saving).sum ≤
      (F_in.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum := by
  have hpairs_sum : ∀ L : List (List Seg × List Seg),
      (∀ p ∈ L, 0 ≤ saving p) →
      (∀ p ∈ L,
        (∫⁻ α in I, MeasureTheory.volume (unionProj p.1 α ∪ unionProj p.2 α)) +
          ENNReal.ofReal (saving p) ≤
        (p.1.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum +
        (p.2.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum) →
      (∫⁻ α in I, MeasureTheory.volume (⋃ p ∈ L, (unionProj p.1 α ∪ unionProj p.2 α))) +
          ENNReal.ofReal (L.map saving).sum ≤
        (L.map fun p =>
          (p.1.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum +
          (p.2.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum).sum := fun L => by
    induction L with
    | nil => simp
    | cons p tl ih =>
      intro hnn hps
      have hp := hps p List.mem_cons_self
      have htl := ih (fun q hq => hnn q (List.mem_cons_of_mem p hq))
        (fun q hq => hps q (List.mem_cons_of_mem p hq))
      have htl_nn : 0 ≤ (tl.map saving).sum := List.sum_nonneg fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact hnn q (List.mem_cons_of_mem p hq)
      have hmeas_p : Measurable fun α => MeasureTheory.volume (unionProj p.1 α ∪ unionProj p.2 α)
        := by
        have heq : (fun α => MeasureTheory.volume (unionProj p.1 α ∪ unionProj p.2 α)) =
            fun α => MeasureTheory.volume (unionProj (p.1 ++ p.2) α) := by
          ext α; rw [unionProj_append]
        rw [heq]; exact measurable_volume_unionProj (p.1 ++ p.2)
      have hpt : ∀ α, MeasureTheory.volume (⋃ q ∈ (p :: tl), (unionProj q.1 α ∪ unionProj q.2 α)) ≤
          MeasureTheory.volume (unionProj p.1 α ∪ unionProj p.2 α) +
          MeasureTheory.volume (⋃ q ∈ tl, (unionProj q.1 α ∪ unionProj q.2 α)) := fun α => by
        have hset : (⋃ q ∈ (p :: tl), (unionProj q.1 α ∪ unionProj q.2 α)) =
            (unionProj p.1 α ∪ unionProj p.2 α) ∪
            (⋃ q ∈ tl, (unionProj q.1 α ∪ unionProj q.2 α)) := by
          ext x; simp
        rw [hset]; exact measure_union_le _ _
      simp only [List.map_cons, List.sum_cons]
      rw [ENNReal.ofReal_add (hnn p List.mem_cons_self) htl_nn]
      calc
        (∫⁻ α in I, MeasureTheory.volume (⋃ q ∈ (p :: tl), (unionProj q.1 α ∪ unionProj q.2 α))) +
            (ENNReal.ofReal (saving p) + ENNReal.ofReal (tl.map saving).sum)
            ≤ ((∫⁻ α in I, MeasureTheory.volume (unionProj p.1 α ∪ unionProj p.2 α)) +
                (∫⁻ α in I, MeasureTheory.volume (⋃ q ∈ tl, (unionProj q.1 α ∪ unionProj q.2 α)))) +
              (ENNReal.ofReal (saving p) + ENNReal.ofReal (tl.map saving).sum) := by
          gcongr
          calc
            ∫⁻ α in I, MeasureTheory.volume (⋃ q ∈ (p :: tl), (unionProj q.1 α ∪ unionProj q.2 α))
                ≤ ∫⁻ α in I, (MeasureTheory.volume (unionProj p.1 α ∪ unionProj p.2 α) +
                    MeasureTheory.volume (⋃ q ∈ tl, (unionProj q.1 α ∪ unionProj q.2 α))) :=
              lintegral_mono hpt
            _ = _ := lintegral_add_left hmeas_p _
        _ = ((∫⁻ α in I, MeasureTheory.volume (unionProj p.1 α ∪ unionProj p.2 α)) +
              ENNReal.ofReal (saving p)) +
            ((∫⁻ α in I, MeasureTheory.volume (⋃ q ∈ tl, (unionProj q.1 α ∪ unionProj q.2 α))) +
              ENNReal.ofReal (tl.map saving).sum) := by ac_rfl
        _ ≤ _ := add_le_add hp htl
  have hmain := hpairs_sum pairs hsav_nn hpairs
  have hpt_all : ∀ α, MeasureTheory.volume (unionProj F_in α) ≤
      MeasureTheory.volume (unionProj F_rem α) +
      MeasureTheory.volume (⋃ p ∈ pairs, (unionProj p.1 α ∪ unionProj p.2 α)) := fun α =>
    (measure_mono (hcov α)).trans (measure_union_le _ _)
  calc
    (∫⁻ α in I, MeasureTheory.volume (unionProj F_in α)) + ENNReal.ofReal (pairs.map saving).sum
        ≤ ((∫⁻ α in I, MeasureTheory.volume (unionProj F_rem α)) +
            (∫⁻ α in I, MeasureTheory.volume (⋃ p ∈ pairs, (unionProj p.1 α ∪ unionProj p.2 α)))) +
          ENNReal.ofReal (pairs.map saving).sum := by
      gcongr
      calc
        ∫⁻ α in I, MeasureTheory.volume (unionProj F_in α)
            ≤ ∫⁻ α in I, (MeasureTheory.volume (unionProj F_rem α) +
                MeasureTheory.volume (⋃ p ∈ pairs, (unionProj p.1 α ∪ unionProj p.2 α))) :=
          lintegral_mono hpt_all
        _ = _ := lintegral_add_left (measurable_volume_unionProj F_rem) _
    _ = (∫⁻ α in I, MeasureTheory.volume (unionProj F_rem α)) +
          ((∫⁻ α in I, MeasureTheory.volume (⋃ p ∈ pairs, (unionProj p.1 α ∪ unionProj p.2 α))) +
            ENNReal.ofReal (pairs.map saving).sum) := by rw [add_assoc]
    _ ≤ (F_rem.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum +
          (pairs.map fun p =>
            (p.1.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum +
            (p.2.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum).sum :=
      add_le_add (lintegral_unionProj_le I F_rem) hmain
    _ ≤ _ := hbudget

/-- Helper: splitting `∫⁻` over `[0, π]` across a list of pairwise-disjoint measurable subsets
and their complement preserves the sum of segment projection integrals. -/
private lemma lintegral_disjoint_sets_waste {F_in : List Seg}
    (Js : List (Set ℝ × ℝ))
    (hmeas : ∀ J ∈ Js, MeasurableSet J.1)
    (hsub : ∀ J ∈ Js, J.1 ⊆ Set.Icc (0 : ℝ) Real.pi)
    (hdisj : Js.Pairwise fun J₁ J₂ => Disjoint J₁.1 J₂.1)
    (hnn : ∀ J ∈ Js, 0 ≤ J.2)
    (hJ : ∀ J ∈ Js,
      (∫⁻ α in J.1, MeasureTheory.volume (unionProj F_in α)) + ENNReal.ofReal J.2 ≤
        (F_in.map fun s => ∫⁻ α in J.1, ENNReal.ofReal (s.projLen α)).sum) :
    (∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (unionProj F_in α)) +
        ENNReal.ofReal (Js.map Prod.snd).sum ≤
      ENNReal.ofReal (2 * totalLen F_in) := by
  -- Prove by induction on Js that on U := ⋃ J ∈ Js, J.1,
  -- (∫⁻ U volume) + ofReal (sum Js.snd) ≤ sum_s ∫⁻ U projLen
  have hU_bound : ∀ L : List (Set ℝ × ℝ),
      (∀ J ∈ L, MeasurableSet J.1) →
      (L.Pairwise fun J₁ J₂ => Disjoint J₁.1 J₂.1) →
      (∀ J ∈ L, 0 ≤ J.2) →
      (∀ J ∈ L,
        (∫⁻ α in J.1, MeasureTheory.volume (unionProj F_in α)) + ENNReal.ofReal J.2 ≤
          (F_in.map fun s => ∫⁻ α in J.1, ENNReal.ofReal (s.projLen α)).sum) →
      (∫⁻ α in (⋃ J ∈ L, J.1), MeasureTheory.volume (unionProj F_in α)) +
          ENNReal.ofReal (L.map Prod.snd).sum ≤
        (F_in.map fun s => ∫⁻ α in (⋃ J ∈ L, J.1), ENNReal.ofReal (s.projLen α)).sum := fun L => by
    induction L with
    | nil =>
      intro _ _ _ _
      simp only [List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty, Measure.restrict_empty,
        lintegral_zero_measure, List.map_nil, List.sum_nil, ENNReal.ofReal_zero, add_zero]
      exact bot_le
    | cons J tl ih =>
      intro hm hd hnn' hJ'
      rw [List.pairwise_cons] at hd
      have hU_meas : MeasurableSet (⋃ K ∈ tl, K.1) := by
        have : (⋃ K ∈ tl, K.1) = ⋃ i : Fin tl.length, (tl.get i).1 := by
          ext x; simp [List.mem_iff_get]
        rw [this]
        exact MeasurableSet.iUnion fun i => hm _ (List.mem_cons_of_mem J (List.get_mem tl i))
      have hdisj_J : Disjoint J.1 (⋃ K ∈ tl, K.1) :=
        Set.disjoint_iUnion₂_right.mpr fun K hK => hd.1 K hK
      have hset : (⋃ K ∈ (J :: tl), K.1) = J.1 ∪ ⋃ K ∈ tl, K.1 := by ext x; simp
      have hih := ih (fun K hK => hm K (List.mem_cons_of_mem J hK)) hd.2
        (fun K hK => hnn' K (List.mem_cons_of_mem J hK))
        (fun K hK => hJ' K (List.mem_cons_of_mem J hK))
      have htl_nn : 0 ≤ (tl.map Prod.snd).sum := List.sum_nonneg fun x hx => by
        obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hx
        exact hnn' K (List.mem_cons_of_mem J hK)
      have hsum_add : ∀ (L : List Seg) (A B : Set ℝ), MeasurableSet B → Disjoint A B →
          (L.map fun s => ∫⁻ α in A ∪ B, ENNReal.ofReal (s.projLen α)).sum =
          (L.map fun s => ∫⁻ α in A, ENNReal.ofReal (s.projLen α)).sum +
          (L.map fun s => ∫⁻ α in B, ENNReal.ofReal (s.projLen α)).sum := fun L A B hB hAB => by
        induction L with
        | nil => simp
        | cons s rest ihr =>
          simp only [List.map_cons, List.sum_cons]
          rw [ihr, lintegral_union hB hAB]
          ac_rfl
      rw [hset, lintegral_union hU_meas hdisj_J, hsum_add F_in J.1 (⋃ K ∈ tl, K.1) hU_meas hdisj_J]
      simp only [List.map_cons, List.sum_cons]
      rw [ENNReal.ofReal_add (hnn' J List.mem_cons_self) htl_nn]
      calc
        ((∫⁻ α in J.1, MeasureTheory.volume (unionProj F_in α)) +
            (∫⁻ α in (⋃ K ∈ tl, K.1), MeasureTheory.volume (unionProj F_in α))) +
          (ENNReal.ofReal J.2 + ENNReal.ofReal (tl.map Prod.snd).sum)
            = ((∫⁻ α in J.1, MeasureTheory.volume (unionProj F_in α)) + ENNReal.ofReal J.2) +
              ((∫⁻ α in (⋃ K ∈ tl, K.1), MeasureTheory.volume (unionProj F_in α)) +
                ENNReal.ofReal (tl.map Prod.snd).sum) := by ac_rfl
        _ ≤ _ := add_le_add (hJ' J List.mem_cons_self) hih
  let U : Set ℝ := ⋃ J ∈ Js, J.1
  have hU_meas : MeasurableSet U := by
    have : U = ⋃ i : Fin Js.length, (Js.get i).1 := by ext x; simp [U, List.mem_iff_get]
    rw [this]; exact MeasurableSet.iUnion fun i => hmeas _ (List.get_mem Js i)
  have hU_sub : U ⊆ Set.Icc (0 : ℝ) Real.pi := Set.iUnion₂_subset hsub
  have hIcc_eq : Set.Icc (0 : ℝ) Real.pi = (Set.Icc (0 : ℝ) Real.pi \ U) ∪ U := by
    rw [Set.sdiff_union_of_subset hU_sub]
  have hdisj_compl : Disjoint (Set.Icc (0 : ℝ) Real.pi \ U) U := disjoint_sdiff_self_left
  have hsum_add_top : ∀ (L : List Seg) (A B : Set ℝ), MeasurableSet B → Disjoint A B →
      (L.map fun s => ∫⁻ α in A ∪ B, ENNReal.ofReal (s.projLen α)).sum =
      (L.map fun s => ∫⁻ α in A, ENNReal.ofReal (s.projLen α)).sum +
      (L.map fun s => ∫⁻ α in B, ENNReal.ofReal (s.projLen α)).sum := fun L A B hB hAB => by
    induction L with
    | nil => simp
    | cons s rest ihr =>
      simp only [List.map_cons, List.sum_cons]
      rw [ihr, lintegral_union hB hAB]
      ac_rfl
  have hsum_split : (F_in.map fun s => ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, ENNReal.ofReal
    (s.projLen α)).sum =
      (F_in.map fun s => ∫⁻ α in (Set.Icc (0 : ℝ) Real.pi \ U), ENNReal.ofReal (s.projLen α)).sum +
      (F_in.map fun s => ∫⁻ α in U, ENNReal.ofReal (s.projLen α)).sum := by
    conv_lhs => rw [hIcc_eq]
    exact hsum_add_top F_in (Set.Icc (0 : ℝ) Real.pi \ U) U hU_meas hdisj_compl
  rw [← sum_lintegral_seg_projLen_Icc F_in, hsum_split]
  conv_lhs => rw [hIcc_eq, lintegral_union hU_meas hdisj_compl]
  rw [add_assoc]
  exact add_le_add (lintegral_unionProj_le _ F_in) (hU_bound Js hmeas hdisj hnn hJ)

/-- **Master Crofton + Exterior Waste + Multi-Interval Crossing Combiner**:
Given an almost-opaque finite segment list `F` for compact `K`, decomposed into `F_in` and `F_out`,
with:
- total projected width integral `∫⁻ [0, π] volume (proj α '' K) ≥ ofReal P_K`,
- exterior waste bound `∫⁻ [0, π] volume (unionProj F_out α ∩ proj α '' K) ≤ ofReal
  (2 * c_out * totalLen F_out)`,
- and pairwise-disjoint measurable angle intervals `Js` inside `[0, π]` with crossing savings `J.2`,
we conclude in `ℝ`:
```
  P_K - Real.pi * η + 2 * (1 - c_out) * totalLen F_out + (Js.map Prod.snd).sum ≤ 2 * totalLen F.
```
-/
theorem crofton_disjoint_intervals_waste {K : Set E2} {F F_in F_out : List Seg}
    {η P_K c_out : ℝ}
    (hop : AlmostOpaque K F η) (hη : 0 ≤ η)
    (hc_out0 : 0 ≤ c_out)
    (hcov : ∀ α, unionProj F α ⊆ unionProj F_in α ∪ unionProj F_out α)
    (hlen : totalLen F_in + totalLen F_out = totalLen F)
    (hPK : ENNReal.ofReal P_K ≤
      ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (proj α '' K))
    (hout : ∫⁻ α in Set.Icc (0 : ℝ) Real.pi,
        MeasureTheory.volume (unionProj F_out α ∩ proj α '' K) ≤
      ENNReal.ofReal (2 * c_out * totalLen F_out))
    (Js : List (Set ℝ × ℝ))
    (hmeas : ∀ J ∈ Js, MeasurableSet J.1)
    (hsub : ∀ J ∈ Js, J.1 ⊆ Set.Icc (0 : ℝ) Real.pi)
    (hdisj : Js.Pairwise fun J₁ J₂ => Disjoint J₁.1 J₂.1)
    (hnn : ∀ J ∈ Js, 0 ≤ J.2)
    (hJ : ∀ J ∈ Js,
      (∫⁻ α in J.1, MeasureTheory.volume (unionProj F_in α)) + ENNReal.ofReal J.2 ≤
        (F_in.map fun s => ∫⁻ α in J.1, ENNReal.ofReal (s.projLen α)).sum) :
    P_K - Real.pi * η + 2 * (1 - c_out) * totalLen F_out + (Js.map Prod.snd).sum ≤
      2 * totalLen F := by
  have hsumJ_nn : 0 ≤ (Js.map Prod.snd).sum := List.sum_nonneg fun x hx => by
    obtain ⟨J, hJmem, rfl⟩ := List.mem_map.mp hx; exact hnn J hJmem
  have hpt_K : ∀ α ∈ Set.Icc (0 : ℝ) Real.pi,
      MeasureTheory.volume (proj α '' K) ≤
        MeasureTheory.volume (unionProj F_in α) +
        MeasureTheory.volume (unionProj F_out α ∩ proj α '' K) +
        ENNReal.ofReal η := fun α _ => by
    calc
      MeasureTheory.volume (proj α '' K)
          ≤ MeasureTheory.volume ((proj α '' K ∩ unionProj F α) ∪ ((proj α '' K) \ unionProj F α))
            :=
        measure_mono fun x hx => by
          by_cases h : x ∈ unionProj F α
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
      _ ≤ MeasureTheory.volume (proj α '' K ∩ unionProj F α) +
            MeasureTheory.volume ((proj α '' K) \ unionProj F α) := measure_union_le _ _
      _ ≤ MeasureTheory.volume (unionProj F_in α ∪ (unionProj F_out α ∩ proj α '' K)) +
            ENNReal.ofReal η := by
        gcongr
        · intro x ⟨hxK, hxF⟩
          rcases hcov α hxF with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨h2, hxK⟩
        · exact hop α
      _ ≤ MeasureTheory.volume (unionProj F_in α) +
            MeasureTheory.volume (unionProj F_out α ∩ proj α '' K) +
            ENNReal.ofReal η := by
        gcongr; exact measure_union_le _ _
  have hK_int : ENNReal.ofReal P_K ≤
      (∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (unionProj F_in α)) +
      (∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (unionProj F_out α ∩ proj α '' K)) +
      ENNReal.ofReal (Real.pi * η) := by
    calc
      ENNReal.ofReal P_K
          ≤ ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (proj α '' K) := hPK
      _ ≤ ∫⁻ α in Set.Icc (0 : ℝ) Real.pi,
            (MeasureTheory.volume (unionProj F_in α) +
             MeasureTheory.volume (unionProj F_out α ∩ proj α '' K) +
             ENNReal.ofReal η) :=
        setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall hpt_K)
      _ = (∫⁻ α in Set.Icc (0 : ℝ) Real.pi,
            (MeasureTheory.volume (unionProj F_in α) +
             MeasureTheory.volume (unionProj F_out α ∩ proj α '' K))) +
          ∫⁻ _ in Set.Icc (0 : ℝ) Real.pi, ENNReal.ofReal η :=
        lintegral_add_right _ measurable_const
      _ = (∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (unionProj F_in α)) +
          (∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (unionProj F_out α ∩ proj α ''
            K)) +
          ENNReal.ofReal (Real.pi * η) := by
        rw [lintegral_add_left (measurable_volume_unionProj F_in), setLIntegral_const,
          Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul hη, mul_comm]
  have hFin_bound := lintegral_disjoint_sets_waste Js hmeas hsub hdisj hnn hJ
  have htotal_enn : ENNReal.ofReal (P_K + (Js.map Prod.snd).sum) ≤
      ENNReal.ofReal (2 * totalLen F_in + 2 * c_out * totalLen F_out + Real.pi * η) := by
    have h1 : ENNReal.ofReal (P_K + (Js.map Prod.snd).sum) ≤
        ENNReal.ofReal P_K + ENNReal.ofReal (Js.map Prod.snd).sum :=
      ENNReal.ofReal_add_le
    calc
      ENNReal.ofReal (P_K + (Js.map Prod.snd).sum)
          ≤ ENNReal.ofReal P_K + ENNReal.ofReal (Js.map Prod.snd).sum := h1
      _ ≤ ((∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (unionProj F_in α)) +
            (∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (unionProj F_out α ∩ proj α ''
              K)) +
            ENNReal.ofReal (Real.pi * η)) + ENNReal.ofReal (Js.map Prod.snd).sum := by gcongr
      _ = ((∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (unionProj F_in α)) +
            ENNReal.ofReal (Js.map Prod.snd).sum) +
          (∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (unionProj F_out α ∩ proj α ''
            K)) +
          ENNReal.ofReal (Real.pi * η) := by ac_rfl
      _ ≤ ENNReal.ofReal (2 * totalLen F_in) +
          ENNReal.ofReal (2 * c_out * totalLen F_out) +
          ENNReal.ofReal (Real.pi * η) := by gcongr
      _ = ENNReal.ofReal (2 * totalLen F_in + 2 * c_out * totalLen F_out + Real.pi * η) := by
        rw [← ENNReal.ofReal_add (by linarith [totalLen_nonneg F_in])
              (by positivity [totalLen_nonneg F_out]),
            ← ENNReal.ofReal_add (by nlinarith [totalLen_nonneg F_in, totalLen_nonneg F_out])
              (mul_nonneg Real.pi_pos.le hη)]
  have hrhs_nn : 0 ≤ 2 * totalLen F_in + 2 * c_out * totalLen F_out + Real.pi * η := by
    have h1 := totalLen_nonneg F_in
    have h2 := totalLen_nonneg F_out
    have h3 : 0 ≤ 2 * c_out * totalLen F_out := by positivity
    have h4 : 0 ≤ Real.pi * η := mul_nonneg Real.pi_pos.le hη
    linarith
  have hreal := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp htotal_enn
  linarith

end PlanarOpaqueSets
