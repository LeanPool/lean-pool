/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! # Finite probability quantities on rectangle paths -/

@[expose] public section

noncomputable section

open Finset

namespace Halving
namespace Rectangles

section

variable {Ω : Type*} [Fintype Ω] {K : Type*} [DecidableEq K]

open scoped Classical in
/-- The sum over `ω ∈ univ.filter (fun ω => f ω = a)` of `μ ω`. -/
def massOf (μ : Ω → ℝ) (f : Ω → K) (a : K) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => f ω = a), μ ω

end

section

variable (δK : ℝ) (R : ℕ)

open scoped Classical in
/-- The dh given by `δK / 2 ^ h`. -/
def Dh (h : ℕ) : ℝ := δK / 2 ^ h

open scoped Classical in
/-- The sum over `h ∈ range R` of `1 / Dh δK h`. -/
def Zsc : ℝ := ∑ h ∈ range R, 1 / Dh δK h

open scoped Classical in
/-- The pr d given by `1 / (Zsc δK R * Dh δK h)`. -/
def prD (h : ℕ) : ℝ := 1 / (Zsc δK R * Dh δK h)

open scoped Classical in
/-- The dbar given by `R / Zsc δK R`. -/
def Dbar : ℝ := R / Zsc δK R

end

open scoped Classical in
/--
The dyadic cell given by `(⌊(2 : ℝ) ^ j * (p.1 - ox) / wx⌋, ⌊(2 : ℝ) ^ j * ((p.2 - s * p.1) -
oy) / wy⌋)`.
-/
def dyadicCell (s ox oy wx wy : ℝ) (j : ℕ) (p : ℝ × ℝ) : ℤ × ℤ :=
  (⌊(2 : ℝ) ^ j * (p.1 - ox) / wx⌋, ⌊(2 : ℝ) ^ j * ((p.2 - s * p.1) - oy) / wy⌋)

section Atoms

variable {Ω : Type*} [Fintype Ω] {K K' : Type*} [DecidableEq K] [DecidableEq K']

open scoped Classical in
/-- The atom mass given by `massOf μ f (f ω)`. -/
noncomputable def atomMass (μ : Ω → ℝ) (f : Ω → K) (ω : Ω) : ℝ := massOf μ f (f ω)

open scoped Classical in
/-- The uniform condition `∀ ω ω', f ω = f ω' → g ω = g ω'`. -/
def Coarser (f : Ω → K) (g : Ω → K') : Prop := ∀ ω ω', f ω = f ω' → g ω = g ω'

variable {μ : Ω → ℝ}

open scoped Classical in
theorem massOf_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → K) (a : K) : 0 ≤ massOf μ f a :=
  sum_nonneg fun ω _ => hμ ω

open scoped Classical in
theorem atomMass_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → K) (ω : Ω) : 0 ≤ atomMass μ f ω :=
  massOf_nonneg hμ f _

open scoped Classical in
theorem le_atomMass (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → K) (ω : Ω) : μ ω ≤ atomMass μ f ω := by
  unfold atomMass massOf
  exact single_le_sum (f := μ) (fun ω' _ => hμ ω') (by simp)

open scoped Classical in
theorem atomMass_pos (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → K) {ω : Ω} (hω : 0 < μ ω) :
    0 < atomMass μ f ω :=
  lt_of_lt_of_le hω (le_atomMass hμ f ω)
open scoped Classical in
theorem atomMass_congr {f : Ω → K} {ω ω' : Ω} (h : f ω = f ω') :
    atomMass μ f ω = atomMass μ f ω' := by
  unfold atomMass; rw [h]

open scoped Classical in
theorem atomMass_le_of_coarser (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → K} {g : Ω → K'}
    (hfg : Coarser f g) (ω : Ω) : atomMass μ f ω ≤ atomMass μ g ω := by
  unfold atomMass massOf
  apply sum_le_sum_of_subset_of_nonneg
  · intro ω' hω'
    simp only [mem_filter, mem_univ, true_and] at hω' ⊢
    exact hfg _ _ hω'
  · intro ω' _ _; exact hμ ω'

open scoped Classical in
theorem atomMass_of_const {f : Ω → K} (hf : ∀ ω ω', f ω = f ω') (ω : Ω) :
    atomMass μ f ω = ∑ ω, μ ω := by
  unfold atomMass massOf
  rw [filter_true_of_mem (fun ω' _ => hf ω' ω)]

open scoped Classical in
theorem sum_massOf_eq (f : Ω → K) (T : Finset K) :
    ∑ a ∈ T, massOf μ f a = ∑ ω ∈ univ.filter (fun ω => f ω ∈ T), μ ω := by
  unfold massOf
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun ω => f ω ∈ T)) (t := T) (g := f)
    (fun ω hω => (mem_filter.1 hω).2) μ]
  apply sum_congr rfl
  intro a ha
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨by rw [h]; exact ha, h⟩, fun h => h.2⟩

open scoped Classical in
theorem sum_massOf_image_le (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → K} {g : Ω → K'} (hfg : Coarser f g)
    (s : Finset Ω) (ω₀ : Ω) (hs : ∀ ω ∈ s, g ω = g ω₀) :
    ∑ a ∈ s.image f, massOf μ f a ≤ atomMass μ g ω₀ := by
  rw [sum_massOf_eq]
  unfold atomMass massOf
  apply sum_le_sum_of_subset_of_nonneg
  · intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_image] at hω ⊢
    obtain ⟨ω', hω's, hω'⟩ := hω
    rw [hfg ω ω' hω'.symm]
    exact hs ω' hω's
  · intro ω _ _; exact hμ ω

open scoped Classical in
theorem sum_div_atomMass_le_reps (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → K) (s : Finset Ω) (h : Ω → ℝ)
    (hh : ∀ ω, 0 ≤ h ω) (hhf : ∀ ω ω', f ω = f ω' → h ω = h ω') :
    ∃ R ⊆ s, Set.InjOn f R ∧ ∑ ω ∈ s, μ ω * h ω / atomMass μ f ω ≤ ∑ ω ∈ R, h ω := by
  classical
  rcases s.eq_empty_or_nonempty with hs | ⟨ω₀, _⟩
  · exact ⟨∅, empty_subset _, by simp, by simp [hs]⟩
  have : Nonempty Ω := ⟨ω₀⟩
  have hrep : ∀ a ∈ s.image f, ∃ ω ∈ s, f ω = a := fun a ha => by simpa using ha
  choose! rep hrep_mem hrep_eq using hrep
  refine ⟨(s.image f).image rep, ?_, ?_, ?_⟩
  · intro ω hω
    simp only [mem_image] at hω
    obtain ⟨a, ha, rfl⟩ := hω
    exact hrep_mem a (mem_image.2 ha)
  · intro ω₁ h₁ ω₂ h₂ heq
    rw [mem_coe, mem_image] at h₁ h₂
    obtain ⟨a₁, ha₁, rfl⟩ := h₁
    obtain ⟨a₂, ha₂, rfl⟩ := h₂
    rw [hrep_eq a₁ ha₁, hrep_eq a₂ ha₂] at heq
    rw [heq]
  · have hinj : Set.InjOn rep (s.image f : Set K) := by
      intro a₁ ha₁ a₂ ha₂ heq
      have := congrArg f heq
      rwa [hrep_eq a₁ ha₁, hrep_eq a₂ ha₂] at this
    rw [sum_image hinj]
    rw [← sum_fiberwise_of_maps_to (g := f) (t := s.image f) (fun ω hω => mem_image_of_mem f hω)
      (fun ω => μ ω * h ω / atomMass μ f ω)]
    apply sum_le_sum
    intro a ha
    have key : ∀ ω ∈ s.filter (fun ω => f ω = a),
        μ ω * h ω / atomMass μ f ω = μ ω * (h (rep a) / atomMass μ f (rep a)) := by
      intro ω hω
      have hfa : f ω = f (rep a) := by rw [(mem_filter.1 hω).2, hrep_eq a ha]
      rw [hhf _ _ hfa, atomMass_congr hfa]
      ring
    rw [sum_congr rfl key, ← sum_mul]
    have hsub : ∑ ω ∈ s.filter (fun ω => f ω = a), μ ω ≤ atomMass μ f (rep a) := by
      unfold atomMass massOf
      apply sum_le_sum_of_subset_of_nonneg
      · intro ω hω
        simp only [mem_filter, mem_univ, true_and] at hω ⊢
        rw [hω.2, hrep_eq a ha]
      · intro ω _ _; exact hμ ω
    rcases (atomMass_nonneg hμ f (rep a)).eq_or_lt with hA | hA
    · rw [← hA, div_zero, mul_zero]; exact hh _
    · calc (∑ ω ∈ s.filter (fun ω => f ω = a), μ ω) * (h (rep a) / atomMass μ f (rep a))
          ≤ atomMass μ f (rep a) * (h (rep a) / atomMass μ f (rep a)) :=
            mul_le_mul_of_nonneg_right hsub (div_nonneg (hh _) hA.le)
        _ = h (rep a) := by field_simp

open scoped Classical in
theorem sum_filter_le_of_imp (hμ : ∀ ω, 0 ≤ μ ω) (A B : Ω → Prop) [DecidablePred A]
    [DecidablePred B] (hAB : ∀ ω, 0 < μ ω → A ω → B ω) :
    ∑ ω ∈ univ.filter A, μ ω ≤ ∑ ω ∈ univ.filter B, μ ω := by
  rw [sum_filter, sum_filter]
  apply sum_le_sum
  intro ω _
  by_cases hA : A ω
  · rcases (hμ ω).eq_or_lt with h0 | hpos
    · rw [ite_eq_left hA, ← h0]; split_ifs <;> simp
    · rw [ite_eq_left hA, ite_eq_left (hAB ω hpos hA)]
  · rw [ite_eq_right hA]; split_ifs <;> simp [hμ ω]

open scoped Classical in
theorem sum_filter_le_add (hμ : ∀ ω, 0 ≤ μ ω) (A B C : Ω → Prop) [DecidablePred A]
    [DecidablePred B] [DecidablePred C] (h : ∀ ω, A ω → B ω ∨ C ω) :
    ∑ ω ∈ univ.filter A, μ ω ≤ ∑ ω ∈ univ.filter B, μ ω + ∑ ω ∈ univ.filter C, μ ω := by
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro ω _
  by_cases hA : A ω
  · rcases h ω hA with hB | hC
    · rw [ite_eq_left hA, ite_eq_left hB]; split_ifs <;> simp [hμ ω]
    · rw [ite_eq_left hA, ite_eq_left hC]; split_ifs <;> simp [hμ ω]
  · rw [ite_eq_right hA]; split_ifs <;> simp [hμ ω]

open scoped Classical in
theorem markov (hμ : ∀ ω, 0 ≤ μ ω) (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω) (c : ℝ) (hc : 0 < c)
    (A : Ω → Prop) [DecidablePred A] (hA : ∀ ω, 0 < μ ω → A ω → c ≤ ρ ω) :
    ∑ ω ∈ univ.filter A, μ ω ≤ (∑ ω, μ ω * ρ ω) / c := by
  rw [le_div_iff₀ hc, sum_mul]
  calc ∑ ω ∈ univ.filter A, μ ω * c ≤ ∑ ω ∈ univ.filter A, μ ω * ρ ω := by
        apply sum_le_sum
        intro ω hω
        rcases (hμ ω).eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left (hA ω hpos (mem_filter.1 hω).2) (hμ ω)
    _ ≤ ∑ ω, μ ω * ρ ω :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun ω _ _ => mul_nonneg (hμ ω) (hρ ω))

end Atoms

open scoped Classical in
/-- The filt data used by `Rectangles`, carrying `μ`, `nonneg`, `total`, `obs`, `obs_zero`. -/
structure Filt (Ω : Type*) [Fintype Ω] (K : Type*) where
  /-- The mass assigned to each sample. -/
  μ : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ μ ω
  total : ∑ ω, μ ω = 1
  /-- The obs component of `Filt`, of type `ℕ → Ω → K`. -/
  obs : ℕ → Ω → K
  obs_zero : ∀ ω ω', obs 0 ω = obs 0 ω'
  obs_succ : ∀ k ω ω', obs (k + 1) ω = obs (k + 1) ω' → obs k ω = obs k ω'

namespace Filt

variable {Ω : Type*} [Fintype Ω] {K : Type*} [DecidableEq K] (F : Filt Ω K)

open scoped Classical in
/-- The atom mass given by `atomMass F.μ (F.obs k) ω`. -/
noncomputable def am (k : ℕ) (ω : Ω) : ℝ := atomMass F.μ (F.obs k) ω

open scoped Classical in
/-- The cond given by `F.am (k + 1) ω / F.am k ω`. -/
noncomputable def cond (k : ℕ) (ω : Ω) : ℝ := F.am (k + 1) ω / F.am k ω

open scoped Classical in
/-- The info given by `-Real.logb 2 (F.cond k ω)`. -/
noncomputable def info (k : ℕ) (ω : Ω) : ℝ := -Real.logb 2 (F.cond k ω)

open scoped Classical in
/-- The sum defining the node sum in the filt calculation. -/
noncomputable def nodeSum (k : ℕ) (w : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ ω' ∈ univ.filter (fun ω' => F.obs k ω' = F.obs k ω), F.μ ω' * w ω' / F.am (k + 1) ω'

omit [DecidableEq K] in
open scoped Classical in
theorem obs_le {j k : ℕ} (hjk : j ≤ k) {ω ω' : Ω} (h : F.obs k ω = F.obs k ω') :
    F.obs j ω = F.obs j ω' := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih (F.obs_succ k ω ω' h)

open scoped Classical in
theorem am_zero (ω : Ω) : F.am 0 ω = 1 := by
  unfold am; rw [atomMass_of_const F.obs_zero, F.total]

open scoped Classical in
theorem am_nonneg (k : ℕ) (ω : Ω) : 0 ≤ F.am k ω := atomMass_nonneg F.nonneg _ _

open scoped Classical in
theorem am_pos (k : ℕ) {ω : Ω} (hω : 0 < F.μ ω) : 0 < F.am k ω := atomMass_pos F.nonneg _ hω
open scoped Classical in
theorem am_congr (k : ℕ) {ω ω' : Ω} (h : F.obs k ω = F.obs k ω') : F.am k ω = F.am k ω' :=
  atomMass_congr h
open scoped Classical in
theorem am_anti {j k : ℕ} (hjk : j ≤ k) (ω : Ω) : F.am k ω ≤ F.am j ω :=
  atomMass_le_of_coarser F.nonneg (fun _ _ h => F.obs_le hjk h) ω
open scoped Classical in
theorem cond_pos (k : ℕ) {ω : Ω} (hω : 0 < F.μ ω) : 0 < F.cond k ω :=
  div_pos (F.am_pos _ hω) (F.am_pos _ hω)

open scoped Classical in
theorem cond_le_one (k : ℕ) (ω : Ω) : F.cond k ω ≤ 1 :=
  div_le_one_of_le₀ (F.am_anti (Nat.le_succ k) ω) (F.am_nonneg k ω)

open scoped Classical in
theorem info_nonneg (k : ℕ) {ω : Ω} (hω : 0 < F.μ ω) : 0 ≤ F.info k ω := by
  unfold info
  have := Real.logb_nonpos (b := 2) (by norm_num) (F.cond_pos k hω).le (F.cond_le_one k ω)
  linarith

open scoped Classical in
theorem info_eq (k : ℕ) {ω : Ω} (hω : 0 < F.μ ω) :
    F.info k ω = Real.logb 2 (F.am k ω) - Real.logb 2 (F.am (k + 1) ω) := by
  unfold info cond
  rw [Real.logb_div (F.am_pos _ hω).ne' (F.am_pos _ hω).ne']
  ring

open scoped Classical in
theorem sum_info (n : ℕ) {ω : Ω} (hω : 0 < F.μ ω) :
    ∑ k ∈ range n, F.info k ω = -Real.logb 2 (F.am n ω) := by
  rw [sum_congr rfl (fun k _ => F.info_eq k hω),
    sum_range_sub' (fun k => Real.logb 2 (F.am k ω)) n, F.am_zero, Real.logb_one]
  ring

open scoped Classical in
theorem sum_mul_tower (k : ℕ) (X v : Ω → ℝ)
    (hX : ∀ ω ω', F.obs k ω = F.obs k ω' → X ω = X ω') :
    ∑ ω, F.μ ω * X ω * (F.am k ω * v ω / F.am (k + 1) ω)
      = ∑ ω, F.μ ω * X ω * F.nodeSum k v ω := by
  have hR : ∀ ω, F.μ ω * X ω * F.nodeSum k v ω = ∑ ω', if F.obs k ω' = F.obs k ω then
      F.μ ω * X ω * (F.μ ω' * v ω' / F.am (k + 1) ω') else 0 := by
    intro ω
    rw [nodeSum, sum_filter, mul_sum]
    apply sum_congr rfl
    intro ω' _
    split_ifs <;> simp
  rw [sum_congr rfl (fun ω _ => hR ω), sum_comm]
  apply sum_congr rfl
  intro ω' _
  have h1 : ∀ ω, (if F.obs k ω' = F.obs k ω then
      F.μ ω * X ω * (F.μ ω' * v ω' / F.am (k + 1) ω') else 0)
      = (if F.obs k ω = F.obs k ω' then F.μ ω else 0) *
          (X ω' * (F.μ ω' * v ω' / F.am (k + 1) ω')) := by
    intro ω
    by_cases h : F.obs k ω = F.obs k ω'
    · rw [ite_eq_left h.symm, ite_eq_left h, hX ω ω' h]; ring
    · rw [ite_eq_right (fun h' => h h'.symm), ite_eq_right h, zero_mul]
  rw [sum_congr rfl (fun ω _ => h1 ω), ← sum_mul, ← sum_filter]
  have hA : ∑ ω ∈ univ.filter (fun ω => F.obs k ω = F.obs k ω'), F.μ ω = F.am k ω' := rfl
  rw [hA]
  ring

open scoped Classical in
/-- The weights data used by `Filt`, carrying `w`, `nonneg`, `meas`, `node`. -/
structure Weights where
  /-- The `w` component of `Weights`, of type `ℕ → Ω → ℝ`. -/
  w : ℕ → Ω → ℝ
  nonneg : ∀ k ω, 0 ≤ w k ω
  meas : ∀ k ω ω', F.obs (k + 1) ω = F.obs (k + 1) ω' → w k ω = w k ω'
  node : ∀ k ω, F.nodeSum k (w k) ω ≤ 1

open scoped Classical in
theorem nodeSum_cond_le_one (k : ℕ) (ω : Ω) : F.nodeSum k (F.cond k) ω ≤ 1 := by
  unfold nodeSum
  have hterm : ∀ ω' ∈ univ.filter (fun ω' => F.obs k ω' = F.obs k ω),
      F.μ ω' * F.cond k ω' / F.am (k + 1) ω' ≤ F.μ ω' / F.am k ω := by
    intro ω' hω'
    have hk : F.am k ω' = F.am k ω := F.am_congr k (mem_filter.1 hω').2
    rcases (F.nonneg ω').eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [cond, ← hk]
      have h1 := F.am_pos (k + 1) hpos
      have h2 := F.am_pos k hpos
      rw [le_iff_eq_or_lt]; left; field_simp
  calc _ ≤ ∑ ω' ∈ univ.filter (fun ω' => F.obs k ω' = F.obs k ω), F.μ ω' / F.am k ω :=
        sum_le_sum hterm
    _ = F.am k ω / F.am k ω := by rw [← sum_div]; rfl
    _ ≤ 1 := div_le_one_of_le₀ le_rfl (F.am_nonneg k ω)

open scoped Classical in
theorem cond_meas (k : ℕ) (ω ω' : Ω) (h : F.obs (k + 1) ω = F.obs (k + 1) ω') :
    F.cond k ω = F.cond k ω' := by
  unfold cond
  rw [F.am_congr (k + 1) h, F.am_congr k (F.obs_succ k ω ω' h)]

open scoped Classical in
/-- The mixing weights data in the filt construction. -/
noncomputable def mixWeights (p : ℕ → Prop) [DecidablePred p] (w : ℕ → Ω → ℝ)
    (hw0 : ∀ k, p k → ∀ ω, 0 ≤ w k ω)
    (hwm : ∀ k, p k → ∀ ω ω', F.obs (k + 1) ω = F.obs (k + 1) ω' → w k ω = w k ω')
    (hwn : ∀ k, p k → ∀ ω, F.nodeSum k (w k) ω ≤ 1) : F.Weights where
  w k := if p k then w k else F.cond k
  nonneg k ω := by
    split_ifs with h
    · exact hw0 k h ω
    · exact div_nonneg (F.am_nonneg _ _) (F.am_nonneg _ _)
  meas k ω ω' hh := by
    split_ifs with h
    · exact hwm k h ω ω' hh
    · exact F.cond_meas k ω ω' hh
  node k ω := by
    split_ifs with h
    · exact hwn k h ω
    · exact F.nodeSum_cond_le_one k ω

open scoped Classical in
theorem prod_meas (W : F.Weights) (n : ℕ) (ω ω' : Ω) (h : F.obs n ω = F.obs n ω') :
    ∏ k ∈ range n, W.w k ω = ∏ k ∈ range n, W.w k ω' := by
  apply prod_congr rfl
  intro k hk
  exact W.meas k ω ω' (F.obs_le (Nat.succ_le_of_lt (mem_range.1 hk)) h)

open scoped Classical in
theorem lr_expect (W : F.Weights) (n : ℕ) :
    ∑ ω, F.μ ω * ((∏ k ∈ range n, W.w k ω) / F.am n ω) ≤ 1 := by
  induction n with
  | zero => simp [am_zero, F.total]
  | succ n ih =>
    set X : Ω → ℝ := fun ω => (∏ k ∈ range n, W.w k ω) / F.am n ω with hXdef
    have hsplit : ∀ ω, F.μ ω * ((∏ k ∈ range (n + 1), W.w k ω) / F.am (n + 1) ω)
        = F.μ ω * X ω * (F.am n ω * W.w n ω / F.am (n + 1) ω) := by
      intro ω
      rcases (F.nonneg ω).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have h1 := F.am_pos n hpos
        have h2 := F.am_pos (n + 1) hpos
        rw [prod_range_succ, hXdef]
        field_simp
    have hXm : ∀ ω ω', F.obs n ω = F.obs n ω' → X ω = X ω' := by
      intro ω ω' h
      simp only [hXdef]
      rw [F.prod_meas W n ω ω' h, F.am_congr n h]
    have hX0 : ∀ ω, 0 ≤ X ω := fun ω =>
      div_nonneg (prod_nonneg fun k _ => W.nonneg k ω) (F.am_nonneg n ω)
    rw [sum_congr rfl (fun ω _ => hsplit ω), F.sum_mul_tower n X (W.w n) hXm]
    calc ∑ ω, F.μ ω * X ω * F.nodeSum n (W.w n) ω ≤ ∑ ω, F.μ ω * X ω * 1 := by
          apply sum_le_sum
          intro ω _
          exact mul_le_mul_of_nonneg_left (W.node n ω) (mul_nonneg (F.nonneg ω) (hX0 ω))
      _ = ∑ ω, F.μ ω * X ω := by simp
      _ ≤ 1 := ih

open scoped Classical in
theorem lr_tail (W : F.Weights) (n : ℕ) (s : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => (2 : ℝ) ^ s * F.am n ω < ∏ k ∈ range n, W.w k ω), F.μ ω
      ≤ (2 : ℝ) ^ (-s) := by
  have h2s : (0 : ℝ) < 2 ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have hm := markov F.nonneg (fun ω => (∏ k ∈ range n, W.w k ω) / F.am n ω)
    (fun ω => div_nonneg (prod_nonneg fun k _ => W.nonneg k ω) (F.am_nonneg n ω))
    ((2 : ℝ) ^ s) h2s (fun ω => (2 : ℝ) ^ s * F.am n ω < ∏ k ∈ range n, W.w k ω)
    (by
      intro ω hpos hA
      rw [le_div_iff₀ (F.am_pos n hpos)]
      exact hA.le)
  calc _ ≤ _ := hm
    _ ≤ 1 / (2 : ℝ) ^ s := div_le_div_of_nonneg_right (F.lr_expect W n) h2s.le
    _ = (2 : ℝ) ^ (-s) := by rw [Real.rpow_neg (by norm_num), one_div]

open scoped Classical in
theorem sum_logb_ratio (W : F.Weights) (n : ℕ) {ω : Ω} (hω : 0 < F.μ ω)
    (hpos : ∀ k, 0 < W.w k ω) :
    ∑ k ∈ range n, Real.logb 2 (W.w k ω / F.cond k ω)
      = Real.logb 2 ((∏ k ∈ range n, W.w k ω) / F.am n ω) := by
  have h1 : ∀ k ∈ range n, Real.logb 2 (W.w k ω / F.cond k ω)
      = Real.logb 2 (W.w k ω) + F.info k ω := by
    intro k _
    rw [Real.logb_div (hpos k).ne' (F.cond_pos k hω).ne', info]; ring
  rw [sum_congr rfl h1, sum_add_distrib, F.sum_info n hω,
    Real.logb_div (prod_pos fun k _ => hpos k).ne' (F.am_pos n hω).ne',
    Real.logb_prod _ _ (fun k _ => (hpos k).ne')]
  ring

open scoped Classical in
theorem lr_tail_log (W : F.Weights) (hpos : ∀ k ω, 0 < F.μ ω → 0 < W.w k ω) (n : ℕ) (s : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => s < ∑ k ∈ range n, Real.logb 2 (W.w k ω / F.cond k ω)), F.μ ω
      ≤ (2 : ℝ) ^ (-s) := by
  refine le_trans (sum_filter_le_of_imp F.nonneg _
    (fun ω => (2 : ℝ) ^ s * F.am n ω < ∏ k ∈ range n, W.w k ω) ?_) (F.lr_tail W n s)
  intro ω hω h
  rw [F.sum_logb_ratio W n hω (fun k => hpos k ω hω)] at h
  have hA := F.am_pos n hω
  have hP : 0 < ∏ k ∈ range n, W.w k ω := prod_pos fun k _ => hpos k ω hω
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (div_pos hP hA), lt_div_iff₀ hA] at h
  exact h
open scoped Classical in
theorem lr_expect_log (W : F.Weights) (hμ : ∀ ω, 0 < F.μ ω) (hpos : ∀ k ω, 0 < W.w k ω)
    (n : ℕ) : ∑ ω, F.μ ω * ∑ k ∈ range n, Real.logb 2 (W.w k ω / F.cond k ω) ≤ 0 := by
  set ρ : Ω → ℝ := fun ω => (∏ k ∈ range n, W.w k ω) / F.am n ω
  have hρ : ∀ ω, 0 < ρ ω := fun ω => div_pos (prod_pos fun k _ => hpos k ω) (F.am_pos n (hμ ω))
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ ω, F.μ ω * ∑ k ∈ range n, Real.logb 2 (W.w k ω / F.cond k ω)
      ≤ F.μ ω * ((ρ ω - 1) / Real.log 2) := by
    intro ω
    rw [F.sum_logb_ratio W n (hμ ω) (fun k => hpos k ω)]
    apply mul_le_mul_of_nonneg_left _ (F.nonneg ω)
    rw [Real.logb, div_le_div_iff_of_pos_right hlog2]
    exact Real.log_le_sub_one_of_pos (hρ ω)
  calc _ ≤ ∑ ω, F.μ ω * ((ρ ω - 1) / Real.log 2) := sum_le_sum fun ω _ => hterm ω
    _ = ((∑ ω, F.μ ω * ρ ω) - ∑ ω, F.μ ω) / Real.log 2 := by
        rw [← sum_sub_distrib, sum_div]
        apply sum_congr rfl; intro ω _; ring
    _ ≤ 0 := by
        rw [F.total]
        apply div_nonpos_of_nonpos_of_nonneg _ hlog2.le
        linarith [F.lr_expect W n]

open scoped Classical in
theorem step_ratio_expect (k : ℕ) (w : Ω → ℝ) (hwn : ∀ ω, F.nodeSum k w ω ≤ 1) :
    ∑ ω, F.μ ω * (w ω / F.cond k ω) ≤ 1 := by
  have hsplit : ∀ ω, F.μ ω * (w ω / F.cond k ω)
      = F.μ ω * 1 * (F.am k ω * w ω / F.am (k + 1) ω) := by
    intro ω
    rcases (F.nonneg ω).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have h1 := F.am_pos k hpos
      have h2 := F.am_pos (k + 1) hpos
      rw [cond]; field_simp
  rw [sum_congr rfl (fun ω _ => hsplit ω), F.sum_mul_tower k (fun _ => 1) w (fun _ _ _ => rfl)]
  calc ∑ ω, F.μ ω * 1 * F.nodeSum k w ω ≤ ∑ ω, F.μ ω := by
        apply sum_le_sum; intro ω _
        rw [mul_one]
        calc F.μ ω * F.nodeSum k w ω ≤ F.μ ω * 1 :=
              mul_le_mul_of_nonneg_left (hwn ω) (F.nonneg ω)
          _ = F.μ ω := mul_one _
    _ = 1 := F.total

open scoped Classical in
theorem max_zero_le_rpow_div (x : ℝ) : max x 0 ≤ (2 : ℝ) ^ x / Real.log 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ x / Real.log 2 :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) x) hlog2
  apply max_le _ hpos.le
  rw [le_div_iff₀ hlog2, Real.rpow_def_of_pos (by norm_num)]
  have := Real.add_one_le_exp (Real.log 2 * x)
  nlinarith

open scoped Classical in
theorem step_posPart_expect (k : ℕ) (w : Ω → ℝ) (hμ : ∀ ω, 0 < F.μ ω) (hw : ∀ ω, 0 < w ω)
    (hwn : ∀ ω, F.nodeSum k w ω ≤ 1) :
    ∑ ω, F.μ ω * max (Real.logb 2 (w ω / F.cond k ω)) 0 ≤ 1 / Real.log 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  calc ∑ ω, F.μ ω * max (Real.logb 2 (w ω / F.cond k ω)) 0
        ≤ ∑ ω, F.μ ω * ((w ω / F.cond k ω) / Real.log 2) := by
          apply sum_le_sum; intro ω _
          apply mul_le_mul_of_nonneg_left _ (F.nonneg ω)
          have h := max_zero_le_rpow_div (Real.logb 2 (w ω / F.cond k ω))
          rwa [Real.rpow_logb (by norm_num) (by norm_num)
            (div_pos (hw ω) (F.cond_pos k (hμ ω)))] at h
    _ = (∑ ω, F.μ ω * (w ω / F.cond k ω)) / Real.log 2 := by
          rw [sum_div]; apply sum_congr rfl; intro ω _; ring
    _ ≤ 1 / Real.log 2 :=
          div_le_div_of_nonneg_right (F.step_ratio_expect k w hwn) hlog2.le
end Filt

end Rectangles
end Halving
