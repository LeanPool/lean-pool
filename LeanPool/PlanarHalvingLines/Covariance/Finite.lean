/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

/-! # Mass, averages and divergence on finite samples -/

@[expose] public section

noncomputable section

open Finset

namespace Halving.Covariance

variable {Ω : Type*} [Fintype Ω]

/-- The sum over `ω` of `E.indicator μ ω`. -/
def mass (μ : Ω → ℝ) (E : Set Ω) : ℝ := ∑ ω, E.indicator μ ω

/-- The dcell given by `⌊(2 : ℝ) ^ n * t⌋`. -/
def dcell (n : ℕ) (t : ℝ) : ℤ := ⌊(2 : ℝ) ^ n * t⌋

/-- The dleft given by `(dcell n t : ℝ) / 2 ^ n`. -/
def dleft (n : ℕ) (t : ℝ) : ℝ := (dcell n t : ℝ) / 2 ^ n

/-- The zfun given by `y ω - dleft i (s ω) * x ω`. -/
def Zfun (s x y : Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ := y ω - dleft i (s ω) * x ω

/-- The average given by `(∑ ω, E.indicator μ ω * Φ ω) / mass μ E`. -/
noncomputable def avg (μ : Ω → ℝ) (E : Set Ω) (Φ : Ω → ℝ) : ℝ :=
  (∑ ω, E.indicator μ ω * Φ ω) / mass μ E

/-- The numerical kl used in the covariance estimate. -/
noncomputable def kl {α : Type*} (μ : Ω → ℝ) (X : Ω → α) (E F : Set Ω) : ℝ :=
  avg μ E fun ω => Real.logb 2
    ((mass μ (E ∩ X ⁻¹' {X ω}) / mass μ E) / (mass μ (F ∩ X ⁻¹' {X ω}) / mass μ F))

section Basic
variable {μ : Ω → ℝ}

theorem mass_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (E : Set Ω) : 0 ≤ mass μ E :=
  Finset.sum_nonneg fun ω _ => Set.indicator_nonneg (fun ω _ => hμ ω) ω

theorem mass_mono (hμ : ∀ ω, 0 ≤ μ ω) {E F : Set Ω} (h : E ⊆ F) : mass μ E ≤ mass μ F :=
  Finset.sum_le_sum fun ω _ => Set.indicator_le_indicator_of_subset h (fun ω => hμ ω) ω

theorem le_mass_of_mem (hμ : ∀ ω, 0 ≤ μ ω) {E : Set Ω} {ω : Ω} (hω : ω ∈ E) :
    μ ω ≤ mass μ E := by
  unfold mass
  have := Finset.single_le_sum (f := fun ω => E.indicator μ ω)
    (fun ω _ => Set.indicator_nonneg (fun ω _ => hμ ω) ω) (Finset.mem_univ ω)
  simpa [Set.indicator_of_mem hω] using this

theorem mass_pos_of_mem (hμ : ∀ ω, 0 ≤ μ ω) {E : Set Ω} {ω : Ω} (hω : ω ∈ E) (h : μ ω ≠ 0) :
    0 < mass μ E :=
  lt_of_lt_of_le (lt_of_le_of_ne (hμ ω) (Ne.symm h)) (le_mass_of_mem hμ hω)

theorem exists_of_mass_ne_zero {E : Set Ω} (h : mass μ E ≠ 0) : ∃ ω ∈ E, μ ω ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  unfold mass
  refine Finset.sum_eq_zero fun ω _ => ?_
  by_cases hω : ω ∈ E
  · rw [Set.indicator_of_mem hω, hc ω hω]
  · rw [Set.indicator_of_notMem hω]

theorem eq_zero_of_mass_eq_zero (hμ : ∀ ω, 0 ≤ μ ω) {E : Set Ω} (h : mass μ E = 0) {ω : Ω}
    (hω : ω ∈ E) : μ ω = 0 := by
  by_contra hc
  exact (mass_pos_of_mem hμ hω hc).ne' h

theorem avg_congr {E : Set Ω} {Φ Ψ : Ω → ℝ} (h : ∀ ω ∈ E, μ ω ≠ 0 → Φ ω = Ψ ω) :
    avg μ E Φ = avg μ E Ψ := by
  unfold avg
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : ω ∈ E
  · by_cases h0 : μ ω = 0
    · simp [Set.indicator_of_mem hω, h0]
    · rw [h ω hω h0]
  · simp [Set.indicator_of_notMem hω]

theorem avg_mono (hμ : ∀ ω, 0 ≤ μ ω) {E : Set Ω} {Φ Ψ : Ω → ℝ}
    (h : ∀ ω ∈ E, μ ω ≠ 0 → Φ ω ≤ Ψ ω) : avg μ E Φ ≤ avg μ E Ψ := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (mass_nonneg hμ E)
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hω : ω ∈ E
  · rw [Set.indicator_of_mem hω]
    by_cases h0 : μ ω = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (h ω hω h0) (hμ ω)
  · simp [Set.indicator_of_notMem hω]

theorem avg_const {E : Set Ω} (hE : mass μ E ≠ 0) (c : ℝ) : avg μ E (fun _ => c) = c := by
  unfold avg
  rw [← Finset.sum_mul]
  change mass μ E * c / mass μ E = c
  field_simp

theorem avg_zero (E : Set Ω) : avg μ E (fun _ => 0) = 0 := by
  simp [avg]

theorem avg_add (E : Set Ω) (Φ Ψ : Ω → ℝ) :
    avg μ E (fun ω => Φ ω + Ψ ω) = avg μ E Φ + avg μ E Ψ := by
  unfold avg
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

theorem avg_sub (E : Set Ω) (Φ Ψ : Ω → ℝ) :
    avg μ E (fun ω => Φ ω - Ψ ω) = avg μ E Φ - avg μ E Ψ := by
  unfold avg
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

theorem avg_const_mul (E : Set Ω) (c : ℝ) (Φ : Ω → ℝ) :
    avg μ E (fun ω => c * Φ ω) = c * avg μ E Φ := by
  unfold avg
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

theorem avg_mul_const (E : Set Ω) (c : ℝ) (Φ : Ω → ℝ) :
    avg μ E (fun ω => Φ ω * c) = avg μ E Φ * c := by
  rw [mul_comm (avg μ E Φ) c, ← avg_const_mul]
  congr 1
  funext ω
  ring

theorem avg_nonneg (hμ : ∀ ω, 0 ≤ μ ω) {E : Set Ω} {Φ : Ω → ℝ}
    (h : ∀ ω ∈ E, μ ω ≠ 0 → 0 ≤ Φ ω) : 0 ≤ avg μ E Φ := by
  have := avg_mono hμ (Φ := fun _ => 0) (Ψ := Φ) h
  rwa [avg_zero] at this

theorem avg_le_of_le (hμ : ∀ ω, 0 ≤ μ ω) {E : Set Ω} {Φ : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ω ∈ E, μ ω ≠ 0 → Φ ω ≤ c) : avg μ E Φ ≤ c := by
  by_cases hE : mass μ E = 0
  · unfold avg; rw [hE, div_zero]; exact hc
  · have := avg_mono hμ (Ψ := fun _ => c) h
    rwa [avg_const hE] at this

theorem abs_avg_le (hμ : ∀ ω, 0 ≤ μ ω) {E : Set Ω} {Φ : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ω ∈ E, μ ω ≠ 0 → |Φ ω| ≤ c) : |avg μ E Φ| ≤ c := by
  rw [abs_le]
  constructor
  · have := avg_le_of_le hμ (Φ := fun ω => -Φ ω) hc fun ω hω h0 => by
      have := h ω hω h0; rw [abs_le] at this; linarith
    have h2 := avg_const_mul (μ := μ) E (-1) Φ
    simp only [neg_mul, one_mul] at h2
    rw [h2] at this
    linarith
  · exact avg_le_of_le hμ hc fun ω hω h0 => (abs_le.1 (h ω hω h0)).2

theorem abs_avg_sub_avg_le (hμ : ∀ ω, 0 ≤ μ ω) {E : Set Ω} {Φ Ψ : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ω ∈ E, μ ω ≠ 0 → |Φ ω - Ψ ω| ≤ c) : |avg μ E Φ - avg μ E Ψ| ≤ c := by
  rw [← avg_sub]
  exact abs_avg_le hμ hc h

theorem abs_avg_sub_avg_le_avg (hμ : ∀ ω, 0 ≤ μ ω) {E : Set Ω} {Φ Ψ e : Ω → ℝ}
    (h : ∀ ω ∈ E, μ ω ≠ 0 → |Φ ω - Ψ ω| ≤ e ω) : |avg μ E Φ - avg μ E Ψ| ≤ avg μ E e := by
  rw [← avg_sub, abs_le]
  constructor
  · have := avg_mono hμ (Φ := fun ω => -e ω) (Ψ := fun ω => Φ ω - Ψ ω) fun ω hω h0 => by
      have := h ω hω h0; rw [abs_le] at this; linarith
    have h2 := avg_const_mul (μ := μ) E (-1) e
    simp only [neg_mul, one_mul] at h2
    rw [h2] at this
    linarith
  · exact avg_mono hμ fun ω hω h0 => (abs_le.1 (h ω hω h0)).2

theorem avg_indicator_one (E A : Set Ω) :
    avg μ E (A.indicator fun _ => 1) = mass μ (E ∩ A) / mass μ E := by
  unfold avg mass
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hE : ω ∈ E <;> by_cases hA : ω ∈ A <;> simp [hE, hA]

end Basic

section Tower

variable {μ : Ω → ℝ}

theorem sum_tower (hμ : ∀ ω, 0 ≤ μ ω) {β : Type*} (κ : Ω → β) (S : Set Ω) (Φ : Ω → ℝ) :
    ∑ ω, S.indicator μ ω * avg μ (S ∩ κ ⁻¹' {κ ω}) Φ = ∑ ω, S.indicator μ ω * Φ ω := by
  unfold avg
  simp_rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  by_cases hS : ω' ∈ S
  · have key : ∀ ω, S.indicator μ ω * ((S ∩ κ ⁻¹' {κ ω}).indicator μ ω' * Φ ω') /
        mass μ (S ∩ κ ⁻¹' {κ ω}) =
        (S ∩ κ ⁻¹' {κ ω'}).indicator μ ω * (μ ω' * Φ ω' / mass μ (S ∩ κ ⁻¹' {κ ω'})) := by
      intro ω
      by_cases hk : κ ω = κ ω'
      · have hset : S ∩ κ ⁻¹' {κ ω} = S ∩ κ ⁻¹' {κ ω'} := by rw [hk]
        rw [hset]
        have h1 : ω' ∈ S ∩ κ ⁻¹' {κ ω'} := ⟨hS, rfl⟩
        rw [Set.indicator_of_mem h1]
        by_cases hω : ω ∈ S
        · have h2 : ω ∈ S ∩ κ ⁻¹' {κ ω'} := ⟨hω, hk⟩
          rw [Set.indicator_of_mem hω, Set.indicator_of_mem h2]
          ring
        · have h2 : ω ∉ S ∩ κ ⁻¹' {κ ω'} := fun h => hω h.1
          rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem h2]
          ring
      · have h1 : ω' ∉ S ∩ κ ⁻¹' {κ ω} := fun h => hk (h.2).symm
        have h2 : ω ∉ S ∩ κ ⁻¹' {κ ω'} := fun h => hk h.2
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
        ring
    rw [Finset.sum_congr rfl fun ω _ => key ω, ← Finset.sum_mul]
    change mass μ (S ∩ κ ⁻¹' {κ ω'}) * (μ ω' * Φ ω' / mass μ (S ∩ κ ⁻¹' {κ ω'})) = _
    rw [Set.indicator_of_mem hS]
    by_cases h0 : mass μ (S ∩ κ ⁻¹' {κ ω'}) = 0
    · have : μ ω' = 0 := eq_zero_of_mass_eq_zero hμ h0 ⟨hS, rfl⟩
      simp [this, h0]
    · field_simp
  · have : ∀ ω, (S ∩ κ ⁻¹' {κ ω}).indicator μ ω' = 0 := fun ω =>
      Set.indicator_of_notMem (fun h : ω' ∈ S ∩ κ ⁻¹' {κ ω} => hS h.1) μ
    simp [this, Set.indicator_of_notMem hS]

theorem avg_tower (hμ : ∀ ω, 0 ≤ μ ω) {β : Type*} (κ : Ω → β) (S : Set Ω) (Φ : Ω → ℝ) :
    avg μ S (fun ω => avg μ (S ∩ κ ⁻¹' {κ ω}) Φ) = avg μ S Φ := by
  unfold avg
  congr 1
  exact sum_tower hμ κ S Φ

end Tower

section Fibres

variable {μ : Ω → ℝ}

theorem mass_eq_sum_fibres {α : Type*} (X : Ω → α) (t : Finset α)
    (ht : ∀ ω, X ω ∈ t) (E : Set Ω) : mass μ E = ∑ x ∈ t, mass μ (E ∩ X ⁻¹' {x}) := by
  classical
  unfold mass
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := t) (g := X) (fun ω _ => ht ω)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hx : X ω = x
  · subst hx
    by_cases hE : ω ∈ E
    · rw [ite_eq_left rfl, Set.indicator_of_mem hE,
        Set.indicator_of_mem (show ω ∈ E ∩ X ⁻¹' {X ω} from ⟨hE, rfl⟩)]
    · rw [ite_eq_left rfl, Set.indicator_of_notMem hE,
        Set.indicator_of_notMem (show ω ∉ E ∩ X ⁻¹' {X ω} from fun h => hE h.1)]
  · rw [ite_eq_right hx, Set.indicator_of_notMem (show ω ∉ E ∩ X ⁻¹' {x} from fun h => hx h.2)]

theorem sum_indicator_comp {α : Type*} [DecidableEq α] (X : Ω → α) (E : Set Ω) (G : α → ℝ) :
    ∑ ω, E.indicator μ ω * G (X ω) = ∑ x ∈ univ.image X, mass μ (E ∩ X ⁻¹' {x}) * G x := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image X) (g := X)
    (fun ω _ => Finset.mem_image_of_mem X (Finset.mem_univ ω))]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold mass
  rw [Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hx : X ω = x
  · subst hx
    by_cases hE : ω ∈ E
    · rw [ite_eq_left rfl, Set.indicator_of_mem hE,
        Set.indicator_of_mem (show ω ∈ E ∩ X ⁻¹' {X ω} from ⟨hE, rfl⟩)]
    · rw [ite_eq_left rfl, Set.indicator_of_notMem hE,
        Set.indicator_of_notMem (show ω ∉ E ∩ X ⁻¹' {X ω} from fun h => hE h.1)]
  · rw [ite_eq_right hx, Set.indicator_of_notMem (show ω ∉ E ∩ X ⁻¹' {x} from fun h => hx h.2)]
    simp

end Fibres

section Pinsker

theorem sq_sqrt_sub_sqrt_le (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : q = 0 → p = 0) :
    (√p - √q) ^ 2 ≤ p * Real.log (p / q) - p + q := by
  rcases hp.eq_or_lt with h | hp'
  · subst h
    simp [Real.sq_sqrt hq]
  · have hq' : 0 < q := by
      rcases hq.eq_or_lt with h | h
      · exact absurd (hpq h.symm) hp'.ne'
      · exact h
    have ha : 0 < √p := Real.sqrt_pos.2 hp'
    have hb : 0 < √q := Real.sqrt_pos.2 hq'
    have hpa : √p ^ 2 = p := Real.sq_sqrt hp
    have hqb : √q ^ 2 = q := Real.sq_sqrt hq
    have hlog : Real.log (p / q) = -(2 * Real.log (√q / √p)) := by
      rw [Real.log_div hp'.ne' hq'.ne', Real.log_div hb.ne' ha.ne', Real.log_sqrt hq,
        Real.log_sqrt hp]
      ring
    have h1 : Real.log (√q / √p) ≤ √q / √p - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    have h3 : √p ^ 2 * (√q / √p - 1) = √p * √q - √p ^ 2 := by
      field_simp
    have h4 : √p ^ 2 * Real.log (√q / √p) ≤ √p ^ 2 * (√q / √p - 1) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [hlog]
    nlinarith [h3, h4]

theorem sum_abs_sub_le_kl {ι : Type*} (I : Finset ι) (p q : ι → ℝ) (hp : ∀ i ∈ I, 0 ≤ p i)
    (hq : ∀ i ∈ I, 0 ≤ q i) (hpq : ∀ i ∈ I, q i = 0 → p i = 0) (hsp : ∑ i ∈ I, p i = 1)
    (hsq : ∑ i ∈ I, q i = 1) :
    0 ≤ ∑ i ∈ I, p i * Real.log (p i / q i) ∧
      ∑ i ∈ I, |p i - q i| ≤ 2 * √(∑ i ∈ I, p i * Real.log (p i / q i)) := by
  set K := ∑ i ∈ I, p i * Real.log (p i / q i) with hK
  have hH : ∑ i ∈ I, (√(p i) - √(q i)) ^ 2 ≤ K := by
    have := Finset.sum_le_sum fun i hi =>
      sq_sqrt_sub_sqrt_le (p i) (q i) (hp i hi) (hq i hi) (hpq i hi)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsp, hsq] at this
    linarith
  have hK0 : 0 ≤ K := le_trans (Finset.sum_nonneg fun i _ => sq_nonneg _) hH
  refine ⟨hK0, ?_⟩
  have hfac : ∀ i ∈ I, |p i - q i| = |√(p i) - √(q i)| * (√(p i) + √(q i)) := by
    intro i hi
    have : p i - q i = (√(p i) - √(q i)) * (√(p i) + √(q i)) := by
      have h1 := Real.sq_sqrt (hp i hi)
      have h2 := Real.sq_sqrt (hq i hi)
      nlinarith
    rw [this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √(p i) + √(q i))]
  rw [Finset.sum_congr rfl hfac]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq I (fun i => |√(p i) - √(q i)|)
    (fun i => √(p i) + √(q i))
  have hB : ∑ i ∈ I, (√(p i) + √(q i)) ^ 2 ≤ 4 := by
    have : ∀ i ∈ I, (√(p i) + √(q i)) ^ 2 ≤ 2 * (p i + q i) := by
      intro i hi
      have h1 := Real.sq_sqrt (hp i hi)
      have h2 := Real.sq_sqrt (hq i hi)
      nlinarith [sq_nonneg (√(p i) - √(q i))]
    calc ∑ i ∈ I, (√(p i) + √(q i)) ^ 2 ≤ ∑ i ∈ I, 2 * (p i + q i) := Finset.sum_le_sum this
      _ = 4 := by rw [← Finset.mul_sum, Finset.sum_add_distrib, hsp, hsq]; norm_num
  simp only [sq_abs] at hCS
  set S := ∑ i ∈ I, |√(p i) - √(q i)| * (√(p i) + √(q i))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
  have hH0 : 0 ≤ ∑ i ∈ I, (√(p i) - √(q i)) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hS2 : S ^ 2 ≤ (2 * √K) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK0]
    calc S ^ 2 ≤ (∑ i ∈ I, (√(p i) - √(q i)) ^ 2) * ∑ i ∈ I, (√(p i) + √(q i)) ^ 2 := hCS
      _ ≤ K * 4 := mul_le_mul hH hB (Finset.sum_nonneg fun i _ => sq_nonneg _) hK0
      _ = 2 ^ 2 * K := by ring
  have h2K : 0 ≤ 2 * √K := by positivity
  nlinarith [hS2, hS0, h2K]

end Pinsker

section KL

variable {μ : Ω → ℝ}

theorem kl_bound (hμ : ∀ ω, 0 ≤ μ ω) {α : Type*} (X : Ω → α) {E F : Set Ω} (hEF : E ⊆ F)
    (hE : 0 < mass μ E) (G : α → ℝ) (hG : ∀ x, |G x| ≤ 1) :
    0 ≤ kl μ X E F ∧
      |avg μ E (fun ω => G (X ω)) - avg μ F (fun ω => G (X ω))| ≤ 2 * √(kl μ X E F) := by
  classical
  have hF : 0 < mass μ F := lt_of_lt_of_le hE (mass_mono hμ hEF)
  set I := univ.image X with hI
  have hIX : ∀ ω, X ω ∈ I := fun ω => Finset.mem_image_of_mem X (Finset.mem_univ ω)
  set p : α → ℝ := fun x => mass μ (E ∩ X ⁻¹' {x}) / mass μ E with hpdef
  set q : α → ℝ := fun x => mass μ (F ∩ X ⁻¹' {x}) / mass μ F with hqdef
  have hp : ∀ x ∈ I, 0 ≤ p x := fun x _ => div_nonneg (mass_nonneg hμ _) hE.le
  have hq : ∀ x ∈ I, 0 ≤ q x := fun x _ => div_nonneg (mass_nonneg hμ _) hF.le
  have hpq : ∀ x ∈ I, q x = 0 → p x = 0 := by
    intro x _ h
    have h1 : mass μ (F ∩ X ⁻¹' {x}) = 0 := by
      rcases div_eq_zero_iff.1 h with h | h
      · exact h
      · exact absurd h hF.ne'
    have h2 : mass μ (E ∩ X ⁻¹' {x}) = 0 :=
      le_antisymm (h1 ▸ mass_mono hμ (Set.inter_subset_inter_left _ hEF)) (mass_nonneg hμ _)
    simp only [hpdef, h2, zero_div]
  have hsp : ∑ x ∈ I, p x = 1 := by
    simp only [hpdef]
    rw [← Finset.sum_div, ← mass_eq_sum_fibres X I hIX E]
    exact div_self hE.ne'
  have hsq : ∑ x ∈ I, q x = 1 := by
    simp only [hqdef]
    rw [← Finset.sum_div, ← mass_eq_sum_fibres X I hIX F]
    exact div_self hF.ne'
  have hexp : ∀ (A : Set Ω) (H : α → ℝ),
      avg μ A (fun ω => H (X ω)) = ∑ x ∈ I, (mass μ (A ∩ X ⁻¹' {x}) / mass μ A) * H x := by
    intro A H
    unfold avg
    rw [sum_indicator_comp X A H, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hkl1 : kl μ X E F = ∑ x ∈ I, p x * Real.logb 2 (p x / q x) :=
    hexp E (fun x => Real.logb 2 (p x / q x))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have hkl : kl μ X E F = (∑ x ∈ I, p x * Real.log (p x / q x)) / Real.log 2 := by
    rw [hkl1, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Real.log_div_log]
    ring
  obtain ⟨h0, h1⟩ := sum_abs_sub_le_kl I p q hp hq hpq hsp hsq
  set K := ∑ x ∈ I, p x * Real.log (p x / q x)
  have hkl0 : 0 ≤ kl μ X E F := by rw [hkl]; exact div_nonneg h0 hlog2.le
  refine ⟨hkl0, ?_⟩
  have hKle : K ≤ kl μ X E F := by
    rw [hkl, le_div_iff₀ hlog2]
    nlinarith
  rw [hexp E G, hexp F G, ← Finset.sum_sub_distrib]
  calc |∑ x ∈ I, (p x * G x - q x * G x)| ≤ ∑ x ∈ I, |p x * G x - q x * G x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ I, |p x - q x| := Finset.sum_le_sum fun x _ => by
        rw [← sub_mul, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hG x)
    _ ≤ 2 * √K := h1
    _ ≤ 2 * √(kl μ X E F) := by gcongr

theorem kl_nonneg (hμ : ∀ ω, 0 ≤ μ ω) {α : Type*} (X : Ω → α) {E F : Set Ω} (hEF : E ⊆ F)
    (hE : 0 < mass μ E) : 0 ≤ kl μ X E F :=
  (kl_bound hμ X hEF hE (fun _ => 0) (fun _ => by simp)).1

theorem abs_avg_sub_le_kl_of_near (hμ : ∀ ω, 0 ≤ μ ω) {α : Type*} (X : Ω → α) {E F : Set Ω}
    (hEF : E ⊆ F) (hE : 0 < mass μ E) (Φ : Ω → ℝ) (hΦ : ∀ ω ∈ F, |Φ ω| ≤ 1) {η : ℝ}
    (hη : ∀ ω ∈ F, ∀ ω' ∈ F, X ω = X ω' → |Φ ω - Φ ω'| ≤ η) :
    |avg μ E Φ - avg μ F Φ| ≤ 2 * √(kl μ X E F) + η := by
  set G : α → ℝ := fun x => avg μ (F ∩ X ⁻¹' {x}) Φ with hGdef
  have hG : ∀ x, |G x| ≤ 1 := fun x => abs_avg_le hμ zero_le_one fun ω hω _ => hΦ ω hω.1
  have h1 := (kl_bound hμ X hEF hE G hG).2
  have h2 : avg μ F (fun ω => G (X ω)) = avg μ F Φ := avg_tower hμ X F Φ
  obtain ⟨ω₁, hω₁, -⟩ := exists_of_mass_ne_zero hE.ne'
  have hη0 : 0 ≤ η := by
    have := hη ω₁ (hEF hω₁) ω₁ (hEF hω₁) rfl
    simpa using this
  have h3 : |avg μ E Φ - avg μ E (fun ω => G (X ω))| ≤ η := by
    apply abs_avg_sub_avg_le hμ hη0
    intro ω hω h0
    have hωF := hEF hω
    have hA : mass μ (F ∩ X ⁻¹' {X ω}) ≠ 0 :=
      (mass_pos_of_mem hμ (E := F ∩ X ⁻¹' {X ω}) ⟨hωF, rfl⟩ h0).ne'
    have := abs_avg_sub_avg_le hμ hη0 (E := F ∩ X ⁻¹' {X ω}) (Φ := fun _ => Φ ω) (Ψ := Φ)
      fun ω' hω' _ => hη ω hωF ω' hω'.1 (hω'.2).symm
    rwa [avg_const hA] at this
  rw [← h2]
  calc |avg μ E Φ - avg μ F (fun ω => G (X ω))|
      ≤ |avg μ E Φ - avg μ E (fun ω => G (X ω))| +
        |avg μ E (fun ω => G (X ω)) - avg μ F (fun ω => G (X ω))| := abs_sub_le _ _ _
    _ ≤ η + 2 * √(kl μ X E F) := add_le_add h3 h1
    _ = 2 * √(kl μ X E F) + η := by ring

theorem avg_sqrt_le (hμ : ∀ ω, 0 ≤ μ ω) {E : Set Ω} (v : Ω → ℝ) (hv : ∀ ω ∈ E, 0 ≤ v ω) :
    avg μ E (fun ω => √(v ω)) ≤ √(avg μ E v) := by
  by_cases hE : mass μ E = 0
  · unfold avg
    rw [hE, div_zero, div_zero, Real.sqrt_zero]
  have hm : 0 < mass μ E := lt_of_le_of_ne (mass_nonneg hμ E) (Ne.symm hE)
  have hind : ∀ ω, 0 ≤ E.indicator μ ω := Set.indicator_nonneg fun ω _ => hμ ω
  set A := ∑ ω, E.indicator μ ω * √(v ω) with hAdef
  set Bv := ∑ ω, E.indicator μ ω * v ω with hBdef
  have hB0 : 0 ≤ Bv := Finset.sum_nonneg fun ω _ => by
    by_cases hω : ω ∈ E
    · exact mul_nonneg (hind ω) (hv ω hω)
    · simp [Set.indicator_of_notMem hω]
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun ω _ => mul_nonneg (hind ω) (Real.sqrt_nonneg _)
  have hCS : A ^ 2 ≤ mass μ E * Bv := by
    have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun ω => √(E.indicator μ ω))
      (fun ω => √(E.indicator μ ω) * √(v ω))
    have e1 : ∀ ω, √(E.indicator μ ω) * (√(E.indicator μ ω) * √(v ω)) =
        E.indicator μ ω * √(v ω) := fun ω => by
      rw [← mul_assoc, Real.mul_self_sqrt (hind ω)]
    have e2 : ∀ ω, √(E.indicator μ ω) ^ 2 = E.indicator μ ω := fun ω => Real.sq_sqrt (hind ω)
    have e3 : ∀ ω, (√(E.indicator μ ω) * √(v ω)) ^ 2 = E.indicator μ ω * v ω := fun ω => by
      by_cases hω : ω ∈ E
      · rw [mul_pow, Real.sq_sqrt (hind ω), Real.sq_sqrt (hv ω hω)]
      · simp [Set.indicator_of_notMem hω]
    simp only [e1, e2, e3] at this
    exact this
  unfold avg
  rw [← hAdef, ← hBdef, Real.le_sqrt (div_nonneg hA0 hm.le) (div_nonneg hB0 hm.le), div_pow,
    div_le_div_iff₀ (by positivity) hm]
  nlinarith

end KL

end Halving.Covariance
