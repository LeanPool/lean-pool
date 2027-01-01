/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # The flag tree for the segment estimates -/

@[expose] public section

namespace Halving.Segments

open Finset Real

noncomputable section

section Fiber

variable {Ω γ : Type*} [Fintype Ω]

open scoped Classical in
theorem sum_le_sum_of_fiber (φ : Ω → γ) (μ h g g' : Ω → ℝ)
    (hh : ∀ ω ω', φ ω' = φ ω → h ω' = h ω) (h0 : ∀ ω, 0 ≤ h ω)
    (hfib : ∀ ω₀, 0 < h ω₀ →
      ∑ ω ∈ univ.filter (fun ω => φ ω = φ ω₀), μ ω * g ω ≤
        ∑ ω ∈ univ.filter (fun ω => φ ω = φ ω₀), μ ω * g' ω) :
    ∑ ω, μ ω * h ω * g ω ≤ ∑ ω, μ ω * h ω * g' ω := by
  have hmap : ∀ x ∈ (univ : Finset Ω), φ x ∈ univ.image φ :=
    fun x _ => mem_image_of_mem φ (mem_univ x)
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun ω => μ ω * h ω * g ω),
    ← Finset.sum_fiberwise_of_maps_to hmap (fun ω => μ ω * h ω * g' ω)]
  refine Finset.sum_le_sum fun c hc => ?_
  obtain ⟨ω₀, -, rfl⟩ := mem_image.mp hc
  have hk : ∀ f : Ω → ℝ, ∑ ω ∈ univ.filter (fun ω => φ ω = φ ω₀), μ ω * h ω * f ω
      = h ω₀ * ∑ ω ∈ univ.filter (fun ω => φ ω = φ ω₀), μ ω * f ω := by
    intro f
    rw [mul_sum]
    refine sum_congr rfl fun ω hω => ?_
    rw [hh ω₀ ω (mem_filter.mp hω).2]; ring
  rw [hk g, hk g']
  rcases (h0 ω₀).lt_or_eq with hp | hp
  · exact mul_le_mul_of_nonneg_left (hfib ω₀ hp) hp.le
  · rw [← hp]; simp

end Fiber

open scoped Classical in
/-- The flag tree data used by `Segments`, carrying `μ`, `μ_pos`, `μ_sum`, `key`, `key_succ`. -/
structure FlagTree (Ω : Type*) [Fintype Ω] where
  /-- The mass assigned to each sample. -/
  μ : Ω → ℝ
  μ_pos : ∀ ω, 0 < μ ω
  μ_sum : ∑ ω, μ ω = 1
  /-- The key component of `FlagTree`, of type `ℕ → Ω → ℤ`. -/
  key : ℕ → Ω → ℤ
  key_succ : ∀ i ω, key (i + 1) ω / 2 = key i ω
  key_zero : ∀ ω ω', key 0 ω = key 0 ω'

namespace FlagTree

variable {Ω : Type*} [Fintype Ω] (T : FlagTree Ω) {β : Type*} (P : Ω → β)

open scoped Classical in
theorem key_eq_of_add (i d : ℕ) {ω ω' : Ω} (h : T.key (i + d) ω' = T.key (i + d) ω) :
    T.key i ω' = T.key i ω := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    apply ih
    rw [← T.key_succ (i + d) ω', ← T.key_succ (i + d) ω]
    rw [show i + d + 1 = i + (d + 1) by omega, h]

open scoped Classical in
theorem key_eq_of_le {i j : ℕ} (hij : i ≤ j) {ω ω' : Ω} (h : T.key j ω' = T.key j ω) :
    T.key i ω' = T.key i ω := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact T.key_eq_of_add i d h

open scoped Classical in
/-- The is left given by `T.key (i + 1) ω = 2 * T.key i ω`. -/
def IsLeft (i : ℕ) (ω : Ω) : Prop := T.key (i + 1) ω = 2 * T.key i ω

open scoped Classical in
theorem child_cases (i : ℕ) (ω : Ω) :
    T.key (i + 1) ω = 2 * T.key i ω ∨ T.key (i + 1) ω = 2 * T.key i ω + 1 := by
  have h2 := T.key_succ i ω
  omega

open scoped Classical in
theorem not_isLeft_iff (i : ℕ) (ω : Ω) :
    ¬ T.IsLeft i ω ↔ T.key (i + 1) ω = 2 * T.key i ω + 1 := by
  unfold IsLeft
  rcases T.child_cases i ω with h | h <;> constructor <;> intro h' <;> omega

open scoped Classical in
/-- The sum over `ω ∈ s` of `T.μ ω`. -/
def mass (s : Finset Ω) : ℝ := ∑ ω ∈ s, T.μ ω

open scoped Classical in
theorem mass_nonneg (s : Finset Ω) : 0 ≤ T.mass s :=
  sum_nonneg fun ω _ => (T.μ_pos ω).le

open scoped Classical in
theorem mass_pos {s : Finset Ω} {ω : Ω} (h : ω ∈ s) : 0 < T.mass s :=
  sum_pos' (fun ω _ => (T.μ_pos ω).le) ⟨ω, h, T.μ_pos ω⟩

open scoped Classical in
theorem mass_mono {s t : Finset Ω} (h : s ⊆ t) : T.mass s ≤ T.mass t :=
  sum_le_sum_of_subset_of_nonneg h fun ω _ _ => (T.μ_pos ω).le

open scoped Classical in
theorem mass_univ : T.mass univ = 1 := T.μ_sum

open scoped Classical in
/--
The filtered set `univ.filter fun ω' => P ω' = P ω ∧ T.key i ω' = T.key i ω` used by
`FlagTree`.
-/
def cellP (i : ℕ) (ω : Ω) : Finset Ω :=
  univ.filter fun ω' => P ω' = P ω ∧ T.key i ω' = T.key i ω

open scoped Classical in
theorem mem_cellP {i : ℕ} {ω ω' : Ω} :
    ω' ∈ T.cellP P i ω ↔ P ω' = P ω ∧ T.key i ω' = T.key i ω := by
  simp [cellP]

open scoped Classical in
theorem self_mem_cellP (i : ℕ) (ω : Ω) : ω ∈ T.cellP P i ω := by
  simp [cellP]

open scoped Classical in
theorem cellP_congr {i : ℕ} {ω ω' : Ω} (h : ω' ∈ T.cellP P i ω) :
    T.cellP P i ω' = T.cellP P i ω := by
  rw [mem_cellP] at h
  ext x
  simp only [mem_cellP, h.1, h.2]

open scoped Classical in
theorem cellP_mono {i j : ℕ} (hij : i ≤ j) (ω : Ω) : T.cellP P j ω ⊆ T.cellP P i ω := by
  intro x hx
  rw [mem_cellP] at hx ⊢
  exact ⟨hx.1, T.key_eq_of_le hij hx.2⟩

open scoped Classical in
/-- The cm p given by `T.mass (T.cellP P i ω)`. -/
def cmP (i : ℕ) (ω : Ω) : ℝ := T.mass (T.cellP P i ω)

open scoped Classical in
theorem cmP_pos (i : ℕ) (ω : Ω) : 0 < T.cmP P i ω := T.mass_pos (T.self_mem_cellP P i ω)

open scoped Classical in
theorem cmP_congr {i : ℕ} {ω ω' : Ω} (h : ω' ∈ T.cellP P i ω) : T.cmP P i ω' = T.cmP P i ω := by
  unfold cmP; rw [T.cellP_congr P h]

open scoped Classical in
theorem cmP_anti {i j : ℕ} (hij : i ≤ j) (ω : Ω) : T.cmP P j ω ≤ T.cmP P i ω :=
  T.mass_mono (T.cellP_mono P hij ω)

open scoped Classical in
/-- The filtered set `(T.cellP P i ω).filter fun ω' => T.IsLeft i ω'` used by `FlagTree`. -/
def leftSet (i : ℕ) (ω : Ω) : Finset Ω := (T.cellP P i ω).filter fun ω' => T.IsLeft i ω'

open scoped Classical in
/-- The left p given by `T.mass (T.leftSet P i ω) / T.cmP P i ω`. -/
def leftP (i : ℕ) (ω : Ω) : ℝ := T.mass (T.leftSet P i ω) / T.cmP P i ω

open scoped Classical in
/-- The p p given by `T.cmP P (i + 1) ω / T.cmP P i ω`. -/
def pP (i : ℕ) (ω : Ω) : ℝ := T.cmP P (i + 1) ω / T.cmP P i ω

open scoped Classical in
/-- The info p given by `-logb 2 (T.pP P i ω)`. -/
def infoP (i : ℕ) (ω : Ω) : ℝ := -logb 2 (T.pP P i ω)

open scoped Classical in
theorem leftSet_congr {i : ℕ} {ω ω' : Ω} (h : ω' ∈ T.cellP P i ω) :
    T.leftSet P i ω' = T.leftSet P i ω := by
  unfold leftSet; rw [T.cellP_congr P h]
open scoped Classical in
theorem leftP_congr {i : ℕ} {ω ω' : Ω} (h : ω' ∈ T.cellP P i ω) :
    T.leftP P i ω' = T.leftP P i ω := by
  unfold leftP; rw [T.leftSet_congr P h, T.cmP_congr P h]

open scoped Classical in
theorem leftP_nonneg (i : ℕ) (ω : Ω) : 0 ≤ T.leftP P i ω :=
  div_nonneg (T.mass_nonneg _) (T.cmP_pos P i ω).le

open scoped Classical in
theorem mass_leftSet_le (i : ℕ) (ω : Ω) : T.mass (T.leftSet P i ω) ≤ T.cmP P i ω :=
  T.mass_mono (filter_subset _ _)

open scoped Classical in
theorem leftP_le_one (i : ℕ) (ω : Ω) : T.leftP P i ω ≤ 1 :=
  (div_le_one (T.cmP_pos P i ω)).2 (T.mass_leftSet_le P i ω)

open scoped Classical in
theorem cellP_succ_eq_left {i : ℕ} {ω : Ω} (h : T.IsLeft i ω) :
    T.cellP P (i + 1) ω = T.leftSet P i ω := by
  unfold IsLeft at h
  ext x
  rw [leftSet, mem_filter, mem_cellP, mem_cellP]
  unfold IsLeft
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : T.key i x = T.key i ω := T.key_eq_of_le (Nat.le_succ i) h2
    exact ⟨⟨h1, h3⟩, by rw [h2, h, h3]⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨h1, by rw [h2, h, h3]⟩

open scoped Classical in
theorem cellP_succ_eq_right {i : ℕ} {ω : Ω} (h : ¬ T.IsLeft i ω) :
    T.cellP P (i + 1) ω = (T.cellP P i ω).filter fun ω' => ¬ T.IsLeft i ω' := by
  rw [not_isLeft_iff] at h
  ext x
  simp only [mem_filter, mem_cellP, not_isLeft_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : T.key i x = T.key i ω := T.key_eq_of_le (Nat.le_succ i) h2
    exact ⟨⟨h1, h3⟩, by rw [h2, h, h3]⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨h1, by rw [h2, h, h3]⟩

open scoped Classical in
theorem mass_right (i : ℕ) (ω : Ω) :
    T.mass ((T.cellP P i ω).filter fun ω' => ¬ T.IsLeft i ω') =
      T.cmP P i ω - T.mass (T.leftSet P i ω) := by
  unfold cmP mass leftSet
  rw [← sum_filter_add_sum_filter_not (T.cellP P i ω) (fun ω' => T.IsLeft i ω')]
  ring

open scoped Classical in
theorem pP_eq (i : ℕ) (ω : Ω) :
    T.pP P i ω = if T.IsLeft i ω then T.leftP P i ω else 1 - T.leftP P i ω := by
  have hc := T.cmP_pos P i ω
  unfold pP
  split_ifs with h
  · unfold cmP leftP; rw [T.cellP_succ_eq_left P h]; rfl
  · unfold leftP
    rw [show T.cmP P (i + 1) ω = T.cmP P i ω - T.mass (T.leftSet P i ω) by
      unfold cmP; rw [T.cellP_succ_eq_right P h]; exact T.mass_right P i ω]
    field_simp

open scoped Classical in
theorem pP_pos (i : ℕ) (ω : Ω) : 0 < T.pP P i ω :=
  div_pos (T.cmP_pos P (i + 1) ω) (T.cmP_pos P i ω)

open scoped Classical in
theorem pP_le_one (i : ℕ) (ω : Ω) : T.pP P i ω ≤ 1 :=
  (div_le_one (T.cmP_pos P i ω)).2 (T.cmP_anti P (Nat.le_succ i) ω)

open scoped Classical in
theorem infoP_nonneg (i : ℕ) (ω : Ω) : 0 ≤ T.infoP P i ω := by
  unfold infoP
  have := logb_nonpos (by norm_num : (1 : ℝ) < 2) (T.pP_pos P i ω).le (T.pP_le_one P i ω)
  linarith

open scoped Classical in
theorem infoP_eq (i : ℕ) (ω : Ω) :
    T.infoP P i ω = logb 2 (T.cmP P i ω) - logb 2 (T.cmP P (i + 1) ω) := by
  unfold infoP pP
  rw [logb_div (T.cmP_pos P (i + 1) ω).ne' (T.cmP_pos P i ω).ne']
  ring

open scoped Classical in
theorem sum_infoP (n : ℕ) (ω : Ω) :
    ∑ i ∈ range n, T.infoP P i ω = logb 2 (T.cmP P 0 ω) - logb 2 (T.cmP P n ω) := by
  simp_rw [T.infoP_eq P]
  exact sum_range_sub' (fun i => logb 2 (T.cmP P i ω)) n

open scoped Classical in
theorem sum_cellP_ite (i : ℕ) (ω : Ω) (A B : ℝ) :
    ∑ ω' ∈ T.cellP P i ω, T.μ ω' * (if T.IsLeft i ω' then A else B) =
      T.cmP P i ω * (T.leftP P i ω * A + (1 - T.leftP P i ω) * B) := by
  have hc := T.cmP_pos P i ω
  have hr := T.mass_right P i ω
  simp_rw [mul_ite]
  rw [sum_ite, ← sum_mul, ← sum_mul]
  change T.mass (T.leftSet P i ω) * A + T.mass ((T.cellP P i ω).filter
    fun ω' => ¬ T.IsLeft i ω') * B = _
  rw [hr]
  unfold leftP
  field_simp
open scoped Classical in
theorem infoP_eq_ite {i : ℕ} {ω ω' : Ω} (h : ω' ∈ T.cellP P i ω) :
    T.infoP P i ω' = if T.IsLeft i ω' then -logb 2 (T.leftP P i ω)
      else -logb 2 (1 - T.leftP P i ω) := by
  unfold infoP
  rw [T.pP_eq P, T.leftP_congr P h]
  split_ifs <;> rfl

open scoped Classical in
theorem sum_cellP_infoP (i : ℕ) (ω : Ω) :
    ∑ ω' ∈ T.cellP P i ω, T.μ ω' * T.infoP P i ω' =
      T.cmP P i ω * (binEntropy (T.leftP P i ω) / log 2) := by
  rw [show ∑ ω' ∈ T.cellP P i ω, T.μ ω' * T.infoP P i ω' =
      ∑ ω' ∈ T.cellP P i ω, T.μ ω' * (if T.IsLeft i ω' then -logb 2 (T.leftP P i ω)
        else -logb 2 (1 - T.leftP P i ω)) from
    sum_congr rfl fun ω' h => by rw [T.infoP_eq_ite P h]]
  rw [T.sum_cellP_ite P]
  congr 1
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [negMulLog_def, logb]
  ring
open scoped Classical in
theorem sum_le_sum_of_cellP (i : ℕ) (h g g' : Ω → ℝ)
    (hh : ∀ ω ω', ω' ∈ T.cellP P i ω → h ω' = h ω) (h0 : ∀ ω, 0 ≤ h ω)
    (hfib : ∀ ω₀, 0 < h ω₀ →
      ∑ ω ∈ T.cellP P i ω₀, T.μ ω * g ω ≤ ∑ ω ∈ T.cellP P i ω₀, T.μ ω * g' ω) :
    ∑ ω, T.μ ω * h ω * g ω ≤ ∑ ω, T.μ ω * h ω * g' ω := by
  refine sum_le_sum_of_fiber (fun ω => (P ω, T.key i ω)) T.μ h g g' ?_ h0 ?_
  · intro ω ω' he
    exact hh ω ω' ((T.mem_cellP P).2 (Prod.ext_iff.1 he))
  · intro ω₀ hp
    convert hfib ω₀ hp using 2 <;> (ext x; simp [cellP, Prod.ext_iff])

open scoped Classical in
/-- The triv given by `fun _ => ()`. -/
def triv : Ω → Unit := fun _ => ()

open scoped Classical in
/-- The cm given by `T.cmP triv`. -/
abbrev cm : ℕ → Ω → ℝ := T.cmP triv
open scoped Classical in
/-- The left given by `T.leftP triv`. -/
abbrev left : ℕ → Ω → ℝ := T.leftP triv
open scoped Classical in
/-- The p given by `T.pP triv`. -/
abbrev p : ℕ → Ω → ℝ := T.pP triv
open scoped Classical in
/-- The j given by `T.infoP triv`. -/
abbrev J : ℕ → Ω → ℝ := T.infoP triv

open scoped Classical in
/-- The sb given by `min (T.left i ω) (1 - T.left i ω)`. -/
def sb (i : ℕ) (ω : Ω) : ℝ := min (T.left i ω) (1 - T.left i ω)
open scoped Classical in
theorem mem_cell {i : ℕ} {ω ω' : Ω} : ω' ∈ T.cellP triv i ω ↔ T.key i ω' = T.key i ω := by
  simp [mem_cellP, triv]
open scoped Classical in
theorem cm_zero (ω : Ω) : T.cm 0 ω = 1 := by
  have : T.cellP triv 0 ω = univ := by
    ext x; simp only [mem_cell, mem_univ, iff_true]; exact T.key_zero x ω
  unfold cm cmP; rw [this]; exact T.mass_univ

open scoped Classical in
theorem sb_congr {i : ℕ} {ω ω' : Ω} (h : T.key i ω' = T.key i ω) : T.sb i ω' = T.sb i ω := by
  simp only [sb, left, T.leftP_congr triv ((T.mem_cell).2 h)]

open scoped Classical in
theorem p_le_one_sub_sb (i : ℕ) (ω : Ω) : T.p i ω ≤ 1 - T.sb i ω := by
  unfold sb; rw [p, T.pP_eq]; split_ifs
  · have := min_le_right (T.left i ω) (1 - T.left i ω); linarith
  · have := min_le_left (T.left i ω) (1 - T.left i ω); linarith

open scoped Classical in
theorem J_ge_of_sb {i : ℕ} {ω : Ω} {lam : ℝ} (h : lam ≤ T.sb i ω) :
    -logb 2 (1 - lam) ≤ T.J i ω := by
  unfold J infoP
  have h1 : T.p i ω ≤ 1 - lam := by have := T.p_le_one_sub_sb i ω; linarith
  have h2 := T.pP_pos triv i ω
  have : logb 2 (T.p i ω) ≤ logb 2 (1 - lam) :=
    logb_le_logb_of_le (by norm_num) h2 h1
  linarith

open scoped Classical in
theorem J_congr {i : ℕ} {ω ω' : Ω} (h : T.key (i + 1) ω' = T.key (i + 1) ω) :
    T.J i ω' = T.J i ω := by
  have hi : T.key i ω' = T.key i ω := T.key_eq_of_le (Nat.le_succ i) h
  simp only [J, infoP, pP, cmP]
  rw [T.cellP_congr triv ((T.mem_cell).2 h), T.cellP_congr triv ((T.mem_cell).2 hi)]

open scoped Classical in
/-- The uniform condition `∀ i ω ω', T.key i ω' = T.key i ω → (i < τ ω' ↔ i < τ ω)`. -/
def IsStop (τ : Ω → ℕ) : Prop := ∀ i ω ω', T.key i ω' = T.key i ω → (i < τ ω' ↔ i < τ ω)

open scoped Classical in
/-- The sum over `ω` of `T.μ ω * f ω`. -/
def E (f : Ω → ℝ) : ℝ := ∑ ω, T.μ ω * f ω

end FlagTree

end

end Halving.Segments
