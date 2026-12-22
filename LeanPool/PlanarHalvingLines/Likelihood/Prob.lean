/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Indicators and likelihoods on finite samples -/

@[expose] public section

namespace Halving.Likelihood

open Finset

section Basic

variable {Ω : Type*}

open Classical in
/-- The indicator given by `if E ω then 1 else 0`. -/
noncomputable def ind (E : Ω → Prop) (ω : Ω) : ℝ := if E ω then 1 else 0

/-- The uniform condition `∀ ω ω', g ω = g ω' → F ω = F ω'`. -/
def Meas {β γ : Type*} (g : Ω → β) (F : Ω → γ) : Prop := ∀ ω ω', g ω = g ω' → F ω = F ω'

theorem ind_pos {E : Ω → Prop} {ω : Ω} (h : E ω) : ind E ω = 1 := by
  simp [ind, h]

theorem ind_neg {E : Ω → Prop} {ω : Ω} (h : ¬ E ω) : ind E ω = 0 := by
  simp [ind, h]

theorem ind_nonneg (E : Ω → Prop) (ω : Ω) : 0 ≤ ind E ω := by
  unfold ind; split_ifs <;> norm_num

theorem ind_le_one (E : Ω → Prop) (ω : Ω) : ind E ω ≤ 1 := by
  unfold ind; split_ifs <;> norm_num
theorem ind_mono {E E' : Ω → Prop} (h : ∀ ω, E ω → E' ω) (ω : Ω) : ind E ω ≤ ind E' ω := by
  by_cases hE : E ω
  · rw [ind_pos hE, ind_pos (h ω hE)]
  · rw [ind_neg hE]; exact ind_nonneg _ _

theorem ind_and (E E' : Ω → Prop) (ω : Ω) :
    ind (fun x => E x ∧ E' x) ω = ind E ω * ind E' ω := by
  by_cases h : E ω <;> by_cases h' : E' ω <;> simp [ind, h, h']

section MeasurablePredicates

variable {β : Type*}

theorem Meas.trans {γ δ : Type*} {G : Ω → γ} {g : Ω → β} {F : Ω → δ}
    (h1 : Meas G g) (h2 : Meas g F) : Meas G F :=
  fun ω ω' e => h2 ω ω' (h1 ω ω' e)

theorem Meas.refl (g : Ω → β) : Meas g g := fun _ _ e => e

theorem meas_ind {G : Ω → β} {E : Ω → Prop} (h : Meas G E) : Meas G (ind E) := by
  intro ω ω' e
  by_cases hE : E ω
  · rw [ind_pos hE, ind_pos (Eq.mp (h ω ω' e) hE)]
  · rw [ind_neg hE, ind_neg (fun h' => hE (Eq.mpr (h ω ω' e) h'))]

theorem meas_prop_of {γ : Type*} {G : Ω → β} {F : Ω → γ} (h : Meas G F) (Q : γ → Prop) :
    Meas G (fun ω => Q (F ω)) := by
  intro ω ω' e
  simp only [h ω ω' e]

theorem meas_nest {γ : Type*} {g : ℕ → Ω → γ} (hnest : ∀ j, Meas (g (j + 1)) (g j))
    {j j' : ℕ} (h : j ≤ j') : Meas (g j') (g j) := by
  induction h with
  | refl => exact Meas.refl _
  | step _ ih => exact fun ω ω' e => ih ω ω' (hnest _ ω ω' e)

end MeasurablePredicates

variable [Fintype Ω]

/-- The sum over `ω` of `μ ω * f ω`. -/
def ex (μ : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ ω, μ ω * f ω

/-- The mass given by `ex μ (ind E)`. -/
noncomputable def mass (μ : Ω → ℝ) (E : Ω → Prop) : ℝ := ex μ (ind E)

/-- The amass given by `mass μ (fun y => g y = g ω)`. -/
noncomputable def amass {β : Type*} (μ : Ω → ℝ) (g : Ω → β) (ω : Ω) : ℝ :=
  mass μ (fun y => g y = g ω)

/-- The cavg given by `ex μ (fun x => ind (fun y => g y = g ω) x * f x) / amass μ g ω`. -/
noncomputable def cavg {β : Type*} (μ : Ω → ℝ) (g : Ω → β) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  ex μ (fun x => ind (fun y => g y = g ω) x * f x) / amass μ g ω

theorem ex_add (μ f g : Ω → ℝ) : ex μ (fun ω => f ω + g ω) = ex μ f + ex μ g := by
  simp [ex, mul_add, Finset.sum_add_distrib]

theorem ex_const_mul (μ f : Ω → ℝ) (c : ℝ) : ex μ (fun ω => c * f ω) = c * ex μ f := by
  simp only [ex, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem ex_sum {ι : Type*} (s : Finset ι) (μ : Ω → ℝ) (f : ι → Ω → ℝ) :
    ex μ (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, ex μ (f i) := by
  simp only [ex, Finset.mul_sum]
  exact Finset.sum_comm

theorem ex_mono {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    ex μ f ≤ ex μ g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hμ ω)

theorem ex_nonneg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) :
    0 ≤ ex μ f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (h ω)

theorem ex_congr {μ : Ω → ℝ} {f g : Ω → ℝ} (h : ∀ ω, f ω = g ω) : ex μ f = ex μ g := by
  simp only [ex, h]

theorem mass_nonneg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (E : Ω → Prop) : 0 ≤ mass μ E :=
  ex_nonneg hμ (ind_nonneg E)

theorem mass_mono {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {E E' : Ω → Prop} (h : ∀ ω, E ω → E' ω) :
    mass μ E ≤ mass μ E' :=
  ex_mono hμ (ind_mono h)

theorem mass_le_univ {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (E : Ω → Prop) :
    mass μ E ≤ mass μ (fun _ => True) :=
  mass_mono hμ fun _ _ => trivial

theorem le_mass {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {E : Ω → Prop} {ω : Ω} (h : E ω) :
    μ ω ≤ mass μ E := by
  have e : μ ω = μ ω * ind E ω := by rw [ind_pos h, mul_one]
  rw [e]
  exact Finset.single_le_sum (f := fun ω => μ ω * ind E ω)
    (fun x _ => mul_nonneg (hμ x) (ind_nonneg E x)) (Finset.mem_univ ω)

variable {β : Type*}

theorem amass_congr (μ : Ω → ℝ) (g : Ω → β) {ω ω' : Ω} (h : g ω = g ω') :
    amass μ g ω = amass μ g ω' := by
  unfold amass; rw [h]

theorem cavg_congr (μ : Ω → ℝ) (g : Ω → β) (f : Ω → ℝ) {ω ω' : Ω} (h : g ω = g ω') :
    cavg μ g f ω = cavg μ g f ω' := by
  unfold cavg amass; rw [h]

theorem meas_cavg {γ : Type*} {G : Ω → γ} {g : Ω → β} (h : Meas G g) (μ f : Ω → ℝ) :
    Meas G (cavg μ g f) :=
  fun ω ω' e => cavg_congr μ g f (h ω ω' e)

theorem le_amass {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (g : Ω → β) (ω : Ω) : μ ω ≤ amass μ g ω :=
  le_mass hμ (E := fun y => g y = g ω) rfl

theorem amass_nonneg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (g : Ω → β) (ω : Ω) :
    0 ≤ amass μ g ω :=
  mass_nonneg hμ _

theorem amass_pos {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (g : Ω → β) {ω : Ω} (hω : 0 < μ ω) :
    0 < amass μ g ω :=
  lt_of_lt_of_le hω (le_amass hμ g ω)

theorem cavg_nonneg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω)
    (g : Ω → β) (ω : Ω) : 0 ≤ cavg μ g f ω :=
  div_nonneg (ex_nonneg hμ fun x => mul_nonneg (ind_nonneg _ x) (hf x)) (amass_nonneg hμ g ω)

theorem cavg_le {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ ω, f ω ≤ c) (g : Ω → β) (ω : Ω) : cavg μ g f ω ≤ c := by
  unfold cavg
  rcases (amass_nonneg hμ g ω).lt_or_eq with hpos | hzero
  · rw [div_le_iff₀ hpos]
    unfold amass mass
    rw [← ex_const_mul]
    apply ex_mono hμ
    intro x
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hf x) (ind_nonneg _ x)
  · rw [← hzero, div_zero]; exact hc

theorem cavg_ind_le_one {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (E : Ω → Prop) (g : Ω → β) (ω : Ω) :
    cavg μ g (ind E) ω ≤ 1 :=
  cavg_le hμ zero_le_one (ind_le_one E) g ω

theorem cavg_ind_pos {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {E : Ω → Prop} (g : Ω → β) {ω : Ω}
    (hω : 0 < μ ω) (hE : E ω) : 0 < cavg μ g (ind E) ω := by
  unfold cavg
  apply div_pos _ (amass_pos hμ g hω)
  have : μ ω * (ind (fun y => g y = g ω) ω * ind E ω) = μ ω := by
    rw [ind_pos (E := fun y => g y = g ω) rfl, ind_pos hE]; ring
  calc (0:ℝ) < μ ω := hω
    _ = μ ω * (ind (fun y => g y = g ω) ω * ind E ω) := this.symm
    _ ≤ _ := Finset.single_le_sum
        (f := fun x => μ x * (ind (fun y => g y = g ω) x * ind E x))
        (fun x _ => mul_nonneg (hμ x) (mul_nonneg (ind_nonneg _ x) (ind_nonneg _ x)))
        (Finset.mem_univ ω)

theorem cavg_add {μ : Ω → ℝ} (g : Ω → β) (f₁ f₂ : Ω → ℝ) (ω : Ω) :
    cavg μ g (fun x => f₁ x + f₂ x) ω = cavg μ g f₁ ω + cavg μ g f₂ ω := by
  unfold cavg
  rw [← add_div, ← ex_add]
  congr 1
  apply ex_congr
  intro x; ring

theorem ex_mul_cavg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {g : Ω → β} {F : Ω → ℝ}
    (hF : Meas g F) (f : Ω → ℝ) :
    ex μ (fun ω => F ω * cavg μ g f ω) = ex μ (fun ω => F ω * f ω) := by
  have h1 : ∀ ω, μ ω * (F ω * f ω) =
      ∑ x, μ x * ind (fun y => g y = g ω) x * (μ ω * (F ω * f ω) / amass μ g ω) := by
    intro ω
    rw [← Finset.sum_mul]
    change μ ω * (F ω * f ω) = amass μ g ω * (μ ω * (F ω * f ω) / amass μ g ω)
    by_cases hm : amass μ g ω = 0
    · have hμω : μ ω = 0 := le_antisymm (hm ▸ le_amass hμ g ω) (hμ ω)
      simp [hμω, hm]
    · field_simp
  have h2 : ∀ x, ∑ ω, μ x * ind (fun y => g y = g ω) x * (μ ω * (F ω * f ω) / amass μ g ω) =
      μ x * (F x * cavg μ g f x) := by
    intro x
    have h3 : ∀ ω, μ x * ind (fun y => g y = g ω) x * (μ ω * (F ω * f ω) / amass μ g ω) =
        (μ x * F x / amass μ g x) * (μ ω * (ind (fun y => g y = g x) ω * f ω)) := by
      intro ω
      by_cases e : g x = g ω
      · rw [ind_pos (E := fun y => g y = g ω) e, ind_pos (E := fun y => g y = g x) e.symm,
          hF ω x e.symm, amass_congr μ g e.symm]
        ring
      · rw [ind_neg (E := fun y => g y = g ω) e,
          ind_neg (E := fun y => g y = g x) (fun e' => e e'.symm)]
        ring
    rw [Finset.sum_congr rfl (fun ω _ => h3 ω), ← Finset.mul_sum]
    change μ x * F x / amass μ g x * ex μ (fun ω => ind (fun y => g y = g x) ω * f ω) =
      μ x * (F x * (ex μ (fun ω => ind (fun y => g y = g x) ω * f ω) / amass μ g x))
    ring
  calc ex μ (fun ω => F ω * cavg μ g f ω) = ∑ x, μ x * (F x * cavg μ g f x) := rfl
    _ = ∑ x, ∑ ω, μ x * ind (fun y => g y = g ω) x * (μ ω * (F ω * f ω) / amass μ g ω) :=
        Finset.sum_congr rfl (fun x _ => (h2 x).symm)
    _ = ∑ ω, ∑ x, μ x * ind (fun y => g y = g ω) x * (μ ω * (F ω * f ω) / amass μ g ω) :=
        Finset.sum_comm
    _ = ∑ ω, μ ω * (F ω * f ω) := Finset.sum_congr rfl (fun ω _ => (h1 ω).symm)
    _ = ex μ (fun ω => F ω * f ω) := rfl

theorem ex_mul_cavg_of_refines {γ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {g : Ω → β}
    {g' : Ω → γ} (hg : Meas g' g) {F : Ω → ℝ} (hF : Meas g F) (f : Ω → ℝ) :
    ex μ (fun ω => F ω * cavg μ g' f ω) = ex μ (fun ω => F ω * cavg μ g f ω) := by
  rw [ex_mul_cavg hμ (hg.trans hF) f, ex_mul_cavg hμ hF f]

end Basic

section Crossing

variable {Ω : Type*}

/-- The first given by `P j ω ∧ ∀ j' < j, ¬ P j' ω`. -/
def First (P : ℕ → Ω → Prop) (j : ℕ) (ω : Ω) : Prop := P j ω ∧ ∀ j' < j, ¬ P j' ω
open Classical in
theorem first_iff (P : ℕ → Ω → Prop) {ω : Ω} (hex : ∃ j, P j ω) (j : ℕ) :
    First P j ω ↔ Nat.find hex = j := by
  rw [Nat.find_eq_iff]; exact Iff.rfl

theorem sum_ind_first (P : ℕ → Ω → Prop) (N : ℕ) (ω : Ω) :
    ∑ j ∈ range (N+1), ind (First P j) ω = ind (fun ω => ∃ j ≤ N, P j ω) ω := by
  classical
  by_cases h : ∃ j ≤ N, P j ω
  · rw [ind_pos (E := fun ω => ∃ j ≤ N, P j ω) h]
    obtain ⟨j₀, hj₀N, hj₀⟩ := h
    have hex : ∃ j, P j ω := ⟨j₀, hj₀⟩
    have hle : Nat.find hex ≤ N := le_trans (Nat.find_min' hex hj₀) hj₀N
    rw [Finset.sum_eq_single (Nat.find hex)]
    · exact ind_pos ((first_iff P hex _).2 rfl)
    · intro j _ hj
      exact ind_neg (fun hf => hj ((first_iff P hex j).1 hf).symm)
    · intro hn
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hle)) hn
  · rw [ind_neg (E := fun ω => ∃ j ≤ N, P j ω) h]
    apply Finset.sum_eq_zero
    intro j hj
    apply ind_neg
    intro hf
    exact h ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), hf.1⟩

theorem meas_first {γ : Type*} {G : Ω → γ} {P : ℕ → Ω → Prop} {j : ℕ}
    (h : ∀ j' ≤ j, Meas G (P j')) : Meas G (First P j) := by
  intro ω ω' e
  have hP : ∀ j' ≤ j, P j' ω = P j' ω' := fun j' hj' => h j' hj' ω ω' e
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Eq.mp (hP j le_rfl) h1, fun j' hj' hp => h2 j' hj' (Eq.mpr (hP j' hj'.le) hp)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Eq.mpr (hP j le_rfl) h1, fun j' hj' hp => h2 j' hj' (Eq.mp (hP j' hj'.le) hp)⟩

variable [Fintype Ω]

theorem sum_mass_first (μ : Ω → ℝ) (P : ℕ → Ω → Prop) (N : ℕ) :
    ∑ j ∈ range (N+1), mass μ (First P j) = mass μ (fun ω => ∃ j ≤ N, P j ω) := by
  unfold mass
  rw [← ex_sum]
  exact ex_congr fun ω => sum_ind_first P N ω

theorem mass_low_le {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω)
    {γ δ : Type*} (g : ℕ → Ω → γ) (hnest : ∀ j, Meas (g (j + 1)) (g j))
    (gF : Ω → δ) (N : ℕ) (hF : ∀ j ≤ N, Meas gF (g j)) {α ω₀ : ℝ} (hα : 0 < α)
    (hω₀ : 0 ≤ ω₀) :
    mass μ (fun ω => α ≤ cavg μ gF f ω ∧ ∃ j ≤ N, cavg μ (g j) f ω < ω₀)
      ≤ ω₀ / α * mass μ (fun _ => True) := by
  have measP : ∀ j j', j' ≤ j → Meas (g j) (fun ω => cavg μ (g j') f ω < ω₀) := by
    intro j j' hj'
    exact meas_prop_of (meas_cavg (meas_nest hnest hj') μ f) (fun r => r < ω₀)
  have measFg : ∀ j, Meas (g j) (First (fun j ω => cavg μ (g j) f ω < ω₀) j) :=
    fun j => meas_first (fun j' hj' => measP j j' hj')
  have step1 : ∀ ω, ind (fun ω => α ≤ cavg μ gF f ω ∧ ∃ j ≤ N, cavg μ (g j) f ω < ω₀) ω
      ≤ 1 / α * ∑ j ∈ range (N+1),
          ind (First (fun j ω => cavg μ (g j) f ω < ω₀) j) ω * cavg μ gF f ω := by
    intro ω
    rw [← Finset.sum_mul, sum_ind_first]
    by_cases h : α ≤ cavg μ gF f ω ∧ ∃ j ≤ N, cavg μ (g j) f ω < ω₀
    · rw [ind_pos (E := fun ω => α ≤ cavg μ gF f ω ∧ ∃ j ≤ N, cavg μ (g j) f ω < ω₀) h,
        ind_pos (E := fun ω => ∃ j ≤ N, cavg μ (g j) f ω < ω₀) h.2, one_mul,
        one_div, inv_mul_eq_div, le_div_iff₀ hα, one_mul]
      exact h.1
    · rw [ind_neg (E := fun ω => α ≤ cavg μ gF f ω ∧ ∃ j ≤ N, cavg μ (g j) f ω < ω₀) h]
      exact mul_nonneg (by positivity)
        (mul_nonneg (ind_nonneg _ _) (cavg_nonneg hμ hf gF ω))
  have step3 : ∀ j ∈ range (N+1),
      ex μ (fun ω => ind (First (fun j ω => cavg μ (g j) f ω < ω₀) j) ω * cavg μ gF f ω)
        ≤ ω₀ * mass μ (First (fun j ω => cavg μ (g j) f ω < ω₀) j) := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [ex_mul_cavg_of_refines hμ (hF j hjN) (meas_ind (measFg j)) f]
    unfold mass
    rw [← ex_const_mul]
    apply ex_mono hμ
    intro ω
    by_cases h : First (fun j ω => cavg μ (g j) f ω < ω₀) j ω
    · rw [ind_pos h, one_mul, mul_one]; exact h.1.le
    · rw [ind_neg h]; simp
  calc mass μ (fun ω => α ≤ cavg μ gF f ω ∧ ∃ j ≤ N, cavg μ (g j) f ω < ω₀)
      ≤ ex μ (fun ω => 1 / α * ∑ j ∈ range (N+1),
          ind (First (fun j ω => cavg μ (g j) f ω < ω₀) j) ω * cavg μ gF f ω) :=
        ex_mono hμ step1
    _ = 1 / α * ∑ j ∈ range (N+1),
          ex μ (fun ω => ind (First (fun j ω => cavg μ (g j) f ω < ω₀) j) ω * cavg μ gF f ω) := by
        rw [ex_const_mul, ex_sum]
    _ ≤ 1 / α * ∑ j ∈ range (N+1),
          ω₀ * mass μ (First (fun j ω => cavg μ (g j) f ω < ω₀) j) := by
        gcongr with j hj
        exact step3 j hj
    _ = ω₀ / α * mass μ (fun ω => ∃ j ≤ N, cavg μ (g j) f ω < ω₀) := by
        rw [← Finset.mul_sum, sum_mass_first]; ring
    _ ≤ ω₀ / α * mass μ (fun _ => True) := by
        gcongr
        exact mass_le_univ hμ _

theorem mass_high_le {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → ℝ) {γ : Type*}
    (g : ℕ → Ω → γ) (hnest : ∀ j, Meas (g (j + 1)) (g j)) (N : ℕ) (t : ℝ) :
    t * mass μ (fun ω => ∃ j ≤ N, t < cavg μ (g j) f ω)
      ≤ ex μ (fun ω => ind (fun ω => ∃ j ≤ N, t < cavg μ (g j) f ω) ω * f ω) := by
  have measFg : ∀ j, Meas (g j) (First (fun j ω => t < cavg μ (g j) f ω) j) :=
    fun j => meas_first (fun j' hj' =>
      meas_prop_of (meas_cavg (meas_nest hnest hj') μ f) (fun r => t < r))
  calc t * mass μ (fun ω => ∃ j ≤ N, t < cavg μ (g j) f ω)
      = ∑ j ∈ range (N+1), t * mass μ (First (fun j ω => t < cavg μ (g j) f ω) j) := by
        rw [← Finset.mul_sum, sum_mass_first]
    _ ≤ ∑ j ∈ range (N+1),
          ex μ (fun ω => ind (First (fun j ω => t < cavg μ (g j) f ω) j) ω * cavg μ (g j) f ω) := by
        apply Finset.sum_le_sum
        intro j _
        unfold mass
        rw [← ex_const_mul]
        apply ex_mono hμ
        intro ω
        by_cases h : First (fun j ω => t < cavg μ (g j) f ω) j ω
        · rw [ind_pos h, one_mul, mul_one]; exact h.1.le
        · rw [ind_neg h]; simp
    _ = ∑ j ∈ range (N+1),
          ex μ (fun ω => ind (First (fun j ω => t < cavg μ (g j) f ω) j) ω * f ω) :=
        Finset.sum_congr rfl fun j _ => ex_mul_cavg hμ (meas_ind (measFg j)) f
    _ = ex μ (fun ω => ind (fun ω => ∃ j ≤ N, t < cavg μ (g j) f ω) ω * f ω) := by
        rw [← ex_sum]
        apply ex_congr
        intro ω
        rw [← Finset.sum_mul, sum_ind_first]

end Crossing

end Halving.Likelihood
