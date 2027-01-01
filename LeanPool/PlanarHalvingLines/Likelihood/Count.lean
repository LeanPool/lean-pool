/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Likelihood.Separation

/-! # Restricted masses and conditional averages -/

@[expose] public section

namespace Halving.Likelihood

open Finset

variable {Ω : Type*}

section Restrict

/-- The restr given by `fun x => μ x * ind E x`. -/
noncomputable def restr (μ : Ω → ℝ) (E : Ω → Prop) : Ω → ℝ := fun x => μ x * ind E x

theorem restr_nonneg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (E : Ω → Prop) (ω : Ω) :
    0 ≤ restr μ E ω :=
  mul_nonneg (hμ ω) (ind_nonneg E ω)

variable [Fintype Ω]

theorem mass_restr (μ : Ω → ℝ) (E F : Ω → Prop) :
    mass (restr μ E) F = mass μ (fun x => E x ∧ F x) := by
  unfold mass ex restr
  apply Finset.sum_congr rfl
  intro x _
  rw [ind_and]; ring

theorem mass_restr_univ (μ : Ω → ℝ) (E : Ω → Prop) :
    mass (restr μ E) (fun _ => True) = mass μ E := by
  rw [mass_restr]
  unfold mass
  apply ex_congr
  intro x
  by_cases h : E x
  · rw [ind_pos (E := fun x => E x ∧ True) ⟨h, trivial⟩, ind_pos h]
  · rw [ind_neg (E := fun x => E x ∧ True) (fun h' => h h'.1), ind_neg h]

theorem cavg_restr {β : Type*} (μ : Ω → ℝ) {G : Ω → β} {E : Ω → Prop} (hE : Meas G E)
    (f : Ω → ℝ) {ω : Ω} (hω : E ω) : cavg (restr μ E) G f ω = cavg μ G f ω := by
  have key : ∀ x, ind (fun y => G y = G ω) x * ind E x = ind (fun y => G y = G ω) x := by
    intro x
    by_cases h : G x = G ω
    · rw [ind_pos (E := fun y => G y = G ω) h, ind_pos (Eq.mpr (hE x ω h) hω), one_mul]
    · rw [ind_neg (E := fun y => G y = G ω) h, zero_mul]
  unfold cavg amass mass ex restr
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    change μ x * ind E x * (ind (fun y => G y = G ω) x * f x) =
      μ x * (ind (fun y => G y = G ω) x * f x)
    calc μ x * ind E x * (ind (fun y => G y = G ω) x * f x)
        = μ x * ((ind (fun y => G y = G ω) x * ind E x) * f x) := by ring
      _ = μ x * (ind (fun y => G y = G ω) x * f x) := by rw [key x]
  · apply Finset.sum_congr rfl
    intro x _
    show μ x * ind E x * ind (fun y => G y = G ω) x = μ x * ind (fun y => G y = G ω) x
    calc μ x * ind E x * ind (fun y => G y = G ω) x
        = μ x * (ind (fun y => G y = G ω) x * ind E x) := by ring
      _ = μ x * ind (fun y => G y = G ω) x := by rw [key x]

theorem mass_restr_congr {μ : Ω → ℝ} {E F F' : Ω → Prop} (h : ∀ ω, E ω → (F ω ↔ F' ω)) :
    mass (restr μ E) F = mass (restr μ E) F' := by
  unfold mass ex restr
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : E x
  · by_cases hF : F x
    · rw [ind_pos hF, ind_pos ((h x hx).1 hF)]
    · rw [ind_neg hF, ind_neg (fun h' => hF ((h x hx).2 h'))]
  · rw [ind_neg hx]; ring

theorem mass_sepExc_restrict_le {γ δ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (g : ℕ → Ω → γ) (hnest : ∀ j, Meas (g (j + 1)) (g j)) (gF : Ω → δ) (N : ℕ)
    (hF : ∀ j ≤ N, Meas gF (g j)) (M : ℕ) (cand : Fin M → Ω → Prop) {α ω₀ : ℝ}
    (hα : 0 < α) (hω₀ : 0 ≤ ω₀) {E : Ω → Prop} (hE : Meas (g 0) E) :
    mass μ (fun ω => E ω ∧ SepExc μ g gF N M cand α ω₀ ω) ≤ M * (ω₀ / α) * mass μ E := by
  have hEj : ∀ j, Meas (g j) E := fun j => (meas_nest hnest (Nat.zero_le j)).trans hE
  have hEF : Meas gF E := (hF 0 (Nat.zero_le N)).trans hE
  rw [← mass_restr, ← mass_restr_univ μ E]
  have hcongr : mass (restr μ E) (SepExc μ g gF N M cand α ω₀) =
      mass (restr μ E) (SepExc (restr μ E) g gF N M cand α ω₀) := by
    apply mass_restr_congr
    intro ω hω
    have h1 : ∀ f, cavg (restr μ E) gF f ω = cavg μ gF f ω := fun f => cavg_restr μ hEF f hω
    have h2 : ∀ j f, cavg (restr μ E) (g j) f ω = cavg μ (g j) f ω :=
      fun j f => cavg_restr μ (hEj j) f hω
    simp only [SepExc, h1, h2]
  rw [hcongr]
  exact mass_sepExc_le (restr_nonneg hμ E) g hnest gF N hF M cand hα hω₀

theorem sum_mass_fiber_and {β : Type*} [DecidableEq β] (μ : Ω → ℝ) (G : Ω → β)
    (F : Ω → Prop) :
    ∑ a ∈ univ.image G, mass μ (fun ω => G ω = a ∧ F ω) = mass μ F := by
  unfold mass ex
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single (G ω)]
  · by_cases h : F ω
    · rw [ind_pos (E := fun x => G x = G ω ∧ F x) ⟨rfl, h⟩, ind_pos h]
    · rw [ind_neg (E := fun x => G x = G ω ∧ F x) (fun h' => h h'.2), ind_neg h]
  · intro b _ hb
    exact ind_neg (E := fun x => G x = b ∧ F x) (fun h' => hb h'.1.symm)
  · intro h
    exact absurd (Finset.mem_image_of_mem G (Finset.mem_univ ω)) h

theorem mass_ratioExc_restrict_vals_le {γ δ κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (s : Ω → κ) (g : ℕ → Ω → γ) (hnest : ∀ j, Meas (g (j + 1)) (g j)) (gF : Ω → δ) (N : ℕ)
    (hF : ∀ j ≤ N, Meas gF (g j)) (B : ℕ) (T : Finset κ) (hT : T.card ≤ 2 ^ B) (u : ℝ)
    {E : Ω → Prop} (hE : Meas (g 0) E) (hvals : ∀ x, E x → μ x ≠ 0 → s x ∈ T) :
    mass μ (fun ω => E ω ∧ RatioExc μ s g gF N u ω) ≤ ratioBound B u * mass μ E := by
  have hEj : ∀ j, Meas (g j) E := fun j => (meas_nest hnest (Nat.zero_le j)).trans hE
  have hEF : Meas gF E := (hF 0 (Nat.zero_le N)).trans hE
  rw [← mass_restr, ← mass_restr_univ μ E]
  have hcongr : mass (restr μ E) (RatioExc μ s g gF N u) =
      mass (restr μ E) (RatioExc (restr μ E) s g gF N u) := by
    apply mass_restr_congr
    intro ω hω
    have h1 : ∀ f, cavg (restr μ E) gF f ω = cavg μ gF f ω := fun f => cavg_restr μ hEF f hω
    have h2 : ∀ j f, cavg (restr μ E) (g j) f ω = cavg μ (g j) f ω :=
      fun j f => cavg_restr μ (hEj j) f hω
    simp only [RatioExc, pv, h1, h2]
  rw [hcongr]
  refine mass_ratioExc_le_of_vals (restr_nonneg hμ E) s g hnest gF N hF B T hT ?_ u
  intro x hx
  have hEx : E x := by
    by_contra hn
    apply hx
    simp [restr, ind_neg hn]
  exact hvals x hEx (fun h0 => hx (by simp [restr, h0]))

theorem mass_ratioExc_restrict_le {γ δ κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (s : Ω → κ) (g : ℕ → Ω → γ) (hnest : ∀ j, Meas (g (j + 1)) (g j)) (gF : Ω → δ) (N : ℕ)
    (hF : ∀ j ≤ N, Meas gF (g j)) (B : ℕ)
    (hvals : ∀ ω, ∃ T : Finset κ, T.card ≤ 2 ^ B ∧ ∀ x, g 0 x = g 0 ω → μ x ≠ 0 → s x ∈ T)
    (u : ℝ) {E : Ω → Prop} (hE : Meas (g 0) E) :
    mass μ (fun ω => E ω ∧ RatioExc μ s g gF N u ω) ≤ ratioBound B u * mass μ E := by
  classical
  rw [← sum_mass_fiber_and μ (g 0) (fun ω => E ω ∧ RatioExc μ s g gF N u ω),
    ← sum_mass_fiber_and μ (g 0) E, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨ω₀, -, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨T, hT, hTv⟩ := hvals ω₀
  have hEa : Meas (g 0) (fun ω => g 0 ω = g 0 ω₀ ∧ E ω) := by
    intro ω ω' e
    have h := hE ω ω' e
    dsimp only
    rw [e, h]
  have := mass_ratioExc_restrict_vals_le hμ s g hnest gF N hF B T hT u hEa
    (fun x hx hμx => hTv x hx.1 hμx)
  calc mass μ (fun ω => g 0 ω = g 0 ω₀ ∧ E ω ∧ RatioExc μ s g gF N u ω)
      = mass μ (fun ω => (g 0 ω = g 0 ω₀ ∧ E ω) ∧ RatioExc μ s g gF N u ω) := by
        simp only [and_assoc]
    _ ≤ _ := this

end Restrict

section Counting

variable [Fintype Ω]

open Classical in
theorem sum_mass_le_count {ι : Type*} (I : Finset ι) {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (Pos Exc : ι → Ω → Prop) {b K : ℝ} (hb : 0 ≤ b)
    (hloc : ∀ i ∈ I, mass μ (fun ω => Pos i ω ∧ Exc i ω) ≤ b * mass μ (Pos i))
    (hK : ∀ ω, ((I.filter (fun i => Pos i ω)).card : ℝ) ≤ K) :
    ∑ i ∈ I, mass μ (fun ω => Pos i ω ∧ Exc i ω) ≤ b * K * mass μ (fun _ => True) := by
  have hcount : ∀ ω, ∑ i ∈ I, ind (Pos i) ω = ((I.filter (fun i => Pos i ω)).card : ℝ) := by
    intro ω
    simp only [ind]
    rw [Finset.sum_boole]
  calc ∑ i ∈ I, mass μ (fun ω => Pos i ω ∧ Exc i ω) ≤ ∑ i ∈ I, b * mass μ (Pos i) :=
        Finset.sum_le_sum hloc
    _ = b * ex μ (fun ω => ∑ i ∈ I, ind (Pos i) ω) := by
        rw [← Finset.mul_sum, ex_sum]; rfl
    _ ≤ b * ex μ (fun ω => K * ind (fun _ => True) ω) := by
        apply mul_le_mul_of_nonneg_left _ hb
        apply ex_mono hμ
        intro ω
        rw [hcount, ind_pos (E := fun _ => True) trivial, mul_one]
        exact hK ω
    _ = b * K * mass μ (fun _ => True) := by
        rw [ex_const_mul]; unfold mass; ring

end Counting

end Halving.Likelihood
