/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Grade.Runs
public import LeanPool.C185WholeSquare.C185End.Marginal

/-!
# Path in grade
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Square
namespace C185Grade
theorem connected_length {m : ℕ} {a : Cell m} (ha : ∀ i, a i ≠ 0) {d : Fin (m + 1) → ℕ}
    (D : Profile (arrows a) d) : m≤2*(∑ i, d i) := by
  have per (e : Fin m) : 1≤d e.castSucc + d e.succ := by
    have nz := ha e
    rcases show a e=1 ∨ a e=2 by have := (a e).isLt; omega with h|h
    · have v := D.step _ _ ⟨e,.inl ⟨h,rfl,rfl⟩⟩; omega
    · have v := D.step _ _ ⟨e,.inr ⟨h,rfl,rfl⟩⟩; omega
  have h := Finset.sum_le_sum (s := Finset.univ) fun e _ => per e
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,
    Finset.sum_add_distrib] at h
  have h' := Fin.sum_univ_castSucc d
  have h'' := Fin.sum_univ_succ d
  omega

/-- Only connected words of at most six edges can contribute a moment below cost four. -/
theorem finite_generators {μ ν : Measure ℝ} {c b : ℝ}
    (M : ∀ m, m ≤ 6 → ∀ a : Cell m, (∀ e, a e≠0) → Matched (arrows a) μ ν c b) :
    RunsMatch μ ν c b := by
  intro m a h d D he
  exact M m (by have := connected_length h D; omega) a h d D he

theorem fixed_path_tv (m : ℕ) {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {c b r t : ℝ}
    (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν b t) (M : RunsMatch μ ν
      c b) :
    Fourth r t (fun s => C185Poisson.tv (cellMass m μ s) (cellMass m ν s)) := by
  classical
  choose C non bd using matched_run_products H K M m
  let B (y : Cell m) := ∑ a, |signed y a| * C a
  have hp (y : Cell m) : 0≤ B y := Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (non a)
  refine ⟨(∑ y, B y)/2,div_nonneg (Finset.sum_nonneg fun y _ => hp y) (by norm_num),?_⟩
  intro s hs h1 hr ht
  have bound (y : Cell m) : |cellMass m μ s y - cellMass m ν s y|≤B y*s^4 := by
    rw [ternary_inversion (cellMass m μ s) y,ternary_inversion (cellMass m ν s) y,
      ←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    unfold B; rw [Finset.sum_mul]; apply Finset.sum_le_sum
    intro a _; rw [←mul_sub,abs_mul,mul_assoc,physical_test a H h1,physical_test a K h1]
    exact mul_le_mul_of_nonneg_left (bd a s hs h1 hr ht) (abs_nonneg _)
  dsimp only; unfold C185Poisson.tv; rw [tsum_fintype]
  rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))]
  have key := Finset.sum_le_sum (s := Finset.univ) fun y _ => bound y
  rw [←Finset.sum_mul] at key; linarith

/-- Actual 41-letter readout used in the physical square reverse channel, not a surrogate. -/
theorem fixed_window_tv {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {c b r t : ℝ}
    (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν b t) (M : RunsMatch μ ν
      c b) :
    Fourth r t (fun s => C185Poisson.tv (C185Multi.window μ s) (C185Multi.window ν s)) := by
  obtain ⟨C,hC,h⟩ := fixed_path_tv 41 H K M
  refine ⟨C,hC,?_⟩; intro s hs h1 hr ht
  have eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : C185Multi.window ρ s = C185Multi.push
    C185End.tag (cellMass 41 ρ s) := by
    change C185Collar.law (oneBlock 41 ρ) (C185End.tag ∘ cell 41 s) = C185Multi.push _
      (C185Collar.law _ _)
    exact (C185Multi.push_observe _ _ (fun y => measurable_cell _ _ (measurableSet_singleton
      y)) _).symm
  dsimp only; rw [eq,eq]
  have pos (u v : C185Screen.Wrd × Fin 3 → ℝ) : 0≤C185Poisson.tv u v :=
    div_nonneg (tsum_nonneg fun _ => abs_nonneg _) (by norm_num)
  have w := h s hs h1 hr ht
  dsimp only at w
  rw [abs_of_nonneg (pos _ _)]
  exact (C185Multi.push_contract ..).trans ((le_abs_self _).trans w)
end C185Grade
