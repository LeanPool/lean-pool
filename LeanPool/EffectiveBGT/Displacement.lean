/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Bounds

/-! # Displacement in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {ι : Type} [Fintype ι]

open Classical in
omit [Fintype ι] in
theorem delta_congr (σ τ : Equiv.Perm ι) (x : ι → ℝ)
    (eq : ∀ i, x i ≠ 0 → σ i = τ i) : delta σ x = delta τ x := by
  funext i
  unfold delta
  by_cases a : x (σ.symm i) = 0
  · by_cases c : x (τ.symm i) = 0
    · rw [a, c]
    have w := eq _ c
    rw [Equiv.apply_symm_apply] at w
    rw [(Equiv.symm_apply_eq _).mpr w.symm]
  have w := eq _ a
  rw [Equiv.apply_symm_apply] at w
  rw [(Equiv.eq_symm_apply _).mpr w.symm]

open Classical in
theorem delta_mul (σ τ : Equiv.Perm ι) (x : ι → ℝ) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (p : normSq (delta σ x) ≤ a ^ 2 * c) (q : normSq (delta τ x) ≤ b ^ 2 * c) :
    normSq (delta (σ * τ) x) ≤ (a + b) ^ 2 * c := by
  have e : delta (σ * τ) x = delta σ x + fun i => delta τ x (σ.symm i) := by
    funext i
    change x i - x (τ.symm (σ.symm i)) = x i - x (σ.symm i) + (x (σ.symm i) - _)
    ring
  rw [e]
  apply normSq_add ha hb hc p
  exact (Equiv.sum_comp σ.symm (fun i => (delta τ x i) ^ 2)).le.trans q

variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}
variable {u : Window L A → ℝ}

open Classical in
theorem weighted_apply (x : Window L A → ℝ) (i : Window L A) :
    (weighted u *ᵥ x) i = u i * (L.kernel A *ᵥ (fun j => u j * x j)) i := by
  simp [mulVec, dotProduct, weighted, mul_sum, mul_assoc]

open Classical in
theorem kernel_contract (h : L.Covered K A) : OpSq (L.kernel A) 1 := by
  intro x
  let S := fun i : Window L A => univ.filter (fun j : Window L A => L.Edge A i j)
  have hn := card_pos h
  have b (i : Window L A) :
      ((L.kernel A *ᵥ x) i) ^ 2 ≤ ∑ j ∈ S i, (A.card : ℝ)⁻¹ * x j ^ 2 := by
    have e : (L.kernel A *ᵥ x) i = ∑ j ∈ S i, L.kernel A i j * x j := by
      exact (sum_subset (subset_univ (S i)) (by
        intro j _ hj
        have ne : ¬ L.Edge A i j := fun z => hj (mem_filter.mpr ⟨mem_univ _, z⟩)
        simp [kernel, ne])).symm
    rw [e, ← mul_sum]
    apply (sum_mul_sq_le_sq_mul_sq (S i) _ _).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ (S i)) (by intros; positivity)).trans
    simpa [weighted] using row_energy h (fun _ => 1) (by intro; simp) i
  apply (sum_le_sum (s := univ) (fun i _ => b i)).trans
  unfold S
  simp only [sum_filter]
  rw [sum_comm, one_mul]
  apply sum_le_sum
  intro j _
  simp_rw [show ∀ i : Window L A, L.Edge A i j ↔ L.Edge A j i from fun i =>
    ⟨fun p => reverse_edge h (x := i) (y := j) p, fun p => reverse_edge h (x := j) (y := i) p⟩]
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (row_card j)) (by positivity : 0 ≤ (A.card : ℝ)⁻¹)).trans_eq (mul_inv_cancel₀
        hn.ne'))

open Classical in
theorem weighted_contract (h : L.Covered K A) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    OpSq (weighted u) 1 := by
  intro x
  have d (v : Window L A → ℝ) : normSq (fun i => u i * v i) ≤ normSq v := by
    simpa using normSq_diag (v := u) (a := 1)
      (fun i => (abs_of_nonneg (hu i).1).le.trans (hu i).2) v
  let y := fun i => u i * x i
  rw [show weighted u *ᵥ x = fun i => u i * (L.kernel A *ᵥ y) i from funext (weighted_apply x)]
  exact (d _).trans ((kernel_contract h y).trans (mul_le_mul_of_nonneg_left (d x) zero_le_one))

open Classical in
theorem projection_support (h : L.Covered K A) {n : ℕ} (supp : Supported n u)
    {t : ℝ} (ht : 0 < t) (x : Window L A → ℝ) :
    Supported n (projection (hermitian h u) t *ᵥ x) := by
  obtain ⟨B, e, _⟩ := projection_factor (hermitian h u) ht le_rfl
  rw [e, ← mulVec_mulVec]
  intro i hi
  apply supp
  intro z
  exact hi (by rw [weighted_apply, z, zero_mul])

open Classical in
/-- Differentiate the two outer weights and the averaging operator.
The change of the output weight uses the squared row bound of J. -/
theorem weighted_delta (h : L.Covered K A) {n : ℕ} (supp : Supported n u)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (du : normSq (delta σ u) ≤ s * A.card)
    (dj : ∀ b : Window L A → ℝ, Supported n b →
      normSq (delta σ (L.kernel A *ᵥ b)) ≤ c * normSq b) :
    OpSq ((1 - shift σ) * weighted u) (2 * c + 2 * s) := by
  rw [op_delta]
  intro x
  let b := fun i => u i * x i
  let y := L.kernel A *ᵥ b
  have ub : ∀ i, |u i| ≤ 1 := fun i => (abs_of_nonneg (hu i).1).le.trans (hu i).2
  have nb : normSq b ≤ normSq x := by simpa using normSq_diag ub x
  have sb : Supported n b := fun i nz => supp i (left_ne_zero_of_mul nz)
  have bd : normSq (fun i => u i * delta σ y i) ≤ c * normSq b :=
    (show normSq (fun i => u i * delta σ y i) ≤ normSq (delta σ y) by
      simpa using normSq_diag ub (delta σ y)).trans (dj b sb)
  have row (i : Window L A) : y i ^ 2 ≤ (A.card : ℝ)⁻¹ * normSq b := by
    refine (sum_mul_sq_le_sq_mul_sq univ (L.kernel A i) b).trans ?_
    apply mul_le_mul_of_nonneg_right _ (normSq_nonneg _)
    simpa [weighted] using row_energy h (fun _ => 1) (by intro; simp) i
  have err : normSq (fun i => -(delta σ u i) * y (σ.symm i)) ≤ s * normSq b := by
    calc
      _ ≤ normSq (delta σ u) * ((A.card : ℝ)⁻¹ * normSq b) := by
        unfold normSq
        rw [sum_mul]
        apply sum_le_sum
        intro i _
        rw [mul_pow, neg_sq]
        exact mul_le_mul_of_nonneg_left (row _) (sq_nonneg _)
      _ ≤ (s * A.card) * ((A.card : ℝ)⁻¹ * normSq b) :=
        mul_le_mul_of_nonneg_right du (mul_nonneg (by positivity) (normSq_nonneg _))
      _ = _ := by have := card_pos h; field_simp
  have e : delta σ (weighted u *ᵥ x) =
      (fun i => u i * delta σ y i) - (fun i => -(delta σ u i) * y (σ.symm i)) := by
    funext i
    simp only [delta, weighted_apply, Pi.sub_apply, y, b]
    ring
  rw [e]
  refine (norm_sub _ _).trans ?_
  linarith only [bd, err, mul_le_mul_of_nonneg_left nb hc, mul_le_mul_of_nonneg_left nb hs]

variable {P : Matrix (Window L A) (Window L A) ℝ}

open Classical in
theorem displacement_mul (h : L.Covered K A)
    (supp : ∀ x, Supported 36 (P *ᵥ x)) {v w : G} (hg : g ∈ L.power A 12)
    {τ π : Equiv.Perm (Window L A)} (ev : Extends v σ) (eg : Extends g τ)
    (ew : Extends w π) (m : L.mul v g w) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p : OpSq ((1 - shift σ) * P) (a ^ 2)) (q : OpSq ((1 - shift τ) * P) (b ^ 2)) :
    OpSq ((1 - shift π) * P) ((a + b) ^ 2) := by
  rw [op_delta]
  intro x
  have eq : delta π (P *ᵥ x) = delta (σ * τ) (P *ᵥ x) := by
    apply delta_congr
    intro i nz
    have hi := supp x i nz
    have hi' := pad h hi (n := 60) (by decide) (by decide)
    have t := eg i hi'
    exact Subtype.ext (L.assoc m t (ew i hi') (ev (τ i) (pad h (joined h hg hi (by decide) t) (by
        decide) (by decide))))
  rw [eq]
  exact delta_mul _ _ _ ha hb (normSq_nonneg _) (op_delta.mp p _) (op_delta.mp q _)

open Classical in
/-- The path can have arbitrarily many steps. Only the proper prefixes
need to lie inside A⁴, and the final displacement is independent of
the permutation extension at the endpoint. -/
theorem walk_displacement (h : L.Covered K A)
    (supp : ∀ x, Supported 36 (P *ᵥ x)) {V : Set G} {w : G → ℕ} {cap : ℕ}
    (pos : ∀ v ∈ V, 0 < w v) {a : ℝ} (ha : 0 ≤ a)
    (step : ∀ v ∈ V, ∃ τ : Equiv.Perm (Window L A), Extends v τ ∧
      OpSq ((1 - shift τ) * P) ((a * w v) ^ 2))
    {n : ℕ} (path : L.Walk A V w L.e g n) (le : n ≤ radius L A V w cap)
    (ext : Extends g σ) : OpSq ((1 - shift σ) * P) ((a * n) ^ 2) := by
  induction path generalizing σ with
  | nil =>
    rw [op_delta]
    intro x
    have e : delta σ (P *ᵥ x) = delta 1 (P *ᵥ x) :=
      delta_congr _ _ _ fun i nz => Subtype.ext
        (L.unique (ext i (pad h (supp x i nz) (by decide) (by decide))) (L.left _))
    rw [e]
    simp [normSq, delta, pull_end]
  | @step x y v n prev hv m _ ih =>
    have pv := pos v hv
    have hx := pad h (safe (cap := cap) prev (by omega)) (n := 12) (by decide) (by decide)
    obtain ⟨τ, et⟩ := extend_shift h hx
    obtain ⟨π, ep, p⟩ := step v hv
    rw [Nat.cast_add, mul_add, add_comm]
    exact displacement_mul h supp hx ep et ext m (by positivity) (by positivity)
      p (ih (by omega) et)

end BGT.Local.Paths
