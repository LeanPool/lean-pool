/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Derangement.DerangementAndSpike
public import LeanPool.LiebPermanentalDominance.Lieb.Derangement.ElementaryFS
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Derangement bounds for normalized immanants

This file proves the derangement bounds in `paper/paper.tex` (including the
subdiagram form with arbitrary box constants) on the support-`k`
derangement sums `T_k` of a normalized immanant `I_p(1 + E)`.

## Main results

* `Lieb.sum_cycleType_prod_norm_le`: the sum of `∏ |E_{i σ(i)}|` over a
  conjugacy class of fixed-point-free type `π₀ ∈ S_k`, embedded in `S_n`, is at most
  `‖E‖_F^k |Class(π₀)| / k!`.
* `Lieb.norm_derangSum_le_sum_fpf`: the master bound
  `|T_k| ≤ ‖E‖_F^k (k!)⁻¹ ∑_{π ∈ S_k fixed-point-free} |χ^p(π) / f^p|`.
* `Lieb.classFun_eq_zero_of_orthogonal`, `Lieb.spechtChar_embedPerm_eq_sum_skew`,
  `Lieb.sum_norm_sq_spechtChar_embedPerm`: completeness of the Specht characters of `S_k`, the
  character form `χ^p|_{S_k} = ∑_μ f^{p/μ} χ^μ` of Young's rule, and Parseval
  `(k!)⁻¹ ∑_{π ∈ S_k} |χ^p(π)|² = ∑_μ (f^{p/μ})²`.
* `Lieb.norm_derangSum_le_orthogonality`: the `S_k`-orthogonality bound
  `|T_k| ≤ ‖E‖_F^k (∑_{μ ⊢ k} (f^{p/μ} / f^p)²)^{1/2}`, and its Naruse form
  `Lieb.norm_derangSum_le_naruse`.
* `Lieb.derangement_bound_of_box`: for all box constants
  `C_box, H_box ≥ 1` there are `c_eff, c_der > 0` and `N₀` such that
  `Re I_p(1 + E) ≤ exp(c_der ‖E‖_F² / √N)` whenever `N ≥ N₀`, `p_1 ≤ C_box √N`,
  `p'_1 ≤ H_box √N`, and `E` has zero diagonal and `‖E‖_F ≤ c_eff N^{1/3}`;
  `Lieb.derangement_bound_qual` specializes to `C_box = 21`, `H_box = 2`.

None of these bounds needs `E` to be Hermitian: they only use the entries `|E_{ij}|`.

## Method

The key identity is that the map `(f, π) ↦ π.viaFintypeEmbedding f` from injections
`f : Fin k ↪ Fin n` and fixed-point-free `π ∈ S_k` onto the permutations of `S_n` with support
size `k` is exactly `k!`-to-one. The product `∏_x B_{f(x) f(π x)}` over all (not necessarily
injective) `f : Fin k → Fin n` is bounded by `‖B‖_F^k` by contracting one index at a time
(`Lieb.sum_prod_le_prod_rfrob`), using `‖MN‖_F ≤ ‖M‖_F ‖N‖_F` and `tr(MN) ≤ ‖M‖_F ‖N‖_F`.
-/

public section

namespace Lieb

open Equiv Finset

/-! ### Frobenius bounds for real matrices and index contraction -/

section Contraction

variable {ι : Type*} [Fintype ι]

/-- The Frobenius norm of a real square matrix. -/
@[expose] noncomputable def rfrob (M : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, M i j ^ 2)

theorem rfrob_nonneg (M : Matrix ι ι ℝ) : 0 ≤ rfrob M := Real.sqrt_nonneg _

theorem sum_sq_mul_apply_le (M N : Matrix ι ι ℝ) :
    ∑ i, ∑ j, (M * N) i j ^ 2 ≤ (∑ i, ∑ l, M i l ^ 2) * ∑ l, ∑ j, N l j ^ 2 := by
  have h : ∀ i j, (M * N) i j ^ 2 ≤ (∑ l, M i l ^ 2) * ∑ l, N l j ^ 2 := fun i j => by
    rw [Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc ∑ i, ∑ j, (M * N) i j ^ 2 ≤ ∑ i, ∑ j, (∑ l, M i l ^ 2) * ∑ l, N l j ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = (∑ i, ∑ l, M i l ^ 2) * ∑ l, ∑ j, N l j ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]

theorem rfrob_mul_le (M N : Matrix ι ι ℝ) : rfrob (M * N) ≤ rfrob M * rfrob N := by
  unfold rfrob
  exact (Real.sqrt_le_sqrt (sum_sq_mul_apply_le M N)).trans (le_of_eq (Real.sqrt_mul
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => sq_nonneg _) _))

theorem trace_mul_le_rfrob (M N : Matrix ι ι ℝ) :
    ∑ i, (M * N) i i ≤ rfrob M * rfrob N := by
  simp only [Matrix.mul_apply]
  rw [← Finset.sum_product' (f := fun i l => M i l * N l i)]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ (fun q : ι × ι => M q.1 q.2)
    (fun q : ι × ι => N q.2 q.1)).trans (le_of_eq ?_)
  unfold rfrob
  congr 2
  · rw [Finset.sum_product' (f := fun i l => M i l ^ 2)]
  · rw [Finset.sum_product' (f := fun i l => N l i ^ 2), Finset.sum_comm]

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype ι] [Fintype α] in
theorem update_piSplitAt_symm (y : α) (j : ι) (p : ι × ({i // i ≠ y} → ι)) :
    Function.update ((Equiv.piSplitAt y (fun _ => ι)).symm p) y j =
      (Equiv.piSplitAt y (fun _ => ι)).symm (j, p.2) := by
  ext x
  by_cases h : x = y
  · subst h; simp [Equiv.piSplitAt_symm_apply]
  · simp [Equiv.piSplitAt_symm_apply, h]

theorem sum_sum_update (y : α) (G : (α → ι) → ℝ) :
    ∑ f : α → ι, ∑ j : ι, G (Function.update f y j) = Fintype.card ι * ∑ f, G f := by
  have h1 := (Equiv.piSplitAt y (fun _ : α => ι)).symm.sum_comp
    (fun f => ∑ j : ι, G (Function.update f y j))
  have h2 := (Equiv.piSplitAt y (fun _ : α => ι)).symm.sum_comp G
  rw [← h1, ← h2]
  simp only [update_piSplitAt_symm]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_comm]

/-- The contracted product sum `∑_{f : α → ι} ∏_{x ∈ s} M_x(f x, f (π x))`. -/
@[expose] noncomputable def cycSum (s : Finset α) (π : Perm α) (M : α → Matrix ι ι ℝ) : ℝ :=
  ∑ f : α → ι, ∏ x ∈ s, M x (f x) (f (π x))

/-- The weight of a point in the contraction bound: the trace at a fixed point, and the
Frobenius norm elsewhere. -/
@[expose] noncomputable def cycWeight (π : Perm α) (M : α → Matrix ι ι ℝ) (x : α) : ℝ :=
  if π x = x then ∑ i, M x i i else rfrob (M x)

omit [Fintype α] in
theorem cycWeight_nonneg (π : Perm α) {M : α → Matrix ι ι ℝ} (hM : ∀ x i j, 0 ≤ M x i j)
    (x : α) : 0 ≤ cycWeight π M x := by
  unfold cycWeight
  split_ifs
  · exact Finset.sum_nonneg fun i _ => hM x i i
  · exact rfrob_nonneg _

theorem cycSum_empty (π : Perm α) (M : α → Matrix ι ι ℝ) :
    cycSum ∅ π M = (Fintype.card ι : ℝ) ^ Fintype.card α := by
  simp [cycSum]

/-- Contracting a fixed point `y` of `π`. -/
theorem card_mul_cycSum_of_fixed {s : Finset α} {π : Perm α} (M : α → Matrix ι ι ℝ)
    {y : α} (hy : y ∈ s) (hπy : π y = y) :
    (Fintype.card ι : ℝ) * cycSum s π M = (∑ i, M y i i) * cycSum (s.erase y) π M := by
  unfold cycSum
  rw [← sum_sum_update y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hrest : ∀ j, ∏ x ∈ s.erase y, M x (Function.update f y j x)
      (Function.update f y j (π x)) = ∏ x ∈ s.erase y, M x (f x) (f (π x)) := fun j =>
    Finset.prod_congr rfl fun x hx => by
      have hxy : x ≠ y := Finset.ne_of_mem_erase hx
      have hπx : π x ≠ y := fun h => hxy (π.injective (h.trans hπy.symm))
      rw [Function.update_of_ne hxy, Function.update_of_ne hπx]
  simp_rw [← Finset.mul_prod_erase s _ hy, hπy, Function.update_self, hrest, Finset.sum_mul]

/-- Contracting a point `y = π x₀` with `π y ≠ y` into its predecessor `x₀`. -/
theorem card_mul_cycSum_of_ne {s : Finset α} {π : Perm α} (M : α → Matrix ι ι ℝ)
    {x₀ y : α} (hx₀ : x₀ ∈ s) (hy : y ∈ s) (hπx₀ : π x₀ = y) (hπy : π y ≠ y) :
    (Fintype.card ι : ℝ) * cycSum s π M =
      cycSum (s.erase y) (π * Equiv.swap x₀ y) (Function.update M x₀ (M x₀ * M y)) := by
  have hx₀y : x₀ ≠ y := fun h => hπy (by rwa [h] at hπx₀)
  unfold cycSum
  rw [← sum_sum_update y]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hx₀' : x₀ ∈ s.erase y := Finset.mem_erase.2 ⟨hx₀y, hx₀⟩
  rw [← Finset.mul_prod_erase (s.erase y) _ hx₀']
  have hrest : ∀ j, ∏ x ∈ (s.erase y).erase x₀, M x (Function.update f y j x)
      (Function.update f y j (π x)) =
      ∏ x ∈ (s.erase y).erase x₀, Function.update M x₀ (M x₀ * M y) x (f x)
        (f ((π * Equiv.swap x₀ y) x)) := fun j =>
    Finset.prod_congr rfl fun x hx => by
      have hxx₀ : x ≠ x₀ := Finset.ne_of_mem_erase hx
      have hxy : x ≠ y := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hπx : π x ≠ y := fun h => hxx₀ (π.injective (h.trans hπx₀.symm))
      rw [Function.update_of_ne hxy, Function.update_of_ne hπx, Function.update_of_ne hxx₀,
        Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxx₀ hxy]
  have hsplit : ∀ j, ∏ x ∈ s, M x (Function.update f y j x) (Function.update f y j (π x)) =
      M x₀ (f x₀) j * M y j (f (π y)) *
        ∏ x ∈ (s.erase y).erase x₀, M x (Function.update f y j x)
          (Function.update f y j (π x)) := fun j => by
    rw [← Finset.mul_prod_erase s _ hy, ← Finset.mul_prod_erase (s.erase y) _ hx₀', hπx₀,
      Function.update_self, Function.update_of_ne hx₀y, Function.update_of_ne hπy]
    ring
  simp_rw [hsplit, hrest, ← Finset.sum_mul]
  congr 1
  rw [Function.update_self, Perm.mul_apply, Equiv.swap_apply_left, Matrix.mul_apply]

omit [Fintype α] in
theorem cycWeight_update_le {π : Perm α} {M : α → Matrix ι ι ℝ} {x₀ y : α}
    (hπx₀ : π x₀ = y) (hπy : π y ≠ y) :
    cycWeight (π * Equiv.swap x₀ y) (Function.update M x₀ (M x₀ * M y)) x₀ ≤
      cycWeight π M x₀ * cycWeight π M y := by
  have hx₀y : x₀ ≠ y := fun h => hπy (by rwa [h] at hπx₀)
  have h1 : cycWeight π M x₀ = rfrob (M x₀) := by
    rw [cycWeight, ite_eq_right (by rw [hπx₀]; exact Ne.symm hx₀y)]
  have h2 : cycWeight π M y = rfrob (M y) := by rw [cycWeight, ite_eq_right hπy]
  rw [h1, h2, cycWeight, Function.update_self]
  split_ifs
  · exact trace_mul_le_rfrob _ _
  · exact rfrob_mul_le _ _

omit [Fintype α] in
theorem cycWeight_update_of_ne {π : Perm α} {M : α → Matrix ι ι ℝ} {x₀ y x : α}
    (hxx₀ : x ≠ x₀) (hxy : x ≠ y) :
    cycWeight (π * Equiv.swap x₀ y) (Function.update M x₀ (M x₀ * M y)) x =
      cycWeight π M x := by
  rw [cycWeight, cycWeight, Function.update_of_ne hxx₀, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne hxx₀ hxy]

/-- **Contraction bound**: if `s` is `π`-invariant and all `M_x` are entrywise nonnegative,
then `|ι|^{|s|} ∑_f ∏_{x ∈ s} M_x(f x, f(π x)) ≤ |ι|^{|α|} ∏_{x ∈ s} w(x)`, where `w(x)` is
`tr M_x` at fixed points of `π` and `‖M_x‖_F` elsewhere. -/
theorem card_pow_mul_cycSum_le : ∀ (m : ℕ) (s : Finset α) (π : Perm α)
    (M : α → Matrix ι ι ℝ), s.card = m → (∀ x, x ∈ s ↔ π x ∈ s) → (∀ x i j, 0 ≤ M x i j) →
    (Fintype.card ι : ℝ) ^ m * cycSum s π M ≤
      (Fintype.card ι : ℝ) ^ Fintype.card α * ∏ x ∈ s, cycWeight π M x
  | 0, s, π, M, hs, _, _ => by
    rw [Finset.card_eq_zero.1 hs, cycSum_empty]
    simp
  | m + 1, s, π, M, hs, hinv, hM => by
    obtain ⟨y, hy⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
    have hcard : (s.erase y).card = m := by rw [Finset.card_erase_of_mem hy, hs]; rfl
    have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    by_cases hπy : π y = y
    · have hinv' : ∀ x, x ∈ s.erase y ↔ π x ∈ s.erase y := fun x => by
        simp only [Finset.mem_erase]
        constructor
        · rintro ⟨hxy, hx⟩
          exact ⟨fun h => hxy (π.injective (h.trans hπy.symm)), (hinv x).1 hx⟩
        · rintro ⟨hxy, hx⟩
          exact ⟨fun h => hxy (h ▸ hπy), (hinv x).2 hx⟩
      have ih := card_pow_mul_cycSum_le m (s.erase y) π M hcard hinv' hM
      have htr : 0 ≤ ∑ i, M y i i := Finset.sum_nonneg fun i _ => hM y i i
      calc (Fintype.card ι : ℝ) ^ (m + 1) * cycSum s π M
          = (Fintype.card ι : ℝ) ^ m * ((Fintype.card ι : ℝ) * cycSum s π M) := by ring
        _ = (∑ i, M y i i) * ((Fintype.card ι : ℝ) ^ m * cycSum (s.erase y) π M) := by
          rw [card_mul_cycSum_of_fixed M hy hπy]; ring
        _ ≤ (∑ i, M y i i) * ((Fintype.card ι : ℝ) ^ Fintype.card α *
            ∏ x ∈ s.erase y, cycWeight π M x) := mul_le_mul_of_nonneg_left ih htr
        _ = (Fintype.card ι : ℝ) ^ Fintype.card α * ∏ x ∈ s, cycWeight π M x := by
          rw [← Finset.mul_prod_erase s _ hy, cycWeight, ite_eq_left hπy]; ring
    · set x₀ := π⁻¹ y with hx₀def
      have hπx₀ : π x₀ = y := by simp [hx₀def]
      have hx₀ : x₀ ∈ s := (hinv x₀).2 (hπx₀ ▸ hy)
      have hx₀y : x₀ ≠ y := fun h => hπy (by rwa [h] at hπx₀)
      set π' := π * Equiv.swap x₀ y
      set M' := Function.update M x₀ (M x₀ * M y)
      have hπ'x₀ : π' x₀ = π y := by simp [π']
      have hπ'y : π' y = y := by simp [π', hπx₀]
      have hπ'x : ∀ x, x ≠ x₀ → x ≠ y → π' x = π x := fun x h1 h2 => by
        simp [π', Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hinv' : ∀ x, x ∈ s.erase y ↔ π' x ∈ s.erase y := fun x => by
        simp only [Finset.mem_erase]
        by_cases h1 : x = x₀
        · subst h1
          rw [hπ'x₀]
          exact ⟨fun _ => ⟨hπy, (hinv y).1 hy⟩, fun _ => ⟨hx₀y, hx₀⟩⟩
        by_cases h2 : x = y
        · subst h2
          simp [hπ'y]
        rw [hπ'x x h1 h2]
        have h3 : π x ≠ y := fun h => h1 (π.injective (h.trans hπx₀.symm))
        exact ⟨fun ⟨_, hx⟩ => ⟨h3, (hinv x).1 hx⟩, fun ⟨_, hx⟩ => ⟨h2, (hinv x).2 hx⟩⟩
      have hM' : ∀ x i j, 0 ≤ M' x i j := fun x i j => by
        by_cases h : x = x₀
        · subst h
          simp only [M', Function.update_self, Matrix.mul_apply]
          exact Finset.sum_nonneg fun l _ => mul_nonneg (hM _ _ _) (hM _ _ _)
        · simp only [M', Function.update_of_ne h]
          exact hM x i j
      have ih := card_pow_mul_cycSum_le m (s.erase y) π' M' hcard hinv' hM'
      have hx₀' : x₀ ∈ s.erase y := Finset.mem_erase.2 ⟨hx₀y, hx₀⟩
      have hw : ∏ x ∈ s.erase y, cycWeight π' M' x ≤ ∏ x ∈ s, cycWeight π M x := by
        rw [← Finset.mul_prod_erase (s.erase y) _ hx₀', ← Finset.mul_prod_erase s _ hy,
          ← Finset.mul_prod_erase (s.erase y) _ hx₀']
        have hrest : ∏ x ∈ (s.erase y).erase x₀, cycWeight π' M' x =
            ∏ x ∈ (s.erase y).erase x₀, cycWeight π M x :=
          Finset.prod_congr rfl fun x hx => cycWeight_update_of_ne
            (Finset.ne_of_mem_erase hx) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
        rw [hrest]
        have hp : 0 ≤ ∏ x ∈ (s.erase y).erase x₀, cycWeight π M x :=
          Finset.prod_nonneg fun x _ => cycWeight_nonneg π hM x
        have := cycWeight_update_le (M := M) hπx₀ hπy
        exact (mul_le_mul_of_nonneg_right this hp).trans (le_of_eq (by ring))
      calc (Fintype.card ι : ℝ) ^ (m + 1) * cycSum s π M
          = (Fintype.card ι : ℝ) ^ m * ((Fintype.card ι : ℝ) * cycSum s π M) := by ring
        _ = (Fintype.card ι : ℝ) ^ m * cycSum (s.erase y) π' M' := by
          rw [card_mul_cycSum_of_ne M hx₀ hy hπx₀ hπy]
        _ ≤ (Fintype.card ι : ℝ) ^ Fintype.card α * ∏ x ∈ s.erase y, cycWeight π' M' x := ih
        _ ≤ (Fintype.card ι : ℝ) ^ Fintype.card α * ∏ x ∈ s, cycWeight π M x :=
          mul_le_mul_of_nonneg_left hw (pow_nonneg hn _)

/-- **Cycle-sum bound**: for a fixed-point-free `π` and an entrywise nonnegative real matrix
`B`, `∑_{f : α → ι} ∏_x B_{f(x) f(π x)} ≤ ‖B‖_F^{|α|}`. -/
theorem sum_prod_le_rfrob_pow [Nonempty ι] (π : Perm α) (hπ : ∀ x, π x ≠ x)
    (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j) :
    ∑ f : α → ι, ∏ x, B (f x) (f (π x)) ≤ rfrob B ^ Fintype.card α := by
  have h := card_pow_mul_cycSum_le (Fintype.card α) Finset.univ π (fun _ => B) rfl
    (fun x => by simp) (fun _ => hB)
  have hw : ∏ x, cycWeight π (fun _ => B) x = rfrob B ^ Fintype.card α := by
    rw [Finset.prod_congr rfl fun x _ => (by rw [cycWeight, ite_eq_right (hπ x)] :
      cycWeight π (fun _ => B) x = rfrob B), Finset.prod_const, Finset.card_univ]
  rw [hw] at h
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) ^ Fintype.card α :=
    pow_pos (Nat.cast_pos.2 Fintype.card_pos) _
  exact le_of_mul_le_mul_left h hpos

end Contraction

/-! ### Permutations of given support size as embedded fixed-point-free permutations -/

section Fibers

variable {k n : ℕ}

/-- The fixed-point-free permutations of `Fin k`. -/
noncomputable abbrev fpfPerms (k : ℕ) : Finset (Perm (Fin k)) :=
  univ.filter (fun π : Perm (Fin k) => ∀ x, π x ≠ x)

/-- The permutations of `Fin n` with support size `k`. -/
noncomputable abbrev suppPerms (n k : ℕ) : Finset (Perm (Fin n)) :=
  univ.filter (fun σ : Perm (Fin n) => σ.supportFinset.card = k)

theorem support_viaFintypeEmbedding {π : Perm (Fin k)} (hπ : ∀ x, π x ≠ x)
    (f : Fin k ↪ Fin n) : (π.viaFintypeEmbedding f).supportFinset = univ.map f := by
  ext b
  rw [Perm.mem_supportFinset_iff, Finset.mem_map]
  constructor
  · intro hb
    by_contra hne
    push Not at hne
    exact hb (Perm.viaFintypeEmbedding_apply_notMem_range π f (by
      rintro ⟨a, rfl⟩; exact hne a (mem_univ a) rfl))
  · rintro ⟨a, _, rfl⟩
    rw [Perm.viaFintypeEmbedding_apply_image]
    exact fun h => hπ a (f.injective h)

theorem cycleType_viaFintypeEmbedding (π : Perm (Fin k)) (f : Fin k ↪ Fin n) :
    (π.viaFintypeEmbedding f).cycleType = π.cycleType := by
  rw [Perm.viaFintypeEmbedding, Perm.cycleType_extendDomain]

theorem isConj_viaFintypeEmbedding_embedPerm (hk : k ≤ n) (π : Perm (Fin k))
    (f : Fin k ↪ Fin n) : IsConj (π.viaFintypeEmbedding f) (embedPerm hk π) := by
  rw [Perm.isConj_iff_cycleType_eq, cycleType_viaFintypeEmbedding, embedPerm,
    cycleType_viaFintypeEmbedding]

theorem spechtChar_viaFintypeEmbedding (p : Nat.Partition n) (hk : k ≤ n) (π : Perm (Fin k))
    (f : Fin k ↪ Fin n) :
    spechtChar p (π.viaFintypeEmbedding f) = spechtChar p (embedPerm hk π) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 (isConj_viaFintypeEmbedding_embedPerm hk π f)
  rw [← hc, spechtChar_conj]

theorem prod_support_viaFintypeEmbedding {β : Type*} [CommMonoid β] {π : Perm (Fin k)}
    (hπ : ∀ x, π x ≠ x) (f : Fin k ↪ Fin n) (B : Fin n → Fin n → β) :
    ∏ i ∈ (π.viaFintypeEmbedding f).supportFinset, B i (π.viaFintypeEmbedding f i) =
      ∏ x, B (f x) (f (π x)) := by
  rw [support_viaFintypeEmbedding hπ, Finset.prod_map]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Perm.viaFintypeEmbedding_apply_image]

/-- Exactly `k!` injections `Fin k ↪ Fin n` have a given image of size `k`. -/
theorem card_embedding_map_eq {S : Finset (Fin n)} (hS : S.card = k) :
    (univ.filter (fun f : Fin k ↪ Fin n => univ.map f = S)).card = k.factorial := by
  have hmem : ∀ (f : Fin k ↪ Fin n), univ.map f = S → ∀ a, f a ∈ S := fun f hf a => by
    rw [← hf]; exact Finset.mem_map_of_mem f (mem_univ a)
  let E : {f : Fin k ↪ Fin n // univ.map f = S} ≃ (Fin k ≃ S) :=
    { toFun := fun f => Equiv.ofBijective (fun a => ⟨f.val a, hmem f.val f.property a⟩) (by
        refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h =>
          f.val.injective (congrArg Subtype.val h), ?_⟩
        simp [hS])
      invFun := fun e => ⟨e.toEmbedding.trans (Function.Embedding.subtype (· ∈ S)), by
          ext b
          simp only [Finset.mem_map, mem_univ, true_and, Function.Embedding.trans_apply,
            Equiv.coe_toEmbedding, Function.Embedding.subtype_apply]
          constructor
          · rintro ⟨a, rfl⟩; exact (e a).property
          · intro hb; exact ⟨e.symm ⟨b, hb⟩, by simp⟩⟩
      left_inv := fun f => by ext; rfl
      right_inv := fun e => by ext; rfl }
  have e0 : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  rw [← Fintype.card_subtype, Fintype.card_congr E, Fintype.card_equiv e0, Fintype.card_fin]

/-- **Fiber identity**: every permutation of `Fin n` with support size `k` arises as
`π.viaFintypeEmbedding f` from exactly `k!` pairs of an injection `f : Fin k ↪ Fin n` and a
fixed-point-free `π ∈ S_k`. -/
theorem sum_embedding_fpf_eq {M : Type*} [AddCommMonoid M] (g : Perm (Fin n) → M) :
    ∑ f : Fin k ↪ Fin n, ∑ π ∈ fpfPerms k, g (π.viaFintypeEmbedding f) =
      k.factorial • ∑ σ ∈ suppPerms n k, g σ := by
  rw [← Finset.sum_product' (s := univ) (t := fpfPerms k)
    (f := fun f π => g (π.viaFintypeEmbedding f))]
  have hR : k.factorial • ∑ σ ∈ suppPerms n k, g σ =
      ∑ q ∈ (suppPerms n k ×ˢ (univ : Finset (Fin k ↪ Fin n))).filter
        (fun q => univ.map q.2 = q.1.supportFinset), g q.1 := by
    rw [Finset.sum_filter (p := fun q : Perm (Fin n) × (Fin k ↪ Fin n) =>
      univ.map q.2 = q.1.supportFinset), Finset.sum_product, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [← Finset.sum_filter]
    dsimp only
    rw [Finset.sum_const, card_embedding_map_eq (k := k) (S := σ.supportFinset)
      (Finset.mem_filter.1 hσ).2]
  rw [hR]
  refine Finset.sum_bij (fun q _ => (q.2.viaFintypeEmbedding q.1, q.1)) ?_ ?_ ?_ ?_
  · intro q hq
    have hπ := (Finset.mem_filter.1 (Finset.mem_product.1 hq).2).2
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨Finset.mem_filter.2 ⟨mem_univ _, ?_⟩, mem_univ _⟩,
      (support_viaFintypeEmbedding hπ q.1).symm⟩
    rw [support_viaFintypeEmbedding hπ, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · intro q₁ _ q₂ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext h2 (Equiv.ext fun x => q₁.1.injective ?_)
    have := congrArg (fun σ : Perm (Fin n) => σ (q₁.1 x)) h1
    simp only [Perm.viaFintypeEmbedding_apply_image] at this
    rw [this, h2, Perm.viaFintypeEmbedding_apply_image]
  · rintro ⟨σ, f⟩ hq
    rw [Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨_, _⟩, hfσ⟩ := hq
    simp only at hfσ
    have hsupp : ∀ a, σ (f a) ∈ Set.range f := fun a => by
      have h1 : f a ∈ σ.supportFinset := by rw [← hfσ]; exact Finset.mem_map_of_mem f (mem_univ a)
      have h2 : σ (f a) ∈ σ.supportFinset := Perm.apply_mem_supportFinset.2 h1
      rw [← hfσ, Finset.mem_map] at h2
      obtain ⟨b, _, hb⟩ := h2
      exact ⟨b, hb⟩
    let πf : Fin k → Fin k := fun a => f.invOfMemRange ⟨σ (f a), hsupp a⟩
    have hπf : ∀ a, f (πf a) = σ (f a) := fun a => by
      simp only [πf]
      exact Function.Embedding.left_inv_of_invOfMemRange f _
    have hinj : Function.Injective πf := fun a b h => by
      have := congrArg f h
      rw [hπf, hπf] at this
      exact f.injective (σ.injective this)
    let π : Perm (Fin k) := Equiv.ofBijective πf (Finite.injective_iff_bijective.1 hinj)
    have hπ : ∀ a, π a = πf a := fun _ => rfl
    have hfpf : ∀ a, π a ≠ a := fun a h => by
      have h1 : f a ∈ σ.supportFinset := by rw [← hfσ]; exact Finset.mem_map_of_mem f (mem_univ a)
      rw [Perm.mem_supportFinset_iff] at h1
      apply h1
      rw [← hπf, ← hπ, h]
    refine ⟨(f, π), Finset.mem_product.2 ⟨mem_univ _, Finset.mem_filter.2 ⟨mem_univ _, hfpf⟩⟩, ?_⟩
    simp only [Prod.mk.injEq, and_true]
    ext b
    by_cases hb : b ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hb
      rw [Perm.viaFintypeEmbedding_apply_image, hπ, hπf]
    · rw [Perm.viaFintypeEmbedding_apply_notMem_range π f hb]
      have : b ∉ σ.supportFinset := by
        rw [← hfσ, Finset.mem_map]
        rintro ⟨a, _, rfl⟩
        exact hb ⟨a, rfl⟩
      rw [Perm.notMem_supportFinset_iff] at this
      rw [this]
  · intro q _
    rfl

end Fibers

/-! ### The cycle-type matrix-entry sum bound -/

section CycleSum

variable {n : ℕ}

/-- The entrywise absolute value of a complex matrix, as a real matrix. -/
@[expose] noncomputable def absMat (E : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ‖E i j‖

theorem absMat_apply (E : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : absMat E i j = ‖E i j‖ := rfl

theorem absMat_nonneg (E : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : 0 ≤ absMat E i j := by
  rw [absMat_apply]; exact norm_nonneg _

theorem rfrob_absMat (E : Matrix (Fin n) (Fin n) ℂ) : rfrob (absMat E) = frobNorm E := by
  simp [rfrob, absMat, frobNorm]

/-- Summing over injections is at most summing over all maps, for nonnegative summands, and the
cycle-sum bound then gives `‖E‖_F^k`. -/
theorem sum_embedding_prod_absMat_le {k : ℕ} (hk : k ≤ n) {π : Perm (Fin k)}
    (hπ : ∀ x, π x ≠ x) (E : Matrix (Fin n) (Fin n) ℂ) :
    ∑ f : Fin k ↪ Fin n, ∏ x, absMat E (f x) (f (π x)) ≤ frobNorm E ^ k := by
  have hnn : ∀ g : Fin k → Fin n, 0 ≤ ∏ x, absMat E (g x) (g (π x)) := fun g =>
    Finset.prod_nonneg fun x _ => absMat_nonneg E _ _
  have hsub : ∑ f : Fin k ↪ Fin n, ∏ x, absMat E (f x) (f (π x)) ≤
      ∑ g : Fin k → Fin n, ∏ x, absMat E (g x) (g (π x)) := by
    have hmap : ∑ f : Fin k ↪ Fin n, ∏ x, absMat E (f x) (f (π x)) =
        ∑ g ∈ univ.map ⟨fun f : Fin k ↪ Fin n => (⇑f : Fin k → Fin n), DFunLike.coe_injective⟩,
          ∏ x, absMat E (g x) (g (π x)) :=
      (Finset.sum_map univ ⟨fun f : Fin k ↪ Fin n => (⇑f : Fin k → Fin n),
        DFunLike.coe_injective⟩ (fun g : Fin k → Fin n => ∏ x, absMat E (g x) (g (π x)))).symm
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun g _ _ => hnn g
  refine hsub.trans ?_
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hk0 : k = 0 := Nat.le_zero.1 hk
    subst hk0
    simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h := sum_prod_le_rfrob_pow π hπ (absMat E) (absMat_nonneg E)
    rwa [rfrob_absMat, Fintype.card_fin] at h

theorem card_support_embedPerm {k : ℕ} (hk : k ≤ n) {π : Perm (Fin k)} (hπ : ∀ x, π x ≠ x) :
    (embedPerm hk π).supportFinset.card = k := by
  rw [embedPerm, support_viaFintypeEmbedding hπ, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

open Classical in
/-- **Cycle-type matrix-entry sum bound**: for a fixed-point-free `π₀ ∈ S_k` embedded in `S_n`,
the sum of `∏_{i ∈ supp σ} |E_{i σ(i)}|` over the conjugacy class of `π₀` in `S_n` is at most
`‖E‖_F^k |Class_{S_k}(π₀)| / k! = ‖E‖_F^k / z_{π₀}`. No Hermitian or zero-diagonal hypothesis on
`E` is needed. -/
theorem sum_cycleType_prod_norm_le (E : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (hk : k ≤ n)
    (π₀ : Perm (Fin k)) (hπ₀ : ∀ x, π₀ x ≠ x) :
    ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => IsConj σ (embedPerm hk π₀)),
        ∏ i ∈ σ.supportFinset, ‖E i (σ i)‖ ≤
      frobNorm E ^ k * ((univ.filter (fun π : Perm (Fin k) => IsConj π π₀)).card : ℝ) /
        (k.factorial : ℝ) := by
  set g : Perm (Fin n) → ℝ := fun σ =>
    if IsConj σ (embedPerm hk π₀) then ∏ i ∈ σ.supportFinset, ‖E i (σ i)‖ else 0 with hg
  have hconj_supp : ∀ σ : Perm (Fin n), IsConj σ (embedPerm hk π₀) → σ.supportFinset.card = k :=
    fun σ h => by
      rw [← Perm.sum_cycleType, Perm.isConj_iff_cycleType_eq.1 h, Perm.sum_cycleType,
        card_support_embedPerm hk hπ₀]
  have hL : ∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => IsConj σ (embedPerm hk π₀)),
      ∏ i ∈ σ.supportFinset, ‖E i (σ i)‖ = ∑ σ ∈ suppPerms n k, g σ := by
    rw [Finset.sum_filter]
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : IsConj σ (embedPerm hk π₀)
    · rw [ite_eq_left (hconj_supp σ h), hg]
    · rw [hg]; simp only [h, ite_false, ite_self]
  have hconj : ∀ (f : Fin k ↪ Fin n) (π : Perm (Fin k)),
      IsConj (π.viaFintypeEmbedding f) (embedPerm hk π₀) ↔ IsConj π π₀ := fun f π => by
    rw [Perm.isConj_iff_cycleType_eq, Perm.isConj_iff_cycleType_eq,
      cycleType_viaFintypeEmbedding, embedPerm, cycleType_viaFintypeEmbedding]
  have key := sum_embedding_fpf_eq (k := k) g
  have hRHS : ∑ f : Fin k ↪ Fin n, ∑ π ∈ fpfPerms k, g (π.viaFintypeEmbedding f) ≤
      ((univ.filter (fun π : Perm (Fin k) => IsConj π π₀)).card : ℝ) * frobNorm E ^ k := by
    rw [Finset.sum_comm]
    have h1 : ∀ π ∈ fpfPerms k, ∑ f : Fin k ↪ Fin n, g (π.viaFintypeEmbedding f) =
        if IsConj π π₀ then ∑ f : Fin k ↪ Fin n, ∏ x, absMat E (f x) (f (π x)) else 0 :=
      fun π hπ => by
        have hπ' := (Finset.mem_filter.1 hπ).2
        by_cases hc : IsConj π π₀
        · rw [ite_eq_left hc]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [hg]
          simp only
          rw [ite_eq_left ((hconj f π).2 hc), prod_support_viaFintypeEmbedding hπ' f
            (fun i j => ‖E i j‖)]
          rfl
        · rw [ite_eq_right hc]
          refine Finset.sum_eq_zero fun f _ => ?_
          rw [hg]
          simp only
          rw [ite_eq_right (fun h => hc ((hconj f π).1 h))]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    calc ∑ π ∈ (fpfPerms k).filter (fun π => IsConj π π₀),
          ∑ f : Fin k ↪ Fin n, ∏ x, absMat E (f x) (f (π x))
        ≤ ∑ π ∈ (fpfPerms k).filter (fun π => IsConj π π₀), frobNorm E ^ k :=
          Finset.sum_le_sum fun π hπ => sum_embedding_prod_absMat_le hk
            (Finset.mem_filter.1 (Finset.mem_filter.1 hπ).1).2 E
      _ ≤ ∑ π ∈ univ.filter (fun π : Perm (Fin k) => IsConj π π₀), frobNorm E ^ k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
            pow_nonneg (Real.sqrt_nonneg _) _
          intro π hπ
          exact Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hπ).2⟩
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hL, le_div_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos k))]
  rw [key, nsmul_eq_mul] at hRHS
  linarith

end CycleSum

/-! ### The master bound on `T_k` -/

section Master

variable {n : ℕ}

/-- **Master bound**: `|T_k| ≤ ‖E‖_F^k (k!)⁻¹ ∑_{π ∈ S_k fixed-point-free} |χ^p(π) / f^p|`. -/
theorem norm_derangSum_le_sum_fpf (p : Nat.Partition n) (E : Matrix (Fin n) (Fin n) ℂ)
    {k : ℕ} (hk : k ≤ n) :
    ‖derangSum p E k‖ ≤ frobNorm E ^ k * ((k.factorial : ℝ)⁻¹ *
      ∑ π ∈ fpfPerms k, ‖spechtChar p (embedPerm hk π) / spechtChar p 1‖) := by
  set G : Perm (Fin n) → ℝ := fun σ =>
    ‖spechtChar p σ / spechtChar p 1‖ * ∏ i ∈ σ.supportFinset, ‖E i (σ i)‖ with hG
  have h1 : ‖derangSum p E k‖ ≤ ∑ σ ∈ suppPerms n k, G σ := by
    rw [derangSum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_))
    rw [hG]
    simp only
    rw [norm_mul, norm_mul, norm_div, norm_prod, norm_inv]
    ring
  have key := sum_embedding_fpf_eq (k := k) G
  have h2 : ∑ f : Fin k ↪ Fin n, ∑ π ∈ fpfPerms k, G (π.viaFintypeEmbedding f) ≤
      (∑ π ∈ fpfPerms k, ‖spechtChar p (embedPerm hk π) / spechtChar p 1‖) * frobNorm E ^ k := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun π hπ => ?_
    have hπ' := (Finset.mem_filter.1 hπ).2
    have h3 : ∀ f : Fin k ↪ Fin n, G (π.viaFintypeEmbedding f) =
        ‖spechtChar p (embedPerm hk π) / spechtChar p 1‖ * ∏ x, absMat E (f x) (f (π x)) :=
      fun f => by
        rw [hG]
        simp only
        rw [spechtChar_viaFintypeEmbedding p hk, prod_support_viaFintypeEmbedding hπ' f
          (fun i j => ‖E i j‖)]
        rfl
    rw [Finset.sum_congr rfl fun f _ => h3 f, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_embedding_prod_absMat_le hk hπ' E) (norm_nonneg _)
  rw [key, nsmul_eq_mul] at h2
  have hf : (0 : ℝ) < k.factorial := Nat.cast_pos.2 (Nat.factorial_pos k)
  refine h1.trans ?_
  rw [← mul_assoc, mul_comm (frobNorm E ^ k), mul_assoc, le_inv_mul_iff₀ hf]
  linarith

end Master

/-! ### Completeness of the Specht characters and Parseval for restrictions -/

section Parseval

theorem sum_comb_mul_spechtChar_inv {k : ℕ} (c : Nat.Partition k → ℂ) (ν : Nat.Partition k) :
    ∑ π, (∑ μ, c μ • spechtChar μ) π * spechtChar ν π⁻¹ = c ν * k.factorial := by
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have hon : ∀ μ : Nat.Partition k, ∑ π, spechtChar μ π * spechtChar ν π⁻¹ =
      if μ = ν then (k.factorial : ℂ) else 0 := fun μ => by
    have h := spechtChar_orthonormal μ ν
    rw [inv_mul_eq_iff_eq_mul₀ hfac] at h
    rw [h]; split_ifs <;> simp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, hon]
  simp

/-- **Completeness of the Specht characters**: a class function on `S_k` orthogonal to every
`χ^μ` (`μ ⊢ k`) vanishes. The proof compares dimensions: the `χ^μ` are linearly independent,
and there are at most `p(k)` conjugacy classes. -/
theorem classFun_eq_zero_of_orthogonal {k : ℕ} (φ : Perm (Fin k) → ℂ)
    (hφ : ∀ σ τ, φ (τ * σ * τ⁻¹) = φ σ)
    (horth : ∀ μ : Nat.Partition k, ∑ π, φ π * spechtChar μ π⁻¹ = 0) : φ = 0 := by
  classical
  let rep : Nat.Partition (Fintype.card (Fin k)) → Perm (Fin k) := fun q =>
    if h : ∃ σ : Perm (Fin k), σ.partition = q then h.choose else 1
  have hrep : ∀ σ : Perm (Fin k), IsConj σ (rep σ.partition) := by
    intro σ
    have h : ∃ τ : Perm (Fin k), τ.partition = σ.partition := ⟨σ, rfl⟩
    simp only [rep, dite_eq_left h]
    exact Perm.partition_eq_of_isConj.2 h.choose_spec.symm
  have hcf : ∀ ψ : Perm (Fin k) → ℂ, (∀ σ τ, ψ (τ * σ * τ⁻¹) = ψ σ) →
      ∀ σ, ψ σ = ψ (rep σ.partition) := by
    intro ψ hψ σ
    obtain ⟨c, hc⟩ := isConj_iff.1 (hrep σ)
    rw [← hc, hψ]
  let L : (Perm (Fin k) → ℂ) →ₗ[ℂ] (Nat.Partition (Fintype.card (Fin k)) → ℂ) :=
    LinearMap.funLeft ℂ ℂ rep
  have hL0 : ∀ ψ : Perm (Fin k) → ℂ, (∀ σ τ, ψ (τ * σ * τ⁻¹) = ψ σ) → L ψ = 0 → ψ = 0 :=
    fun ψ hψ h => funext fun σ => by
      rw [hcf ψ hψ σ]
      exact congrFun h _
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have hcomb_cf : ∀ c : Nat.Partition k → ℂ, ∀ σ τ : Perm (Fin k),
      (∑ μ, c μ • spechtChar μ) (τ * σ * τ⁻¹) = (∑ μ, c μ • spechtChar μ) σ := fun c σ τ => by
    simp only [Finset.sum_apply, Pi.smul_apply, spechtChar_conj]
  have hli : LinearIndependent ℂ (fun μ : Nat.Partition k => L (spechtChar μ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ν
    have h1 : L (∑ μ, c μ • spechtChar μ) = 0 := by
      rw [map_sum]; simpa only [map_smul] using hc
    have h2 := sum_comb_mul_spechtChar_inv c ν
    rw [hL0 _ (hcomb_cf c) h1] at h2
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_right hfac
  have hcard : Fintype.card (Nat.Partition k) =
      Module.finrank ℂ (Nat.Partition (Fintype.card (Fin k)) → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_fin]
  have hspan := hli.span_eq_top_of_card_eq_finrank' hcard
  have hmem : L φ ∈ Submodule.span ℂ (Set.range fun μ : Nat.Partition k => L (spechtChar μ)) := by
    rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  have h4 : φ - ∑ μ, c μ • spechtChar μ = 0 := by
    refine hL0 _ (fun σ τ => by simp only [Pi.sub_apply, hφ, hcomb_cf c σ τ]) ?_
    rw [map_sub, map_sum]
    simp only [map_smul]
    rw [hc, sub_self]
  rw [sub_eq_zero] at h4
  have hc0 : ∀ ν, c ν = 0 := fun ν => by
    have h5 := sum_comb_mul_spechtChar_inv c ν
    rw [← h4, horth ν] at h5
    exact (mul_eq_zero.1 h5.symm).resolve_right hfac
  rw [h4]
  simp [hc0]

variable {n : ℕ}

/-- **Young's branching rule, character form**: `χ^p|_{S_k} = ∑_{μ ⊢ k} f^{p/μ} χ^μ`. -/
theorem spechtChar_embedPerm_eq_sum_skew {k : ℕ} (hk : k ≤ n) (p : Nat.Partition n) :
    (fun π : Perm (Fin k) => spechtChar p (embedPerm hk π)) =
      ∑ μ : Nat.Partition k, ((skewSYTCount (YoungDiagram.ofPartition p)
        (YoungDiagram.ofPartition μ) : ℕ) : ℂ) • spechtChar μ := by
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  rw [← sub_eq_zero]
  refine classFun_eq_zero_of_orthogonal _ (fun σ τ => ?_) fun ν => ?_
  · simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, spechtChar_conj,
      spechtChar_embedPerm_conj]
  · simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [sum_comb_mul_spechtChar_inv]
    have h := res_k_mult_eq_skewSYTCount hk p ν
    rw [inv_mul_eq_iff_eq_mul₀ hfac] at h
    rw [h]
    ring

/-- **Parseval for the restriction**: `(k!)⁻¹ ∑_{π ∈ S_k} |χ^p(π)|² = ∑_{μ ⊢ k} (f^{p/μ})²`. -/
theorem sum_norm_sq_spechtChar_embedPerm {k : ℕ} (hk : k ≤ n) (p : Nat.Partition n) :
    (k.factorial : ℝ)⁻¹ * ∑ π : Perm (Fin k), ‖spechtChar p (embedPerm hk π)‖ ^ 2 =
      ∑ μ : Nat.Partition k, ((skewSYTCount (YoungDiagram.ofPartition p)
        (YoungDiagram.ofPartition μ) : ℕ) : ℝ) ^ 2 := by
  set m : Nat.Partition k → ℕ := fun μ =>
    skewSYTCount (YoungDiagram.ofPartition p) (YoungDiagram.ofPartition μ) with hm
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have hdec := spechtChar_embedPerm_eq_sum_skew hk p
  have hsq : ∀ π : Perm (Fin k), ((‖spechtChar p (embedPerm hk π)‖ ^ 2 : ℝ) : ℂ) =
      spechtChar p (embedPerm hk π) * spechtChar p (embedPerm hk π⁻¹) := fun π => by
    rw [embedPerm_inv, spechtChar_inv]
    have him := spechtChar_im_eq_zero p (embedPerm hk π)
    rw [← Complex.re_add_im (spechtChar p (embedPerm hk π)), him]
    simp [Complex.norm_real, sq]
  have hres : ∀ μ : Nat.Partition k,
      ∑ π, spechtChar μ π * spechtChar p (embedPerm hk π⁻¹) = (k.factorial : ℂ) * m μ := by
    intro μ
    have h := res_k_mult_eq_skewSYTCount hk p μ
    rw [inv_mul_eq_iff_eq_mul₀ hfac] at h
    rw [← h]
    exact Fintype.sum_equiv (Equiv.inv (Perm (Fin k))) _ _ fun π => by simp [mul_comm]
  have h1 : ∀ π : Perm (Fin k), spechtChar p (embedPerm hk π) =
      ∑ μ : Nat.Partition k, (m μ : ℂ) * spechtChar μ π := fun π => by
    have := congrFun hdec π
    simpa [Finset.sum_apply] using this
  have hC : ((∑ π : Perm (Fin k), ‖spechtChar p (embedPerm hk π)‖ ^ 2 : ℝ) : ℂ) =
      (k.factorial : ℂ) * ∑ μ, (m μ : ℂ) ^ 2 := by
    push_cast
    calc ∑ π : Perm (Fin k), ((‖spechtChar p (embedPerm hk π)‖ : ℝ) : ℂ) ^ 2
        = ∑ π : Perm (Fin k), ∑ μ, (m μ : ℂ) *
            (spechtChar μ π * spechtChar p (embedPerm hk π⁻¹)) := by
          refine Finset.sum_congr rfl fun π _ => ?_
          have := hsq π
          push_cast at this
          rw [this, h1 π, Finset.sum_mul]
          exact Finset.sum_congr rfl fun μ _ => by ring
      _ = ∑ μ, (m μ : ℂ) * ∑ π, spechtChar μ π * spechtChar p (embedPerm hk π⁻¹) := by
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
      _ = (k.factorial : ℂ) * ∑ μ, (m μ : ℂ) ^ 2 := by
          simp_rw [hres, Finset.mul_sum]
          exact Finset.sum_congr rfl fun μ _ => by ring
  have hR : (∑ π : Perm (Fin k), ‖spechtChar p (embedPerm hk π)‖ ^ 2 : ℝ) =
      (k.factorial : ℝ) * ∑ μ, ((m μ : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hC
  rw [hR, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)), one_mul]

end Parseval

/-! ### The `S_k`-orthogonality tail bound -/

section Orthogonality

variable {n : ℕ}

theorem norm_spechtChar_one (p : Nat.Partition n) :
    ‖spechtChar p 1‖ = (sytCount (YoungDiagram.ofPartition p) : ℝ) := by
  rw [spechtChar_one_eq_sytCount, Complex.norm_natCast]

/-- **`S_k`-orthogonality tail bound**: `|T_k| ≤ ‖E‖_F^k (∑_{μ ⊢ k} (f^{p/μ} / f^p)²)^{1/2}`. -/
theorem norm_derangSum_le_orthogonality (p : Nat.Partition n) (E : Matrix (Fin n) (Fin n) ℂ)
    {k : ℕ} (hk : k ≤ n) :
    ‖derangSum p E k‖ ≤ frobNorm E ^ k *
      Real.sqrt (∑ μ : Nat.Partition k,
        ((skewSYTCount (YoungDiagram.ofPartition p) (YoungDiagram.ofPartition μ) : ℝ) /
          (sytCount (YoungDiagram.ofPartition p) : ℝ)) ^ 2) := by
  set a : Perm (Fin k) → ℝ := fun π => ‖spechtChar p (embedPerm hk π) / spechtChar p 1‖ with ha
  have ha0 : ∀ π, 0 ≤ a π := fun π => norm_nonneg _
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.2 (Nat.factorial_pos k)
  have hf : (0 : ℝ) < sytCount (YoungDiagram.ofPartition p) := Nat.cast_pos.2 (sytCount_pos _)
  have h1 := norm_derangSum_le_sum_fpf p E hk
  have h2 : (k.factorial : ℝ)⁻¹ * ∑ π ∈ fpfPerms k, a π ≤
      (k.factorial : ℝ)⁻¹ * ∑ π, a π :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun π _ _ => ha0 π) (inv_nonneg.2 hfac.le)
  have hsq : ∑ π, a π ^ 2 = (k.factorial : ℝ) * ∑ μ : Nat.Partition k,
      ((skewSYTCount (YoungDiagram.ofPartition p) (YoungDiagram.ofPartition μ) : ℝ) /
        (sytCount (YoungDiagram.ofPartition p) : ℝ)) ^ 2 := by
    have hP := sum_norm_sq_spechtChar_embedPerm hk p
    rw [inv_mul_eq_iff_eq_mul₀ hfac.ne'] at hP
    simp only [ha, norm_div, norm_spechtChar_one, div_pow]
    rw [← Finset.sum_div, ← Finset.sum_div, hP, mul_div_assoc]
  have h3 : (k.factorial : ℝ)⁻¹ * ∑ π, a π ≤ Real.sqrt (∑ μ : Nat.Partition k,
      ((skewSYTCount (YoungDiagram.ofPartition p) (YoungDiagram.ofPartition μ) : ℝ) /
        (sytCount (YoungDiagram.ofPartition p) : ℝ)) ^ 2) := by
    rw [Real.le_sqrt (mul_nonneg (inv_nonneg.2 hfac.le) (Finset.sum_nonneg fun π _ => ha0 π))
      (Finset.sum_nonneg fun μ _ => sq_nonneg _)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Perm (Fin k)))
      (fun _ => (1 : ℝ)) a
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
    rw [hsq] at hcs
    rw [mul_pow, inv_pow, inv_mul_le_iff₀ (pow_pos hfac 2)]
    exact hcs.trans (le_of_eq (by ring))
  calc ‖derangSum p E k‖ ≤ frobNorm E ^ k * ((k.factorial : ℝ)⁻¹ * ∑ π ∈ fpfPerms k, a π) := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h3) (pow_nonneg (Real.sqrt_nonneg _) _)

/-- **Naruse-orthogonality bound**: if `p_1 ≤ W`, `p'_1 ≤ H` and
the Durfee rank of `p` is at most `δ`, then for `2 ≤ k ≤ n`,
`|T_k| ≤ e^{π √(k/6)} (n^k / n^{\underline k}) (e (W + H - 1) / n · (1 + 2δ/√k) ‖E‖_F)^k`. -/
theorem norm_derangSum_le_naruse (p : Nat.Partition n) (E : Matrix (Fin n) (Fin n) ℂ)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ n) {W H δ : ℕ}
    (hW : (YoungDiagram.ofPartition p).rowLen 0 ≤ W)
    (hH : (YoungDiagram.ofPartition p).colLen 0 ≤ H)
    (hδ : durfeeRank (YoungDiagram.ofPartition p) ≤ δ) :
    ‖derangSum p E k‖ ≤ Real.exp (Real.pi * Real.sqrt (k / 6 : ℝ)) *
      ((n : ℝ) ^ k / (n.descFactorial k : ℝ)) *
      (Real.exp 1 * ((W + H - 1 : ℕ) : ℝ) / (n : ℝ) * (1 + 2 * (δ : ℝ) / Real.sqrt k) *
        frobNorm E) ^ k := by
  set X : ℝ := ((n : ℝ) ^ k / (n.descFactorial k : ℝ)) *
    ((Real.exp 1 * ((W + H - 1 : ℕ) : ℝ) / (n : ℝ)) * (1 + 2 * (δ : ℝ) / Real.sqrt k)) ^ k
    with hX
  have hn1 : 1 ≤ n := by omega
  have hX0 : 0 ≤ X := by
    rw [hX]
    refine mul_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
      (pow_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) ?_) _)
    have : 0 ≤ 2 * (δ : ℝ) / Real.sqrt k :=
      div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
    linarith
  have hμ : ∀ μ : Nat.Partition k,
      (skewSYTCount (YoungDiagram.ofPartition p) (YoungDiagram.ofPartition μ) : ℝ) /
        (sytCount (YoungDiagram.ofPartition p) : ℝ) ≤ X := by
    intro μ
    by_cases hle : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition p
    · have h := skewSYTCount_div_le (W := W) (H := H) (δ := δ)
        (by rw [YoungDiagram.card_ofPartition]; exact hn1) hW hH hδ hle
        (by rw [YoungDiagram.card_ofPartition]; omega)
      simpa only [YoungDiagram.card_ofPartition, hX] using h
    · rw [skewSYTCount_of_not_le hle, Nat.cast_zero, zero_div]
      exact hX0
  have hsum : ∑ μ : Nat.Partition k,
      ((skewSYTCount (YoungDiagram.ofPartition p) (YoungDiagram.ofPartition μ) : ℝ) /
        (sytCount (YoungDiagram.ofPartition p) : ℝ)) ^ 2 ≤
      Real.exp (Real.pi * Real.sqrt (2 * (k : ℝ) / 3)) * X ^ 2 := by
    calc _ ≤ ∑ _μ : Nat.Partition k, X ^ 2 := Finset.sum_le_sum fun μ _ =>
          pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hμ μ) 2
      _ = (Fintype.card (Nat.Partition k) : ℝ) * X ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_partition_le_exp k) (sq_nonneg _)
  have hsqrt : Real.sqrt (Real.exp (Real.pi * Real.sqrt (2 * (k : ℝ) / 3)) * X ^ 2) =
      Real.exp (Real.pi * Real.sqrt (k / 6 : ℝ)) * X := by
    rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_sq hX0, ← Real.exp_half]
    congr 2
    have h4 : Real.sqrt (2 * (k : ℝ) / 3) = Real.sqrt 4 * Real.sqrt ((k : ℝ) / 6) := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
    have h5 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4, h5]; ring
  have h := norm_derangSum_le_orthogonality p E hk
  refine h.trans ?_
  calc frobNorm E ^ k * Real.sqrt _
      ≤ frobNorm E ^ k * (Real.exp (Real.pi * Real.sqrt (k / 6 : ℝ)) * X) := by
        rw [← hsqrt]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum)
          (pow_nonneg (Real.sqrt_nonneg _) _)
    _ = _ := by
        rw [hX, mul_pow (Real.exp 1 * ((W + H - 1 : ℕ) : ℝ) / (n : ℝ) *
          (1 + 2 * (δ : ℝ) / Real.sqrt k)) (frobNorm E) k]
        ring

end Orthogonality

/-! ### Weighted counts of fixed-point-free permutations -/

section FpfWeights

theorem two_mul_numCycles_le {α : Type*} [Fintype α] (π : Perm α)
    (hπ : ∀ x, π x ≠ x) : 2 * numCycles π ≤ Fintype.card α := by
  classical
  unfold numCycles
  set Q := Quotient (Perm.SameCycle.setoid π)
  have hfib := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset α))
    (t := (univ : Finset Q)) (f := Quotient.mk (Perm.SameCycle.setoid π)) (fun _ _ => mem_univ _)
  rw [Finset.card_univ] at hfib
  rw [hfib, ← Finset.card_univ (α := Q), mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun b _ => ?_
  induction b using Quotient.inductionOn with
  | h x =>
    have hsub : ({x, π x} : Finset α) ⊆ univ.filter
        (fun a => Quotient.mk _ a = Quotient.mk (Perm.SameCycle.setoid π) x) := by
      intro a ha
      rw [Finset.mem_insert, Finset.mem_singleton] at ha
      rw [Finset.mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rcases ha with rfl | rfl
      · rfl
      · exact Quotient.sound (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl π x))
    calc 2 = ({x, π x} : Finset α).card := (Finset.card_pair (hπ x).symm).symm
      _ ≤ _ := Finset.card_le_card hsub

/-- The normalized weighted count `S_k(y) = (k!)⁻¹ ∑_{π ∈ S_k fixed-point-free} y^{|π|}`. -/
@[expose] noncomputable def fpfWeight (k : ℕ) (y : ℝ) : ℝ :=
  (k.factorial : ℝ)⁻¹ * ∑ π ∈ fpfPerms k, y ^ permLength π

theorem fpfWeight_nonneg (k : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ fpfWeight k y :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => pow_nonneg hy _)

/-- For a fixed-point-free `π ∈ S_k`, `y^{|π|} ≤ u^k m^{c(π)}` whenever `0 ≤ y ≤ u` and
`y ≤ m u²`. -/
theorem pow_permLength_le {k : ℕ} {π : Perm (Fin k)} (hπ : ∀ x, π x ≠ x) {y u : ℝ} {m : ℕ}
    (hy : 0 ≤ y) (hyu : y ≤ u) (hym : y ≤ m * u ^ 2) :
    y ^ permLength π ≤ u ^ k * (m : ℝ) ^ numCycles π := by
  have h2 := two_mul_numCycles_le π hπ
  rw [Fintype.card_fin] at h2
  have hl : permLength π = (k - 2 * numCycles π) + numCycles π := by
    unfold permLength; rw [Fintype.card_fin]; omega
  have hu : 0 ≤ u := hy.trans hyu
  rw [hl, pow_add]
  calc y ^ (k - 2 * numCycles π) * y ^ numCycles π
      ≤ u ^ (k - 2 * numCycles π) * ((m : ℝ) * u ^ 2) ^ numCycles π :=
        mul_le_mul (pow_le_pow_left₀ hy hyu _) (pow_le_pow_left₀ hy hym _)
          (pow_nonneg hy _) (pow_nonneg hu _)
    _ = u ^ k * (m : ℝ) ^ numCycles π := by
        have hku : u ^ k = u ^ (k - 2 * numCycles π) * u ^ (2 * numCycles π) := by
          rw [← pow_add]; congr 1; omega
        rw [mul_pow, ← pow_mul, hku]
        ring

theorem sum_pow_numCycles {k m : ℕ} (hm : 1 ≤ m) :
    ∑ π : Perm (Fin k), (m : ℝ) ^ numCycles π = ((m.ascFactorial k : ℕ) : ℝ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h := sum_pow_permLength k ((m : ℝ)⁻¹)
  have hc : ∀ π : Perm (Fin k), (m : ℝ) ^ numCycles π =
      (m : ℝ) ^ k * ((m : ℝ)⁻¹) ^ permLength π := fun π => by
    have hle := numCycles_le_card π
    rw [Fintype.card_fin] at hle
    have hmk : (m : ℝ) ^ k = (m : ℝ) ^ permLength π * (m : ℝ) ^ numCycles π := by
      rw [← pow_add]; congr 1; unfold permLength; rw [Fintype.card_fin]; omega
    rw [hmk, inv_pow]
    field_simp
  rw [Finset.sum_congr rfl fun π _ => hc π, ← Finset.mul_sum, h, Nat.ascFactorial_eq_prod_range,
    Nat.cast_prod]
  rw [show (m : ℝ) ^ k = ∏ _j ∈ Finset.range k, (m : ℝ) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  push_cast
  field_simp

/-- **Fixed-point-free weight bound**: `S_k(y) ≤ 2^m (2u)^k` whenever `0 ≤ y ≤ u`,
`y ≤ m u²` and `m ≥ 1`. -/
theorem fpfWeight_le {k m : ℕ} (hm : 1 ≤ m) {y u : ℝ} (hy : 0 ≤ y) (hyu : y ≤ u)
    (hym : y ≤ m * u ^ 2) : fpfWeight k y ≤ 2 ^ m * (2 * u) ^ k := by
  have hu : 0 ≤ u := hy.trans hyu
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.2 (Nat.factorial_pos k)
  have h1 : ∑ π ∈ fpfPerms k, y ^ permLength π ≤ u ^ k * ((m.ascFactorial k : ℕ) : ℝ) := by
    calc ∑ π ∈ fpfPerms k, y ^ permLength π
        ≤ ∑ π ∈ fpfPerms k, u ^ k * (m : ℝ) ^ numCycles π :=
          Finset.sum_le_sum fun π hπ =>
            pow_permLength_le (Finset.mem_filter.1 hπ).2 hy hyu hym
      _ ≤ ∑ π : Perm (Fin k), u ^ k * (m : ℝ) ^ numCycles π :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
            mul_nonneg (pow_nonneg hu _) (pow_nonneg (Nat.cast_nonneg _) _)
      _ = u ^ k * ((m.ascFactorial k : ℕ) : ℝ) := by rw [← Finset.mul_sum, sum_pow_numCycles hm]
  have h2 : ((m.ascFactorial k : ℕ) : ℝ) ≤ k.factorial * 2 ^ (m + k) := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose']
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ hfac.le
    have h3 := Nat.choose_le_two_pow (m + k - 1) k
    have h4 : (2 : ℕ) ^ (m + k - 1) ≤ 2 ^ (m + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h3.trans h4
  unfold fpfWeight
  rw [inv_mul_le_iff₀ hfac]
  calc ∑ π ∈ fpfPerms k, y ^ permLength π ≤ u ^ k * ((m.ascFactorial k : ℕ) : ℝ) := h1
    _ ≤ u ^ k * (k.factorial * 2 ^ (m + k)) := mul_le_mul_of_nonneg_left h2 (pow_nonneg hu _)
    _ = k.factorial * (2 ^ m * (2 * u) ^ k) := by rw [pow_add, mul_pow]; ring

/-- **Exponential bound on the small supports**: if `0 < y ≤ 1`, `t ≥ 0` and `4 t y ≤ 1`, then
`1 + ∑_{k=2}^K t^k S_k(y) ≤ exp(32 y t²)`. -/
theorem one_add_sum_fpfWeight_le {y t : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (ht : 0 ≤ t)
    (hty : 4 * t * y ≤ 1) (K : ℕ) :
    1 + ∑ k ∈ Finset.Icc 2 K, t ^ k * fpfWeight k y ≤ Real.exp (32 * (y * t ^ 2)) := by
  set M := y * t ^ 2 with hM
  have hM0 : 0 ≤ M := mul_nonneg hy.le (sq_nonneg t)
  have hIcc : Finset.Icc 2 K ⊆ Finset.Ico 2 (K + 1) := fun k hk => by
    rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega
  by_cases hsmall : M ≤ 1 / 16
  · -- `u = √y`, `m = 1`
    set q := 2 * (t * Real.sqrt y) with hq
    have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    have hq0 : 0 ≤ q := by positivity
    have hq2 : q ^ 2 = 4 * M := by rw [hq, hM]; linear_combination (4 * t ^ 2) * hsy
    have hq1 : q ≤ 1 / 2 := by
      have : q ^ 2 ≤ (1 / 2) ^ 2 := by rw [hq2]; linarith
      exact (pow_le_pow_iff_left₀ hq0 (by norm_num) (by norm_num)).1 this
    have hterm : ∀ k, t ^ k * fpfWeight k y ≤ 2 * q ^ k := fun k => by
      have h := fpfWeight_le (k := k) (m := 1) (u := Real.sqrt y) le_rfl hy.le
        (by
          have := Real.sqrt_le_sqrt hy1
          rw [Real.sqrt_one] at this
          calc y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt hy.le).symm
            _ ≤ Real.sqrt y * 1 := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
            _ = Real.sqrt y := mul_one _)
        (by rw [Nat.cast_one, one_mul, hsy])
      calc t ^ k * fpfWeight k y ≤ t ^ k * (2 ^ 1 * (2 * Real.sqrt y) ^ k) :=
            mul_le_mul_of_nonneg_left h (pow_nonneg ht _)
        _ = 2 * q ^ k := by rw [hq, mul_pow, mul_pow, mul_pow]; ring
    have hgeom : ∑ k ∈ Finset.Icc 2 K, q ^ k ≤ q ^ 2 / (1 - q) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hIcc fun _ _ _ => pow_nonneg hq0 _).trans
        (geom_sum_Ico_le_of_lt_one hq0 (by linarith))
    have h1q : q ^ 2 / (1 - q) ≤ 2 * q ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * (1 - q) by linarith) (sq_nonneg q)
      linarith
    calc 1 + ∑ k ∈ Finset.Icc 2 K, t ^ k * fpfWeight k y
        ≤ 1 + ∑ k ∈ Finset.Icc 2 K, 2 * q ^ k :=
          by linarith [Finset.sum_le_sum fun k (_ : k ∈ Finset.Icc 2 K) => hterm k]
      _ ≤ 1 + 16 * M := by
          rw [← Finset.mul_sum]
          linarith
      _ ≤ 1 + 32 * M := by linarith
      _ ≤ Real.exp (32 * M) := by linarith [Real.add_one_le_exp (32 * M)]
  · -- `u = 1 / (4 t)`, `m = ⌈16 M⌉`
    push Not at hsmall
    have ht0 : 0 < t := by
      rcases ht.lt_or_eq with h | h
      · exact h
      · exfalso; rw [hM, ← h] at hsmall; norm_num at hsmall
    set m := ⌈16 * M⌉₊ with hm
    have hm16 : 16 * M ≤ m := Nat.le_ceil _
    have hm1 : 1 ≤ m := by
      have : (0 : ℝ) < m := by linarith
      exact_mod_cast this
    have hmle : (m : ℝ) ≤ 16 * M + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    set u := 1 / (4 * t) with hu
    have hyu : y ≤ u := by rw [hu, le_div_iff₀ (by positivity)]; linarith
    have hym : y ≤ m * u ^ 2 := by
      rw [hu, div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]
      have : y * (4 * t) ^ 2 = 16 * M := by rw [hM]; ring
      linarith
    have hterm : ∀ k, t ^ k * fpfWeight k y ≤ 2 ^ m * (1 / 2) ^ k := fun k => by
      have h := fpfWeight_le (k := k) hm1 hy.le hyu hym
      calc t ^ k * fpfWeight k y ≤ t ^ k * (2 ^ m * (2 * u) ^ k) :=
            mul_le_mul_of_nonneg_left h (pow_nonneg ht _)
        _ = 2 ^ m * (2 * u * t) ^ k := by rw [mul_pow (2 * u) t k]; ring
        _ = 2 ^ m * (1 / 2) ^ k := by
            congr 2; rw [hu]; field_simp; norm_num
    have hgeom : ∑ k ∈ Finset.Icc 2 K, ((1 : ℝ) / 2) ^ k ≤ 1 / 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hIcc fun _ _ _ => by positivity).trans
        ((geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (le_of_eq ?_))
      norm_num
    have h2m : (2 : ℝ) ≤ 2 ^ m := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm1
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hexp : (2 : ℝ) ^ m ≤ Real.exp (32 * M) := by
      rw [show (2 : ℝ) ^ m = Real.exp (m * Real.log 2) by
        rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg m)
      linarith
    calc 1 + ∑ k ∈ Finset.Icc 2 K, t ^ k * fpfWeight k y
        ≤ 1 + ∑ k ∈ Finset.Icc 2 K, 2 ^ m * ((1 : ℝ) / 2) ^ k :=
          by linarith [Finset.sum_le_sum fun k (_ : k ∈ Finset.Icc 2 K) => hterm k]
      _ ≤ 1 + 2 ^ m * (1 / 2) := by
          rw [← Finset.mul_sum]
          gcongr
      _ ≤ 2 ^ m := by linarith
      _ ≤ Real.exp (32 * M) := hexp

end FpfWeights

/-! ### Character bounds for the three support ranges -/

section RangeBounds

variable {N : ℕ}

theorem half_pow_le_descFactorial {k : ℕ} (h2k : 2 * k ≤ N) :
    ((N : ℝ) / 2) ^ k ≤ (N.descFactorial k : ℝ) := by
  have h := Nat.pow_sub_le_descFactorial N k
  have h1 : (N : ℝ) / 2 ≤ ((N + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    have : (2 * k : ℝ) ≤ N := by exact_mod_cast h2k
    linarith
  calc ((N : ℝ) / 2) ^ k ≤ ((N + 1 - k : ℕ) : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) h1 k
    _ ≤ (N.descFactorial k : ℝ) := by exact_mod_cast h

theorem pow_le_two_exp_pow_mul_descFactorial {k : ℕ} (hk : k ≤ N) :
    (N : ℝ) ^ k ≤ (2 * Real.exp 1) ^ k * (N.descFactorial k : ℝ) := by
  by_cases h2k : 2 * k ≤ N
  · have h := half_pow_le_descFactorial h2k
    calc (N : ℝ) ^ k = 2 ^ k * ((N : ℝ) / 2) ^ k := by rw [div_pow]; field_simp
      _ ≤ (2 * Real.exp 1) ^ k * (N.descFactorial k : ℝ) := by
          refine mul_le_mul (pow_le_pow_left₀ (by norm_num) ?_ k) h (by positivity)
            (by positivity)
          have := Real.add_one_le_exp 1
          linarith
  · push Not at h2k
    have hfac : (k.factorial : ℝ) ≤ N.descFactorial k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      have : (1 : ℝ) ≤ N.choose k := by exact_mod_cast Nat.choose_pos hk
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) this
    have hst := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
    rw [div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos k))] at hst
    have hNk : (N : ℝ) ≤ 2 * k := by exact_mod_cast h2k.le
    calc (N : ℝ) ^ k ≤ (2 * (k : ℝ)) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hNk k
      _ = 2 ^ k * (k : ℝ) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (Real.exp k * k.factorial) := mul_le_mul_of_nonneg_left hst (by positivity)
      _ = (2 * Real.exp 1) ^ k * k.factorial := by
          rw [mul_pow, ← Real.exp_natCast_mul, mul_one]; ring
      _ ≤ (2 * Real.exp 1) ^ k * (N.descFactorial k : ℝ) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)

/-- **Explicit Féray–Śniady bound**: for `1 ≤ k`, `2k ≤ N` and
`max(p_1, p'_1, k) ≤ A ≤ N`, `|χ^p(π) / f^p| ≤ (8e)^k (A/N)^{|π|}`. -/
theorem norm_spechtChar_div_le_fs (p : Nat.Partition N) {k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ N)
    (π : Perm (Fin k)) {A : ℝ}
    (hmax : (max ((YoungDiagram.ofPartition p).rowLen 0)
      ((YoungDiagram.ofPartition p).colLen 0) : ℝ) ≤ A)
    (hkA : (k : ℝ) ≤ A) (hAN : A ≤ (N : ℝ)) :
    ‖spechtChar p (embedPerm (by omega : k ≤ N) π) / spechtChar p 1‖ ≤
      (8 * Real.exp 1) ^ k * (A / N) ^ permLength π := by
  have hkN : k ≤ N := by omega
  have h := spechtChar_div_dim_le p hk1 hkN π hmax hkA hAN
  refine h.trans ?_
  have hA : (0 : ℝ) < A := lt_of_lt_of_le (by exact_mod_cast hk1) hkA
  have hN : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hl : permLength π ≤ k := by
    unfold permLength; rw [Fintype.card_fin]; exact Nat.sub_le _ _
  have hD := half_pow_le_descFactorial h2k
  have hDpos : (0 : ℝ) < ((N : ℝ) / 2) ^ k := by positivity
  have hexp : Real.exp ((k : ℝ) * ((k : ℝ) - 1) / (2 * A)) ≤ Real.exp 1 ^ k := by
    rw [← Real.exp_natCast_mul, mul_one]
    refine Real.exp_le_exp.2 ?_
    rw [div_le_iff₀ (by positivity)]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have := mul_le_mul_of_nonneg_left (show (k : ℝ) - 1 ≤ 2 * A by linarith) hk0
    linarith
  have h4 : (4 : ℝ) ^ (k - 1) ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
  have hNk : (N : ℝ) ^ k = (N : ℝ) ^ (k - permLength π) * (N : ℝ) ^ permLength π := by
    rw [← pow_add]; congr 1; omega
  calc (4 : ℝ) ^ (k - 1) * Real.exp ((k : ℝ) * ((k : ℝ) - 1) / (2 * A)) * A ^ permLength π *
        (N : ℝ) ^ (k - permLength π) / (N.descFactorial k : ℝ)
      ≤ (4 : ℝ) ^ k * Real.exp 1 ^ k * A ^ permLength π * (N : ℝ) ^ (k - permLength π) /
          ((N : ℝ) / 2) ^ k := by
        refine div_le_div₀ (by positivity) ?_ hDpos hD
        gcongr
    _ = (8 * Real.exp 1) ^ k * (A / N) ^ permLength π := by
        rw [div_pow, div_pow, hNk, mul_pow, show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]
        field_simp

/-- **Small-support bound**: under the hypotheses of `norm_spechtChar_div_le_fs`,
`|T_k| ≤ (8e ‖E‖_F)^k S_k(A/N)`. -/
theorem norm_derangSum_le_fpfWeight (p : Nat.Partition N) (E : Matrix (Fin N) (Fin N) ℂ)
    {k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ N) {A : ℝ}
    (hmax : (max ((YoungDiagram.ofPartition p).rowLen 0)
      ((YoungDiagram.ofPartition p).colLen 0) : ℝ) ≤ A)
    (hkA : (k : ℝ) ≤ A) (hAN : A ≤ (N : ℝ)) :
    ‖derangSum p E k‖ ≤ (8 * Real.exp 1 * frobNorm E) ^ k * fpfWeight k (A / N) := by
  have hkN : k ≤ N := by omega
  have h := norm_derangSum_le_sum_fpf p E hkN
  refine h.trans ?_
  have hsum : ∑ π ∈ fpfPerms k, ‖spechtChar p (embedPerm hkN π) / spechtChar p 1‖ ≤
      (8 * Real.exp 1) ^ k * ∑ π ∈ fpfPerms k, (A / N) ^ permLength π := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun π _ => norm_spechtChar_div_le_fs p hk1 h2k π hmax hkA hAN
  unfold fpfWeight
  calc frobNorm E ^ k * ((k.factorial : ℝ)⁻¹ *
        ∑ π ∈ fpfPerms k, ‖spechtChar p (embedPerm hkN π) / spechtChar p 1‖)
      ≤ frobNorm E ^ k * ((k.factorial : ℝ)⁻¹ *
        ((8 * Real.exp 1) ^ k * ∑ π ∈ fpfPerms k, (A / N) ^ permLength π)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum
          (inv_nonneg.2 (Nat.cast_nonneg _))) (pow_nonneg (Real.sqrt_nonneg _) _)
    _ = (8 * Real.exp 1 * frobNorm E) ^ k * ((k.factorial : ℝ)⁻¹ *
        ∑ π ∈ fpfPerms k, (A / N) ^ permLength π) := by rw [mul_pow]; ring

theorem durfeeRank_le_sqrt (p : Nat.Partition N) :
    (durfeeRank (YoungDiagram.ofPartition p) : ℝ) ≤ Real.sqrt N := by
  have h := durfeeRank_sq_le (YoungDiagram.ofPartition p)
  rw [YoungDiagram.card_ofPartition] at h
  rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact_mod_cast h

/-- **Large-support bound** (from the Naruse-orthogonality bound): if `p_1 ≤ C √N` and
`p'_1 ≤ H √N`, then for `2 ≤ k ≤ N`, `|T_k| ≤ (6 e⁴ (C + H) ‖E‖_F / √k)^k`. -/
theorem norm_derangSum_le_large (p : Nat.Partition N) (E : Matrix (Fin N) (Fin N) ℂ)
    {C H : ℝ} (hW : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ C * Real.sqrt N)
    (hH : ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ≤ H * Real.sqrt N)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ N) :
    ‖derangSum p E k‖ ≤
      (6 * Real.exp 1 ^ 4 * (C + H) * frobNorm E / Real.sqrt k) ^ k := by
  set W := (YoungDiagram.ofPartition p).rowLen 0
  set H' := (YoungDiagram.ofPartition p).colLen 0
  set δ := durfeeRank (YoungDiagram.ofPartition p)
  set x := frobNorm E with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have h := norm_derangSum_le_naruse p E hk2 hk (W := W) (H := H') (δ := δ) le_rfl le_rfl le_rfl
  refine h.trans ?_
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hskN : Real.sqrt k ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast hk)
  have hNN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have he : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have hC : 0 ≤ C := by
    have : (0 : ℝ) * Real.sqrt N ≤ C * Real.sqrt N := by
      rw [zero_mul]; exact (Nat.cast_nonneg _).trans hW
    exact le_of_mul_le_mul_right this hsN
  have hH0 : 0 ≤ H := by
    have : (0 : ℝ) * Real.sqrt N ≤ H * Real.sqrt N := by
      rw [zero_mul]; exact (Nat.cast_nonneg _).trans hH
    exact le_of_mul_le_mul_right this hsN
  -- the exponential prefactor
  have hpre : Real.exp (Real.pi * Real.sqrt (k / 6 : ℝ)) ≤ (Real.exp 1 ^ 2) ^ k := by
    rw [← pow_mul, ← Real.exp_natCast_mul, mul_one]
    refine Real.exp_le_exp.2 ?_
    set t := Real.sqrt (k / 6 : ℝ)
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have ht2 : t ^ 2 = k / 6 := Real.sq_sqrt (by positivity)
    have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have ht3 : 1 / 3 ≤ t := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    have h1 : Real.pi * t ≤ 4 * t := mul_le_mul_of_nonneg_right Real.pi_le_four ht0
    have h2 : 4 * t * 1 ≤ 4 * t * (3 * t) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    push_cast
    linarith
  -- the falling factorial
  have hff : (N : ℝ) ^ k / (N.descFactorial k : ℝ) ≤ (2 * Real.exp 1) ^ k := by
    rw [div_le_iff₀ (Nat.cast_pos.2 (Nat.descFactorial_pos.2 hk))]
    exact pow_le_two_exp_pow_mul_descFactorial hk
  -- the base
  have hWH : ((W + H' - 1 : ℕ) : ℝ) ≤ (C + H) * Real.sqrt N := by
    have : ((W + H' - 1 : ℕ) : ℝ) ≤ (W : ℝ) + H' := by
      have := Nat.sub_le (W + H') 1
      exact_mod_cast this
    linarith
  have hδ : (δ : ℝ) ≤ Real.sqrt N := durfeeRank_le_sqrt p
  have hfac2 : 1 + 2 * (δ : ℝ) / Real.sqrt k ≤ 3 * Real.sqrt N / Real.sqrt k := by
    have : 1 + 2 * (δ : ℝ) / Real.sqrt k = (Real.sqrt k + 2 * δ) / Real.sqrt k := by
      field_simp
    rw [this, div_le_div_iff_of_pos_right hsk]
    linarith
  have hbase0 : 0 ≤ Real.exp 1 * ((W + H' - 1 : ℕ) : ℝ) / (N : ℝ) *
      (1 + 2 * (δ : ℝ) / Real.sqrt k) * x := by positivity
  have hbase : Real.exp 1 * ((W + H' - 1 : ℕ) : ℝ) / (N : ℝ) * (1 + 2 * (δ : ℝ) / Real.sqrt k) * x
      ≤ 3 * Real.exp 1 * (C + H) * x / Real.sqrt k := by
    calc Real.exp 1 * ((W + H' - 1 : ℕ) : ℝ) / (N : ℝ) * (1 + 2 * (δ : ℝ) / Real.sqrt k) * x
        ≤ Real.exp 1 * ((C + H) * Real.sqrt N) / (N : ℝ) * (3 * Real.sqrt N / Real.sqrt k) * x := by
          gcongr
      _ = 3 * Real.exp 1 * (C + H) * x / Real.sqrt k * (Real.sqrt N * Real.sqrt N / N) := by
          field_simp
      _ = 3 * Real.exp 1 * (C + H) * x / Real.sqrt k := by rw [hNN, div_self hN0.ne', mul_one]
  calc Real.exp (Real.pi * Real.sqrt (k / 6 : ℝ)) * ((N : ℝ) ^ k / (N.descFactorial k : ℝ)) *
        (Real.exp 1 * ((W + H' - 1 : ℕ) : ℝ) / (N : ℝ) * (1 + 2 * (δ : ℝ) / Real.sqrt k) * x) ^ k
      ≤ (Real.exp 1 ^ 2) ^ k * (2 * Real.exp 1) ^ k *
          (3 * Real.exp 1 * (C + H) * x / Real.sqrt k) ^ k := by
        gcongr
    _ = (6 * Real.exp 1 ^ 4 * (C + H) * x / Real.sqrt k) ^ k := by
        rw [← mul_pow, ← mul_pow]; congr 1; ring

end RangeBounds

/-! ### The derangement bound for bounded boxes -/

section Main

variable {N : ℕ}

theorem pow_le_four_mul_sq_mul_half_pow {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) {k : ℕ}
    (hk : 2 ≤ k) : r ^ k ≤ 4 * r ^ 2 * (1 / 2) ^ k := by
  have hk' : k = 2 + (k - 2) := by omega
  calc r ^ k = r ^ 2 * r ^ (k - 2) := by rw [← pow_add, ← hk']
    _ ≤ r ^ 2 * (1 / 2) ^ (k - 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr _) (sq_nonneg r)
    _ = 4 * r ^ 2 * (1 / 2) ^ k := by
        conv_rhs => rw [hk', pow_add]
        ring

theorem succ_sq_le_two_mul_two_pow : ∀ L : ℕ, 3 ≤ L → (L + 1) ^ 2 ≤ 2 * 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have h1 : (L + 1 + 1) ^ 2 ≤ 2 * (L + 1) ^ 2 := by nlinarith
    calc (L + 1 + 1) ^ 2 ≤ 2 * (L + 1) ^ 2 := h1
      _ ≤ 2 * (2 * 2 ^ L) := Nat.mul_le_mul_left 2 ih
      _ = 2 * 2 ^ (L + 1) := by ring

theorem mul_le_sqrt_of_pow_three_le {x K : ℝ} (hx : 0 ≤ x) (hx3 : x ^ 3 ≤ N) (hK : 0 ≤ K)
    (hK3 : K ^ 3 ≤ Real.sqrt N) : K * x ≤ Real.sqrt N := by
  have hs := Real.sqrt_nonneg (N : ℝ)
  have hNs : (N : ℝ) = Real.sqrt N ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  refine (pow_le_pow_iff_left₀ (mul_nonneg hK hx) hs (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
  calc (K * x) ^ 3 = K ^ 3 * x ^ 3 := mul_pow _ _ _
    _ ≤ Real.sqrt N * (N : ℝ) :=
        mul_le_mul hK3 hx3 (pow_nonneg hx _) hs
    _ = Real.sqrt N ^ 3 := by
        rw [show Real.sqrt N ^ 3 = Real.sqrt N * Real.sqrt N ^ 2 by ring,
          Real.sq_sqrt (Nat.cast_nonneg _)]

/-- **Large supports**: for `k > C_m √N`, every `T_k` is at
most `4 (B² + (32e)²) ‖E‖_F² 2^{-k}`, where `B = 6 e⁴ (C + H)`, provided
`8 B² ‖E‖_F² ≤ N` and `512 e B² ‖E‖_F³ ≤ N`. -/
theorem norm_derangSum_tail_le (p : Nat.Partition N) (E : Matrix (Fin N) (Fin N) ℂ)
    {C H Cm : ℝ} (hC0 : 0 ≤ C) (hH0 : 0 ≤ H) (hCm : 1 ≤ Cm) (hCCm : C ≤ Cm) (hHCm : H ≤ Cm)
    (hW : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ C * Real.sqrt N)
    (hH : ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ≤ H * Real.sqrt N)
    (hx2 : 8 * (6 * Real.exp 1 ^ 4 * (C + H)) ^ 2 * frobNorm E ^ 2 ≤ N)
    (hx3 : 512 * Real.exp 1 * (6 * Real.exp 1 ^ 4 * (C + H)) ^ 2 * frobNorm E ^ 3 ≤ N)
    {k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N) (hk : Cm * Real.sqrt N < k) :
    ‖derangSum p E k‖ ≤ 4 * ((6 * Real.exp 1 ^ 4 * (C + H)) ^ 2 + (32 * Real.exp 1) ^ 2) *
      frobNorm E ^ 2 * (1 / 2) ^ k := by
  set B := 6 * Real.exp 1 ^ 4 * (C + H) with hB
  set x := frobNorm E with hxdef
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hB0 : 0 ≤ B := by positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hskk : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk0.le
  have hNs : (N : ℝ) = Real.sqrt N ^ 2 := (Real.sq_sqrt hN0.le).symm
  have hsk' : Real.sqrt N < k := lt_of_le_of_lt (le_mul_of_one_le_left hsN hCm) hk
  have hNk : (N : ℝ) < (k : ℝ) ^ 2 := by rw [hNs]; exact pow_lt_pow_left₀ hsk' hsN two_ne_zero
  have hhalf : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  have hD : B ^ 2 ≤ B ^ 2 + (32 * Real.exp 1) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hD' : (32 * Real.exp 1) ^ 2 ≤ B ^ 2 + (32 * Real.exp 1) ^ 2 :=
    le_add_of_nonneg_left (sq_nonneg _)
  set r := B * x / Real.sqrt k with hr
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ^ 2 = B ^ 2 * x ^ 2 / k := by rw [hr, div_pow, mul_pow, hskk]
  by_cases hcase : r ≤ 1 / 2
  · have h := norm_derangSum_le_large p E hW hH hk2 hkN
    have h' : ‖derangSum p E k‖ ≤ r ^ k := by
      refine h.trans (le_of_eq ?_)
      rw [hr, hB]
    refine h'.trans ((pow_le_four_mul_sq_mul_half_pow hr0 hcase hk2).trans ?_)
    rw [hr2]
    have h1 : B ^ 2 * x ^ 2 / k ≤ (B ^ 2 + (32 * Real.exp 1) ^ 2) * x ^ 2 := by
      rw [div_le_iff₀ hk0]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      calc B ^ 2 * x ^ 2 = B ^ 2 * x ^ 2 * 1 := (mul_one _).symm
        _ ≤ B ^ 2 * x ^ 2 * k := mul_le_mul_of_nonneg_left hk1 (by positivity)
        _ ≤ (B ^ 2 + (32 * Real.exp 1) ^ 2) * x ^ 2 * k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (sq_nonneg x)) hk0.le
    have := mul_le_mul_of_nonneg_right h1 hhalf
    linarith
  · push Not at hcase
    have hk4 : (k : ℝ) < 4 * B ^ 2 * x ^ 2 := by
      have h1 : (1 / 2 : ℝ) ^ 2 < r ^ 2 := pow_lt_pow_left₀ hcase (by norm_num) two_ne_zero
      rw [hr2, lt_div_iff₀ hk0] at h1
      linarith
    have h2k : 2 * k ≤ N := by
      have : (2 * k : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have hmax : (max ((YoungDiagram.ofPartition p).rowLen 0)
        ((YoungDiagram.ofPartition p).colLen 0) : ℝ) ≤ k := by
      have h1 : C * Real.sqrt N ≤ Cm * Real.sqrt N := mul_le_mul_of_nonneg_right hCCm hsN
      have h2 : H * Real.sqrt N ≤ Cm * Real.sqrt N := mul_le_mul_of_nonneg_right hHCm hsN
      refine max_le ?_ ?_
      · linarith
      · linarith
    have h := norm_derangSum_le_fpfWeight p E (by omega) h2k hmax le_rfl (by exact_mod_cast hkN)
    set m := ⌈(N : ℝ) / (4 * k)⌉₊ with hm
    have hm4 : (N : ℝ) / (4 * k) ≤ m := Nat.le_ceil _
    have hm1 : 1 ≤ m := by
      have : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm4
      exact_mod_cast this
    have hmk : m ≤ k := by
      have h1 : (m : ℝ) < N / (4 * k) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (N : ℝ) / (4 * k) < k / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h3 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have : (m : ℝ) ≤ k := by linarith
      exact_mod_cast this
    have hw := fpfWeight_le (k := k) hm1 (y := (k : ℝ) / N) (u := 2 * k / N) (by positivity)
      (by rw [div_le_div_iff_of_pos_right hN0]; linarith)
      (by
        have h1 : (N : ℝ) ≤ 4 * m * k := by
          rw [div_le_iff₀ (by positivity)] at hm4; linarith
        calc (k : ℝ) / N = N * k / N ^ 2 := by field_simp
          _ ≤ (4 * m * k) * k / N ^ 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hk0.le) (by positivity)
          _ = m * (2 * k / N) ^ 2 := by ring)
    have h2m : (2 : ℝ) ^ m ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hmk
    set ρ := 64 * Real.exp 1 * x * k / N with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    have hρhalf : ρ ≤ 1 / 2 := by
      rw [hρ, div_le_iff₀ hN0]
      have : 64 * Real.exp 1 * x * k ≤ 64 * Real.exp 1 * x * (4 * B ^ 2 * x ^ 2) :=
        mul_le_mul_of_nonneg_left hk4.le (by positivity)
      linarith
    have hT : ‖derangSum p E k‖ ≤ ρ ^ k := by
      refine h.trans ?_
      calc (8 * Real.exp 1 * x) ^ k * fpfWeight k (k / N)
          ≤ (8 * Real.exp 1 * x) ^ k * (2 ^ m * (2 * (2 * k / N)) ^ k) :=
            mul_le_mul_of_nonneg_left hw (by positivity)
        _ ≤ (8 * Real.exp 1 * x) ^ k * (2 ^ k * (2 * (2 * k / N)) ^ k) := by gcongr
        _ = ρ ^ k := by
            rw [← mul_pow, ← mul_pow]
            congr 1
            rw [hρ]
            ring
    refine hT.trans ((pow_le_four_mul_sq_mul_half_pow hρ0 hρhalf hk2).trans ?_)
    have hρ2 : ρ ^ 2 ≤ (32 * Real.exp 1) ^ 2 * x ^ 2 := by
      have hkN2 : (2 * k : ℝ) ≤ N := by exact_mod_cast h2k
      have h1 : ρ ≤ 32 * Real.exp 1 * x := by
        rw [hρ, div_le_iff₀ hN0]
        have : 0 ≤ 32 * Real.exp 1 * x := by positivity
        have := mul_le_mul_of_nonneg_left hkN2 this
        linarith
      calc ρ ^ 2 ≤ (32 * Real.exp 1 * x) ^ 2 := pow_le_pow_left₀ hρ0 h1 2
        _ = (32 * Real.exp 1) ^ 2 * x ^ 2 := mul_pow _ _ _
    have := mul_le_mul_of_nonneg_right hρ2 hhalf
    have h3 : (32 * Real.exp 1) ^ 2 * x ^ 2 * (1 / 2) ^ k ≤
        (B ^ 2 + (32 * Real.exp 1) ^ 2) * x ^ 2 * (1 / 2) ^ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD' (sq_nonneg x)) hhalf
    linarith

/-- **Small supports**: for `2 ≤ k ≤ C_m √N`, the derangement sums
are bounded through the exponential formula for fixed-point-free permutations, giving
`1 + ∑_{k ≤ C_m √N} |T_k| ≤ exp(2048 e² C_m ‖E‖_F² / √N)`. -/
theorem one_add_sum_small_le (p : Nat.Partition N) (E : Matrix (Fin N) (Fin N) ℂ)
    {C H Cm : ℝ} (hCm : 0 < Cm) (hCCm : C ≤ Cm) (hHCm : H ≤ Cm)
    (hW : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ C * Real.sqrt N)
    (hH : ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ≤ H * Real.sqrt N)
    (hs : 2 * Cm ≤ Real.sqrt N) (hx : 32 * Real.exp 1 * Cm * frobNorm E ≤ Real.sqrt N) :
    1 + ∑ k ∈ (Finset.Icc 2 N).filter (fun k => k ≤ ⌊Cm * Real.sqrt N⌋₊), ‖derangSum p E k‖ ≤
      Real.exp (2048 * Real.exp 1 ^ 2 * Cm * frobNorm E ^ 2 / Real.sqrt N) := by
  set sN := Real.sqrt N with hsN
  set x := frobNorm E with hxdef
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hs0 : 0 < sN := lt_of_lt_of_le (by linarith) hs
  have hNs : (N : ℝ) = sN * sN := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  have hN0 : (0 : ℝ) < N := by rw [hNs]; positivity
  set A := Cm * sN with hA
  set y := A / N with hy
  set t := 8 * Real.exp 1 * x with ht
  have hy' : y = Cm / sN := by rw [hy, hA, hNs]; field_simp
  have hterm : ∀ k ∈ (Finset.Icc 2 N).filter (fun k => k ≤ ⌊A⌋₊),
      ‖derangSum p E k‖ ≤ t ^ k * fpfWeight k y := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk2, _⟩, hkL⟩ := hk
    have hkA : (k : ℝ) ≤ A := (Nat.cast_le.2 hkL).trans (Nat.floor_le (by positivity))
    have h2k : 2 * k ≤ N := by
      have h1 : 2 * Cm * sN ≤ sN * sN := mul_le_mul_of_nonneg_right hs hs0.le
      have : (2 * k : ℝ) ≤ N := by rw [hNs]; linarith
      exact_mod_cast this
    have hmax : (max ((YoungDiagram.ofPartition p).rowLen 0)
        ((YoungDiagram.ofPartition p).colLen 0) : ℝ) ≤ A := by
      exact max_le (hW.trans (mul_le_mul_of_nonneg_right hCCm hs0.le))
        (hH.trans (mul_le_mul_of_nonneg_right hHCm hs0.le))
    have hAN : A ≤ N := by
      have h1 : 2 * Cm * sN ≤ sN * sN := mul_le_mul_of_nonneg_right hs hs0.le
      have h2 : 0 ≤ Cm * sN := by positivity
      rw [hNs, hA]; linarith
    exact norm_derangSum_le_fpfWeight p E (by omega) h2k hmax hkA hAN
  have hy0 : 0 < y := by rw [hy']; positivity
  have hy1 : y ≤ 1 := by rw [hy', div_le_one hs0]; linarith
  have hty : 4 * t * y ≤ 1 := by
    rw [hy', ht]
    rw [show 4 * (8 * Real.exp 1 * x) * (Cm / sN) = 32 * Real.exp 1 * Cm * x / sN by ring,
      div_le_one hs0]
    exact hx
  have hmain := one_add_sum_fpfWeight_le hy0 hy1 (by positivity) hty N
  have hsub : ∑ k ∈ (Finset.Icc 2 N).filter (fun k => k ≤ ⌊A⌋₊), ‖derangSum p E k‖ ≤
      ∑ k ∈ Finset.Icc 2 N, t ^ k * fpfWeight k y :=
    (Finset.sum_le_sum hterm).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun k _ _ =>
        mul_nonneg (pow_nonneg (by positivity) _) (fpfWeight_nonneg k hy0.le))
  have hexp : 32 * (y * t ^ 2) = 2048 * Real.exp 1 ^ 2 * Cm * x ^ 2 / sN := by
    rw [hy', ht]; field_simp; ring
  rw [← hexp]
  linarith

theorem exp_add_le_exp_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.exp a + b ≤ Real.exp (a + b) := by
  rw [Real.exp_add]
  have h1 : 1 ≤ Real.exp a := Real.one_le_exp ha
  have h2 : b + 1 ≤ Real.exp b := Real.add_one_le_exp b
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos a).le
  have h4 : b ≤ Real.exp a * b := le_mul_of_one_le_left hb h1
  linarith

/-- **The subdiagram derangement bound**, with arbitrary box constants: for all
`C_box, H_box ≥ 1` there are `c_eff, c_der > 0` and `N₀` such that for every `N ≥ N₀`, every
`p ⊢ N` with `p_1 ≤ C_box √N` and `p'_1 ≤ H_box √N`, and every `E` with zero diagonal and
`‖E‖_F ≤ c_eff N^{1/3}`, `Re I_p(1 + E) ≤ exp(c_der ‖E‖_F² / √N)`. The matrix `E` need not be
Hermitian. -/
theorem derangement_bound_of_box (C_box H_box : ℝ) (hC : 1 ≤ C_box) (hH : 1 ≤ H_box) :
    ∃ c_eff > 0, ∃ c_der > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : Nat.Partition N,
      ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ C_box * Real.sqrt N →
      ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ≤ H_box * Real.sqrt N →
      ∀ E : Matrix (Fin N) (Fin N) ℂ, (∀ i, E i i = 0) →
        frobNorm E ≤ c_eff * (N : ℝ) ^ ((1 : ℝ) / 3) →
        (normImmanant p (1 + E)).re ≤ Real.exp (c_der / Real.sqrt N * frobNorm E ^ 2) := by
  set Cm := max C_box H_box with hCm
  set B := 6 * Real.exp 1 ^ 4 * (C_box + H_box) with hB
  set D := B ^ 2 + (32 * Real.exp 1) ^ 2 with hD
  set ce := 1 / (512 * Real.exp 1 * B ^ 2) with hce
  set cd := 2048 * Real.exp 1 ^ 2 * Cm + 1 with hcd
  set R := max (max (max (2 * Cm) ((32 * Real.exp 1 * Cm) ^ 3)) (max ((3 * B) ^ 3) (8 * D))) 4
    with hR
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hCm1 : 1 ≤ Cm := hC.trans (le_max_left _ _)
  have hB1 : 1 ≤ B := by
    rw [hB]
    have : 1 ≤ Real.exp 1 ^ 4 := one_le_pow₀ he1
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hce0 : 0 < ce := by positivity
  have hce1 : ce ≤ 1 := by
    rw [hce, div_le_one (by positivity)]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hB1)
  refine ⟨ce, hce0, cd, by positivity, ⌈R ^ 2⌉₊, ?_⟩
  intro N hN p hW hHp E hdiag hx
  set sN := Real.sqrt N with hsN
  set x := frobNorm E with hxdef
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hR0 : 0 ≤ R := le_trans (by norm_num) (le_max_right _ _)
  have hRs : R ≤ sN := by
    have h1 : R ^ 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    rw [hsN, Real.le_sqrt hR0 (Nat.cast_nonneg _)]
    exact h1
  have hs2C : 2 * Cm ≤ sN :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hRs
  have hs32 : (32 * Real.exp 1 * Cm) ^ 3 ≤ sN :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hRs
  have hs3B : (3 * B) ^ 3 ≤ sN :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hRs
  have hs8D : 8 * D ≤ sN :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hRs
  have hs4 : 4 ≤ sN := le_trans (le_max_right _ _) hRs
  have hs0 : 0 < sN := by linarith
  have hNs : (N : ℝ) = sN * sN := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  have hN0 : (0 : ℝ) < N := by rw [hNs]; positivity
  -- the cube of the Frobenius norm
  have hxc : x ^ 3 ≤ ce * N := by
    have h1 : x ^ 3 ≤ (ce * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ hx0 hx 3
    have h2 : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have h3 : ce ^ 3 ≤ ce := by
      calc ce ^ 3 = ce * ce ^ 2 := by ring
        _ ≤ ce * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hce0.le hce1) hce0.le
        _ = ce := mul_one _
    calc x ^ 3 ≤ (ce * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := h1
      _ = ce ^ 3 * N := by rw [mul_pow, h2]
      _ ≤ ce * N := mul_le_mul_of_nonneg_right h3 hN0.le
  have hxN : x ^ 3 ≤ N := hxc.trans (mul_le_of_le_one_left hN0.le hce1)
  have hx3 : 512 * Real.exp 1 * B ^ 2 * x ^ 3 ≤ N := by
    have h1 : 512 * Real.exp 1 * B ^ 2 * ce = 1 := by rw [hce]; field_simp
    calc 512 * Real.exp 1 * B ^ 2 * x ^ 3 ≤ 512 * Real.exp 1 * B ^ 2 * (ce * N) :=
          mul_le_mul_of_nonneg_left hxc (by positivity)
      _ = (512 * Real.exp 1 * B ^ 2 * ce) * N := by ring
      _ = N := by rw [h1, one_mul]
  have hx1 : 32 * Real.exp 1 * Cm * x ≤ sN :=
    mul_le_sqrt_of_pow_three_le hx0 hxN (by positivity) hs32
  have hx2 : 8 * B ^ 2 * x ^ 2 ≤ N := by
    have h := mul_le_sqrt_of_pow_three_le hx0 hxN (by positivity) hs3B
    have h2 : (3 * B * x) ^ 2 ≤ sN * sN := by
      rw [← sq]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h3 : 0 ≤ B ^ 2 * x ^ 2 := by positivity
    rw [hNs]
    linarith
  -- the expansion
  rw [normImmanant_one_add_eq_sum_derangSum p E hdiag, Complex.add_re, Complex.one_re,
    Complex.re_sum]
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌊Cm * sN⌋₊ := ⟨_, rfl⟩
  have hre : ∑ k ∈ Finset.Icc 2 N, (derangSum p E k).re ≤
      ∑ k ∈ Finset.Icc 2 N, ‖derangSum p E k‖ :=
    Finset.sum_le_sum fun k _ => Complex.re_le_norm _
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 N) (fun k => k ≤ L)
    (fun k => ‖derangSum p E k‖)
  have hsmall : 1 + ∑ k ∈ (Finset.Icc 2 N).filter (fun k => k ≤ L), ‖derangSum p E k‖ ≤
      Real.exp (2048 * Real.exp 1 ^ 2 * Cm * x ^ 2 / sN) := by
    rw [hL]
    exact one_add_sum_small_le p E (by linarith) (le_max_left C_box H_box)
      (le_max_right C_box H_box) hW hHp hs2C hx1
  -- the tail
  have hLs : sN < L + 1 := by
    have h1 := Nat.lt_floor_add_one (Cm * sN)
    have h2 : sN ≤ Cm * sN := le_mul_of_one_le_left hs0.le hCm1
    rw [← hL] at h1
    linarith
  have hL3 : 3 ≤ L := by
    have : (3 : ℝ) < L := by linarith
    exact_mod_cast this.le
  have htail : ∑ k ∈ (Finset.Icc 2 N).filter (fun k => ¬k ≤ L), ‖derangSum p E k‖ ≤
      x ^ 2 / sN := by
    have hterm : ∀ k ∈ (Finset.Icc 2 N).filter (fun k => ¬k ≤ L),
        ‖derangSum p E k‖ ≤ 4 * D * x ^ 2 * (1 / 2) ^ k := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk2, hkN⟩, hkL⟩ := hk
      have hlt : Cm * sN < k := Nat.lt_of_floor_lt (by omega)
      exact norm_derangSum_tail_le p E (by linarith) (by linarith) hCm1 (le_max_left _ _)
        (le_max_right _ _) hW hHp hx2 hx3 hk2 hkN hlt
    have hsub : (Finset.Icc 2 N).filter (fun k => ¬k ≤ L) ⊆ Finset.Ico (L + 1) (N + 1) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Ico]
      omega
    have hgeom : ∑ k ∈ Finset.Ico (L + 1) (N + 1), ((1 : ℝ) / 2) ^ k ≤ 2 * (1 / 2) ^ (L + 1) := by
      refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (le_of_eq ?_)
      ring
    have h2L : 4 * D * sN ≤ 2 ^ L := by
      have h1 := succ_sq_le_two_mul_two_pow L hL3
      have h1' : ((L : ℝ) + 1) ^ 2 ≤ 2 * 2 ^ L := by exact_mod_cast h1
      have h2 : 4 * D * sN ≤ (sN / 2) * sN := mul_le_mul_of_nonneg_right (by linarith) hs0.le
      have h3 : sN * sN ≤ ((L : ℝ) + 1) * ((L : ℝ) + 1) :=
        mul_self_le_mul_self hs0.le hLs.le
      linarith
    calc ∑ k ∈ (Finset.Icc 2 N).filter (fun k => ¬k ≤ L), ‖derangSum p E k‖
        ≤ ∑ k ∈ (Finset.Icc 2 N).filter (fun k => ¬k ≤ L), 4 * D * x ^ 2 * (1 / 2) ^ k :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Finset.Ico (L + 1) (N + 1), 4 * D * x ^ 2 * (1 / 2) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 4 * D * x ^ 2 * ∑ k ∈ Finset.Ico (L + 1) (N + 1), ((1 : ℝ) / 2) ^ k := by
          rw [Finset.mul_sum]
      _ ≤ 4 * D * x ^ 2 * (2 * (1 / 2) ^ (L + 1)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = x ^ 2 * (4 * D / 2 ^ L) := by
          rw [one_div_pow, pow_succ]; field_simp; rw [pow_succ]; ring
      _ ≤ x ^ 2 * (1 / sN) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg x)
          rw [div_le_div_iff₀ (by positivity) hs0]
          linarith
      _ = x ^ 2 / sN := by ring
  have hfin := exp_add_le_exp_add
    (show 0 ≤ 2048 * Real.exp 1 ^ 2 * Cm * x ^ 2 / sN by positivity)
    (show 0 ≤ x ^ 2 / sN by positivity)
  have hcd' : 2048 * Real.exp 1 ^ 2 * Cm * x ^ 2 / sN + x ^ 2 / sN = cd / sN * x ^ 2 := by
    rw [hcd]; field_simp
  rw [hcd'] at hfin
  linarith

/-- The derangement bound at the box constants `C_box = 21`, `H_box = 2` of the qualitative
route. -/
theorem derangement_bound_qual :
    ∃ c_eff > 0, ∃ c_der > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : Nat.Partition N,
      ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ 21 * Real.sqrt N →
      ((YoungDiagram.ofPartition p).colLen 0 : ℝ) ≤ 2 * Real.sqrt N →
      ∀ E : Matrix (Fin N) (Fin N) ℂ, (∀ i, E i i = 0) →
        frobNorm E ≤ c_eff * (N : ℝ) ^ ((1 : ℝ) / 3) →
        (normImmanant p (1 + E)).re ≤ Real.exp (c_der / Real.sqrt N * frobNorm E ^ 2) :=
  derangement_bound_of_box 21 2 (by norm_num) (by norm_num)

end Main

end Lieb
