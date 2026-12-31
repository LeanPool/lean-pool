/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.MarmorPathFamilies.Moments
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.NormNum

/-!
# PositiveDefinite: Elimination of the Positive-Definite Regime (`2|d| ≤ a`)

This module rules out every extremal family with `n ≥ 3`, `d ≠ 0`, `1 ≤ a`, `2a ≤ n`,
and `2|d| ≤ a` (where `a = k - l₂` and `d = l₁ - l₂`):

1. `pathQuad_eq_sos` & `edgeSOS_pos_of_ne_zero`: the sum-of-squares decomposition
   `q(w) = (a - 2|d|) ∑ w_i^2 + |d| (w_0^2 + ∑ (w_t + ε w_{t+1})^2 + w_{n-1}^2)`
   makes `q` strictly positive definite on `ℚ^n`.
2. `exists_dual_weights`: injectivity of `w ↦ f_w` on `ℚ^n` implies surjectivity by
   finite dimensionality, producing a dual weight vector `w*` with `f_{w*} ≡ 1`.
3. `upper_bound_N`: Cauchy–Schwarz at `w = 1` gives `n N ≤ n θ - 2d`, where
   `θ = a + 2d` and `N = k^2 - n l₂`.
4. `edgeSOS_pos_cs` & `no_exceptional_small_ratio`: comparing `N · S(w*)^2 = n · q(w*)`
   against the lower bound from the sum-of-squares decomposition traps the integer `N`
   strictly between two consecutive integers (`θ - 1 < N < θ` for `d > 0`, and
   `θ < N < θ + 1` for `d < 0`).
-/

@[expose] public section

namespace MarmorQ51

/-! ## Sum-of-Squares Decomposition and Strict Positivity -/

/-- Boundary-regularized path energy
`w_0^2 + ∑_{t=0}^{n-2} (w_t + ε w_{t+1})^2 + w_{n-1}^2`. -/
def edgeSOS {n : ℕ} (hn : 1 ≤ n) (ε : ℚ) (w : Fin n → ℚ) : ℚ :=
  w ⟨0, by omega⟩ ^ 2 +
  (∑ t : Fin (n - 1), (w ⟨t.val, by omega⟩ + ε * w ⟨t.val + 1, by omega⟩) ^ 2) +
  w ⟨n - 1, by omega⟩ ^ 2

private lemma sum_eq_head_add_tail {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℚ) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + ∑ t : Fin (n - 1), f ⟨t.val + 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_succ]
    rfl

private lemma sum_eq_init_add_last {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℚ) :
    ∑ i : Fin n, f i = (∑ t : Fin (n - 1), f ⟨t.val, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    rfl

/-- Sum-of-squares decomposition of `pathQuad` for any `ε ∈ {+1, -1}` with `d = ε |d|`. -/
theorem pathQuad_eq_sos {n : ℕ} (hn : 1 ≤ n) (a d absD ε : ℚ)
    (hε : ε ^ 2 = 1) (hd : d = ε * absD) (w : Fin n → ℚ) :
    pathQuad a d w =
      (a - 2 * absD) * (∑ i : Fin n, w i ^ 2) + absD * edgeSOS hn ε w := by
  have hexp :
      ∑ t : Fin (n - 1), (w ⟨t.val, by omega⟩ + ε * w ⟨t.val + 1, by omega⟩) ^ 2 =
        (∑ t : Fin (n - 1), w ⟨t.val, by omega⟩ ^ 2) +
        2 * ε * adjSum w +
        (∑ t : Fin (n - 1), w ⟨t.val + 1, by omega⟩ ^ 2) := by
    have hterm : ∀ t : Fin (n - 1),
        (w ⟨t.val, by omega⟩ + ε * w ⟨t.val + 1, by omega⟩) ^ 2 =
          w ⟨t.val, by omega⟩ ^ 2 +
          2 * ε * (w ⟨t.val, by omega⟩ * w ⟨t.val + 1, by omega⟩) +
          w ⟨t.val + 1, by omega⟩ ^ 2 := by
      intro t
      calc
        (w ⟨t.val, by omega⟩ + ε * w ⟨t.val + 1, by omega⟩) ^ 2
            = w ⟨t.val, by omega⟩ ^ 2 +
              2 * ε * (w ⟨t.val, by omega⟩ * w ⟨t.val + 1, by omega⟩) +
              ε ^ 2 * w ⟨t.val + 1, by omega⟩ ^ 2 := by ring
        _ = w ⟨t.val, by omega⟩ ^ 2 +
              2 * ε * (w ⟨t.val, by omega⟩ * w ⟨t.val + 1, by omega⟩) +
              w ⟨t.val + 1, by omega⟩ ^ 2 := by rw [hε]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [adjSum, Finset.mul_sum]
  have h1 := sum_eq_head_add_tail hn (fun i => w i ^ 2)
  have h2 := sum_eq_init_add_last hn (fun i => w i ^ 2)
  have hedge : edgeSOS hn ε w = 2 * (∑ i : Fin n, w i ^ 2) + 2 * ε * adjSum w := by
    unfold edgeSOS
    rw [hexp]
    linarith
  rw [pathQuad, hedge, hd]
  ring

/-- The path energy `edgeSOS` is strictly positive on every nonzero vector `w : Fin n → ℚ`. -/
theorem edgeSOS_pos_of_ne_zero {n : ℕ} (hn : 1 ≤ n) (ε : ℚ) (hε : ε ^ 2 = 1)
    {w : Fin n → ℚ} (hw : w ≠ 0) :
    0 < edgeSOS hn ε w := by
  have h0 : 0 ≤ w ⟨0, by omega⟩ ^ 2 := sq_nonneg _
  have hmid :
      0 ≤ ∑ t : Fin (n - 1), (w ⟨t.val, by omega⟩ + ε * w ⟨t.val + 1, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlast : 0 ≤ w ⟨n - 1, by omega⟩ ^ 2 := sq_nonneg _
  have hge : 0 ≤ edgeSOS hn ε w := by
    unfold edgeSOS
    linarith
  rcases lt_or_eq_of_le hge with hlt | heq
  · exact hlt
  · exfalso
    apply hw
    funext i
    have hw0_sq : w ⟨0, by omega⟩ ^ 2 = 0 := by
      unfold edgeSOS at heq
      linarith
    have hmid_zero :
        ∑ t : Fin (n - 1), (w ⟨t.val, by omega⟩ + ε * w ⟨t.val + 1, by omega⟩) ^ 2 = 0 := by
      unfold edgeSOS at heq
      linarith
    have hw0 : w ⟨0, by omega⟩ = 0 := sq_eq_zero_iff.mp hw0_sq
    have hstep : ∀ t : Fin (n - 1),
        w ⟨t.val, by omega⟩ + ε * w ⟨t.val + 1, by omega⟩ = 0 := by
      intro t
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
        hmid_zero t (Finset.mem_univ t)
      exact sq_eq_zero_iff.mp hsq0
    have hε_ne : ε ≠ 0 := by
      intro h
      rw [h] at hε
      norm_num at hε
    have hall : ∀ m : ℕ, ∀ hm : m < n, w ⟨m, hm⟩ = 0 := by
      intro m
      induction m with
      | zero =>
        intro _
        exact hw0
      | succ m ih =>
        intro hm
        have ht := hstep ⟨m, by omega⟩
        rw [ih (by omega), zero_add] at ht
        exact (mul_eq_zero.mp ht).resolve_left hε_ne
    exact hall i.val i.isLt

/-- Whenever `0 < |d|` and `2|d| ≤ a`, the quadratic form `q` is strictly positive definite
on `ℚ^n`. -/
theorem pathQuad_pos_of_ne_zero {n : ℕ} (hn : 1 ≤ n) {a d : ℚ}
    (hd : d ≠ 0) (hsmall : 2 * |d| ≤ a) {w : Fin n → ℚ} (hw : w ≠ 0) :
    0 < pathQuad a d w := by
  let ε : ℚ := if 0 < d then 1 else -1
  have hε : ε ^ 2 = 1 := by
    dsimp only [ε]
    split_ifs <;> norm_num
  have hd_eq : d = ε * |d| := by
    dsimp only [ε]
    split_ifs with hpos
    · rw [abs_of_pos hpos]; ring
    · have hneg : d < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd
      rw [abs_of_neg hneg]; ring
  rw [pathQuad_eq_sos hn a d |d| ε hε hd_eq w]
  have hsq : 0 ≤ ∑ i : Fin n, w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have habs : 0 < |d| := abs_pos.mpr hd
  have hpos : 0 < edgeSOS hn ε w := edgeSOS_pos_of_ne_zero hn ε hε hw
  nlinarith

/-! ## Dual Weight Vector via Finite-Dimensional Bijectivity -/

/-- The `ℚ`-linear point-incidence operator `w ↦ f_w` on `Fin n → ℚ`. -/
def incidenceLinearMap {n : ℕ} (A : Fin n → Finset (Fin n)) :
    (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun := incidenceSum A
  map_add' w₁ w₂ := by
    funext x
    unfold incidenceSum
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x ∈ A i <;> simp [hx]
  map_smul' c w := by
    funext x
    unfold incidenceSum
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x ∈ A i <;> simp [hx]

/-- In the positive-definite regime `2|d| ≤ a` (`d ≠ 0`), the linear map `w ↦ f_w` is
bijective on `ℚ^n`, so there exists a dual weight vector `w*` with `f_{w*} ≡ 1`. -/
theorem exists_dual_weights {n k l₁ l₂ : ℕ} {A : Fin n → Finset (Fin n)}
    (hn : 1 ≤ n) (hA : IsExtremalFamily n k l₁ l₂ A)
    (hd : (l₁ : ℤ) - (l₂ : ℤ) ≠ 0)
    (hsmall : 2 * |(l₁ : ℤ) - (l₂ : ℤ)| ≤ (k : ℤ) - (l₂ : ℤ)) :
    ∃ w : Fin n → ℚ, ∀ x : Fin n, incidenceSum A w x = 1 := by
  have hdQ : ((l₁ : ℚ) - (l₂ : ℚ)) ≠ 0 := by exact_mod_cast hd
  have hsmallQ : 2 * |(l₁ : ℚ) - (l₂ : ℚ)| ≤ (k : ℚ) - (l₂ : ℚ) := by
    exact_mod_cast hsmall
  have hinj : Function.Injective (incidenceLinearMap A) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    by_contra hwne
    have hzero : ∑ x : Fin n, incidenceSum A w x ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx : incidenceSum A w x = 0 := congrFun hw x
      simp [hx]
    rw [sum_incidenceSum_sq hA w] at hzero
    have hq : 0 < pathQuad ((k : ℚ) - (l₂ : ℚ)) ((l₁ : ℚ) - (l₂ : ℚ)) w :=
      pathQuad_pos_of_ne_zero hn hdQ hsmallQ hwne
    have hl₂ : (0 : ℚ) ≤ (l₂ : ℚ) * weightSum w ^ 2 := by
      exact mul_nonneg (Nat.cast_nonneg l₂) (sq_nonneg _)
    linarith
  have hsurj : Function.Surjective (incidenceLinearMap A) :=
    LinearMap.surjective_of_injective hinj
  rcases hsurj (fun _ => 1) with ⟨w, hw⟩
  exact ⟨w, fun x => congrFun hw x⟩

/-! ## Cauchy–Schwarz Bounds and Integer Trap -/

/-- Evaluating Cauchy–Schwarz on `f_1` yields the integer upper bound
`n (k^2 - n l₂) ≤ n (a + 2d) - 2d`. -/
theorem upper_bound_N {n k l₁ l₂ : ℕ} {A : Fin n → Finset (Fin n)}
    (hn : 1 ≤ n) (hA : IsExtremalFamily n k l₁ l₂ A) :
    (n : ℤ) * ((k : ℤ) ^ 2 - (n : ℤ) * (l₂ : ℤ)) ≤
      (n : ℤ) * (((k : ℤ) - (l₂ : ℤ)) + 2 * ((l₁ : ℤ) - (l₂ : ℤ))) -
        2 * ((l₁ : ℤ) - (l₂ : ℤ)) := by
  let ones : Fin n → ℤ := fun _ => 1
  have hS : weightSum ones = (n : ℤ) := by
    simp [weightSum, ones]
  have hsq : (∑ i : Fin n, ones i ^ 2) = (n : ℤ) := by
    simp [ones]
  have hadj : adjSum ones = (n : ℤ) - 1 := by
    unfold adjSum
    simp only [ones, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    omega
  have hcs :
      (∑ x : Fin n, incidenceSum A ones x) ^ 2 ≤
        (Finset.univ : Finset (Fin n)).card * ∑ x : Fin n, incidenceSum A ones x ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [Finset.card_univ, Fintype.card_fin, sum_incidenceSum hA ones,
      sum_incidenceSum_sq hA ones, pathQuad, hS, hsq, hadj] at hcs
  have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
  nlinarith

/-- Cauchy–Schwarz on the `n + 1` quantities `w_0, w_0 + w_1, …, w_{n-2} + w_{n-1}, w_{n-1}`
(whose sum is `2 S(w)`) gives `4 S(w)^2 ≤ (n + 1) · edgeSOS hn 1 w`. -/
theorem edgeSOS_pos_cs {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℚ) :
    4 * weightSum w ^ 2 ≤ ((n : ℚ) + 1) * edgeSOS hn 1 w := by
  cases n with
  | zero => omega
  | succ m =>
    let u : Fin (m + 2) → ℚ := fun j =>
      if hj0 : j.val = 0 then w ⟨0, by omega⟩
      else if hjm : j.val < m + 1 then w ⟨j.val - 1, by omega⟩ + w ⟨j.val, hjm⟩
      else w ⟨m, by omega⟩
    have hu0 : u 0 = w 0 := by
      simp [u]
    have hum : ∀ t : Fin m, u t.castSucc.succ = w t.castSucc + w t.succ := by
      intro t
      have h1 : ¬ (t.castSucc.succ : ℕ) = 0 := by simp
      have h2 : (t.castSucc.succ : ℕ) < m + 1 := by
        simp [Fin.val_castSucc, Fin.val_succ]
      simp only [u, h1, h2, ↓reduceDIte]
      have e1 : (⟨(t.castSucc.succ : ℕ) - 1, by omega⟩ : Fin (m + 1)) = t.castSucc := by
        ext; simp
      have e2 : (⟨(t.castSucc.succ : ℕ), h2⟩ : Fin (m + 1)) = t.succ := by
        ext; simp
      rw [e1, e2]
    have hulast : u (Fin.last m).succ = w (Fin.last m) := by
      simp [u]
      rfl
    have hsum : ∑ j : Fin (m + 2), u j = 2 * weightSum w := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, hu0, hulast]
      simp_rw [hum, Finset.sum_add_distrib]
      have hA := Fin.sum_univ_succ w
      have hB := Fin.sum_univ_castSucc w
      unfold weightSum
      linarith
    have hsum_sq : ∑ j : Fin (m + 2), u j ^ 2 = edgeSOS hn 1 w := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, hu0, hulast]
      simp_rw [hum]
      unfold edgeSOS
      have hmid :
          ∑ t : Fin m, (w t.castSucc + w t.succ) ^ 2 =
            ∑ t : Fin (m + 1 - 1),
              (w ⟨t.val, by omega⟩ + 1 * w ⟨t.val + 1, by omega⟩) ^ 2 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [one_mul]
        rfl
      rw [hmid]
      have h0 : w 0 = w ⟨0, by omega⟩ := rfl
      have hlast : w (Fin.last m) = w ⟨m + 1 - 1, by omega⟩ := rfl
      rw [h0, hlast]
      ring
    have hcs :
        (∑ j : Fin (m + 2), u j) ^ 2 ≤
          ((Finset.univ : Finset (Fin (m + 2))).card : ℚ) * ∑ j : Fin (m + 2), u j ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [Finset.card_univ, Fintype.card_fin, hsum, hsum_sq] at hcs
    push_cast at hcs ⊢
    linarith

/-- No extremal `k`-uniform `(l₁, l₂)`-intersecting family on `n ≥ 3` points can lie in
the positive-definite regime `2|d| ≤ a` with `d ≠ 0`. -/
theorem no_exceptional_small_ratio {n k l₁ l₂ : ℕ} {A : Fin n → Finset (Fin n)}
    (hn : 3 ≤ n) (hA : IsExtremalFamily n k l₁ l₂ A)
    (h2a : 2 * ((k : ℤ) - (l₂ : ℤ)) ≤ (n : ℤ))
    (hd : (l₁ : ℤ) - (l₂ : ℤ) ≠ 0)
    (hsmall : 2 * |(l₁ : ℤ) - (l₂ : ℤ)| ≤ (k : ℤ) - (l₂ : ℤ)) :
    False := by
  have hn1 : 1 ≤ n := by omega
  rcases exists_dual_weights hn1 hA hd hsmall with ⟨w, hw⟩
  -- Substitute `f_w ≡ 1` into the two fundamental moment identities.
  have hm1 : (n : ℚ) = (k : ℚ) * weightSum w := by
    have h := sum_incidenceSum (R := ℚ) hA w
    simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    exact h
  have hm2 : (n : ℚ) =
      pathQuad ((k : ℚ) - (l₂ : ℚ)) ((l₁ : ℚ) - (l₂ : ℚ)) w + (l₂ : ℚ) * weightSum w ^ 2 := by
    have h := sum_incidenceSum_sq (R := ℚ) hA w
    simp only [hw, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    exact h
  have hS_ne : weightSum w ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm1
    have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    linarith
  have hS_sq_pos : 0 < weightSum w ^ 2 := sq_pos_of_ne_zero hS_ne
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hS_ne
    simp [weightSum, h0]
  -- Let `a = k - l₂`, `d = l₁ - l₂`, `θ = a + 2d`, and `N = k^2 - n l₂` in `ℤ`.
  set a : ℤ := (k : ℤ) - (l₂ : ℤ)
  set d : ℤ := (l₁ : ℤ) - (l₂ : ℤ)
  set θ : ℤ := a + 2 * d
  set N : ℤ := (k : ℤ) ^ 2 - (n : ℤ) * (l₂ : ℤ)
  have hN_ub : (n : ℤ) * N ≤ (n : ℤ) * θ - 2 * d := upper_bound_N hn1 hA
  have hN_eq :
      (N : ℚ) * weightSum w ^ 2 =
        (n : ℚ) * pathQuad ((k : ℚ) - (l₂ : ℚ)) ((l₁ : ℚ) - (l₂ : ℚ)) w := by
    have hN_cast : (N : ℚ) = (k : ℚ) ^ 2 - (n : ℚ) * (l₂ : ℚ) := by
      dsimp only [N]; push_cast; ring
    rw [hN_cast]
    calc
      ((k : ℚ) ^ 2 - (n : ℚ) * (l₂ : ℚ)) * weightSum w ^ 2
          = ((k : ℚ) * weightSum w) ^ 2 - (n : ℚ) * ((l₂ : ℚ) * weightSum w ^ 2) := by ring
      _ = (n : ℚ) ^ 2 - (n : ℚ) * ((n : ℚ) -
          pathQuad ((k : ℚ) - (l₂ : ℚ)) ((l₁ : ℚ) - (l₂ : ℚ)) w) := by
          rw [← hm1, hm2]; ring
      _ = (n : ℚ) * pathQuad ((k : ℚ) - (l₂ : ℚ)) ((l₁ : ℚ) - (l₂ : ℚ)) w := by ring
  have hcs_w : weightSum w ^ 2 ≤ (n : ℚ) * ∑ i : Fin n, w i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := w)
    simpa [weightSum, Fintype.card_fin] using h
  -- Split on the sign of `d`.
  rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
  · -- Case `d < 0`: trap `θ < N < θ + 1`.
    have hsmall_neg : 2 * (-d) ≤ a := by
      rwa [abs_of_neg hd_neg] at hsmall
    have hθ_nonneg : (0 : ℚ) ≤ (θ : ℚ) := by
      have : 0 ≤ θ := by dsimp only [θ]; omega
      exact_mod_cast this
    have hsos := pathQuad_eq_sos hn1 ((k : ℚ) - (l₂ : ℚ)) ((l₁ : ℚ) - (l₂ : ℚ))
      (-(d : ℚ)) (-1) (by norm_num) (by dsimp only [d]; push_cast; ring) w
    have hsub_eq : ((k : ℚ) - (l₂ : ℚ)) - 2 * -(d : ℚ) = (θ : ℚ) := by
      dsimp only [θ, a, d]; push_cast; ring
    rw [hsub_eq] at hsos
    have hedge_pos : 0 < edgeSOS hn1 (-1) w :=
      edgeSOS_pos_of_ne_zero hn1 (-1) (by norm_num) hw_ne
    have hnd_pos : 0 < (n : ℚ) * -(d : ℚ) := by
      have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
      have hdQ : (0 : ℚ) < -(d : ℚ) := by exact_mod_cast (by omega : 0 < -d)
      exact mul_pos hnQ hdQ
    have hN_gt_Q : (θ : ℚ) * weightSum w ^ 2 < (N : ℚ) * weightSum w ^ 2 := by
      rw [hN_eq, hsos]
      have h1 : (θ : ℚ) * weightSum w ^ 2 ≤ (θ : ℚ) * ((n : ℚ) * ∑ i : Fin n, w i ^ 2) :=
        mul_le_mul_of_nonneg_left hcs_w hθ_nonneg
      have h2 : 0 < (n : ℚ) * -(d : ℚ) * edgeSOS hn1 (-1) w := mul_pos hnd_pos hedge_pos
      linarith
    have hθ_lt_NQ : (θ : ℚ) < (N : ℚ) := lt_of_mul_lt_mul_right hN_gt_Q (le_of_lt hS_sq_pos)
    have hθ_lt_N : θ < N := by exact_mod_cast hθ_lt_NQ
    have hθ1 : θ + 1 ≤ N := by omega
    have hmul := mul_le_mul_of_nonneg_left hθ1 (by omega : 0 ≤ (n : ℤ))
    rw [mul_add, mul_one] at hmul
    omega
  · -- Case `d > 0`: trap `θ - 1 < N < θ`.
    have hsmall_pos : 2 * d ≤ a := by
      rwa [abs_of_pos hd_pos] at hsmall
    have ha2d_nonneg : (0 : ℚ) ≤ (a : ℚ) - 2 * (d : ℚ) := by
      have : 0 ≤ a - 2 * d := by omega
      exact_mod_cast this
    have hsos := pathQuad_eq_sos hn1 ((k : ℚ) - (l₂ : ℚ)) ((l₁ : ℚ) - (l₂ : ℚ))
      (d : ℚ) 1 (by norm_num) (by dsimp only [d]; push_cast; ring) w
    have ha_cast : (k : ℚ) - (l₂ : ℚ) = (a : ℚ) := by dsimp only [a]; push_cast; ring
    rw [ha_cast] at hsos
    have hcs_edge : 4 * weightSum w ^ 2 ≤ ((n : ℚ) + 1) * edgeSOS hn1 1 w :=
      edgeSOS_pos_cs hn1 w
    have hn_posQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    have hd_posQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd_pos
    have hN_lb_Q :
        (((n : ℚ) + 1) * (θ : ℚ) - 4 * (d : ℚ)) * weightSum w ^ 2 ≤
          ((n : ℚ) + 1) * (N : ℚ) * weightSum w ^ 2 := by
      have hmul :
          ((n : ℚ) + 1) * (N : ℚ) * weightSum w ^ 2 =
            ((n : ℚ) + 1) * ((n : ℚ) * pathQuad ((k : ℚ) - (l₂ : ℚ)) ((l₁ : ℚ) - (l₂ : ℚ)) w) := by
        rw [← hN_eq]; ring
      rw [hmul, ha_cast, hsos]
      have h1 :
          ((a : ℚ) - 2 * (d : ℚ)) * ((n : ℚ) + 1) * weightSum w ^ 2 ≤
            ((a : ℚ) - 2 * (d : ℚ)) * ((n : ℚ) + 1) * ((n : ℚ) * ∑ i : Fin n, w i ^ 2) :=
        mul_le_mul_of_nonneg_left hcs_w (mul_nonneg ha2d_nonneg (by positivity))
      have h2 :
          (d : ℚ) * (n : ℚ) * (4 * weightSum w ^ 2) ≤
            (d : ℚ) * (n : ℚ) * (((n : ℚ) + 1) * edgeSOS hn1 1 w) :=
        mul_le_mul_of_nonneg_left hcs_edge (mul_nonneg hd_posQ.le hn_posQ.le)
      have hθ_cast : (θ : ℚ) = (a : ℚ) + 2 * (d : ℚ) := by
        dsimp only [θ]; push_cast; ring
      rw [hθ_cast]
      linarith
    have hN_lb_Q' : ((n : ℚ) + 1) * (θ : ℚ) - 4 * (d : ℚ) ≤ ((n : ℚ) + 1) * (N : ℚ) :=
      le_of_mul_le_mul_right hN_lb_Q hS_sq_pos
    have hN_lb : ((n : ℤ) + 1) * θ - 4 * d ≤ ((n : ℤ) + 1) * N := by
      exact_mod_cast hN_lb_Q'
    have hN_lt_θ : N < θ := by
      by_contra! h
      have hmul := mul_le_mul_of_nonneg_left h (by omega : 0 ≤ (n : ℤ))
      omega
    have hN_le : N ≤ θ - 1 := by omega
    have hmul := mul_le_mul_of_nonneg_left hN_le (by omega : 0 ≤ (n : ℤ) + 1)
    rw [mul_sub ((n : ℤ) + 1) θ 1, mul_one] at hmul
    omega

end MarmorQ51
