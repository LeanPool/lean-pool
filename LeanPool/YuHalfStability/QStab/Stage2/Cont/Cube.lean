/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Defs

/-!
# Section 10: Fourier identities on the discrete cube, Dirichlet energy, and equality
characterization

Contracts for the cube-level identities used in `(M)` Section 10
(`refs/M/qstability_below_one_v6.txt`,
l. 3291–3297, 3607–3621, 3790–3797):
* `(10.2)` (l. 3295–3297): `E[∂_i u ∂_i v] = ∑_{S ∋ i} û(S) v̂(S)` and
  `E[u N v] = ∑_i E[∂_i u ∂_i v] = ∑_S |S| û(S) v̂(S)`.
* Fourier expressions for `Var g` and `H_0(g) = Var g - w_1(g)` (`Var_eq_sum_fc_sq`,
`H0_eq_sum_fc_sq`,
  `H0_nonneg`), and the lower bound `Var g + H_0(g) ≤ ∑_i E[(∂_i g)^2]` (`(M)` Lemma 10.11, l.
  3607).
* Properties of `maxL1 g = max_i ĝ({i})^2` (`fc_singleton_sq_le_maxL1`,
`exists_fc_singleton_sq_eq_maxL1`,
  `maxL1_le_W1`).
* The equality-case characterization of `(M)` Proposition 10.10 (l. 3790–3797): if `f` is balanced
  Boolean, `0 < ρ < 1`, and `|T_ρ f(x)| = ρ` for all `x`, then `f` is a dictator
  (`isDictator_of_abs_T_eq`).
-/

@[expose] public section

namespace QStab.Cont

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Coordinate differences and the number operator (`(M)` (10.2), l. 3291–3297) -/

private def maskAt (i : ι) : ι → Bool := fun j => decide (j = i)

private noncomputable def partialD (i : ι) (u : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (u x - u (reflectMask (maskAt i) x)) / 2

omit [Fintype ι] in
private lemma secD_eq_sgn_mul_partialD (i : ι) (u : (ι → Bool) → ℝ) (x : ι → Bool) :
    secD i u x = sgn (x i) * partialD i u x := by
  unfold secD partialD
  cases hx : x i
  · have h1 : Function.update x i true = reflectMask (maskAt i) x := by
      funext j; by_cases hj : j = i <;> simp [Function.update, reflectMask, maskAt, hj, hx]
    have h2 : Function.update x i false = x := by
      funext j; by_cases hj : j = i <;> simp [Function.update, hj, hx]
    rw [h1, h2]
    simp [sgn]
    ring
  · have h1 : Function.update x i true = x := by
      funext j; by_cases hj : j = i <;> simp [Function.update, hj, hx]
    have h2 : Function.update x i false = reflectMask (maskAt i) x := by
      funext j; by_cases hj : j = i <;> simp [Function.update, reflectMask, maskAt, hj, hx]
    rw [h1, h2]
    simp [sgn]

omit [Fintype ι] in
private lemma secD_mul_secD (i : ι) (u v : (ι → Bool) → ℝ) (x : ι → Bool) :
    secD i u x * secD i v x = partialD i u x * partialD i v x := by
  rw [secD_eq_sgn_mul_partialD, secD_eq_sgn_mul_partialD]
  have hs : sgn (x i) * sgn (x i) = 1 := by cases x i <;> simp [sgn]
  calc (sgn (x i) * partialD i u x) * (sgn (x i) * partialD i v x)
      = (sgn (x i) * sgn (x i)) * (partialD i u x * partialD i v x) := by ring
    _ = partialD i u x * partialD i v x := by rw [hs, one_mul]

omit [Fintype ι] in
private lemma chi_reflectMask_maskAt (i : ι) (S : Finset ι) (x : ι → Bool) :
    chi S (reflectMask (maskAt i) x) = (if i ∈ S then -1 else 1) * chi S x := by
  have hfactor : ∀ j : ι,
      sgn (reflectMask (maskAt i) x j) = (if j = i then -1 else 1) * sgn (x j) := by
    intro j
    unfold reflectMask maskAt
    by_cases hj : j = i <;> cases x j <;> simp [hj, sgn]
  unfold chi
  simp only [hfactor, Finset.prod_mul_distrib]
  congr 1
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, ← Finset.mul_prod_erase S _ hi, ite_eq_left rfl]
    have h1 : ∏ j ∈ S.erase i, (if j = i then (-1 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [h1, mul_one]
  · rw [ite_eq_right hi]
    exact Finset.prod_eq_one fun j hj => ite_eq_right (ne_of_mem_of_not_mem hj hi)

private lemma fc_partialD (i : ι) (u : (ι → Bool) → ℝ) (S : Finset ι) :
    fc (partialD i u) S = if i ∈ S then fc u S else 0 := by
  have hrefl : E (fun x => u (reflectMask (maskAt i) x) * chi S x) =
      (if i ∈ S then -1 else 1) * fc u S := by
    rw [← E_comp_reflectMask (maskAt i) (fun x => u (reflectMask (maskAt i) x) * chi S x)]
    simp only [reflectMask_reflectMask, chi_reflectMask_maskAt]
    have heq : (fun x => u x * ((if i ∈ S then -1 else 1) * chi S x)) =
        fun x => (if i ∈ S then -1 else 1) * (u x * chi S x) := by
      funext x; ring
    rw [heq, E_smul]
    rfl
  unfold fc partialD
  have hlin : (fun x => (u x - u (reflectMask (maskAt i) x)) / 2 * chi S x) =
      fun x => (1 / 2 : ℝ) * (u x * chi S x) +
        (-1 / 2 : ℝ) * (u (reflectMask (maskAt i) x) * chi S x) := by
    funext x; ring
  rw [hlin, E_add, E_smul, E_smul, hrefl]
  change (1 / 2 : ℝ) * fc u S + (-1 / 2 : ℝ) * ((if i ∈ S then -1 else 1) * fc u S) =
    if i ∈ S then fc u S else 0
  split_ifs <;> ring

/-- `E[∂_i u ∂_i v] = ∑_{S ∋ i} û(S) v̂(S)` (`(M)` l. 3293–3296). -/
theorem E_secD_mul (i : ι) (u v : (ι → Bool) → ℝ) :
    E (fun x => secD i u x * secD i v x) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S), fc u S * fc v S := by
  simp only [secD_mul_secD, plancherel, fc_partialD, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> ring

/-- `E[(∂_i g)^2] = ∑_{S ∋ i} ĝ(S)^2` (`(M)` l. 3613). -/
theorem E_secD_sq (i : ι) (g : (ι → Bool) → ℝ) :
    E (fun x => secD i g x ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S), fc g S ^ 2 := by
  have h := E_secD_mul i g g
  simp only [← sq] at h ⊢
  exact h

/-- `ĝ({i})^2 ≤ E[(∂_i g)^2]` (`(M)` Lemma 10.11 proof, l. 3613). -/
theorem fc_singleton_sq_le_E_secD_sq (i : ι) (g : (ι → Bool) → ℝ) :
    fc g {i} ^ 2 ≤ E (fun x => secD i g x ^ 2) := by
  rw [E_secD_sq]
  have hmem : ({i} : Finset ι) ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S) := by
    simp
  exact Finset.single_le_sum (fun S _ => sq_nonneg (fc g S)) hmem

/-- `∑_i E[∂_i u ∂_i v] = ∑_S |S| û(S) v̂(S)` (`(M)` (10.2), l. 3296). -/
theorem sum_E_secD_mul (u v : (ι → Bool) → ℝ) :
    ∑ i : ι, E (fun x => secD i u x * secD i v x) =
      ∑ S : Finset ι, (S.card : ℝ) * fc u S * fc v S := by
  simp only [E_secD_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h : (∑ i : ι, if i ∈ S then fc u S * fc v S else 0) =
      (∑ i : ι, if i ∈ S then (1 : ℝ) else 0) * (fc u S * fc v S) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [h, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  ring

/-- Integration by parts on the cube: `E[u N v] = ∑_i E[∂_i u ∂_i v]` (`(M)` (10.2), l. 3296). -/
theorem E_mul_numOp (u v : (ι → Bool) → ℝ) :
    E (fun x => u x * numOp v x) = ∑ i : ι, E (fun x => secD i u x * secD i v x) := by
  rw [sum_E_secD_mul]
  have h : (fun x => u x * numOp v x) =
      fun x => ∑ S : Finset ι, ((S.card : ℝ) * fc v S) * (u x * chi S x) := by
    funext x
    unfold numOp
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [h, E_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [E_smul]
  change (S.card : ℝ) * fc v S * fc u S = (S.card : ℝ) * fc u S * fc v S
  ring

/-- `E(u) = E[φ(u) N u]` (`(M)` Lemma 10.6 proof, l. 3437). -/
theorem energy_eq_E_phi_numOp (u : (ι → Bool) → ℝ) :
    energy u = E (fun x => phi (u x) * numOp u x) := by
  rw [E_mul_numOp, energy]
  exact Finset.sum_congr rfl fun i _ => by congr 1; funext x; ring

/-! ## Variance, `H_0`, and `maxL1` (`(M)` Section 10.5, l. 3584–3621) -/

/-- Parseval identity for the variance: `Var g = ∑_{S ≠ ∅} ĝ(S)^2`. -/
theorem Var_eq_sum_fc_sq (g : (ι → Bool) → ℝ) :
    Var g = ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S ≠ ∅), fc g S ^ 2 := by
  unfold Var
  have h1 : E (fun x => g x ^ 2) = ∑ S : Finset ι, fc g S ^ 2 := by
    simpa only [sq] using plancherel g g
  rw [h1, ← fc_empty g, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι)),
    add_sub_cancel_left]
  congr 1
  ext S
  simp [and_comm]

private lemma W1_eq_sum_card_one (g : (ι → Bool) → ℝ) :
    W1 g = ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card = 1), fc g S ^ 2 := by
  unfold W1
  refine Finset.sum_bij (fun i _ => ({i} : Finset ι)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    simp
  · intro i _ j _ h
    exact Finset.singleton_injective h
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one] at hS
    obtain ⟨i, rfl⟩ := hS
    exact ⟨i, Finset.mem_univ i, rfl⟩

/-- `H_0(g) = Var g - w_1(g) = ∑_{|S| ≥ 2} ĝ(S)^2` (`(M)` l. 3586). -/
theorem H0_eq_sum_fc_sq (g : (ι → Bool) → ℝ) :
    H0 g = ∑ S ∈ Finset.univ.filter (fun S : Finset ι => 2 ≤ S.card), fc g S ^ 2 := by
  unfold H0
  rw [Var_eq_sum_fc_sq, W1_eq_sum_card_one]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h0 : S = ∅
  · subst h0; simp
  · have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    by_cases h1 : S.card = 1
    · simp [h0, h1]
    · have h2 : 2 ≤ S.card := by omega
      simp [h0, h1, h2]

/-- `H_0(g) ≥ 0`. -/
theorem H0_nonneg (g : (ι → Bool) → ℝ) : 0 ≤ H0 g := by
  rw [H0_eq_sum_fc_sq]
  exact Finset.sum_nonneg fun S _ => sq_nonneg (fc g S)

/-- `Var g + H_0(g) ≤ ∑_i E[(∂_i g)^2]` (`(M)` Lemma 10.11 proof, l. 3607:
`∑_i E[(∂_i g)^2] = ∑_S |S| ĝ(S)^2 ≥ w_1 + 2 H_0 = Var g + H_0`). -/
theorem Var_add_H0_le_sum_E_secD_sq (g : (ι → Bool) → ℝ) :
    Var g + H0 g ≤ ∑ i : ι, E (fun x => secD i g x ^ 2) := by
  have hrhs : (∑ i : ι, E (fun x => secD i g x ^ 2)) =
      ∑ S : Finset ι, (S.card : ℝ) * fc g S ^ 2 := by
    simpa only [sq, mul_assoc] using sum_E_secD_mul g g
  rw [hrhs, Var_eq_sum_fc_sq, H0_eq_sum_fc_sq]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  have hsq : 0 ≤ fc g S ^ 2 := sq_nonneg (fc g S)
  by_cases h0 : S = ∅
  · subst h0; simp
  · have hpos : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    by_cases h2 : 2 ≤ S.card
    · have hc : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h2
      simp only [ite_eq_left h0, ite_eq_left h2]
      nlinarith
    · have hc : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hpos
      simp only [ite_eq_left h0, ite_eq_right h2, add_zero]
      nlinarith

/-- For every `i`, `ĝ({i})^2 ≤ maxL1 g`. -/
theorem fc_singleton_sq_le_maxL1 (g : (ι → Bool) → ℝ) (i : ι) :
    fc g {i} ^ 2 ≤ maxL1 g := by
  unfold maxL1
  exact (Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)

/-- When `ι` is nonempty, `maxL1 g` is attained at some coordinate `i_*`
(`(M)` Lemma 10.11 proof, l. 3609). -/
theorem exists_fc_singleton_sq_eq_maxL1 [Nonempty ι] (g : (ι → Bool) → ℝ) :
    ∃ i : ι, maxL1 g = fc g {i} ^ 2 := by
  obtain ⟨i0, _, hi0⟩ :=
    Finset.exists_max_image Finset.univ (fun i : ι => fc g {i} ^ 2) Finset.univ_nonempty
  refine ⟨i0, le_antisymm ?_ (fc_singleton_sq_le_maxL1 g i0)⟩
  unfold maxL1
  exact (Finset.fold_max_le _).mpr ⟨sq_nonneg _, fun j hj => hi0 j hj⟩

/-- `maxL1 g ≤ w_1(g)`. -/
theorem maxL1_le_W1 (g : (ι → Bool) → ℝ) : maxL1 g ≤ W1 g := by
  unfold maxL1 W1
  exact (Finset.fold_max_le _).mpr
    ⟨Finset.sum_nonneg fun i _ => sq_nonneg _,
      fun i hi => Finset.single_le_sum (f := fun j : ι => fc g {j} ^ 2) (fun j _ => sq_nonneg _) hi⟩

/-- On a cube supporting a balanced Boolean function, the coordinate set `ι` is nonempty. -/
theorem nonempty_of_isBoolean_balanced {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) :
    Nonempty ι := by
  by_contra hne
  have : IsEmpty ι := not_nonempty_iff.mp hne
  have hE : E f = f default := by
    simp only [E, Fintype.card_eq_zero, pow_zero, div_one, Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim _ _)
  rcases hB default with h1 | h1 <;> rw [hE, h1] at hbal <;> norm_num at hbal

/-! ## Equality-case characterization (`(M)` Proposition 10.10, l. 3790–3797) -/

/-- `(M)` Lemma 10.6 bullet 1 (l. 3422): for balanced Boolean `f` and `ρ ∈ (0, 1)`,
`|T_ρ f(x)| < 1` for all `x`.

Proof plan: since `E f = 0` and `f` takes values in `{±1}`, `f` takes both values `1` and `-1`.
For `ρ ∈ (0, 1)`, every kernel weight `∏_i kfac ρ (x i) (y i)` is strictly positive and their sum is
`1`,
so the convex combination `T_ρ f(x)` lies strictly between `-1` and `1`. -/
theorem abs_T_lt_one {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (x : ι → Bool) :
    |T ρ f x| < 1 := by
  have hk_pos : ∀ a b : Bool, 0 < kfac ρ a b := by
    intro a b
    unfold kfac
    split_ifs <;> linarith [hρ.1, hρ.2]
  have hK_pos : ∀ y : ι → Bool, 0 < ∏ i, kfac ρ (x i) (y i) :=
    fun y => Finset.prod_pos fun i _ => hk_pos _ _
  have hex_neg : ∃ y, f y = -1 := by
    by_contra! h
    have hf1 : f = fun _ => (1 : ℝ) := by
      funext y
      rcases hB y with h1 | h1
      · exact h1
      · exact absurd h1 (h y)
    rw [hf1, E_const] at hbal
    norm_num at hbal
  have hex_pos : ∃ y, f y = 1 := by
    by_contra! h
    have hfm1 : f = fun _ => (-1 : ℝ) := by
      funext y
      rcases hB y with h1 | h1
      · exact absurd h1 (h y)
      · exact h1
    rw [hfm1, E_const] at hbal
    norm_num at hbal
  obtain ⟨y_neg, hy_neg⟩ := hex_neg
  obtain ⟨y_pos, hy_pos⟩ := hex_pos
  have hle1 : ∀ y : ι → Bool,
      (∏ i, kfac ρ (x i) (y i)) * f y ≤ ∏ i, kfac ρ (x i) (y i) := by
    intro y
    have hfy : f y ≤ 1 := by rcases hB y with h1 | h1 <;> linarith
    nlinarith [hK_pos y]
  have hge1 : ∀ y : ι → Bool,
      -(∏ i, kfac ρ (x i) (y i)) ≤ (∏ i, kfac ρ (x i) (y i)) * f y := by
    intro y
    have hfy : -1 ≤ f y := by rcases hB y with h1 | h1 <;> linarith
    nlinarith [hK_pos y]
  have hhi : T ρ f x < 1 := by
    unfold T
    rw [← kernel_sum_one ρ x]
    refine Finset.sum_lt_sum (fun y _ => hle1 y) ⟨y_neg, Finset.mem_univ _, ?_⟩
    rw [hy_neg]
    linarith [hK_pos y_neg]
  have hlo : -1 < T ρ f x := by
    unfold T
    rw [← kernel_sum_one ρ x, ← Finset.sum_neg_distrib]
    refine Finset.sum_lt_sum (fun y _ => hge1 y) ⟨y_pos, Finset.mem_univ _, ?_⟩
    rw [hy_pos]
    linarith [hK_pos y_pos]
  exact abs_lt.mpr ⟨hlo, hhi⟩

/-- `(M)` Proposition 10.10 equality case (l. 3790–3797): if `f` is balanced and Boolean,
`0 < ρ < 1`, and `|T_ρ f(x)| = ρ` for every `x`, then `f` is a dictator `±x_j`.

Proof plan: by Parseval, `∑_{k ≥ 1} W_k(f) = 1` (since `f̂(∅) = E f = 0`) and
`∑_{k ≥ 1} ρ^{2k} W_k(f) = E[(T_ρ f)^2] = ρ^2`, hence `∑_{k ≥ 2} (ρ^2 - ρ^{2k}) W_k(f) = 0`.
Since `0 < ρ < 1`, `W_k(f) = 0` for all `k ≥ 2`, so `f = ∑_i c_i x_i` with `∑_i c_i^2 = 1`.
Then `secD i f x = c_i` is constant and takes values in `{-1, 0, 1}`, so `c_{i_*} = ±1`
for some `i_*` and `f = ±x_{i_*}` by `eq_sgn_of_fc_singleton_eq_one`. -/
theorem isDictator_of_abs_T_eq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hd : ∀ x, |T ρ f x| = ρ) :
    IsDictator f := by
  have hsq_pt : ∀ x, T ρ f x ^ 2 = ρ ^ 2 := fun x => by
    rw [← sq_abs (T ρ f x), hd x]
  have hET2 : E (fun x => T ρ f x ^ 2) = ρ ^ 2 := by
    simp only [hsq_pt, E_const]
  have hET2_fc : E (fun x => T ρ f x ^ 2) = ∑ S : Finset ι, (ρ ^ 2) ^ S.card * fc f S ^ 2 := by
    have h1 := plancherel (T ρ f) (T ρ f)
    simp only [← sq] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [fc_T, mul_pow, pow_right_comm]
  have hfc0 : fc f ∅ = 0 := by rw [fc_empty, hbal]
  have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ.1
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith [hρ.1, hρ.2]
  have hterm_nn : ∀ S ∈ (Finset.univ : Finset (Finset ι)),
      0 ≤ (ρ ^ 2 - (ρ ^ 2) ^ S.card) * fc f S ^ 2 := by
    intro S _
    by_cases h0 : S = ∅
    · subst h0; simp [hfc0]
    · have h1 : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      have hpow : (ρ ^ 2) ^ S.card ≤ (ρ ^ 2) ^ 1 :=
        pow_le_pow_of_le_one hρ2_pos.le hρ2_lt.le h1
      rw [pow_one] at hpow
      exact mul_nonneg (sub_nonneg.mpr hpow) (sq_nonneg _)
  have hsum_zero : ∑ S : Finset ι, (ρ ^ 2 - (ρ ^ 2) ^ S.card) * fc f S ^ 2 = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_fc_sq_of_isBoolean hB, mul_one, ← hET2_fc, hET2, sub_self]
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero
  have hfc_ne1 : ∀ S : Finset ι, S.card ≠ 1 → fc f S = 0 := by
    intro S hS
    by_cases h0 : S = ∅
    · subst h0; exact hfc0
    · have h1 : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      have h2 : 2 ≤ S.card := by omega
      have hpow : (ρ ^ 2) ^ S.card < (ρ ^ 2) ^ 1 :=
        pow_lt_pow_right_of_lt_one₀ hρ2_pos hρ2_lt (by omega)
      rw [pow_one] at hpow
      have htz := hterm_zero S (Finset.mem_univ S)
      have hsq0 : fc f S ^ 2 = 0 := by
        rcases mul_eq_zero.mp htz with hsub | hsq
        · linarith
        · exact hsq
      exact sq_eq_zero_iff.mp hsq0
  have hsecD_const : ∀ (i : ι) (x : ι → Bool), secD i f x = fc f {i} := by
    intro i x
    rw [secD_eq_sgn_mul_partialD, fourier_expansion (partialD i f) x]
    have hsum_single : (∑ S : Finset ι, fc (partialD i f) S * chi S x) =
        fc (partialD i f) {i} * chi {i} x := by
      refine Finset.sum_eq_single ({i} : Finset ι) (fun S _ hSne => ?_)
        (fun h => absurd (Finset.mem_univ _) h)
      rw [fc_partialD]
      split_ifs with hi
      · have hcard : S.card ≠ 1 := by
          intro hc1
          obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hc1
          simp only [Finset.mem_singleton] at hi
          subst hi
          exact hSne rfl
        rw [hfc_ne1 S hcard, zero_mul]
      · exact zero_mul _
    rw [hsum_single, fc_partialD, ite_eq_left (Finset.mem_singleton_self i), chi_singleton]
    have hs : sgn (x i) * sgn (x i) = 1 := by cases x i <;> simp [sgn]
    calc sgn (x i) * (fc f {i} * sgn (x i)) = fc f {i} * (sgn (x i) * sgn (x i)) := by ring
      _ = fc f {i} := by rw [hs, mul_one]
  have hex_S : ∃ S : Finset ι, fc f S ≠ 0 := by
    by_contra! hall
    have h1 := sum_fc_sq_of_isBoolean hB
    simp [hall] at h1
  obtain ⟨S, hS_nz⟩ := hex_S
  have hScard1 : S.card = 1 := by
    by_contra hc
    exact hS_nz (hfc_ne1 S hc)
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hScard1
  have hsec_val : fc f {i} = 1 ∨ fc f {i} = -1 := by
    have h := (hsecD_const i (fun _ => true)).symm
    unfold secD at h
    rcases hB (Function.update (fun _ => true) i true) with h1 | h1 <;>
      rcases hB (Function.update (fun _ => true) i false) with h2 | h2
    · exfalso; apply hS_nz; rw [h, h1, h2]; ring
    · left; rw [h, h1, h2]; ring
    · right; rw [h, h1, h2]; ring
    · exfalso; apply hS_nz; rw [h, h1, h2]; ring
  rcases hsec_val with h1 | hm1
  · exact ⟨i, Or.inl (eq_sgn_of_fc_singleton_eq_one hB h1)⟩
  · refine ⟨i, Or.inr ?_⟩
    have hB_neg : IsBoolean (fun x => -f x) := by
      intro x
      rcases hB x with hx | hx <;> [right; left] <;> linarith
    have hfc_neg : fc (fun x => -f x) {i} = 1 := by
      unfold fc
      have heq : (fun x => -f x * chi {i} x) = fun x => (-1 : ℝ) * (f x * chi {i} x) := by
        funext x; ring
      rw [heq, E_smul]
      change (-1 : ℝ) * fc f {i} = 1
      linarith
    have h := eq_sgn_of_fc_singleton_eq_one hB_neg hfc_neg
    intro x
    linarith [h x]

end QStab.Cont
