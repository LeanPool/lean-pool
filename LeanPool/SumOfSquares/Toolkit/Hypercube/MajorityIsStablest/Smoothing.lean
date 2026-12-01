/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Tensorization
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Influence

/-!
# Smoothed truth tables

The box `[0, 1]^α` is the system `{x_v ≥ 0, 1 - x_v ≥ 0}` (`SoS.boxSystem`). Proofs from it
can be renamed (`SoS.MIS.derives_rename_boxSystem`), and for a truth table `Var[f] ≤ 1/4`, in
degree `2`, with at most two hypotheses in each term of the proof, and size `5`
(`SoS.MIS.derives_quarter_sub_var`):
`1/4 - Var[f] = (E f - 1/2)² + E[f (1 - f)]`.

For the truth table
`f(x) = X x` of a function on the cube `ι → Bool` with values in `[0, 1]`, the smoothed function
`F = T_r (a + L f)` has the Fourier coefficients `F̂(∅) = a + L f̂(∅)` and
`F̂(S) = L r^{|S|} f̂(S)` for `S ≠ ∅` (`SoS.MIS.smoothCoeff`). For `0 ≤ r ≤ 1` and `L > 0`:

* `F = a + L T_r f` (`SoS.MIS.condExp_smoothCoeff_univ`);
* its conditional expectations `F_D(x) = a + L ∑_y K_D(x, y) f(y)`, with the kernel
  `K_D(x, y) = 2⁻ⁿ ∏_{j ∈ D} (1 + r (-1)^{x_j} (-1)^{y_j}) ≥ 0` of total mass `1`, lie in
  `[a, a + L]`, proved from the box in degree `1`, with at most one hypothesis in each term of the
  proof,
  and size their `‖·‖₁` (`SoS.MIS.derives_condExp_smoothCoeff_sub`,
  `SoS.MIS.derives_sub_condExp_smoothCoeff`);
* its martingale differences satisfy `|δᵢ| ≤ L r/2`, in degree `1` with size `2 L r`
  (`SoS.MIS.derives_martDiff_smoothCoeff`), as
  `δᵢ(x) = L r ∑_{y : y_{eᵢ} = 0} K(x, y) (f(y) - f(y^{eᵢ}))` with `K ≥ 0` of mass `1/2`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

/-- The box `[0, 1]^α`: the system `{x_v ≥ 0, 1 - x_v ≥ 0}`. -/
noncomputable def boxSystem (α : Type*) : System α :=
  System.ineqs (Set.range (X : α → MvPolynomial α ℝ) ∪ Set.range fun v ↦ 1 - X v)

namespace MIS

/-! ### The box -/

section Box

variable {α β : Type*}

theorem X_mem_boxSystem (v : α) : (X v : MvPolynomial α ℝ) ∈ (boxSystem α).ineq :=
  Or.inl ⟨v, rfl⟩

theorem one_sub_X_mem_boxSystem (v : α) : (1 - X v : MvPolynomial α ℝ) ∈ (boxSystem α).ineq :=
  Or.inr ⟨v, rfl⟩

theorem derives_X (v : α) : Derives (boxSystem α) 1 1 1 (X v) :=
  (Derives.of_mem (X_mem_boxSystem v) (totalDegree_X v).le).mono_size (coeffNorm1_X v).le

theorem derives_one_sub_X (v : α) : Derives (boxSystem α) 1 1 2 (1 - X v) :=
  (Derives.of_mem (one_sub_X_mem_boxSystem v)
    ((totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X v).le))).mono_size
    (coeffNorm1_one_sub_X_le v)

/-- `f(u) (1 - f(v)) ≥ 0` on the box. -/
theorem derives_X_mul_one_sub_X (u v : α) : Derives (boxSystem α) 2 2 2 (X u * (1 - X v)) :=
  ((derives_X u).mul (derives_one_sub_X v)).mono_size (by norm_num)

theorem boxSystem_map_subset (e : α → β) :
    (boxSystem α).map (fun v ↦ X (e v)) ⊆ boxSystem β := by
  rw [boxSystem, boxSystem, System.map_ineqs, System.ineqs_subset_iff, System.ineq_ineqs]
  rintro _ ⟨p, ⟨v, rfl⟩ | ⟨v, rfl⟩, rfl⟩
  · exact Or.inl ⟨e v, by simp⟩
  · exact Or.inr ⟨e v, by simp⟩

/-- A proof from the box, with the variables renamed. -/
theorem derives_rename_boxSystem {k q : ℕ} {Z : ℝ} {p : MvPolynomial α ℝ}
    (h : Derives (boxSystem α) k q Z p) (e : α → β) :
    Derives (boxSystem β) k q Z (rename e p) := by
  have h' := h.subst (fun v ↦ (X (e v) : MvPolynomial β ℝ)) (e := 1)
    (fun _ ↦ (totalDegree_X _).le) (L := 1) le_rfl (fun _ ↦ (coeffNorm1_X _).le)
  rw [mul_one, one_pow, one_mul, ← Function.comp_def, ← rename_eq_aeval] at h'
  exact h'.of_subset (boxSystem_map_subset e)

/-- A proof from the box of degree `deg p` and size `‖p‖₁`, with the variables renamed
injectively. -/
theorem derives_rename_boxSystem_self {q : ℕ} {p : MvPolynomial α ℝ}
    (h : Derives (boxSystem α) p.totalDegree q (coeffNorm1 p) p) {e : α → β}
    (he : Function.Injective e) :
    Derives (boxSystem β) (rename e p).totalDegree q (coeffNorm1 (rename e p)) (rename e p) := by
  rw [totalDegree_rename_of_injective he, coeffNorm1_rename_of_injective he]
  exact derives_rename_boxSystem h e

end Box

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Var[f] ≤ 1/4` on the box: `1/4 - Var[f] = (E[f] - 1/2)² + E[f (1 - f)]`, in degree `2` and
size `5`. -/
theorem derives_quarter_sub_var :
    Derives (boxSystem (ι → Bool)) 2 2 5 (C (1 / 4) - Cube.var) := by
  set N : ℝ := 2 ^ Fintype.card ι
  have hsum := (Derives.sum univ fun (x : ι → Bool) _ ↦ derives_X_mul_one_sub_X x x).C_mul
    (c := N⁻¹) (by positivity)
  have hsq := Derives.of_isSumSq (boxSystem (ι → Bool)) (k := 2) (q := 2)
    (IsSumSq.sq (Cube.coeff ∅ - C (1 / 2)))
    ((totalDegree_pow_le_of_le 2 ((totalDegree_sub_le_of_le (Cube.totalDegree_coeff_le ∅)
      (by simp : (C (1 / 2) : MvPolynomial (ι → Bool) ℝ).totalDegree ≤ 1)).trans_eq
        (max_self 1))).trans_eq (mul_one 2))
    (coeffNorm1_pow_le_of_le (coeffNorm1_sub_le_of_le (Cube.coeffNorm1_coeff_le ∅)
      (by simp : coeffNorm1 (C (1 / 2) : MvPolynomial (ι → Bool) ℝ) ≤ 1 / 2)) 2)
  refine ((hsq.add hsum).mono_size ?_).congr ?_
  · have hcard : ((univ : Finset (ι → Bool)).card : ℝ) = N := by simp [N, Fintype.card_bool]
    rw [sum_const, nsmul_eq_mul, hcard, ← mul_assoc, inv_mul_cancel₀ (by positivity)]
    norm_num
  · have hc : Cube.coeff ∅ = C N⁻¹ * ∑ x : ι → Bool, (X x : MvPolynomial (ι → Bool) ℝ) := by
      simp [Cube.coeff, Cube.chi_empty, N]
    have hs : ∑ x : ι → Bool, (X x * (1 - X x) : MvPolynomial (ι → Bool) ℝ) =
        ∑ x : ι → Bool, X x - ∑ x : ι → Bool, X x ^ 2 := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun x _ ↦ by ring
    have h₄ : (C (1 / 2) : MvPolynomial (ι → Bool) ℝ) ^ 2 = C (1 / 4) := by
      rw [← map_pow]
      norm_num
    rw [Cube.var]
    linear_combination C N⁻¹ * hs - hc - Cube.coeff ∅ * C_half_mul_two + h₄

/-- The Fourier coefficients of the smoothed truth table `T_r (a + L f)`. -/
noncomputable def smoothCoeff (a L r : ℝ) (S : Finset ι) : MvPolynomial (ι → Bool) ℝ :=
  if S = ∅ then C a + C L * Cube.coeff ∅ else C (L * r ^ S.card) * Cube.coeff S

variable {a L r : ℝ}

section

/-- `1 ± (f(u) - f(v)) ≥ 0` on the box. -/
private theorem derives_one_add_sgn_mul {α : Type*} (b : Bool) (u v : α) :
    Derives (boxSystem α) 1 1 3 (1 + C (Cube.sgn b) * (X u - X v)) := by
  cases b
  · refine ((derives_X u).add (derives_one_sub_X v)).mono_size (by norm_num) |>.congr ?_
    simp only [Cube.sgn, Bool.false_eq_true, ite_false, C_1]
    ring
  · refine ((derives_one_sub_X u).add (derives_X v)).mono_size (by norm_num) |>.congr ?_
    simp only [Cube.sgn, ite_true, C_neg, C_1]
    ring

/-! ### Linear forms -/

variable {σ : Type*} [Fintype σ]

private theorem coeff_zero_linear (c₀ : ℝ) (c : σ → ℝ) :
    (C c₀ + ∑ v, C (c v) * X v : MvPolynomial σ ℝ).coeff 0 = c₀ := by
  simp [coeff_C_mul]

private theorem coeff_single_linear (c₀ : ℝ) (c : σ → ℝ) (w : σ) :
    (C c₀ + ∑ v, C (c v) * X v : MvPolynomial σ ℝ).coeff (Finsupp.single w 1) = c w := by
  classical
  have h0 : (0 : σ →₀ ℕ) ≠ Finsupp.single w 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
  simp [coeff_C_mul, coeff_X, coeff_C, Finsupp.single_left_inj, h0]

/-- `‖c₀ + ∑ᵥ c_v X_v‖₁ ≥ |c₀| + ∑ᵥ |c_v|` (with equality). -/
private theorem le_coeffNorm1_linear (c₀ : ℝ) (c : σ → ℝ) :
    |c₀| + ∑ v, |c v| ≤ coeffNorm1 (C c₀ + ∑ v, C (c v) * X v : MvPolynomial σ ℝ) := by
  classical
  have h0 : (0 : σ →₀ ℕ) ∉ univ.image fun v ↦ Finsupp.single v 1 := by simp
  have h := sum_abs_coeff_le_coeffNorm1 (C c₀ + ∑ v, C (c v) * X v : MvPolynomial σ ℝ)
    (insert 0 (univ.image fun v ↦ Finsupp.single v 1))
  rw [sum_insert h0, sum_image fun v _ w _ h ↦ Finsupp.single_left_injective one_ne_zero h,
    coeff_zero_linear] at h
  simpa only [coeff_single_linear] using h

private theorem one_le_totalDegree_linear (c₀ : ℝ) (c : σ → ℝ) {w : σ} (hw : c w ≠ 0) :
    1 ≤ (C c₀ + ∑ v, C (c v) * X v : MvPolynomial σ ℝ).totalDegree := by
  have h := le_totalDegree (s := Finsupp.single w 1)
    (p := (C c₀ + ∑ v, C (c v) * X v : MvPolynomial σ ℝ))
    (by rw [mem_support_iff, coeff_single_linear]; exact hw)
  simpa using h

/-! ### The kernel -/

/-- The kernel `K_D(x, y) = 2⁻ⁿ ∏_{j ∈ D} (1 + r (-1)^{x_j} (-1)^{y_j})`. -/
private noncomputable def kern (r : ℝ) (D : Finset ι) (x y : ι → Bool) : ℝ :=
  ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∏ j ∈ D, (1 + r * Cube.sgn (x j) * Cube.sgn (y j))

omit [DecidableEq ι] in
private theorem kern_eq_sum (r : ℝ) (D : Finset ι) (x y : ι → Bool) :
    kern r D x y = ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ S ∈ D.powerset, r ^ S.card * (Cube.chi S x * Cube.chi S y) := by
  rw [kern, prod_one_add]
  congr 1
  refine sum_congr rfl fun S _ ↦ ?_
  simp only [prod_mul_distrib, prod_const, Cube.chi]
  ring

omit [DecidableEq ι] in
private theorem kern_nonneg (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (D : Finset ι) (x y : ι → Bool) :
    0 ≤ kern r D x y :=
  mul_nonneg (by positivity) (prod_nonneg fun j _ ↦ by
    cases x j <;> cases y j <;> simp [Cube.sgn] <;> linarith)

private theorem sum_kern (r : ℝ) (D : Finset ι) (x : ι → Bool) : ∑ y, kern r D x y = 1 := by
  have h : ∀ S : Finset ι, ∑ y : ι → Bool, r ^ S.card * (Cube.chi S x * Cube.chi S y) =
      r ^ S.card * Cube.chi S x * if S = ∅ then (2 : ℝ) ^ Fintype.card ι else 0 := by
    intro S
    rw [← Cube.sum_chi, mul_sum]
    exact sum_congr rfl fun y _ ↦ by ring
  simp_rw [kern_eq_sum, ← mul_sum]
  rw [sum_comm]
  simp_rw [h]
  simp [Cube.chi_empty]

private theorem kern_update {D : Finset ι} {e : ι} (he : e ∉ D) (x y : ι → Bool) (b : Bool) :
    kern r D x (Function.update y e b) = kern r D x y := by
  unfold kern
  congr 1
  exact prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj he)]

/-! ### Conditional expectations and martingale differences -/

private theorem smoothCoeff_eq (S : Finset ι) :
    smoothCoeff a L r S = (if S = ∅ then C a else 0) + C (L * r ^ S.card) * Cube.coeff S := by
  unfold smoothCoeff
  split_ifs with h
  · subst h
    simp
  · simp

private theorem condExp_smoothCoeff_eq_sum (D : Finset ι) (x : ι → Bool) :
    condExp (smoothCoeff a L r) D x =
      C a + ∑ S ∈ D.powerset, C (Cube.chi S x) * (C (L * r ^ S.card) * Cube.coeff S) := by
  simp only [condExp, smoothCoeff_eq, mul_add, sum_add_distrib, mul_ite, mul_zero,
    sum_ite_eq', empty_mem_powerset, ite_true, Cube.chi_empty, C_1, one_mul]

/-- `F_D(x) = a + L ∑_y K_D(x, y) f(y)`. -/
private theorem condExp_smoothCoeff_eq (D : Finset ι) (x : ι → Bool) :
    condExp (smoothCoeff a L r) D x = C a + C L * ∑ y, C (kern r D x y) * X y := by
  rw [condExp_smoothCoeff_eq_sum]
  congr 1
  calc ∑ S ∈ D.powerset, C (Cube.chi S x) * (C (L * r ^ S.card) * Cube.coeff S) =
        ∑ S ∈ D.powerset, ∑ y : ι → Bool, C L *
          (C (((2 : ℝ) ^ Fintype.card ι)⁻¹ * (r ^ S.card * (Cube.chi S x * Cube.chi S y))) *
            X y) := by
        refine sum_congr rfl fun S _ ↦ ?_
        simp only [Cube.coeff, mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        simp only [C_mul]
        ring
    _ = C L * ∑ y, C (kern r D x y) * X y := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [← mul_sum, ← sum_mul, ← map_sum, ← mul_sum, kern_eq_sum]

/-- `δᵢ(x) = L r ∑_y K_{Dᵢ}(x, y) (-1)^{y_{eᵢ}} f(y)`. -/
private theorem martDiff_smoothCoeff_eq (i : Fin (Fintype.card ι)) (x : ι → Bool) :
    martDiff (smoothCoeff a L r) i x = C (L * r) * ∑ y, C (kern r (prefixSet i) x y *
      Cube.sgn (y ((Fintype.equivFin ι).symm i))) * X y := by
  have he := notMem_prefixSet (ι := ι) i
  unfold martDiff
  generalize (Fintype.equivFin ι).symm i = e at he ⊢
  calc ∑ S ∈ (prefixSet (ι := ι) i).powerset, C (Cube.chi S x) * smoothCoeff a L r (insert e S) =
        ∑ S ∈ (prefixSet (ι := ι) i).powerset, ∑ y : ι → Bool, C (L * r) *
          (C (((2 : ℝ) ^ Fintype.card ι)⁻¹ * (r ^ S.card * (Cube.chi S x * Cube.chi S y)) *
            Cube.sgn (y e)) * X y) := by
        refine sum_congr rfl fun S hS ↦ ?_
        have heS : e ∉ S := fun h ↦ he (mem_powerset.1 hS h)
        have hchi : ∀ y, Cube.chi (insert e S) y = Cube.sgn (y e) * Cube.chi S y :=
          fun y ↦ prod_insert heS
        simp only [smoothCoeff, (insert_nonempty _ _).ne_empty, ite_false,
          card_insert_of_notMem heS, Cube.coeff, mul_sum, hchi]
        refine sum_congr rfl fun y _ ↦ ?_
        simp only [C_mul, pow_succ]
        ring
    _ = C (L * r) * ∑ y, C (kern r (prefixSet i) x y * Cube.sgn (y e)) * X y := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [← mul_sum, ← sum_mul, ← map_sum, ← sum_mul, ← mul_sum, kern_eq_sum]

/-- Flipping the coordinate `e`. -/
private def flipAt (e : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun y := Function.update y e (!y e)
  invFun y := Function.update y e (!y e)
  left_inv y := by simp
  right_inv y := by simp

/-- Pairing `y` with `y^{eᵢ}`:
`δᵢ(x) = ∑_y (L r/2) K_{Dᵢ}(x, y) (-1)^{y_{eᵢ}} (f(y) - f(y^{eᵢ}))`. -/
private theorem martDiff_smoothCoeff_eq_pair (i : Fin (Fintype.card ι)) (x : ι → Bool) :
    martDiff (smoothCoeff a L r) i x = ∑ y, C (L * r / 2 * kern r (prefixSet i) x y *
      Cube.sgn (y ((Fintype.equivFin ι).symm i))) *
        (X y - X (flipAt ((Fintype.equivFin ι).symm i) y)) := by
  have he := notMem_prefixSet (ι := ι) i
  rw [martDiff_smoothCoeff_eq]
  generalize (Fintype.equivFin ι).symm i = e at he ⊢
  set c : (ι → Bool) → ℝ := fun y ↦ L * r / 2 * kern r (prefixSet i) x y * Cube.sgn (y e)
    with hc
  have hflip : ∀ y, c (flipAt e y) = -c y := fun y ↦ by
    simp only [hc, flipAt, Equiv.coe_fn_mk, kern_update he, Function.update_self, Cube.sgn_not]
    ring
  have hsw : ∑ y, C (c y) * X (flipAt e y) = ∑ y, C (-c y) * (X y : MvPolynomial _ ℝ) := by
    conv_rhs => rw [← (flipAt e).sum_comp]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [hflip, neg_neg]
  simp_rw [mul_sub, sum_sub_distrib]
  rw [hsw, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← sub_mul, ← C_sub, ← mul_assoc, ← C_mul]
  congr 2
  simp only [hc]
  ring

end

theorem condExp_smoothCoeff_univ (x : ι → Bool) :
    condExp (smoothCoeff a L r) univ x = C a + C L * Cube.noise r x := by
  rw [condExp_smoothCoeff_eq_sum, powerset_univ, Cube.noise, mul_sum]
  congr 1
  refine sum_congr rfl fun S _ ↦ ?_
  rw [C_mul]
  ring

theorem totalDegree_condExp_smoothCoeff_le (D : Finset ι) (x : ι → Bool) :
    (condExp (smoothCoeff a L r) D x).totalDegree ≤ 1 := by
  rw [condExp_smoothCoeff_eq]
  exact (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_C_mul_le _ _).trans
    (totalDegree_finsetSum_le fun y _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_X y).le)))

theorem coeffNorm1_condExp_smoothCoeff_le (ha : 0 ≤ a) (hL : 0 ≤ L) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (D : Finset ι) (x : ι → Bool) :
    coeffNorm1 (condExp (smoothCoeff a L r) D x) ≤ a + L := by
  rw [condExp_smoothCoeff_eq]
  refine (coeffNorm1_add_le _ _).trans ?_
  rw [coeffNorm1_C, abs_of_nonneg ha, coeffNorm1_C_mul, abs_of_nonneg hL]
  refine add_le_add le_rfl (mul_le_of_le_one_right hL ((coeffNorm1_sum_le _ _).trans ?_))
  simp_rw [coeffNorm1_C_mul, coeffNorm1_X, mul_one, abs_of_nonneg (kern_nonneg hr0 hr1 D x _),
    sum_kern, le_rfl]

theorem derives_condExp_smoothCoeff_sub (hL : 0 < L) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (D : Finset ι) (x : ι → Bool) :
    Derives (boxSystem (ι → Bool)) (condExp (smoothCoeff a L r) D x - C a).totalDegree 1
      (coeffNorm1 (condExp (smoothCoeff a L r) D x - C a))
      (condExp (smoothCoeff a L r) D x - C a) := by
  have hK := kern_nonneg hr0 hr1 D x
  have hg : condExp (smoothCoeff a L r) D x - C a =
      C 0 + ∑ y, C (L * kern r D x y) * X y := by
    rw [condExp_smoothCoeff_eq, mul_sum, C_0, zero_add, add_sub_cancel_left]
    exact sum_congr rfl fun y _ ↦ by rw [C_mul, mul_assoc]
  obtain ⟨y₀, -, hy₀⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := kern r D x)
    (by rw [sum_kern]; exact one_ne_zero)
  have hd : Derives (boxSystem (ι → Bool)) 1 1 L (C 0 + ∑ y, C (L * kern r D x y) * X y) := by
    refine ((Derives.sum univ fun y _ ↦ (derives_X y).C_mul (mul_nonneg hL.le (hK y))).congr
      (by rw [C_0, zero_add])).mono_size (le_of_eq ?_)
    rw [← sum_mul, ← mul_sum, sum_kern, mul_one, mul_one]
  rw [hg]
  refine hd.mono (one_le_totalDegree_linear _ _ (mul_ne_zero hL.ne' hy₀)) ?_
  refine le_trans (le_of_eq ?_) (le_coeffNorm1_linear _ _)
  simp_rw [abs_zero, zero_add, abs_mul, abs_of_pos hL, abs_of_nonneg (hK _)]
  rw [← mul_sum, sum_kern, mul_one]

theorem derives_sub_condExp_smoothCoeff (hL : 0 < L) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (D : Finset ι) (x : ι → Bool) :
    Derives (boxSystem (ι → Bool)) (C (a + L) - condExp (smoothCoeff a L r) D x).totalDegree 1
      (coeffNorm1 (C (a + L) - condExp (smoothCoeff a L r) D x))
      (C (a + L) - condExp (smoothCoeff a L r) D x) := by
  have hK := kern_nonneg hr0 hr1 D x
  have hCL : (C L : MvPolynomial (ι → Bool) ℝ) = ∑ y, C (L * kern r D x y) := by
    rw [← map_sum, ← mul_sum, sum_kern, mul_one]
  have hg : C (a + L) - condExp (smoothCoeff a L r) D x =
      C L + ∑ y, C (-(L * kern r D x y)) * X y := by
    have h : ∑ y, C (-(L * kern r D x y)) * X y =
        -(C L * ∑ y, C (kern r D x y) * (X y : MvPolynomial (ι → Bool) ℝ)) := by
      rw [mul_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun y _ ↦ by rw [C_neg, C_mul]; ring
    rw [condExp_smoothCoeff_eq, h, C_add]
    ring
  obtain ⟨y₀, -, hy₀⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := kern r D x)
    (by rw [sum_kern]; exact one_ne_zero)
  have hd : Derives (boxSystem (ι → Bool)) 1 1 (2 * L)
      (C L + ∑ y, C (-(L * kern r D x y)) * X y) := by
    refine ((Derives.sum univ fun y _ ↦
      (derives_one_sub_X y).C_mul (mul_nonneg hL.le (hK y))).congr ?_).mono_size (le_of_eq ?_)
    · rw [hCL, ← sum_add_distrib]
      exact sum_congr rfl fun y _ ↦ by rw [C_neg]; ring
    · rw [← sum_mul, ← mul_sum, sum_kern, mul_one, mul_comm]
  rw [hg]
  refine hd.mono (one_le_totalDegree_linear _ _ (neg_ne_zero.2 (mul_ne_zero hL.ne' hy₀))) ?_
  refine le_trans (le_of_eq ?_) (le_coeffNorm1_linear _ _)
  simp_rw [abs_neg, abs_mul, abs_of_pos hL, abs_of_nonneg (hK _)]
  rw [← mul_sum, sum_kern]
  ring

theorem derives_martDiff_smoothCoeff (hL : 0 < L) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (i : Fin (Fintype.card ι)) (x : ι → Bool) :
    Derives (boxSystem (ι → Bool)) 1 1 (2 * L * r)
        (C (L * r / 2) - martDiff (smoothCoeff a L r) i x) ∧
      Derives (boxSystem (ι → Bool)) 1 1 (2 * L * r)
        (C (L * r / 2) + martDiff (smoothCoeff a L r) i x) := by
  rw [martDiff_smoothCoeff_eq_pair]
  generalize (Fintype.equivFin ι).symm i = e
  set w : (ι → Bool) → ℝ := fun y ↦ L * r / 2 * kern r (prefixSet i) x y with hw
  have hw0 : ∀ y, 0 ≤ w y := fun y ↦
    mul_nonneg (by have := mul_nonneg hL.le hr0; linarith) (kern_nonneg hr0 hr1 _ x y)
  have hsum : ∑ y, w y = L * r / 2 := by rw [← mul_sum, sum_kern, mul_one]
  have hC : (C (L * r / 2) : MvPolynomial (ι → Bool) ℝ) = ∑ y, C (w y) := by
    rw [← map_sum, hsum]
  have hZ : ∑ y, w y * 3 ≤ 2 * L * r := by
    rw [← sum_mul, hsum]
    have := mul_nonneg hL.le hr0
    linarith
  constructor
  · refine ((Derives.sum univ fun y _ ↦
      (derives_one_add_sgn_mul (!y e) y (flipAt e y)).C_mul (hw0 y)).congr ?_).mono_size hZ
    rw [hC, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    simp only [hw, Cube.sgn_not, C_mul, C_neg]
    ring
  · refine ((Derives.sum univ fun y _ ↦
      (derives_one_add_sgn_mul (y e) y (flipAt e y)).C_mul (hw0 y)).congr ?_).mono_size hZ
    rw [hC, ← sum_add_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    simp only [hw, C_mul]
    ring

end MIS

end SoS
