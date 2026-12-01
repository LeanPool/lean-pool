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

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality.Cone
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality.Gaussian
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality.Sphere
public import LeanPool.SumOfSquares.Calculus
public import LeanPool.SumOfSquares.Soundness

/-!
# Duality

Let `A` be a system with finitely many inequality constraints in the variables `σ`, `d ∈ ℕ`, and
for a finite set `S` of inequality constraints write `q_S = ∏_{p ∈ S} p`, `d_S = ∑_{p ∈ S} deg p`,
and `k_S = ⌊(d - d_S)/2⌋`.

* **Duality** (`SoS.Derives.of_forall_nonneg_pseudoExpectation`): suppose that
  - for every `k` with `2k ≤ d`, the polynomials `B_k` have degree at most `k`, `‖b‖₁ ≤ β`, and
    `|B_k| ≤ N`, and every polynomial of degree at most `k` is a combination of `B_k` plus a
    derived equality of degree `k`;
  - every derived equality `e` of degree `d` has one of size at most `κ ‖e‖₁`, `κ ≥ 0`;
  - some degree-`d` pseudo-expectation `L₀` satisfying `A` has the margin
    `L₀((∑_{b ∈ B_{k_S}} c_b b)² q_S) ≥ τ ∑_b c_b²`, `τ > 0`, for every `S` with `d_S ≤ d`;
  - every such `S` has `|S| ≤ q` and `∏_{p ∈ S} ‖p‖₁ ≤ P`.
  If `𝔼 g ≥ 0` for every degree-`d` pseudo-expectation `𝔼` satisfying `A`, and `deg g ≤ d`, then
  `A ⊢ g ≥ 0` in degree `d`, with at most `q` hypotheses in each term of the proof, and size
  `κ ‖g‖₁ + (1 + κ) β² N P L₀(g) / τ`.
* **Duality with no constraints** (`SoS.isSumSq_of_forall_nonneg_pseudoExpectation`): if
  `𝔼 g ≥ 0` for every degree-`d` pseudo-expectation and `deg g ≤ d`, then `g` is a sum of
  squares: the case `A = ∅`, with `L₀` the Gaussian expectation and `B_k` a Gaussian-orthonormal
  basis of the polynomials of degree at most `k` (`τ = 1`). As a proof: `g ≥ 0` from no
  hypotheses, in degree `d` and size `‖g‖₁`
  (`SoS.Derives.of_forall_nonneg_pseudoExpectation_empty`).
* Duality on the sphere, for forms: `SumOfSquares.Toolkit.Nonnegativity.Duality.Sphere`.

**Proof.** In the coefficient space of the polynomials of degree at most `d`, apply conic duality
with a margin (`SoS.Duality.exists_posSemidef_of_forall_nonneg`) to the products `b b' q_S`,
`b, b' ∈ B_{k_S}`, block by block in `S`, with `W` the derived equalities of degree `d` and
`ℓ₀ = L₀`. A functional `ℓ` that vanishes on `W` and is nonnegative on the generators is
nonnegative on every `p² q_S` with `2 deg p ≤ d - d_S`, as `p` is a combination `p_bar` of `B_{k_S}`
up to a derived equality `e` and `p² q_S - p_bar² q_S = e (p + p_bar) q_S`. So `ℓ + η L₀`,
normalized,
is a degree-`d` pseudo-expectation satisfying `A` for every `η > 0`, and the hypothesis gives
`ℓ(g) ≥ 0`. Hence `g = ∑_S σ_S q_S + e` with `σ_S = ∑ Y_{bb'} b b'` for `Y ≥ 0` and
`τ ∑_S tr Y_S ≤ L₀(g)`. Then `‖σ_S‖₁ ≤ β² N tr Y_S`, as `|Y_{bb'}| ≤ (Y_{bb} + Y_{b'b'})/2`, and
the derived equality `e = g - ∑_S σ_S q_S` has size at most `κ ‖e‖₁`.

## References

* [M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*][Lau09]
* [V. Powers and C. Scheiderer, *The moment problem for non-compact semialgebraic sets*][PS01]
* [M. Marshall, *Optimization of polynomial functions*][Mar03]
* [P. Raghavendra and B. Weitz, *On the bit complexity of sum-of-squares proofs*][RW17]
* [S. Gribling, S. Polak, and L. Slot, *A note on the computational complexity of the moment-SOS
  hierarchy for polynomial optimization*][GPS23]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {σ : Type*}

namespace Duality.General

/-! ### General facts -/

/-- The derived equalities of degree `d` from `A`, a subspace. -/
private noncomputable def derivedEqs (A : System σ) (d : ℕ) : Submodule ℝ (MvPolynomial σ ℝ) where
  carrier := {e | ∃ Z, DerivesEq A d Z e}
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ ↦ ⟨_, h.add h'⟩
  zero_mem' := ⟨0, DerivesEq.zero A d le_rfl⟩
  smul_mem' c _ := fun ⟨Z, h⟩ ↦ ⟨|c| * Z, by rw [smul_eq_C_mul]; exact h.C_mul c⟩

/-- If every degree-`d` pseudo-expectation satisfying `A` is nonnegative at `g`, and one exists,
then so is every linear functional that satisfies `A` without the normalization `Λ 1 = 1`
(by `(Λ + η L₀) / (Λ 1 + η)`, `η → 0`). -/
private theorem apply_nonneg_of_satisfies {A : System σ} {d : ℕ} {Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hΛ : ∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq →
      ∀ s : MvPolynomial σ ℝ, IsSumSq s → s.totalDegree + ∑ p ∈ S, p.totalDegree ≤ d →
        0 ≤ Λ (s * ∏ p ∈ S, p))
    (hΛeq : ∀ h ∈ A.eq, ∀ r : MvPolynomial σ ℝ, r.totalDegree + h.totalDegree ≤ d →
      Λ (r * h) = 0)
    (L₀ : PseudoExpectation σ d) (hL₀ : L₀.Satisfies A) {g : MvPolynomial σ ℝ}
    (h : ∀ E : PseudoExpectation σ d, E.Satisfies A → 0 ≤ E g) : 0 ≤ Λ g := by
  have hsq : ∀ f : MvPolynomial σ ℝ, 2 * f.totalDegree ≤ d → 0 ≤ Λ (f * f) := fun f hf ↦ by
    simpa using hΛ ∅ (by simp) (f * f) (.mul_self f)
      (by simpa using (totalDegree_mul f f).trans (by omega))
  have key : ∀ η : ℝ, 0 < η → 0 ≤ Λ g + η * L₀ g := by
    intro η hη
    have hc : 0 < Λ 1 + η := by linarith [show 0 ≤ Λ 1 by simpa using hsq 1 (by simp)]
    let E : PseudoExpectation σ d :=
      ⟨(Λ 1 + η)⁻¹ • (Λ + η • L₀.toLinearMap), by
        change (Λ 1 + η)⁻¹ * (Λ 1 + η * L₀ 1) = 1
        rw [L₀.map_one, mul_one, inv_mul_cancel₀ hc.ne'], fun f hf ↦
        mul_nonneg (inv_nonneg.2 hc.le) (add_nonneg (hsq f hf)
          (mul_nonneg hη.le (L₀.map_mul_self_nonneg hf)))⟩
    have hE : ∀ f, E f = (Λ 1 + η)⁻¹ * (Λ f + η * L₀ f) := fun _ ↦ rfl
    have := h E ⟨fun S hS s hs hd ↦ by
      rw [hE]
      exact mul_nonneg (inv_nonneg.2 hc.le)
        (add_nonneg (hΛ S hS s hs hd) (mul_nonneg hη.le (hL₀.1 S hS s hs hd))),
      fun h hh r hd ↦ by rw [hE, hΛeq h hh r hd, hL₀.2 h hh r hd]; ring⟩
    rw [hE] at this
    exact nonneg_of_mul_nonneg_right this (inv_pos.2 hc)
  have hL₀g := h L₀ hL₀
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h₁ := key (ε / (L₀ g + 1)) (by positivity)
  have h₂ : ε / (L₀ g + 1) * L₀ g ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### The products `b b' q_S` -/

/-- `k_S = ⌊(d - d_S)/2⌋`. -/
private abbrev half (d : ℕ) (S : Finset (MvPolynomial σ ℝ)) : ℕ := (d - ∑ p ∈ S, p.totalDegree) / 2

private theorem two_mul_half_le (d : ℕ) (S : Finset (MvPolynomial σ ℝ)) :
    2 * half d S ≤ d - ∑ p ∈ S, p.totalDegree := by
  unfold half
  omega

private theorem le_half {d k : ℕ} {S : Finset (MvPolynomial σ ℝ)}
    (h : 2 * k ≤ d - ∑ p ∈ S, p.totalDegree) : k ≤ half d S := by
  unfold half
  omega

/-- A functional that vanishes on the derived equalities of degree `d` and is nonnegative at
`(∑_{b ∈ B_{k_S}} x_b b)² q_S` for every `x` is nonnegative at `s q_S` for every sum of squares
`s` with `deg s + d_S ≤ d`. -/
private theorem apply_mul_prod_nonneg {A : System σ} {d : ℕ} {B : ℕ → Finset (MvPolynomial σ ℝ)}
    (hB : ∀ k, 2 * k ≤ d → ∀ b ∈ B k, b.totalDegree ≤ k)
    (hspan : ∀ k, 2 * k ≤ d → ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ k →
      ∃ x : MvPolynomial σ ℝ → ℝ, ∃ Z, DerivesEq A k Z (p - ∑ b ∈ B k, C (x b) * b))
    {Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hΛ : ∀ e, (∃ Z, DerivesEq A d Z e) → Λ e = 0)
    {S : Finset (MvPolynomial σ ℝ)}
    (hgen : ∀ x : MvPolynomial σ ℝ → ℝ,
      0 ≤ Λ ((∑ b ∈ B (half d S), C (x b) * b) ^ 2 * ∏ p ∈ S, p))
    {s : MvPolynomial σ ℝ} (hs : IsSumSq s) (hd : s.totalDegree + ∑ p ∈ S, p.totalDegree ≤ d) :
    0 ≤ Λ (s * ∏ p ∈ S, p) := by
  obtain ⟨L, rfl, hL⟩ :=
    IsSumSq.exists_list_of_totalDegree_le hs (ℓ := d - ∑ p ∈ S, p.totalDegree) (by omega)
  rw [← List.sum_map_mul_right, map_list_sum, List.map_map]
  refine List.sum_nonneg fun y hy ↦ ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
  have hk := two_mul_half_le d S
  have hpk : p.totalDegree ≤ half d S := le_half (hL p hp)
  obtain ⟨x, Z, he⟩ := hspan _ (by omega) p hpk
  set p' := ∑ b ∈ B (half d S), C (x b) * b
  have hp' : p'.totalDegree ≤ half d S :=
    totalDegree_finsetSum_le fun b hb ↦ (totalDegree_C_mul_le _ _).trans (hB _ (by omega) b hb)
  have hdeg := totalDegree_mul_le_of_le (totalDegree_add_le_of_le hpk hp')
    (totalDegree_finsetProd S fun p ↦ p)
  rw [max_self] at hdeg
  have h0 := hΛ _ ⟨_, (he.mul_left ((p + p') * ∏ q ∈ S, q)).mono_degree (by omega)⟩
  have e : p * p * ∏ q ∈ S, q = p' ^ 2 * ∏ q ∈ S, q + (p + p') * (∏ q ∈ S, q) * (p - p') := by
    ring
  simp only [Function.comp_apply, e, map_add, h0, add_zero]
  exact hgen x

/-- The sets `S` of inequality constraints of `A` with `d_S ≤ d`. -/
private noncomputable def admissible {A : System σ} (hA : A.ineq.Finite) (d : ℕ) :
    Finset (Finset (MvPolynomial σ ℝ)) :=
  hA.toFinset.powerset.filter fun S ↦ ∑ p ∈ S, p.totalDegree ≤ d

private theorem mem_admissible {A : System σ} {hA : A.ineq.Finite} {d : ℕ}
    {S : Finset (MvPolynomial σ ℝ)} :
    S ∈ admissible hA d ↔ (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq ∧ ∑ p ∈ S, p.totalDegree ≤ d := by
  simp [admissible]

/-- The pairs `(S, b)` with `S` admissible and `b ∈ B_{k_S}`. -/
private abbrev Idx {A : System σ} (hA : A.ineq.Finite) (d : ℕ) (B : ℕ → Finset (MvPolynomial σ ℝ)) :
    Type _ :=
  Σ S : admissible hA d, B (half d S.val)

variable {A : System σ} {hA : A.ineq.Finite} {d : ℕ} {B : ℕ → Finset (MvPolynomial σ ℝ)}

open Classical in
/-- The generators: `b b' q_S` at `((S, b), (S, b'))`, and `0` across blocks. -/
private noncomputable def gen (a c : Idx hA d B) : MvPolynomial σ ℝ :=
  if a.1 = c.1 then (a.2 : MvPolynomial σ ℝ) * c.2 * ∏ p ∈ a.1.val, p else 0

/-- The block `∑_{b, b' ∈ B_{k_S}} M_{(S,b),(S,b')} b b'` of `S`. -/
private noncomputable def blockSum (M : Idx hA d B → Idx hA d B → ℝ) (S : admissible hA d) :
    MvPolynomial σ ℝ :=
  ∑ b : B (half d S.val), ∑ b' : B (half d S.val), C (M ⟨S, b⟩ ⟨S, b'⟩) *
    ((b : MvPolynomial σ ℝ) * (b' : MvPolynomial σ ℝ))

private theorem sum_C_mul_gen (M : Idx hA d B → Idx hA d B → ℝ) :
    ∑ a, ∑ c, C (M a c) * gen a c = ∑ S, blockSum M S * ∏ p ∈ S.val, p := by
  classical
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [blockSum, sum_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_sigma, sum_eq_single S (fun S' _ hS' ↦ ?_) (by simp), sum_mul]
  · refine sum_congr rfl fun b' _ ↦ ?_
    simp only [gen, ↓reduceIte]
    ring
  · exact sum_eq_zero fun b' _ ↦ by simp [gen, Ne.symm hS']

private theorem blockSum_mul_self (x : Idx hA d B → ℝ) (S : admissible hA d) :
    blockSum (fun a c ↦ x a * x c) S =
      (∑ b : B (half d S.val), C (x ⟨S, b⟩) * (b : MvPolynomial σ ℝ)) ^ 2 := by
  rw [sq, sum_mul_sum, blockSum]
  exact sum_congr rfl fun b _ ↦ sum_congr rfl fun b' _ ↦ by rw [C_mul]; ring

private theorem totalDegree_blockSum_le (hB : ∀ k, 2 * k ≤ d → ∀ b ∈ B k, b.totalDegree ≤ k)
    (M : Idx hA d B → Idx hA d B → ℝ) (S : admissible hA d) :
    (blockSum M S).totalDegree ≤ 2 * half d S.val := by
  have hk := two_mul_half_le d S.val
  refine totalDegree_finsetSum_le fun b _ ↦ totalDegree_finsetSum_le fun b' _ ↦ ?_
  refine (totalDegree_C_mul_le _ _).trans ((totalDegree_mul_le_of_le
    (hB _ (by omega) b b.property) (hB _ (by omega) b' b'.property)).trans (by omega))

private theorem totalDegree_sum_blockSum_le (hB : ∀ k, 2 * k ≤ d → ∀ b ∈ B k, b.totalDegree ≤ k)
    (M : Idx hA d B → Idx hA d B → ℝ) :
    (∑ S, blockSum M S * ∏ p ∈ S.val, p).totalDegree ≤ d := by
  refine totalDegree_finsetSum_le fun S _ ↦ ?_
  have := (mem_admissible.1 S.property).2
  have := two_mul_half_le d S.val
  exact (totalDegree_mul_le_of_le (totalDegree_blockSum_le hB M S)
    (totalDegree_finsetProd _ _)).trans (by omega)

/-- The block of a positive semidefinite matrix is a sum of squares. -/
private theorem isSumSq_blockSum {Y : Matrix (Idx hA d B) (Idx hA d B) ℝ} (hY : Y.PosSemidef)
    (S : admissible hA d) : IsSumSq (blockSum Y S) :=
  isSumSq_kernel (fun _ _ ↦ posSemidef_apply_comm hY _ _)
    (posSemidef_sum_mul_nonneg (hY.submatrix fun b ↦ ⟨S, b⟩))
    fun b : B (half d S.val) ↦ (b : MvPolynomial σ ℝ)

/-- `‖σ_S‖₁ ≤ β² N tr Y_S` for the block `σ_S` of a positive semidefinite `Y`. -/
private theorem coeffNorm1_blockSum_le {Y : Matrix (Idx hA d B) (Idx hA d B) ℝ} (hY : Y.PosSemidef)
    (S : admissible hA d) {β N : ℝ} (hβ : ∀ b ∈ B (half d S.val), coeffNorm1 b ≤ β)
    (hN : ((B (half d S.val)).card : ℝ) ≤ N) :
    coeffNorm1 (blockSum Y S) ≤ β ^ 2 * N * ∑ b, Y ⟨S, b⟩ ⟨S, b⟩ := by
  have htr : 0 ≤ ∑ b : B (half d S.val), Y ⟨S, b⟩ ⟨S, b⟩ := sum_nonneg fun b _ ↦ hY.diag_nonneg
  have hterm : ∀ b b' : B (half d S.val),
      coeffNorm1 (C (Y ⟨S, b⟩ ⟨S, b'⟩) * ((b : MvPolynomial σ ℝ) * (b' : MvPolynomial σ ℝ))) ≤
        β ^ 2 * ((Y ⟨S, b⟩ ⟨S, b⟩ + Y ⟨S, b'⟩ ⟨S, b'⟩) / 2) := by
    intro b b'
    have hY' := posSemidef_abs_apply_le hY ⟨S, b⟩ ⟨S, b'⟩
    have hbb : coeffNorm1 ((b : MvPolynomial σ ℝ) * (b' : MvPolynomial σ ℝ)) ≤ β ^ 2 :=
      (coeffNorm1_mul_le _ _).trans (by
        rw [sq]
        exact mul_le_mul (hβ b b.property) (hβ b' b'.property) (coeffNorm1_nonneg _)
          ((coeffNorm1_nonneg _).trans (hβ b b.property)))
    rw [coeffNorm1_C_mul, mul_comm (β ^ 2)]
    exact mul_le_mul hY' hbb (coeffNorm1_nonneg _) ((abs_nonneg _).trans hY')
  calc coeffNorm1 (blockSum Y S)
      ≤ ∑ b : B (half d S.val), ∑ b' : B (half d S.val),
          coeffNorm1 (C (Y ⟨S, b⟩ ⟨S, b'⟩) * ((b : MvPolynomial σ ℝ) * (b' : MvPolynomial σ ℝ))) :=
        (coeffNorm1_sum_le _ _).trans (sum_le_sum fun b _ ↦ coeffNorm1_sum_le _ _)
    _ ≤ ∑ b : B (half d S.val), ∑ b' : B (half d S.val),
          β ^ 2 * ((Y ⟨S, b⟩ ⟨S, b⟩ + Y ⟨S, b'⟩ ⟨S, b'⟩) / 2) :=
        sum_le_sum fun b _ ↦ sum_le_sum fun b' _ ↦ hterm b b'
    _ = β ^ 2 * ((B (half d S.val)).card * ∑ b, Y ⟨S, b⟩ ⟨S, b⟩) := by
        simp only [← mul_sum, add_div, sum_add_distrib, sum_const, card_univ, Fintype.card_coe,
          nsmul_eq_mul, ← sum_div]
        ring
    _ ≤ β ^ 2 * N * ∑ b, Y ⟨S, b⟩ ⟨S, b⟩ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN htr) (sq_nonneg β)

/-- `∑_S ‖σ_S‖₁ ∏_{p ∈ S} ‖p‖₁ ≤ β² N P tr Y`. -/
private theorem sum_coeffNorm1_blockSum_le {Y : Matrix (Idx hA d B) (Idx hA d B) ℝ}
    (hY : Y.PosSemidef) {β N P : ℝ} (hβ : ∀ k, 2 * k ≤ d → ∀ b ∈ B k, coeffNorm1 b ≤ β)
    (hN : ∀ k, 2 * k ≤ d → ((B k).card : ℝ) ≤ N)
    (hP : ∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq →
      ∑ p ∈ S, p.totalDegree ≤ d → ∏ p ∈ S, coeffNorm1 p ≤ P) :
    ∑ S, coeffNorm1 (blockSum Y S) * ∏ p ∈ S.val, coeffNorm1 p ≤ β ^ 2 * N * P * Y.trace := by
  have hN0 : 0 ≤ N := (Nat.cast_nonneg _).trans (hN 0 (Nat.zero_le _))
  calc ∑ S, coeffNorm1 (blockSum Y S) * ∏ p ∈ S.val, coeffNorm1 p
      ≤ ∑ S : admissible hA d, β ^ 2 * N * (∑ b, Y ⟨S, b⟩ ⟨S, b⟩) * P := by
        refine sum_le_sum fun S _ ↦ ?_
        obtain ⟨hS, hSd⟩ := mem_admissible.1 S.property
        have hk := two_mul_half_le d S.val
        exact mul_le_mul (coeffNorm1_blockSum_le hY S (hβ _ (by omega)) (hN _ (by omega)))
          (hP S.val hS hSd) (prod_nonneg fun _ _ ↦ coeffNorm1_nonneg _)
          (mul_nonneg (mul_nonneg (sq_nonneg β) hN0) (sum_nonneg fun _ _ ↦ hY.diag_nonneg))
    _ = β ^ 2 * N * P * Y.trace := by
        rw [Matrix.trace, Fintype.sum_sigma, mul_sum]
        exact sum_congr rfl fun S _ ↦ by simp only [Matrix.diag_apply]; ring

/-! ### Coefficient vectors -/

variable [Finite σ]

/-- The coefficients at the monomials of degree at most `d`. -/
private noncomputable def coeffsLE (d : ℕ) : MvPolynomial σ ℝ →ₗ[ℝ] (monomialsLE σ d → ℝ) :=
  LinearMap.pi fun m ↦ lcoeff ℝ (m : σ →₀ ℕ)

@[simp] private theorem coeffsLE_apply (p : MvPolynomial σ ℝ) (m : monomialsLE σ d) :
    coeffsLE d p m = p.coeff m :=
  rfl

/-- Polynomials of degree at most `d` are determined by their coefficients of degree at most
`d`. -/
private theorem eq_of_coeffsLE_eq {p p' : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ d)
    (hp' : p'.totalDegree ≤ d) (h : coeffsLE d p = coeffsLE d p') : p = p' := by
  ext m
  by_cases hm : m ∈ monomialsLE σ d
  · exact congrFun h ⟨m, hm⟩
  · rw [notMem_support_iff.1 fun h' ↦ hm (support_subset_monomialsLE hp h'),
      notMem_support_iff.1 fun h' ↦ hm (support_subset_monomialsLE hp' h')]

/-- The functional `y ↦ ∑ₘ yₘ L(xᵐ)` on coefficient vectors. -/
private noncomputable def onCoeffs (d : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    (monomialsLE σ d → ℝ) →ₗ[ℝ] ℝ :=
  ∑ m : monomialsLE σ d, L (monomial (m : σ →₀ ℕ) 1) • LinearMap.proj m

private theorem onCoeffs_coeffsLE (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) {p : MvPolynomial σ ℝ}
    (hp : p.totalDegree ≤ d) : onCoeffs d L (coeffsLE d p) = L p := by
  rw [apply_eq_sum_coeff_mul L p]
  simp only [onCoeffs, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    coeffsLE_apply, smul_eq_mul]
  rw [sum_coe_sort (monomialsLE σ d) fun m ↦ L (monomial m 1) * p.coeff m]
  refine (sum_subset (support_subset_monomialsLE hp) fun m _ hm ↦ ?_).symm.trans
    (sum_congr rfl fun m _ ↦ mul_comm _ _)
  rw [notMem_support_iff.1 hm, mul_zero]

private theorem sum_smul_coeffsLE_gen (M : Idx hA d B → Idx hA d B → ℝ) :
    ∑ a, ∑ c, M a c • coeffsLE d (gen a c) =
      coeffsLE d (∑ S, blockSum M S * ∏ p ∈ S.val, p) := by
  rw [← sum_C_mul_gen]
  simp only [C_mul', map_sum, map_smul]

/-! ### Conic duality in coefficient space -/

/-- The margin of `L₀` at the generators, block by block. -/
private theorem margin_gen (hB : ∀ k, 2 * k ≤ d → ∀ b ∈ B k, b.totalDegree ≤ k) {τ : ℝ}
    (L₀ : PseudoExpectation σ d)
    (hmargin : ∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq →
      ∑ p ∈ S, p.totalDegree ≤ d → ∀ x : MvPolynomial σ ℝ → ℝ,
        τ * ∑ b ∈ B (half d S), x b ^ 2 ≤
          L₀ ((∑ b ∈ B (half d S), C (x b) * b) ^ 2 * ∏ p ∈ S, p))
    (x : Idx hA d B → ℝ) :
    τ * ∑ a, x a ^ 2 ≤
      onCoeffs d L₀.toLinearMap (∑ a, ∑ c, (x a * x c) • coeffsLE d (gen a c)) := by
  classical
  rw [sum_smul_coeffsLE_gen, onCoeffs_coeffsLE _ (totalDegree_sum_blockSum_le hB _), map_sum,
    Fintype.sum_sigma, mul_sum]
  refine sum_le_sum fun S _ ↦ ?_
  obtain ⟨hS, hSd⟩ := mem_admissible.1 S.property
  let y : MvPolynomial σ ℝ → ℝ := fun b ↦ if hb : b ∈ B (half d S.val) then x ⟨S, ⟨b, hb⟩⟩ else 0
  have hy : ∀ b : B (half d S.val), y b = x ⟨S, b⟩ := fun b ↦ by simp [y]
  have := hmargin S.val hS hSd y
  rw [← sum_coe_sort (B _), ← sum_coe_sort (B _)] at this
  simpa only [hy, blockSum_mul_self, PseudoExpectation.coe_toLinearMap] using this

/-- The dual condition: a functional on coefficient vectors that vanishes on the derived
equalities and is nonnegative at the generators is nonnegative at `g`. -/
private theorem nonneg_gen (hB : ∀ k, 2 * k ≤ d → ∀ b ∈ B k, b.totalDegree ≤ k)
    (hspan : ∀ k, 2 * k ≤ d → ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ k →
      ∃ x : MvPolynomial σ ℝ → ℝ, ∃ Z, DerivesEq A k Z (p - ∑ b ∈ B k, C (x b) * b))
    (L₀ : PseudoExpectation σ d) (hL₀ : L₀.Satisfies A) {g : MvPolynomial σ ℝ}
    (h : ∀ E : PseudoExpectation σ d, E.Satisfies A → 0 ≤ E g)
    (ℓ : (monomialsLE σ d → ℝ) →ₗ[ℝ] ℝ) (hℓ : ∀ w ∈ (derivedEqs A d).map (coeffsLE d), ℓ w = 0)
    (hgen : ∀ x : Idx hA d B → ℝ, 0 ≤ ℓ (∑ a, ∑ c, (x a * x c) • coeffsLE d (gen a c))) :
    0 ≤ ℓ (coeffsLE d g) := by
  classical
  have hkill : ∀ e, (∃ Z, DerivesEq A d Z e) → (ℓ ∘ₗ coeffsLE d) e = 0 :=
    fun e he ↦ hℓ _ (Submodule.mem_map_of_mem (p := derivedEqs A d) he)
  refine apply_nonneg_of_satisfies (Λ := ℓ ∘ₗ coeffsLE d) (fun S hS s hs hd ↦ ?_)
    (fun h hh r hd ↦ hkill _ ⟨_, DerivesEq.ideal hh r hd⟩) L₀ hL₀ h
  have hSa : S ∈ admissible hA d := mem_admissible.2 ⟨hS, by omega⟩
  refine apply_mul_prod_nonneg hB hspan hkill (fun x ↦ ?_) hs hd
  have := hgen fun a ↦ if a.1 = ⟨S, hSa⟩ then x a.2 else 0
  simp only [sum_smul_coeffsLE_gen, blockSum_mul_self] at this
  rw [sum_eq_single ⟨S, hSa⟩ (fun T _ hT ↦ ?_) (by simp)] at this
  · simpa [sum_attach (B (half d S)) fun b ↦ C (x b) * b] using this
  · simp [hT]

/-- **Duality, qualitatively**: `g = ∑_S σ_S q_S + e` for the blocks `σ_S` of a positive
semidefinite `Y` with `τ tr Y ≤ L₀(g)` and a derived equality `e` of degree `d`. -/
private theorem exists_posSemidef (hA : A.ineq.Finite)
    (hB : ∀ k, 2 * k ≤ d → ∀ b ∈ B k, b.totalDegree ≤ k)
    (hspan : ∀ k, 2 * k ≤ d → ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ k →
      ∃ x : MvPolynomial σ ℝ → ℝ, ∃ Z, DerivesEq A k Z (p - ∑ b ∈ B k, C (x b) * b))
    (L₀ : PseudoExpectation σ d) (hL₀ : L₀.Satisfies A) {τ : ℝ} (hτ : 0 < τ)
    (hmargin : ∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq →
      ∑ p ∈ S, p.totalDegree ≤ d → ∀ x : MvPolynomial σ ℝ → ℝ,
        τ * ∑ b ∈ B (half d S), x b ^ 2 ≤
          L₀ ((∑ b ∈ B (half d S), C (x b) * b) ^ 2 * ∏ p ∈ S, p))
    {g : MvPolynomial σ ℝ} (hg : g.totalDegree ≤ d)
    (h : ∀ E : PseudoExpectation σ d, E.Satisfies A → 0 ≤ E g) :
    ∃ Y : Matrix (Idx hA d B) (Idx hA d B) ℝ, Y.PosSemidef ∧ τ * Y.trace ≤ L₀ g ∧
      ∃ Z, DerivesEq A d Z (g - ∑ S, blockSum Y S * ∏ p ∈ S.val, p) := by
  have hW : ∀ w ∈ (derivedEqs A d).map (coeffsLE d), onCoeffs d L₀.toLinearMap w = 0 := by
    rintro _ ⟨e, ⟨Z, he⟩, rfl⟩
    rw [onCoeffs_coeffsLE _ he.totalDegree_le]
    exact he.apply_eq_zero hL₀ le_rfl
  obtain ⟨Y, hY, htr, hYW⟩ := Duality.exists_posSemidef_of_forall_nonneg
    (fun a c : Idx hA d B ↦ coeffsLE d (gen a c)) _ _ hτ hW (margin_gen hB L₀ hmargin)
    (nonneg_gen hB hspan L₀ hL₀ h)
  refine ⟨Y, hY, by rwa [onCoeffs_coeffsLE _ hg] at htr, ?_⟩
  obtain ⟨e, he, hee⟩ := Submodule.mem_map.1 hYW
  rw [sum_smul_coeffsLE_gen (d := d) Y, ← map_sub] at hee
  rwa [← eq_of_coeffsLE_eq (Exists.elim he fun _ h ↦ h.totalDegree_le)
    ((totalDegree_sub_le_of_le hg (totalDegree_sum_blockSum_le hB _)).trans (max_self d).le) hee]

end Duality.General

variable [Finite σ]

namespace Derives

open Duality.General in
/-- **Duality**: let `A` be a system with finitely many inequality constraints, and suppose that
the polynomials `B_k`, `2k ≤ d`, have degree at most `k`, `‖b‖₁ ≤ β`, and `|B_k| ≤ N`, and span
the polynomials of degree at most `k` up to derived equalities of degree `k`; that every derived
equality `e` of degree `d` has one of size `κ ‖e‖₁`, `κ ≥ 0`; that a degree-`d`
pseudo-expectation `L₀` satisfying `A` has the margin
`L₀((∑_{b ∈ B_k} c_b b)² ∏_{p ∈ S} p) ≥ τ ∑_b c_b²`, `τ > 0`, for every set `S` of inequality
constraints with `d_S = ∑_{p ∈ S} deg p ≤ d` and `k = ⌊(d - d_S)/2⌋`; and that every such `S` has
`|S| ≤ q` and `∏_{p ∈ S} ‖p‖₁ ≤ P`. If `deg g ≤ d` and `𝔼 g ≥ 0` for every degree-`d`
pseudo-expectation satisfying `A`, then `g ≥ 0` from `A`, in degree `d`, with at most `q`
hypotheses in each term of the proof, and size `κ ‖g‖₁ + (1 + κ) β² N P L₀(g) / τ`.

Extends [Lau09, Theorem 6.1] (no duality gap, and attainment, when the set defined by the
constraints has nonempty interior, without equalities or products of constraints) and [PS01,
Proposition 2.6(b)] (closedness of the cone of proofs, with products of constraints, when the set is
Zariski dense), both with no size bound, and [GPS23, Proposition 6 and Theorem 9] (with a ball
constraint and without products of constraints, proofs of `g + ε ≥ 0` of polynomial bit complexity
under a spectral margin): a proof of `g ≥ 0` itself, with products of constraints and without a ball
constraint, of an explicit size, by the trace bound of [RW17, Theorem 4.1] (there bounding the size
of a proof assumed to exist). -/
theorem of_forall_nonneg_pseudoExpectation {A : System σ} (hA : A.ineq.Finite) {d q : ℕ}
    {B : ℕ → Finset (MvPolynomial σ ℝ)} {β κ N P τ : ℝ}
    (hB : ∀ k, 2 * k ≤ d → ∀ b ∈ B k, b.totalDegree ≤ k ∧ coeffNorm1 b ≤ β)
    (hN : ∀ k, 2 * k ≤ d → ((B k).card : ℝ) ≤ N)
    (hspan : ∀ k, 2 * k ≤ d → ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ k →
      ∃ x : MvPolynomial σ ℝ → ℝ, ∃ Z, DerivesEq A k Z (p - ∑ b ∈ B k, C (x b) * b))
    (hκ : 0 ≤ κ)
    (hideal : ∀ e : MvPolynomial σ ℝ, (∃ Z, DerivesEq A d Z e) →
      DerivesEq A d (κ * coeffNorm1 e) e)
    (L₀ : PseudoExpectation σ d) (hL₀ : L₀.Satisfies A) (hτ : 0 < τ)
    (hmargin : ∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq →
      ∑ p ∈ S, p.totalDegree ≤ d → ∀ x : MvPolynomial σ ℝ → ℝ,
        τ * ∑ b ∈ B ((d - ∑ p ∈ S, p.totalDegree) / 2), x b ^ 2 ≤
          L₀ ((∑ b ∈ B ((d - ∑ p ∈ S, p.totalDegree) / 2), C (x b) * b) ^ 2 * ∏ p ∈ S, p))
    (hq : ∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq →
      ∑ p ∈ S, p.totalDegree ≤ d → S.card ≤ q)
    (hP : ∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq →
      ∑ p ∈ S, p.totalDegree ≤ d → ∏ p ∈ S, coeffNorm1 p ≤ P)
    {g : MvPolynomial σ ℝ} (hg : g.totalDegree ≤ d)
    (h : ∀ E : PseudoExpectation σ d, E.Satisfies A → 0 ≤ E g) :
    Derives A d q (κ * coeffNorm1 g + (1 + κ) * β ^ 2 * N * P * L₀ g / τ) g := by
  have hBd : ∀ k, 2 * k ≤ d → ∀ b ∈ B k, b.totalDegree ≤ k := fun k hk b hb ↦ (hB k hk b hb).1
  obtain ⟨Y, hY, htr, Z, he⟩ := exists_posSemidef hA hBd hspan L₀ hL₀ hτ hmargin hg h
  set Q := ∑ S, blockSum Y S * ∏ p ∈ S.val, p
  have hN0 : 0 ≤ N := (Nat.cast_nonneg _).trans (hN 0 (Nat.zero_le _))
  have hP1 : 1 ≤ P := by simpa using hP ∅ (by simp) (by simp)
  have htr' : Y.trace ≤ L₀ g / τ := by
    rw [le_div_iff₀ hτ]
    linarith
  have hQ : Derives A d q (β ^ 2 * N * P * L₀ g / τ) Q := by
    refine (Derives.sum univ (Z := fun S ↦ coeffNorm1 (blockSum Y S) * ∏ p ∈ S.val, coeffNorm1 p)
      fun S _ ↦ ?_).mono_size ?_
    · obtain ⟨hS, hSd⟩ := mem_admissible.1 S.property
      have := two_mul_half_le d S.val
      exact Derives.mul_prod hS (isSumSq_blockSum hY S)
        ((Nat.add_le_add_right (totalDegree_blockSum_le hBd Y S) _).trans (by omega))
        (hq S.val hS hSd)
    · refine (sum_coeffNorm1_blockSum_le hY (fun k hk b hb ↦ (hB k hk b hb).2) hN hP).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left htr'
        (mul_nonneg (mul_nonneg (sq_nonneg β) hN0) (zero_le_one.trans hP1))
  have hnorm := (coeffNorm1_sub_le g Q).trans (add_le_add le_rfl hQ.coeffNorm1_le)
  refine ((hQ.add (hideal _ ⟨Z, he⟩).derives).congr (by ring)).mono_size ?_
  calc β ^ 2 * N * P * L₀ g / τ + κ * coeffNorm1 (g - Q)
      ≤ β ^ 2 * N * P * L₀ g / τ + κ * (coeffNorm1 g + β ^ 2 * N * P * L₀ g / τ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm hκ)
    _ = κ * coeffNorm1 g + (1 + κ) * β ^ 2 * N * P * L₀ g / τ := by ring

end Derives

/-- **Duality with no constraints**: if `𝔼 g ≥ 0` for every degree-`d` pseudo-expectation and
`deg g ≤ d`, then `g` is a sum of squares.

Known; by duality, as the cone of sums of squares is closed [Lau09, Corollary 3.50]; it is also the
case with no constraints of [Mar03, Theorem 3.1]. -/
theorem isSumSq_of_forall_nonneg_pseudoExpectation {d : ℕ} {g : MvPolynomial σ ℝ}
    (hg : g.totalDegree ≤ d) (h : ∀ E : PseudoExpectation σ d, 0 ≤ E g) : IsSumSq g := by
  classical
  choose B hBdeg hBorth hBspan using fun k : ℕ ↦ Duality.exists_orthonormal_finset
    (Duality.gaussianExpect σ) (k := k) fun _ _ hp ↦ Duality.gaussianExpect_mul_self_pos hp
  let L₀ : PseudoExpectation σ d := ⟨Duality.gaussianExpect σ, Gaussian.expect_one,
    fun f _ ↦ Duality.gaussianExpect_mul_self_nonneg f⟩
  have hempty : ∀ S : Finset (MvPolynomial σ ℝ),
      (S : Set (MvPolynomial σ ℝ)) ⊆ (∅ : System σ).ineq → S = ∅ := fun S hS ↦ by simpa using hS
  refine (Derives.of_forall_nonneg_pseudoExpectation (A := ∅) Set.finite_empty (q := 0) (B := B)
    (β := ∑ k ∈ range (d + 1), ∑ b ∈ B k, coeffNorm1 b) (κ := 0)
    (N := ∑ k ∈ range (d + 1), ((B k).card : ℝ)) (P := 1) (τ := 1) ?_ ?_ ?_ le_rfl ?_ L₀ ?_
    one_pos ?_ ?_ ?_ hg fun E _ ↦ h E).isSumSq_of_empty
  · intro k hk b hb
    refine ⟨hBdeg k b hb, (single_le_sum (f := coeffNorm1) (fun _ _ ↦ coeffNorm1_nonneg _) hb).trans
      (single_le_sum (f := fun k ↦ ∑ b ∈ B k, coeffNorm1 b)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ coeffNorm1_nonneg _) (mem_range.2 (by omega)))⟩
  · intro k hk
    exact single_le_sum (f := fun k ↦ ((B k).card : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
      (mem_range.2 (by omega))
  · intro k _ p hp
    obtain ⟨y, hy⟩ := hBspan k p hp
    refine ⟨y, 0, ?_⟩
    rw [← hy, sub_self]
    exact DerivesEq.zero ∅ k le_rfl
  · rintro e ⟨Z, c, rfl, -, -⟩
    have hc : c.terms = [] := List.eq_nil_iff_forall_not_mem.2 fun t ht ↦ by
      simpa using c.mem_eq t ht
    have hv : c.value = 0 := by simp [IdealCertificate.value, hc]
    rw [hv, zero_mul]
    exact DerivesEq.zero ∅ d le_rfl
  · refine ⟨fun S hS s hs hd ↦ ?_, fun _ hh ↦ absurd hh (by simp)⟩
    obtain rfl := hempty S hS
    simpa using L₀.nonneg_of_isSumSq hs (by simpa using hd)
  · intro S hS _ x
    obtain rfl := hempty S hS
    simp only [sum_empty, Nat.sub_zero, prod_empty, mul_one, one_mul]
    exact (hBorth _ x).ge
  · intro S hS _
    simp [hempty S hS]
  · intro S hS _
    simp [hempty S hS]

namespace Derives

/-- **Duality with no constraints**: if `𝔼 g ≥ 0` for every degree-`d` pseudo-expectation and
`deg g ≤ d`, then `g ≥ 0` from no hypotheses, in degree `d` and size `‖g‖₁`.

Known; by duality, as the cone of sums of squares is closed [Lau09, Corollary 3.50]; it is also the
case with no constraints of [Mar03, Theorem 3.1]. -/
theorem of_forall_nonneg_pseudoExpectation_empty {d : ℕ} {g : MvPolynomial σ ℝ}
    (hg : g.totalDegree ≤ d) (h : ∀ E : PseudoExpectation σ d, 0 ≤ E g) :
    Derives (∅ : System σ) d 0 (coeffNorm1 g) g :=
  of_isSumSq ∅ (isSumSq_of_forall_nonneg_pseudoExpectation hg h) hg le_rfl

end Derives

end SoS
