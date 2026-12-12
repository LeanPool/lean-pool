/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.DiscreteMalliavin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Hoeffding decomposition and spectral theory of the discrete number operator

Continuation of `LeanPool.StochasticAnalysisToolkit.DiscreteMalliavin`: on a finite product of
finite probability spaces, every functional splits into its Hoeffding (chaos) components, on
which the gradient and the number operator act diagonally.

## Main results

* `ProbabilityTheory.DiscreteMalliavin.sum_hoeffding`: the Hoeffding decomposition
  `F = ∑_S π_S F`, with `grad_hoeffding` (`D_a π_S = π_S` if `a ∈ S`, `0` otherwise) and the
  orthogonality `expect_hoeffding_mul_hoeffding`; `expect_mul_eq_sum_hoeffding` is the Parseval
  identity.
* `ProbabilityTheory.DiscreteMalliavin.variance_eq_sum_hoeffding` and `sum_expect_grad_sq`:
  `Var F = ∑_{S ≠ ∅} E[(π_S F)²]` and `∑ a, E[(D_a F)²] = ∑_S |S| E[(π_S F)²]`, whose comparison
  is the Efron–Stein inequality.
* `ProbabilityTheory.DiscreteMalliavin.numberOp_hoeffding`, `numberOp_chaos`, `sum_chaos` and
  `numberOp_eq_iff_chaos`: `L π_S = -|S| π_S`, and the eigenspace of `L` for `-k` is exactly the
  `k`-th chaos.
* `ProbabilityTheory.DiscreteMalliavin.variance_eq_of_numberOp_eq`: on the `k`-th chaos,
  `Var F = (1/k) ∑ a, E[(D_a F)²]`.
* `ProbabilityTheory.DiscreteMalliavin.carreDuChamp_apply` and `expect_carreDuChamp`: the carré du
  champ `Γ(F, G)` as a sum of squared differences, and `E[Γ(F, G)] = ∑ a, E[D_a F * D_a G]`.
* `ProbabilityTheory.DiscreteMalliavin.numberOp_pseudoInv` and `covariance_eq`: the
  pseudo-inverse of `L` and the covariance representation
  `Cov(F, G) = ∑ a, E[D_a F * D_a (-L⁻¹ G)]`.

## References

* L. Decreusefond and H. Halconruy, *Malliavin and Dirichlet structures for independent random
  variables*, Stochastic Process. Appl. 129 (2019) 2611–2653, doi:10.1016/j.spa.2018.07.019.
* C. Döbler, *New bounds for normal approximation on product spaces with applications to
  monochromatic edges, random sums and an infinite de Jong CLT*, arXiv:2403.14334, equations
  (10)–(11) and Propositions 2.9 and 2.13.
* W. Hoeffding, *A class of statistics with asymptotically normal distribution*,
  Ann. Math. Statist. 19 (1948) 293–325, doi:10.1214/aoms/1177730196.
* B. Efron and C. Stein, *The jackknife estimate of variance*, Ann. Statist. 9 (1981) 586–596,
  doi:10.1214/aos/1176345462.
-/

@[expose] public section

open Finset

namespace ProbabilityTheory.DiscreteMalliavin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
variable {p : ∀ i, Ω i → ℝ}

/-! ### The Hoeffding (chaos) decomposition -/

theorem hoeffding_apply (S : Finset ι) (F : (∀ i, Ω i) → ℝ) :
    hoeffding p S F = ∑ T ∈ S.powerset, (-1 : ℝ) ^ #(S \ T) • condOut p Tᶜ F := by
  simp [hoeffding]

theorem hoeffding_empty (F : (∀ i, Ω i) → ℝ) :
    hoeffding p ∅ F = fun _ => expect p F := by
  simp [hoeffding_apply, condOut_univ]

/-- `π_S F` does not depend on the coordinates outside `S`. -/
theorem condOut_hoeffding_of_notMem (hp : IsProbWeights p) {a : ι} {S : Finset ι} (ha : a ∉ S)
    (F : (∀ i, Ω i) → ℝ) : condOut p {a} (hoeffding p S F) = hoeffding p S F := by
  simp only [hoeffding_apply, map_sum, map_smul, condOut_condOut hp]
  exact sum_congr rfl fun T hT => by
    rw [singleton_union, insert_eq_of_mem (mem_compl.2 fun h => ha (mem_powerset.1 hT h))]

/-- `π_S F` is degenerate in each coordinate of `S`: `E[π_S F | X_b, b ≠ a] = 0` for `a ∈ S`. -/
theorem condOut_hoeffding_of_mem (hp : IsProbWeights p) {a : ι} {S : Finset ι} (ha : a ∈ S)
    (F : (∀ i, Ω i) → ℝ) : condOut p {a} (hoeffding p S F) = 0 := by
  simp only [hoeffding_apply, map_sum, map_smul, condOut_condOut hp]
  rw [← insert_erase ha, sum_powerset_insert (notMem_erase a S), ← sum_add_distrib]
  refine sum_eq_zero fun T hT => ?_
  have haT : a ∉ T := fun h => notMem_erase a S (mem_powerset.1 hT h)
  have h1 : ({a} : Finset ι) ∪ Tᶜ = Tᶜ := by
    rw [singleton_union, insert_eq_of_mem (mem_compl.2 haT)]
  have h2 : ({a} : Finset ι) ∪ (insert a T)ᶜ = Tᶜ := by
    ext i
    by_cases h : i = a <;> simp [h, haT]
  have h3 : a ∉ S.erase a \ T := fun h => notMem_erase a S (mem_sdiff.1 h).1
  rw [h1, h2, insert_sdiff_of_notMem _ haT, card_insert_of_notMem h3, insert_sdiff_insert,
    sdiff_insert_of_notMem (notMem_erase a S), pow_succ, mul_neg_one, neg_smul, neg_add_cancel]

/-- `D_a π_S = π_S` if `a ∈ S` and `0` otherwise. -/
theorem grad_hoeffding (hp : IsProbWeights p) (a : ι) (S : Finset ι) (F : (∀ i, Ω i) → ℝ) :
    grad p a (hoeffding p S F) = if a ∈ S then hoeffding p S F else 0 := by
  split_ifs with ha <;>
    simp [grad_apply, condOut_hoeffding_of_mem hp, condOut_hoeffding_of_notMem hp, ha]

/-- The Hoeffding projections commute with the gradient. -/
theorem hoeffding_grad (hp : IsProbWeights p) (a : ι) (S : Finset ι) (F : (∀ i, Ω i) → ℝ) :
    hoeffding p S (grad p a F) = grad p a (hoeffding p S F) := by
  simp only [hoeffding_apply, grad_apply, map_sub, map_sum, map_smul, condOut_comm hp _ {a},
    smul_sub, sum_sub_distrib]

/-- **Hoeffding decomposition**: `F = ∑_S π_S F`. -/
theorem sum_hoeffding (hp : IsProbWeights p) (F : (∀ i, Ω i) → ℝ) :
    ∑ S, hoeffding p S F = F := by
  simp only [hoeffding_apply]
  rw [← powerset_univ, sum_powerset_sum_powerset_neg_one_pow (R := ℝ) univ
    (fun T => condOut p Tᶜ F), compl_univ, condOut_empty hp]

/-- **Orthogonality** of the Hoeffding components. -/
theorem expect_hoeffding_mul_hoeffding (hp : IsProbWeights p) {S T : Finset ι} (hST : S ≠ T)
    (F G : (∀ i, Ω i) → ℝ) : expect p (hoeffding p S F * hoeffding p T G) = 0 := by
  have key : ∀ {S T : Finset ι} {a : ι}, a ∈ S → a ∉ T → ∀ F G : (∀ i, Ω i) → ℝ,
      expect p (hoeffding p S F * hoeffding p T G) = 0 := by
    intro S T a haS haT F G
    rw [← condOut_hoeffding_of_notMem hp haT, expect_mul_condOut,
      condOut_hoeffding_of_mem hp haS, zero_mul]
    simp [expect]
  by_cases h : S ⊆ T
  · obtain ⟨a, haT, haS⟩ := not_subset.1 fun h' => hST (subset_antisymm h h')
    rw [mul_comm]
    exact key haT haS G F
  · obtain ⟨a, haS, haT⟩ := not_subset.1 h
    exact key haS haT F G

/-- **Parseval identity** for the Hoeffding decomposition. -/
theorem expect_mul_eq_sum_hoeffding (hp : IsProbWeights p) (F G : (∀ i, Ω i) → ℝ) :
    expect p (F * G) = ∑ S, expect p (hoeffding p S F * hoeffding p S G) := by
  conv_lhs => rw [← sum_hoeffding hp F, ← sum_hoeffding hp G]
  rw [sum_mul_sum, expect_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [expect_sum, sum_eq_single S (fun T _ hT => expect_hoeffding_mul_hoeffding hp
    (Ne.symm hT) F G) (fun h => absurd (mem_univ S) h)]

theorem variance_eq (hp : IsProbWeights p) (F : (∀ i, Ω i) → ℝ) :
    variance p F = expect p (F * F) - expect p F ^ 2 := by
  have h : (fun x => (F x - expect p F) ^ 2) =
      F * F - (2 * expect p F) • F + fun _ => expect p F ^ 2 := by
    ext; simp; ring
  rw [variance, h, expect_add, expect_sub, expect_smul, expect_const hp]
  ring

/-- The variance is the sum of the energies of the non-constant Hoeffding components. -/
theorem variance_eq_sum_hoeffding (hp : IsProbWeights p) (F : (∀ i, Ω i) → ℝ) :
    variance p F = ∑ S ∈ univ.erase ∅, expect p (hoeffding p S F * hoeffding p S F) := by
  rw [variance_eq hp, expect_mul_eq_sum_hoeffding hp, ← add_sum_erase _ _ (mem_univ ∅),
    hoeffding_empty]
  simp only [Pi.mul_def, expect_const hp]
  ring

/-- `∑ a, E[(D_a F)^2] = ∑_S |S| E[(π_S F)^2]`. -/
theorem sum_expect_grad_sq (hp : IsProbWeights p) (F : (∀ i, Ω i) → ℝ) :
    ∑ a, expect p (grad p a F * grad p a F) =
      ∑ S, (#S : ℝ) * expect p (hoeffding p S F * hoeffding p S F) := by
  simp only [expect_mul_eq_sum_hoeffding hp (grad p _ F), hoeffding_grad hp, grad_hoeffding hp]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have (a : ι) : expect p ((if a ∈ S then hoeffding p S F else 0) *
      if a ∈ S then hoeffding p S F else 0) =
      if a ∈ S then expect p (hoeffding p S F * hoeffding p S F) else 0 := by
    split_ifs <;> simp [expect]
  simp only [this, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]

/-- The number operator acts as `-|S|` on the `S`-component: `L π_S = -|S| π_S`. -/
theorem numberOp_hoeffding (hp : IsProbWeights p) (S : Finset ι) (F : (∀ i, Ω i) → ℝ) :
    numberOp p (hoeffding p S F) = -((#S : ℝ) • hoeffding p S F) := by
  simp only [numberOp_apply, grad_hoeffding hp, sum_ite_mem, univ_inter, sum_const,
    Nat.cast_smul_eq_nsmul]

theorem chaos_apply (n : ℕ) (F : (∀ i, Ω i) → ℝ) :
    chaos p n F = ∑ S with #S = n, hoeffding p S F := by
  simp [chaos, LinearMap.sum_apply]

/-- The number operator acts as `-n` on the `n`-th chaos. -/
theorem numberOp_chaos (hp : IsProbWeights p) (n : ℕ) (F : (∀ i, Ω i) → ℝ) :
    numberOp p (chaos p n F) = -((n : ℝ) • chaos p n F) := by
  simp only [chaos_apply, map_sum, numberOp_hoeffding hp, smul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun S hS => by rw [(mem_filter.1 hS).2]

/-- **Chaos decomposition**: `F = ∑_{n ≤ |ι|} π_n F`. -/
theorem sum_chaos (hp : IsProbWeights p) (F : (∀ i, Ω i) → ℝ) :
    ∑ n ∈ range (Fintype.card ι + 1), chaos p n F = F := by
  conv_rhs => rw [← sum_hoeffding hp F]
  simp only [chaos_apply]
  exact sum_fiberwise_of_maps_to (fun S _ => mem_range.2 (Nat.lt_succ_of_le (card_le_univ S))) _

theorem expect_grad (hp : IsProbWeights p) (a : ι) (F : (∀ i, Ω i) → ℝ) :
    expect p (grad p a F) = 0 := by
  rw [grad_apply, expect_sub, expect_condOut hp, sub_self]

theorem expect_numberOp (hp : IsProbWeights p) (F : (∀ i, Ω i) → ℝ) :
    expect p (numberOp p F) = 0 := by
  simp [numberOp_apply, expect_neg, expect_sum, expect_grad hp]

theorem hoeffding_numberOp (hp : IsProbWeights p) (S : Finset ι) (F : (∀ i, Ω i) → ℝ) :
    hoeffding p S (numberOp p F) = numberOp p (hoeffding p S F) := by
  simp only [numberOp_apply, map_neg, map_sum, hoeffding_grad hp]

/-- **Spectral decomposition**: the
eigenspace `ker (L + k)` of the number operator is exactly the `k`-th chaos. -/
theorem numberOp_eq_iff_chaos (hp : IsProbWeights p) (k : ℕ) (F : (∀ i, Ω i) → ℝ) :
    numberOp p F = -((k : ℝ) • F) ↔ chaos p k F = F := by
  constructor
  · intro h
    rw [chaos_apply, sum_filter]
    conv_rhs => rw [← sum_hoeffding hp F]
    refine sum_congr rfl fun S _ => ?_
    split_ifs with hS
    · rfl
    · have h1 := hoeffding_numberOp hp S F
      rw [h, map_neg, map_smul, numberOp_hoeffding hp, neg_inj, ← sub_eq_zero, ← sub_smul,
        smul_eq_zero, sub_eq_zero] at h1
      exact (h1.resolve_left fun h => hS (mod_cast h.symm)).symm
  · intro h
    rw [← h, numberOp_chaos hp]

/-- Variance on a chaos: on the `k`-th chaos (`k ≥ 1`),
`Var F = (1/k) ∑ a, E[(D_a F)^2]`. -/
theorem variance_eq_of_numberOp_eq (hp : IsProbWeights p) {k : ℕ} (hk : 1 ≤ k)
    {F : (∀ i, Ω i) → ℝ} (hF : numberOp p F = -((k : ℝ) • F)) :
    variance p F = (1 / k) * ∑ a, expect p (grad p a F * grad p a F) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hE : expect p F = 0 := by
    simpa [hF, expect_neg, expect_smul, hk'] using expect_numberOp hp F
  rw [← neg_expect_mul_numberOp hp, hF]
  simp only [mul_neg, expect_neg, neg_neg, mul_smul_comm, expect_smul]
  rw [variance_eq hp, hE]
  field_simp
  ring

variable (p) in
/-- The carré du champ operator `Γ(F, G) = ½ (L(F G) - F L G - G L F)` (Definition 2.2.19). -/
noncomputable def carreDuChamp (F G : (∀ i, Ω i) → ℝ) : (∀ i, Ω i) → ℝ :=
  (1 / 2 : ℝ) • (numberOp p (F * G) - F * numberOp p G - G * numberOp p F)

/-- The carré du champ in terms of the difference operator:
`Γ(F, G)(x) = ½ ∑ a, ∑ y, p a y (F x - F x^{a ← y}) (G x - G x^{a ← y})`. -/
theorem carreDuChamp_apply (hp : IsProbWeights p) (F G : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    carreDuChamp p F G x = (1 / 2) * ∑ a, ∑ y, p a y *
      ((F x - F (Function.update x a y)) * (G x - G (Function.update x a y))) := by
  have key : ∀ a, ∑ y, p a y * ((F x - F (Function.update x a y)) *
      (G x - G (Function.update x a y))) = condOut p {a} (F * G) x - F x * condOut p {a} G x
        - G x * condOut p {a} F x + F x * G x := by
    intro a
    simp only [condOut_singleton hp, Pi.mul_apply, mul_sum]
    have h1 : F x * G x = ∑ y, p a y * (F x * G x) := by rw [← sum_mul, hp.sum_eq_one, one_mul]
    rw [h1, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  simp only [key, carreDuChamp, numberOp_apply, grad_apply, Pi.smul_apply, Pi.sub_apply,
    Pi.mul_apply, Pi.neg_apply, Finset.sum_apply, smul_eq_mul, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul, Pi.natCast_apply]
  ring

/-- The gradient in terms of the difference operator:
`D_a F (x) = ∑ y, p a y (F x - F x^{a ← y})`. -/
theorem grad_apply_eq_sum (hp : IsProbWeights p) (a : ι) (F : (∀ i, Ω i) → ℝ)
    (x : ∀ i, Ω i) : grad p a F x = ∑ y, p a y * (F x - F (Function.update x a y)) := by
  simp only [grad_apply, Pi.sub_apply, condOut_singleton hp, mul_sub, sum_sub_distrib, ← sum_mul,
    hp.sum_eq_one, one_mul]

/-- The Dirichlet form: `E[Γ(F, G)] = ∑ a, E[D_a F * D_a G]` (integration by parts II). -/
theorem expect_carreDuChamp (hp : IsProbWeights p) (F G : (∀ i, Ω i) → ℝ) :
    expect p (carreDuChamp p F G) = ∑ a, expect p (grad p a F * grad p a G) := by
  have h := neg_expect_mul_numberOp hp G F
  simp only [mul_comm (grad p _ G)] at h
  rw [carreDuChamp, expect_smul, expect_sub, expect_sub, expect_numberOp hp]
  linarith [neg_expect_mul_numberOp hp F G]

variable (p) in
/-- The pseudo-inverse of the number operator, `L⁻¹ = -∑_{S ≠ ∅} |S|⁻¹ π_S`. -/
noncomputable def pseudoInv : ((∀ i, Ω i) → ℝ) →ₗ[ℝ] ((∀ i, Ω i) → ℝ) :=
  -∑ S ∈ univ.erase ∅, ((#S : ℝ)⁻¹) • hoeffding p S

/-- `L L⁻¹ G = G - E[G]`: `L⁻¹` inverts `L` on the centred functionals. -/
theorem numberOp_pseudoInv (hp : IsProbWeights p) (G : (∀ i, Ω i) → ℝ) :
    numberOp p (pseudoInv p G) = G - fun _ => expect p G := by
  have h : pseudoInv p G = -∑ S ∈ univ.erase ∅, ((#S : ℝ)⁻¹) • hoeffding p S G := by
    simp [pseudoInv, LinearMap.sum_apply]
  rw [h, map_neg, map_sum]
  simp only [map_smul, numberOp_hoeffding hp, smul_neg, smul_smul, sum_neg_distrib, neg_neg]
  rw [sum_congr rfl fun S hS => by
    rw [inv_mul_cancel₀ (by simpa using ne_of_mem_erase hS), one_smul], ← hoeffding_empty,
    eq_sub_iff_add_eq, sum_erase_add _ _ (mem_univ _), sum_hoeffding hp]

/-- **Covariance representation**:
`Cov(F, G) = ∑ a, E[D_a F * D_a (-L⁻¹ G)]`. -/
theorem covariance_eq (hp : IsProbWeights p) (F G : (∀ i, Ω i) → ℝ) :
    expect p (F * G) - expect p F * expect p G =
      ∑ a, expect p (grad p a F * grad p a (-pseudoInv p G)) := by
  have h : expect p (F * G) - expect p F * expect p G =
      expect p (F * numberOp p (pseudoInv p G)) := by
    rw [numberOp_pseudoInv hp, mul_sub, expect_sub]
    simp only [expect, Pi.mul_apply, sum_mul]
    exact congr_arg _ (sum_congr rfl fun x _ => by ring)
  rw [h, ← neg_neg (expect p _), neg_expect_mul_numberOp hp]
  simp only [map_neg, mul_neg, expect_neg, sum_neg_distrib]

/-- The quadratic form of `L` in the Hoeffding basis:
`E[F * (L + η) G] = ∑_S (η - |S|) E[π_S F * π_S G]`. -/
theorem expect_mul_numberOp_add_smul (hp : IsProbWeights p) (η : ℝ) (F G : (∀ i, Ω i) → ℝ) :
    expect p (F * (numberOp p G + η • G)) =
      ∑ S, (η - #S) * expect p (hoeffding p S F * hoeffding p S G) := by
  rw [expect_mul_eq_sum_hoeffding hp]
  refine sum_congr rfl fun S _ => ?_
  rw [map_add, hoeffding_numberOp hp, numberOp_hoeffding hp, map_smul, mul_add, mul_neg,
    mul_smul_comm, mul_smul_comm, expect_add, expect_neg, expect_smul, expect_smul]
  ring

end ProbabilityTheory.DiscreteMalliavin
