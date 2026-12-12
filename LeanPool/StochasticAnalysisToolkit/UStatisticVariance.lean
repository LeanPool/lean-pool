/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.DiscreteMalliavinStein
public import Mathlib.Logic.Function.DependsOn

/-!
# Hoeffding's variance formula for U-statistics

Let `X_1, …, X_n` be independent and identically distributed with values in a finite
set, and `h` a symmetric kernel of order `k`. The U-statistic
`U_n = C(n,k)⁻¹ ∑_{|S| = k} h(X_S)` has variance

`Var(U_n) = C(n,k)⁻¹ ∑_{c=1}^{k} C(k,c) C(n-k,k-c) σ_c²`,

where `σ_c² = Cov(h(X_S), h(X_T))` for any `S, T` of size `k` with `|S ∩ T| = c`
(Hoeffding 1948). The proof has three parts:

* `variance_sum`: `Var(∑ H_S) = ∑_{S,T} Cov(H_S, H_T)`;
* `card_filter_card_inter_eq`: a `k`-set meets exactly `C(k,c) C(n-k,k-c)` of the `k`-sets in
  `c` points;
* exchangeability, `covariance_eq_of_card_inter_eq`: for i.i.d. coordinates and a symmetric
  kernel, `Cov(H_S, H_T)` depends only on `|S ∩ T|`, through a permutation of the coordinates
  (`exists_equiv_map_eq`); and `Cov(H_S, H_T) = 0` when `S ∩ T = ∅`, by independence
  (`expect_mul_eq_of_disjoint`).

The general form `variance_sum_powersetCard` only assumes that the covariances depend on
`|S ∩ T|`, as for subgraph counts in random hypergraphs.

The computations use the finite product weights of `ProbabilityTheory.DiscreteMalliavin`.

## Main results

* `ProbabilityTheory.DiscreteMalliavin.variance_uStatistic`: Hoeffding's variance formula.
* `ProbabilityTheory.DiscreteMalliavin.variance_sum_powersetCard`: the variance of a sum over
  `k`-sets whose covariances depend only on the size of the intersection.
* `ProbabilityTheory.DiscreteMalliavin.covariance_eq_zero_of_disjoint`: functionals of disjoint
  sets of coordinates are uncorrelated.
* `Finset.card_filter_card_inter_eq`, `Finset.exists_equiv_map_eq`: the counting and the
  permutation behind exchangeability.

## References

* W. Hoeffding, *A class of statistics with asymptotically normal distribution*, Ann. Math.
  Statist. 19 (1948), 293–325, doi:10.1214/aoms/1177730196.
-/

@[expose] public section

open Finset hiding expect
open ProbabilityTheory ProbabilityTheory.DiscreteMalliavin

namespace Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A `k`-set meets exactly `C(k,c) C(n-k,k-c)` of the `k`-sets in `c` points. -/
theorem card_filter_card_inter_eq {S : Finset ι} {k : ℕ} (hS : #S = k) (c : ℕ) :
    #{T ∈ powersetCard k (univ : Finset ι) | #(S ∩ T) = c} =
      k.choose c * (Fintype.card ι - k).choose (k - c) := by
  rcases lt_or_ge k c with hkc | hck
  · rw [Nat.choose_eq_zero_of_lt hkc, zero_mul, card_eq_zero, filter_eq_empty_iff]
    intro T _ h
    have := card_le_card (inter_subset_left (s₁ := S) (s₂ := T))
    omega
  subst hS
  rw [← card_powersetCard c S, ← card_compl, ← card_powersetCard (#S - c) Sᶜ,
    ← card_product]
  refine card_nbij' (fun T => (S ∩ T, T \ S)) (fun AB => AB.1 ∪ AB.2) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard, subset_univ, true_and] at hT
    have h1 := card_sdiff_add_card_inter T S
    rw [inter_comm] at h1
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    refine ⟨⟨inter_subset_left, hT.2⟩, fun i hi => mem_compl.2 (mem_sdiff.1 hi).2, ?_⟩
    omega
  · rintro ⟨A, B⟩ hAB
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hAB
    obtain ⟨⟨hA, hAc⟩, hB, hBc⟩ := hAB
    have hdisj : Disjoint A B := disjoint_left.2 fun i hiA hiB => (mem_compl.1 (hB hiB)) (hA hiA)
    have hinter : S ∩ (A ∪ B) = A := by
      ext i
      constructor
      · intro hi
        rcases mem_union.1 (mem_inter.1 hi).2 with h | h
        · exact h
        · exact absurd (mem_inter.1 hi).1 (mem_compl.1 (hB h))
      · intro hi
        exact mem_inter.2 ⟨hA hi, mem_union_left _ hi⟩
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard, subset_univ, true_and]
    refine ⟨?_, by rw [hinter, hAc]⟩
    rw [card_union_of_disjoint hdisj, hAc, hBc]
    omega
  · intro T _
    ext i
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · rintro ⟨A, B⟩ hAB
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hAB
    obtain ⟨⟨hA, -⟩, hB, -⟩ := hAB
    have hB' : ∀ i ∈ B, i ∉ S := fun i hi => mem_compl.1 (hB hi)
    have hA' : ∀ i ∈ A, i ∈ S := fun i hi => hA hi
    simp only [Prod.mk.injEq]
    constructor <;> ext i <;> simp only [mem_inter, mem_union, mem_sdiff] <;>
      constructor <;> grind

/-- The cells of the partition of `ι` by membership in `S` and `T`. -/
private theorem card_cell (S T : Finset ι) (c : Bool × Bool) :
    #{i | (decide (i ∈ S), decide (i ∈ T)) = c} =
      match c with
      | (true, true) => #(S ∩ T)
      | (true, false) => #S - #(S ∩ T)
      | (false, true) => #T - #(S ∩ T)
      | (false, false) => Fintype.card ι - (#S + #T - #(S ∩ T)) := by
  have h1 := card_sdiff_add_card_inter S T
  have h2 := card_sdiff_add_card_inter T S
  have h3 := card_union_add_card_inter S T
  rw [inter_comm] at h2
  rcases c with ⟨_ | _, _ | _⟩ <;> dsimp only
  · rw [show ({i | (decide (i ∈ S), decide (i ∈ T)) = (false, false)} : Finset ι) = (S ∪ T)ᶜ by
      ext i; simp, card_compl]
    omega
  · rw [show ({i | (decide (i ∈ S), decide (i ∈ T)) = (false, true)} : Finset ι) = T \ S by
      ext i; simp [and_comm]]
    omega
  · rw [show ({i | (decide (i ∈ S), decide (i ∈ T)) = (true, false)} : Finset ι) = S \ T by
      ext i; simp]
    omega
  · rw [show ({i | (decide (i ∈ S), decide (i ∈ T)) = (true, true)} : Finset ι) = S ∩ T by
      ext i; simp]

omit [Fintype ι] in
/-- Two pairs of sets with the same sizes and the same size of intersection are related by a
permutation of `ι`. -/
theorem exists_equiv_map_eq [Finite ι] {S T S' T' : Finset ι} (hS : #S = #S') (hT : #T = #T')
    (hST : #(S ∩ T) = #(S' ∩ T')) :
    ∃ e : ι ≃ ι, S.map e.toEmbedding = S' ∧ T.map e.toEmbedding = T' := by
  have := Fintype.ofFinite ι
  let cls : ι → Bool × Bool := fun i => (decide (i ∈ S), decide (i ∈ T))
  let cls' : ι → Bool × Bool := fun i => (decide (i ∈ S'), decide (i ∈ T'))
  have hcard (c : Bool × Bool) :
      Fintype.card {i // cls i = c} = Fintype.card {i // cls' i = c} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [cls, cls']
    rw [card_cell, card_cell, hS, hT, hST]
  let e := Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hcard c)
  have he (j : ι) : cls' j = cls (e.symm j) := by
    have h := Equiv.ofFiberEquiv_map (fun c => Fintype.equivOfCardEq (hcard c)) (e.symm j)
    change cls' (e (e.symm j)) = _ at h
    rwa [e.apply_symm_apply] at h
  refine ⟨e, ?_, ?_⟩ <;> ext j <;> rw [mem_map_equiv]
  · simpa [cls, cls'] using (congrArg Prod.fst (he j)).symm
  · simpa [cls, cls'] using (congrArg Prod.snd (he j)).symm

end Finset

namespace ProbabilityTheory.DiscreteMalliavin

section Covariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  {p : ∀ i, Ω i → ℝ}

variable (p) in
/-- The covariance under the product law. -/
noncomputable def covariance (F G : (∀ i, Ω i) → ℝ) : ℝ :=
  expect p fun x => (F x - expect p F) * (G x - expect p G)

/-- The variance scales quadratically: `Var(c G) = c² Var(G)`. -/
theorem variance_smul (c : ℝ) (G : (∀ i, Ω i) → ℝ) :
    variance p (c • G) = c ^ 2 * variance p G := by
  simp only [DiscreteMalliavin.variance, expect_smul, Pi.smul_apply, smul_eq_mul]
  rw [← expect_const_mul (c ^ 2)]
  exact congrArg (expect p) (funext fun x => by ring)

/-- The variance of a sum is the sum of the covariances. -/
theorem variance_sum {κ : Type*} (s : Finset κ) (H : κ → (∀ i, Ω i) → ℝ) :
    variance p (∑ S ∈ s, H S) = ∑ S ∈ s, ∑ T ∈ s, covariance p (H S) (H T) := by
  have e : (fun x => ((∑ S ∈ s, H S) x - expect p (∑ S ∈ s, H S)) ^ 2) =
      ∑ S ∈ s, ∑ T ∈ s, fun x => (H S x - expect p (H S)) * (H T x - expect p (H T)) := by
    ext x
    simp only [Finset.sum_apply, expect_sum, ← sum_sub_distrib, sq, sum_mul_sum]
  rw [DiscreteMalliavin.variance, e, expect_sum]
  exact sum_congr rfl fun S _ => by rw [expect_sum]; rfl

/-- **Independence**: functionals of disjoint sets of coordinates are uncorrelated. -/
theorem expect_mul_eq_of_disjoint (hp : IsProbWeights p) {S T : Finset ι} (hST : Disjoint S T)
    {F G : (∀ i, Ω i) → ℝ} (hF : DependsOn F (S : Set ι)) (hG : DependsOn G (T : Set ι)) :
    expect p (F * G) = expect p F * expect p G := by
  have hG' : condOut p S G = G := by
    ext x
    rw [condOut_apply]
    calc ∑ y, weight p y * G (S.piecewise y x) = ∑ y, weight p y * G x :=
          sum_congr rfl fun y _ => by
            rw [hG fun i hi => piecewise_eq_of_notMem _ _ _ (disjoint_right.1 hST hi)]
      _ = G x := by rw [← sum_mul, sum_weight hp, one_mul]
  have hF' : condOut p S F = fun _ => expect p F := by
    ext x
    rw [condOut_apply, expect]
    exact sum_congr rfl fun y _ => by rw [hF fun i hi => piecewise_eq_of_mem _ _ _ hi]
  rw [← hG', expect_mul_condOut, hF', hG']
  simp only [expect, Pi.mul_apply, mul_sum]
  exact sum_congr rfl fun x _ => by ring

/-- Functionals of disjoint sets of coordinates have covariance `0`. -/
theorem covariance_eq_zero_of_disjoint (hp : IsProbWeights p) {S T : Finset ι}
    (hST : Disjoint S T) {F G : (∀ i, Ω i) → ℝ} (hF : DependsOn F (S : Set ι))
    (hG : DependsOn G (T : Set ι)) : covariance p F G = 0 := by
  have hc (H : (∀ i, Ω i) → ℝ) : expect p (fun x => H x - expect p H) = 0 := by
    rw [show (fun x => H x - expect p H) = H - fun _ => expect p H from rfl, expect_sub,
      expect_const hp, sub_self]
  have h := expect_mul_eq_of_disjoint hp hST (F := fun x => F x - expect p F)
    (G := fun x => G x - expect p G) (fun _ _ hxy => by simp [hF hxy])
    (fun _ _ hxy => by simp [hG hxy])
  rw [hc, zero_mul] at h
  exact h

end Covariance


section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  {p : ∀ i, Ω i → ℝ}

/-- **Variance of a sum over `k`-sets** whose covariances depend only on the size of the
intersection: `Var(∑_{|S|=k} H_S) = C(n,k) ∑_{c=0}^{k} C(k,c) C(n-k,k-c) σ_c`. -/
theorem variance_sum_powersetCard (k : ℕ) (H : Finset ι → (∀ i, Ω i) → ℝ) (σ : ℕ → ℝ)
    (hcov : ∀ S T, #S = k → #T = k → covariance p (H S) (H T) = σ #(S ∩ T)) :
    variance p (∑ S ∈ powersetCard k univ, H S) =
      (Fintype.card ι).choose k * ∑ c ∈ range (k + 1),
        (k.choose c * (Fintype.card ι - k).choose (k - c) : ℝ) * σ c := by
  rw [variance_sum]
  have inner : ∀ S ∈ powersetCard k (univ : Finset ι),
      ∑ T ∈ powersetCard k univ, covariance p (H S) (H T) =
        ∑ c ∈ range (k + 1), (k.choose c * (Fintype.card ι - k).choose (k - c) : ℝ) * σ c := by
    intro S hS
    have hSk := (mem_powersetCard.1 hS).2
    rw [sum_congr rfl fun T hT => hcov S T hSk (mem_powersetCard.1 hT).2,
      ← sum_fiberwise_of_maps_to (g := fun T => #(S ∩ T)) (t := range (k + 1))
        fun T _ => mem_range.2 (Nat.lt_succ_of_le (hSk ▸ card_le_card inter_subset_left))]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_congr rfl fun T hT => congrArg σ (mem_filter.1 hT).2, sum_const,
      card_filter_card_inter_eq hSk, nsmul_eq_mul]
    push_cast
    ring
  rw [sum_congr rfl inner, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

end General

section UStatistic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω₀ : Type*} [Fintype Ω₀] {q : Ω₀ → ℝ}

/-- The kernel evaluated on the coordinates in `S`: `h(X_S)` for a symmetric kernel `h`, given as
a function of the multiset of values. -/
def uKernel (h : Multiset Ω₀ → ℝ) (S : Finset ι) (x : ι → Ω₀) : ℝ := h (S.val.map x)

/-- Permuting the coordinates preserves the law of i.i.d. coordinates. -/
theorem expect_comp_equiv (e : ι ≃ ι) (F : (ι → Ω₀) → ℝ) :
    expect (fun _ : ι => q) (fun x => F (x ∘ e)) = expect (fun _ : ι => q) F := by
  simp only [expect]
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Ω₀)) _ _ fun x => ?_
  have hx : (Equiv.arrowCongr e.symm (Equiv.refl Ω₀)) x = x ∘ e := by
    ext i
    simp [Equiv.arrowCongr_apply]
  rw [hx]
  congr 1
  simp only [weight, Function.comp_apply]
  exact (e.prod_comp fun i => q (x i)).symm

omit [Fintype ι] [DecidableEq ι] [Fintype Ω₀] in
theorem uKernel_map (h : Multiset Ω₀ → ℝ) (S : Finset ι) (e : ι ≃ ι) (x : ι → Ω₀) :
    uKernel h (S.map e.toEmbedding) x = uKernel h S (x ∘ e) := by
  simp only [uKernel, map_val, Multiset.map_map]
  rfl

theorem covariance_comp_equiv (e : ι ≃ ι) (F G : (ι → Ω₀) → ℝ) :
    covariance (fun _ : ι => q) (fun x => F (x ∘ e)) (fun x => G (x ∘ e)) =
      covariance (fun _ : ι => q) F G := by
  simp only [covariance, expect_comp_equiv]
  exact expect_comp_equiv e fun x => (F x - expect _ F) * (G x - expect _ G)

/-- **Exchangeability**: for i.i.d. coordinates and a symmetric kernel, `Cov(h(X_S), h(X_T))`
depends only on `|S|`, `|T|` and `|S ∩ T|`. -/
theorem covariance_eq_of_card_inter_eq (h : Multiset Ω₀ → ℝ) {S T S' T' : Finset ι}
    (hS : #S = #S') (hT : #T = #T') (hST : #(S ∩ T) = #(S' ∩ T')) :
    covariance (fun _ : ι => q) (uKernel h S) (uKernel h T) =
      covariance (fun _ : ι => q) (uKernel h S') (uKernel h T') := by
  obtain ⟨e, rfl, rfl⟩ := exists_equiv_map_eq hS hT hST
  rw [show uKernel h (S.map e.toEmbedding) = fun x => uKernel h S (x ∘ e) from
      funext (uKernel_map h S e), show uKernel h (T.map e.toEmbedding) = fun x =>
      uKernel h T (x ∘ e) from funext (uKernel_map h T e), covariance_comp_equiv]

variable (ι) in
/-- `σ_c² = Cov(h(X_S), h(X_T))` for `|S| = |T| = k` and `|S ∩ T| = c` (and `0` if there is no
such pair). -/
noncomputable def uSigma (q : Ω₀ → ℝ) (h : Multiset Ω₀ → ℝ) (k c : ℕ) : ℝ :=
  if hc : ∃ ST : Finset ι × Finset ι, #ST.1 = k ∧ #ST.2 = k ∧ #(ST.1 ∩ ST.2) = c then
    covariance (fun _ : ι => q) (uKernel h hc.choose.1) (uKernel h hc.choose.2)
  else 0

theorem covariance_uKernel (h : Multiset Ω₀ → ℝ) {k : ℕ} {S T : Finset ι} (hS : #S = k)
    (hT : #T = k) :
    covariance (fun _ : ι => q) (uKernel h S) (uKernel h T) = uSigma ι q h k #(S ∩ T) := by
  have hc : ∃ ST : Finset ι × Finset ι, #ST.1 = k ∧ #ST.2 = k ∧ #(ST.1 ∩ ST.2) = #(S ∩ T) :=
    ⟨(S, T), hS, hT, rfl⟩
  unfold uSigma
  rw [dite_eq_left_of_eq_true (eq_true hc)]
  obtain ⟨h1, h2, h3⟩ := hc.choose_spec
  exact covariance_eq_of_card_inter_eq h (hS.trans h1.symm) (hT.trans h2.symm) h3.symm

theorem uSigma_zero (hq : IsProbWeights fun _ : ι => q) (h : Multiset Ω₀ → ℝ) (k : ℕ) :
    uSigma ι q h k 0 = 0 := by
  rw [uSigma]
  split_ifs with hc
  · refine covariance_eq_zero_of_disjoint hq (disjoint_iff_inter_eq_empty.2
      (card_eq_zero.1 hc.choose_spec.2.2)) ?_ ?_ <;>
    · intro x y hxy
      exact congrArg h (Multiset.map_congr rfl fun i hi => hxy i hi)
  · rfl

/-- **Hoeffding's variance formula** for the U-statistic `U_n = C(n,k)⁻¹ ∑_{|S|=k} h(X_S)` of
`n` i.i.d. coordinates with a symmetric kernel of order `k ≤ n`:
`Var(U_n) = C(n,k)⁻¹ ∑_{c=1}^{k} C(k,c) C(n-k,k-c) σ_c²`. -/
theorem variance_uStatistic (hq : IsProbWeights fun _ : ι => q) (h : Multiset Ω₀ → ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    variance (fun _ : ι => q)
        (((Fintype.card ι).choose k : ℝ)⁻¹ • ∑ S ∈ powersetCard k univ, uKernel h S) =
      ((Fintype.card ι).choose k : ℝ)⁻¹ * ∑ c ∈ Icc 1 k,
        (k.choose c * (Fintype.card ι - k).choose (k - c) : ℝ) * uSigma ι q h k c := by
  have hn : ((Fintype.card ι).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk).ne'
  rw [variance_smul,
    variance_sum_powersetCard k (uKernel h) (uSigma ι q h k)
      fun S T hS hT => covariance_uKernel h hS hT,
    range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos k), uSigma_zero hq, mul_zero, zero_add]
  rw [show Ico (0 + 1) (k + 1) = Icc 1 k from rfl]
  field_simp

end UStatistic

end ProbabilityTheory.DiscreteMalliavin
