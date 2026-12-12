/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.DiscreteMalliavin
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hoeffding decomposition and discrete Malliavin calculus on a product probability space

The discrete Malliavin calculus of `LeanPool.StochasticAnalysisToolkit.DiscreteMalliavin` is
stated for finitely many *finite-valued* independent variables. Here the variables `X_i` take
values in arbitrary measurable spaces `Ω i`, with law `P = Measure.pi μ`, and the functionals
are bounded and measurable (`ProductMalliavin.BddMeasurable`).

* `condOn μ S F x = ∫ F (S.piecewise y x) dP(y)` integrates out the coordinates in `S`: it is
  `E[F | X_j, j ∉ S]`. The key fact is that splicing two independent samples along `S` gives a
  sample (`measurePreserving_piecewise`). Hence `condOn_condOn` (`E_S ∘ E_T = E_{S ∪ T}`),
  `integral_condOn` and the product rule `condOn_mul_of_invariant`.
* `grad μ a F = F - condOn μ {a} F` is the gradient `D_a F`, `numberOp μ F = ∑_a D_a F` the
  number operator `L` (with the sign convention making it non-negative), and
  `hoeffding μ S F = ∑_{T ⊆ S} (-1)^{|S \ T|} E[F | X_T]` the Hoeffding component of `F` on `S`.

## Main results

* `ProbabilityTheory.ProductMalliavin.sum_hoeffding`: the Hoeffding decomposition
  `F = ∑_S π_S F`.
* `ProbabilityTheory.ProductMalliavin.grad_hoeffding`: `D_a π_S F = 1_{a ∈ S} π_S F`, and
  `numberOp_hoeffding`: `L π_S F = |S| π_S F`.
* `ProbabilityTheory.ProductMalliavin.integral_hoeffding_mul_hoeffding`: orthogonality of the
  components, and `integral_mul_eq_sum_hoeffding`, the Parseval identity.
* `ProbabilityTheory.ProductMalliavin.covariance_eq_sum_hoeffding`:
  `E[FG] - E[F]E[G] = ∑_{S ≠ ∅} E[π_S F π_S G]`.

Tau Ceti's `TauCeti.Probability.efronStein` proves the Efron–Stein inequality on the same
product spaces, with a different method; the decomposition here gives the exact variance.

## References

* W. Hoeffding, *A class of statistics with asymptotically normal distribution*, Ann. Math.
  Statist. 19 (1948), 293–325, doi:10.1214/aoms/1177730196. The decomposition for
  U-statistics is the precursor to the general independent-input decomposition.
* B. Efron and C. Stein, *The jackknife estimate of variance*, Ann. Statist. 9 (1981), 586–596,
  doi:10.1214/aos/1176345462. The Decomposition Lemma in §2 gives the independent-input
  decomposition. Polarizing its variance identity gives the covariance formula above.
* L. Decreusefond and H. Halconruy, *Malliavin and Dirichlet structures for independent random
  variables*, Stochastic Process. Appl. 129 (2019) 2611–2653, doi:10.1016/j.spa.2018.07.019.
-/

@[expose] public section

open MeasureTheory Finset

namespace ProbabilityTheory.ProductMalliavin

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-! ### Bounded measurable functionals -/

/-- `F` is measurable and bounded. -/
def BddMeasurable (F : (∀ i, Ω i) → ℝ) : Prop := Measurable F ∧ ∃ C, ∀ x, |F x| ≤ C

namespace BddMeasurable

variable {F G : (∀ i, Ω i) → ℝ}

theorem integrable {ν : Measure (∀ i, Ω i)} [IsFiniteMeasure ν] (hF : BddMeasurable F) :
    Integrable F ν := by
  obtain ⟨hm, C, hC⟩ := hF
  exact Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

theorem const (c : ℝ) : BddMeasurable (fun _ : ∀ i, Ω i => c) :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem add (hF : BddMeasurable F) (hG : BddMeasurable G) : BddMeasurable (F + G) := by
  obtain ⟨hFm, C, hC⟩ := hF
  obtain ⟨hGm, D, hD⟩ := hG
  exact ⟨hFm.add hGm, C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem neg (hF : BddMeasurable F) : BddMeasurable (-F) := by
  obtain ⟨hFm, C, hC⟩ := hF
  exact ⟨hFm.neg, C, fun x => by simpa using hC x⟩

theorem sub (hF : BddMeasurable F) (hG : BddMeasurable G) : BddMeasurable (F - G) := by
  simpa [sub_eq_add_neg] using hF.add hG.neg

theorem mul (hF : BddMeasurable F) (hG : BddMeasurable G) : BddMeasurable (F * G) := by
  obtain ⟨hFm, C, hC⟩ := hF
  obtain ⟨hGm, D, hD⟩ := hG
  refine ⟨hFm.mul hGm, C * D, fun x => ?_⟩
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

theorem smul (c : ℝ) (hF : BddMeasurable F) : BddMeasurable (c • F) := by
  have := (const c).mul hF
  simpa [Pi.smul_def, Pi.mul_def] using this

theorem sum {κ : Type*} (s : Finset κ) {F : κ → (∀ i, Ω i) → ℝ}
    (hF : ∀ k ∈ s, BddMeasurable (F k)) : BddMeasurable (∑ k ∈ s, F k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨measurable_const, 0, fun _ => by simp⟩
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (hF a (mem_insert_self a s)).add (ih fun k hk => hF k (mem_insert_of_mem hk))

end BddMeasurable

variable [Fintype ι] [DecidableEq ι] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

/-! ### Splicing two samples -/

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_piecewise_pair (S : Finset ι) [∀ i, Decidable (i ∈ S)] :
    Measurable fun p : (∀ i, Ω i) × (∀ i, Ω i) => S.piecewise p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ S
  · simp only [piecewise_eq_of_mem _ _ _ hi]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [piecewise_eq_of_notMem _ _ _ hi]
    exact (measurable_pi_apply i).comp measurable_snd

omit [DecidableEq ι] in
/-- **Splicing preserves the law**: reading the coordinates in `S` from one sample and the
others from an independent sample gives a sample. -/
theorem measurePreserving_piecewise (S : Finset ι) [∀ i, Decidable (i ∈ S)] :
    MeasurePreserving (fun p : (∀ i, Ω i) × (∀ i, Ω i) => S.piecewise p.1 p.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  refine ⟨measurable_piecewise_pair S, (Measure.pi_eq fun s hs => ?_).symm⟩
  have hpre : (fun p : (∀ i, Ω i) × (∀ i, Ω i) => S.piecewise p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i => if i ∈ S then s i else Set.univ) ×ˢ
        (Set.univ.pi fun i => if i ∈ S then Set.univ else s i) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> have := h i <;> by_cases hi : i ∈ S <;>
        simp_all [piecewise_eq_of_mem, piecewise_eq_of_notMem]
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i ∈ S
      · simpa [hi, piecewise_eq_of_mem] using h1 i
      · simpa [hi, piecewise_eq_of_notMem] using h2 i
  have hm1 : MeasurableSet (Set.univ.pi fun i => if i ∈ S then s i else Set.univ) :=
    MeasurableSet.univ_pi fun i => by split_ifs; exacts [hs i, MeasurableSet.univ]
  have hm2 : MeasurableSet (Set.univ.pi fun i => if i ∈ S then Set.univ else s i) :=
    MeasurableSet.univ_pi fun i => by split_ifs; exacts [MeasurableSet.univ, hs i]
  rw [Measure.map_apply (measurable_piecewise_pair S) (MeasurableSet.univ_pi hs), hpre,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

omit [DecidableEq ι] in
/-- Integrating an integrable function of a spliced pair of independent samples. -/
theorem integral_integral_piecewise (S : Finset ι) [∀ i, Decidable (i ∈ S)]
    {G : (∀ i, Ω i) → ℝ} (hG : Integrable G (Measure.pi μ)) :
    ∫ x, ∫ y, G (S.piecewise y x) ∂Measure.pi μ ∂Measure.pi μ = ∫ x, G x ∂Measure.pi μ := by
  have hmp := (measurePreserving_piecewise μ S).comp
    (Measure.measurePreserving_swap (μ := Measure.pi μ) (ν := Measure.pi μ))
  have hint : Integrable (fun p : (∀ i, Ω i) × (∀ i, Ω i) => G (S.piecewise p.2 p.1))
      ((Measure.pi μ).prod (Measure.pi μ)) :=
    hmp.integrable_comp_of_integrable hG
  rw [← integral_prod _ hint]
  conv_rhs => rw [← hmp.map_eq]
  exact (integral_map hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ hG.aestronglyMeasurable)).symm

/-! ### Integrating out coordinates -/

/-- `condOn μ S F x = ∫ F (S.piecewise y x) dP(y)` integrates out the coordinates in `S`. It is
the conditional expectation of `F` given the coordinates outside `S`. -/
noncomputable def condOn (S : Finset ι) (F : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) : ℝ :=
  ∫ y, F (S.piecewise y x) ∂Measure.pi μ

variable {μ}

omit [Fintype ι] in
theorem BddMeasurable.comp_piecewise {F : (∀ i, Ω i) → ℝ} (hF : BddMeasurable F)
    (S : Finset ι) (x : ∀ i, Ω i) : BddMeasurable fun y => F (S.piecewise y x) := by
  obtain ⟨hm, C, hC⟩ := hF
  exact ⟨hm.comp ((measurable_piecewise_pair S).comp (measurable_id.prodMk measurable_const)),
    C, fun _ => hC _⟩

omit [∀ i, IsProbabilityMeasure (μ i)] in
variable [∀ i, IsFiniteMeasure (μ i)] in
theorem BddMeasurable.condOn {F : (∀ i, Ω i) → ℝ} (hF : BddMeasurable F) (S : Finset ι) :
    BddMeasurable (condOn μ S F) := by
  obtain ⟨hm, C, hC⟩ := hF
  refine ⟨?_, C * (Measure.pi μ).real Set.univ, fun x => ?_⟩
  · have hs : StronglyMeasurable fun p : (∀ i, Ω i) × (∀ i, Ω i) => F (S.piecewise p.2 p.1) :=
      (hm.comp ((measurable_piecewise_pair S).comp measurable_swap)).stronglyMeasurable
    exact (hs.integral_prod_right' (ν := Measure.pi μ)).measurable
  · have := norm_integral_le_of_norm_le_const (μ := Measure.pi μ)
      (f := fun y => F (S.piecewise y x)) (C := C) (Filter.Eventually.of_forall fun _ => hC _)
    exact this

theorem condOn_empty (F : (∀ i, Ω i) → ℝ) : condOn μ ∅ F = F := by
  ext x
  simp [condOn]

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem condOn_univ (F : (∀ i, Ω i) → ℝ) :
    condOn μ univ F = fun _ => ∫ y, F y ∂Measure.pi μ := by
  ext x
  simp [condOn]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- `E_S F` does not depend on the coordinates in `S`. -/
theorem condOn_piecewise (S : Finset ι) (F : (∀ i, Ω i) → ℝ) (x y : ∀ i, Ω i) :
    condOn μ S F (S.piecewise y x) = condOn μ S F x := by
  simp [condOn]

theorem integral_condOn {F : (∀ i, Ω i) → ℝ} (hF : BddMeasurable F) (S : Finset ι) :
    ∫ x, condOn μ S F x ∂Measure.pi μ = ∫ x, F x ∂Measure.pi μ :=
  integral_integral_piecewise μ S hF.integrable

/-- `E_S ∘ E_T = E_{S ∪ T}`. -/
theorem condOn_condOn {F : (∀ i, Ω i) → ℝ} (hF : BddMeasurable F) (S T : Finset ι) :
    condOn μ S (condOn μ T F) = condOn μ (S ∪ T) F := by
  ext x
  have h : ∀ y z : ∀ i, Ω i,
      T.piecewise z (S.piecewise y x) = (S ∪ T).piecewise (T.piecewise z y) x := by
    intro y z
    ext i
    by_cases hT : i ∈ T
    · simp [hT]
    · by_cases hS : i ∈ S <;> simp [hT, hS]
  simp only [condOn, h]
  exact integral_integral_piecewise μ T (hF.comp_piecewise (S ∪ T) x).integrable

theorem condOn_comm {F : (∀ i, Ω i) → ℝ} (hF : BddMeasurable F) (S T : Finset ι) :
    condOn μ S (condOn μ T F) = condOn μ T (condOn μ S F) := by
  rw [condOn_condOn hF, condOn_condOn hF, union_comm]

omit [∀ i, IsProbabilityMeasure (μ i)] in
variable [∀ i, IsFiniteMeasure (μ i)] in
theorem condOn_add {F G : (∀ i, Ω i) → ℝ} (hF : BddMeasurable F) (hG : BddMeasurable G)
    (S : Finset ι) : condOn μ S (F + G) = condOn μ S F + condOn μ S G := by
  ext x
  exact integral_add (hF.comp_piecewise S x).integrable (hG.comp_piecewise S x).integrable

omit [∀ i, IsProbabilityMeasure (μ i)] in
variable [∀ i, IsFiniteMeasure (μ i)] in
theorem condOn_sub {F G : (∀ i, Ω i) → ℝ} (hF : BddMeasurable F) (hG : BddMeasurable G)
    (S : Finset ι) : condOn μ S (F - G) = condOn μ S F - condOn μ S G := by
  ext x
  exact integral_sub (hF.comp_piecewise S x).integrable (hG.comp_piecewise S x).integrable

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem condOn_smul (c : ℝ) (F : (∀ i, Ω i) → ℝ) (S : Finset ι) :
    condOn μ S (c • F) = c • condOn μ S F := by
  ext x
  exact integral_smul c _

omit [∀ i, IsProbabilityMeasure (μ i)] in
variable [∀ i, IsFiniteMeasure (μ i)] in
theorem condOn_sum {κ : Type*} (s : Finset κ) {F : κ → (∀ i, Ω i) → ℝ}
    (hF : ∀ k ∈ s, BddMeasurable (F k)) (S : Finset ι) :
    condOn μ S (∑ k ∈ s, F k) = ∑ k ∈ s, condOn μ S (F k) := by
  ext x
  simp only [condOn, Finset.sum_apply]
  exact integral_finsetSum s fun k hk => ((hF k hk).comp_piecewise S x).integrable

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **Product rule**: a factor that does not depend on the coordinates in `S` comes out of
`E_S`. -/
theorem condOn_mul_of_invariant {S : Finset ι} {G : (∀ i, Ω i) → ℝ}
    (hG : ∀ x y, G (S.piecewise y x) = G x) (F : (∀ i, Ω i) → ℝ) :
    condOn μ S (G * F) = G * condOn μ S F := by
  ext x
  simp only [condOn, Pi.mul_apply, hG]
  exact integral_const_mul _ _

/-- Self-adjointness of `E_S`: `E[(E_S G) F] = E[(E_S G)(E_S F)]`. -/
theorem integral_condOn_mul {F G : (∀ i, Ω i) → ℝ} (hF : BddMeasurable F)
    (hG : BddMeasurable G) (S : Finset ι) :
    ∫ x, condOn μ S G x * F x ∂Measure.pi μ =
      ∫ x, condOn μ S G x * condOn μ S F x ∂Measure.pi μ := by
  have h := integral_condOn (μ := μ) ((hG.condOn (μ := μ) S).mul hF) S
  rw [condOn_mul_of_invariant (condOn_piecewise S G)] at h
  exact h.symm

/-! ### Gradient, number operator and Hoeffding decomposition -/

variable (μ) in
/-- The gradient `D_a F = F - E[F | X_b, b ≠ a]`. -/
noncomputable def grad (a : ι) (F : (∀ i, Ω i) → ℝ) : (∀ i, Ω i) → ℝ :=
  F - condOn μ {a} F

variable (μ) in
/-- The number operator `L F = ∑_a D_a F`. -/
noncomputable def numberOp (F : (∀ i, Ω i) → ℝ) : (∀ i, Ω i) → ℝ :=
  ∑ a, grad μ a F

variable (μ) in
/-- The Hoeffding component `π_S F = ∑_{T ⊆ S} (-1)^{|S \ T|} E[F | X_T]`. -/
noncomputable def hoeffding (S : Finset ι) (F : (∀ i, Ω i) → ℝ) : (∀ i, Ω i) → ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ #(S \ T) • condOn μ Tᶜ F

omit [∀ i, IsProbabilityMeasure (μ i)] in
variable [∀ i, IsFiniteMeasure (μ i)] in
theorem BddMeasurable.hoeffding {F : (∀ i, Ω i) → ℝ} (hF : BddMeasurable F) (S : Finset ι) :
    BddMeasurable (hoeffding μ S F) :=
  BddMeasurable.sum _ fun _ _ => (hF.condOn _).smul _

omit [∀ i, IsProbabilityMeasure (μ i)] in
variable [∀ i, IsFiniteMeasure (μ i)] in
theorem BddMeasurable.grad {F : (∀ i, Ω i) → ℝ} (hF : BddMeasurable F) (a : ι) :
    BddMeasurable (grad μ a F) :=
  hF.sub (hF.condOn _)

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem hoeffding_empty (F : (∀ i, Ω i) → ℝ) :
    hoeffding μ ∅ F = fun _ => ∫ y, F y ∂Measure.pi μ := by
  simp [hoeffding, condOn_univ]

private theorem condOn_hoeffding_eq {F : (∀ i, Ω i) → ℝ} (hF : BddMeasurable F) (a : ι)
    (S : Finset ι) : condOn μ {a} (hoeffding μ S F) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ #(S \ T) • condOn μ ({a} ∪ Tᶜ) F := by
  rw [hoeffding, condOn_sum _ fun T _ => (hF.condOn _).smul _]
  exact sum_congr rfl fun T _ => by rw [condOn_smul, condOn_condOn hF]

/-- `π_S F` does not depend on the coordinates outside `S`. -/
theorem condOn_hoeffding_of_notMem {F : (∀ i, Ω i) → ℝ} (hF : BddMeasurable F) {a : ι}
    {S : Finset ι} (ha : a ∉ S) : condOn μ {a} (hoeffding μ S F) = hoeffding μ S F := by
  rw [condOn_hoeffding_eq hF]
  exact sum_congr rfl fun T hT => by
    rw [singleton_union, insert_eq_of_mem (mem_compl.2 fun h => ha (mem_powerset.1 hT h))]

/-- `π_S F` is degenerate in each coordinate of `S`: `E[π_S F | X_b, b ≠ a] = 0` for `a ∈ S`. -/
theorem condOn_hoeffding_of_mem {F : (∀ i, Ω i) → ℝ} (hF : BddMeasurable F) {a : ι}
    {S : Finset ι} (ha : a ∈ S) : condOn μ {a} (hoeffding μ S F) = 0 := by
  rw [condOn_hoeffding_eq hF, ← insert_erase ha, sum_powerset_insert (notMem_erase a S),
    ← sum_add_distrib]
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

/-- `D_a π_S F = π_S F` if `a ∈ S` and `0` otherwise. -/
theorem grad_hoeffding {F : (∀ i, Ω i) → ℝ} (hF : BddMeasurable F) (a : ι) (S : Finset ι) :
    grad μ a (hoeffding μ S F) = if a ∈ S then hoeffding μ S F else 0 := by
  split_ifs with ha
  · rw [grad, condOn_hoeffding_of_mem hF ha, sub_zero]
  · rw [grad, condOn_hoeffding_of_notMem hF ha, sub_self]

/-- `π_S F` is an eigenfunction of the number operator: `L π_S F = |S| π_S F`. -/
theorem numberOp_hoeffding {F : (∀ i, Ω i) → ℝ} (hF : BddMeasurable F) (S : Finset ι) :
    numberOp μ (hoeffding μ S F) = (#S : ℝ) • hoeffding μ S F := by
  simp only [numberOp, grad_hoeffding hF]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, Nat.cast_smul_eq_nsmul]

/-- **Hoeffding decomposition**: `F = ∑_S π_S F`. -/
theorem sum_hoeffding (F : (∀ i, Ω i) → ℝ) : ∑ S, hoeffding μ S F = F := by
  simp only [hoeffding]
  rw [← powerset_univ, sum_powerset_sum_powerset_neg_one_pow (R := ℝ) univ
    (fun T => condOn μ Tᶜ F), compl_univ, condOn_empty]

/-- **Orthogonality** of the Hoeffding components. -/
theorem integral_hoeffding_mul_hoeffding {F G : (∀ i, Ω i) → ℝ} (hF : BddMeasurable F)
    (hG : BddMeasurable G) {S T : Finset ι} (hST : S ≠ T) :
    ∫ x, hoeffding μ S F x * hoeffding μ T G x ∂Measure.pi μ = 0 := by
  have key : ∀ {F G : (∀ i, Ω i) → ℝ}, BddMeasurable F → BddMeasurable G →
      ∀ {S T : Finset ι} {a : ι}, a ∈ S → a ∉ T →
      ∫ x, hoeffding μ S F x * hoeffding μ T G x ∂Measure.pi μ = 0 := by
    intro F G hF hG S T a haS haT
    have hinv : ∀ x y, hoeffding μ T G (({a} : Finset ι).piecewise y x) = hoeffding μ T G x := by
      intro x y
      rw [← condOn_hoeffding_of_notMem hG haT, condOn_piecewise]
    have h := integral_condOn (μ := μ)
      ((hG.hoeffding (μ := μ) T).mul (hF.hoeffding (μ := μ) S)) {a}
    rw [condOn_mul_of_invariant hinv, condOn_hoeffding_of_mem hF haS, mul_zero] at h
    simp_rw [mul_comm (hoeffding μ S F _)]
    simpa using h.symm
  by_cases h : S ⊆ T
  · obtain ⟨a, haT, haS⟩ := not_subset.1 fun h' => hST (subset_antisymm h h')
    simp_rw [mul_comm (hoeffding μ S F _)]
    exact key hG hF haT haS
  · obtain ⟨a, haS, haT⟩ := not_subset.1 h
    exact key hF hG haS haT

/-- **Parseval identity** for the Hoeffding decomposition. -/
theorem integral_mul_eq_sum_hoeffding {F G : (∀ i, Ω i) → ℝ} (hF : BddMeasurable F)
    (hG : BddMeasurable G) :
    ∫ x, F x * G x ∂Measure.pi μ =
      ∑ S, ∫ x, hoeffding μ S F x * hoeffding μ S G x ∂Measure.pi μ := by
  have hFG : ∀ x, F x * G x = ∑ S, ∑ T, hoeffding μ S F x * hoeffding μ T G x := by
    intro x
    conv_lhs => rw [← sum_hoeffding (μ := μ) F, ← sum_hoeffding (μ := μ) G]
    simp [Finset.sum_apply, sum_mul_sum]
  simp_rw [hFG]
  have hint : ∀ S : Finset ι,
      Integrable (fun x => ∑ T, hoeffding μ S F x * hoeffding μ T G x) (Measure.pi μ) := by
    intro S
    have h := BddMeasurable.sum univ fun T _ =>
      (hF.hoeffding (μ := μ) S).mul (hG.hoeffding (μ := μ) T)
    rw [Finset.sum_fn] at h
    exact h.integrable
  rw [integral_finsetSum _ fun S _ => hint S]
  refine sum_congr rfl fun S _ => ?_
  rw [integral_finsetSum univ (f := fun T x => hoeffding μ S F x * hoeffding μ T G x)
      fun T _ => ((hF.hoeffding S).mul (hG.hoeffding T)).integrable,
    sum_eq_single S (fun T _ hT => integral_hoeffding_mul_hoeffding hF hG (Ne.symm hT))
      (fun h => absurd (mem_univ S) h)]

/-- **Covariance formula**: `E[FG] - E[F]E[G] = ∑_{S ≠ ∅} E[π_S F π_S G]`. -/
theorem covariance_eq_sum_hoeffding {F G : (∀ i, Ω i) → ℝ} (hF : BddMeasurable F)
    (hG : BddMeasurable G) :
    ∫ x, F x * G x ∂Measure.pi μ - (∫ x, F x ∂Measure.pi μ) * ∫ x, G x ∂Measure.pi μ =
      ∑ S ∈ univ.erase ∅, ∫ x, hoeffding μ S F x * hoeffding μ S G x ∂Measure.pi μ := by
  rw [integral_mul_eq_sum_hoeffding hF hG, ← add_sum_erase _ _ (mem_univ ∅), hoeffding_empty,
    hoeffding_empty]
  simp

end ProbabilityTheory.ProductMalliavin
