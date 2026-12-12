/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.HoeffdingDecompositionPi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# The Hoeffding decomposition of square-integrable functionals

`HoeffdingDecompositionPi` (namespace
`ProbabilityTheory.ProductMalliavin`) sets up `condOn`, `grad`, `numberOp` and `hoeffding` for
bounded measurable functionals of finitely many independent variables with arbitrary state
spaces. Here the functionals are only integrable, or square-integrable (`MemLp F 2 P`).

* `condOn μ S F x = ∫ F (S.piecewise y x) dP(y)` makes sense for integrable `F` by Fubini, and
  `condOn_ae_eq_condExp` identifies it with Mathlib's conditional expectation `P[F | 𝒢_S]`, where
  `𝒢_S = sigmaOutside Ω S` is the σ-algebra of the coordinates outside `S`. Hence `memLp_condOn`
  and the contraction `eLpNorm_condOn_le`.
* The identities of the bounded case hold almost everywhere: `condOn_condOn_ae`,
  `grad_hoeffding_ae`, `numberOp_hoeffding_ae` (`L F_S = |S| F_S`).
* `sum_hoeffding` (`F = ∑_S F_S`) holds pointwise for every `F`; the components are in `L²`
  (`memLp_hoeffding`), orthogonal (`integral_hoeffding_mul_hoeffding_of_memLp`), centred for
  `S ≠ ∅` (`integral_hoeffding_of_nonempty`), and satisfy Parseval
  (`integral_sq_eq_sum_hoeffding`) and the covariance formula
  (`covariance_eq_sum_hoeffding_of_memLp`).
* `tendsto_eLpNorm_condExp_sub`: `Lᵖ` martingale convergence, `E[F | ℱ n] → F` in `Lᵖ` for
  `1 ≤ p < ∞` and a filtration generating the σ-algebra.
* Arbitrary index sets with `P = Measure.infinitePi μ`: `condKeep μ A F x = ∫ F (A.piecewise x y)
  dP(y)` is `E[F | X_i, i ∈ A]` for a finite set `A` (`condKeep_ae_eq_condExp`), and
  `hoeffdingKeep μ S F = ∑_{T ⊆ S} (-1)^{|S \ T|} E[F | X_T]`. The components are orthogonal
  (`integral_hoeffdingKeep_mul_hoeffdingKeep`) and sum over the subsets of `A` to `E[F | X_A]`
  (`sum_powerset_hoeffdingKeep`).
* For a sequence `X_0, X_1, …`: the chaos expansion `∑_{S ⊆ {0, …, n}} F_S → F` in `L²`
  (`tendsto_eLpNorm_sum_hoeffdingKeep_sub`) and Parseval
  `E[F²] = lim_n ∑_{S ⊆ {0, …, n}} E[F_S²]` (`tendsto_sum_integral_sq_hoeffdingKeep`).

## References

* L. Decreusefond and H. Halconruy, *Malliavin and Dirichlet structures for independent random
  variables*, Stochastic Process. Appl. 129 (2019) 2611–2653, doi:10.1016/j.spa.2018.07.019.
-/

@[expose] public section

open MeasureTheory Finset Filter Topology ProbabilityTheory.ProductMalliavin

namespace ProbabilityTheory.ProductMalliavin

section Finite

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  [Fintype ι] [DecidableEq ι] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

/-! ### Integrable functionals -/

omit [DecidableEq ι] in
/-- Splicing, with the sample read on `S` in the second component. -/
theorem measurePreserving_piecewise_swap (S : Finset ι) [∀ i, Decidable (i ∈ S)] :
    MeasurePreserving (fun p : (∀ i, Ω i) × (∀ i, Ω i) => S.piecewise p.2 p.1)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) :=
  (measurePreserving_piecewise μ S).comp Measure.measurePreserving_swap

/-- If `F` is integrable, so is `(x, y) ↦ F (S.piecewise y x)` for the product law. -/
theorem integrable_comp_piecewise {F : (∀ i, Ω i) → ℝ} (hF : Integrable F (Measure.pi μ))
    (S : Finset ι) :
    Integrable (fun p : (∀ i, Ω i) × (∀ i, Ω i) => F (S.piecewise p.2 p.1))
      ((Measure.pi μ).prod (Measure.pi μ)) :=
  (measurePreserving_piecewise_swap S).integrable_comp_of_integrable hF

/-- Fubini: for almost every `x`, `y ↦ F (S.piecewise y x)` is integrable. -/
theorem ae_integrable_comp_piecewise {F : (∀ i, Ω i) → ℝ} (hF : Integrable F (Measure.pi μ))
    (S : Finset ι) :
    ∀ᵐ x ∂Measure.pi μ, Integrable (fun y => F (S.piecewise y x)) (Measure.pi μ) :=
  (integrable_comp_piecewise hF S).prod_right_ae

/-- Integrating an integrable function of a spliced pair of independent samples. -/
theorem integral_integral_piecewise_of_integrable (S : Finset ι) {G : (∀ i, Ω i) → ℝ}
    (hG : Integrable G (Measure.pi μ)) :
    ∫ x, ∫ y, G (S.piecewise y x) ∂Measure.pi μ ∂Measure.pi μ = ∫ x, G x ∂Measure.pi μ := by
  have hmp := measurePreserving_piecewise_swap (μ := μ) S
  rw [← integral_prod _ (integrable_comp_piecewise hG S)]
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hG.1)]

/-- `E[E_S F] = E[F]` for integrable `F`. -/
theorem integral_condOn_of_integrable {F : (∀ i, Ω i) → ℝ} (hF : Integrable F (Measure.pi μ))
    (S : Finset ι) : ∫ x, condOn μ S F x ∂Measure.pi μ = ∫ x, F x ∂Measure.pi μ :=
  integral_integral_piecewise_of_integrable S hF

/-- `E_S F` is integrable for integrable `F`. -/
theorem integrable_condOn {F : (∀ i, Ω i) → ℝ} (hF : Integrable F (Measure.pi μ))
    (S : Finset ι) : Integrable (condOn μ S F) (Measure.pi μ) :=
  (integrable_comp_piecewise hF S).integral_prod_left

/-- `E_S` respects almost everywhere equality. -/
theorem condOn_congr_ae {F G : (∀ i, Ω i) → ℝ} (hFG : F =ᵐ[Measure.pi μ] G) (S : Finset ι) :
    condOn μ S F =ᵐ[Measure.pi μ] condOn μ S G := by
  have h : (fun p : (∀ i, Ω i) × (∀ i, Ω i) => F (S.piecewise p.2 p.1)) =ᵐ[(Measure.pi μ).prod
      (Measure.pi μ)] fun p => G (S.piecewise p.2 p.1) :=
    (measurePreserving_piecewise_swap S).quasiMeasurePreserving.ae_eq_comp hFG
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  exact integral_congr_ae hx

/-- Additivity of `E_S` on integrable functionals. -/
theorem condOn_add_ae {F G : (∀ i, Ω i) → ℝ} (hF : Integrable F (Measure.pi μ))
    (hG : Integrable G (Measure.pi μ)) (S : Finset ι) :
    condOn μ S (F + G) =ᵐ[Measure.pi μ] condOn μ S F + condOn μ S G := by
  filter_upwards [ae_integrable_comp_piecewise hF S, ae_integrable_comp_piecewise hG S]
    with x hx hy
  exact integral_add hx hy

/-- `E_S` commutes with finite sums of integrable functionals. -/
theorem condOn_sum_ae {κ : Type*} (s : Finset κ) {F : κ → (∀ i, Ω i) → ℝ}
    (hF : ∀ k ∈ s, Integrable (F k) (Measure.pi μ)) (S : Finset ι) :
    condOn μ S (∑ k ∈ s, F k) =ᵐ[Measure.pi μ] ∑ k ∈ s, condOn μ S (F k) := by
  filter_upwards [(Filter.eventually_all_finset s).2 fun k hk =>
    ae_integrable_comp_piecewise (hF k hk) S] with x hx
  simp only [condOn, Finset.sum_apply]
  exact integral_finsetSum s hx

/-- `E_S ∘ E_T = E_{S ∪ T}` almost everywhere, for integrable `F`. -/
theorem condOn_condOn_ae {F : (∀ i, Ω i) → ℝ} (hF : Integrable F (Measure.pi μ))
    (S T : Finset ι) :
    condOn μ S (condOn μ T F) =ᵐ[Measure.pi μ] condOn μ (S ∪ T) F := by
  have h : ∀ x y z : ∀ i, Ω i,
      T.piecewise z (S.piecewise y x) = (S ∪ T).piecewise (T.piecewise z y) x := by
    intro x y z
    ext i
    by_cases hT : i ∈ T
    · simp [hT]
    · by_cases hS : i ∈ S <;> simp [hT, hS]
  filter_upwards [ae_integrable_comp_piecewise hF (S ∪ T)] with x hx
  simp only [condOn, h]
  exact integral_integral_piecewise_of_integrable T hx

/-! ### Conditional expectation -/

omit [Fintype ι] [DecidableEq ι] in
variable (Ω) in
/-- The coordinates outside `S`. -/
def coordsOutside (S : Finset ι) (x : ∀ i, Ω i) : ∀ j : {j // j ∉ S}, Ω j := fun j => x j

omit [Fintype ι] [DecidableEq ι] in
variable (Ω) in
/-- The σ-algebra `σ(X_j, j ∉ S)` generated by the coordinates outside `S`. -/
@[instance_reducible] def sigmaOutside (S : Finset ι) : MeasurableSpace (∀ i, Ω i) :=
  MeasurableSpace.comap (coordsOutside Ω S) inferInstance

omit [Fintype ι] [DecidableEq ι] in
/-- Restricting to the coordinates outside `S` is measurable. -/
theorem measurable_coordsOutside (S : Finset ι) : Measurable (coordsOutside Ω S) :=
  measurable_pi_iff.2 fun j => measurable_pi_apply (j : ι)

omit [Fintype ι] [DecidableEq ι] in
/-- `σ(X_j, j ∉ S)` is a sub-σ-algebra. -/
theorem sigmaOutside_le (S : Finset ι) : sigmaOutside Ω S ≤ MeasurableSpace.pi :=
  (measurable_coordsOutside S).comap_le

omit [∀ i, MeasurableSpace (Ω i)] [Fintype ι] in
/-- Resampling the coordinates in `S` does not change the coordinates outside `S`. -/
theorem coordsOutside_piecewise (S : Finset ι) (x y : ∀ i, Ω i) :
    coordsOutside Ω S (S.piecewise y x) = coordsOutside Ω S x := by
  ext j
  exact piecewise_eq_of_notMem _ _ _ j.2

/-- `E_S F` is measurable for measurable `F`. -/
theorem measurable_condOn {F : (∀ i, Ω i) → ℝ} (hF : Measurable F) (S : Finset ι) :
    Measurable (condOn μ S F) := by
  have hs : StronglyMeasurable fun p : (∀ i, Ω i) × (∀ i, Ω i) => F (S.piecewise p.2 p.1) :=
    (hF.comp ((measurable_piecewise_pair S).comp measurable_swap)).stronglyMeasurable
  exact (hs.integral_prod_right' (ν := Measure.pi μ)).measurable

/-- `E_S F` is measurable for the σ-algebra of the coordinates outside `S`. -/
theorem measurable_condOn_sigmaOutside {F : (∀ i, Ω i) → ℝ} (hF : Measurable F)
    (S : Finset ι) : Measurable[sigmaOutside Ω S] (condOn μ S F) := by
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure (Measure.pi μ)
  let g : (∀ j : {j // j ∉ S}, Ω j) → ∀ i, Ω i := fun z i =>
    if h : i ∈ S then y₀ i else z ⟨i, h⟩
  have hg : Measurable g := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i ∈ S
    · simp only [g, h, dite_true]
      exact measurable_const
    · simp only [g, h, dite_false]
      exact measurable_pi_apply _
  have hcomp : condOn μ S F = condOn μ S F ∘ g ∘ coordsOutside Ω S := by
    ext x
    have hx : g (coordsOutside Ω S x) = S.piecewise y₀ x := by
      ext i
      by_cases h : i ∈ S <;> simp [g, h, coordsOutside]
    rw [Function.comp_apply, Function.comp_apply, hx, condOn_piecewise]
  rw [hcomp]
  exact ((measurable_condOn hF S).comp hg).comp (comap_measurable _)

/-- **`condOn` is the conditional expectation**: for integrable `F`,
`E_S F = E[F | X_j, j ∉ S]` almost everywhere. -/
theorem condOn_ae_eq_condExp {F : (∀ i, Ω i) → ℝ} (hF : Integrable F (Measure.pi μ))
    (S : Finset ι) :
    condOn μ S F =ᵐ[Measure.pi μ] (Measure.pi μ)[F | sigmaOutside Ω S] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq (sigmaOutside_le S) hF
    (fun A _ _ => (integrable_condOn hF S).integrableOn) (fun A hA _ => ?_) ?_
  · have hAm : MeasurableSet A := sigmaOutside_le S A hA
    obtain ⟨B, -, rfl⟩ := hA
    have hind : (coordsOutside Ω S ⁻¹' B).indicator (condOn μ S F) =
        condOn μ S ((coordsOutside Ω S ⁻¹' B).indicator F) := by
      ext x
      classical
      simp only [condOn, Set.indicator_apply, Set.mem_preimage, coordsOutside_piecewise]
      split_ifs <;> simp
    rw [← integral_indicator hAm, ← integral_indicator hAm, hind,
      integral_condOn_of_integrable (hF.indicator hAm)]
  · obtain ⟨F', hF'm, hFF'⟩ := hF.aestronglyMeasurable
    exact ⟨condOn μ S F', (measurable_condOn_sigmaOutside hF'm.measurable S).stronglyMeasurable,
      condOn_congr_ae hFF' S⟩

/-- `E_S` preserves `Lᵖ`, `1 ≤ p`. -/
theorem memLp_condOn {p : ENNReal} (hp : 1 ≤ p) {F : (∀ i, Ω i) → ℝ}
    (hF : MemLp F p (Measure.pi μ)) (S : Finset ι) : MemLp (condOn μ S F) p (Measure.pi μ) :=
  (hF.condExp (m := sigmaOutside Ω S) hp).ae_eq (condOn_ae_eq_condExp (hF.integrable hp) S).symm

/-- **Contraction**: `‖E_S F‖_p ≤ ‖F‖_p` for `1 ≤ p`, in particular in `L²`. -/
theorem eLpNorm_condOn_le {p : ENNReal} (hp : 1 ≤ p) {F : (∀ i, Ω i) → ℝ}
    (hF : MemLp F p (Measure.pi μ)) (S : Finset ι) :
    eLpNorm (condOn μ S F) p (Measure.pi μ) ≤ eLpNorm F p (Measure.pi μ) := by
  rw [eLpNorm_congr_ae (condOn_ae_eq_condExp (hF.integrable hp) S)]
  exact eLpNorm_condExp_le_eLpNorm F hp

/-! ### The Hoeffding components of integrable functionals -/

/-- The Hoeffding components of an integrable functional are integrable. -/
theorem integrable_hoeffding {F : (∀ i, Ω i) → ℝ} (hF : Integrable F (Measure.pi μ))
    (S : Finset ι) : Integrable (hoeffding μ S F) (Measure.pi μ) :=
  integrable_finsetSum' _ fun _ _ => (integrable_condOn hF _).smul _

/-- The Hoeffding components of a functional in `Lᵖ`, `1 ≤ p`, are in `Lᵖ`. -/
theorem memLp_hoeffding {p : ENNReal} (hp : 1 ≤ p) {F : (∀ i, Ω i) → ℝ}
    (hF : MemLp F p (Measure.pi μ)) (S : Finset ι) : MemLp (hoeffding μ S F) p (Measure.pi μ) :=
  memLp_finsetSum' _ fun _ _ => (memLp_condOn hp hF _).const_smul _

omit [∀ i, IsProbabilityMeasure (μ i)] in
private theorem sum_condOn_union_of_notMem (F : (∀ i, Ω i) → ℝ) {a : ι} {S : Finset ι}
    (ha : a ∉ S) :
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ #(S \ T) • condOn μ ({a} ∪ Tᶜ) F = hoeffding μ S F :=
  sum_congr rfl fun T hT => by
    rw [singleton_union, insert_eq_of_mem (mem_compl.2 fun h => ha (mem_powerset.1 hT h))]

omit [∀ i, IsProbabilityMeasure (μ i)] in
private theorem sum_condOn_union_of_mem (F : (∀ i, Ω i) → ℝ) {a : ι} {S : Finset ι}
    (ha : a ∈ S) : ∑ T ∈ S.powerset, (-1 : ℝ) ^ #(S \ T) • condOn μ ({a} ∪ Tᶜ) F = 0 := by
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

private theorem condOn_hoeffding_ae {F : (∀ i, Ω i) → ℝ} (hF : Integrable F (Measure.pi μ))
    (a : ι) (S : Finset ι) : condOn μ {a} (hoeffding μ S F) =ᵐ[Measure.pi μ]
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ #(S \ T) • condOn μ ({a} ∪ Tᶜ) F := by
  have h1 := condOn_sum_ae (μ := μ) S.powerset
    (fun T _ => (integrable_condOn hF Tᶜ).smul ((-1 : ℝ) ^ #(S \ T))) {a}
  have h2 : ∀ᵐ x ∂Measure.pi μ, ∀ T ∈ S.powerset,
      condOn μ {a} (condOn μ Tᶜ F) x = condOn μ ({a} ∪ Tᶜ) F x :=
    (Filter.eventually_all_finset _).2 fun T _ => condOn_condOn_ae hF _ _
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hoeffding, hx1]
  simp only [Finset.sum_apply, condOn_smul, Pi.smul_apply]
  exact sum_congr rfl fun T hT => by rw [hx2 T hT]

/-- `F_S` does not depend on the coordinates outside `S`, for integrable `F`. -/
theorem condOn_hoeffding_of_notMem_ae {F : (∀ i, Ω i) → ℝ} (hF : Integrable F (Measure.pi μ))
    {a : ι} {S : Finset ι} (ha : a ∉ S) :
    condOn μ {a} (hoeffding μ S F) =ᵐ[Measure.pi μ] hoeffding μ S F := by
  filter_upwards [condOn_hoeffding_ae hF a S] with x hx
  rw [hx, sum_condOn_union_of_notMem F ha]

/-- `F_S` is degenerate in each coordinate of `S`, for integrable `F`. -/
theorem condOn_hoeffding_of_mem_ae {F : (∀ i, Ω i) → ℝ} (hF : Integrable F (Measure.pi μ))
    {a : ι} {S : Finset ι} (ha : a ∈ S) :
    condOn μ {a} (hoeffding μ S F) =ᵐ[Measure.pi μ] 0 := by
  filter_upwards [condOn_hoeffding_ae hF a S] with x hx
  rw [hx, sum_condOn_union_of_mem F ha]

/-- `D_a F_S = F_S` if `a ∈ S` and `0` otherwise, almost everywhere, for integrable `F`. -/
theorem grad_hoeffding_ae {F : (∀ i, Ω i) → ℝ} (hF : Integrable F (Measure.pi μ)) (a : ι)
    (S : Finset ι) :
    grad μ a (hoeffding μ S F) =ᵐ[Measure.pi μ] if a ∈ S then hoeffding μ S F else 0 := by
  split_ifs with ha
  · filter_upwards [condOn_hoeffding_of_mem_ae hF ha] with x hx
    simp [grad, hx]
  · filter_upwards [condOn_hoeffding_of_notMem_ae hF ha] with x hx
    simp [grad, hx]

/-- `L F_S = |S| F_S` almost everywhere, for integrable `F`. -/
theorem numberOp_hoeffding_ae {F : (∀ i, Ω i) → ℝ} (hF : Integrable F (Measure.pi μ))
    (S : Finset ι) :
    numberOp μ (hoeffding μ S F) =ᵐ[Measure.pi μ] (#S : ℝ) • hoeffding μ S F := by
  have key : (∑ a, if a ∈ S then hoeffding μ S F else 0) = (#S : ℝ) • hoeffding μ S F := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, Nat.cast_smul_eq_nsmul]
  filter_upwards [ae_all_iff.2 fun a => grad_hoeffding_ae hF a S] with x hx
  rw [← key, numberOp, Finset.sum_apply, Finset.sum_apply]
  exact sum_congr rfl fun a _ => hx a

/-- The Hoeffding components with `S ≠ ∅` are centred. -/
theorem integral_hoeffding_of_nonempty {F : (∀ i, Ω i) → ℝ} (hF : Integrable F (Measure.pi μ))
    {S : Finset ι} (hS : S.Nonempty) : ∫ x, hoeffding μ S F x ∂Measure.pi μ = 0 := by
  obtain ⟨a, ha⟩ := hS
  rw [← integral_condOn_of_integrable (integrable_hoeffding hF S) {a},
    integral_congr_ae (condOn_hoeffding_of_mem_ae hF ha)]
  simp

/-! ### Orthogonality and Parseval in `L²` -/

/-- **Orthogonality** of the Hoeffding components of square-integrable functionals. -/
theorem integral_hoeffding_mul_hoeffding_of_memLp {F G : (∀ i, Ω i) → ℝ}
    (hF : MemLp F 2 (Measure.pi μ)) (hG : MemLp G 2 (Measure.pi μ)) {S T : Finset ι}
    (hST : S ≠ T) : ∫ x, hoeffding μ S F x * hoeffding μ T G x ∂Measure.pi μ = 0 := by
  have key : ∀ {F G : (∀ i, Ω i) → ℝ}, MemLp F 2 (Measure.pi μ) → MemLp G 2 (Measure.pi μ) →
      ∀ {S T : Finset ι} {a : ι}, a ∈ S → a ∉ T →
      ∫ x, hoeffding μ S F x * hoeffding μ T G x ∂Measure.pi μ = 0 := by
    intro F G hF hG S T a haS haT
    have hGG' : hoeffding μ T G =ᵐ[Measure.pi μ] condOn μ {a} (hoeffding μ T G) :=
      (condOn_hoeffding_of_notMem_ae (hG.integrable one_le_two) haT).symm
    have hint : Integrable (condOn μ {a} (hoeffding μ T G) * hoeffding μ S F) (Measure.pi μ) :=
      ((memLp_hoeffding one_le_two hG T).ae_eq hGG').integrable_mul
        (memLp_hoeffding one_le_two hF S)
    have h := integral_condOn_of_integrable hint {a}
    rw [condOn_mul_of_invariant (condOn_piecewise {a} _)] at h
    calc ∫ x, hoeffding μ S F x * hoeffding μ T G x ∂Measure.pi μ
        = ∫ x, (condOn μ {a} (hoeffding μ T G) * hoeffding μ S F) x ∂Measure.pi μ := by
          refine integral_congr_ae ?_
          filter_upwards [hGG'] with x hx
          rw [Pi.mul_apply, hx, mul_comm]
      _ = ∫ x, (condOn μ {a} (hoeffding μ T G) * condOn μ {a} (hoeffding μ S F)) x
            ∂Measure.pi μ := h.symm
      _ = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [condOn_hoeffding_of_mem_ae (hF.integrable one_le_two) haS] with x hx
          simp [hx]
  by_cases h : S ⊆ T
  · obtain ⟨a, haT, haS⟩ := not_subset.1 fun h' => hST (subset_antisymm h h')
    simp_rw [mul_comm (hoeffding μ S F _)]
    exact key hG hF haT haS
  · obtain ⟨a, haS, haT⟩ := not_subset.1 h
    exact key hF hG haS haT

/-- **Parseval identity** for the Hoeffding decomposition of square-integrable functionals:
`E[FG] = ∑_S E[F_S G_S]`. -/
theorem integral_mul_eq_sum_hoeffding_of_memLp {F G : (∀ i, Ω i) → ℝ}
    (hF : MemLp F 2 (Measure.pi μ)) (hG : MemLp G 2 (Measure.pi μ)) :
    ∫ x, F x * G x ∂Measure.pi μ =
      ∑ S, ∫ x, hoeffding μ S F x * hoeffding μ S G x ∂Measure.pi μ := by
  have hFG : ∀ x, F x * G x = ∑ S, ∑ T, hoeffding μ S F x * hoeffding μ T G x := by
    intro x
    conv_lhs => rw [← sum_hoeffding (μ := μ) F, ← sum_hoeffding (μ := μ) G]
    simp [Finset.sum_apply, sum_mul_sum]
  simp_rw [hFG]
  have hint : ∀ S T : Finset ι,
      Integrable (fun x => hoeffding μ S F x * hoeffding μ T G x) (Measure.pi μ) :=
    fun S T => (memLp_hoeffding one_le_two hF S).integrable_mul (memLp_hoeffding one_le_two hG T)
  rw [integral_finsetSum _ fun S _ => integrable_finsetSum _ fun T _ => hint S T]
  refine sum_congr rfl fun S _ => ?_
  rw [integral_finsetSum _ fun T _ => hint S T,
    sum_eq_single S (fun T _ hT => integral_hoeffding_mul_hoeffding_of_memLp hF hG (Ne.symm hT))
      (fun h => absurd (mem_univ S) h)]

/-- **Parseval identity**: `E[F²] = ∑_S E[F_S²]`. -/
theorem integral_sq_eq_sum_hoeffding {F : (∀ i, Ω i) → ℝ} (hF : MemLp F 2 (Measure.pi μ)) :
    ∫ x, F x ^ 2 ∂Measure.pi μ = ∑ S, ∫ x, hoeffding μ S F x ^ 2 ∂Measure.pi μ := by
  simp_rw [sq]
  exact integral_mul_eq_sum_hoeffding_of_memLp hF hF

/-- **Covariance formula** in `L²`: `E[FG] - E[F]E[G] = ∑_{S ≠ ∅} E[F_S G_S]`. -/
theorem covariance_eq_sum_hoeffding_of_memLp {F G : (∀ i, Ω i) → ℝ}
    (hF : MemLp F 2 (Measure.pi μ)) (hG : MemLp G 2 (Measure.pi μ)) :
    ∫ x, F x * G x ∂Measure.pi μ - (∫ x, F x ∂Measure.pi μ) * ∫ x, G x ∂Measure.pi μ =
      ∑ S ∈ univ.erase ∅, ∫ x, hoeffding μ S F x * hoeffding μ S G x ∂Measure.pi μ := by
  rw [integral_mul_eq_sum_hoeffding_of_memLp hF hG, ← add_sum_erase _ _ (mem_univ ∅),
    hoeffding_empty, hoeffding_empty]
  simp

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- The components on the subsets of `A` sum to `E[F | X_i, i ∈ A]`. -/
theorem sum_powerset_hoeffding (A : Finset ι) (F : (∀ i, Ω i) → ℝ) :
    ∑ S ∈ A.powerset, hoeffding μ S F = condOn μ Aᶜ F := by
  simp only [hoeffding]
  exact sum_powerset_sum_powerset_neg_one_pow (R := ℝ) A (fun T => condOn μ Tᶜ F)

end Finite

/-! ### `Lᵖ` martingale convergence -/

section Martingale

/-- **`Lᵖ` martingale convergence** (Lévy upward): for `F ∈ Lᵖ`, `1 ≤ p < ∞`, and a filtration
generating the σ-algebra, `E[F | ℱ n] → F` in `Lᵖ`. -/
theorem tendsto_eLpNorm_condExp_sub {α : Type*} {m₀ : MeasurableSpace α} {P : Measure α}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀} (hℱ : ⨆ n, ℱ n = m₀) {p : ENNReal}
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) {F : α → ℝ} (hF : MemLp F p P) :
    Tendsto (fun n => eLpNorm (P[F | ℱ n] - F) p P) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : ε / 3 ≠ 0 := (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top).ne'
  obtain ⟨g, hFg, hg⟩ := hF.exists_simpleFunc_eLpNorm_sub_lt hp' hε3
  obtain ⟨C, hC⟩ := g.exists_forall_norm_le
  have hgm : StronglyMeasurable[⨆ n, ℱ n] g := by
    rw [hℱ]
    exact g.stronglyMeasurable
  have hsm : ∀ n, AEStronglyMeasurable (P[⇑g | ℱ n]) P := fun n =>
    (stronglyMeasurable_condExp.mono (ℱ.le n)).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ x ∂P, |P[⇑g | ℱ n] x| ≤ C := fun n =>
    ae_bdd_abs_condExp_of_ae_bdd_abs (Eventually.of_forall fun x => hC x)
  have hui : UnifIntegrable (fun n => P[⇑g | ℱ n]) p P := by
    refine unifIntegrable_of hp hp' hsm fun δ _ => ⟨Real.toNNReal C + 1, fun n => ?_⟩
    have h0 : {x | Real.toNNReal C + 1 ≤ ‖P[⇑g | ℱ n] x‖₊}.indicator (P[⇑g | ℱ n]) =ᵐ[P] 0 := by
      filter_upwards [hbound n] with x hx
      refine Set.indicator_of_notMem (fun hmem => ?_) _
      have h1 := NNReal.coe_le_coe.2 (Set.mem_ofPred_eq ▸ hmem)
      simp only [NNReal.coe_add, NNReal.coe_one, coe_nnNorm, Real.coe_toNNReal',
        Real.norm_eq_abs] at h1
      linarith [le_max_left C 0]
    rw [eLpNorm_congr_ae h0, eLpNorm_zero]
    exact zero_le
  have hconv := tendsto_Lp_finite_of_tendsto_ae hp hp' hsm hg hui
    ((hg.integrable hp).tendsto_ae_condExp hgm)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hconv (ε / 3) (pos_iff_ne_zero.2 hε3)] with n hn
  have hdec : P[F | ℱ n] - F =ᵐ[P] P[F - ⇑g | ℱ n] + (P[⇑g | ℱ n] - ⇑g) + (⇑g - F) := by
    filter_upwards [condExp_sub (hF.integrable hp) (hg.integrable hp) (ℱ n)] with x hx
    simp only [Pi.add_apply, Pi.sub_apply, hx]
    ring
  calc eLpNorm (P[F | ℱ n] - F) p P
      = eLpNorm (P[F - ⇑g | ℱ n] + (P[⇑g | ℱ n] - ⇑g) + (⇑g - F)) p P := eLpNorm_congr_ae hdec
    _ ≤ eLpNorm (P[F - ⇑g | ℱ n]) p P + eLpNorm (P[⇑g | ℱ n] - ⇑g) p P +
        eLpNorm (⇑g - F) p P := by
      exact (eLpNorm_add_le hp).trans (add_le_add_left (eLpNorm_add_le hp) _)
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
      gcongr
      · exact (eLpNorm_condExp_le_eLpNorm _ hp).trans hFg.le
      · rw [eLpNorm_sub_comm]
        exact hFg.le
    _ = ε := ENNReal.add_thirds ε

end Martingale

/-! ### Infinitely many coordinates -/

section InfinitePi

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [DecidableEq ι]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- **Splicing preserves the infinite product law** `P = Measure.infinitePi μ`. -/
theorem measurePreserving_piecewise_infinitePi (A : Finset ι) :
    MeasurePreserving (fun p : (∀ i, Ω i) × (∀ i, Ω i) => A.piecewise p.1 p.2)
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) (Measure.infinitePi μ) := by
  refine ⟨measurable_piecewise_pair A, Measure.eq_infinitePi μ fun s t ht => ?_⟩
  have hpre : (fun p : (∀ i, Ω i) × (∀ i, Ω i) => A.piecewise p.1 p.2) ⁻¹' Set.pi (↑s) t =
      Set.pi (↑s) (fun i => if i ∈ A then t i else Set.univ) ×ˢ
        Set.pi (↑s) (fun i => if i ∈ A then Set.univ else t i) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> have := h i hi <;> by_cases hA : i ∈ A <;>
        simp_all [piecewise_eq_of_mem, piecewise_eq_of_notMem]
    · rintro ⟨h1, h2⟩ i hi
      by_cases hA : i ∈ A
      · simpa [hA, piecewise_eq_of_mem] using h1 i hi
      · simpa [hA, piecewise_eq_of_notMem] using h2 i hi
  have hm1 : ∀ i ∈ s, MeasurableSet (if i ∈ A then t i else Set.univ) := fun i _ => by
    split_ifs
    exacts [ht i, MeasurableSet.univ]
  have hm2 : ∀ i ∈ s, MeasurableSet (if i ∈ A then Set.univ else t i) := fun i _ => by
    split_ifs
    exacts [MeasurableSet.univ, ht i]
  rw [Measure.map_apply (measurable_piecewise_pair A)
      (MeasurableSet.pi s.countable_toSet fun i _ => ht i), hpre,
    Measure.prod_prod, Measure.infinitePi_pi μ hm1, Measure.infinitePi_pi μ hm2,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- If `F` is integrable, so is `(x, y) ↦ F (A.piecewise x y)` for the product law. -/
theorem integrable_comp_piecewise_infinitePi {F : (∀ i, Ω i) → ℝ}
    (hF : Integrable F (Measure.infinitePi μ)) (A : Finset ι) :
    Integrable (fun p : (∀ i, Ω i) × (∀ i, Ω i) => F (A.piecewise p.1 p.2))
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) :=
  (measurePreserving_piecewise_infinitePi A).integrable_comp_of_integrable hF

/-- Fubini: for almost every `x`, `y ↦ F (A.piecewise x y)` is integrable. -/
theorem ae_integrable_comp_piecewise_infinitePi {F : (∀ i, Ω i) → ℝ}
    (hF : Integrable F (Measure.infinitePi μ)) (A : Finset ι) :
    ∀ᵐ x ∂Measure.infinitePi μ,
      Integrable (fun y => F (A.piecewise x y)) (Measure.infinitePi μ) :=
  (integrable_comp_piecewise_infinitePi hF A).prod_right_ae

/-- Integrating an integrable function of a spliced pair of independent samples. -/
theorem integral_integral_piecewise_infinitePi (A : Finset ι) {G : (∀ i, Ω i) → ℝ}
    (hG : Integrable G (Measure.infinitePi μ)) :
    ∫ x, ∫ y, G (A.piecewise x y) ∂Measure.infinitePi μ ∂Measure.infinitePi μ =
      ∫ x, G x ∂Measure.infinitePi μ := by
  have hmp := measurePreserving_piecewise_infinitePi (μ := μ) A
  rw [← integral_prod _ (integrable_comp_piecewise_infinitePi hG A)]
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hG.1)]

variable (μ) in
/-- `condKeep μ A F x = ∫ F (A.piecewise x y) dP(y)` keeps the coordinates in the finite set `A`
and integrates out all the others: it is `E[F | X_i, i ∈ A]` for `P = Measure.infinitePi μ`. -/
noncomputable def condKeep (A : Finset ι) (F : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) : ℝ :=
  ∫ y, F (A.piecewise x y) ∂Measure.infinitePi μ

variable (μ) in
/-- The Hoeffding component `F_S = ∑_{T ⊆ S} (-1)^{|S \ T|} E[F | X_i, i ∈ T]` of `F` on a finite
set `S` of coordinates. -/
noncomputable def hoeffdingKeep (S : Finset ι) (F : (∀ i, Ω i) → ℝ) : (∀ i, Ω i) → ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ #(S \ T) • condKeep μ T F

/-- `E[E[F | X_A]] = E[F]`. -/
theorem integral_condKeep {F : (∀ i, Ω i) → ℝ} (hF : Integrable F (Measure.infinitePi μ))
    (A : Finset ι) :
    ∫ x, condKeep μ A F x ∂Measure.infinitePi μ = ∫ x, F x ∂Measure.infinitePi μ :=
  integral_integral_piecewise_infinitePi A hF

/-- `E[F | X_A]` is integrable. -/
theorem integrable_condKeep {F : (∀ i, Ω i) → ℝ} (hF : Integrable F (Measure.infinitePi μ))
    (A : Finset ι) : Integrable (condKeep μ A F) (Measure.infinitePi μ) :=
  (integrable_comp_piecewise_infinitePi hF A).integral_prod_left

/-- `condKeep` respects almost everywhere equality. -/
theorem condKeep_congr_ae {F G : (∀ i, Ω i) → ℝ} (hFG : F =ᵐ[Measure.infinitePi μ] G)
    (A : Finset ι) : condKeep μ A F =ᵐ[Measure.infinitePi μ] condKeep μ A G := by
  have h : (fun p : (∀ i, Ω i) × (∀ i, Ω i) => F (A.piecewise p.1 p.2)) =ᵐ[(Measure.infinitePi
      μ).prod (Measure.infinitePi μ)] fun p => G (A.piecewise p.1 p.2) :=
    (measurePreserving_piecewise_infinitePi A).quasiMeasurePreserving.ae_eq_comp hFG
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  exact integral_congr_ae hx

/-- `condKeep` commutes with finite sums of integrable functionals. -/
theorem condKeep_sum_ae {κ : Type*} (s : Finset κ) {F : κ → (∀ i, Ω i) → ℝ}
    (hF : ∀ k ∈ s, Integrable (F k) (Measure.infinitePi μ)) (A : Finset ι) :
    condKeep μ A (∑ k ∈ s, F k) =ᵐ[Measure.infinitePi μ] ∑ k ∈ s, condKeep μ A (F k) := by
  filter_upwards [(eventually_all_finset s).2 fun k hk =>
    ae_integrable_comp_piecewise_infinitePi (hF k hk) A] with x hx
  simp only [condKeep, Finset.sum_apply]
  exact integral_finsetSum s hx

/-- `E[E[F | X_B] | X_A] = E[F | X_{A ∩ B}]` almost everywhere. -/
theorem condKeep_condKeep_ae {F : (∀ i, Ω i) → ℝ} (hF : Integrable F (Measure.infinitePi μ))
    (A B : Finset ι) :
    condKeep μ A (condKeep μ B F) =ᵐ[Measure.infinitePi μ] condKeep μ (A ∩ B) F := by
  have h : ∀ x y z : ∀ i, Ω i,
      B.piecewise (A.piecewise x y) z = (A ∩ B).piecewise x (B.piecewise y z) := by
    intro x y z
    ext i
    by_cases hB : i ∈ B
    · by_cases hA : i ∈ A <;> simp [hA, hB]
    · simp [hB]
  filter_upwards [ae_integrable_comp_piecewise_infinitePi hF (A ∩ B)] with x hx
  simp only [condKeep, h]
  exact integral_integral_piecewise_infinitePi B hx

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- `E[F | X_U]` only depends on the coordinates in `U`. -/
theorem condKeep_piecewise_of_subset {U T : Finset ι} (hUT : U ⊆ T) (F : (∀ i, Ω i) → ℝ)
    (x y : ∀ i, Ω i) : condKeep μ U F (T.piecewise x y) = condKeep μ U F x := by
  have h : ∀ z : ∀ i, Ω i, U.piecewise (T.piecewise x y) z = U.piecewise x z := by
    intro z
    ext i
    by_cases hU : i ∈ U
    · simp [hU, hUT hU]
    · simp [hU]
  simp only [condKeep, h]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- `F_S` only depends on the coordinates in `S`. -/
theorem hoeffdingKeep_piecewise (S : Finset ι) (F : (∀ i, Ω i) → ℝ) (x y : ∀ i, Ω i) :
    hoeffdingKeep μ S F (S.piecewise x y) = hoeffdingKeep μ S F x := by
  simp only [hoeffdingKeep, Finset.sum_apply, Pi.smul_apply]
  exact sum_congr rfl fun T hT => by
    rw [condKeep_piecewise_of_subset (mem_powerset.1 hT)]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **Product rule**: a factor depending only on the coordinates in `A` comes out of
`E[· | X_A]`. -/
theorem condKeep_mul_of_invariant {A : Finset ι} {G : (∀ i, Ω i) → ℝ}
    (hG : ∀ x y, G (A.piecewise x y) = G x) (F : (∀ i, Ω i) → ℝ) :
    condKeep μ A (G * F) = G * condKeep μ A F := by
  ext x
  simp only [condKeep, Pi.mul_apply, hG]
  exact integral_const_mul _ _

/-- `E[F | X_A]` is measurable for measurable `F`. -/
theorem measurable_condKeep {F : (∀ i, Ω i) → ℝ} (hF : Measurable F) (A : Finset ι) :
    Measurable (condKeep μ A F) := by
  have hs : StronglyMeasurable fun p : (∀ i, Ω i) × (∀ i, Ω i) => F (A.piecewise p.1 p.2) :=
    (hF.comp (measurable_piecewise_pair A)).stronglyMeasurable
  exact (hs.integral_prod_right' (ν := Measure.infinitePi μ)).measurable

/-- `E[F | X_A]` is measurable for `σ(X_i, i ∈ A)`. -/
theorem measurable_condKeep_comap {F : (∀ i, Ω i) → ℝ} (hF : Measurable F) (A : Finset ι) :
    Measurable[MeasurableSpace.comap (A.restrict (π := Ω)) MeasurableSpace.pi]
      (condKeep μ A F) := by
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure (Measure.infinitePi μ)
  let g : (∀ j : A, Ω j) → ∀ i, Ω i := fun z i => if h : i ∈ A then z ⟨i, h⟩ else y₀ i
  have hg : Measurable g := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i ∈ A
    · simp only [g, h, dite_true]
      exact measurable_pi_apply _
    · simp only [g, h, dite_false]
      exact measurable_const
  have hcomp : condKeep μ A F = condKeep μ A F ∘ g ∘ A.restrict := by
    ext x
    have hx : g (A.restrict x) = A.piecewise x y₀ := by
      ext i
      by_cases h : i ∈ A <;> simp [g, h]
    rw [Function.comp_apply, Function.comp_apply, hx, condKeep_piecewise_of_subset subset_rfl]
  rw [hcomp]
  exact ((measurable_condKeep hF A).comp hg).comp (comap_measurable _)

/-- **`condKeep` is the conditional expectation** given `X_i, i ∈ A`. -/
theorem condKeep_ae_eq_condExp {F : (∀ i, Ω i) → ℝ} (hF : Integrable F (Measure.infinitePi μ))
    (A : Finset ι) : condKeep μ A F =ᵐ[Measure.infinitePi μ]
      (Measure.infinitePi μ)[F |
        MeasurableSpace.comap (A.restrict (π := Ω)) MeasurableSpace.pi] := by
  have hle : MeasurableSpace.comap (A.restrict (π := Ω)) MeasurableSpace.pi ≤ MeasurableSpace.pi :=
    (Finset.measurable_restrict A).comap_le
  refine ae_eq_condExp_of_forall_setIntegral_eq hle hF
    (fun B _ _ => (integrable_condKeep hF A).integrableOn) (fun B hB _ => ?_) ?_
  · have hBm : MeasurableSet B := hle B hB
    obtain ⟨C, -, rfl⟩ := hB
    have hR : ∀ x y : ∀ i, Ω i, A.restrict (A.piecewise x y) = A.restrict x := by
      intro x y
      ext j
      exact piecewise_eq_of_mem _ _ _ j.2
    have hind : (A.restrict ⁻¹' C).indicator (condKeep μ A F) =
        condKeep μ A ((A.restrict ⁻¹' C).indicator F) := by
      ext x
      classical
      simp only [condKeep, Set.indicator_apply, Set.mem_preimage, hR]
      split_ifs <;> simp
    rw [← integral_indicator hBm, ← integral_indicator hBm, hind,
      integral_condKeep (hF.indicator hBm)]
  · obtain ⟨F', hF'm, hFF'⟩ := hF.aestronglyMeasurable
    exact ⟨condKeep μ A F', (measurable_condKeep_comap hF'm.measurable A).stronglyMeasurable,
      condKeep_congr_ae hFF' A⟩

/-- `E[· | X_A]` preserves `Lᵖ`, `1 ≤ p`. -/
theorem memLp_condKeep {p : ENNReal} (hp : 1 ≤ p) {F : (∀ i, Ω i) → ℝ}
    (hF : MemLp F p (Measure.infinitePi μ)) (A : Finset ι) :
    MemLp (condKeep μ A F) p (Measure.infinitePi μ) :=
  (hF.condExp hp).ae_eq (condKeep_ae_eq_condExp (hF.integrable hp) A).symm

/-- The Hoeffding components of a functional in `Lᵖ`, `1 ≤ p`, are in `Lᵖ`. -/
theorem memLp_hoeffdingKeep {p : ENNReal} (hp : 1 ≤ p) {F : (∀ i, Ω i) → ℝ}
    (hF : MemLp F p (Measure.infinitePi μ)) (S : Finset ι) :
    MemLp (hoeffdingKeep μ S F) p (Measure.infinitePi μ) :=
  memLp_finsetSum' _ fun _ _ => (memLp_condKeep hp hF _).const_smul _

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- The components on the subsets of `A` sum to `E[F | X_A]`. -/
theorem sum_powerset_hoeffdingKeep (A : Finset ι) (F : (∀ i, Ω i) → ℝ) :
    ∑ S ∈ A.powerset, hoeffdingKeep μ S F = condKeep μ A F :=
  sum_powerset_sum_powerset_neg_one_pow (R := ℝ) A (fun T => condKeep μ T F)

private theorem sum_inter_eq_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    (f : Finset ι → M) {a : ι} {S T : Finset ι} (haS : a ∈ S) (haT : a ∉ T) :
    ∑ U ∈ S.powerset, (-1 : ℝ) ^ #(S \ U) • f (T ∩ U) = 0 := by
  rw [← insert_erase haS, sum_powerset_insert (notMem_erase a S), ← sum_add_distrib]
  refine sum_eq_zero fun U hU => ?_
  have haU : a ∉ U := fun h => notMem_erase a S (mem_powerset.1 hU h)
  have h3 : a ∉ S.erase a \ U := fun h => notMem_erase a S (mem_sdiff.1 h).1
  rw [inter_insert_of_notMem haT, insert_sdiff_of_notMem _ haU, card_insert_of_notMem h3,
    insert_sdiff_insert, sdiff_insert_of_notMem (notMem_erase a S), pow_succ, mul_neg_one,
    neg_smul, neg_add_cancel]

/-- `E[F_S | X_T] = 0` if `S ⊄ T`. -/
theorem condKeep_hoeffdingKeep_of_mem_of_notMem {F : (∀ i, Ω i) → ℝ}
    (hF : Integrable F (Measure.infinitePi μ)) {a : ι} {S T : Finset ι} (haS : a ∈ S)
    (haT : a ∉ T) : condKeep μ T (hoeffdingKeep μ S F) =ᵐ[Measure.infinitePi μ] 0 := by
  have h1 := condKeep_sum_ae (μ := μ) S.powerset
    (fun U _ => (integrable_condKeep hF U).smul ((-1 : ℝ) ^ #(S \ U))) T
  have h2 : ∀ᵐ x ∂Measure.infinitePi μ, ∀ U ∈ S.powerset,
      condKeep μ T (condKeep μ U F) x = condKeep μ (T ∩ U) F x :=
    (eventually_all_finset _).2 fun U _ => condKeep_condKeep_ae hF _ _
  filter_upwards [h1, h2] with x hx1 hx2
  have h0 := congrFun (sum_inter_eq_zero (fun U => condKeep μ U F) haS haT) x
  rw [Pi.zero_apply] at h0
  rw [hoeffdingKeep, hx1, Pi.zero_apply, ← h0]
  simp only [Finset.sum_apply, Pi.smul_apply]
  refine sum_congr rfl fun U hU => ?_
  rw [← hx2 U hU]
  simp only [condKeep, Pi.smul_apply, smul_eq_mul]
  exact integral_const_mul _ _

/-- **Orthogonality** of the Hoeffding components on an infinite product. -/
theorem integral_hoeffdingKeep_mul_hoeffdingKeep {F G : (∀ i, Ω i) → ℝ}
    (hF : MemLp F 2 (Measure.infinitePi μ)) (hG : MemLp G 2 (Measure.infinitePi μ))
    {S T : Finset ι} (hST : S ≠ T) :
    ∫ x, hoeffdingKeep μ S F x * hoeffdingKeep μ T G x ∂Measure.infinitePi μ = 0 := by
  have key : ∀ {F G : (∀ i, Ω i) → ℝ}, MemLp F 2 (Measure.infinitePi μ) →
      MemLp G 2 (Measure.infinitePi μ) → ∀ {S T : Finset ι} {a : ι}, a ∈ S → a ∉ T →
      ∫ x, hoeffdingKeep μ S F x * hoeffdingKeep μ T G x ∂Measure.infinitePi μ = 0 := by
    intro F G hF hG S T a haS haT
    have hint : Integrable (hoeffdingKeep μ T G * hoeffdingKeep μ S F)
        (Measure.infinitePi μ) :=
      (memLp_hoeffdingKeep one_le_two hG T).integrable_mul (memLp_hoeffdingKeep one_le_two hF S)
    have h := integral_condKeep hint T
    rw [condKeep_mul_of_invariant (hoeffdingKeep_piecewise T G)] at h
    simp_rw [mul_comm (hoeffdingKeep μ S F _)]
    change ∫ x, (hoeffdingKeep μ T G * hoeffdingKeep μ S F) x ∂Measure.infinitePi μ = 0
    rw [← h]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [condKeep_hoeffdingKeep_of_mem_of_notMem (hF.integrable one_le_two) haS haT]
      with x hx
    simp [hx]
  by_cases h : S ⊆ T
  · obtain ⟨a, haT, haS⟩ := not_subset.1 fun h' => hST (subset_antisymm h h')
    simp_rw [mul_comm (hoeffdingKeep μ S F _)]
    exact key hG hF haT haS
  · obtain ⟨a, haS, haT⟩ := not_subset.1 h
    exact key hF hG haS haT

/-- **Pythagoras** for the partial sums: `E[(∑_{S ⊆ A} F_S)²] = ∑_{S ⊆ A} E[F_S²]`. -/
theorem integral_sq_sum_powerset_hoeffdingKeep {F : (∀ i, Ω i) → ℝ}
    (hF : MemLp F 2 (Measure.infinitePi μ)) (A : Finset ι) :
    ∫ x, (∑ S ∈ A.powerset, hoeffdingKeep μ S F x) ^ 2 ∂Measure.infinitePi μ =
      ∑ S ∈ A.powerset, ∫ x, hoeffdingKeep μ S F x ^ 2 ∂Measure.infinitePi μ := by
  have hint : ∀ S T : Finset ι,
      Integrable (fun x => hoeffdingKeep μ S F x * hoeffdingKeep μ T F x)
        (Measure.infinitePi μ) := fun S T =>
    (memLp_hoeffdingKeep one_le_two hF S).integrable_mul (memLp_hoeffdingKeep one_le_two hF T)
  simp_rw [sq, sum_mul_sum]
  rw [integral_finsetSum _ fun S _ => integrable_finsetSum _ fun T _ => hint S T]
  refine sum_congr rfl fun S hS => ?_
  rw [integral_finsetSum _ fun T _ => hint S T,
    sum_eq_single S (fun T _ hT => integral_hoeffdingKeep_mul_hoeffdingKeep hF hF (Ne.symm hT))
      (fun h => absurd hS h)]

end InfinitePi

/-! ### The chaos expansion for a sequence of independent variables -/

section Nat

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

omit [∀ n, MeasurableSpace (Ω n)] in
/-- The coordinates generate the product σ-algebra: `⨆ n, σ(X_0, …, X_n) = 𝓕`. -/
theorem iSup_piLE_eq_pi [∀ n, MeasurableSpace (Ω n)] :
    ⨆ n, (Filtration.piLE (X := Ω) n : MeasurableSpace (∀ n, Ω n)) = MeasurableSpace.pi := by
  refine le_antisymm (iSup_le fun n => Filtration.piLE.le n) (iSup_le fun i => ?_)
  refine le_trans (Measurable.comap_le ?_) (le_iSup _ i)
  have h : (fun x : ∀ n, Ω n => x i) =
      (fun z : ∀ j : Set.Iic i, Ω j => z ⟨i, Set.mem_Iic.2 le_rfl⟩) ∘ Preorder.restrictLe i := rfl
  rw [h]
  exact (measurable_pi_apply _).comp (comap_measurable _)

/-- `condKeep` on `{0, …, n}` is the conditional expectation given `X_0, …, X_n`. -/
theorem condKeep_Iic_ae_eq_condExp {F : (∀ n, Ω n) → ℝ}
    (hF : Integrable F (Measure.infinitePi μ)) (n : ℕ) :
    condKeep μ (Finset.Iic n) F =ᵐ[Measure.infinitePi μ]
      (Measure.infinitePi μ)[F | Filtration.piLE n] := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  exact condKeep_ae_eq_condExp hF _

/-- **Chaos expansion**: for `F ∈ L²`, the partial sums `∑_{S ⊆ {0, …, n}} F_S` of the Hoeffding
decomposition converge to `F` in `L²`. -/
theorem tendsto_eLpNorm_sum_hoeffdingKeep_sub {F : (∀ n, Ω n) → ℝ}
    (hF : MemLp F 2 (Measure.infinitePi μ)) :
    Tendsto (fun n => eLpNorm (∑ S ∈ (Finset.Iic n).powerset, hoeffdingKeep μ S F - F) 2
      (Measure.infinitePi μ)) atTop (𝓝 0) := by
  have h := tendsto_eLpNorm_condExp_sub (ℱ := Filtration.piLE) iSup_piLE_eq_pi one_le_two
    ENNReal.ofNat_ne_top hF
  refine h.congr fun n => (eLpNorm_congr_ae ?_).symm
  filter_upwards [condKeep_Iic_ae_eq_condExp (hF.integrable one_le_two) n] with x hx
  rw [Pi.sub_apply, Pi.sub_apply, sum_powerset_hoeffdingKeep, hx]

private theorem integral_sq_eq_toReal_eLpNorm_sq {α : Type*} {m : MeasurableSpace α}
    {P : Measure α} {h : α → ℝ} (hh : AEStronglyMeasurable h P) :
    ∫ x, h x ^ 2 ∂P = (eLpNorm h 2 P).toReal ^ 2 := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hh]
  have hnn : 0 ≤ ∫ x, ‖h x‖ ^ (2 : ENNReal).toReal ∂P :=
    integral_nonneg fun x => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  simp

/-- **Parseval identity** for the chaos expansion: `E[F²] = lim_n ∑_{S ⊆ {0, …, n}} E[F_S²]`. -/
theorem tendsto_sum_integral_sq_hoeffdingKeep {F : (∀ n, Ω n) → ℝ}
    (hF : MemLp F 2 (Measure.infinitePi μ)) :
    Tendsto (fun n => ∑ S ∈ (Finset.Iic n).powerset,
        ∫ x, hoeffdingKeep μ S F x ^ 2 ∂Measure.infinitePi μ) atTop
      (𝓝 (∫ x, F x ^ 2 ∂Measure.infinitePi μ)) := by
  have hsum : ∀ n x, ∑ S ∈ (Finset.Iic n).powerset, hoeffdingKeep μ S F x =
      condKeep μ (Finset.Iic n) F x := fun n x => by
    rw [← Finset.sum_apply, sum_powerset_hoeffdingKeep]
  have h0 : Tendsto (fun n => ∫ x, (condKeep μ (Finset.Iic n) F x - F x) ^ 2
      ∂Measure.infinitePi μ) atTop (𝓝 0) := by
    have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_eLpNorm_sum_hoeffdingKeep_sub hF)).pow 2
    rw [ENNReal.toReal_zero, zero_pow two_ne_zero] at h
    refine h.congr fun n => ?_
    have hm := ((memLp_finsetSum' (Finset.Iic n).powerset fun S _ =>
      memLp_hoeffdingKeep one_le_two hF S).sub hF).aestronglyMeasurable
    rw [Function.comp_apply, ← integral_sq_eq_toReal_eLpNorm_sq hm]
    simp only [Pi.sub_apply, Finset.sum_apply, hsum]
  have key : ∀ n, ∑ S ∈ (Finset.Iic n).powerset,
      ∫ x, hoeffdingKeep μ S F x ^ 2 ∂Measure.infinitePi μ = ∫ x, F x ^ 2 ∂Measure.infinitePi μ -
        ∫ x, (condKeep μ (Finset.Iic n) F x - F x) ^ 2 ∂Measure.infinitePi μ := by
    intro n
    rw [← integral_sq_sum_powerset_hoeffdingKeep hF]
    simp_rw [hsum]
    set Φ := condKeep μ (Finset.Iic n) F
    have hΦ : MemLp Φ 2 (Measure.infinitePi μ) := memLp_condKeep one_le_two hF _
    have hΦF : ∫ x, Φ x * F x ∂Measure.infinitePi μ = ∫ x, Φ x * Φ x ∂Measure.infinitePi μ := by
      have h := integral_condKeep (hΦ.integrable_mul hF) (Finset.Iic n)
      rw [condKeep_mul_of_invariant (condKeep_piecewise_of_subset subset_rfl F)] at h
      exact h.symm
    have e : ∀ x, (Φ x - F x) ^ 2 = (F x ^ 2 - Φ x * Φ x) - 2 * (Φ x * F x - Φ x * Φ x) := by
      intro x
      ring
    have i1 : Integrable (fun x => F x ^ 2) (Measure.infinitePi μ) := hF.integrable_sq
    have i2 : Integrable (fun x => Φ x * Φ x) (Measure.infinitePi μ) := hΦ.integrable_mul hΦ
    have i3 : Integrable (fun x => Φ x * F x) (Measure.infinitePi μ) := hΦ.integrable_mul hF
    have i12 : Integrable (fun x => F x ^ 2 - Φ x * Φ x) (Measure.infinitePi μ) := i1.sub i2
    have i32 : Integrable (fun x => 2 * (Φ x * F x - Φ x * Φ x)) (Measure.infinitePi μ) :=
      (i3.sub i2).const_mul 2
    simp_rw [e]
    rw [integral_sub i12 i32, integral_const_mul, integral_sub i3 i2, integral_sub i1 i2, hΦF]
    simp only [sq]
    ring
  have h := (tendsto_const_nhds (x := ∫ x, F x ^ 2 ∂Measure.infinitePi μ)).sub h0
  rw [sub_zero] at h
  exact h.congr fun n => (key n).symm

end Nat

end ProbabilityTheory.ProductMalliavin
