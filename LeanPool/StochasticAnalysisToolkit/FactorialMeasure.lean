/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import TauCeti.MeasureTheory.Measure.Measurability
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import LeanPool.PoissonClarkOcone.Mecke

/-!
# Factorial measures of a counting measure, with multiplicities

For `μ = ∑ᵢ δ_{xᵢ}`, the points `xᵢ` being possibly repeated, the `k`-th factorial measure is

  `μ^{(k)} = ∑ δ_{(x_{i₁}, …, x_{i_k})}`, the sum over the `k`-tuples of distinct *indices*.

* `PoissonMecke.removePoint μ x` removes one unit of mass at `x`: one occurrence of the point `x`.
* `PoissonMecke.factorialMeasure μ k` is defined for every measure `μ` by recursion on `k`: choose
  the first point `x` with `μ`, then the other ones with `removePoint μ x`.
* `PoissonMecke.factorialMeasure_sum_dirac`: for `μ = ∑ᵢ δ_{xᵢ}` this is the sum above.
* `PoissonMecke.factorialMeasure_restrict_injective`: on the tuples of pairwise distinct points it
  is the product measure `μ^{⊗k}`.
* `PoissonMecke.lintegral_factorialMeasure`, `PoissonMecke.measurable_factorialLIntegral`: integrals
  against it are iterated integrals, which depend measurably on `μ`.

## Source

G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2017,
doi:10.1017/9781316104477, (4.5) (numbering of the authors' version of 21 August 2017). Their
Proposition 4.3 defines `μ^{(k)}` on a general space by the recursion (4.9), which adds the new
point last and subtracts the points already chosen. Here the new point comes first and the mass is
removed from the measure. Both give (4.5) for a sum of Dirac measures.

## Measurability

Measurability of `μ ↦ ∫ g(y, μ) μ(dy)` is only proved for the part of `μ` that is finite on each
piece of a countable partition (`PoissonMecke.sfPart`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability.PoissonMecke

universe u

variable {X : Type u} [MeasurableSpace X]

/-! ### Measurability of `μ ↦ ∫ g(y, μ) μ(dy)` on finite measures -/

/-- The normalised finite part of a measure: `μ / μ(X)` if `μ` is finite, `0` otherwise. -/
def normKernel : Kernel (Measure X) X where
  toFun μ := by
    classical
    exact if μ univ < ∞ then (μ univ)⁻¹ • μ else 0
  measurable' := by
    classical
    refine Measurable.ite (measurableSet_lt (Measure.measurable_coe .univ) measurable_const)
      (Measure.measurable_of_measurable_coe _ fun s hs => ?_) measurable_const
    simp only [_root_.smul_apply, smul_eq_mul]
    exact (Measure.measurable_coe .univ).inv.mul (Measure.measurable_coe hs)

instance : IsFiniteKernel (normKernel (X := X)) := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun μ => ?_⟩⟩
  simp only [normKernel, Kernel.coe_mk]
  split_ifs with h
  · simp only [_root_.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _
  · simp

/-- The finite part of a measure: itself if finite, `0` otherwise. -/
def finPart (μ : Measure X) : Measure X := by
  classical
  exact if μ univ < ∞ then μ else 0

theorem finPart_of_lt_top {μ : Measure X} (h : μ univ < ∞) : finPart μ = μ := by
  simp [finPart, h]

theorem finPart_eq_smul (μ : Measure X) : finPart μ = μ univ • normKernel μ := by
  simp only [finPart, normKernel, Kernel.coe_mk]
  split_ifs with h
  · by_cases h0 : μ univ = 0
    · rw [Measure.measure_univ_eq_zero.mp h0]; simp
    · rw [smul_smul, ENNReal.mul_inv_cancel h0 h.ne, one_smul]
  · simp

/-- Integrals against the finite part of a measurably parametrised measure are measurable. -/
theorem measurable_lintegral_finPart {β : Type*} [MeasurableSpace β] {f : β → Measure X}
    (hf : Measurable f) {G : β → X → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    Measurable fun b => ∫⁻ y, G b y ∂finPart (f b) := by
  simp_rw [finPart_eq_smul, lintegral_smul_measure]
  refine ((Measure.measurable_coe .univ).comp hf).mul ?_
  exact Measurable.lintegral_kernel_prod_right (κ := normKernel.comap f hf) hG

/-! ### Locally finite parts -/

/-- The part of `μ` that is finite on each piece of the disjointed spanning sequence of `Λ`:
`∑ₙ finPart (μ|_{Dₙ})`. It equals `μ` when every `μ(Dₙ)` is finite (`sfPart_eq_self`). -/
def sfPart (Λ : Measure X) [SigmaFinite Λ] (μ : Measure X) : Measure X :=
  Measure.sum fun n => finPart (μ.restrict (disjointed (spanningSets Λ) n))

theorem sfPart_eq_self (Λ : Measure X) [SigmaFinite Λ] {μ : Measure X}
    (h : ∀ n, μ (disjointed (spanningSets Λ) n) < ∞) : sfPart Λ μ = μ := by
  have e : ∀ n, finPart (μ.restrict (disjointed (spanningSets Λ) n)) =
      μ.restrict (disjointed (spanningSets Λ) n) := fun n =>
    finPart_of_lt_top (by rw [Measure.restrict_apply_univ]; exact h n)
  simp_rw [sfPart, e]
  exact sum_restrict_disjointed_spanningSets μ Λ

/-- Integrals against the locally finite part of a measurably parametrised measure are
measurable. -/
theorem measurable_lintegral_sfPart (Λ : Measure X) [SigmaFinite Λ] {β : Type*}
    [MeasurableSpace β] {f : β → Measure X} (hf : Measurable f) {G : β → X → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) :
    Measurable fun b => ∫⁻ y, G b y ∂sfPart Λ (f b) := by
  simp_rw [sfPart, lintegral_sum_measure]
  refine Measurable.tsum fun n => measurable_lintegral_finPart ?_ hG
  exact (Measure.measurable_restrict
    (MeasurableSet.disjointed (fun k => measurableSet_spanningSets Λ k) n)).comp hf

/-- The locally finite part depends measurably on the measure. -/
theorem measurable_sfPart (Λ : Measure X) [SigmaFinite Λ] : Measurable (sfPart Λ) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hG : Measurable (Function.uncurry fun (_ : Measure X) (y : X) =>
      A.indicator (1 : X → ℝ≥0∞) y) := (measurable_one.indicator hA).comp measurable_snd
  convert measurable_lintegral_sfPart Λ measurable_id hG using 2 with μ
  exact (lintegral_indicator_one hA).symm

theorem sfPart_lt_top (Λ : Measure X) [SigmaFinite Λ] (μ : Measure X) (n : ℕ) :
    sfPart Λ μ (disjointed (spanningSets Λ) n) < ∞ := by
  have hD : ∀ n, MeasurableSet (disjointed (spanningSets Λ) n) := fun n =>
    MeasurableSet.disjointed (fun k => measurableSet_spanningSets Λ k) n
  rw [sfPart, Measure.sum_apply _ (hD n), tsum_eq_single n]
  · unfold finPart
    split_ifs with h
    · exact (measure_mono (subset_univ _)).trans_lt h
    · simp
  · intro m hm
    unfold finPart
    split_ifs
    · rw [Measure.restrict_apply (hD n),
        (disjoint_disjointed (spanningSets Λ) hm.symm).inter_eq, measure_empty]
    · simp

/-- The finiteness on each piece makes the locally finite part σ-finite. -/
theorem sigmaFinite_of_forall_lt_top (Λ : Measure X) [SigmaFinite Λ] {μ : Measure X}
    (h : ∀ n, μ (disjointed (spanningSets Λ) n) < ∞) : SigmaFinite μ :=
  ⟨⟨⟨disjointed (spanningSets Λ), fun _ => trivial, h, by
    rw [iUnion_disjointed, iUnion_spanningSets]⟩⟩⟩

/-! ### Removing one occurrence of a point -/

/-- `μ` with one unit of mass removed at `x` (all the mass at `x` if it is at most one). For a
counting measure this removes one occurrence of the point `x`. -/
def removePoint (μ : Measure X) (x : X) : Measure X :=
  μ.restrict {x}ᶜ + (μ {x} - 1) • Measure.dirac x

theorem removePoint_le [MeasurableSingletonClass X] (μ : Measure X) (x : X) :
    removePoint μ x ≤ μ := by
  calc removePoint μ x ≤ μ.restrict {x}ᶜ + μ {x} • Measure.dirac x := by
        unfold removePoint
        gcongr
        exact tsub_le_self
    _ = μ := by
        rw [← Measure.restrict_singleton, add_comm]
        exact Measure.restrict_add_restrict_compl (measurableSet_singleton x)

/-- Adding a point and removing it changes nothing. -/
@[simp]
theorem removePoint_add_dirac [MeasurableSingletonClass X] (μ : Measure X) (x : X) :
    removePoint (μ + Measure.dirac x) x = μ := by
  have h0 : (Measure.dirac x).restrict ({x}ᶜ : Set X) = 0 := by
    rw [Measure.restrict_eq_zero]
    simp
  have h1 : (μ + Measure.dirac x) {x} - 1 = μ {x} := by
    rw [add_apply, Measure.dirac_apply_of_mem (mem_singleton x)]
    exact ENNReal.add_sub_cancel_right ENNReal.one_ne_top
  rw [removePoint, h1, Measure.restrict_add, h0, add_zero, ← Measure.restrict_singleton, add_comm]
  exact Measure.restrict_add_restrict_compl (measurableSet_singleton x)

theorem removePoint_restrict_compl [MeasurableSingletonClass X] (μ : Measure X) (x : X) :
    (removePoint μ x).restrict {x}ᶜ = μ.restrict {x}ᶜ := by
  have h0 : (Measure.dirac x).restrict ({x}ᶜ : Set X) = 0 := by
    rw [Measure.restrict_eq_zero]
    simp
  rw [removePoint, Measure.restrict_add, Measure.restrict_smul, h0, smul_zero, add_zero,
    Measure.restrict_restrict (measurableSet_singleton x).compl, inter_self]

/-- Removing a point of a measurably parametrised, locally finite measure is measurable. -/
theorem measurable_removePoint [MeasurableEq X] (Λ : Measure X) [SigmaFinite Λ] {β : Type*}
    [MeasurableSpace β] {m : β → Measure X} (hm : Measurable m)
    (hfin : ∀ b n, m b (disjointed (spanningSets Λ) n) < ∞) {v : β → X} (hv : Measurable v) :
    Measurable fun b => removePoint (m b) (v b) := by
  have hdiag : MeasurableSet {p : β × X | p.2 = v p.1} :=
    measurableSet_eq_fun measurable_snd (hv.comp measurable_fst)
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have h1 : Measurable fun b => m b (A ∩ {v b}ᶜ) := by
    have hG : Measurable (Function.uncurry fun (b : β) (y : X) =>
        {p : β × X | p.2 ∈ A ∧ p.2 ≠ v p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (b, y)) :=
      measurable_const.indicator ((measurable_snd hA).inter hdiag.compl)
    convert measurable_lintegral_sfPart Λ hm hG using 2 with b
    rw [sfPart_eq_self Λ (hfin b),
      ← lintegral_indicator_one (hA.inter (measurableSet_singleton (v b)).compl)]
    rfl
  have h2 : Measurable fun b => m b {v b} := by
    have hG : Measurable (Function.uncurry fun (b : β) (y : X) =>
        {p : β × X | p.2 = v p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (b, y)) :=
      measurable_const.indicator hdiag
    convert measurable_lintegral_sfPart Λ hm hG using 2 with b
    rw [sfPart_eq_self Λ (hfin b), ← lintegral_indicator_one (measurableSet_singleton (v b))]
    rfl
  have h3 : Measurable fun b => Measure.dirac (v b) A :=
    (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp hv)
  simp only [removePoint, add_apply, smul_apply, smul_eq_mul, Measure.restrict_apply hA]
  exact h1.add ((h2.sub_const 1).mul h3)

/-! ### Factorial measures -/

/-- The `k`-th factorial measure `μ^{(k)}` on `X^k`: the first point `x` is chosen with `μ`, the
other ones with the factorial measure of `μ` without one occurrence of `x`. For `μ = ∑ᵢ δ_{xᵢ}` it
is the sum of the Dirac measures at `(x_{i₁}, …, x_{i_k})` over the tuples of distinct indices
(`factorialMeasure_sum_dirac`), which is Last–Penrose, *Lectures on the Poisson Process*, (4.5). -/
def factorialMeasure (μ : Measure X) : (k : ℕ) → Measure (Fin k → X)
  | 0 => Measure.dirac Fin.elim0
  | k + 1 => μ.bind fun x => (factorialMeasure (removePoint μ x) k).map (Fin.cons x)

/-- The iterated integral that computes integrals against `factorialMeasure`. -/
def factorialLIntegral (μ : Measure X) : (k : ℕ) → ((Fin k → X) → ℝ≥0∞) → ℝ≥0∞
  | 0, f => f Fin.elim0
  | k + 1, f => ∫⁻ x, factorialLIntegral (removePoint μ x) k (fun y => f (Fin.cons x y)) ∂μ

theorem factorialMeasure_zero (μ : Measure X) :
    factorialMeasure μ 0 = Measure.dirac Fin.elim0 := rfl

theorem factorialMeasure_succ (μ : Measure X) (k : ℕ) :
    factorialMeasure μ (k + 1) =
      μ.bind fun x => (factorialMeasure (removePoint μ x) k).map (Fin.cons x) := rfl

theorem factorialLIntegral_zero (μ : Measure X) (f : (Fin 0 → X) → ℝ≥0∞) :
    factorialLIntegral μ 0 f = f Fin.elim0 := rfl

theorem factorialLIntegral_succ (μ : Measure X) (k : ℕ) (f : (Fin (k + 1) → X) → ℝ≥0∞) :
    factorialLIntegral μ (k + 1) f =
      ∫⁻ x, factorialLIntegral (removePoint μ x) k (fun y => f (Fin.cons x y)) ∂μ := rfl

theorem measurable_finCons {k : ℕ} :
    Measurable fun q : X × (Fin k → X) => (Fin.cons q.1 q.2 : Fin (k + 1) → X) := by
  refine measurable_pi_iff.2 fun j => ?_
  induction j using Fin.cases with
  | zero => simpa using measurable_fst
  | succ i => simpa using (show Measurable fun q : X × (Fin k → X) => q.2 i by fun_prop)

/-- Iterated integrals against the factorial measures of a measurably parametrised, locally finite
measure are measurable. -/
theorem measurable_factorialLIntegral {X : Type u} [MeasurableSpace X] [MeasurableEq X]
    (Λ : Measure X) [SigmaFinite Λ] (k : ℕ) :
    ∀ {β : Type u} [MeasurableSpace β] {m : β → Measure X}, Measurable m →
      (∀ b n, m b (disjointed (spanningSets Λ) n) < ∞) →
      ∀ {F : β → (Fin k → X) → ℝ≥0∞}, Measurable (Function.uncurry F) →
        Measurable fun b => factorialLIntegral (m b) k (F b) := by
  induction k with
  | zero =>
    intro β _ m _ _ F hF
    exact hF.comp (measurable_id.prodMk measurable_const)
  | succ k ih =>
    intro β _ m hm hfin F hF
    have hG : Measurable fun p : β × X =>
        factorialLIntegral (removePoint (m p.1) p.2) k (fun y => F p.1 (Fin.cons p.2 y)) := by
      refine ih (measurable_removePoint Λ (hm.comp measurable_fst) (fun p => hfin p.1)
        measurable_snd) (fun p n => (removePoint_le _ _ _).trans_lt (hfin p.1 n)) ?_
      exact hF.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_finCons.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    convert measurable_lintegral_sfPart Λ hm
      (G := fun b x => factorialLIntegral (removePoint (m b) x) k fun y => F b (Fin.cons x y))
      hG using 2 with b
    rw [sfPart_eq_self Λ (hfin b), factorialLIntegral_succ]

private theorem lt_top_disjointed_spanningSets (μ : Measure X) [SigmaFinite μ] (n : ℕ) :
    μ (disjointed (spanningSets μ) n) < ∞ :=
  (measure_mono (disjointed_subset _ n)).trans_lt (measure_spanningSets_lt_top μ n)

private theorem measurable_finCons_left {k : ℕ} (x : X) :
    Measurable fun y : Fin k → X => (Fin.cons x y : Fin (k + 1) → X) :=
  measurable_finCons.comp measurable_prodMk_left

/-- Integrals against the factorial measures of a σ-finite measure are iterated integrals. -/
theorem lintegral_factorialMeasure [MeasurableEq X] (μ : Measure X) [SigmaFinite μ] (k : ℕ)
    {f : (Fin k → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂factorialMeasure μ k = factorialLIntegral μ k f := by
  induction k generalizing μ with
  | zero => rw [factorialMeasure_zero, lintegral_dirac' _ hf, factorialLIntegral_zero]
  | succ k ih =>
    have hσ : ∀ x, SigmaFinite (removePoint μ x) := fun x =>
      Measure.sigmaFinite_of_le μ (removePoint_le μ x)
    have hmeas : Measurable fun x =>
        (factorialMeasure (removePoint μ x) k).map (Fin.cons x : _ → Fin (k + 1) → X) := by
      refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
      have hF : Measurable (Function.uncurry fun (x : X) (y : Fin k → X) =>
          A.indicator (1 : (Fin (k + 1) → X) → ℝ≥0∞) (Fin.cons x y)) :=
        (measurable_one.indicator hA).comp measurable_finCons
      convert measurable_factorialLIntegral μ k
        (measurable_removePoint μ (measurable_const (a := μ))
          (fun _ => lt_top_disjointed_spanningSets μ) measurable_id)
        (fun x n => (removePoint_le _ _ _).trans_lt (lt_top_disjointed_spanningSets μ n))
        hF using 2 with x
      rw [← lintegral_indicator_one hA,
        lintegral_map (measurable_one.indicator hA) (measurable_finCons_left x)]
      exact ih (removePoint μ x) ((measurable_one.indicator hA).comp (measurable_finCons_left x))
    rw [factorialMeasure_succ, Measure.lintegral_bind hmeas.aemeasurable hf.aemeasurable,
      factorialLIntegral_succ]
    refine lintegral_congr fun x => ?_
    rw [lintegral_map hf (measurable_finCons_left x)]
    exact ih (removePoint μ x) (hf.comp (measurable_finCons_left x))

/-! ### Sums of Dirac measures -/

/-- An injective `(k + 1)`-tuple of indices is a first index `j` and an injective `k`-tuple of
indices different from `j`. -/
def finSuccEmbeddingEquiv (ι : Type*) (k : ℕ) :
    (Σ j : ι, Fin k ↪ ({j}ᶜ : Set ι)) ≃ (Fin (k + 1) ↪ ι) where
  toFun p := ⟨Fin.cons p.1 fun i => (p.2 i : ι), Fin.cons_injective_iff.2
    ⟨by rintro ⟨i, hi⟩; exact (p.2 i).property hi, Subtype.val_injective.comp p.2.injective⟩⟩
  invFun e := ⟨e 0, ⟨fun i => ⟨e i.succ, fun h => Fin.succ_ne_zero i (e.injective h)⟩,
    fun i j h => Fin.succ_injective _ (e.injective (congrArg Subtype.val h))⟩⟩
  left_inv p := by
    obtain ⟨j, e⟩ := p
    rfl
  right_inv e := by
    ext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl

theorem factorialLIntegral_sum_dirac [MeasurableSingletonClass X] (k : ℕ) {ι : Type*}
    (x : ι → X) (f : (Fin k → X) → ℝ≥0∞) :
    factorialLIntegral (Measure.sum fun i => Measure.dirac (x i)) k f =
      ∑' e : Fin k ↪ ι, f (x ∘ e) := by
  induction k generalizing ι with
  | zero =>
    rw [factorialLIntegral_zero, tsum_eq_single (Function.Embedding.ofIsEmpty)
      (fun e he => absurd (Subsingleton.elim _ _) he)]
    exact congrArg f (Subsingleton.elim _ _)
  | succ k ih =>
    have hrem : ∀ j, removePoint (Measure.sum fun i => Measure.dirac (x i)) (x j) =
        Measure.sum fun i : ({j}ᶜ : Set ι) => Measure.dirac (x i) := by
      intro j
      have h := Measure.sum_add_sum_compl {j} fun i => Measure.dirac (x i)
      have h1 : (Measure.sum fun i : ({j} : Set ι) => Measure.dirac (x i)) =
          Measure.dirac (x j) := by
        ext A hA
        rw [Measure.sum_apply _ hA]
        exact tsum_singleton j fun i => Measure.dirac (x i) A
      rw [← h, h1, add_comm, removePoint_add_dirac]
    rw [factorialLIntegral_succ, lintegral_sum_measure,
      ← (finSuccEmbeddingEquiv ι k).tsum_eq, tsum_sigma']
    refine tsum_congr fun j => ?_
    rw [lintegral_dirac, hrem j, ih]
    refine tsum_congr fun e => congrArg f (funext fun i => ?_)
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl

/-- **The factorial measures count multiplicities**: if `μ = ∑ᵢ δ_{xᵢ}` is σ-finite, the points
`xᵢ` being possibly repeated, then `μ^{(k)}` is the sum of the Dirac measures at
`(x_{i₁}, …, x_{i_k})` over the `k`-tuples of distinct indices. This is Last–Penrose, *Lectures on
the Poisson Process*, (4.5). -/
theorem factorialMeasure_sum_dirac [MeasurableEq X] {ι : Type*} (x : ι → X)
    [SigmaFinite (Measure.sum fun i => Measure.dirac (x i))] (k : ℕ) :
    factorialMeasure (Measure.sum fun i => Measure.dirac (x i)) k =
      Measure.sum fun e : Fin k ↪ ι => Measure.dirac (x ∘ e) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_factorialMeasure _ k hf, factorialLIntegral_sum_dirac, lintegral_sum_measure]
  exact tsum_congr fun e => (lintegral_dirac' _ hf).symm

/-! ### Tuples of pairwise distinct points -/

/-- The set of injective `k`-tuples is measurable for a measurable diagonal. -/
theorem measurableSet_injective [MeasurableEq X] (k : ℕ) :
    MeasurableSet {x : Fin k → X | Function.Injective x} := by
  have e : {x : Fin k → X | Function.Injective x} =
      ⋂ i, ⋂ j, {x : Fin k → X | x i = x j → i = j} := by
    ext x
    simp [Function.Injective]
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, imp_false]
    exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

/-- The first coordinate of a product measure on `X^{k+1}`, integrated last. -/
theorem lintegral_pi_finCons (μ : Measure X) [SigmaFinite μ] (k : ℕ)
    {f : (Fin (k + 1) → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂Measure.pi (fun _ => μ) =
      ∫⁻ x, ∫⁻ y, f (Fin.cons x y) ∂Measure.pi (fun _ => μ) ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => X) 0
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0
  calc _ = ∫⁻ q, f (e.symm q) ∂μ.prod (Measure.pi fun _ => μ) :=
        ((MeasurePreserving.symm e mp).lintegral_comp_emb e.symm.measurableEmbedding _).symm
    _ = _ := lintegral_prod _ (hf.comp e.symm.measurable).aemeasurable
    _ = _ := by
      refine lintegral_congr fun x => lintegral_congr fun y => congrArg f ?_
      simp [e, MeasurableEquiv.piFinSuccAbove]

/-- On the tuples of pairwise distinct points, the factorial measure of a σ-finite measure is the
product measure. -/
theorem factorialMeasure_restrict_injective [MeasurableEq X] (μ : Measure X) [SigmaFinite μ]
    (k : ℕ) : (factorialMeasure μ k).restrict {x | Function.Injective x} =
      (Measure.pi fun _ => μ).restrict {x | Function.Injective x} := by
  suffices H : ∀ f : (Fin k → X) → ℝ≥0∞, Measurable f →
      factorialLIntegral μ k ({x | Function.Injective x}.indicator f) =
        ∫⁻ x, {x | Function.Injective x}.indicator f x ∂Measure.pi fun _ => μ by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hI := measurableSet_injective (X := X) k
    rw [← lintegral_indicator hI, ← lintegral_indicator hI,
      lintegral_factorialMeasure _ k (hf.indicator hI), H f hf]
  induction k generalizing μ with
  | zero =>
    intro f hf
    rw [Measure.pi_of_empty _ (Fin.elim0 : Fin 0 → X),
      lintegral_dirac' _ (hf.indicator (measurableSet_injective 0)), factorialLIntegral_zero]
  | succ k ih =>
    intro f hf
    rw [factorialLIntegral_succ,
      lintegral_pi_finCons μ k (hf.indicator (measurableSet_injective _))]
    refine lintegral_congr fun x => ?_
    have := Measure.sigmaFinite_of_le μ (removePoint_le μ x)
    let U : Set (Fin k → X) := univ.pi fun _ => {x}ᶜ
    have hU : MeasurableSet U :=
      MeasurableSet.univ_pi fun _ => (measurableSet_singleton x).compl
    have hfx : Measurable fun y : Fin k → X => f (Fin.cons x y) :=
      hf.comp (measurable_finCons_left x)
    have hind : (fun y : Fin k → X =>
        {z : Fin (k + 1) → X | Function.Injective z}.indicator f (Fin.cons x y)) =
        {y | Function.Injective y}.indicator (U.indicator fun y => f (Fin.cons x y)) := by
      funext y
      have hiff : Function.Injective (Fin.cons x y : Fin (k + 1) → X) ↔
          Function.Injective y ∧ y ∈ U := by
        rw [Fin.cons_injective_iff, and_comm]
        simp [U, mem_range]
      by_cases h1 : Function.Injective y <;> by_cases h2 : y ∈ U <;>
        simp [indicator, hiff, h1, h2]
    have hpi : (Measure.pi fun _ : Fin k => removePoint μ x).restrict U =
        (Measure.pi fun _ => μ).restrict U := by
      simp only [U, Measure.restrict_pi_pi, removePoint_restrict_compl]
    rw [hind, ih (removePoint μ x) _ (hfx.indicator hU), indicator_indicator,
      inter_comm, ← indicator_indicator, lintegral_indicator hU, lintegral_indicator hU, hpi]

end TauCeti.Probability.PoissonMecke
