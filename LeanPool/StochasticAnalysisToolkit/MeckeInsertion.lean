/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The Mecke equation on a random region that insertion of its own points does not change

Let `N` be a random measure that satisfies the Mecke equation with intensity `Λ`
(`MeckeEquation`), and `W` a random region that does not change when one of its own points is
inserted (`IsInsertionRegion`): for a stopping set `Z` and a fixed set `B`, the region
`B ∩ (Z μ)ᶜ` is one. If `Λ(W)` is finite, `N(W)` is almost surely an integer and `G` does not change
either when a point of `W` is inserted, then

  `E[G(N) e^{-∫_W f dN}] = E[G(N) e^{-∫_W (1 - e^{-f}) dΛ}]`

(`lintegral_mul_exp_eq`). The exponential `a ↦ e^{-a}` of `[0, ∞]` is a parameter `e`, characterised
by the properties used.

## Proof

One use of the Mecke equation removes a point of `W` (`lintegral_count_succ`):
`(k + 1) E[G e^{-∫_W f dN}; N(W) = k + 1] = E[G I e^{-∫_W f dN}; N(W) = k]` with
`I = ∫_W e^{-f} dΛ`. As `I` is unchanged by insertion, induction on `k` and summation give
`E[G e^{-∫_W f dN}] = E[G e^{I}; N(W) = 0]`
(`lintegral_eq_lintegral_count_zero`). The same identity with `f = 0` and
`G e^{-∫_W (1 - e^{-f}) dΛ}` in place of `G` has the same right side.

This is an auxiliary computation for `LeanPool.StochasticAnalysisToolkit.PoissonStoppingSetMarkov`;
the Mecke equation is Theorem 4.1 of G. Last and M. Penrose, *Lectures on the Poisson Process*,
Cambridge University Press, 2017, doi:10.1017/9781316104477 (numbering of the authors' version of
21 August 2017).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace MeckeInsertion

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {N : Ω → Measure X} {Λ : Measure X}

/-- The Mecke equation for `N` with intensity `Λ`. -/
def MeckeEquation (P : Measure Ω) (N : Ω → Measure X) (Λ : Measure X) : Prop :=
  ∀ g : X × Measure X → ℝ≥0∞, Measurable g →
    ∫⁻ ω, ∫⁻ y, g (y, N ω) ∂N ω ∂P = ∫⁻ y, ∫⁻ ω, g (y, N ω + Measure.dirac y) ∂P ∂Λ

/-- The exponential series in `[0, ∞]`. -/
def expSeries (a : ℝ≥0∞) : ℝ≥0∞ := ∑' k : ℕ, ((k.factorial : ℝ≥0∞))⁻¹ * a ^ k

/-- A random region `W` that inserting one of its own points does not change, on the
configurations of `good`, with a measurable count `c μ = μ (W μ)`. -/
structure IsInsertionRegion (good : Set (Measure X)) (W : Measure X → Set X)
    (c : Measure X → ℝ≥0∞) : Prop where
  measurableSet_graph : MeasurableSet {p : X × Measure X | p.1 ∈ W p.2}
  add_mem : ∀ μ ∈ good, ∀ x, μ + Measure.dirac x ∈ good
  mem_iff : ∀ μ ∈ good, ∀ x, x ∈ W (μ + Measure.dirac x) ↔ x ∈ W μ
  eq_of_mem : ∀ μ ∈ good, ∀ x ∈ W μ, W (μ + Measure.dirac x) = W μ
  measurable_count : Measurable c
  count_eq : ∀ μ ∈ good, c μ = μ (W μ)

variable {good : Set (Measure X)} {W : Measure X → Set X} {c : Measure X → ℝ≥0∞}
  {e : ℝ≥0∞ → ℝ≥0∞} {f : X → ℝ≥0∞} {G R : Measure X → ℝ≥0∞}

theorem IsInsertionRegion.measurableSet (hW : IsInsertionRegion good W c) (μ : Measure X) :
    MeasurableSet (W μ) :=
  measurable_prodMk_right hW.measurableSet_graph

theorem IsInsertionRegion.measurable_setLIntegral [SFinite Λ] (hW : IsInsertionRegion good W c)
    {h : X → ℝ≥0∞} (hh : Measurable h) : Measurable fun μ => ∫⁻ y in W μ, h y ∂Λ := by
  have e1 : (fun μ => ∫⁻ y in W μ, h y ∂Λ) = fun μ => ∫⁻ y, (W μ).indicator h y ∂Λ := by
    funext μ
    rw [lintegral_indicator (hW.measurableSet μ)]
  rw [e1]
  have : Measurable fun q : Measure X × X => (W q.1).indicator h q.2 :=
    (hh.comp measurable_snd).indicator (measurable_swap hW.measurableSet_graph)
  exact this.lintegral_prod_right'

/-- One step of the Mecke chain: a point of `W` is removed. -/
theorem lintegral_count_succ [SFinite P] [SFinite Λ] (hN : Measurable N)
    (hM : MeckeEquation P N Λ) (hW : IsInsertionRegion good W c) (hgood : ∀ᵐ ω ∂P, N ω ∈ good)
    (he : Measurable e) (hadd : ∀ a b, e (a + b) = e a * e b)
    (hf : Measurable f) (hR : Measurable R) (hRf : ∀ μ ∈ good, R μ = ∫⁻ y in W μ, f y ∂μ)
    (hG : Measurable G) (hGi : ∀ μ ∈ good, ∀ x ∈ W μ, G (μ + Measure.dirac x) = G μ) (k : ℕ) :
    ((k : ℝ≥0∞) + 1) * ∫⁻ ω, {μ | c μ = k + 1}.indicator (fun μ => G μ * e (R μ)) (N ω) ∂P =
      ∫⁻ ω, {μ | c μ = k}.indicator
        (fun μ => (G μ * ∫⁻ y in W μ, e (f y) ∂Λ) * e (R μ)) (N ω) ∂P := by
  classical
  have hc := hW.measurable_count
  set u : ℕ → Measure X → ℝ≥0∞ := fun j => {μ | c μ = j}.indicator fun μ => G μ * e (R μ) with hu
  have hum : ∀ j, Measurable (u j) := fun j =>
    (hG.mul (he.comp hR)).indicator (hc (measurableSet_singleton _))
  have hcast : ((k + 1 : ℕ) : ℝ≥0∞) = (k : ℝ≥0∞) + 1 := by push_cast; rfl
  set g : X × Measure X → ℝ≥0∞ := {p | p.1 ∈ W p.2}.indicator fun p => u (k + 1) p.2 with hg
  have hgm : Measurable g := ((hum _).comp measurable_snd).indicator hW.measurableSet_graph
  have hu1 : ∀ μ, {μ | c μ = (k : ℝ≥0∞) + 1}.indicator (fun μ => G μ * e (R μ)) μ =
      u (k + 1) μ := fun μ => by simp only [hu, hcast]
  have h1 : ((k : ℝ≥0∞) + 1) * ∫⁻ ω, {μ | c μ = k + 1}.indicator
      (fun μ => G μ * e (R μ)) (N ω) ∂P = ∫⁻ ω, ∫⁻ y, g (y, N ω) ∂N ω ∂P := by
    simp only [hu1]
    rw [← lintegral_const_mul (f := fun ω => u (k + 1) (N ω)) _ ((hum _).comp hN)]
    refine lintegral_congr_ae ?_
    filter_upwards [hgood] with ω hω
    have e2 : (fun y => g (y, N ω)) = (W (N ω)).indicator fun _ => u (k + 1) (N ω) := by
      funext y; simp only [hg, indicator, mem_ofPred_eq]
    rw [e2, lintegral_indicator_const (hW.measurableSet _), ← hW.count_eq _ hω]
    by_cases h : c (N ω) = (k : ℝ≥0∞) + 1
    · rw [h, mul_comm]
    · have : u (k + 1) (N ω) = 0 := by
        simp only [hu, hcast]
        exact indicator_of_notMem h _
      rw [this, mul_zero, zero_mul]
  have h2 : ∀ y, ∫⁻ ω, g (y, N ω + Measure.dirac y) ∂P =
      ∫⁻ ω, (W (N ω)).indicator (fun y => e (f y) * u k (N ω)) y ∂P := by
    intro y
    refine lintegral_congr_ae ?_
    filter_upwards [hgood] with ω hω
    have hω' := hW.add_mem _ hω y
    by_cases hy : y ∈ W (N ω)
    · have hWe := hW.eq_of_mem _ hω y hy
      have hc1 : c (N ω + Measure.dirac y) = c (N ω) + 1 := by
        rw [hW.count_eq _ hω', hW.count_eq _ hω, hWe, add_apply,
          Measure.dirac_apply_of_mem hy]
      have hR1 : R (N ω + Measure.dirac y) = R (N ω) + f y := by
        rw [hRf _ hω', hRf _ hω, hWe, Measure.restrict_add, lintegral_add_measure,
          setLIntegral_dirac' hf (hW.measurableSet _), ite_eq_left hy]
      rw [indicator_of_mem hy]
      simp only [hg]
      rw [indicator_of_mem (show (y, N ω + Measure.dirac y) ∈ {p : X × Measure X | p.1 ∈ W p.2}
        from (hW.mem_iff _ hω y).2 hy)]
      simp only [hu, hcast]
      by_cases hk : c (N ω) = k
      · rw [indicator_of_mem (show N ω + Measure.dirac y ∈ {μ | c μ = (k : ℝ≥0∞) + 1} from by
            rw [mem_ofPred_eq, hc1, hk]),
          indicator_of_mem (show N ω ∈ {μ | c μ = (k : ℝ≥0∞)} from hk),
          hGi _ hω y hy, hR1, hadd]
        ring
      · rw [indicator_of_notMem (show N ω + Measure.dirac y ∉ {μ | c μ = (k : ℝ≥0∞) + 1} from
          fun h => hk ((ENNReal.add_left_inj ENNReal.one_ne_top).1 (hc1 ▸ h))),
          indicator_of_notMem (show N ω ∉ {μ | c μ = (k : ℝ≥0∞)} from hk), mul_zero]
    · rw [indicator_of_notMem hy]
      exact indicator_of_notMem (show (y, N ω + Measure.dirac y) ∉
        {p : X × Measure X | p.1 ∈ W p.2} from fun h => hy ((hW.mem_iff _ hω y).1 h)) _
  have hm2 : Measurable fun q : X × Ω =>
      (W (N q.2)).indicator (fun y => e (f y) * u k (N q.2)) q.1 := by
    have : Measurable fun q : X × Measure X =>
        {p : X × Measure X | p.1 ∈ W p.2}.indicator (fun p => e (f p.1) * u k p.2) q :=
      (((he.comp hf).comp measurable_fst).mul ((hum k).comp measurable_snd)).indicator
        hW.measurableSet_graph
    exact this.comp (measurable_fst.prodMk (hN.comp measurable_snd))
  rw [h1, hM g hgm, lintegral_congr h2, lintegral_lintegral_swap hm2.aemeasurable]
  refine lintegral_congr fun ω => ?_
  rw [lintegral_indicator (hW.measurableSet _),
    lintegral_mul_const (f := fun y => e (f y)) _ (he.comp hf)]
  by_cases hk : c (N ω) = k
  · simp only [hu]
    rw [indicator_of_mem (show N ω ∈ {μ | c μ = (k : ℝ≥0∞)} from hk),
      indicator_of_mem (show N ω ∈ {μ | c μ = (k : ℝ≥0∞)} from hk)]
    ring
  · simp only [hu]
    rw [indicator_of_notMem (show N ω ∉ {μ | c μ = (k : ℝ≥0∞)} from hk),
      indicator_of_notMem (show N ω ∉ {μ | c μ = (k : ℝ≥0∞)} from hk), mul_zero]

/-- The Mecke chain run down to the event `N(W) = 0`. -/
theorem factorial_mul_lintegral_count [SFinite P] [SFinite Λ] (hN : Measurable N)
    (hM : MeckeEquation P N Λ) (hW : IsInsertionRegion good W c) (hgood : ∀ᵐ ω ∂P, N ω ∈ good)
    (he : Measurable e) (he0 : e 0 = 1) (hadd : ∀ a b, e (a + b) = e a * e b)
    (hf : Measurable f) (hR : Measurable R) (hRf : ∀ μ ∈ good, R μ = ∫⁻ y in W μ, f y ∂μ)
    (k : ℕ) (hG : Measurable G) (hGi : ∀ μ ∈ good, ∀ x ∈ W μ, G (μ + Measure.dirac x) = G μ) :
    (k.factorial : ℝ≥0∞) * ∫⁻ ω, {μ | c μ = k}.indicator (fun μ => G μ * e (R μ)) (N ω) ∂P =
      ∫⁻ ω, {μ | c μ = 0}.indicator (fun μ => G μ * (∫⁻ y in W μ, e (f y) ∂Λ) ^ k) (N ω) ∂P := by
  induction k generalizing G with
  | zero =>
    rw [Nat.factorial_zero, Nat.cast_one, one_mul]
    refine lintegral_congr_ae ?_
    filter_upwards [hgood] with ω hω
    by_cases h : c (N ω) = 0
    · have h0 : R (N ω) = 0 := by
        rw [hRf _ hω]
        exact setLIntegral_measure_zero _ _ (by rw [← hW.count_eq _ hω, h])
      simp [indicator, h, h0, he0]
    · simp [indicator, h]
  | succ k ih =>
    have hI := hW.measurable_setLIntegral (Λ := Λ) (he.comp hf)
    have hstep := lintegral_count_succ hN hM hW hgood he hadd hf hR hRf hG hGi k
    have := ih (G := fun μ => G μ * ∫⁻ y in W μ, e (f y) ∂Λ) (hG.mul hI) fun μ hμ x hx => by
      rw [hGi μ hμ x hx, hW.eq_of_mem μ hμ x hx]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm ((k : ℝ≥0∞) + 1), mul_assoc,
      hstep, this]
    refine lintegral_congr fun ω => ?_
    congr 1
    funext μ
    rw [pow_succ]
    ring

/-- For a measurable multiplicative `e` with `e 0 = 1`, and `R μ = ∫_{W μ} f dμ` on `good`:
`E[G(N) e(R N)] = E[G(N) expSeries (∫_{W N} e(f) dΛ); c N = 0]`, where `c N = N(W N)` is the number
of points in the region and `expSeries a = ∑ₖ aᵏ / k!`. -/
theorem lintegral_eq_lintegral_count_zero [SFinite P] [SFinite Λ] (hN : Measurable N)
    (hM : MeckeEquation P N Λ) (hW : IsInsertionRegion good W c) (hgood : ∀ᵐ ω ∂P, N ω ∈ good)
    (hcount : ∀ᵐ ω ∂P, ∃ k : ℕ, c (N ω) = k)
    (he : Measurable e) (he0 : e 0 = 1) (hadd : ∀ a b, e (a + b) = e a * e b)
    (hf : Measurable f) (hR : Measurable R) (hRf : ∀ μ ∈ good, R μ = ∫⁻ y in W μ, f y ∂μ)
    (hG : Measurable G) (hGi : ∀ μ ∈ good, ∀ x ∈ W μ, G (μ + Measure.dirac x) = G μ) :
    ∫⁻ ω, G (N ω) * e (R (N ω)) ∂P =
      ∫⁻ ω, {μ | c μ = 0}.indicator
        (fun μ => G μ * expSeries (∫⁻ y in W μ, e (f y) ∂Λ)) (N ω) ∂P := by
  have hc := hW.measurable_count
  have hI := hW.measurable_setLIntegral (Λ := Λ) (he.comp hf)
  have h1 : ∫⁻ ω, G (N ω) * e (R (N ω)) ∂P = ∑' k : ℕ, ∫⁻ ω,
      {μ | c μ = k}.indicator (fun μ => G μ * e (R μ)) (N ω) ∂P := by
    rw [← lintegral_tsum (f := fun (k : ℕ) ω =>
      {μ | c μ = k}.indicator (fun μ => G μ * e (R μ)) (N ω)) fun k =>
        (((hG.mul (he.comp hR)).indicator
          (hc (measurableSet_singleton (k : ℝ≥0∞)))).comp hN).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hcount] with ω ⟨k, hk⟩
    have hz : ∀ j : ℕ, j ≠ k →
        {μ | c μ = j}.indicator (fun μ => G μ * e (R μ)) (N ω) = 0 := fun j hj =>
      indicator_of_notMem (fun h : c (N ω) = j => hj (by exact_mod_cast h.symm.trans hk)) _
    rw [tsum_eq_single (f := fun j : ℕ =>
      {μ | c μ = j}.indicator (fun μ => G μ * e (R μ)) (N ω)) k hz]
    exact (indicator_of_mem (show N ω ∈ {μ | c μ = (k : ℝ≥0∞)} from hk)
      fun μ => G μ * e (R μ)).symm
  have h2 : ∀ k : ℕ, ∫⁻ ω, {μ | c μ = k}.indicator (fun μ => G μ * e (R μ)) (N ω) ∂P =
      ∫⁻ ω, {μ | c μ = 0}.indicator (fun μ => G μ *
        (((k.factorial : ℝ≥0∞))⁻¹ * (∫⁻ y in W μ, e (f y) ∂Λ) ^ k)) (N ω) ∂P := by
    intro k
    have hk0 : (k.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hkt : (k.factorial : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have h := factorial_mul_lintegral_count hN hM hW hgood he he0 hadd hf hR hRf k hG hGi
    have hm : Measurable fun ω => {μ | c μ = 0}.indicator
        (fun μ => G μ * (∫⁻ y in W μ, e (f y) ∂Λ) ^ k) (N ω) :=
      ((hG.mul (hI.pow_const k)).indicator (hc (measurableSet_singleton 0))).comp hN
    calc _ = ((k.factorial : ℝ≥0∞))⁻¹ * ((k.factorial : ℝ≥0∞) *
          ∫⁻ ω, {μ | c μ = k}.indicator (fun μ => G μ * e (R μ)) (N ω) ∂P) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hk0 hkt, one_mul]
      _ = _ := by
          rw [h, ← lintegral_const_mul _ hm]
          refine lintegral_congr fun ω => ?_
          by_cases h0 : c (N ω) = 0
          · simp only [indicator, mem_ofPred_eq, h0, ite_true]
            ring
          · simp [indicator, h0]
  rw [h1, tsum_congr h2, ← lintegral_tsum (f := fun (k : ℕ) ω => {μ | c μ = 0}.indicator
      (fun μ => G μ * (((k.factorial : ℝ≥0∞))⁻¹ * (∫⁻ y in W μ, e (f y) ∂Λ) ^ k)) (N ω))
    fun k => (((hG.mul (measurable_const.mul (hI.pow_const k))).indicator
      (hc (measurableSet_singleton 0))).comp hN).aemeasurable]
  refine lintegral_congr fun ω => ?_
  by_cases h0 : c (N ω) = 0
  · simp only [indicator, mem_ofPred_eq, h0, ite_true, expSeries, ENNReal.tsum_mul_left]
  · simp [indicator, h0]

/-- **The strong Markov property from the Mecke equation**, on a region of finite intensity. -/
theorem lintegral_mul_exp_eq [SFinite P] [SFinite Λ] (hN : Measurable N)
    (hM : MeckeEquation P N Λ) (hW : IsInsertionRegion good W c) (hgood : ∀ᵐ ω ∂P, N ω ∈ good)
    (hcount : ∀ᵐ ω ∂P, ∃ k : ℕ, c (N ω) = k) (hΛW : ∀ μ, Λ (W μ) ≠ ∞)
    (he : Measurable e) (he0 : e 0 = 1) (hadd : ∀ a b, e (a + b) = e a * e b)
    (he1 : ∀ a, e a ≤ 1)
    (hes : ∀ a b, a ≠ ∞ → b ≠ ∞ → expSeries a = e b * expSeries (a + b))
    (hf : Measurable f) (hR : Measurable R) (hRf : ∀ μ ∈ good, R μ = ∫⁻ y in W μ, f y ∂μ)
    (hG : Measurable G) (hGi : ∀ μ ∈ good, ∀ x ∈ W μ, G (μ + Measure.dirac x) = G μ) :
    ∫⁻ ω, G (N ω) * e (R (N ω)) ∂P =
      ∫⁻ ω, G (N ω) * e (∫⁻ y in W (N ω), (1 - e (f y)) ∂Λ) ∂P := by
  have hef : Measurable fun y => e (f y) := he.comp hf
  have hJ : Measurable fun μ => e (∫⁻ y in W μ, (1 - e (f y)) ∂Λ) :=
    he.comp (hW.measurable_setLIntegral (measurable_const.sub hef))
  have h0 := lintegral_eq_lintegral_count_zero (Λ := Λ) (e := e) (f := fun _ => 0)
    (R := fun _ => 0) (G := fun μ => G μ * e (∫⁻ y in W μ, (1 - e (f y)) ∂Λ))
    hN hM hW hgood hcount he he0 hadd measurable_const measurable_const (fun μ _ => by simp)
    (hG.mul hJ) fun μ hμ x hx => by rw [hGi μ hμ x hx, hW.eq_of_mem μ hμ x hx]
  rw [lintegral_eq_lintegral_count_zero hN hM hW hgood hcount he he0 hadd hf hR hRf hG hGi]
  simp only [he0, mul_one] at h0
  rw [h0]
  refine lintegral_congr fun ω => ?_
  congr 1
  funext μ
  have hsum : (∫⁻ y in W μ, e (f y) ∂Λ) + ∫⁻ y in W μ, (1 - e (f y)) ∂Λ = Λ (W μ) := by
    rw [← lintegral_add_left hef, lintegral_congr fun y => add_tsub_cancel_of_le (he1 (f y))]
    simp
  have hle : ∀ h : X → ℝ≥0∞, (∀ y, h y ≤ 1) → ∫⁻ y in W μ, h y ∂Λ ≠ ∞ := fun h hh =>
    ne_top_of_le_ne_top (hΛW μ) ((lintegral_mono hh).trans (by simp))
  rw [hes _ _ (hle _ fun y => he1 _) (hle _ fun y => tsub_le_self), hsum]
  simp [mul_assoc]

end MeckeInsertion
