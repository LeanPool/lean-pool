/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntensityBridge
public import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
public import TauCeti.Probability.RandomMeasure.Determination
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Function.EssSup
import TauCeti.Probability.PointProcess.OccurrenceTime.Count
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative

/-!
# Watanabe's characterisation of Poisson random measures, in infinite activity

Following Watanabe (1964) and Jacod (1979), Theorem 3.34(b), a random measure with deterministic
compensator `dt ⊗ ν` is Poisson if it is almost surely integer-valued with total mass at most one
on every time slice. The future restriction is independent of the given filtration at each
time. This file allows σ-finite `ν` and infinite activity, with no time-ordered enumeration.

## Main results

* `HasRandomMeasureIntensity.isPoissonRandomMeasure`: a random measure `ξ` on `ℝ≥0 × E` with the
  intensity `1` with respect to `dt ν(dz)` (form (D), in any filtration `𝓕`), almost surely
  integer-valued with at most one point on each time slice `{t} × E`, is a Poisson random measure
  of intensity `dt ⊗ ν` (Tau Ceti's `IsPoissonRandomMeasure`).
* `HasRandomMeasureIntensity.indep_restrict_Ioi`: its restriction to `(a, ∞) × E` is independent
  of `𝓕_a` (Jacod 1979, Definition 3.32(iii)); `HasRandomMeasureIntensity.indep_zero`: `ξ` is
  independent of `𝓕_0`.
* `hasRandomMeasureIntensity_one_iff`: Theorem 3.34 as an equivalence; the converse is
  `IsPoissonRandomMeasure.hasRandomMeasureIntensity_of_indep` (`MarkedPointProcessIntensityBridge`).
* `HasRandomMeasureIntensity.setLIntegral_expNeg`: the conditional Laplace functional (Jacod's
  (3.35) with real exponentials), `E[1_F e^{-∫ f dξ}] = P(F) e^{-∫ (1 - e^{-f}) dt ν(dz)}` for
  `F ∈ 𝓕_a` and `f` vanishing on `[0, a] × E`;
  `HasRandomMeasureIntensity.laplaceFunctional_eq_expNeg` for `F = Ω`;
  `HasRandomMeasureIntensity.setLIntegral_expNeg_of_window` on windows `(a, b] × B`, `ν(B) < ∞`.
* `IsPoissonRandomMeasure.not_isPoissonRandomMeasure_two_smul`: the simplicity hypothesis is
  needed (below).
* Tools: `HasRandomMeasureIntensity.lintegral_apply_of_one` (the mean measure `dt ⊗ ν`),
  `MeasureTheory.Measure.IsIntegerValued.lintegral_one_sub_expNeg` (the mark integral at a point),
  `exists_first_atom_Ioc` (the first point after `u` of a finite integer-valued measure with at
  most one point on each time slice), `setLIntegral_Ioc_nnvolume` and `setLIntegral_Ioc_prod_add`;
  `MarkedPointProcessGirsanovInfiniteActivity` uses the last three for its product formula.

## Hypotheses

* `HasRandomMeasureIntensity P 𝓕 ξ ν 1`: the counts `ξ([0, t] × A)` are `𝓕_t`-measurable and
  `E ∫ H dξ = E ∫∫ H dt ν(dz)` for every predictable `H ≥ 0`. `ν` is σ-finite, infinite
  activity allowed. `P` is a probability.
* `Measurable ξ`: `ξ` is a random measure.
* Almost surely, `ξ(ω)` is integer-valued (Tau Ceti's `Measure.IsIntegerValued`: every finite
  mass is a natural number) and `ξ(ω)({t} × E) ≤ 1` for every `t`. No local finiteness of the
  paths, no topology and no standard Borel hypothesis on `E` are assumed: finiteness on the
  windows `[0, b] × B`, `ν(B) < ∞`, follows from the intensity.
* The simplicity hypothesis does not follow from the others. For a Poisson random measure `N` of
  intensity `dt ⊗ ν`, `2N` is integer-valued wherever `N` is (`two_smul` and Tau Ceti's
  `IsIntegerValued.add`) and has the intensity `1` with respect to `dt (2ν)(dz)`
  (`IsPoissonRandomMeasure.hasRandomMeasureIntensity_two_smul`), but it is not Poisson when
  `0 < ν(B) < ∞` for some `B`, since its counts are even
  (`IsPoissonRandomMeasure.not_isPoissonRandomMeasure_two_smul`). Jacod's integer-valued random
  measures (class `Ã¹_σ`) are simple in time by definition.

## Proof

Jacod's proof of 3.34(b), with real exponentials, and a weight in place of the uniqueness of the
solution of his Volterra equation. For `f ≥ 0` vanishing outside `(a, b] × B`, `ν(B) < ∞`, let
`X_t = ∫_{[0, t] × E} f dξ`, `g(s) = ∫ (1 - e^{-f(s, z)}) ν(dz) ≤ ν(B)` and
`w(s) = exp ∫_{[0, s]} g`. Path by path, with finitely many points in the window and at most one
at each time,
`e^{-X_b} w(b) + ∫_{(a, b] × E} e^{-X_{s-}} w(s) (1 - e^{-f}) dξ`
`= 1 + ∫_{(a, b] × E} e^{-X_{s-}} w(s) (1 - e^{-f}) ds ν(dz)`.
It is proved by induction on the number of points, cutting at the first one (Tau Ceti's
`occurrenceTime` of the time marginal). Between two points `w(t) - w(u) = ∫_u^t w g`, by the
fundamental theorem of calculus for absolutely continuous functions; at a point the mark integral
of a mass-one integer-valued measure is the value at an atom. With `1_F`, `F ∈ 𝓕_a`, the
integrand is predictable: it uses a predictable version of the left-continuous adapted process
`e^{-X_{s-}}` (Tau Ceti), and the adaptedness of the restrictions of `ξ` comes from a Dynkin
argument on the event where they are finite. The compensator identity cancels the two integrals,
so `E[1_F e^{-X_b}] = P(F) / w(b)`. Monotone limits give every `f` vanishing on `[0, a] × E`,
and Tau Ceti's `isPoissonRandomMeasure_of_laplaceFunctional` and
`Measure.map_eq_of_laplaceFunctional_eq` give the law and the independence.

## Conventions and differences from Jacod

* Time is `ℝ≥0` with `TauCeti.nnvolume`, as in `MarkedPointProcessIntensityBridge`. The
  compensator is the product `dt ⊗ ν`. Jacod allows any σ-finite deterministic `m` without time
  atoms; a deterministic factor `ψ(z)` is absorbed into `ν`, but a deterministic time-dependent
  factor `ψ(t, z)` is not covered here.
* Jacod's (iii) asks the counts on disjoint sets of `(t, ∞) × E` to be independent of `𝓕_t` and
  of each other; here the whole restriction of `ξ` to `(a, ∞) × E` is independent of `𝓕_a`, and
  the law is Poisson.
* In finite activity, Jacod (1975), Theorem 3.6, gives the canonical uniqueness argument for
  the Poisson law by prescribing its predictable projection. The independence of the future
  restriction from the given filtration follows the 1979 reference above.

## References

* S. Watanabe, *On discontinuous additive functionals and Lévy measures of a Markov process*,
  Japan. J. Math. 34 (1964), 53–70, doi:10.4099/jjm1924.34.0_53.
* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, Springer (1979),
  doi:10.1007/BFb0064907, Definition 3.32, Theorem 3.34, (3.35).
* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010, Theorem 3.6 (finite activity).
-/

@[expose] public section

open MeasureTheory Set Filter TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]

/-! ### The weight `exp(∫₀ᵗ g)` -/

section Weight

/-- The fundamental theorem of calculus for `exp ∘ G`, `G(x) = ∫₀ˣ g`, with `g` measurable and
bounded: `∫ᵤᵗ exp(G) g = exp(G(t)) - exp(G(u))`. `G` is only absolutely continuous. -/
private theorem ofReal_exp_integral_eq_add {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hgK : ∀ x, g x ≤ K) {u t : ℝ} (hut : u ≤ t) :
    ENNReal.ofReal (Real.exp (∫ y in (0 : ℝ)..t, g y)) =
      ENNReal.ofReal (Real.exp (∫ y in (0 : ℝ)..u, g y)) +
        ∫⁻ x in Ioc u t, ENNReal.ofReal (Real.exp (∫ y in (0 : ℝ)..x, g y) * g x) := by
  set G : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, g y with hG
  have hbdd : ∀ x, ‖g x‖ ≤ K := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
    exact hgK x
  have hloc : LocallyIntegrable g volume := by
    refine (locallyIntegrable_iff (μ := volume)).2 fun k hk => ?_
    exact Measure.integrableOn_of_bounded hk.measure_lt_top.ne hg.aestronglyMeasurable
      (ae_of_all _ fun x => hbdd x)
  have hii : ∀ a b, IntervalIntegrable g volume a b := fun a b =>
    (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hmono : Monotone G := fun x y hxy => by
    simp only [hG]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 x) (hii x y)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hxy fun z _ => hg0 z)
  have hK0 : 0 ≤ K := (hg0 0).trans (hgK 0)
  have hGlip : LipschitzWith K.toNNReal G := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have e : G x - G y = ∫ z in y..x, g z :=
      intervalIntegral.integral_interval_sub_left (hii 0 x) (hii 0 y)
    rw [Real.coe_toNNReal _ hK0, Real.dist_eq, Real.dist_eq, e, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun z _ => hbdd z
  have hGac : AbsolutelyContinuousOnInterval G u t :=
    hGlip.lipschitzOnWith.absolutelyContinuousOnInterval
  obtain ⟨L, hL⟩ := Real.contDiff_exp.contDiffOn.exists_lipschitzOnWith (n := 1)
    (by decide) (convex_Icc (G (min u t)) (G (max u t))) isCompact_Icc
  have hac : AbsolutelyContinuousOnInterval (Real.exp ∘ G) u t :=
    hL.comp_absolutelyContinuousOnInterval (fun x hx => ⟨hmono hx.1, hmono hx.2⟩) hGac
  have hftc : ∫ x in u..t, Real.exp (G x) * g x = Real.exp (G t) - Real.exp (G u) := by
    refine Eq.trans ?_ hac.integral_deriv_eq_sub
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with x hx _
    exact ((hx 0).exp).deriv.symm
  have hmeas : Measurable fun x => Real.exp (G x) * g x :=
    (Real.continuous_exp.comp hGlip.continuous).measurable.mul hg
  have hint : IntegrableOn (fun x => Real.exp (G x) * g x) (Ioc u t) := by
    refine Measure.integrableOn_of_bounded (M := Real.exp (G t) * K) measure_Ioc_lt_top.ne
      hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg0 x))]
    exact mul_le_mul (Real.exp_le_exp.2 (hmono hx.2)) (hgK x) (hg0 x) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x =>
      mul_nonneg (Real.exp_pos _).le (hg0 x)), ← intervalIntegral.integral_of_le hut, hftc,
    ← ENNReal.ofReal_add (Real.exp_pos _).le
      (sub_nonneg.2 (Real.exp_le_exp.2 (hmono hut))), add_sub_cancel]

/-- Lebesgue integrals over `(u, t]` in the two time axes `ℝ≥0` and `ℝ`. -/
theorem setLIntegral_Ioc_nnvolume {F : ℝ≥0 → ℝ≥0∞} (hF : Measurable F) (u t : ℝ≥0) :
    ∫⁻ s in Ioc u t, F s ∂nnvolume = ∫⁻ x in Ioc (u : ℝ) t, F x.toNNReal := by
  have hsub : Ioc (u : ℝ) t ⊆ Ici 0 := fun x hx => (lt_of_le_of_lt u.val_nonneg hx.1).le
  rw [← Measure.restrict_restrict_of_subset hsub, ← map_coe_nnvolume,
    setLIntegral_map (f := fun x : ℝ => F x.toNNReal) measurableSet_Ioc
      (hF.comp measurable_real_toNNReal) NNReal.continuous_coe.measurable]
  have e : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (u : ℝ) t = Ioc u t := by
    ext x
    simp only [mem_preimage, mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe]
  simp only [e, Real.toNNReal_coe]

/-- The weight `exp(∫_{[0, s]} g)`, as an extended real. -/
private noncomputable def expWeight (g : ℝ≥0 → ℝ≥0∞) (s : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∫⁻ r in Iic s, g r ∂nnvolume).toReal)

private theorem monotone_expWeight {g : ℝ≥0 → ℝ≥0∞} {K : ℝ≥0} (hgK : ∀ s, g s ≤ K) :
    Monotone (expWeight g) := by
  intro s s' hss'
  have hfin : ∀ s, ∫⁻ r in Iic s, g r ∂nnvolume ≠ ∞ := fun s => by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Iic s, (K : ℝ≥0∞) ∂nnvolume) ?_
      (lintegral_mono fun r => hgK r)
    rw [setLIntegral_const, nnvolume_Iic]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (ENNReal.toReal_mono (hfin s')
    (lintegral_mono_set (Iic_subset_Iic.2 hss'))))

/-- **The weight solves `dw = w g ds`**: for `g` measurable and bounded,
`w(t) = w(u) + ∫_{(u, t]} w g ds` with `w(s) = exp(∫_{[0, s]} g)`. -/
private theorem expWeight_eq_add {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) {K : ℝ≥0}
    (hgK : ∀ s, g s ≤ K) {u t : ℝ≥0} (hut : u ≤ t) :
    expWeight g t = expWeight g u + ∫⁻ s in Ioc u t, expWeight g s * g s ∂nnvolume := by
  set g' : ℝ → ℝ := fun x => (g x.toNNReal).toReal
  have hg'm : Measurable g' := (hg.comp measurable_real_toNNReal).ennreal_toReal
  have hfin : ∀ x, g x ≠ ∞ := fun x => ne_top_of_le_ne_top ENNReal.coe_ne_top (hgK x)
  have hofReal : ∀ x, ENNReal.ofReal (g' x) = g x.toNNReal := fun x =>
    ENNReal.ofReal_toReal (hfin _)
  have hC1 : ∀ s : ℝ≥0, (∫⁻ r in Iic s, g r ∂nnvolume).toReal = ∫ y in (0 : ℝ)..s, g' y := by
    intro s
    have hI : Iic s = Icc 0 s := by ext x; simp
    rw [hI, ← setLIntegral_congr Ioc_ae_eq_Icc, setLIntegral_Ioc_nnvolume hg,
      NNReal.coe_zero, intervalIntegral.integral_of_le s.coe_nonneg,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x => ENNReal.toReal_nonneg) hg'm.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun x => (hofReal x).symm
  have hW : ∀ s : ℝ≥0, expWeight g s = ENNReal.ofReal (Real.exp (∫ y in (0 : ℝ)..s, g' y)) :=
    fun s => by rw [expWeight, hC1]
  have hK : ∀ x, g' x ≤ K := fun x => ENNReal.toReal_le_of_le_ofReal K.val_nonneg
    (by rw [ENNReal.ofReal_coe_nnreal]; exact hgK _)
  rw [hW, hW, ofReal_exp_integral_eq_add hg'm (fun x => ENNReal.toReal_nonneg) hK
    (NNReal.coe_le_coe.2 hut), setLIntegral_Ioc_nnvolume (F := fun s => expWeight g s * g s)
      (((monotone_expWeight hgK).measurable).mul hg)]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  have hx0 : 0 ≤ x := (lt_of_le_of_lt u.val_nonneg hx.1).le
  rw [hW, Real.coe_toNNReal _ hx0, ← hofReal, ENNReal.ofReal_mul (Real.exp_pos _).le]

end Weight

/-! ### An atom of an integer-valued measure -/

section Atom

variable {X : Type*} [MeasurableSpace X]

/-- **The mark of an atom**: for an integer-valued measure `κ` of total mass at most one (the
restriction of a simple point measure to a time slice `{t} × E`) and a measurable `h ≥ 0`,
`∫ (1 - e^{-h}) dκ = 1 - e^{-∫ h dκ}`. If `κ ≠ 0`, `κ` takes only the values `0` and `1`, so `h`
is `κ`-almost everywhere equal to its essential supremum; no Dirac decomposition, and no
hypothesis on the measurable space, is needed. -/
theorem _root_.MeasureTheory.Measure.IsIntegerValued.lintegral_one_sub_expNeg {κ : Measure X}
    (hκ : κ.IsIntegerValued) (h1 : κ univ ≤ 1) {h : X → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, (1 - (ENNReal.expNeg (h x) : ℝ≥0∞)) ∂κ =
      1 - (ENNReal.expNeg (∫⁻ x, h x ∂κ) : ℝ≥0∞) := by
  obtain ⟨n, hn⟩ := hκ.exists_eq_natCast MeasurableSet.univ (h1.trans_lt ENNReal.one_lt_top)
  have hn1 : n ≤ 1 := by exact_mod_cast hn ▸ h1
  interval_cases n
  · have : κ = 0 := Measure.measure_univ_eq_zero.1 (by simpa using hn)
    simp [this]
  have : IsProbabilityMeasure κ := ⟨by simpa using hn⟩
  have h01 : ∀ A, MeasurableSet A → κ A = 0 ∨ κ A = 1 := by
    intro A hA
    obtain ⟨m, hm⟩ := hκ.exists_eq_natCast hA (measure_lt_top κ A)
    have hm1 : m ≤ 1 := by exact_mod_cast hm ▸ prob_le_one
    interval_cases m <;> simp [hm]
  set c := essSup h κ
  have hge : ∀ᵐ x ∂κ, c ≤ h x := by
    rw [ae_iff]
    simp only [not_le]
    by_contra hne
    have hsub : {x | h x < c} ⊆
        ⋃ q ∈ {q : ℚ | (Real.toNNReal q : ℝ≥0∞) < c}, {x | h x ≤ Real.toNNReal q} := by
      intro x hx
      obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (show h x < c from hx)
      exact mem_biUnion (show q ∈ {q : ℚ | (Real.toNNReal q : ℝ≥0∞) < c} from hq2) hq1.le
    obtain ⟨q, hqc, hq⟩ : ∃ q : ℚ, (Real.toNNReal q : ℝ≥0∞) < c ∧
        κ {x | h x ≤ Real.toNNReal q} ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (measure_mono_null hsub
        ((measure_biUnion_null_iff (to_countable _)).2 fun q hq => hall q hq))
    have hmeas : MeasurableSet {x | h x ≤ Real.toNNReal q} := measurableSet_le hh measurable_const
    have hae : ∀ᵐ x ∂κ, h x ≤ Real.toNNReal q := by
      have := (prob_compl_eq_zero_iff hmeas).2 ((h01 _ hmeas).resolve_left hq)
      rw [ae_iff]
      simpa only [compl_ofPred] using this
    exact absurd (essSup_le_of_ae_le _ hae) (not_le.2 hqc)
  have hae : ∀ᵐ x ∂κ, h x = c := by
    filter_upwards [ENNReal.ae_le_essSup h, hge] with x h₁ h₂ using le_antisymm h₁ h₂
  have e₁ : ∫⁻ x, (1 - (ENNReal.expNeg (h x) : ℝ≥0∞)) ∂κ =
      ∫⁻ _, (1 - (ENNReal.expNeg c : ℝ≥0∞)) ∂κ :=
    lintegral_congr_ae (hae.mono fun x hx => by simp only [hx])
  have e₂ : ∫⁻ x, h x ∂κ = ∫⁻ _, c ∂κ := lintegral_congr_ae hae
  simp [e₁, e₂]

end Atom

/-! ### The pathwise exponential formula -/

section Pathwise

variable {ρ lam : Measure (ℝ≥0 × E)} {f : ℝ≥0 × E → ℝ≥0∞} {w : ℝ≥0 → ℝ≥0∞}

/-- `e^{-∫_{[0, s] × E} f dρ}`, the path of `e^{-X}` with `X_s = ∫_{[0, s] × E} f dρ`. -/
private noncomputable def survIic (ρ : Measure (ℝ≥0 × E)) (f : ℝ≥0 × E → ℝ≥0∞) (s : ℝ≥0) :
    ℝ≥0∞ :=
  ENNReal.expNeg (∫⁻ x in Iic s ×ˢ univ, f x ∂ρ)

/-- `e^{-∫_{[0, s) × E} f dρ}`, its left limit `e^{-X_{s-}}`. -/
private noncomputable def survIio (ρ : Measure (ℝ≥0 × E)) (f : ℝ≥0 × E → ℝ≥0∞) (s : ℝ≥0) :
    ℝ≥0∞ :=
  ENNReal.expNeg (∫⁻ x in Iio s ×ˢ univ, f x ∂ρ)

private theorem survIic_ne_top (ρ : Measure (ℝ≥0 × E)) (f : ℝ≥0 × E → ℝ≥0∞) (s : ℝ≥0) :
    survIic ρ f s ≠ ∞ :=
  ENNReal.coe_ne_top

/-- The integrand `e^{-X_{s-}} w(s) (1 - e^{-f(s, z)})` of the exponential formula. -/
private noncomputable def jumpIntegrand (ρ : Measure (ℝ≥0 × E)) (f : ℝ≥0 × E → ℝ≥0∞)
    (w : ℝ≥0 → ℝ≥0∞) (x : ℝ≥0 × E) : ℝ≥0∞ :=
  survIio ρ f x.1 * w x.1 * (1 - ENNReal.expNeg (f x))

/-- The pathwise exponential formula on `(u, t]`, in a form without subtraction:
`Y_t + ∫_{(u, t]} Y_{s-} (1 - e^{-f}) dρ = Y_u + ∫_{(u, t]} Y_{s-} (1 - e^{-f}) dλ`, with
`Y_s = e^{-X_s} w(s)`. -/
private def PathwiseFormula (ρ lam : Measure (ℝ≥0 × E)) (f : ℝ≥0 × E → ℝ≥0∞)
    (w : ℝ≥0 → ℝ≥0∞) (u t : ℝ≥0) : Prop :=
  survIic ρ f t * w t + ∫⁻ x in Ioc u t ×ˢ univ, jumpIntegrand ρ f w x ∂ρ =
    survIic ρ f u * w u + ∫⁻ x in Ioc u t ×ˢ univ, jumpIntegrand ρ f w x ∂lam

/-- Integrals over `(u, t] × E` split at `r ∈ [u, t]`. -/
theorem setLIntegral_Ioc_prod_add {μ : Measure (ℝ≥0 × E)} (F : ℝ≥0 × E → ℝ≥0∞)
    {u r t : ℝ≥0} (hur : u ≤ r) (hrt : r ≤ t) :
    ∫⁻ x in Ioc u t ×ˢ univ, F x ∂μ =
      ∫⁻ x in Ioc u r ×ˢ univ, F x ∂μ + ∫⁻ x in Ioc r t ×ˢ univ, F x ∂μ := by
  rw [← Ioc_union_Ioc_eq_Ioc hur hrt, union_prod, lintegral_union
    (measurableSet_Ioc.prod MeasurableSet.univ)
    (disjoint_prod.2 (Or.inl (Ioc_disjoint_Ioc_of_le le_rfl)))]

/-- The formula is additive over adjacent intervals. -/
private theorem PathwiseFormula.trans {u r t : ℝ≥0} (hur : u ≤ r) (hrt : r ≤ t)
    (h₁ : PathwiseFormula ρ lam f w u r) (h₂ : PathwiseFormula ρ lam f w r t) :
    PathwiseFormula ρ lam f w u t := by
  unfold PathwiseFormula at *
  rw [setLIntegral_Ioc_prod_add _ hur hrt, setLIntegral_Ioc_prod_add _ hur hrt]
  calc _ = (survIic ρ f t * w t + ∫⁻ x in Ioc r t ×ˢ univ, jumpIntegrand ρ f w x ∂ρ) +
        ∫⁻ x in Ioc u r ×ˢ univ, jumpIntegrand ρ f w x ∂ρ := by ring
    _ = (survIic ρ f r * w r + ∫⁻ x in Ioc u r ×ˢ univ, jumpIntegrand ρ f w x ∂ρ) +
        ∫⁻ x in Ioc r t ×ˢ univ, jumpIntegrand ρ f w x ∂lam := by rw [h₂]; ring
    _ = _ := by rw [h₁]; ring

/-- Before the first atom after `u`, the left limit is the value at `u`. -/
private theorem survIio_eq_survIic {u s r : ℝ≥0} (h0 : ρ (Ioo u s ×ˢ univ) = 0) (hur : u < r)
    (hrs : r ≤ s) : survIio ρ f r = survIic ρ f u := by
  unfold survIio survIic
  rw [← Iic_union_Ioo_eq_Iio hur, union_prod, lintegral_union
    (measurableSet_Ioo.prod MeasurableSet.univ)
    (disjoint_prod.2 (Or.inl (disjoint_left.2 fun _ hx hx' => (not_lt.2 hx) hx'.1))),
    setLIntegral_measure_zero _ _ (measure_mono_null (prod_mono (Ioo_subset_Ioo_right hrs)
      subset_rfl) h0), add_zero]

/-- **One atom**: if `ρ` has no mass on `(u, s) × E` and is integer-valued with mass at most one
on `{s} × E`, the formula holds on `(u, s]`. -/
private theorem pathwiseFormula_of_atom (hρ : ρ.IsIntegerValued) (hf : Measurable f)
    (hw : ∀ u t, u ≤ t → w t = w u + ∫⁻ x in Ioc u t ×ˢ univ, w x.1 * (1 - ENNReal.expNeg (f x))
      ∂lam)
    {u s : ℝ≥0} (hus : u ≤ s) (h0 : ρ (Ioo u s ×ˢ univ) = 0) (h1 : ρ ({s} ×ˢ univ) ≤ 1) :
    PathwiseFormula ρ lam f w u s := by
  unfold PathwiseFormula
  rcases hus.eq_or_lt with rfl | hus
  · simp
  set e : ℝ≥0∞ := (ENNReal.expNeg (∫⁻ x in {s} ×ˢ univ, f x ∂ρ) : ℝ≥0∞)
  have hsing : MeasurableSet ({s} ×ˢ (univ : Set E)) :=
    (measurableSet_singleton s).prod MeasurableSet.univ
  have hIoc : Ioc u s ×ˢ (univ : Set E) = Ioo u s ×ˢ univ ∪ {s} ×ˢ univ := by
    rw [← union_prod]
    congr 1
    ext r
    simp only [mem_Ioc, mem_union, mem_Ioo, mem_singleton_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      rcases h₂.lt_or_eq with h₂ | h₂
      · exact Or.inl ⟨h₁, h₂⟩
      · exact Or.inr h₂
    · rintro (⟨h₁, h₂⟩ | rfl)
      · exact ⟨h₁, h₂.le⟩
      · exact ⟨hus, le_rfl⟩
  have hdisj : Disjoint (Ioo u s ×ˢ (univ : Set E)) ({s} ×ˢ univ) :=
    disjoint_prod.2 (Or.inl (disjoint_singleton_right.2 fun h => (lt_irrefl s h.2)))
  -- the value at `s`
  have hsurv : survIic ρ f s = survIic ρ f u * e := by
    have := survIio_eq_survIic (f := f) h0 hus le_rfl
    rw [survIio, survIic] at this
    rw [survIic, survIic, ← Iio_union_right (a := s), union_prod, lintegral_union hsing
      (disjoint_prod.2 (Or.inl (disjoint_singleton_right.2 (lt_irrefl s)))),
      ENNReal.expNeg_add, ENNReal.coe_mul, this]
  have hm1 : Measurable fun x => 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) := by fun_prop
  -- the jump part
  have hρpart : ∫⁻ x in Ioc u s ×ˢ univ, jumpIntegrand ρ f w x ∂ρ =
      survIic ρ f u * w s * (1 - e) := by
    rw [hIoc, lintegral_union hsing hdisj, setLIntegral_measure_zero _ _ h0, zero_add,
      setLIntegral_congr_fun hsing (g := fun x => survIio ρ f s * w s *
        (1 - ENNReal.expNeg (f x))) fun x hx => by
          simp only [jumpIntegrand, (mem_singleton_iff.1 (mem_prod.1 hx).1)],
      lintegral_const_mul _ hm1, survIio_eq_survIic h0 hus le_rfl]
    congr 1
    exact (hρ.restrict).lintegral_one_sub_expNeg (by rwa [Measure.restrict_apply_univ]) hf
  -- the compensator part
  have hlampart : ∫⁻ x in Ioc u s ×ˢ univ, jumpIntegrand ρ f w x ∂lam =
      survIic ρ f u * ∫⁻ x in Ioc u s ×ˢ univ, w x.1 * (1 - ENNReal.expNeg (f x)) ∂lam := by
    rw [← lintegral_const_mul' (survIic ρ f u) _ (survIic_ne_top ρ f u)]
    refine setLIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun x hx => ?_
    simp only [jumpIntegrand, survIio_eq_survIic h0 (mem_prod.1 hx).1.1 (mem_prod.1 hx).1.2,
      mul_assoc]
  have he : e + (1 - e) = 1 := add_tsub_cancel_of_le (ENNReal.coe_le_one_iff.2
    (ENNReal.expNeg_le_one _))
  rw [hρpart, hlampart, hsurv, ← mul_add, ← hw u s hus.le]
  calc survIic ρ f u * e * w s + survIic ρ f u * w s * (1 - e) =
      survIic ρ f u * w s * (e + (1 - e)) := by ring
    _ = _ := by rw [he, mul_one]

/-- **The first atom after `u`**: a finite integer-valued measure, with mass at most one on each
time slice, and `n + 1` points in `(u, t] × E` has a first point time `s ∈ (u, t]`: no mass on
`(u, s) × E`, and `n` points in `(s, t] × E`. It is the first occurrence time of the time marginal
(Tau Ceti's `occurrenceTime`). -/
theorem exists_first_atom_Ioc [IsFiniteMeasure ρ] (hρ : ρ.IsIntegerValued)
    (hs : ∀ t, ρ ({t} ×ˢ univ) ≤ 1) {u t : ℝ≥0} {n : ℕ}
    (hn : ρ (Ioc u t ×ˢ univ) = n + 1) :
    ∃ s, u < s ∧ s ≤ t ∧ ρ (Ioo u s ×ˢ univ) = 0 ∧ ρ (Ioc s t ×ˢ univ) = n := by
  set m := (ρ.restrict (Ioc u t ×ˢ univ)).map Prod.fst
  have hm : ∀ A, MeasurableSet A → m A = ρ ((Ioc u t ∩ A) ×ˢ univ) := by
    intro A hA
    rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]
    congr 1
    ext x
    simp [and_comm]
  have hmi : m.IsIntegerValued := hρ.restrict.map
  set τ := m.occurrenceTime 0
  have hτt : τ ≤ t := by
    rw [m.occurrenceTime_le_iff, hm _ measurableSet_Iic,
      inter_eq_left.2 Ioc_subset_Iic_self, hn]
    simp
  have hτ : τ ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hτt
  set s := τ.toNNReal
  have hτs : τ = s := (ENNReal.coe_toNNReal hτ).symm
  have hst : s ≤ t := by rw [← ENNReal.coe_le_coe, ← hτs]; exact hτt
  have hus : u < s := by
    by_contra h
    have h' : τ ≤ u := by rw [hτs]; exact_mod_cast not_lt.1 h
    rw [m.occurrenceTime_le_iff, hm _ measurableSet_Iic] at h'
    have he : Ioc u t ∩ Iic u = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Iic, mem_empty_iff_false, iff_false, not_and]
      exact fun h₁ h₂ => (not_le.2 h₁.1) h₂
    rw [he, empty_prod, measure_empty] at h'
    simp at h'
  have hsing : m {s} ≤ 1 := by
    rw [hm _ (measurableSet_singleton s)]
    exact (measure_mono (prod_mono inter_subset_right subset_rfl)).trans (hs s)
  have hIio := hmi.apply_Iio_toNNReal_occurrenceTime_le (n := 0) hτ
  have hIic := hmi.apply_Iic_toNNReal_occurrenceTime (n := 0) hτ hsing
  rw [hm _ measurableSet_Iio] at hIio
  rw [hm _ measurableSet_Iic] at hIic
  have e₁ : Ioc u t ∩ Iio s = Ioo u s := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hst⟩, h.2⟩⟩
  have e₂ : Ioc u t ∩ Iic s = Ioc u s := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Iic]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hst⟩, h.2⟩⟩
  rw [e₁] at hIio
  rw [e₂] at hIic
  refine ⟨s, hus, hst, by simpa using hIio, ?_⟩
  rw [← Ioc_union_Ioc_eq_Ioc hus.le hst, union_prod, measure_union
    (disjoint_prod.2 (Or.inl (Ioc_disjoint_Ioc_of_le le_rfl)))
    (measurableSet_Ioc.prod MeasurableSet.univ), hIic] at hn
  simp only [Nat.cast_zero, zero_add] at hn
  rw [add_comm] at hn
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 hn

/-- **The pathwise exponential formula** for a finite integer-valued measure `ρ` on `ℝ≥0 × E`
with at most one point on each time slice `{t} × E`, and a weight `w` with `dw = w (1 - e^{-f}) dλ`:
for `u ≤ t`,
`e^{-X_t} w(t) + ∫_{(u, t] × E} e^{-X_{s-}} w(s) (1 - e^{-f}) dρ
  = e^{-X_u} w(u) + ∫_{(u, t] × E} e^{-X_{s-}} w(s) (1 - e^{-f}) dλ`, `X_s = ∫_{[0, s] × E} f dρ`.
The proof is by induction on the number of points in `(u, t] × E`, cutting at the first one. -/
private theorem pathwiseFormula [IsFiniteMeasure ρ] (hρ : ρ.IsIntegerValued)
    (hs : ∀ t, ρ ({t} ×ˢ univ) ≤ 1) (hf : Measurable f)
    (hw : ∀ u t, u ≤ t → w t = w u + ∫⁻ x in Ioc u t ×ˢ univ, w x.1 * (1 - ENNReal.expNeg (f x))
      ∂lam)
    {u t : ℝ≥0} (hut : u ≤ t) : PathwiseFormula ρ lam f w u t := by
  obtain ⟨n, hn⟩ := hρ.exists_eq_natCast (measurableSet_Ioc.prod MeasurableSet.univ)
    (measure_lt_top ρ (Ioc u t ×ˢ univ))
  induction n generalizing u with
  | zero =>
    refine pathwiseFormula_of_atom hρ hf hw hut (measure_mono_null (prod_mono
      Ioo_subset_Ioc_self subset_rfl) (by simpa using hn)) (hs t)
  | succ n ih =>
    obtain ⟨s, hus, hst, h0, hn'⟩ := exists_first_atom_Ioc hρ hs (by simpa using hn)
    exact (pathwiseFormula_of_atom hρ hf hw hus.le h0 (hs s)).trans hus.le hst (ih hst hn')

end Pathwise

/-! ### Adaptedness of the restrictions -/

section Adapted

/-- The restriction of `ξ(ω)` to `R`, kept only where `ξ(ω)(R)` is finite (and `0` elsewhere). -/
private noncomputable def truncRestrict (ξ : Ω → Measure (ℝ≥0 × E)) (R : Set (ℝ≥0 × E))
    (ω : Ω) : Measure (ℝ≥0 × E) :=
  if ξ ω R < ∞ then (ξ ω).restrict R else 0

/-- The rectangles `[0, s] × A` generate the σ-algebra of `ℝ≥0 × E`. -/
private theorem prod_eq_generateFrom_Iic_prod :
    (inferInstance : MeasurableSpace (ℝ≥0 × E)) =
      MeasurableSpace.generateFrom (image2 (· ×ˢ ·) (range (Iic : ℝ≥0 → Set ℝ≥0))
        {A : Set E | MeasurableSet A}) := by
  have hC : IsCountablySpanning (range (Iic : ℝ≥0 → Set ℝ≥0)) :=
    ⟨fun n => Iic (n : ℝ≥0), fun n => mem_range_self _,
      eq_univ_of_forall fun x => mem_iUnion.2 ⟨⌈x⌉₊, Nat.le_ceil x⟩⟩
  rw [← generateFrom_prod_eq hC isCountablySpanning_measurableSet,
    MeasurableSpace.generateFrom_measurableSet, ← borel_eq_generateFrom_Iic,
    ← BorelSpace.measurable_eq]

/-- **Adaptedness of the restrictions**: if every count `ξ([0, s] × A)`, `s ≤ t`, is
`𝓖`-measurable, so is the restriction of `ξ` to `[0, t] × B` on the event where it is finite.
This is a Dynkin argument; it needs finiteness to pass to complements. -/
private theorem measurable_truncRestrict {𝓖 : MeasurableSpace Ω} {ξ : Ω → Measure (ℝ≥0 × E)}
    {t : ℝ≥0} {B : Set E} (hB : MeasurableSet B)
    (h : ∀ s ≤ t, ∀ A, MeasurableSet A → Measurable[𝓖] fun ω => ξ ω (Iic s ×ˢ A)) :
    Measurable[𝓖] (truncRestrict ξ (Iic t ×ˢ B)) := by
  set R := Iic t ×ˢ B
  have hR : Measurable[𝓖] fun ω => ξ ω R := h t le_rfl B hB
  have hfin : MeasurableSet[𝓖] {ω | ξ ω R < ∞} := measurableSet_lt hR measurable_const
  have key : ∀ S (hS : MeasurableSet S),
      Measurable[𝓖] fun ω => if ξ ω R < ∞ then ξ ω (S ∩ R) else 0 := by
    refine MeasurableSpace.induction_on_inter prod_eq_generateFrom_Iic_prod
      (isPiSystem_Iic.prod MeasurableSpace.isPiSystem_measurableSet) ?_ ?_ ?_ ?_
    · simp only [empty_inter, measure_empty, ite_self]
      exact measurable_const
    · rintro _ ⟨_, ⟨s, rfl⟩, A, hA, rfl⟩
      have e : Iic s ×ˢ A ∩ R = Iic (min s t) ×ˢ (A ∩ B) := by
        rw [prod_inter_prod, Iic_inter_Iic]
      simp only [e]
      exact Measurable.ite hfin (h _ (min_le_right s t) _ (hA.inter hB)) measurable_const
    · intro S hS ih
      have e : (fun ω => if ξ ω R < ∞ then ξ ω (Sᶜ ∩ R) else 0) = fun ω =>
          (if ξ ω R < ∞ then ξ ω R else 0) - if ξ ω R < ∞ then ξ ω (S ∩ R) else 0 := by
        funext ω
        split_ifs with hω
        · rw [show Sᶜ ∩ R = R \ (S ∩ R) by ext; simp [and_comm],
            measure_sdiff inter_subset_right
              (hS.inter ((measurableSet_Iic).prod hB)).nullMeasurableSet
              (ne_top_of_le_ne_top hω.ne (measure_mono inter_subset_right))]
        · simp
      rw [e]
      exact (Measurable.ite hfin hR measurable_const).sub ih
    · intro S hd hSm ih
      have e : (fun ω => if ξ ω R < ∞ then ξ ω ((⋃ i, S i) ∩ R) else 0) = fun ω =>
          ∑' i, if ξ ω R < ∞ then ξ ω (S i ∩ R) else 0 := by
        funext ω
        split_ifs with hω
        · rw [iUnion_inter, measure_iUnion (fun i j hij => (hd hij).mono inter_subset_left
            inter_subset_left) fun i => (hSm i).inter ((measurableSet_Iic).prod hB)]
        · simp
      rw [e]
      exact Measurable.tsum ih
  refine @Measure.measurable_of_measurable_coe _ _ _ 𝓖 _ fun S hS => ?_
  convert key S hS using 2 with ω
  simp only [truncRestrict]
  split_ifs <;> simp [Measure.restrict_apply hS]

end Adapted

/-! ### The deterministic weight of a test function -/

section MarkRate

variable {ν : Measure E}

/-- The rate `g(s) = ∫ (1 - e^{-f(s, z)}) ν(dz)` of a test function `f`. -/
private noncomputable def markRate (ν : Measure E) (f : ℝ≥0 × E → ℝ≥0∞) (s : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ z, 1 - (ENNReal.expNeg (f (s, z)) : ℝ≥0∞) ∂ν

private theorem measurable_markRate [SFinite ν] {f : ℝ≥0 × E → ℝ≥0∞} (hf : Measurable f) :
    Measurable (markRate ν f) :=
  Measurable.lintegral_prod_right' (f := fun x => 1 - (ENNReal.expNeg (f x) : ℝ≥0∞))
    (by fun_prop)

private theorem markRate_le {f : ℝ≥0 × E → ℝ≥0∞} {B : Set E} (hB : MeasurableSet B)
    (hfs : ∀ x : ℝ≥0 × E, x.2 ∉ B → f x = 0) (s : ℝ≥0) : markRate ν f s ≤ ν B := by
  calc markRate ν f s ≤ ∫⁻ z, B.indicator 1 z ∂ν := lintegral_mono fun z => by
        by_cases hz : z ∈ B
        · simp only [indicator_of_mem hz, Pi.one_apply]
          exact tsub_le_self
        · simp [indicator_of_notMem hz, hfs (s, z) hz]
    _ = ν B := lintegral_indicator_one hB

private theorem markRate_eq_zero {f : ℝ≥0 × E → ℝ≥0∞} {s : ℝ≥0} (hfs : ∀ z, f (s, z) = 0) :
    markRate ν f s = 0 := by
  simp [markRate, hfs]

/-- The weight solves `dw = w (1 - e^{-f}) dt ν(dz)`. -/
private theorem expWeight_markRate_eq_add [SFinite ν] {f : ℝ≥0 × E → ℝ≥0∞} (hf : Measurable f)
    {K : ℝ≥0} (hK : ∀ s, markRate ν f s ≤ K) {u t : ℝ≥0} (hut : u ≤ t) :
    expWeight (markRate ν f) t = expWeight (markRate ν f) u +
      ∫⁻ x in Ioc u t ×ˢ univ, expWeight (markRate ν f) x.1 * (1 - ENNReal.expNeg (f x))
        ∂(nnvolume.prod ν) := by
  have hr : (nnvolume.prod ν).restrict (Ioc u t ×ˢ univ) = (nnvolume.restrict (Ioc u t)).prod ν :=
    by rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [expWeight_eq_add (measurable_markRate hf) hK hut, hr, lintegral_prod _ (by
      exact (((monotone_expWeight hK).measurable.comp measurable_fst).mul
        (by fun_prop)).aemeasurable)]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  rw [markRate, ← lintegral_const_mul _ (by fun_prop)]

private theorem expWeight_eq_one {f : ℝ≥0 × E → ℝ≥0∞} {a : ℝ≥0}
    (hfs : ∀ x : ℝ≥0 × E, x.1 ≤ a → f x = 0) : expWeight (markRate ν f) a = 1 := by
  have : ∫⁻ r in Iic a, markRate ν f r ∂nnvolume = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Iic (g := fun _ => 0) fun r hr =>
      markRate_eq_zero fun z => hfs (r, z) hr, lintegral_zero]
  simp [expWeight, this]

private theorem expWeight_mul_expNeg [SFinite ν] {f : ℝ≥0 × E → ℝ≥0∞} (hf : Measurable f)
    {K : ℝ≥0} (hK : ∀ s, markRate ν f s ≤ K) {b : ℝ≥0}
    (hfs : ∀ x : ℝ≥0 × E, b < x.1 → f x = 0) :
    expWeight (markRate ν f) b *
      ENNReal.expNeg (∫⁻ x, 1 - ENNReal.expNeg (f x) ∂(nnvolume.prod ν)) = 1 := by
  have e : ∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂(nnvolume.prod ν) =
      ∫⁻ r in Iic b, markRate ν f r ∂nnvolume := by
    rw [lintegral_prod _ (by fun_prop), ← setLIntegral_eq_of_support_subset (s := Iic b)]
    · rfl
    · intro r hr
      by_contra hrb
      exact hr (markRate_eq_zero fun z => hfs (r, z) (not_le.1 hrb))
  have hfin : ∫⁻ r in Iic b, markRate ν f r ∂nnvolume ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Iic b, (K : ℝ≥0∞) ∂nnvolume) ?_
      (lintegral_mono fun r => hK r)
    rw [setLIntegral_const, nnvolume_Iic]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
  rw [e, expWeight, ← ENNReal.coe_toNNReal hfin, ENNReal.expNeg_coe, ENNReal.coe_toReal,
    ENNReal.ofReal_coe_nnreal.symm.trans rfl, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    Real.coe_toNNReal _ (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    ENNReal.ofReal_one]

end MarkRate

/-! ### The exponential formula on a window -/

section Window

private theorem setLIntegral_eq_inter_of_vanish {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ≥0∞} {W : Set X} (hW : MeasurableSet W) (hg : ∀ x ∉ W, g x = 0) (T : Set X) :
    ∫⁻ x in T, g x ∂μ = ∫⁻ x in W ∩ T, g x ∂μ := by
  rw [← setLIntegral_indicator hW]
  congr 1
  funext x
  by_cases hx : x ∈ W <;> simp [hx, hg]

private theorem lintegral_eq_setLIntegral_of_vanish {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g : X → ℝ≥0∞} {W : Set X} (hW : MeasurableSet W) (hg : ∀ x ∉ W, g x = 0) :
    ∫⁻ x, g x ∂μ = ∫⁻ x in W, g x ∂μ := by
  rw [← Measure.restrict_univ (μ := μ), setLIntegral_eq_inter_of_vanish hW hg, inter_univ,
    Measure.restrict_univ]

/-- A deterministic function of time and mark is predictable. -/
private theorem measurable_predictable_of_measurable (ℱ : Filtration ℝ≥0 mΩ)
    {g : ℝ≥0 × E → ℝ≥0∞} (hg : Measurable g) :
    Measurable[ℱ.predictable.prod (inferInstance : MeasurableSpace E)]
      fun p : (ℝ≥0 × Ω) × E => g (p.1.1, p.2) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact hg.comp (((measurable_fst_predictable_nnreal ℱ).comp measurable_fst).prodMk measurable_snd)

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {ξ : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}

/-- **The mean measure**: with the intensity `1`, `E ξ(S) = P(Ω) (dt ⊗ ν)(S)`. -/
theorem HasRandomMeasureIntensity.lintegral_apply_of_one
    (h : HasRandomMeasureIntensity P ℱ ξ ν 1) {S : Set (ℝ≥0 × E)} (hS : MeasurableSet S) :
    ∫⁻ ω, ξ ω S ∂P = P univ * (nnvolume.prod ν) S := by
  have := h.lintegral_eq _ (measurable_predictable_of_measurable ℱ
    (measurable_one.indicator hS))
  simp only [Pi.one_apply, mul_one, Prod.mk.eta, lintegral_indicator_one hS,
    lintegral_const] at this
  rw [this, mul_comm]

/-- **The exponential formula on a window** (Jacod 1979, proof of Theorem 3.34(b), with real
exponentials and a weight instead of a Volterra equation). Let `ξ` have the intensity `1` with
respect to `dt ν(dz)`, be integer-valued with at most one point on each time slice, almost surely.
For `F ∈ 𝓕_a` and a measurable `f ≥ 0` vanishing outside `(a, b] × B`, `ν(B) < ∞`,
`E[1_F e^{-∫ f dξ}] = P(F) e^{-∫ (1 - e^{-f}) dt ν(dz)}`. -/
theorem HasRandomMeasureIntensity.setLIntegral_expNeg_of_window [IsProbabilityMeasure P]
    [SigmaFinite ν] (h : HasRandomMeasureIntensity P ℱ ξ ν 1) (hξ : Measurable ξ)
    (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued) (hsimple : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1)
    {a b : ℝ≥0} (hab : a ≤ b) {F : Set Ω} (hF : MeasurableSet[ℱ a] F)
    {B : Set E} (hB : MeasurableSet B) (hνB : ν B ≠ ∞)
    {f : ℝ≥0 × E → ℝ≥0∞} (hf : Measurable f) (hfs : ∀ x, x ∉ Ioc a b ×ˢ B → f x = 0) :
    ∫⁻ ω in F, ENNReal.expNeg (∫⁻ x, f x ∂ξ ω) ∂P =
      P F * ENNReal.expNeg (∫⁻ x, 1 - ENNReal.expNeg (f x) ∂(nnvolume.prod ν)) := by
  set lam := nnvolume.prod ν with hlam
  set W := Ioc a b ×ˢ B with hW
  have hWm : MeasurableSet W := measurableSet_Ioc.prod hB
  have hFm : MeasurableSet F := ℱ.le a F hF
  -- the deterministic weight
  set w := expWeight (markRate ν f)
  have hK : ∀ s, markRate ν f s ≤ (ν B).toNNReal := fun s => by
    rw [ENNReal.coe_toNNReal hνB]
    exact markRate_le hB (fun x hx => hfs x fun h => hx h.2) s
  have hw : ∀ u t, u ≤ t → w t = w u + ∫⁻ x in Ioc u t ×ˢ univ,
      w x.1 * (1 - ENNReal.expNeg (f x)) ∂lam := fun u t hut =>
    expWeight_markRate_eq_add hf hK hut
  have hwa : w a = 1 := expWeight_eq_one fun x hx => hfs x fun h => (not_lt.2 hx) h.1.1
  have hwb : w b * ENNReal.expNeg (∫⁻ x, 1 - ENNReal.expNeg (f x) ∂lam) = 1 :=
    expWeight_mul_expNeg hf hK fun x hx => hfs x fun h => (not_le.2 hx) h.1.2
  have hwmono : Monotone w := monotone_expWeight hK
  have hwb_ne : w b ≠ ∞ := ENNReal.ofReal_ne_top
  -- almost surely, finitely many points in `[0, b] × B`
  have hfinb : ∀ᵐ ω ∂P, ξ ω (Iic b ×ˢ B) < ∞ := by
    refine ae_lt_top ((Measure.measurable_coe (measurableSet_Iic.prod hB)).comp hξ) ?_
    rw [h.lintegral_apply_of_one (measurableSet_Iic.prod hB), measure_univ, one_mul,
      Measure.prod_prod, nnvolume_Iic]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hνB
  -- the left limits `e^{-X_{s-}}`, an adapted version
  set Xt : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω =>
    ∫⁻ x, (Iio s ×ˢ univ).indicator f x ∂(truncRestrict ξ (Iic (min s b) ×ˢ B) ω)
  set u : ℝ≥0 → Ω → ℝ := fun s ω => (ENNReal.expNeg (Xt s ω) : ℝ)
  have hXt : ∀ ω, ξ ω (Iic b ×ˢ B) < ∞ → ∀ s, Xt s ω = ∫⁻ x in Iio s ×ˢ univ, f x ∂ξ ω := by
    intro ω hω s
    have hfin : ξ ω (Iic (min s b) ×ˢ B) < ∞ :=
      (measure_mono (prod_mono (Iic_subset_Iic.2 (min_le_right s b)) subset_rfl)).trans_lt hω
    simp only [Xt, truncRestrict, hfin, ↓reduceIte]
    have hset : W ∩ (Iio s ×ˢ univ ∩ Iic (min s b) ×ˢ B) = W ∩ Iio s ×ˢ univ :=
      Set.ext fun x => ⟨fun ⟨h₁, h₂, _⟩ => ⟨h₁, h₂⟩,
        fun ⟨h₁, h₂⟩ => ⟨h₁, h₂, le_min (le_of_lt h₂.1) h₁.1.2, h₁.2⟩⟩
    rw [setLIntegral_indicator (measurableSet_Iio.prod MeasurableSet.univ),
      setLIntegral_eq_inter_of_vanish hWm hfs (Iio s ×ˢ univ ∩ _), hset,
      ← setLIntegral_eq_inter_of_vanish hWm hfs]
  have hleft : ∀ᵐ ω ∂P, IsLeftContinuous fun s => u s ω := by
    filter_upwards [hfinb] with ω hω
    have e : (fun s => u s ω) = fun s =>
        ((ENNReal.expNeg (∫⁻ x in Iio s ×ˢ univ, f x ∂ξ ω) : ℝ≥0) : ℝ) :=
      funext fun s => by simp only [u, hXt ω hω s]
    have hlc : IsLeftContinuous fun s : ℝ≥0 => ∫⁻ x in Iio s ×ˢ univ, f x ∂ξ ω := by
      have e' : (fun s : ℝ≥0 => ∫⁻ x in Iio s ×ˢ univ, f x ∂ξ ω) = fun s =>
          ∫⁻ _ in Iio s, 1 ∂(((ξ ω).withDensity f).map Prod.fst) := by
        funext s
        rw [setLIntegral_one, Measure.map_apply measurable_fst measurableSet_Iio,
          withDensity_apply _ (measurable_fst measurableSet_Iio), prod_univ]
      rw [e']
      exact Measure.isLeftContinuous_setLIntegral_Iio _ _
    rw [e]
    exact hlc.continuous_comp (g := fun x => ((ENNReal.expNeg x : ℝ≥0) : ℝ)) (by fun_prop)
  have hadapt : StronglyAdapted ℱ u := by
    intro s
    refine Measurable.stronglyMeasurable ?_
    have hm : Measurable[ℱ s] (truncRestrict ξ (Iic (min s b) ×ˢ B)) :=
      measurable_truncRestrict hB fun s' hs' A hA =>
        (h.measurable_apply s' A hA).mono (ℱ.mono (hs'.trans (min_le_left s b))) le_rfl
    exact NNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp
      ((Measure.measurable_lintegral (hf.indicator
        (measurableSet_Iio.prod MeasurableSet.univ))).comp hm))
  obtain ⟨v, hv, hvu⟩ := hadapt.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous hleft
  -- the predictable integrand `1_F 1_{s > a} e^{-X_{s-}} w(s) (1 - e^{-f(s, z)})`
  set H : (ℝ≥0 × Ω) × E → ℝ≥0∞ := fun p => (Ioi a ×ˢ F).indicator 1 p.1 *
    (ENNReal.ofReal (v p.1.1 p.1.2) * (w p.1.1 * (1 - ENNReal.expNeg (f (p.1.1, p.2)))))
  have hH : Measurable[ℱ.predictable.prod (inferInstance : MeasurableSpace E)] H := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have ht : Measurable fun p : (ℝ≥0 × Ω) × E => p.1.1 :=
      (measurable_fst_predictable_nnreal ℱ).comp measurable_fst
    refine ((measurable_one.indicator (measurableSet_predictable_Ioi_prod hF)).comp
      measurable_fst).mul ?_
    refine ((ENNReal.measurable_ofReal.comp hv.measurable).comp measurable_fst).mul ?_
    exact (hwmono.measurable.comp ht).mul (measurable_const.sub
      (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        (hf.comp (ht.prodMk measurable_snd)))))
  have hcomp := h.lintegral_eq H hH
  simp only [Pi.one_apply, mul_one] at hcomp
  have hHv : ∀ ω, ∀ x ∉ W, H ((x.1, ω), x.2) = 0 := fun ω x hx => by simp [H, hfs x hx]
  -- the pathwise formula, path by path
  have hpath : ∀ᵐ ω ∂P, F.indicator 1 ω * (ENNReal.expNeg (∫⁻ x, f x ∂ξ ω) * w b) +
      ∫⁻ x, H ((x.1, ω), x.2) ∂ξ ω = F.indicator 1 ω + ∫⁻ x, H ((x.1, ω), x.2) ∂lam := by
    filter_upwards [hint, hsimple, hfinb, hvu] with ω hωi hωs hωf hωv
    by_cases hωF : ω ∈ F
    swap
    · have h0 : ∀ x : ℝ≥0 × E, H ((x.1, ω), x.2) = 0 := fun x => by simp [H, hωF]
      simp [hωF, h0]
    set ρ := (ξ ω).restrict W
    have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.2
      ((measure_mono (prod_mono Ioc_subset_Iic_self subset_rfl)).trans_lt hωf).ne
    have hρs : ∀ t, ρ ({t} ×ˢ univ) ≤ 1 := fun t => (Measure.restrict_apply_le _ _).trans (hωs t)
    have hPF := pathwiseFormula (lam := lam) hωi.restrict hρs hf hw hab
    unfold PathwiseFormula at hPF
    have hvanish : ∀ T, ∫⁻ x in T, f x ∂ρ = ∫⁻ x in T, f x ∂ξ ω := fun T => by
      rw [Measure.restrict_restrict' hWm, inter_comm, ← setLIntegral_eq_inter_of_vanish hWm hfs]
    have h1 : survIic ρ f b = ENNReal.expNeg (∫⁻ x, f x ∂ξ ω) := by
      rw [survIic, hvanish, setLIntegral_eq_of_support_subset]
      intro x hx
      by_contra hxb
      exact hx (hfs x fun hxW => hxb ⟨hxW.1.2, mem_univ _⟩)
    have h2 : survIic ρ f a = 1 := by
      rw [survIic, hvanish, setLIntegral_congr_fun (measurableSet_Iic.prod MeasurableSet.univ)
        (g := fun _ => 0) fun x hx => hfs x fun hxW => (not_lt.2 hx.1) hxW.1.1, lintegral_zero,
        ENNReal.expNeg_zero, ENNReal.coe_one]
    have h3 : ∀ s, survIio ρ f s = ENNReal.ofReal (v s ω) := fun s => by
      rw [hωv s, survIio, hvanish]
      simp only [u, hXt ω hωf s, ENNReal.ofReal_coe_nnreal]
    have hJ : ∀ μ' : Measure (ℝ≥0 × E), ∫⁻ x in Ioc a b ×ˢ univ, jumpIntegrand ρ f w x ∂μ' =
        ∫⁻ x, H ((x.1, ω), x.2) ∂μ' := by
      intro μ'
      have hJv : ∀ x ∉ W, jumpIntegrand ρ f w x = 0 := fun x hx => by
        simp [jumpIntegrand, hfs x hx]
      rw [lintegral_eq_setLIntegral_of_vanish hWm (hHv ω), setLIntegral_eq_inter_of_vanish hWm hJv,
        inter_eq_left.2 (prod_mono subset_rfl (subset_univ B))]
      refine setLIntegral_congr_fun hWm fun x hx => ?_
      have hmem : (x.1, ω) ∈ Ioi a ×ˢ F := ⟨hx.1.1, hωF⟩
      simp only [jumpIntegrand, H, indicator_of_mem hmem, Pi.one_apply, one_mul, h3, mul_assoc]
    rw [h1, h2, hwa, hJ, hJ, ← lintegral_eq_setLIntegral_of_vanish hWm (hHv ω)] at hPF
    simpa only [indicator_of_mem hωF, Pi.one_apply, one_mul, mul_one] using hPF
  -- integrate and cancel the (finite) compensator term
  have hmeasL : Measurable fun ω => F.indicator 1 ω * (ENNReal.expNeg (∫⁻ x, f x ∂ξ ω) * w b) :=
    (measurable_one.indicator hFm).mul ((measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp ((Measure.measurable_lintegral hf).comp hξ))).mul_const _)
  have hint1 := lintegral_congr_ae hpath
  rw [lintegral_add_left hmeasL, lintegral_add_left (measurable_one.indicator hFm), hcomp,
    lintegral_indicator_one hFm] at hint1
  have hC : ∫⁻ ω, ∫⁻ x, H ((x.1, ω), x.2) ∂lam ∂P ≠ ∞ := by
    have hbound : ∀ᵐ ω ∂P, ∫⁻ x, H ((x.1, ω), x.2) ∂lam ≤ w b * lam W := by
      filter_upwards [hvu] with ω hωv
      rw [← lintegral_indicator_const hWm]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ W
      · rw [indicator_of_mem hx]
        have hv1 : ENNReal.ofReal (v x.1 ω) ≤ 1 := by
          rw [hωv x.1]
          simpa only [u, ENNReal.ofReal_coe_nnreal] using
            ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)
        calc H ((x.1, ω), x.2) ≤ 1 * (1 * (w b * 1)) := by
              refine mul_le_mul' (indicator_le (fun _ _ => le_rfl) _) (mul_le_mul' hv1
                (mul_le_mul' (hwmono hx.1.2) tsub_le_self))
          _ = w b := by ring
      · simp [hHv ω x hx]
    refine ne_top_of_le_ne_top (b := ∫⁻ _, w b * lam W ∂P) ?_ (lintegral_mono_ae hbound)
    rw [lintegral_const, measure_univ, mul_one, Measure.prod_prod, nnvolume_Ioc]
    exact ENNReal.mul_ne_top hwb_ne (ENNReal.mul_ne_top ENNReal.coe_ne_top hνB)
  have hL := (ENNReal.add_left_inj hC).1 hint1
  have e : (fun ω => F.indicator 1 ω * (ENNReal.expNeg (∫⁻ x, f x ∂ξ ω) * w b)) =
      F.indicator fun ω => (ENNReal.expNeg (∫⁻ x, f x ∂ξ ω) : ℝ≥0∞) * w b := by
    funext ω
    by_cases hω : ω ∈ F <;> simp [hω]
  rw [e, lintegral_indicator hFm, lintegral_mul_const' _ _ hwb_ne] at hL
  calc ∫⁻ ω in F, (ENNReal.expNeg (∫⁻ x, f x ∂ξ ω) : ℝ≥0∞) ∂P =
      (∫⁻ ω in F, (ENNReal.expNeg (∫⁻ x, f x ∂ξ ω) : ℝ≥0∞) ∂P) * (w b *
        ENNReal.expNeg (∫⁻ x, 1 - ENNReal.expNeg (f x) ∂lam)) := by rw [hwb, mul_one]
    _ = _ := by rw [← mul_assoc, hL]

end Window

/-! ### Watanabe's characterisation -/

section Watanabe

open TauCeti.Probability

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {ξ : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}

/-- With the intensity `1`, almost surely no point falls at time `0`. -/
private theorem HasRandomMeasureIntensity.ae_apply_zero_prod_eq_zero [SFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν 1) (hξ : Measurable ξ) :
    ∀ᵐ ω ∂P, ξ ω ({0} ×ˢ univ) = 0 := by
  have hS : MeasurableSet (({0} : Set ℝ≥0) ×ˢ (univ : Set E)) :=
    (measurableSet_singleton 0).prod MeasurableSet.univ
  refine (lintegral_eq_zero_iff (f := fun ω => ξ ω ({0} ×ˢ univ))
    ((Measure.measurable_coe hS).comp hξ)).1 ?_
  rw [h.lintegral_apply_of_one hS, Measure.prod_prod, measure_singleton, zero_mul, mul_zero]

/-- **The conditional Laplace functional after time `a`** (Jacod 1979, (3.35), with real
exponentials). Let `ξ` have the intensity `1` with respect to `dt ν(dz)`, `ν` σ-finite (infinite
activity allowed), and be almost surely integer-valued with at most one point on each time slice.
For `F ∈ 𝓕_a` and a measurable `f ≥ 0` vanishing on `[0, a] × E`,
`E[1_F e^{-∫ f dξ}] = P(F) e^{-∫ (1 - e^{-f}) dt ν(dz)}`. -/
theorem HasRandomMeasureIntensity.setLIntegral_expNeg [IsProbabilityMeasure P] [SigmaFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν 1) (hξ : Measurable ξ)
    (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued) (hsimple : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1)
    {a : ℝ≥0} {F : Set Ω} (hF : MeasurableSet[ℱ a] F) {f : ℝ≥0 × E → ℝ≥0∞} (hf : Measurable f)
    (hfa : ∀ x : ℝ≥0 × E, x.1 ≤ a → f x = 0) :
    ∫⁻ ω in F, ENNReal.expNeg (∫⁻ x, f x ∂ξ ω) ∂P =
      P F * ENNReal.expNeg (∫⁻ x, 1 - ENNReal.expNeg (f x) ∂(nnvolume.prod ν)) := by
  set S : ℕ → Set (ℝ≥0 × E) := fun n => Ioc a (a + n) ×ˢ spanningSets ν n
  have hS : ∀ n, MeasurableSet (S n) := fun n =>
    measurableSet_Ioc.prod (measurableSet_spanningSets ν n)
  set fn : ℕ → ℝ≥0 × E → ℝ≥0∞ := fun n => (S n).indicator f
  have hfn : ∀ n, Measurable (fn n) := fun n => hf.indicator (hS n)
  have hmono : Monotone fn := fun n m hnm => indicator_le_indicator_of_subset
    (prod_mono (Ioc_subset_Ioc_right (by simpa using hnm)) (monotone_spanningSets ν hnm))
    (fun _ => zero_le)
  have hsup : ∀ x, ⨆ n, fn n x = f x := by
    intro x
    by_cases hx : x.1 ≤ a
    · simp only [fn, hfa x hx, indicator_apply_eq_zero.2 fun _ => hfa x hx, iSup_const]
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge x.1
    obtain ⟨N₂, hN₂⟩ := mem_iUnion.1 ((iUnion_spanningSets ν).symm ▸ mem_univ x.2)
    refine le_antisymm (iSup_le fun n => indicator_le_self _ _ _) (le_iSup_of_le (max N₁ N₂) ?_)
    simp only [fn, S]
    rw [indicator_of_mem]
    refine ⟨⟨not_le.1 hx, hN₁.trans ?_⟩, monotone_spanningSets ν (le_max_right N₁ N₂) hN₂⟩
    calc (N₁ : ℝ≥0) ≤ max N₁ N₂ := by exact_mod_cast le_max_left N₁ N₂
      _ ≤ a + (max N₁ N₂ : ℕ) := le_add_self
  have hwin : ∀ n, ∫⁻ ω in F, ENNReal.expNeg (∫⁻ x, fn n x ∂ξ ω) ∂P =
      P F * ENNReal.expNeg (∫⁻ x, 1 - ENNReal.expNeg (fn n x) ∂(nnvolume.prod ν)) :=
    fun n => h.setLIntegral_expNeg_of_window hξ hint hsimple le_self_add hF
      (measurableSet_spanningSets ν n) (measure_spanningSets_lt_top ν n).ne (hfn n)
      fun x hx => indicator_of_notMem hx f
  have hL := Measure.tendsto_laplaceFunctional_iSup (P := P.restrict F) hξ hfn hmono
  simp only [hsup, Measure.laplaceFunctional_def] at hL
  have hR : Tendsto (fun n => P F * (ENNReal.expNeg
      (∫⁻ x, 1 - ENNReal.expNeg (fn n x) ∂(nnvolume.prod ν)) : ℝ≥0∞)) atTop
      (𝓝 (P F * ENNReal.expNeg (∫⁻ x, 1 - ENNReal.expNeg (f x) ∂(nnvolume.prod ν)))) := by
    refine ENNReal.Tendsto.const_mul (((ENNReal.continuous_coe.comp
      ENNReal.continuous_expNeg).tendsto _).comp ?_) (Or.inr (measure_ne_top P F))
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => by fun_prop)
      (ae_of_all _ fun x n m hnm => ENNReal.monotone_one_sub_expNeg (hmono hnm x))
      (ae_of_all _ fun x => ?_)
    have ht : Tendsto (fun n => fn n x) atTop (𝓝 (f x)) := by
      rw [← hsup x]
      exact tendsto_atTop_iSup fun n m hnm => hmono hnm x
    exact ((ENNReal.continuous_sub_left ENNReal.one_ne_top).comp
      (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg)).continuousAt.tendsto.comp ht
  exact tendsto_nhds_unique (hL.congr fun n => hwin n) hR

/-- **The Laplace functional** of a random measure with the intensity `1`: under the hypotheses
of `HasRandomMeasureIntensity.setLIntegral_expNeg`, `E e^{-∫ f dξ} = e^{-∫ (1 - e^{-f}) dt ν(dz)}`
for every measurable `f ≥ 0`. -/
theorem HasRandomMeasureIntensity.laplaceFunctional_eq_expNeg [IsProbabilityMeasure P]
    [SigmaFinite ν] (h : HasRandomMeasureIntensity P ℱ ξ ν 1) (hξ : Measurable ξ)
    (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued) (hsimple : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1)
    {f : ℝ≥0 × E → ℝ≥0∞} (hf : Measurable f) :
    P.laplaceFunctional ξ f =
      ENNReal.expNeg (∫⁻ x, 1 - ENNReal.expNeg (f x) ∂(nnvolume.prod ν)) := by
  set T := Ioi (0 : ℝ≥0) ×ˢ (univ : Set E)
  have hT : MeasurableSet T := measurableSet_Ioi.prod MeasurableSet.univ
  set f₁ := T.indicator f
  have hsub : Tᶜ ⊆ {0} ×ˢ univ := fun x hx => ⟨le_antisymm (not_lt.1 fun h => hx ⟨h, trivial⟩)
    zero_le, mem_univ _⟩
  have hlam0 : (nnvolume.prod ν) ({0} ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, measure_singleton, zero_mul]
  have hξ0 := h.ae_apply_zero_prod_eq_zero hξ
  have he : ∀ μ : Measure (ℝ≥0 × E), μ ({0} ×ˢ univ) = 0 → f =ᵐ[μ] f₁ := by
    intro μ hμ
    have : ∀ᵐ x ∂μ, x ∈ T := measure_mono_null hsub hμ
    filter_upwards [this] with x hx
    simp only [f₁, indicator_of_mem hx]
  have key := h.setLIntegral_expNeg hξ hint hsimple (a := 0) MeasurableSet.univ
    (hf.indicator hT) fun x hx => indicator_of_notMem (fun (hxT : x ∈ T) => not_le.2 hxT.1 hx) f
  rw [Measure.restrict_univ, measure_univ, one_mul] at key
  have hlam : ∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂(nnvolume.prod ν) =
      ∫⁻ x, 1 - (ENNReal.expNeg (f₁ x) : ℝ≥0∞) ∂(nnvolume.prod ν) :=
    lintegral_congr_ae ((he _ hlam0).fun_comp fun y => 1 - (ENNReal.expNeg y : ℝ≥0∞))
  rw [Measure.laplaceFunctional_def, hlam, ← key]
  refine lintegral_congr_ae ?_
  filter_upwards [hξ0] with ω hω
  rw [lintegral_congr_ae (he _ hω)]

/-- **Watanabe's characterisation of Poisson random measures** (Jacod 1979, Theorem 3.34(b), for
the deterministic intensity `dt ν(dz)`; Watanabe 1964 for counting processes). A random measure
on `ℝ≥0 × E` with the intensity `1` with respect to `dt ν(dz)` in some filtration, `ν` σ-finite
(infinite activity allowed), which is almost surely integer-valued with at most one point on each
time slice `{t} × E`, is a Poisson random measure of intensity `dt ⊗ ν`. -/
theorem HasRandomMeasureIntensity.isPoissonRandomMeasure [IsProbabilityMeasure P] [SigmaFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν 1) (hξ : Measurable ξ)
    (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued) (hsimple : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1) :
    IsPoissonRandomMeasure P ξ (nnvolume.prod ν) :=
  isPoissonRandomMeasure_of_laplaceFunctional hξ fun _ hf =>
    h.laplaceFunctional_eq_expNeg hξ hint hsimple hf

/-- **Independence of the future** (Jacod 1979, Definition 3.32(iii)): under the hypotheses of
`HasRandomMeasureIntensity.isPoissonRandomMeasure`, the restriction of `ξ` to `(a, ∞) × E` is
independent of `𝓕_a`, for every `a`. -/
theorem HasRandomMeasureIntensity.indep_restrict_Ioi [IsProbabilityMeasure P] [SigmaFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν 1) (hξ : Measurable ξ)
    (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued) (hsimple : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1)
    (a : ℝ≥0) :
    Indep (ℱ a) (MeasurableSpace.comap (fun ω => (ξ ω).restrict (Ioi a ×ˢ univ)) inferInstance)
      P := by
  set T := Ioi a ×ˢ (univ : Set E)
  have hT : MeasurableSet T := measurableSet_Ioi.prod MeasurableSet.univ
  set η := fun ω => (ξ ω).restrict T
  have hη : Measurable η := (Measure.measurable_restrict hT).comp hξ
  rw [Indep_iff]
  rintro t₁ _ ht₁ ⟨G, hG, rfl⟩
  have hlap : ∀ F, MeasurableSet[ℱ a] F → ∀ g : ℝ≥0 × E → ℝ≥0∞, Measurable g →
      (P.restrict F).laplaceFunctional η g =
        P F * ENNReal.expNeg (∫⁻ x, 1 - ENNReal.expNeg (T.indicator g x) ∂(nnvolume.prod ν)) := by
    intro F hF g hg
    rw [Measure.laplaceFunctional_def, ← h.setLIntegral_expNeg hξ hint hsimple hF
      (hg.indicator hT) fun x hx => indicator_of_notMem (fun (hxT : x ∈ T) => not_le.2 hxT.1 hx) g]
    refine lintegral_congr fun ω => ?_
    rw [lintegral_indicator hT]
  have key : (P.restrict t₁).map η = (P t₁ • P).map η := by
    refine Measure.map_eq_of_laplaceFunctional_eq hη.aemeasurable hη.aemeasurable
      fun g hg => ?_
    rw [hlap t₁ ht₁ g hg]
    have h1 := hlap univ MeasurableSet.univ g hg
    rw [Measure.restrict_univ, measure_univ, one_mul] at h1
    rw [Measure.laplaceFunctional_def, lintegral_smul_measure, ← Measure.laplaceFunctional_def,
      h1, smul_eq_mul]
  have := congrArg (fun μ => μ G) key
  rw [Measure.map_apply hη hG, Measure.map_apply hη hG, Measure.restrict_apply (hη hG),
    smul_apply, smul_eq_mul] at this
  rw [inter_comm, this]

/-- **Independence from `𝓕_0`**: under the hypotheses of
`HasRandomMeasureIntensity.isPoissonRandomMeasure`, `ξ` is independent of `𝓕_0`. -/
theorem HasRandomMeasureIntensity.indep_zero [IsProbabilityMeasure P] [SigmaFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν 1) (hξ : Measurable ξ)
    (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued) (hsimple : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1) :
    Indep (ℱ 0) (MeasurableSpace.comap ξ inferInstance) P := by
  set η := fun ω => (ξ ω).restrict (Ioi (0 : ℝ≥0) ×ˢ (univ : Set E))
  have hind := h.indep_restrict_Ioi hξ hint hsimple 0
  rw [Indep_iff] at hind ⊢
  rintro t₁ _ ht₁ ⟨G, hG, rfl⟩
  have hae : ξ ⁻¹' G =ᵐ[P] η ⁻¹' G := by
    have : ∀ᵐ ω ∂P, η ω = ξ ω := by
      filter_upwards [h.ae_apply_zero_prod_eq_zero hξ] with ω hω
      refine Measure.restrict_eq_self_of_ae_mem (measure_mono_null (fun x hx => ?_) hω)
      refine ⟨le_antisymm (not_lt.1 fun h' => hx ⟨h', trivial⟩) zero_le, mem_univ _⟩
    filter_upwards [this] with ω hω
    simp only [mem_preimage, hω]
  rw [measure_congr (EventuallyEqSet.rfl.inter hae), measure_congr hae]
  exact hind t₁ (η ⁻¹' G) ht₁ ⟨G, hG, rfl⟩

/-- **Jacod 1979, Theorem 3.34**: for an adapted, almost surely integer-valued random measure
`ξ` on `ℝ≥0 × E` with at most one point on each time slice, and `ν` σ-finite, `ξ` has the
intensity `1` with respect to `dt ν(dz)` in `𝓕` if and only if it is a Poisson random measure of
intensity `dt ⊗ ν` whose restriction to `(a, ∞) × E` is independent of `𝓕_a` for every `a`.
The converse direction is `IsPoissonRandomMeasure.hasRandomMeasureIntensity_of_indep`. -/
theorem hasRandomMeasureIntensity_one_iff [IsProbabilityMeasure P] [SigmaFinite ν]
    (hadapt : ∀ t A, MeasurableSet A → Measurable[ℱ t] fun ω => ξ ω (Iic t ×ˢ A))
    (hξ : Measurable ξ) (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued)
    (hsimple : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1) :
    HasRandomMeasureIntensity P ℱ ξ ν 1 ↔ IsPoissonRandomMeasure P ξ (nnvolume.prod ν) ∧
      ∀ a : ℝ≥0, Indep (ℱ a)
        (MeasurableSpace.comap (fun ω => (ξ ω).restrict (Ioi a ×ˢ univ)) inferInstance) P :=
  ⟨fun h => ⟨h.isPoissonRandomMeasure hξ hint hsimple, h.indep_restrict_Ioi hξ hint hsimple⟩,
    fun h => IsPoissonRandomMeasure.hasRandomMeasureIntensity_of_indep h.1 hadapt h.2⟩

end Watanabe

/-! ### The simplicity hypothesis is needed -/

section Doubling

open TauCeti.Probability

variable {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}

/-- **Doubling a Poisson random measure**: `2N` keeps the intensity `1`, now with respect to
`dt (2ν)(dz)`, in the natural filtration of `N`. -/
theorem IsPoissonRandomMeasure.hasRandomMeasureIntensity_two_smul [SigmaFinite ν]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) :
    HasRandomMeasureIntensity P (poissonFiltration N h.measurable)
      (fun ω => (2 : ℝ≥0∞) • N ω) ((2 : ℝ≥0∞) • ν) 1 where
  measurable_apply t A hA := by
    simpa only [smul_apply, smul_eq_mul] using
      ((IsPoissonRandomMeasure.hasRandomMeasureIntensity h).measurable_apply t A hA).const_mul 2
  measurable_intensity := measurable_const
  lintegral_eq H hH := by
    have := (IsPoissonRandomMeasure.hasRandomMeasureIntensity h).lintegral_eq H hH
    simp only [Pi.one_apply, mul_one] at this ⊢
    simp only [lintegral_smul_measure, Measure.prod_smul_right, smul_eq_mul]
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _
      ENNReal.ofNat_ne_top, this]

/-- **The simplicity hypothesis of `HasRandomMeasureIntensity.isPoissonRandomMeasure` is needed.**
For a Poisson random measure `N` of intensity `dt ⊗ ν` with `0 < ν(B) < ∞` for some `B`, the
random measure `2N` is integer-valued wherever `N` is and has the intensity `1` with respect to
`dt (2ν)(dz)` (`IsPoissonRandomMeasure.hasRandomMeasureIntensity_two_smul`), but it is not a
Poisson random measure of intensity `dt ⊗ 2ν`: its counts are even. Its points are double. -/
theorem IsPoissonRandomMeasure.not_isPoissonRandomMeasure_two_smul [SFinite ν]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν)) {B : Set E} (hB : MeasurableSet B)
    (hB0 : ν B ≠ 0) (hBt : ν B ≠ ∞) :
    ¬ IsPoissonRandomMeasure P (fun ω => (2 : ℝ≥0∞) • N ω) (nnvolume.prod ((2 : ℝ≥0∞) • ν)) := by
  intro h2
  have := h.isProbabilityMeasure
  set A := Iic (1 : ℝ≥0) ×ˢ B
  have hA : MeasurableSet A := measurableSet_Iic.prod hB
  have hlamA : (nnvolume.prod ν) A = ν B := by
    rw [Measure.prod_prod, nnvolume_Iic, ENNReal.coe_one, one_mul]
  have h2A : (nnvolume.prod ((2 : ℝ≥0∞) • ν)) A = 2 * ν B := by
    rw [Measure.prod_prod, nnvolume_Iic, ENNReal.coe_one, one_mul, smul_apply,
      smul_eq_mul]
  have hfin : 2 * ν B < ∞ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top hBt.lt_top
  have hlaw := h2.hasLaw hA (h2A ▸ hfin)
  rw [h2A] at hlaw
  have hX : Measurable fun ω => ((2 : ℝ≥0∞) • N ω) A := (Measure.measurable_coe hA).comp
    h2.measurable
  -- the count `2 N(A)` is never `1`
  have hnull : P ((fun ω => ((2 : ℝ≥0∞) • N ω) A) ⁻¹' {1}) = 0 := by
    refine measure_mono_null (t := {ω | ¬ ∃ m : ℕ, N ω A = m}) ?_ ?_
    · rintro ω hω ⟨m, hm⟩
      simp only [mem_preimage, mem_singleton_iff, smul_apply, smul_eq_mul, hm] at hω
      have : ((2 * m : ℕ) : ℝ≥0∞) = ((1 : ℕ) : ℝ≥0∞) := by push_cast; exact hω
      have := Nat.cast_injective this
      omega
    · exact ae_iff.1 (h.ae_exists_eq_natCast hA (hlamA ▸ hBt.lt_top))
  rw [← Measure.map_apply hX (measurableSet_singleton 1), hlaw.map_eq,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton 1)] at hnull
  have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {1} = {1} := by
    ext n
    simp
  rw [hpre] at hnull
  refine (poissonMeasure_singleton_ne_zero_iff _ 1).2 (Or.inl ?_) hnull
  rw [Ne, ENNReal.toNNReal_eq_zero_iff, not_or]
  exact ⟨mul_ne_zero two_ne_zero hB0, hfin.ne⟩

end Doubling

end ProbabilityTheory.MarkedPointProcess
