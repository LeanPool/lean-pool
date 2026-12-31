/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovHellingerLimit

/-!
# Girsanov's theorem for a random measure in infinite activity

Under `Q = L_T · P`, `L_T` the Girsanov density of a random predictable factor `φ`, a random
measure with compensator `ds ν(dz)` under `P` (`ν` σ-finite, the points not enumerable in time)
has the intensity `φ` on `[0, T] × E` (form (D), `HasRandomMeasureIntensity` of
`MarkedPointProcessIntensityBridge`), in the absolutely summable case
(`MarkedPointProcessGirsanovInfiniteActivity`) and in the Hellinger case (the compensated limit
of `MarkedPointProcessGirsanovHellingerLimit`). This is Jacod (1979), Theorem 7.31, for these
densities.

## Main results

* `HasRandomMeasureIntensity.lintegral_mul_setLIntegral_eq_of_tendsto`: if the box densities
  `Lₙ` of `φ` on `[0, T] × Bₙ` (`girsanovBoxDensity`, `Bₙ ↑ E`, `ν(Bₙ) < ∞`) converge to `L` in
  `L¹(P)` and `E L = 1`, then `E[L ∫_{[0, T] × E} H dξ] = E[L ∫_{[0, T] × E} H φ dλ]` for every
  predictable `H ≥ 0`.
* `HasRandomMeasureIntensity.withDensity_restrict_of_tendsto`: the same as form (D): `Q = L · P`
  is a probability under which `ξ|_{[0, T] × E}` has the intensity `1_{s ≤ T} φ`.
* `HasRandomMeasureIntensity.withDensity_of_tendsto`: for an `𝓕_T`-measurable `L`, `ξ` has the
  intensity `φ` on `[0, T] × E` and its old intensity `ψ₀` after `T` under `Q`.
* **The absolutely summable case** (`∫_{[0, T] × E} |φ - 1| dλ ≤ K` almost surely, where
  `HasRandomMeasureIntensity.tendsto_girsanovBoxDensity` gives the `L¹` limit
  `girsanovHorizonDensity`):
  `HasRandomMeasureIntensity.withDensity_girsanovHorizonDensity_restrict`,
  `HasRandomMeasureIntensity.withDensity_girsanovHorizonDensity` and, for a Poisson random
  measure in its natural filtration,
  `IsPoissonRandomMeasure.hasRandomMeasureIntensity_withDensity_girsanovHorizonDensity`;
  `IsAdaptedRandomMeasure.exists_measurable_ae_eq_girsanovHorizonDensity` gives the
  `𝓕_T`-measurable version of the density.
* **The Hellinger case** (`∫_{[0, T] × E} (√φ - 1)² dλ ≤ K` almost surely and `ξ` time-simple,
  where `HasRandomMeasureIntensity.tendsto_girsanovBoxDensity_of_hellingerSq` gives the
  `L¹` limit `girsanovHellingerDensity`):
  `HasRandomMeasureIntensity.withDensity_girsanovHellingerDensity_restrict`,
  `HasRandomMeasureIntensity.withDensity_girsanovHellingerDensity` and
  `IsPoissonRandomMeasure.hasRandomMeasureIntensity_withDensity_girsanovHellingerDensity`;
  `HasRandomMeasureIntensity.exists_measurable_ae_eq_girsanovHellingerDensity` (an
  `𝓕_T`-measurable version, through the `L²` process at `T`).
* **Equivalence for a positive factor** (Hellinger case, `φ > 0`):
  `HasRandomMeasureIntensity.ae_girsanovHellingerDensity_ne_zero` (finitely many points fall where
  `φ ∉ [¼, 9/4]`, so the density is almost surely positive) and
  `HasRandomMeasureIntensity.absolutelyContinuous_withDensity_girsanovHellingerDensity`
  (`P ≪ Q`); `lintegral_ne_top_of_isIntegerValued` (a finite integer-valued measure integrates
  every finite function to a finite value).
* Tools on products over atoms: `atomProduct_mul_le` (`∏ f · ∏ g ≤ ∏ f g` for `0 < g < ∞`, on
  every measure), `atomProduct_restrict_of_eq_one`, and the lower bounds
  `one_add_mul_lintegral_le_atomProduct` (`∏ (1 + r H) ≥ 1 + s ∫ H`) and
  `expNeg_mul_lintegral_le_atomProduct` (`∏ (1 - s H) ≥ e^{-r ∫ H}`) for `0 ≤ H ≤ 1`,
  `s (1 + r) = r`.

## Proof

Not by a product formula for the density process, but by the maximality of `E L = 1`. For a
predictable `0 ≤ H ≤ 1` vanishing outside a box `[0, T] × Bₘ`, perturb the factor into
`φ (1 + r H)` and `φ (1 - s H)`, `s (1 + r) = r`. Path by path, `Lₙ(φ) ∏ g · c ≤ Lₙ(φ g)` with
`c = e^{-r ∫ H φ dλ}` or `exp(s ∫ H φ dλ)` (`atomProduct_mul_le`).
`HasRandomMeasureIntensity.lintegral_girsanovBoxDensity_le` (`E Lₙ(φ g) ≤ 1`, with no condition
on the factor) and the `L¹` convergence (through truncations of the multiplier) give
`E[L ∏ g · c] ≤ 1`. With `N = ∫ H dξ` and `Λ = ∫ H φ dλ`, the lower bounds on `∏ (1 ± ·)` and
`E L = 1` give `E[L N e^{-r Λ}] ≤ (1 + r) E[L Λ]` and `E[L Λ e^{-r N}] ≤ (1 + r) E[L N]`; as
`r → 0`, `E[L N] = E[L Λ]`. These are the two one-sided derivatives at `ε = 0` of
`ε ↦ E[L ∏ (1 + ε H) e^{-ε Λ}] ≤ 1`, maximal at `ε = 0`. Bounded integrands on the boxes increase
to every integrand on `[0, T] × E`. After `T`, `(s, ω) ↦ 1_{T < s} L(ω)` is predictable for an
`𝓕_T`-measurable `L`, and the intensity of `ξ` under `P` applies.

## Conventions

* As in `MarkedPointProcessGirsanovInfiniteActivity`: time is `ℝ≥0` with `TauCeti.nnvolume`, the
  horizon is `[0, T]` with `T < ∞`. Under `P` the reference density `ψ₀` is predictable on the
  whole time axis relative to `λ = ds ν(dz)` with σ-finite `ν`, and equals one on `[0, T] × E`.
  The adapted random measure `ξ` is almost surely integer-valued with total mass at most one
  on every time slice. The factor `φ` is predictable with
  values in `[0, ∞]`, unbounded, possibly `0` or `∞`. Positivity of `φ` is needed only for
  `P ≪ Q`. The Hellinger case also asks `ξ` to be time-simple (`IsTimeSimple`), for the `L²`
  integral.
* **Only "`L` is the `L¹` limit of the box densities, with `E L = 1`" is used**, so that the proof
  applies unchanged to the Hellinger case; only `∫ (L - Lₙ)⁺ dP → 0` enters, which given
  `E Lₙ ≤ 1 = E L` is equivalent to the `L¹` convergence. The summable and Hellinger cases are
  the two instances proved here.
* Form (D) under `Q` is stated for `ξ|_{[0, T] × E}`, for every `L`, and on the whole time axis
  for an `𝓕_T`-measurable `L`; the summable and Hellinger densities have such versions, and `Q`
  does not depend on the version. Jacod's Theorem 7.31 gives the `Q`-compensator `Y λ` with `Y`
  defined by a conditional expectation; here `Y = φ` is identified directly, without
  martingales.

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, Springer (1979),
  doi:10.1007/BFb0064907, Chapter III (3.18); Chapter VII, Theorem 7.31.
* L. Leskelä, *Information divergences and likelihood ratios of Poisson processes and point
  patterns*, IEEE Trans. Inf. Theory 70 (2024), doi:10.1109/TIT.2024.3472448, Theorem 4
  (arXiv:2404.00294, Theorem 4.4), for the deterministic Poisson likelihood ratio.
-/

@[expose] public section

open MeasureTheory Set Filter TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

/-! ### Products over atoms -/

section AtomProduct

variable {X : Type*} [MeasurableSpace X]

/-- `log⁺ y`, the first exponent of `atomProduct`. -/
private noncomputable def logPlusENN (y : ℝ≥0∞) : ℝ≥0∞ := (ENNReal.log (max y 1)).toENNReal

/-- `log⁻ y`, the second exponent of `atomProduct`. -/
private noncomputable def logMinusENN (y : ℝ≥0∞) : ℝ≥0∞ := (-ENNReal.log (min y 1)).toENNReal

private theorem atomProduct_eq_logPlusENN (ρ : Measure X) (f : X → ℝ≥0∞) :
    atomProduct ρ f = EReal.exp ((∫⁻ x, logPlusENN (f x) ∂ρ : ℝ≥0∞) : EReal) *
      ENNReal.expNeg (∫⁻ x, logMinusENN (f x) ∂ρ) := rfl

private theorem measurable_logPlusENN : Measurable logPlusENN := measurable_toENNReal_log_max

private theorem measurable_logMinusENN : Measurable logMinusENN :=
  measurable_toENNReal_neg_log_min

/-- At a finite positive `y`, `log⁺ y` and `log⁻ y` are the parts of the real logarithm. -/
private theorem logPlusENN_eq_ofReal {y : ℝ≥0∞} (h0 : y ≠ 0) (ht : y ≠ ∞) :
    logPlusENN y = ENNReal.ofReal (max (Real.log y.toReal) 0) ∧
      logMinusENN y = ENNReal.ofReal (max (-Real.log y.toReal) 0) := by
  have hpos : 0 < y.toReal := ENNReal.toReal_pos h0 ht
  have hy : y = ENNReal.ofReal y.toReal := (ENNReal.ofReal_toReal ht).symm
  have hmax : max y 1 = ENNReal.ofReal (max y.toReal 1) := by
    rw [ENNReal.ofReal_max, ← hy, ENNReal.ofReal_one]
  have hmin : min y 1 = ENNReal.ofReal (min y.toReal 1) := by
    rw [ENNReal.ofReal_min, ← hy, ENNReal.ofReal_one]
  refine ⟨?_, ?_⟩
  · rw [logPlusENN, hmax, ENNReal.log_ofReal_of_pos (lt_max_of_lt_left hpos),
      EReal.real_coe_toENNReal]
    congr 1
    rcases le_total y.toReal 1 with h | h
    · rw [max_eq_right h, Real.log_one, max_eq_right (Real.log_nonpos hpos.le h)]
    · rw [max_eq_left h, max_eq_left (Real.log_nonneg h)]
  · rw [logMinusENN, hmin, ENNReal.log_ofReal_of_pos (lt_min hpos one_pos), ← EReal.coe_neg,
      EReal.real_coe_toENNReal]
    congr 1
    rcases le_total y.toReal 1 with h | h
    · rw [min_eq_left h, max_eq_left (neg_nonneg.2 (Real.log_nonpos hpos.le h))]
    · rw [min_eq_right h, Real.log_one, neg_zero, max_eq_right (neg_nonpos.2 (Real.log_nonneg h))]

/-- **The exponents of a product**: for `0 < y < ∞`,
`log⁺(xy) + log⁻ x + log⁻ y = log⁺ x + log⁺ y + log⁻(xy)`, and `log⁻(xy) ≤ log⁻ x + log⁻ y`. -/
private theorem logPlusENN_mul_add (x : ℝ≥0∞) {y : ℝ≥0∞} (h0 : y ≠ 0) (ht : y ≠ ∞) :
    logPlusENN (x * y) + (logMinusENN x + logMinusENN y) =
        logPlusENN x + logPlusENN y + logMinusENN (x * y) ∧
      logMinusENN (x * y) ≤ logMinusENN x + logMinusENN y := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [logPlusENN, logMinusENN]
  rcases eq_or_ne x ∞ with rfl | hxt
  · simp [logPlusENN, logMinusENN, ENNReal.top_mul h0]
  obtain ⟨hpx, hmx⟩ := logPlusENN_eq_ofReal hx0 hxt
  obtain ⟨hpy, hmy⟩ := logPlusENN_eq_ofReal h0 ht
  obtain ⟨hpxy, hmxy⟩ := logPlusENN_eq_ofReal (mul_ne_zero hx0 h0) (ENNReal.mul_ne_top hxt ht)
  have hlog : Real.log (x * y).toReal = Real.log x.toReal + Real.log y.toReal := by
    rw [ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_pos hx0 hxt).ne'
      (ENNReal.toReal_pos h0 ht).ne']
  rw [hpx, hmx, hpy, hmy, hpxy, hmxy, hlog]
  set a := Real.log x.toReal
  set b := Real.log y.toReal
  have hs := max_zero_sub_max_neg_zero_eq_self a
  have hs' := max_zero_sub_max_neg_zero_eq_self b
  have hs'' := max_zero_sub_max_neg_zero_eq_self (a + b)
  refine ⟨?_, ?_⟩
  · rw [← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
      ← ENNReal.ofReal_add (le_max_right _ _) (add_nonneg (le_max_right _ _) (le_max_right _ _)),
      ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
      ← ENNReal.ofReal_add (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)]
    congr 1
    linarith
  · rw [← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    refine ENNReal.ofReal_le_ofReal (max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _)))
    linarith [le_max_left (-a) 0, le_max_left (-b) 0]

/-- `exp(a) e^{-b} ≤ exp(a') e^{-b'}` when `a + b' = a' + b` and `b' ≤ b`, in `[0, ∞]`. -/
private theorem exp_mul_expNeg_le_of_add_eq {a b a' b' : ℝ≥0∞} (hb : b' ≤ b)
    (h : a + b' = a' + b) :
    EReal.exp (a : EReal) * (ENNReal.expNeg b : ℝ≥0∞) ≤
      EReal.exp (a' : EReal) * (ENNReal.expNeg b' : ℝ≥0∞) := by
  rcases eq_or_ne b ∞ with rfl | hbt
  · simp
  have hb't : b' ≠ ∞ := ne_top_of_le_ne_top hbt hb
  rcases eq_or_ne a ∞ with rfl | hat
  · have ha' : a' = ∞ := by
      by_contra ha'
      rw [top_add] at h
      exact ENNReal.add_ne_top.2 ⟨ha', hbt⟩ h.symm
    subst ha'
    have hpos : (ENNReal.expNeg b' : ℝ≥0∞) ≠ 0 := by
      rw [ENNReal.coe_ne_zero, Ne, ENNReal.expNeg_eq_zero_iff]
      exact hb't
    simp [EReal.coe_ennreal_top, EReal.exp_top, ENNReal.top_mul hpos]
  have ha't : a' ≠ ∞ := by
    intro ha'
    rw [ha', top_add] at h
    exact ENNReal.add_ne_top.2 ⟨hat, hb't⟩ h
  lift a to ℝ≥0 using hat
  lift b to ℝ≥0 using hbt
  lift a' to ℝ≥0 using ha't
  lift b' to ℝ≥0 using hb't
  have h' : (a : ℝ) + b' = a' + b := by exact_mod_cast h
  have key : ∀ u v : ℝ≥0, EReal.exp (((u : ℝ≥0∞)) : EReal) * (ENNReal.expNeg (v : ℝ≥0∞) : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp ((u : ℝ) - v)) := fun u v => by
    rw [ENNReal.expNeg_coe, EReal.coe_nnreal_eq_coe_real, EReal.exp_coe]
    change ENNReal.ofReal _ * ENNReal.ofReal _ = _
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_eq_add_neg]
  rw [key, key]
  exact le_of_eq (by congr 2; linarith)

/-- **Products over the atoms are super-multiplicative** for a factor `0 < g < ∞`:
`∏ f · ∏ g ≤ ∏ f g`, with equality where the products are finite and positive. -/
theorem atomProduct_mul_le (ρ : Measure X) {f g : X → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hg0 : ∀ x, g x ≠ 0) (hgt : ∀ x, g x ≠ ∞) :
    atomProduct ρ f * atomProduct ρ g ≤ atomProduct ρ (f * g) := by
  have hpf : Measurable fun x => logPlusENN (f x) := measurable_logPlusENN.comp hf
  have hpg : Measurable fun x => logPlusENN (g x) := measurable_logPlusENN.comp hg
  have hmf : Measurable fun x => logMinusENN (f x) := measurable_logMinusENN.comp hf
  have hpfg : Measurable fun x => logPlusENN (f x * g x) :=
    measurable_logPlusENN.comp (hf.mul hg)
  rw [atomProduct_eq_logPlusENN, atomProduct_eq_logPlusENN, atomProduct_eq_logPlusENN]
  calc _ = EReal.exp ((∫⁻ x, (logPlusENN (f x) + logPlusENN (g x)) ∂ρ : ℝ≥0∞) : EReal) *
        (ENNReal.expNeg (∫⁻ x, (logMinusENN (f x) + logMinusENN (g x)) ∂ρ) : ℝ≥0∞) := by
        rw [lintegral_add_left hpf, lintegral_add_left hmf, EReal.coe_ennreal_add, EReal.exp_add,
          ENNReal.expNeg_add, ENNReal.coe_mul]
        ring
    _ ≤ _ := by
        refine exp_mul_expNeg_le_of_add_eq
          (lintegral_mono fun x => (logPlusENN_mul_add (f x) (hg0 x) (hgt x)).2) ?_
        have hs : Measurable fun x => logPlusENN (f x) + logPlusENN (g x) := hpf.add hpg
        simp only [Pi.mul_apply]
        rw [← lintegral_add_left hs, ← lintegral_add_left hpfg]
        refine lintegral_congr fun x => ?_
        exact ((logPlusENN_mul_add (f x) (hg0 x) (hgt x)).1).symm

/-- A factor equal to `1` outside `S` has the same product over `ρ` and over `ρ|_S`. -/
theorem atomProduct_restrict_of_eq_one (ρ : Measure X) {f : X → ℝ≥0∞} {S : Set X}
    (hf : ∀ x ∉ S, f x = 1) : atomProduct (ρ.restrict S) f = atomProduct ρ f := by
  have h1 : Function.support (fun x => logPlusENN (f x)) ⊆ S := fun x hx => by
    by_contra hxS
    exact hx (by simp [logPlusENN, hf x hxS])
  have h2 : Function.support (fun x => logMinusENN (f x)) ⊆ S := fun x hx => by
    by_contra hxS
    exact hx (by simp [logMinusENN, hf x hxS])
  rw [atomProduct_eq_logPlusENN, atomProduct_eq_logPlusENN, setLIntegral_eq_of_support_subset h1,
    setLIntegral_eq_of_support_subset h2]

/-- `1 + a ≤ exp a` in `[0, ∞]`. -/
private theorem one_add_le_exp_coe_ennreal (a : ℝ≥0∞) : 1 + a ≤ EReal.exp (a : EReal) := by
  rcases eq_or_ne a ∞ with rfl | ha
  · simp [EReal.coe_ennreal_top, EReal.exp_top]
  lift a to ℝ≥0 using ha
  rw [EReal.coe_nnreal_eq_coe_real, EReal.exp_coe, ← ENNReal.ofReal_coe_nnreal]
  calc 1 + ENNReal.ofReal (a : ℝ) = ENNReal.ofReal (1 + (a : ℝ)) := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_add zero_le_one a.val_nonneg).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (a : ℝ)])

/-- `1 - e^{-a} ≤ a` in `[0, ∞]`. -/
private theorem one_sub_expNeg_le (a : ℝ≥0∞) : 1 - (ENNReal.expNeg a : ℝ≥0∞) ≤ a := by
  rcases eq_or_ne a ∞ with rfl | ha
  · exact le_top
  lift a to ℝ≥0 using ha
  rw [ENNReal.expNeg_coe, tsub_le_iff_right]
  change (1 : ℝ≥0∞) ≤ a + ENNReal.ofReal (Real.exp (-a))
  rw [← ENNReal.ofReal_coe_nnreal]
  calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (a + Real.exp (-a)) :=
        ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(a : ℝ))])
    _ = _ := ENNReal.ofReal_add a.val_nonneg (Real.exp_pos _).le

/-- `e^{-a} exp a ≤ 1` in `[0, ∞]`, an equality at finite `a`. -/
private theorem expNeg_mul_exp_le_one (a : ℝ≥0∞) :
    (ENNReal.expNeg a : ℝ≥0∞) * EReal.exp (a : EReal) ≤ 1 := by
  rcases eq_or_ne a ∞ with rfl | ha
  · simp
  lift a to ℝ≥0 using ha
  rw [ENNReal.expNeg_coe, EReal.coe_nnreal_eq_coe_real, EReal.exp_coe]
  change ENNReal.ofReal _ * ENNReal.ofReal _ ≤ 1
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    ENNReal.ofReal_one]

/-- `log⁺(1 + r h) ≥ s h` for `0 ≤ h ≤ 1` when `s (1 + r) = r`. -/
private theorem le_logPlusENN_one_add {s r : ℝ≥0} (hsr : s * (1 + r) = r) {h : ℝ≥0∞}
    (hh : h ≤ 1) : (s : ℝ≥0∞) * h ≤ logPlusENN (1 + r * h) := by
  lift h to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top hh
  have hh1 : (h : ℝ) ≤ 1 := by exact_mod_cast hh
  have hsr' : (s : ℝ) * (1 + r) = r := by exact_mod_cast hsr
  have e : (1 : ℝ≥0∞) + r * h = ((1 + r * h : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
  rw [e, (logPlusENN_eq_ofReal (by simp) ENNReal.coe_ne_top).1, ENNReal.coe_toReal,
    ← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (le_max_of_le_left ?_)
  push_cast
  have hpos : (0 : ℝ) < 1 + r * h := by positivity
  have h1 : (s : ℝ) * r * h * h ≤ s * r * h := by
    have := mul_le_mul_of_nonneg_left hh1 (mul_nonneg (mul_nonneg s.val_nonneg r.val_nonneg)
        h.val_nonneg)
    rwa [mul_one] at this
  have key : (s : ℝ) * h * (1 + r * h) ≤ r * h := by nlinarith [h1, hsr']
  have e2 : (r : ℝ) * h / (1 + r * h) = 1 - (1 + (r : ℝ) * h)⁻¹ := by
    field_simp
    ring
  calc (s : ℝ) * h ≤ r * h / (1 + r * h) := (le_div_iff₀ hpos).2 key
    _ = 1 - (1 + (r : ℝ) * h)⁻¹ := e2
    _ ≤ Real.log (1 + r * h) := Real.one_sub_inv_le_log_of_pos hpos

/-- `s < 1` when `s (1 + r) = r`. -/
private theorem lt_one_of_mul_one_add_eq {s r : ℝ≥0} (hsr : s * (1 + r) = r) : s < 1 := by
  by_contra hs
  have : (1 : ℝ≥0) * (1 + r) ≤ s * (1 + r) := mul_le_mul_of_nonneg_right (not_lt.1 hs) zero_le
  rw [hsr, one_mul] at this
  exact absurd this (not_le.2 (lt_one_add r))

/-- `log⁻(1 - s h) ≤ r h` for `0 ≤ h ≤ 1` when `s (1 + r) = r`. -/
private theorem logMinusENN_one_sub_le {s r : ℝ≥0} (hsr : s * (1 + r) = r) {h : ℝ≥0∞}
    (hh : h ≤ 1) : logMinusENN (1 - s * h) ≤ (r : ℝ≥0∞) * h := by
  lift h to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top hh
  have hh1 : (h : ℝ) ≤ 1 := by exact_mod_cast hh
  have hh1' : h ≤ 1 := by exact_mod_cast hh
  have hsr' : (s : ℝ) * (1 + r) = r := by exact_mod_cast hsr
  have hs1 := lt_one_of_mul_one_add_eq hsr
  have hsh : s * h < 1 := (mul_le_of_le_one_right zero_le hh1').trans_lt hs1
  have hsh' : (s : ℝ) * h < 1 := by exact_mod_cast hsh
  have e : (1 : ℝ≥0∞) - s * h = ((1 - s * h : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_sub, ENNReal.coe_mul, ENNReal.coe_one]
  have hne : (1 - s * h : ℝ≥0) ≠ 0 := (tsub_pos_of_lt hsh).ne'
  rw [e, (logPlusENN_eq_ofReal (ENNReal.coe_ne_zero.2 hne) ENNReal.coe_ne_top).2,
    ENNReal.coe_toReal, NNReal.coe_sub hsh.le, ← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (max_le ?_ (by push_cast; positivity))
  push_cast
  have hpos : (0 : ℝ) < 1 - s * h := by linarith
  have h1 : (r : ℝ) * s * h * h ≤ r * s * h := by
    have := mul_le_mul_of_nonneg_left hh1 (mul_nonneg (mul_nonneg r.val_nonneg s.val_nonneg)
        h.val_nonneg)
    rwa [mul_one] at this
  have key : (s : ℝ) * h ≤ r * h * (1 - s * h) := by nlinarith [h1, hsr']
  have e2 : (1 - (s : ℝ) * h)⁻¹ - 1 = s * h / (1 - s * h) := by
    field_simp
    ring
  have hl := Real.one_sub_inv_le_log_of_pos hpos
  calc -Real.log (1 - s * h) ≤ (1 - (s : ℝ) * h)⁻¹ - 1 := by linarith
    _ = s * h / (1 - s * h) := e2
    _ ≤ r * h := (div_le_iff₀ hpos).2 key

/-- **A lower bound for `∏ (1 + r H)`**: `1 + s ∫ H dρ ≤ ∏ (1 + r H)` for `0 ≤ H ≤ 1` and
`s (1 + r) = r`, on every measure `ρ`. -/
theorem one_add_mul_lintegral_le_atomProduct (ρ : Measure X) {s r : ℝ≥0} (hsr : s * (1 + r) = r)
    {H : X → ℝ≥0∞} (hH : Measurable H) (hH1 : ∀ x, H x ≤ 1) :
    1 + s * ∫⁻ x, H x ∂ρ ≤ atomProduct ρ fun x => 1 + r * H x := by
  have hm0 : ∀ x, logMinusENN (1 + r * H x) = 0 := fun x => by
    simp [logMinusENN]
  rw [atomProduct_eq_logPlusENN]
  simp only [hm0, lintegral_zero, ENNReal.expNeg_zero, ENNReal.coe_one, mul_one]
  calc 1 + s * ∫⁻ x, H x ∂ρ = 1 + ∫⁻ x, s * H x ∂ρ := by rw [lintegral_const_mul _ hH]
    _ ≤ 1 + ∫⁻ x, logPlusENN (1 + r * H x) ∂ρ := by
        gcongr with x
        exact le_logPlusENN_one_add hsr (hH1 x)
    _ ≤ _ := one_add_le_exp_coe_ennreal _

/-- **A lower bound for `∏ (1 - s H)`**: `e^{-r ∫ H dρ} ≤ ∏ (1 - s H)` for `0 ≤ H ≤ 1` and
`s (1 + r) = r`, on every measure `ρ`. -/
theorem expNeg_mul_lintegral_le_atomProduct (ρ : Measure X) {s r : ℝ≥0} (hsr : s * (1 + r) = r)
    {H : X → ℝ≥0∞} (hH : Measurable H) (hH1 : ∀ x, H x ≤ 1) :
    (ENNReal.expNeg (r * ∫⁻ x, H x ∂ρ) : ℝ≥0∞) ≤ atomProduct ρ fun x => 1 - s * H x := by
  have hp0 : ∀ x, logPlusENN (1 - s * H x) = 0 := fun x => by
    simp [logPlusENN]
  rw [atomProduct_eq_logPlusENN]
  simp only [hp0, lintegral_zero, EReal.coe_ennreal_zero, EReal.exp_zero, one_mul]
  refine ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg ?_)
  rw [← lintegral_const_mul _ hH]
  exact lintegral_mono fun x => logMinusENN_one_sub_le hsr (hH1 x)

end AtomProduct

/-! ### Girsanov's theorem from an `L¹` limit of box densities -/

section Girsanov

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {ξ : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
  {ψ₀ φ : (ℝ≥0 × Ω) × E → ℝ≥0∞} {T : ℝ≥0}

/-- **Fatou's lemma against an `L¹` limit**: if `∫ (L - Lₙ) → 0` and, for large `n`,
`Lₙ M ≤ L'ₙ` with `E L'ₙ ≤ 1`, then `E[L M] ≤ 1`. No integrability of `M` is needed. -/
private theorem lintegral_mul_le_one_of_tendsto {L M : Ω → ℝ≥0∞} {Ln Ln' : ℕ → Ω → ℝ≥0∞}
    (hLm : AEMeasurable L P) (hM : AEMeasurable M P) (hLn : ∀ n, AEMeasurable (Ln n) P)
    (hlim : Tendsto (fun n => ∫⁻ ω, (L ω - Ln n ω) ∂P) atTop (𝓝 0))
    (hle : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, Ln n ω * M ω ≤ Ln' n ω)
    (hone : ∀ n, ∫⁻ ω, Ln' n ω ∂P ≤ 1) : ∫⁻ ω, L ω * M ω ∂P ≤ 1 := by
  have hc : ∀ c : ℕ, ∫⁻ ω, L ω * min (M ω) c ∂P ≤ 1 := by
    intro c
    have hbound : ∀ n, (∀ᵐ ω ∂P, Ln n ω * M ω ≤ Ln' n ω) →
        ∫⁻ ω, L ω * min (M ω) c ∂P ≤ 1 + (∫⁻ ω, (L ω - Ln n ω) ∂P) * c := by
      intro n hn
      calc ∫⁻ ω, L ω * min (M ω) c ∂P ≤
          ∫⁻ ω, (Ln n ω * min (M ω) c + (L ω - Ln n ω) * c) ∂P := by
            refine lintegral_mono fun ω => ?_
            calc L ω * min (M ω) c ≤ (Ln n ω + (L ω - Ln n ω)) * min (M ω) c := by
                  gcongr
                  exact le_add_tsub
              _ = Ln n ω * min (M ω) c + (L ω - Ln n ω) * min (M ω) c := add_mul _ _ _
              _ ≤ _ := by
                  gcongr
                  exact min_le_right _ _
        _ = ∫⁻ ω, Ln n ω * min (M ω) c ∂P + (∫⁻ ω, (L ω - Ln n ω) ∂P) * c := by
            have hm : AEMeasurable (fun ω => Ln n ω * min (M ω) c) P :=
              (hLn n).mul (hM.min aemeasurable_const)
            rw [lintegral_add_left' hm,
              lintegral_mul_const' _ _ (ENNReal.natCast_ne_top c)]
        _ ≤ 1 + (∫⁻ ω, (L ω - Ln n ω) ∂P) * c := by
            gcongr
            calc ∫⁻ ω, Ln n ω * min (M ω) c ∂P ≤ ∫⁻ ω, Ln' n ω ∂P :=
                  lintegral_mono_ae (hn.mono fun ω hω =>
                    (mul_le_mul_right (min_le_left _ _) _).trans hω)
              _ ≤ 1 := hone n
    have ht : Tendsto (fun n => 1 + (∫⁻ ω, (L ω - Ln n ω) ∂P) * c) atTop (𝓝 1) := by
      have := (ENNReal.Tendsto.mul_const hlim (Or.inr (ENNReal.natCast_ne_top c))).const_add 1
      simpa using this
    exact ge_of_tendsto ht (hle.mono fun n hn => hbound n hn)
  have hsup : ∀ ω, L ω * M ω = ⨆ c : ℕ, L ω * min (M ω) c := fun ω => by
    rw [← ENNReal.mul_iSup]
    congr 1
    change M ω = ⨆ c : ℕ, M ω ⊓ (c : ℝ≥0∞)
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  simp only [hsup]
  have hm : ∀ c : ℕ, AEMeasurable (fun ω => L ω * min (M ω) c) P := fun c =>
    hLm.mul (hM.min aemeasurable_const)
  rw [lintegral_iSup' hm
    (ae_of_all _ fun ω i j hij => mul_le_mul_right (min_le_min_left _ (by exact_mod_cast hij)) _)]
  exact iSup_le hc

/-- **The algebra of the two directions**: if `E[L (e + s F e)] ≤ 1` for `e = e^{-r G}`,
`E L = 1` and `s (1 + r) = r`, `s > 0`, then `E[L F e] ≤ (1 + r) E[L G]`. -/
private theorem lintegral_mul_mul_expNeg_le {L F G : Ω → ℝ≥0∞} (hL : AEMeasurable L P)
    (hL1 : ∫⁻ ω, L ω ∂P = 1) (hG : AEMeasurable G P) {s r : ℝ≥0}
    (hs : s ≠ 0) (hsr : s * (1 + r) = r)
    (h : ∫⁻ ω, L ω * ((ENNReal.expNeg (r * G ω) : ℝ≥0∞) +
      s * F ω * ENNReal.expNeg (r * G ω)) ∂P ≤ 1) :
    ∫⁻ ω, L ω * F ω * ENNReal.expNeg (r * G ω) ∂P ≤ (1 + r) * ∫⁻ ω, L ω * G ω ∂P := by
  set e : Ω → ℝ≥0∞ := fun ω => ENNReal.expNeg (r * G ω) with he
  have hem : AEMeasurable e P :=
    (measurable_coe_nnreal_ennreal.comp ENNReal.measurable_expNeg).comp_aemeasurable
      (hG.const_mul _)
  have hle1 : ∀ ω, e ω ≤ 1 := fun ω => ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)
  have hLe : AEMeasurable (fun ω => L ω * e ω) P := hL.mul hem
  have h1 : ∫⁻ ω, L ω * e ω ∂P + s * ∫⁻ ω, L ω * F ω * e ω ∂P ≤ 1 := by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top,
      ← lintegral_add_left' hLe]
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h
    ring
  have h2 : ∫⁻ ω, L ω * e ω ∂P + ∫⁻ ω, L ω * (1 - e ω) ∂P = 1 := by
    rw [← lintegral_add_left' hLe]
    refine (lintegral_congr fun ω => ?_).trans hL1
    rw [← mul_add, add_tsub_cancel_of_le (hle1 ω), mul_one]
  have h3 : ∫⁻ ω, L ω * (1 - e ω) ∂P ≤ r * ∫⁻ ω, L ω * G ω ∂P := by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun ω => ?_
    calc L ω * (1 - e ω) ≤ L ω * (r * G ω) := by
          gcongr
          exact one_sub_expNeg_le _
      _ = r * (L ω * G ω) := by ring
  have hfin : ∫⁻ ω, L ω * e ω ∂P ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [hL1]; exact ENNReal.one_ne_top)
      (lintegral_mono fun ω => mul_le_of_le_one_right zero_le (hle1 ω))
  have h4 : (s : ℝ≥0∞) * ∫⁻ ω, L ω * F ω * e ω ∂P ≤ s * ((1 + r) * ∫⁻ ω, L ω * G ω ∂P) := by
    rw [← mul_assoc, ← ENNReal.coe_one, ← ENNReal.coe_add, ← ENNReal.coe_mul, hsr]
    refine ENNReal.le_of_add_le_add_left hfin (h1.trans ?_)
    rw [← h2]
    gcongr
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.2 hs) ENNReal.coe_ne_top).1 h4

/-- **The limit `r → 0`**: if `E[L F e^{-r_k G}] ≤ (1 + r_k) E[L G]` along `r_k ↓ 0`, then
`E[L F] ≤ E[L G]`. -/
private theorem lintegral_mul_le_of_forall_expNeg {L F G : Ω → ℝ≥0∞} (hL : AEMeasurable L P)
    (hF : AEMeasurable F P) (hG : AEMeasurable G P) {r : ℕ → ℝ≥0} (hr : Antitone r)
    (hr0 : Tendsto r atTop (𝓝 0))
    (h : ∀ k, ∫⁻ ω, L ω * F ω * ENNReal.expNeg (r k * G ω) ∂P ≤
      (1 + r k) * ∫⁻ ω, L ω * G ω ∂P) :
    ∫⁻ ω, L ω * F ω ∂P ≤ ∫⁻ ω, L ω * G ω ∂P := by
  rcases eq_or_ne (∫⁻ ω, L ω * G ω ∂P) ∞ with hY | hY
  · rw [hY]
    exact le_top
  have hfin : ∀ᵐ ω ∂P, L ω * G ω < ∞ := ae_lt_top' (hL.mul hG) hY
  have hr0' : Tendsto (fun k => ((r k : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
    rw [← ENNReal.coe_zero]
    exact ENNReal.tendsto_coe.2 hr0
  have hlim : Tendsto (fun k => ∫⁻ ω, L ω * F ω * ENNReal.expNeg (r k * G ω) ∂P) atTop
      (𝓝 (∫⁻ ω, L ω * F ω ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun k => (hL.mul hF).mul
      ((measurable_coe_nnreal_ennreal.comp ENNReal.measurable_expNeg).comp_aemeasurable
        (hG.const_mul _))) (ae_of_all _ fun ω i j hij => ?_) ?_
    · dsimp only
      gcongr
      exact ENNReal.antitone_expNeg (mul_le_mul_left (ENNReal.coe_le_coe.2 (hr hij)) _)
    · filter_upwards [hfin] with ω hω
      rcases eq_or_ne (L ω) 0 with h0 | h0
      · simp [h0]
      have hGt : G ω ≠ ∞ := by
        intro hGt
        rw [hGt, ENNReal.mul_top h0] at hω
        exact lt_irrefl _ hω
      have he : Tendsto (fun k => (ENNReal.expNeg (r k * G ω) : ℝ≥0∞)) atTop (𝓝 1) := by
        have h1 := ENNReal.Tendsto.mul_const hr0' (Or.inr hGt)
        rw [zero_mul] at h1
        have h2 := ((ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).tendsto 0).comp h1
        simpa only [Function.comp_def, ENNReal.expNeg_zero, ENNReal.coe_one] using h2
      have := ENNReal.Tendsto.const_mul he (Or.inl one_ne_zero) (a := L ω * F ω)
      simpa only [mul_one] using this
  have hlim' : Tendsto (fun k => (1 + (r k : ℝ≥0∞)) * ∫⁻ ω, L ω * G ω ∂P) atTop
      (𝓝 (∫⁻ ω, L ω * G ω ∂P)) := by
    have := ENNReal.Tendsto.mul_const (hr0'.const_add 1) (Or.inr hY)
    simpa only [add_zero, one_mul] using this
  exact le_of_tendsto_of_tendsto' hlim hlim' fun k => by exact_mod_cast h k

/-- **The density of a perturbed factor**: for `0 < g < ∞`, equal to `1` outside the box
`[0, T] × B`, and `c` with `e^{-∫_{box} φ dλ} c ≤ e^{-∫_{box} φ g dλ}`, the density of `φ`
times `∏ g · c` is at most the density of `φ g`, path by path. -/
private theorem girsanovBoxDensity_mul_atomProduct_le {B : Set E} (hφ : Measurable φ)
    {g : (ℝ≥0 × Ω) × E → ℝ≥0∞} (hg : Measurable g) (hg0 : ∀ y, g y ≠ 0) (hgt : ∀ y, g y ≠ ∞)
    (hg1 : ∀ y : (ℝ≥0 × Ω) × E, ¬(y.1.1 ≤ T ∧ y.2 ∈ B) → g y = 1) {ω : Ω} {c : ℝ≥0∞}
    (hc : (ENNReal.expNeg (∫⁻ x in Iic T ×ˢ B, φ ((x.1, ω), x.2) ∂(nnvolume.prod ν)) : ℝ≥0∞) *
      c ≤ ENNReal.expNeg (∫⁻ x in Iic T ×ˢ B, φ ((x.1, ω), x.2) * g ((x.1, ω), x.2)
        ∂(nnvolume.prod ν))) :
    girsanovBoxDensity ξ ν φ T B ω * (atomProduct (ξ ω) (fun x => g ((x.1, ω), x.2)) * c) ≤
      girsanovBoxDensity ξ ν (φ * g) T B ω := by
  have hφω : Measurable fun x : ℝ≥0 × E => φ ((x.1, ω), x.2) := hφ.comp (by fun_prop)
  have hgω : Measurable fun x : ℝ≥0 × E => g ((x.1, ω), x.2) := hg.comp (by fun_prop)
  have hres : atomProduct ((ξ ω).restrict (Iic T ×ˢ B)) (fun x => g ((x.1, ω), x.2)) =
      atomProduct (ξ ω) (fun x => g ((x.1, ω), x.2)) :=
    atomProduct_restrict_of_eq_one _ fun x hx => hg1 _ hx
  have hmul := atomProduct_mul_le ((ξ ω).restrict (Iic T ×ˢ B)) hφω hgω (fun x => hg0 _)
    (fun x => hgt _)
  rw [Pi.mul_def] at hmul
  rw [← hres]
  simp only [girsanovBoxDensity, Pi.mul_apply]
  calc _ = (atomProduct ((ξ ω).restrict (Iic T ×ˢ B)) (fun x => φ ((x.1, ω), x.2)) *
        atomProduct ((ξ ω).restrict (Iic T ×ˢ B)) (fun x => g ((x.1, ω), x.2))) *
        EReal.exp (((nnvolume.prod ν) (Iic T ×ˢ B) : ℝ≥0∞) : EReal) *
        ((ENNReal.expNeg (∫⁻ x in Iic T ×ˢ B, φ ((x.1, ω), x.2) ∂(nnvolume.prod ν)) : ℝ≥0∞) *
          c) := by ring
    _ ≤ _ := by
        rw [mul_assoc]
        gcongr

/-- `1 - s H` is positive and finite for `s < 1` and `H ≤ 1`. -/
private theorem one_sub_coe_mul_ne_zero {s : ℝ≥0} (hs : s < 1) {h : ℝ≥0∞} (hh : h ≤ 1) :
    1 - (s : ℝ≥0∞) * h ≠ 0 := by
  rw [Ne, tsub_eq_zero_iff_le, not_le]
  calc (s : ℝ≥0∞) * h ≤ s * 1 := by gcongr
    _ < 1 := by rw [mul_one]; exact_mod_cast hs

/-- **The core of Girsanov's theorem**: for a predictable `0 ≤ H ≤ 1` vanishing outside the box
`[0, T] × Bₘ`, `E[L ∫ H dξ] = E[L ∫ H φ dλ]` for every `L` with `E L = 1` and
`∫ (L - Lₙ) dP → 0`, `Lₙ` the box densities of `φ`. -/
private theorem lintegral_mul_lintegral_eq_of_le_one [IsProbabilityMeasure P] [SigmaFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀) (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1)
    (hξ : IsAdaptedRandomMeasure P ℱ ξ) (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued)
    (hs : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1)
    (hφ : Measurable[ℱ.predictable.prod inferInstance] φ)
    {B : ℕ → Set E} (hBm : ∀ n, MeasurableSet (B n)) (hBf : ∀ n, ν (B n) ≠ ∞)
    (hmono : Monotone B) {L : Ω → ℝ≥0∞} (hLm : AEMeasurable L P) (hL1 : ∫⁻ ω, L ω ∂P = 1)
    (hlim : Tendsto (fun n => ∫⁻ ω, (L ω - girsanovBoxDensity ξ ν φ T (B n) ω) ∂P) atTop (𝓝 0))
    {H : (ℝ≥0 × Ω) × E → ℝ≥0∞} (hH : Measurable[ℱ.predictable.prod inferInstance] H)
    (hH1 : ∀ y, H y ≤ 1) {m : ℕ} (hHm : ∀ y : (ℝ≥0 × Ω) × E, ¬(y.1.1 ≤ T ∧ y.2 ∈ B m) → H y = 0) :
    ∫⁻ ω, L ω * ∫⁻ x, H ((x.1, ω), x.2) ∂ξ ω ∂P =
      ∫⁻ ω, L ω * ∫⁻ x, H ((x.1, ω), x.2) * φ ((x.1, ω), x.2) ∂(nnvolume.prod ν) ∂P := by
  have hle := predictable_prod_le (E := E) ℱ
  have hφm : Measurable φ := hφ.mono hle le_rfl
  have hHm' : Measurable H := hH.mono hle le_rfl
  set lam := nnvolume.prod ν with hlam
  set N : Ω → ℝ≥0∞ := fun ω => ∫⁻ x, H ((x.1, ω), x.2) ∂ξ ω with hNdef
  set Λ : Ω → ℝ≥0∞ := fun ω => ∫⁻ x, H ((x.1, ω), x.2) * φ ((x.1, ω), x.2) ∂lam with hΛdef
  have hN : AEMeasurable N P :=
    hξ.aemeasurable_lintegral (f := fun p : Ω × (ℝ≥0 × E) => H ((p.2.1, p.1), p.2.2))
      (hHm'.comp (by fun_prop))
  have hΛ : AEMeasurable Λ P := by
    have : Measurable fun p : Ω × (ℝ≥0 × E) => H ((p.2.1, p.1), p.2.2) * φ ((p.2.1, p.1), p.2.2) :=
      (hHm'.mul hφm).comp (by fun_prop)
    exact this.lintegral_prod_right'.aemeasurable
  have hLn : ∀ n, AEMeasurable (girsanovBoxDensity ξ ν φ T (B n)) P := fun n =>
    hξ.aemeasurable_girsanovBoxDensity hφm (hBm n)
  -- the products over the atoms are random variables
  have hA : ∀ {g : (ℝ≥0 × Ω) × E → ℝ≥0∞}, Measurable g →
      AEMeasurable (fun ω => atomProduct (ξ ω) fun x => g ((x.1, ω), x.2)) P := by
    intro g hg
    have h₁ := hξ.aemeasurable_lintegral
      (f := fun p : Ω × (ℝ≥0 × E) => logPlusENN (g ((p.2.1, p.1), p.2.2)))
      (measurable_logPlusENN.comp (hg.comp (by fun_prop)))
    have h₂ := hξ.aemeasurable_lintegral
      (f := fun p : Ω × (ℝ≥0 × E) => logMinusENN (g ((p.2.1, p.1), p.2.2)))
      (measurable_logMinusENN.comp (hg.comp (by fun_prop)))
    exact ((EReal.measurable_exp.comp measurable_coe_ennreal_ereal).comp_aemeasurable h₁).mul
      ((measurable_coe_nnreal_ennreal.comp ENNReal.measurable_expNeg).comp_aemeasurable h₂)
  -- the integral of `H φ` over a box containing `[0, T] × Bₘ`
  have hbox : ∀ n, m ≤ n → ∀ ω,
      ∫⁻ x in Iic T ×ˢ B n, φ ((x.1, ω), x.2) * H ((x.1, ω), x.2) ∂lam = Λ ω := by
    intro n hn ω
    rw [setLIntegral_eq_of_support_subset]
    · exact lintegral_congr fun x => mul_comm _ _
    · intro x hx
      by_contra hxb
      refine hx ?_
      dsimp only
      rw [hHm ((x.1, ω), x.2) fun hy => hxb ⟨hy.1, hmono hn hy.2⟩, mul_zero]
  -- `E[L M] ≤ 1` for a perturbation `g` of the factor
  have hM : ∀ {g : (ℝ≥0 × Ω) × E → ℝ≥0∞}, Measurable[ℱ.predictable.prod inferInstance] g →
      (∀ y, g y ≠ 0) → (∀ y, g y ≠ ∞) → (∀ y, H y = 0 → g y = 1) → ∀ {c : Ω → ℝ≥0∞},
      AEMeasurable c P → (∀ n, m ≤ n → ∀ ω,
        (ENNReal.expNeg (∫⁻ x in Iic T ×ˢ B n, φ ((x.1, ω), x.2) ∂lam) : ℝ≥0∞) * c ω ≤
          ENNReal.expNeg (∫⁻ x in Iic T ×ˢ B n, φ ((x.1, ω), x.2) * g ((x.1, ω), x.2) ∂lam)) →
      ∫⁻ ω, L ω * (atomProduct (ξ ω) (fun x => g ((x.1, ω), x.2)) * c ω) ∂P ≤ 1 := by
    intro g hg hg0 hgt hg1 c hcm hc
    have hgm : Measurable g := hg.mono hle le_rfl
    refine lintegral_mul_le_one_of_tendsto hLm ((hA hgm).mul hcm) hLn hlim
      (Ln' := fun n => girsanovBoxDensity ξ ν (φ * g) T (B n)) ?_ fun n =>
        h.lintegral_girsanovBoxDensity_le hψ₀ hξ hint hs (hBm n) (hBf n) (hφ.mul hg)
    filter_upwards [eventually_ge_atTop m] with n hn
    refine ae_of_all _ fun ω => girsanovBoxDensity_mul_atomProduct_le hφm hgm hg0 hgt
      (fun y hy => hg1 y (hHm y fun hy' => hy ⟨hy'.1, hmono hn hy'.2⟩)) (hc n hn ω)
  -- the two directions, for `r = 1 / (k + 1)` and `s = 1 / (k + 2)`
  set r : ℕ → ℝ≥0 := fun k => ((k : ℝ≥0) + 1)⁻¹ with hrdef
  set s : ℕ → ℝ≥0 := fun k => ((k : ℝ≥0) + 2)⁻¹ with hsdef
  have hsr : ∀ k, s k * (1 + r k) = r k := fun k => by
    apply NNReal.eq
    simp only [hsdef, hrdef, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_inv, NNReal.coe_natCast,
      NNReal.coe_one, NNReal.coe_ofNat]
    field_simp
    ring
  have hs0 : ∀ k, s k ≠ 0 := fun k => inv_ne_zero (by positivity)
  have hr : Antitone r := fun i j hij => by
    simp only [hrdef]
    exact inv_anti₀ (by positivity) (by gcongr)
  have hr0 : Tendsto r atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [hrdef, one_div, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one, NNReal.coe_zero] using this
  have hφH : ∀ ω, Measurable fun x : ℝ≥0 × E => φ ((x.1, ω), x.2) * H ((x.1, ω), x.2) :=
    fun ω => (hφm.mul hHm').comp (by fun_prop)
  have hφω : ∀ ω, Measurable fun x : ℝ≥0 × E => φ ((x.1, ω), x.2) := fun ω =>
    hφm.comp (by fun_prop)
  have hexpNeg : ∀ {G : Ω → ℝ≥0∞}, AEMeasurable G P → ∀ k,
      AEMeasurable (fun ω => (ENNReal.expNeg (r k * G ω) : ℝ≥0∞)) P := fun hG k =>
    (measurable_coe_nnreal_ennreal.comp ENNReal.measurable_expNeg).comp_aemeasurable
      (hG.const_mul _)
  have hint1 : ∀ k, ∫⁻ ω, L ω * ((ENNReal.expNeg (r k * Λ ω) : ℝ≥0∞) +
      s k * N ω * ENNReal.expNeg (r k * Λ ω)) ∂P ≤ 1 := by
    intro k
    set g : (ℝ≥0 × Ω) × E → ℝ≥0∞ := fun y => 1 + r k * H y with hgdef
    have hg : Measurable[ℱ.predictable.prod inferInstance] g :=
      measurable_const.add (measurable_const.mul hH)
    refine le_trans (lintegral_mono fun ω => ?_) (hM hg (fun y => by simp [hgdef])
      (fun y => ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (hH1 y))⟩) (fun y hy => by simp [hgdef, hy])
      (hexpNeg hΛ k) fun n hn ω => le_of_eq ?_)
    · gcongr
      calc (ENNReal.expNeg (r k * Λ ω) : ℝ≥0∞) + s k * N ω * ENNReal.expNeg (r k * Λ ω) =
          (1 + s k * N ω) * ENNReal.expNeg (r k * Λ ω) := by ring
        _ ≤ _ := by
            gcongr
            exact one_add_mul_lintegral_le_atomProduct (ξ ω) (hsr k)
              (hHm'.comp (by fun_prop)) fun x => hH1 _
    · have e : ∫⁻ x in Iic T ×ˢ B n, φ ((x.1, ω), x.2) * g ((x.1, ω), x.2) ∂lam =
          ∫⁻ x in Iic T ×ˢ B n, φ ((x.1, ω), x.2) ∂lam + r k * Λ ω := by
        rw [← hbox n hn ω, ← lintegral_const_mul _ (hφH ω), ← lintegral_add_left (hφω ω)]
        refine lintegral_congr fun x => ?_
        simp only [hgdef]
        ring
      rw [e, ENNReal.expNeg_add, ENNReal.coe_mul]
  have hint2 : ∀ k, ∫⁻ ω, L ω * ((ENNReal.expNeg (r k * N ω) : ℝ≥0∞) +
      s k * Λ ω * ENNReal.expNeg (r k * N ω)) ∂P ≤ 1 := by
    intro k
    have hs1 : s k < 1 := lt_one_of_mul_one_add_eq (hsr k)
    set g : (ℝ≥0 × Ω) × E → ℝ≥0∞ := fun y => 1 - s k * H y with hgdef
    have hg : Measurable[ℱ.predictable.prod inferInstance] g :=
      measurable_const.sub (measurable_const.mul hH)
    have hc : AEMeasurable (fun ω => EReal.exp ((s k * Λ ω : ℝ≥0∞) : EReal)) P :=
      (EReal.measurable_exp.comp measurable_coe_ennreal_ereal).comp_aemeasurable (hΛ.const_mul _)
    refine le_trans (lintegral_mono fun ω => ?_) (hM hg
      (fun y => one_sub_coe_mul_ne_zero hs1 (hH1 y))
      (fun y => ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
      (fun y hy => by simp [hgdef, hy]) hc fun n hn ω => ?_)
    · gcongr
      calc (ENNReal.expNeg (r k * N ω) : ℝ≥0∞) + s k * Λ ω * ENNReal.expNeg (r k * N ω) =
          ENNReal.expNeg (r k * N ω) * (1 + s k * Λ ω) := by ring
        _ ≤ _ := by
            gcongr
            · exact expNeg_mul_lintegral_le_atomProduct (ξ ω) (hsr k)
                (hHm'.comp (by fun_prop)) fun x => hH1 _
            · exact one_add_le_exp_coe_ennreal _
    · have e : ∫⁻ x in Iic T ×ˢ B n, φ ((x.1, ω), x.2) ∂lam =
          ∫⁻ x in Iic T ×ˢ B n, φ ((x.1, ω), x.2) * g ((x.1, ω), x.2) ∂lam + s k * Λ ω := by
        have hφg : Measurable fun x : ℝ≥0 × E => φ ((x.1, ω), x.2) * g ((x.1, ω), x.2) :=
          (hφm.mul (hg.mono hle le_rfl)).comp (by fun_prop)
        rw [← hbox n hn ω, ← lintegral_const_mul _ (hφH ω), ← lintegral_add_left hφg]
        refine lintegral_congr fun x => ?_
        have hle1 : (s k : ℝ≥0∞) * H ((x.1, ω), x.2) ≤ 1 :=
          mul_le_one (by exact_mod_cast hs1.le) (hH1 _)
        simp only [hgdef]
        calc φ ((x.1, ω), x.2) = φ ((x.1, ω), x.2) *
            ((1 - s k * H ((x.1, ω), x.2)) + s k * H ((x.1, ω), x.2)) := by
              rw [tsub_add_cancel_of_le hle1, mul_one]
          _ = _ := by ring
      rw [e, ENNReal.expNeg_add, ENNReal.coe_mul, mul_assoc]
      exact mul_le_of_le_one_right zero_le (expNeg_mul_exp_le_one _)
  exact le_antisymm
    (lintegral_mul_le_of_forall_expNeg hLm hN hΛ hr hr0 fun k =>
      lintegral_mul_mul_expNeg_le hLm hL1 hΛ (hs0 k) (hsr k) (hint1 k))
    (lintegral_mul_le_of_forall_expNeg hLm hΛ hN hr hr0 fun k =>
      lintegral_mul_mul_expNeg_le hLm hL1 hN (hs0 k) (hsr k) (hint2 k))

/-- Integrals over `[0, T] × E` as integrals of `1_{s ≤ T} g`. -/
private theorem setLIntegral_Iic_prod_univ_eq (μ : Measure (ℝ≥0 × E)) (g : ℝ≥0 × E → ℝ≥0∞) :
    ∫⁻ x in Iic T ×ˢ univ, g x ∂μ = ∫⁻ x, (if x.1 ≤ T then g x else 0) ∂μ := by
  rw [← lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x.1 ≤ T
  · simp [hx]
  · simp [hx]

/-- The integrals of a predictable integrand over `[0, T] × E` against `ξ` are random variables. -/
private theorem IsAdaptedRandomMeasure.aemeasurable_setLIntegral_Iic
    (hξ : IsAdaptedRandomMeasure P ℱ ξ) {H : (ℝ≥0 × Ω) × E → ℝ≥0∞} (hH : Measurable H) :
    AEMeasurable (fun ω => ∫⁻ x in Iic T ×ˢ univ, H ((x.1, ω), x.2) ∂ξ ω) P :=
  hξ.aemeasurable_setLIntegral_comp hH MeasurableSet.univ measurable_id

private theorem measurable_setLIntegral_Iic_prod [SFinite ν] {H : (ℝ≥0 × Ω) × E → ℝ≥0∞}
    (hH : Measurable H) :
    Measurable fun ω => ∫⁻ x in Iic T ×ˢ univ, H ((x.1, ω), x.2) ∂(nnvolume.prod ν) :=
  (hH.comp (by fun_prop) : Measurable fun p : Ω × (ℝ≥0 × E) => H ((p.2.1, p.1), p.2.2))
    |>.lintegral_prod_right'

/-- **Girsanov's theorem on the horizon, from an `L¹` limit of box densities** (form (D) under
`L · P`, written under `P`). Let `ξ` have the intensity `1` on `[0, T] × E` (form (D), any
filtration), be adapted, almost surely integer-valued with at most one point at each time, and
`φ ≥ 0` be predictable. If the box densities `Lₙ` of `φ` on `[0, T] × Bₙ`, `Bₙ ↑ E`,
`ν(Bₙ) < ∞`, converge to `L` in `L¹(P)` and `E L = 1`, then
`E[L ∫_{[0, T] × E} H dξ] = E[L ∫_{[0, T] × E} H φ dλ]` for every predictable `H ≥ 0`. -/
theorem HasRandomMeasureIntensity.lintegral_mul_setLIntegral_eq_of_tendsto
    [IsProbabilityMeasure P] [SigmaFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀) (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1)
    (hξ : IsAdaptedRandomMeasure P ℱ ξ) (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued)
    (hs : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1)
    (hφ : Measurable[ℱ.predictable.prod inferInstance] φ)
    {B : ℕ → Set E} (hBm : ∀ n, MeasurableSet (B n)) (hBf : ∀ n, ν (B n) ≠ ∞)
    (hmono : Monotone B) (hU : ⋃ n, B n = univ) {L : Ω → ℝ≥0∞} (hLm : AEMeasurable L P)
    (hL1 : ∫⁻ ω, L ω ∂P = 1)
    (hlim : Tendsto (fun n => ∫⁻ ω, ((girsanovBoxDensity ξ ν φ T (B n) ω - L ω) +
      (L ω - girsanovBoxDensity ξ ν φ T (B n) ω)) ∂P) atTop (𝓝 0))
    {H : (ℝ≥0 × Ω) × E → ℝ≥0∞} (hH : Measurable[ℱ.predictable.prod inferInstance] H) :
    ∫⁻ ω, L ω * ∫⁻ x in Iic T ×ˢ univ, H ((x.1, ω), x.2) ∂ξ ω ∂P =
      ∫⁻ ω, L ω * ∫⁻ x in Iic T ×ˢ univ, H ((x.1, ω), x.2) * φ ((x.1, ω), x.2)
        ∂(nnvolume.prod ν) ∂P := by
  have hle := predictable_prod_le (E := E) ℱ
  have hφm : Measurable φ := hφ.mono hle le_rfl
  have hHm : Measurable H := hH.mono hle le_rfl
  have hlim' : Tendsto (fun n => ∫⁻ ω, (L ω - girsanovBoxDensity ξ ν φ T (B n) ω) ∂P) atTop
      (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
      fun n => lintegral_mono fun ω => le_add_self
  set H' : ℕ → (ℝ≥0 × Ω) × E → ℝ≥0∞ := fun j =>
    {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ T ∧ y.2 ∈ B j}.indicator fun y => min (H y) ((j : ℝ≥0∞) + 1)
    with hH'def
  have hH' : ∀ j, Measurable[ℱ.predictable.prod inferInstance] (H' j) := fun j =>
    (hH.min measurable_const).indicator (measurableSet_predictable_box ℱ T (hBm j))
  have hH'm : ∀ j, Measurable (H' j) := fun j => (hH' j).mono hle le_rfl
  -- the bounded integrands on the boxes
  have hj : ∀ j, ∫⁻ ω, L ω * ∫⁻ x, H' j ((x.1, ω), x.2) ∂ξ ω ∂P =
      ∫⁻ ω, L ω * ∫⁻ x, H' j ((x.1, ω), x.2) * φ ((x.1, ω), x.2) ∂(nnvolume.prod ν) ∂P := by
    intro j
    set c : ℝ≥0∞ := (j : ℝ≥0∞) + 1 with hc
    have hc0 : c ≠ 0 := by positivity
    have hct : c ≠ ∞ := by simp [hc]
    have hci : c⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hc0
    have hci0 : c⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hct
    have key := lintegral_mul_lintegral_eq_of_le_one h hψ₀ hξ hint hs hφ hBm hBf hmono hLm hL1
      hlim' (H := fun y => c⁻¹ * H' j y) (measurable_const.mul (hH' j))
      (fun y => by
        calc c⁻¹ * H' j y ≤ c⁻¹ * c := by
              gcongr
              simp only [hH'def]
              by_cases hy : y.1.1 ≤ T ∧ y.2 ∈ B j
              · rw [indicator_of_mem hy]
                exact min_le_right _ _
              · rw [indicator_of_notMem hy]
                exact zero_le
          _ = 1 := ENNReal.inv_mul_cancel hc0 hct)
      (m := j) fun y hy => by
        simp only [hH'def]
        rw [indicator_of_notMem (show y ∉ {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ T ∧ y.2 ∈ B j} from hy),
          mul_zero]
    have e1 : ∀ ω, ∫⁻ x, c⁻¹ * H' j ((x.1, ω), x.2) ∂ξ ω =
        c⁻¹ * ∫⁻ x, H' j ((x.1, ω), x.2) ∂ξ ω := fun ω => lintegral_const_mul' _ _ hci
    have e2 : ∀ ω, ∫⁻ x, c⁻¹ * H' j ((x.1, ω), x.2) * φ ((x.1, ω), x.2) ∂(nnvolume.prod ν) =
        c⁻¹ * ∫⁻ x, H' j ((x.1, ω), x.2) * φ ((x.1, ω), x.2) ∂(nnvolume.prod ν) := fun ω => by
      simp_rw [mul_assoc]
      exact lintegral_const_mul' _ _ hci
    simp only [e1, e2, mul_left_comm (L _) c⁻¹] at key
    rw [lintegral_const_mul' _ _ hci, lintegral_const_mul' _ _ hci] at key
    exact (ENNReal.mul_right_inj hci0 hci).1 key
  -- monotone limits
  have hmon : ∀ y, Monotone fun j => H' j y := fun y i j hij => by
    simp only [hH'def]
    by_cases hi : y.1.1 ≤ T ∧ y.2 ∈ B i
    · rw [indicator_of_mem hi, indicator_of_mem (⟨hi.1, hmono hij hi.2⟩ : y.1.1 ≤ T ∧ y.2 ∈ B j)]
      exact min_le_min_left _ (by gcongr)
    · rw [indicator_of_notMem hi]
      exact zero_le
  have hconv : ∀ (μ : Measure (ℝ≥0 × E)) (ω : Ω) {f : ℝ≥0 × E → ℝ≥0∞}, Measurable f →
      Tendsto (fun j => ∫⁻ x, H' j ((x.1, ω), x.2) * f x ∂μ) atTop
        (𝓝 (∫⁻ x in Iic T ×ˢ univ, H ((x.1, ω), x.2) * f x ∂μ)) := by
    intro μ ω f hf
    rw [setLIntegral_Iic_prod_univ_eq]
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun j => (((hH'm j).comp (by fun_prop)).mul hf).aemeasurable)
      (ae_of_all _ fun x i j hij => mul_le_mul_left (hmon _ hij) _) (ae_of_all _ fun x => ?_)
    by_cases hx : x.1 ≤ T
    · obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 (hU.symm ▸ mem_univ x.2 : x.2 ∈ ⋃ n, B n)
      have h1 : Tendsto (fun j : ℕ => (j : ℝ≥0∞) + 1) atTop (𝓝 ∞) := by
        have := ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1)
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using this
      have h2 : Tendsto (fun j : ℕ => min (H ((x.1, ω), x.2)) ((j : ℝ≥0∞) + 1)) atTop
          (𝓝 (H ((x.1, ω), x.2))) := by
        have := (tendsto_const_nhds (x := H ((x.1, ω), x.2))).min h1
        rwa [min_top_right] at this
      have heq : ∀ᶠ j : ℕ in atTop, min (H ((x.1, ω), x.2)) ((j : ℝ≥0∞) + 1) * f x =
          H' j ((x.1, ω), x.2) * f x := by
        filter_upwards [eventually_ge_atTop j₀] with j hj
        simp only [hH'def]
        rw [indicator_of_mem (show ((x.1, ω), x.2) ∈
          {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ T ∧ y.2 ∈ B j} from ⟨hx, hmono hj hj₀⟩)]
      simp only [hx, ite_true]
      refine Tendsto.congr' heq ?_
      rcases eq_or_ne (H ((x.1, ω), x.2)) 0 with h0 | h0
      · simp only [h0, zero_le, min_eq_left, zero_mul]
        exact tendsto_const_nhds
      · exact ENNReal.Tendsto.mul_const h2 (Or.inl h0)
    · have h0 : ∀ j, H' j ((x.1, ω), x.2) = 0 := fun j =>
        indicator_of_notMem (fun hy : x.1 ≤ T ∧ x.2 ∈ B j => hx hy.1) _
      simp only [h0, hx, zero_mul, ite_false]
      exact tendsto_const_nhds
  have hLfin : ∀ᵐ ω ∂P, L ω ≠ ∞ :=
    (ae_lt_top' hLm (by rw [hL1]; exact ENNReal.one_ne_top)).mono fun ω hω => hω.ne
  have hNj : ∀ j, AEMeasurable (fun ω => L ω * ∫⁻ x, H' j ((x.1, ω), x.2) ∂ξ ω) P := fun j =>
    hLm.mul (hξ.aemeasurable_lintegral (f := fun p : Ω × (ℝ≥0 × E) => H' j ((p.2.1, p.1), p.2.2))
      ((hH'm j).comp (by fun_prop)))
  have hΛj : ∀ j, AEMeasurable (fun ω => L ω *
      ∫⁻ x, H' j ((x.1, ω), x.2) * φ ((x.1, ω), x.2) ∂(nnvolume.prod ν)) P := fun j =>
    hLm.mul ((((hH'm j).mul hφm).comp (f := fun p : Ω × (ℝ≥0 × E) => ((p.2.1, p.1), p.2.2))
      (by fun_prop)).lintegral_prod_right'.aemeasurable)
  have hT1 := lintegral_tendsto_of_tendsto_of_monotone hNj
    (ae_of_all _ fun ω i j hij => mul_le_mul_right (lintegral_mono fun x => hmon _ hij) _)
    (hLfin.mono fun ω hω => ENNReal.Tendsto.const_mul
      (by simpa only [mul_one] using hconv (ξ ω) ω (f := fun _ => 1) measurable_const) (Or.inr hω))
  have hT2 := lintegral_tendsto_of_tendsto_of_monotone hΛj
    (ae_of_all _ fun ω i j hij =>
      mul_le_mul_right (lintegral_mono fun x => mul_le_mul_left (hmon _ hij) _) _)
    (hLfin.mono fun ω hω => ENNReal.Tendsto.const_mul
      (hconv (nnvolume.prod ν) ω (f := fun x => φ ((x.1, ω), x.2)) (hφm.comp (by fun_prop)))
      (Or.inr hω))
  simp only [hj] at hT1
  exact tendsto_nhds_unique hT1 hT2

/-- **Girsanov's theorem in infinite activity, on the horizon** (form (D) under `Q = L · P`,
`HasRandomMeasureIntensity` restricted to `[0, T] × E`): under the hypotheses of
`HasRandomMeasureIntensity.lintegral_mul_setLIntegral_eq_of_tendsto`, `Q` is a probability and
`ξ|_{[0, T] × E}` has the intensity `1_{s ≤ T} φ` under `Q`, in the same filtration. -/
theorem HasRandomMeasureIntensity.withDensity_restrict_of_tendsto
    [IsProbabilityMeasure P] [SigmaFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀) (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1)
    (hξ : IsAdaptedRandomMeasure P ℱ ξ) (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued)
    (hs : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1)
    (hφ : Measurable[ℱ.predictable.prod inferInstance] φ)
    {B : ℕ → Set E} (hBm : ∀ n, MeasurableSet (B n)) (hBf : ∀ n, ν (B n) ≠ ∞)
    (hmono : Monotone B) (hU : ⋃ n, B n = univ) {L : Ω → ℝ≥0∞} (hLm : AEMeasurable L P)
    (hL1 : ∫⁻ ω, L ω ∂P = 1)
    (hlim : Tendsto (fun n => ∫⁻ ω, ((girsanovBoxDensity ξ ν φ T (B n) ω - L ω) +
      (L ω - girsanovBoxDensity ξ ν φ T (B n) ω)) ∂P) atTop (𝓝 0)) :
    IsProbabilityMeasure (P.withDensity L) ∧
      HasRandomMeasureIntensity (P.withDensity L) ℱ (fun ω => (ξ ω).restrict (Iic T ×ˢ univ)) ν
        ({y : (ℝ≥0 × Ω) × E | y.1.1 ≤ T}.indicator φ) := by
  have hle := predictable_prod_le (E := E) ℱ
  have hφm : Measurable φ := hφ.mono hle le_rfl
  refine ⟨⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hL1]⟩,
    ⟨fun t A hA => ?_, hφ.indicator (measurableSet_predictable_time_le ℱ T), fun H hH => ?_⟩⟩
  · have e : (fun ω => (ξ ω).restrict (Iic T ×ˢ univ) (Iic t ×ˢ A)) =
        fun ω => ξ ω (Iic (min t T) ×ˢ A) := by
      funext ω
      rw [Measure.restrict_apply (measurableSet_Iic.prod hA), prod_inter_prod, Iic_inter_Iic,
        inter_univ]
    rw [e]
    exact (h.measurable_apply _ A hA).mono (ℱ.mono (min_le_left _ _)) le_rfl
  · have hHm : Measurable H := hH.mono hle le_rfl
    have e : ∀ ω, ∫⁻ x, H ((x.1, ω), x.2) * {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ T}.indicator φ
        ((x.1, ω), x.2) ∂(nnvolume.prod ν) =
          ∫⁻ x in Iic T ×ˢ univ, H ((x.1, ω), x.2) * φ ((x.1, ω), x.2) ∂(nnvolume.prod ν) :=
      fun ω => by
        rw [setLIntegral_Iic_prod_univ_eq]
        refine lintegral_congr fun x => ?_
        by_cases hx : x.1 ≤ T
        · simp [hx]
        · simp [hx]
    simp only [e]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hLm (hξ.aemeasurable_setLIntegral_Iic (T := T) hHm),
      lintegral_withDensity_eq_lintegral_mul₀ hLm
        (measurable_setLIntegral_Iic_prod (T := T) (ν := ν) (H := fun y => H y * φ y)
          (hHm.mul hφm)).aemeasurable]
    exact h.lintegral_mul_setLIntegral_eq_of_tendsto hψ₀ hξ hint hs hφ hBm hBf hmono hU hLm hL1
      hlim hH

/-- Integrals over `(T, ∞) × E` as integrals of `1_{T < s} g`. -/
private theorem setLIntegral_compl_Iic_prod_univ_eq (μ : Measure (ℝ≥0 × E))
    (g : ℝ≥0 × E → ℝ≥0∞) :
    ∫⁻ x in (Iic T ×ˢ univ)ᶜ, g x ∂μ = ∫⁻ x, (if T < x.1 then g x else 0) ∂μ := by
  rw [← lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ).compl]
  refine lintegral_congr fun x => ?_
  by_cases hx : T < x.1
  · rw [indicator_of_mem (fun h' : x ∈ Iic T ×ˢ (univ : Set E) => not_le.2 hx h'.1)]
    simp [hx]
  · rw [indicator_of_notMem (fun h' : x ∈ (Iic T ×ˢ (univ : Set E))ᶜ =>
      h' ⟨not_lt.1 hx, mem_univ _⟩)]
    simp [hx]

/-- **Girsanov's theorem in infinite activity, on the whole time axis**: if moreover `L` is
`𝓕_T`-measurable, `ξ` has the intensity `φ` on `[0, T] × E` and `ψ₀` after `T` under
`Q = L · P`, in the same filtration. -/
theorem HasRandomMeasureIntensity.withDensity_of_tendsto
    [IsProbabilityMeasure P] [SigmaFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀) (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1)
    (hξ : IsAdaptedRandomMeasure P ℱ ξ) (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued)
    (hs : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1)
    (hφ : Measurable[ℱ.predictable.prod inferInstance] φ)
    {B : ℕ → Set E} (hBm : ∀ n, MeasurableSet (B n)) (hBf : ∀ n, ν (B n) ≠ ∞)
    (hmono : Monotone B) (hU : ⋃ n, B n = univ) {L : Ω → ℝ≥0∞} (hLT : Measurable[ℱ T] L)
    (hL1 : ∫⁻ ω, L ω ∂P = 1)
    (hlim : Tendsto (fun n => ∫⁻ ω, ((girsanovBoxDensity ξ ν φ T (B n) ω - L ω) +
      (L ω - girsanovBoxDensity ξ ν φ T (B n) ω)) ∂P) atTop (𝓝 0)) :
    IsProbabilityMeasure (P.withDensity L) ∧
      HasRandomMeasureIntensity (P.withDensity L) ℱ ξ ν
        (fun y => if y.1.1 ≤ T then φ y else ψ₀ y) := by
  have hle := predictable_prod_le (E := E) ℱ
  have hφm : Measurable φ := hφ.mono hle le_rfl
  have hψ₀m : Measurable ψ₀ := h.measurable_intensity.mono hle le_rfl
  have hLm : AEMeasurable L P := (hLT.mono (ℱ.le T) le_rfl).aemeasurable
  obtain ⟨hQ, hR⟩ := h.withDensity_restrict_of_tendsto hψ₀ hξ hint hs
    hφ hBm hBf hmono hU hLm hL1 hlim
  refine ⟨hQ, ⟨h.measurable_apply, Measurable.ite (measurableSet_predictable_time_le ℱ T) hφ
    h.measurable_intensity, fun H hH => ?_⟩⟩
  have hHm : Measurable H := hH.mono hle le_rfl
  have hac : P.withDensity L ≪ P := withDensity_absolutelyContinuous P L
  set S : Set (ℝ≥0 × E) := Iic T ×ˢ univ with hSdef
  have hS : MeasurableSet S := measurableSet_Iic.prod MeasurableSet.univ
  set ψ' : (ℝ≥0 × Ω) × E → ℝ≥0∞ := fun y => if y.1.1 ≤ T then φ y else ψ₀ y with hψ'def
  -- the horizon
  have h1 := hR.lintegral_eq H hH
  have e1 : ∀ ω, ∫⁻ x, H ((x.1, ω), x.2) * {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ T}.indicator φ
      ((x.1, ω), x.2) ∂(nnvolume.prod ν) =
        ∫⁻ x in S, H ((x.1, ω), x.2) * ψ' ((x.1, ω), x.2) ∂(nnvolume.prod ν) := fun ω => by
    rw [setLIntegral_Iic_prod_univ_eq]
    refine lintegral_congr fun x => ?_
    by_cases hx : x.1 ≤ T
    · simp [hx, hψ'def]
    · simp [hx]
  simp only [e1] at h1
  -- after the horizon
  set K : (ℝ≥0 × Ω) × E → ℝ≥0∞ := fun y => (if T < y.1.1 then L y.1.2 else 0) * H y with hKdef
  have hK : Measurable[ℱ.predictable.prod inferInstance] K :=
    ((measurable_ite_lt_predictable ℱ T hLT).comp (@measurable_fst _ _ ℱ.predictable _)).mul hH
  have h2 := h.lintegral_eq K hK
  have e2 : ∀ (μ : Measure (ℝ≥0 × E)) (ω : Ω) {f : ℝ≥0 × E → ℝ≥0∞}, Measurable f →
      ∫⁻ x, K ((x.1, ω), x.2) * f x ∂μ = L ω * ∫⁻ x in Sᶜ, H ((x.1, ω), x.2) * f x ∂μ := by
    intro μ ω f hf
    rw [setLIntegral_compl_Iic_prod_univ_eq, ← lintegral_const_mul]
    · refine lintegral_congr fun x => ?_
      by_cases hx : T < x.1
      · simp [hKdef, hx, mul_assoc]
      · simp [hKdef, hx]
    · exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
        ((hHm.comp (by fun_prop)).mul hf) measurable_const
  have e3 : ∀ ω, ∫⁻ x, K ((x.1, ω), x.2) ∂ξ ω = L ω * ∫⁻ x in Sᶜ, H ((x.1, ω), x.2) ∂ξ ω :=
    fun ω => by simpa only [mul_one] using e2 (ξ ω) ω (f := fun _ => 1) measurable_const
  have e4 : ∀ ω, ∫⁻ x, K ((x.1, ω), x.2) * ψ₀ ((x.1, ω), x.2) ∂(nnvolume.prod ν) =
      L ω * ∫⁻ x in Sᶜ, H ((x.1, ω), x.2) * ψ' ((x.1, ω), x.2) ∂(nnvolume.prod ν) := fun ω => by
    rw [e2 _ ω (f := fun x => ψ₀ ((x.1, ω), x.2)) (hψ₀m.comp (by fun_prop))]
    congr 1
    refine setLIntegral_congr_fun hS.compl fun x hx => ?_
    have hx' : ¬x.1 ≤ T := fun h' => hx ⟨h', mem_univ _⟩
    simp [hψ'def, hx']
  simp only [e3, e4] at h2
  -- the sum
  have hsplit : ∀ (μ : Measure (ℝ≥0 × E)) (g : ℝ≥0 × E → ℝ≥0∞),
      ∫⁻ x, g x ∂μ = ∫⁻ x in S, g x ∂μ + ∫⁻ x in Sᶜ, g x ∂μ :=
    fun μ g => (lintegral_add_compl g hS).symm
  have hψ'm : Measurable ψ' := Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    hφm hψ₀m
  have hA1 : AEMeasurable (fun ω => ∫⁻ x in S, H ((x.1, ω), x.2) ∂ξ ω) (P.withDensity L) :=
    (hξ.aemeasurable_setLIntegral_Iic (T := T) hHm).mono_ac hac
  have hA2 : AEMeasurable (fun ω => ∫⁻ x in S, H ((x.1, ω), x.2) * ψ' ((x.1, ω), x.2)
      ∂(nnvolume.prod ν)) (P.withDensity L) :=
    (measurable_setLIntegral_Iic_prod (T := T) (ν := ν) (H := fun y => H y * ψ' y)
      (hHm.mul hψ'm)).aemeasurable
  have hB1 : AEMeasurable (fun ω => ∫⁻ x in Sᶜ, H ((x.1, ω), x.2) ∂ξ ω) P := by
    simp only [hSdef, setLIntegral_compl_Iic_prod_univ_eq]
    exact hξ.aemeasurable_lintegral (f := fun p : Ω × (ℝ≥0 × E) =>
      if T < p.2.1 then H ((p.2.1, p.1), p.2.2) else 0)
      (Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (hHm.comp (by fun_prop))
        measurable_const)
  have hB2 : AEMeasurable (fun ω => ∫⁻ x in Sᶜ, H ((x.1, ω), x.2) * ψ' ((x.1, ω), x.2)
      ∂(nnvolume.prod ν)) P := by
    simp only [hSdef, setLIntegral_compl_Iic_prod_univ_eq]
    exact (Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      ((hHm.mul hψ'm).comp (by fun_prop)) measurable_const : Measurable fun p : Ω × (ℝ≥0 × E) =>
        if T < p.2.1 then H ((p.2.1, p.1), p.2.2) * ψ' ((p.2.1, p.1), p.2.2) else 0)
      |>.lintegral_prod_right'.aemeasurable
  simp only [hsplit (ξ _), hsplit (nnvolume.prod ν)]
  rw [lintegral_add_left' hA1, lintegral_add_left' hA2, h1,
    lintegral_withDensity_eq_lintegral_mul₀ hLm hB1,
    lintegral_withDensity_eq_lintegral_mul₀ hLm hB2]
  congr 1

/-! ### The absolutely summable case -/

/-- **An `𝓕_T`-measurable version of the density of the horizon** (`girsanovHorizonDensity`),
for an adapted random measure and a predictable factor. -/
theorem IsAdaptedRandomMeasure.exists_measurable_ae_eq_girsanovHorizonDensity [SFinite ν]
    (hξ : IsAdaptedRandomMeasure P ℱ ξ) (hφ : Measurable[ℱ.predictable.prod inferInstance] φ) :
    ∃ L : Ω → ℝ≥0∞, Measurable[ℱ T] L ∧ girsanovHorizonDensity ξ ν φ T =ᵐ[P] L := by
  obtain ⟨g₁, hg₁, h₁⟩ := hξ.exists_measurable_ae_eq_setLIntegral T
    (H := fun y => logPlusENN (φ y)) (measurable_logPlusENN.comp hφ)
  obtain ⟨g₂, hg₂, h₂⟩ := hξ.exists_measurable_ae_eq_setLIntegral T
    (H := fun y => logMinusENN (φ y)) (measurable_logMinusENN.comp hφ)
  have hlam : ∀ {H : (ℝ≥0 × Ω) × E → ℝ≥0∞}, Measurable[ℱ.predictable.prod inferInstance] H →
      Measurable[ℱ T] fun ω => ∫⁻ x in Iic T ×ˢ univ, H ((x.1, ω), x.2) ∂(nnvolume.prod ν) :=
    fun {H} hH => by
      have := measurable_setLIntegral_intensityMeasure (ν := ν) (ψ := 1) measurable_const T hH
      simpa only [intensityMeasure_one] using this
  have h₃ := hlam (H := fun y => 1 - φ y) (measurable_const.sub hφ)
  have h₄ := hlam (H := fun y => φ y - 1) (hφ.sub measurable_const)
  refine ⟨fun ω => EReal.exp ((g₁ ω : ℝ≥0∞) : EReal) * (ENNReal.expNeg (g₂ ω) : ℝ≥0∞) *
    (EReal.exp ((∫⁻ x in Iic T ×ˢ univ, (1 - φ ((x.1, ω), x.2)) ∂(nnvolume.prod ν) : ℝ≥0∞) :
      EReal) * ENNReal.expNeg (∫⁻ x in Iic T ×ˢ univ, (φ ((x.1, ω), x.2) - 1)
        ∂(nnvolume.prod ν))), ?_, ?_⟩
  · refine Measurable.mul (Measurable.mul ?_ ?_) (Measurable.mul ?_ ?_)
    · exact EReal.measurable_exp.comp (measurable_coe_ennreal_ereal.comp hg₁)
    · exact measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hg₂)
    · exact EReal.measurable_exp.comp (measurable_coe_ennreal_ereal.comp h₃)
    · exact measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp h₄)
  · filter_upwards [h₁, h₂] with ω e₁ e₂
    simp only [girsanovHorizonDensity, atomProduct_eq_logPlusENN]
    rw [← e₁, ← e₂]

/-- Form (D) under `L · P`, on the horizon and on the whole time axis, for an `L` that is the
`L¹` limit of the box densities along the spanning sets of `ν`, has mean one and an
`𝓕_T`-measurable version: the common step of the summable and Hellinger cases. -/
private theorem HasRandomMeasureIntensity.withDensity_of_tendsto_spanningSets
    [IsProbabilityMeasure P] [SigmaFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀) (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1)
    (hξ : IsAdaptedRandomMeasure P ℱ ξ) (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued)
    (hs : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1)
    (hφ : Measurable[ℱ.predictable.prod inferInstance] φ) {L : Ω → ℝ≥0∞}
    (hlim : Tendsto (fun n => ∫⁻ ω, ((girsanovBoxDensity ξ ν φ T (spanningSets ν n) ω - L ω) +
      (L ω - girsanovBoxDensity ξ ν φ T (spanningSets ν n) ω)) ∂P) atTop (𝓝 0) ∧
      ∫⁻ ω, L ω ∂P = 1)
    (hLT : ∃ L' : Ω → ℝ≥0∞, Measurable[ℱ T] L' ∧ L =ᵐ[P] L') :
    (IsProbabilityMeasure (P.withDensity L) ∧
      HasRandomMeasureIntensity (P.withDensity L) ℱ (fun ω => (ξ ω).restrict (Iic T ×ˢ univ)) ν
        ({y : (ℝ≥0 × Ω) × E | y.1.1 ≤ T}.indicator φ)) ∧
      (IsProbabilityMeasure (P.withDensity L) ∧
        HasRandomMeasureIntensity (P.withDensity L) ℱ ξ ν
          (fun y => if y.1.1 ≤ T then φ y else ψ₀ y)) := by
  obtain ⟨⟨hlim, hL1⟩, L', hL'T, hL⟩ := And.intro hlim hLT
  refine ⟨h.withDensity_restrict_of_tendsto hψ₀ hξ hint hs hφ (measurableSet_spanningSets ν)
    (fun n => (measure_spanningSets_lt_top ν n).ne) (monotone_spanningSets ν)
    (iUnion_spanningSets ν) ((hL'T.mono (ℱ.le T) le_rfl).aemeasurable.congr hL.symm) hL1 hlim,
    ?_⟩
  rw [withDensity_congr_ae hL]
  refine h.withDensity_of_tendsto hψ₀ hξ hint hs hφ (measurableSet_spanningSets ν)
    (fun n => (measure_spanningSets_lt_top ν n).ne) (monotone_spanningSets ν)
    (iUnion_spanningSets ν) hL'T ((lintegral_congr_ae hL).symm.trans hL1)
    (hlim.congr fun n => lintegral_congr_ae ?_)
  filter_upwards [hL] with ω hω
  rw [hω]

/-- **Girsanov's theorem in infinite activity, absolutely summable case, on the horizon**: for a
random measure with intensity `1` on `[0, T] × E` (adapted, almost surely integer-valued, at
most one point at each time) and a predictable factor `φ ≥ 0` with
`∫_{[0, T] × E} |φ - 1| dλ ≤ K` almost surely, `Q = L_T · P`, `L_T = girsanovHorizonDensity`, is
a probability under which `ξ|_{[0, T] × E}` has the intensity `1_{s ≤ T} φ`. -/
theorem HasRandomMeasureIntensity.withDensity_girsanovHorizonDensity_restrict
    [IsProbabilityMeasure P] [SigmaFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀) (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1)
    (hξ : IsAdaptedRandomMeasure P ℱ ξ) (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued)
    (hs : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1)
    (hφ : Measurable[ℱ.predictable.prod inferInstance] φ) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hφK : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ univ, ((φ ((x.1, ω), x.2) - 1) + (1 - φ ((x.1, ω), x.2)))
      ∂(nnvolume.prod ν) ≤ K) :
    IsProbabilityMeasure (P.withDensity (girsanovHorizonDensity ξ ν φ T)) ∧
      HasRandomMeasureIntensity (P.withDensity (girsanovHorizonDensity ξ ν φ T)) ℱ
        (fun ω => (ξ ω).restrict (Iic T ×ˢ univ)) ν
        ({y : (ℝ≥0 × Ω) × E | y.1.1 ≤ T}.indicator φ) :=
  (h.withDensity_of_tendsto_spanningSets hψ₀ hξ hint hs hφ
    (h.tendsto_girsanovBoxDensity hψ₀ hξ hint hs hφ hK hφK (measurableSet_spanningSets ν)
      (fun n => (measure_spanningSets_lt_top ν n).ne) (monotone_spanningSets ν)
      (iUnion_spanningSets ν))
    (hξ.exists_measurable_ae_eq_girsanovHorizonDensity hφ)).1

/-- **Girsanov's theorem in infinite activity, absolutely summable case, on the whole time
axis**: under the hypotheses of the horizon version, `ξ` has the intensity `φ` on `[0, T] × E`
and `ψ₀` after `T` under `Q = L_T · P`. -/
theorem HasRandomMeasureIntensity.withDensity_girsanovHorizonDensity
    [IsProbabilityMeasure P] [SigmaFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀) (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1)
    (hξ : IsAdaptedRandomMeasure P ℱ ξ) (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued)
    (hs : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1)
    (hφ : Measurable[ℱ.predictable.prod inferInstance] φ) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hφK : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ univ, ((φ ((x.1, ω), x.2) - 1) + (1 - φ ((x.1, ω), x.2)))
      ∂(nnvolume.prod ν) ≤ K) :
    IsProbabilityMeasure (P.withDensity (girsanovHorizonDensity ξ ν φ T)) ∧
      HasRandomMeasureIntensity (P.withDensity (girsanovHorizonDensity ξ ν φ T)) ℱ ξ ν
        (fun y => if y.1.1 ≤ T then φ y else ψ₀ y) :=
  (h.withDensity_of_tendsto_spanningSets hψ₀ hξ hint hs hφ
    (h.tendsto_girsanovBoxDensity hψ₀ hξ hint hs hφ hK hφK (measurableSet_spanningSets ν)
      (fun n => (measure_spanningSets_lt_top ν n).ne) (monotone_spanningSets ν)
      (iUnion_spanningSets ν))
    (hξ.exists_measurable_ae_eq_girsanovHorizonDensity hφ)).2

/-! ### The Hellinger case -/

/-- **An `𝓕_T`-measurable version of the density in the Hellinger case**
(`girsanovHellingerDensity`): its compensated integral is the value at `T` of the `L²` process
`compensatedL2Process`, almost surely equal to an `𝓕_T`-measurable variable; the correction and
the tail density are `𝓕_T`-measurable up to a null set. -/
theorem HasRandomMeasureIntensity.exists_measurable_ae_eq_girsanovHellingerDensity
    [IsProbabilityMeasure P] [SigmaFinite ν] (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀)
    (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1) (hξ : IsAdaptedRandomMeasure P ℱ ξ)
    (hts : ∀ᵐ ω ∂P, IsTimeSimple (ξ ω)) (hφ : Measurable[ℱ.predictable.prod inferInstance] φ)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hφK : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ univ, hellingerSq (φ ((x.1, ω), x.2))
      ∂(nnvolume.prod ν) ≤ K) :
    ∃ L : Ω → ℝ≥0∞, Measurable[ℱ T] L ∧ girsanovHellingerDensity P ξ ν ψ₀ φ T =ᵐ[P] L := by
  have hle := predictable_prod_le (E := E) ℱ
  have hc : Measurable[ℱ.predictable.prod inferInstance] (girsanovCoreFactor φ) :=
    measurable_girsanovCoreFactor hφ
  have hW : Measurable[ℱ.predictable.prod inferInstance]
      fun y => Real.log (girsanovCoreFactor φ y).toReal :=
    Real.measurable_log.comp (ENNReal.measurable_toReal.comp hc)
  obtain ⟨g₁, hg₁, e₁⟩ := h.aestronglyMeasurable_compensatedL2Process hξ hts hW (t := T)
    (memLp_girsanovCoreLog (h.measurable_intensity.mono hle le_rfl) hψ₀ (hφ.mono hle le_rfl) hK
      hφK)
  obtain ⟨g₂, hg₂, e₂⟩ := hξ.exists_measurable_ae_eq_girsanovHorizonDensity (ν := ν) (T := T)
    (measurable_girsanovTailFactor hφ)
  have h₃ : Measurable[ℱ T] (girsanovCoreCorrection ν φ T univ) := by
    have := measurable_setLIntegral_intensityMeasure (ν := ν) (ψ := 1) measurable_const T
      (H := fun y => ENNReal.ofReal ((girsanovCoreFactor φ y).toReal - 1 -
        Real.log (girsanovCoreFactor φ y).toReal))
      ((((ENNReal.measurable_toReal.comp hc).sub_const 1).sub hW).ennreal_ofReal)
    simp only [intensityMeasure_one] at this
    exact this
  refine ⟨fun ω => ENNReal.ofReal (Real.exp (g₁ ω)) *
    ENNReal.expNeg (girsanovCoreCorrection ν φ T univ ω) * g₂ ω,
    ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hg₁.measurable)).mul
      (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp h₃))).mul hg₂, ?_⟩
  filter_upwards [e₁, e₂] with ω hω₁ hω₂
  rw [← hω₁, ← hω₂]
  rfl

/-- **Integrals against a finite integer-valued measure** of a function with finite values are
finite: the masses of `{f > k}` are integers decreasing to `0`, so `f ≤ k` almost everywhere. -/
theorem lintegral_ne_top_of_isIntegerValued {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    [IsFiniteMeasure ρ] (hρ : ρ.IsIntegerValued) {f : X → ℝ≥0∞} (hf : Measurable f)
    (hft : ∀ x, f x ≠ ∞) : ∫⁻ x, f x ∂ρ ≠ ∞ := by
  have hlim : Tendsto (fun k : ℕ => ρ {x | (k : ℝ≥0∞) < f x}) atTop (𝓝 0) := by
    have hl := tendsto_measure_iInter_atTop (μ := ρ) (s := fun k : ℕ => {x | (k : ℝ≥0∞) < f x})
      (fun k => (hf measurableSet_Ioi).nullMeasurableSet)
      (fun i j hij x hx => show (i : ℝ≥0∞) < f x from lt_of_le_of_lt (Nat.cast_le.2 hij) hx)
      ⟨0, measure_ne_top _ _⟩
    have he : ⋂ k : ℕ, {x | (k : ℝ≥0∞) < f x} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (hft x)
      exact lt_asymm hk (mem_iInter.1 hx k)
    rwa [he, measure_empty] at hl
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨m, hm⟩ := hρ.exists_eq_natCast (A := {x | (k : ℝ≥0∞) < f x}) (hf measurableSet_Ioi)
    (measure_lt_top ρ _)
  have h0 : ρ {x | (k : ℝ≥0∞) < f x} = 0 := by
    rw [hm] at hk ⊢
    exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast hk)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (measure_ne_top ρ univ))
    ((lintegral_mono_ae ?_).trans_eq (lintegral_const (k : ℝ≥0∞)))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
  exact not_lt.1 hx

/-- Off the core, `1 ≤ 4 (√y - 1)²`. -/
private theorem one_le_four_mul_hellingerSq {y : ℝ≥0∞} (hy : y ∉ hellingerCore) :
    1 ≤ 4 * hellingerSq y := by
  by_cases htop : y = ∞
  · simp [hellingerSq, htop]
  rw [hellingerSq_of_ne_top htop, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [hellingerCore, mem_ofPred_eq, mem_Icc, not_and_or, not_le] at hy
  have h0 : 0 ≤ y.toReal := ENNReal.toReal_nonneg
  rcases hy with hy | hy
  · have hs : √y.toReal ≤ 1 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num; linarith)
    nlinarith [Real.sqrt_nonneg y.toReal]
  · have hs : 3 / 2 ≤ √y.toReal := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    nlinarith

/-- `log⁻ y < ∞` for `y ≠ 0`. -/
private theorem logMinusENN_ne_top {y : ℝ≥0∞} (hy : y ≠ 0) : logMinusENN y ≠ ∞ := by
  rw [logMinusENN, Ne, EReal.toENNReal_eq_top_iff, EReal.neg_eq_top_iff, ENNReal.log_eq_bot_iff]
  exact (lt_min (pos_iff_ne_zero.2 hy) zero_lt_one).ne'

/-- **The density in the Hellinger case is positive** for a factor `φ > 0`: almost surely only
finitely many points fall where `φ ∉ [¼, 9/4]` (their mean number is at most `4 K`), so the
product over the atoms of the tail factor is positive, and the two exponents are finite. -/
theorem HasRandomMeasureIntensity.ae_girsanovHellingerDensity_ne_zero
    [IsProbabilityMeasure P] [SigmaFinite ν] (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀)
    (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1) (hξ : IsAdaptedRandomMeasure P ℱ ξ)
    (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued)
    (hφ : Measurable[ℱ.predictable.prod inferInstance] φ) (hφ0 : ∀ y, φ y ≠ 0)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hφK : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ univ, hellingerSq (φ ((x.1, ω), x.2))
      ∂(nnvolume.prod ν) ≤ K) :
    ∀ᵐ ω ∂P, girsanovHellingerDensity P ξ ν ψ₀ φ T ω ≠ 0 := by
  have hle := predictable_prod_le (E := E) ℱ
  have hφm : Measurable φ := hφ.mono hle le_rfl
  set S : Set ((ℝ≥0 × Ω) × E) := {y | y.1.1 ≤ T ∧ φ y ∉ hellingerCore} with hSdef
  have hS : MeasurableSet[ℱ.predictable.prod inferInstance] S :=
    (measurableSet_predictable_time_le ℱ T).inter (hφ measurableSet_hellingerCore).compl
  have key := h.lintegral_indicator_eq hψ₀ hS (fun y hy => hy.1) (H := 1) measurable_const
  have hlam : ∀ᵐ ω ∂P, ∫⁻ x, S.indicator 1 ((x.1, ω), x.2) ∂(nnvolume.prod ν) ≤ 4 * K := by
    filter_upwards [hφK] with ω hω
    calc ∫⁻ x, S.indicator 1 ((x.1, ω), x.2) ∂(nnvolume.prod ν)
        ≤ ∫⁻ x in Iic T ×ˢ univ, 4 * hellingerSq (φ ((x.1, ω), x.2)) ∂(nnvolume.prod ν) := by
          rw [← lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
          refine lintegral_mono fun x => ?_
          by_cases hx : ((x.1, ω), x.2) ∈ S
          · rw [indicator_of_mem hx,
              indicator_of_mem (show x ∈ Iic T ×ˢ (univ : Set E) from ⟨hx.1, mem_univ _⟩)]
            exact one_le_four_mul_hellingerSq hx.2
          · rw [indicator_of_notMem hx]
            exact zero_le
      _ = 4 * ∫⁻ x in Iic T ×ˢ univ, hellingerSq (φ ((x.1, ω), x.2)) ∂(nnvolume.prod ν) :=
          lintegral_const_mul _ (measurable_hellingerSq.comp (hφm.comp (by fun_prop)))
      _ ≤ 4 * K := by gcongr
  have hSm : Measurable fun p : Ω × (ℝ≥0 × E) => S.indicator 1 ((p.2.1, p.1), p.2.2) :=
    ((measurable_one (α := ℝ≥0∞) (β := (ℝ≥0 × Ω) × E)).indicator (hle _ hS)).comp
      (by fun_prop : Measurable fun p : Ω × (ℝ≥0 × E) => ((p.2.1, p.1), p.2.2))
  have hcount : ∀ᵐ ω ∂P, ∫⁻ x, S.indicator 1 ((x.1, ω), x.2) ∂ξ ω < ∞ := by
    refine ae_lt_top' (hξ.aemeasurable_lintegral hSm) ?_
    rw [key]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num : (4 : ℝ≥0∞) ≠ ∞) hK)
      ((lintegral_mono_ae hlam).trans_eq (by rw [lintegral_const, measure_univ, mul_one]))
  filter_upwards [hcount, hint, ae_girsanovCoreCorrection_le hφm hφK, hφK] with ω hc hi hcorr hH
  set C : Set (ℝ≥0 × E) := {x | φ ((x.1, ω), x.2) ∉ hellingerCore} with hCdef
  have hC : MeasurableSet C :=
    ((hφm.comp (by fun_prop) : Measurable fun x : ℝ≥0 × E => φ ((x.1, ω), x.2))
      measurableSet_hellingerCore).compl
  set ρ := (ξ ω).restrict (Iic T ×ˢ univ) with hρ
  have hρC : ρ C ≠ ∞ := by
    have e : C ∩ Iic T ×ˢ univ = (fun x : ℝ≥0 × E => ((x.1, ω), x.2)) ⁻¹' S := by
      ext x
      simp only [hSdef, hCdef, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_prod, mem_Iic,
        mem_univ, and_true]
      exact and_comm
    have hm : MeasurableSet ((fun x : ℝ≥0 × E => ((x.1, ω), x.2)) ⁻¹' S) :=
      e ▸ hC.inter (measurableSet_Iic.prod MeasurableSet.univ)
    rw [hρ, Measure.restrict_apply hC, e, ← lintegral_indicator_one hm]
    exact hc.ne
  have : IsFiniteMeasure (ρ.restrict C) := isFiniteMeasure_restrict.2 hρC
  have hf : Measurable fun x : ℝ≥0 × E => logMinusENN (girsanovTailFactor φ ((x.1, ω), x.2)) :=
    measurable_logMinusENN.comp ((measurable_girsanovTailFactor hφm).comp (by fun_prop))
  have hlog : ∫⁻ x, logMinusENN (girsanovTailFactor φ ((x.1, ω), x.2)) ∂ρ ≠ ∞ := by
    rw [← setLIntegral_eq_of_support_subset (s := C) fun x hx => ?_]
    · refine lintegral_ne_top_of_isIntegerValued hi.restrict.restrict hf fun x => ?_
      refine logMinusENN_ne_top ?_
      simp only [girsanovTailFactor]
      split_ifs
      · exact one_ne_zero
      · exact hφ0 _
    · by_contra hxC
      refine hx ?_
      simp only [hCdef, mem_ofPred_eq, not_not] at hxC
      simp [girsanovTailFactor, hxC, logMinusENN]
  have hcorr' : girsanovCoreCorrection ν φ T univ ω ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num : (28 : ℝ≥0∞) ≠ ∞) hK) hcorr
  have htail : ∫⁻ x in Iic T ×ˢ univ, (girsanovTailFactor φ ((x.1, ω), x.2) - 1)
      ∂(nnvolume.prod ν) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num : (5 : ℝ≥0∞) ≠ ∞) hK) ?_
    calc ∫⁻ x in Iic T ×ˢ univ, (girsanovTailFactor φ ((x.1, ω), x.2) - 1) ∂(nnvolume.prod ν)
        ≤ ∫⁻ x in Iic T ×ˢ univ, 5 * hellingerSq (φ ((x.1, ω), x.2)) ∂(nnvolume.prod ν) :=
          lintegral_mono fun x => le_self_add.trans (girsanovTailFactor_sub_le φ _)
      _ = 5 * ∫⁻ x in Iic T ×ˢ univ, hellingerSq (φ ((x.1, ω), x.2)) ∂(nnvolume.prod ν) :=
          lintegral_const_mul _ (measurable_hellingerSq.comp (hφm.comp (by fun_prop)))
      _ ≤ 5 * K := by gcongr
  rw [girsanovHellingerDensity, girsanovHorizonDensity, atomProduct_eq_logPlusENN]
  refine mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ?_)
    (mul_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_))
  · rw [ENNReal.coe_ne_zero, Ne, ENNReal.expNeg_eq_zero_iff]
    exact hcorr'
  · rw [Ne, EReal.exp_eq_zero_iff]
    exact EReal.coe_ennreal_ne_bot _
  · rw [ENNReal.coe_ne_zero, Ne, ENNReal.expNeg_eq_zero_iff]
    exact hlog
  · rw [Ne, EReal.exp_eq_zero_iff]
    exact EReal.coe_ennreal_ne_bot _
  · rw [ENNReal.coe_ne_zero, Ne, ENNReal.expNeg_eq_zero_iff]
    exact htail

/-- **`Q` and `P` are equivalent in the Hellinger case** for a factor `φ > 0`: the density
`L_T = girsanovHellingerDensity` is almost surely positive, so `P ≪ Q = L_T · P` (and `Q ≪ P`
always). -/
theorem HasRandomMeasureIntensity.absolutelyContinuous_withDensity_girsanovHellingerDensity
    [IsProbabilityMeasure P] [SigmaFinite ν] (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀)
    (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1) (hξ : IsAdaptedRandomMeasure P ℱ ξ)
    (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued) (hts : ∀ᵐ ω ∂P, IsTimeSimple (ξ ω))
    (hφ : Measurable[ℱ.predictable.prod inferInstance] φ) (hφ0 : ∀ y, φ y ≠ 0)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hφK : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ univ, hellingerSq (φ ((x.1, ω), x.2))
      ∂(nnvolume.prod ν) ≤ K) :
    P ≪ P.withDensity (girsanovHellingerDensity P ξ ν ψ₀ φ T) := by
  obtain ⟨L, hLT, hL⟩ := h.exists_measurable_ae_eq_girsanovHellingerDensity hψ₀ hξ hts hφ hK hφK
  exact withDensity_absolutelyContinuous' ((hLT.mono (ℱ.le T) le_rfl).aemeasurable.congr hL.symm)
    (h.ae_girsanovHellingerDensity_ne_zero hψ₀ hξ hint hφ hφ0 hK hφK)

/-- **Girsanov's theorem in infinite activity, Hellinger case, on the horizon** (form (D) under
`Q = L_T · P` for the compensated limit): for a random measure with intensity `1` on
`[0, T] × E` (adapted, almost surely integer-valued, at most one point at each time and
time-simple) and a predictable factor `φ ≥ 0` with `∫_{[0, T] × E} (√φ - 1)² dλ ≤ K` almost
surely, `Q = L_T · P`, `L_T = girsanovHellingerDensity`, is a probability under which
`ξ|_{[0, T] × E}` has the intensity `1_{s ≤ T} φ`. -/
theorem HasRandomMeasureIntensity.withDensity_girsanovHellingerDensity_restrict
    [IsProbabilityMeasure P] [SigmaFinite ν] (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀)
    (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1) (hξ : IsAdaptedRandomMeasure P ℱ ξ)
    (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued) (hs : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1)
    (hts : ∀ᵐ ω ∂P, IsTimeSimple (ξ ω)) (hφ : Measurable[ℱ.predictable.prod inferInstance] φ)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hφK : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ univ, hellingerSq (φ ((x.1, ω), x.2))
      ∂(nnvolume.prod ν) ≤ K) :
    IsProbabilityMeasure (P.withDensity (girsanovHellingerDensity P ξ ν ψ₀ φ T)) ∧
      HasRandomMeasureIntensity (P.withDensity (girsanovHellingerDensity P ξ ν ψ₀ φ T)) ℱ
        (fun ω => (ξ ω).restrict (Iic T ×ˢ univ)) ν
        ({y : (ℝ≥0 × Ω) × E | y.1.1 ≤ T}.indicator φ) :=
  (h.withDensity_of_tendsto_spanningSets hψ₀ hξ hint hs hφ
    (h.tendsto_girsanovBoxDensity_of_hellingerSq hψ₀ hξ hint hs hts hφ hK hφK
      (measurableSet_spanningSets ν) (fun n => (measure_spanningSets_lt_top ν n).ne)
      (monotone_spanningSets ν) (iUnion_spanningSets ν))
    (h.exists_measurable_ae_eq_girsanovHellingerDensity hψ₀ hξ hts hφ hK hφK)).1

/-- **Girsanov's theorem in infinite activity, Hellinger case, on the whole time axis**: under
the hypotheses of the horizon version, `ξ` has the intensity `φ` on `[0, T] × E` and `ψ₀` after
`T` under `Q = L_T · P`, `L_T = girsanovHellingerDensity`. -/
theorem HasRandomMeasureIntensity.withDensity_girsanovHellingerDensity
    [IsProbabilityMeasure P] [SigmaFinite ν] (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀)
    (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1) (hξ : IsAdaptedRandomMeasure P ℱ ξ)
    (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued) (hs : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1)
    (hts : ∀ᵐ ω ∂P, IsTimeSimple (ξ ω)) (hφ : Measurable[ℱ.predictable.prod inferInstance] φ)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hφK : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ univ, hellingerSq (φ ((x.1, ω), x.2))
      ∂(nnvolume.prod ν) ≤ K) :
    IsProbabilityMeasure (P.withDensity (girsanovHellingerDensity P ξ ν ψ₀ φ T)) ∧
      HasRandomMeasureIntensity (P.withDensity (girsanovHellingerDensity P ξ ν ψ₀ φ T)) ℱ ξ ν
        (fun y => if y.1.1 ≤ T then φ y else ψ₀ y) :=
  (h.withDensity_of_tendsto_spanningSets hψ₀ hξ hint hs hφ
    (h.tendsto_girsanovBoxDensity_of_hellingerSq hψ₀ hξ hint hs hts hφ hK hφK
      (measurableSet_spanningSets ν) (fun n => (measure_spanningSets_lt_top ν n).ne)
      (monotone_spanningSets ν) (iUnion_spanningSets ν))
    (h.exists_measurable_ae_eq_girsanovHellingerDensity hψ₀ hξ hts hφ hK hφK)).2

end Girsanov

/-! ### The Poisson reference -/

section Poisson

open TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
  {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} {φ : (ℝ≥0 × Ω) × E → ℝ≥0∞} {T : ℝ≥0}

/-- **Girsanov's theorem for a Poisson random measure, absolutely summable case**: for a Poisson
random measure `N` of intensity `ds ⊗ ν` (`ν` σ-finite, infinite activity allowed, marks in a
countably generated space), its natural filtration and a predictable factor `φ ≥ 0` with
`∫_{[0, T] × E} |φ - 1| dλ ≤ K` almost surely, `N` has the intensity `φ` on `[0, T] × E` and `1`
after `T` under `Q = L_T · P`. -/
theorem IsPoissonRandomMeasure.hasRandomMeasureIntensity_withDensity_girsanovHorizonDensity
    [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (h : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hφ : Measurable[(poissonFiltration N h.measurable).predictable.prod inferInstance] φ)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hφK : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ univ, ((φ ((x.1, ω), x.2) - 1) + (1 - φ ((x.1, ω), x.2)))
      ∂(nnvolume.prod ν) ≤ K) :
    IsProbabilityMeasure (P.withDensity (girsanovHorizonDensity N ν φ T)) ∧
      HasRandomMeasureIntensity (P.withDensity (girsanovHorizonDensity N ν φ T))
        (poissonFiltration N h.measurable) N ν (fun y => if y.1.1 ≤ T then φ y else 1) := by
  have := h.isProbabilityMeasure
  exact (IsPoissonRandomMeasure.hasRandomMeasureIntensity h).withDensity_girsanovHorizonDensity
    (fun _ _ => rfl) (IsPoissonRandomMeasure.isAdaptedRandomMeasure h
      (IsPoissonRandomMeasure.measurable_restrict_poissonFiltration h)) h.ae_isIntegerValued
    (IsPoissonRandomMeasure.ae_measure_singleton_prod_le_one h) hφ hK hφK

/-- **Girsanov's theorem for a Poisson random measure, Hellinger case**: for a Poisson random
measure `N` of intensity `ds ⊗ ν` (`ν` σ-finite, infinite activity allowed, marks in a standard
Borel space), its natural filtration and a predictable factor `φ ≥ 0` with
`∫_{[0, T] × E} (√φ - 1)² dλ ≤ K` almost surely, `N` has the intensity `φ` on `[0, T] × E` and `1`
after `T` under `Q = L_T · P`, `L_T = girsanovHellingerDensity`. -/
theorem IsPoissonRandomMeasure.hasRandomMeasureIntensity_withDensity_girsanovHellingerDensity
    [SigmaFinite ν] [StandardBorelSpace E] (h : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hφ : Measurable[(poissonFiltration N h.measurable).predictable.prod inferInstance] φ)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hφK : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ univ, hellingerSq (φ ((x.1, ω), x.2))
      ∂(nnvolume.prod ν) ≤ K) :
    IsProbabilityMeasure (P.withDensity (girsanovHellingerDensity P N ν 1 φ T)) ∧
      HasRandomMeasureIntensity (P.withDensity (girsanovHellingerDensity P N ν 1 φ T))
        (poissonFiltration N h.measurable) N ν (fun y => if y.1.1 ≤ T then φ y else 1) := by
  have := h.isProbabilityMeasure
  exact (IsPoissonRandomMeasure.hasRandomMeasureIntensity h).withDensity_girsanovHellingerDensity
    (fun _ _ => rfl) (IsPoissonRandomMeasure.isAdaptedRandomMeasure h
      (IsPoissonRandomMeasure.measurable_restrict_poissonFiltration h)) h.ae_isIntegerValued
    (IsPoissonRandomMeasure.ae_measure_singleton_prod_le_one h)
    (IsPoissonRandomMeasure.ae_isTimeSimple h) hφ hK hφK

end Poisson


end ProbabilityTheory.MarkedPointProcess
