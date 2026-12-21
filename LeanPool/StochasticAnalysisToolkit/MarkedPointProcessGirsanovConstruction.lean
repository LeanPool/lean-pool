/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovMarkChange
public import LeanPool.StochasticAnalysisToolkit.QuantileMarkTransport

/-!
# Construction of the Girsanov change of marks

On marks in `ℝ₊` with `ν = ρ(u) du`, a Girsanov transform of the marks is `γ_φ = r⁻¹ ∘ γ^ρ_φ`: `r`
is the cumulative distribution function of `ν` and `γ^ρ_φ(t, ·)` the one of `φ(t, ·) ν`.
`MarkedPointProcessGirsanovMarkChange` takes the transport property as the definition
(`IsMPPGirsanovMarkChange`); this file constructs such a change of marks for a random predictable
factor `φₙ(Yₙ, t, z)` written with the history `Yₙ`, under the mass condition

`∫ φₙ(y, t, z) ν(dz) = ν(E)`  for `t > Tₙ`,

and for a finite atomless `ν`:

* on a standard Borel mark space, by the quantile transport of the image of `ν` in `ℝ`
  (`mppGirsanovMarkMap`, `isMPPGirsanovMarkChange_mppGirsanovMarkMap`);
* on real marks, by the formula `r⁻¹ ∘ γ^ρ_φ` with generalised inverses,
  `gₙ(y, t, z) = Q_{ν'}(F_{y,t}(z))`, where `F_{y,t}` is the normalised cumulative distribution
  function of `φₙ(y, t, ·) ν` and `Q_{ν'}` the quantile function of `ν' = ν / ν(ℝ)`
  (`mppQuantileMarkMap`, `isMPPGirsanovMarkChange_mppQuantileMarkMap`).

Positivity gives a left inverse on real marks: if the cumulative
distribution function of `ν` is strictly increasing and `φ > 0`, then
`g*ₙ(y, t, w) = Q_{μ'_{y,t}}(F_{ν'}(w))` is a measurable left inverse, where `μ'_{y,t}`
is the normalised law with cumulative distribution function `F_{y,t}`
(`mppQuantileMarkMapInv_mppQuantileMarkMap`). With it the quasi-invariance theorem applies to the
constructed change of marks (`map_markChangePath_mppLaw_poissonMPPKernel_quantile`, with a
random predictable factor). At `t = ∞` (no further point) the marks are left
unchanged, as required there.

The construction is fibrewise: a mark map `g(t, ·)` sending `φ(t, ·) ν` to `ν` for almost every
time `t > Tₙ` sends `φ 1{t > Tₙ} dt ν(dz)` to `1{t > Tₙ} dt ν(dz)` (`map_prod_withDensity_eq_prod`).

## Main results

* `mppMarkMapOf`, `isMPPGirsanovMarkChange_mppMarkMapOf`: a fibrewise transport is a Girsanov
  change of marks.
* `mppGirsanovMarkMap`, `isMPPGirsanovMarkChange_mppGirsanovMarkMap`: the
  construction on a standard Borel mark space.
* `mppQuantileMarkMap`, `isMPPGirsanovMarkChange_mppQuantileMarkMap`: the
  construction `r⁻¹ ∘ γ^ρ_φ` on real marks.
* `mppQuantileMarkMapInv`, `measurable_mppQuantileMarkMapInv`,
  `mppQuantileMarkMapInv_mppQuantileMarkMap`: its left inverse.
* `map_markChangePath_mppLaw_poissonMPPKernel_quantile`: quasi-invariance for the constructed
  change of marks.
* `mppFiltration_markChange_mppQuantileMarkMap`: the constructed change of marks keeps the
  natural filtration (invertibility of `Γ_φ`).

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProbabilityTheory.MarkedPointProcess

variable {E : Type*} [MeasurableSpace E]

/-- A family of maps of `((history, time), mark)`, used as a change of marks on each stratum,
and leaving the mark unchanged at time `∞`. -/
noncomputable def mppMarkMapOf (T : ∀ n, ((Fin (n + 1) → ℝ≥0∞ × E) × ℝ≥0∞) × E → E) (n : ℕ)
    (x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E)) : E :=
  if x.2.1 = ⊤ then x.2.2 else T n ((x.1, x.2.1), x.2.2)

theorem measurable_mppMarkMapOf {T : ∀ n, ((Fin (n + 1) → ℝ≥0∞ × E) × ℝ≥0∞) × E → E}
    (hT : ∀ n, Measurable (T n)) (n : ℕ) : Measurable (mppMarkMapOf T n) :=
  Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton ⊤))
    (measurable_snd.comp measurable_snd)
    ((hT n).comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)))

omit [MeasurableSpace E] in
theorem mppMarkMapOf_top (T : ∀ n, ((Fin (n + 1) → ℝ≥0∞ × E) × ℝ≥0∞) × E → E) (n : ℕ)
    (y : Fin (n + 1) → ℝ≥0∞ × E) (z : E) : mppMarkMapOf T n (y, (⊤, z)) = z := by
  simp [mppMarkMapOf]

/-- **A fibrewise transport is a Girsanov change of marks.** If for every history `y` and time
`Tₙ < t < ∞` the map `Tₙ((y, t), ·)` sends `φₙ(y, t, ·) ν` to `ν`, then `mppMarkMapOf T` is a
Girsanov change of marks for `φ`. -/
theorem isMPPGirsanovMarkChange_mppMarkMapOf {ν : Measure E} [SFinite ν]
    {φ : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} (hφ : ∀ n, Measurable (φ n))
    {T : ∀ n, ((Fin (n + 1) → ℝ≥0∞ × E) × ℝ≥0∞) × E → E} (hT : ∀ n, Measurable (T n))
    (htr : ∀ n y t, (y (Fin.last n)).1 < t → t ≠ ⊤ →
      (ν.withDensity fun z => φ n (y, (t, z))).map (fun z => T n ((y, t), z)) = ν) :
    IsMPPGirsanovMarkChange ν φ (mppMarkMapOf T) := by
  intro n y
  set s := (y (Fin.last n)).1
  have hH : poissonHazard ν s = (ennvolume.restrict (Ioi s)).prod ν := by
    rw [poissonHazard, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hH]
  refine map_prod_withDensity_eq_prod (φ := fun q => φ n (y, q))
    (g := fun q => mppMarkMapOf T n (y, q)) ((hφ n).comp measurable_prodMk_left)
    ((measurable_mppMarkMapOf hT n).comp measurable_prodMk_left) ?_
  have h1 : ∀ᵐ t ∂(ennvolume.restrict (Ioi s)), t ∈ Ioi s := ae_restrict_mem measurableSet_Ioi
  have h2 : ∀ᵐ t ∂(ennvolume.restrict (Ioi s)), t ∉ ({⊤} : Set ℝ≥0∞) :=
    ae_restrict_of_ae ((countable_singleton ⊤).ae_notMem ennvolume)
  filter_upwards [h1, h2] with t ht htop
  have htop' : t ≠ ⊤ := htop
  have : (fun b => mppMarkMapOf T n (y, (t, b))) = fun b => T n ((y, t), b) := by
    funext b
    simp [mppMarkMapOf, htop']
  rw [this]
  exact htr n y t ht htop'

/-- The factor `φₙ(y, t, z)` as a function of the parameter `(y, t)` and the mark `z`. -/
def mppFactorParam (φ : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞) (n : ℕ)
    (p : ((Fin (n + 1) → ℝ≥0∞ × E) × ℝ≥0∞) × E) : ℝ≥0∞ :=
  φ n (p.1.1, (p.1.2, p.2))

theorem measurable_mppFactorParam {φ : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}
    (hφ : ∀ n, Measurable (φ n)) (n : ℕ) : Measurable (mppFactorParam φ n) :=
  (hφ n).comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

/-! ### Standard Borel marks -/

section StandardBorel

variable [StandardBorelSpace E] [Nonempty E]

/-- **The Girsanov change of marks** on a standard Borel mark space: on the
stratum `(Tₙ, Tₙ₊₁]`, the quantile transport of `φₙ(Yₙ, t, ·) ν` onto `ν` through a measurable
embedding of the marks into `ℝ`. -/
noncomputable def mppGirsanovMarkMap (ν : Measure E)
    (φ : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞) :
    ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E :=
  mppMarkMapOf fun n => markTransport ν (mppFactorParam φ n)

theorem measurable_mppGirsanovMarkMap {ν : Measure E} [IsFiniteMeasure ν]
    {φ : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} (hφ : ∀ n, Measurable (φ n))
    (n : ℕ) : Measurable (mppGirsanovMarkMap ν φ n) :=
  measurable_mppMarkMapOf (fun n => measurable_markTransport (measurable_mppFactorParam hφ n)) n

/-- **Construction on a standard Borel mark space.** For a finite atomless
mark intensity `ν` and a measurable random predictable factor `φ` with the mass condition
`∫ φₙ(y, t, z) ν(dz) = ν(E)` for `t > Tₙ`, `mppGirsanovMarkMap ν φ` is a measurable Girsanov
change of marks. -/
theorem isMPPGirsanovMarkChange_mppGirsanovMarkMap {ν : Measure E} [IsFiniteMeasure ν]
    [NullSingletonClass ν] {φ : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}
    (hφ : ∀ n, Measurable (φ n))
    (hmass : ∀ n y t, (y (Fin.last n)).1 < t → ∫⁻ z, φ n (y, (t, z)) ∂ν = ν univ) :
    IsMPPGirsanovMarkChange ν φ (mppGirsanovMarkMap ν φ) :=
  isMPPGirsanovMarkChange_mppMarkMapOf hφ
    (fun n => measurable_markTransport (measurable_mppFactorParam hφ n))
    fun n y t ht _ => map_withDensity_markTransport (measurable_mppFactorParam hφ n)
      (a := (y, t)) (hmass n y t ht)

end StandardBorel

/-! ### Real marks: the construction `r⁻¹ ∘ γ^ρ_φ` -/

section Real

variable {ν : Measure ℝ} {φ : ∀ n, (Fin (n + 1) → ℝ≥0∞ × ℝ) × (ℝ≥0∞ × ℝ) → ℝ≥0∞}

variable (ν φ) in
/-- **The Girsanov change of marks on real marks** (`γ_φ = r⁻¹ ∘ γ^ρ_φ`):
`gₙ(y, t, z) = Q_{ν'}(F_{y,t}(z))`, with `F_{y,t}` the normalised cumulative distribution
function of `φₙ(y, t, ·) ν` and `Q_{ν'}` the quantile function of `ν' = ν / ν(ℝ)`. -/
noncomputable def mppQuantileMarkMap : ∀ n, (Fin (n + 1) → ℝ≥0∞ × ℝ) × (ℝ≥0∞ × ℝ) → ℝ :=
  mppMarkMapOf fun n => quantileTransport ν (mppFactorParam φ n)

variable (ν φ) in
/-- The inverse of `mppQuantileMarkMap`, given by `g*ₙ(y, t, w) = Q_{μ'_{y,t}}(F_{ν'}(w))`. -/
noncomputable def mppQuantileMarkMapInv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × ℝ) × (ℝ≥0∞ × ℝ) → ℝ :=
  mppMarkMapOf fun n => quantileTransportInv ν (mppFactorParam φ n)

theorem measurable_mppQuantileMarkMap [IsFiniteMeasure ν] (hφ : ∀ n, Measurable (φ n))
    (n : ℕ) : Measurable (mppQuantileMarkMap ν φ n) :=
  measurable_mppMarkMapOf (fun n => measurable_quantileTransport (measurable_mppFactorParam hφ n)) n

/-- **Construction `r⁻¹ ∘ γ^ρ_φ` on real marks**, for a finite atomless `ν`
and the mass condition `∫ φₙ(y, t, z) ν(dz) = ν(ℝ)` for `t > Tₙ`. -/
theorem isMPPGirsanovMarkChange_mppQuantileMarkMap [IsFiniteMeasure ν] [NullSingletonClass ν]
    (hφ : ∀ n, Measurable (φ n))
    (hmass : ∀ n y t, (y (Fin.last n)).1 < t → ∫⁻ z, φ n (y, (t, z)) ∂ν = ν univ) :
    IsMPPGirsanovMarkChange ν φ (mppQuantileMarkMap ν φ) :=
  isMPPGirsanovMarkChange_mppMarkMapOf hφ
    (fun n => measurable_quantileTransport (measurable_mppFactorParam hφ n))
    fun n y t ht _ => map_withDensity_quantileTransport (a := (y, t)) (hmass n y t ht)

theorem measurable_mppQuantileMarkMapInv [IsFiniteMeasure ν] (hφ : ∀ n, Measurable (φ n))
    (hν : ν ≠ 0) (hmono : StrictMono (cdf ((ν univ)⁻¹ • ν)))
    (hmass : ∀ n y t, ∫⁻ z, φ n (y, (t, z)) ∂ν = ν univ) (n : ℕ) :
    Measurable (mppQuantileMarkMapInv ν φ n) :=
  measurable_mppMarkMapOf (fun n => measurable_quantileTransportInv
    (measurable_mppFactorParam hφ n) hν hmono fun a => hmass n a.1 a.2) n

/-- **The left inverse of the constructed change of marks**: if the cumulative distribution function
of `ν` is strictly increasing and `φ > 0`, then `g*ₙ(y, t, gₙ(y, t, z)) = z`. -/
theorem mppQuantileMarkMapInv_mppQuantileMarkMap [IsFiniteMeasure ν] [NullSingletonClass ν]
    (hφ : ∀ n, Measurable (φ n)) (hν : ν ≠ 0) (hmono : StrictMono (cdf ((ν univ)⁻¹ • ν)))
    (hmass : ∀ n y t, ∫⁻ z, φ n (y, (t, z)) ∂ν = ν univ) (hφ0 : ∀ n x, φ n x ≠ 0) (n : ℕ)
    (y : Fin (n + 1) → ℝ≥0∞ × ℝ) (q : ℝ≥0∞ × ℝ) :
    mppQuantileMarkMapInv ν φ n (y, (q.1, mppQuantileMarkMap ν φ n (y, q))) = q.2 := by
  obtain ⟨t, z⟩ := q
  by_cases ht : t = ⊤
  · subst ht
    simp only [mppQuantileMarkMapInv, mppQuantileMarkMap, mppMarkMapOf_top]
  · simp only [mppQuantileMarkMapInv, mppQuantileMarkMap, mppMarkMapOf, ht, ite_false]
    exact quantileTransportInv_quantileTransport (measurable_mppFactorParam hφ n) hν hmono
      (a := (y, t)) (hmass n y t) (fun x => hφ0 n _) z

/-- **Quasi-invariance for the constructed change of marks.** Let `P` be the Poisson process with
finite atomless mark intensity `ν` on `ℝ` whose cumulative distribution function is strictly
increasing, and `0 < φ < ∞` a measurable random predictable factor with the mass condition.
Under `P` the process `Γ_φ` with marks changed by `γ_φ = r⁻¹ ∘ γ^ρ_φ` has the law with
compensator `φ†(t, z) dt ν(dz)`, `φ† = 1 / φ(γ*_φ)`. -/
theorem map_markChangePath_mppLaw_poissonMPPKernel_quantile [IsFiniteMeasure ν]
    [NullSingletonClass ν] (z₀ : ℝ) (hφ : ∀ n, Measurable (φ n)) (hφ0 : ∀ n x, φ n x ≠ 0)
    (hφt : ∀ n x, φ n x ≠ ⊤) (hν : ν ≠ 0) (hmono : StrictMono (cdf ((ν univ)⁻¹ • ν)))
    (hmass : ∀ n y t, ∫⁻ z, φ n (y, (t, z)) ∂ν = ν univ) {μ₀ : Measure (ℝ≥0∞ × ℝ)}
    [IsProbabilityMeasure μ₀] :
    letI := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n)
      (measurable_mppGirsanovDagger hφ (measurable_mppQuantileMarkMapInv hφ hν hmono hmass) n)
      fun y' => girsanovAdmissible_poissonNextKernel_of_eq_map z₀
        (measurable_fst.prodMk ((measurable_mppQuantileMarkMap hφ n).comp
          measurable_prodMk_left)) (fun _ => rfl)
        (IsMPPGirsanovMarkChange.map_eq_withDensity_dagger
          (isMPPGirsanovMarkChange_mppQuantileMarkMap hφ fun n y t _ => hmass n y t) hφ hφ0 hφt
          (measurable_mppQuantileMarkMap hφ) (measurable_mppQuantileMarkMapInv hφ hν hmono hmass)
          (mppQuantileMarkMapInv_mppQuantileMarkMap hφ hν hmono hmass hφ0) n y')
    (mppLaw (poissonMPPKernel ν z₀) μ₀).map (markChangePath (mppQuantileMarkMap ν φ)) =
      mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n)
        (mppGirsanovDagger φ (mppQuantileMarkMapInv ν φ) n)) μ₀ :=
  IsMPPGirsanovMarkChange.map_markChangePath_mppLaw_poissonMPPKernel
    (isMPPGirsanovMarkChange_mppQuantileMarkMap hφ fun n y t _ => hmass n y t) z₀ hφ hφ0 hφt
    (measurable_mppQuantileMarkMap hφ) (measurable_mppQuantileMarkMapInv hφ hν hmono hmass)
    (mppQuantileMarkMapInv_mppQuantileMarkMap hφ hν hmono hmass hφ0)
    fun n y => mppMarkMapOf_top _ n y z₀

/-- **The constructed change of marks keeps the natural filtration** (the invertibility of
`Γ_φ`, filtration form): for marked points `(Tₙ, Zₙ)` with
increasing times, if the cumulative distribution function of `ν` is strictly increasing and
`φ > 0` satisfies the mass condition, the process with marks changed by `γ_φ = r⁻¹ ∘ γ^ρ_φ` has
the same natural filtration, `𝓕^{Γ_φ}_t = 𝓕^N_t` for every `t`. -/
theorem mppFiltration_markChange_mppQuantileMarkMap [IsFiniteMeasure ν] [NullSingletonClass ν]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤) (hφ : ∀ n, Measurable (φ n))
    (hν : ν ≠ 0) (hmono : StrictMono (cdf ((ν univ)⁻¹ • ν)))
    (hmass : ∀ n y t, ∫⁻ z, φ n (y, (t, z)) ∂ν = ν univ) (hφ0 : ∀ n x, φ n x ≠ 0)
    (t : ℝ≥0∞) :
    mppFiltration hT (measurable_markChange hT hZ (measurable_mppQuantileMarkMap (ν := ν) hφ)) t =
      mppFiltration hT hZ t :=
  mppFiltration_markChange_eq_of_leftInverse hT hZ hinc (measurable_mppQuantileMarkMap hφ)
    (measurable_mppQuantileMarkMapInv hφ hν hmono hmass)
    (fun n y s z => mppQuantileMarkMapInv_mppQuantileMarkMap hφ hν hmono hmass hφ0 n y (s, z)) t

end Real

end ProbabilityTheory.MarkedPointProcess
