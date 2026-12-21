/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessQuasiInvariance
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovPoissonFiltration

/-!
# Girsanov changes of marks with a random predictable factor

Let `ν` be a finite mark intensity and `φₙ(Yₙ, t, z) > 0` a random predictable factor of the
Poisson process, written with the history `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}` as everywhere in the marked
point process files. A Girsanov change of marks is a predictable change of marks
`γ_φ(t, z) = (t, gₙ(Yₙ, t, z))` on `(Tₙ, Tₙ₊₁]` which sends the measure `φ ds ν(dz)` to
`ds ν(dz)`. On a general mark space it is defined by this transport property, stated with the hazard
`1{Tₙ < t} dt ν(dz)` of the Poisson kernels (`IsMPPGirsanovMarkChange`). Two consequences:

* the mass condition: on every time set `A`,
  `∫_{A × E} φₙ(y, ·) 1{Tₙ < t} dt ν(dz) = ∫_{A × E} 1{Tₙ < t} dt ν(dz)`
  (`IsMPPGirsanovMarkChange.setLIntegral_prod_univ`); for `A = (a, b]` with `a ≥ Tₙ` this is
  `∫_a^b ∫ φₙ(y, t, z) ν(dz) dt = (b - a) ν(E)`;
* if `gₙ(y, t, ·)` has a left inverse `g*ₙ(y, t, ·)`, jointly measurable, the factor
  `φ†(t, z) = 1 / φ(t, γ*_φ(t, z))` is a function of the history `Y'ₙ` of the changed process
  (`mppGirsanovDagger`: `φ†` is predictable for the filtration of `Γ_φ`), it
  agrees with `1 / φ(ω, t, γ*(t, z))` along the changed path
  (`mppPredFactor_mppGirsanovDagger_markChangePath`), and it is a Girsanov factor for the changed
  process: `γ_φ` sends `ds ν(dz)` to `φ† ds ν(dz)`
  (`IsMPPGirsanovMarkChange.map_eq_withDensity_dagger`). Hence, by the
  quasi-invariance theorem, under the Poisson law the changed
  process `Γ_φ` has the law with compensator `φ†(t, z) dt ν(dz)`
  (`IsMPPGirsanovMarkChange.map_markChangePath_mppLaw_poissonMPPKernel`, with a random
  predictable factor).

"Predictable" is meant in the history form of Jacod (1975): on `(Tₙ, Tₙ₊₁]` a measurable function
of `(Yₙ, t, z)`. That every predictable function has this form is
`exists_measurable_eq_of_measurable_predictable`; the converse (measurability of such functions
for Mathlib's predictable σ-algebra) is not formalised here.

## Main results

* `IsPoissonGirsanovTransform`, `IsPoissonGirsanovTransform.map_withDensity`: a measurable map
  pushing `φΛ` onto `Λ`, and the change of variables through it.
* `IsMPPGirsanovMarkChange`: Girsanov changes of marks, measure form, random predictable factor.
* `IsMPPGirsanovMarkChange.setLIntegral_prod_univ`: the mass condition.
* `mppGirsanovDagger`, `measurable_mppGirsanovDagger`,
  `mppPredFactor_mppGirsanovDagger_markChangePath`: the dual factor is predictable.
* `IsMPPGirsanovMarkChange.map_eq_withDensity_dagger`: the dual factor is a Girsanov factor.
* `IsMPPGirsanovMarkChange.map_markChangePath_mppLaw_poissonMPPKernel`: the changed Poisson
  process is the Girsanov–Poisson process with the random predictable factor `φ†`.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Changes of points that carry a weighted intensity onto the intensity -/

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- `γ` is a Girsanov transform for the factor `φ` and the intensity `Λ` when it is measurable and
pushes `φΛ` onto `Λ`. On `ℝ₊` with `Λ = ρ(u) du` this is the Jacobian identity
`γ'(u) = φ(u) ρ(u) / ρ(γ(u))`. -/
def IsPoissonGirsanovTransform (Λ : Measure X) (φ : X → ℝ≥0∞) (γ : X → X) : Prop :=
  Measurable γ ∧ (Λ.withDensity φ).map γ = Λ

/-- The dual factor `φ† = 1 / φ(γ*)`. -/
noncomputable def girsanovDaggerFun (φ : X → ℝ≥0∞) (γstar : X → X) (u : X) : ℝ≥0∞ :=
  (φ (γstar u))⁻¹

/-- The dual factor is measurable. -/
theorem measurable_girsanovDaggerFun {φ : X → ℝ≥0∞} {γstar : X → X} (hφ : Measurable φ)
    (hγs : Measurable γstar) : Measurable (girsanovDaggerFun φ γstar) :=
  (hφ.comp hγs).inv

omit [MeasurableSpace X] in
/-- Along `γ`, the dual factor is the inverse of the factor. -/
theorem girsanovDaggerFun_comp {φ : X → ℝ≥0∞} {γ γstar : X → X}
    (hleft : ∀ z, γstar (γ z) = z) (z : X) : girsanovDaggerFun φ γstar (γ z) = (φ z)⁻¹ := by
  rw [girsanovDaggerFun, hleft]

namespace IsPoissonGirsanovTransform

variable {Λ : Measure X} {φ : X → ℝ≥0∞} {γ : X → X}

/-- Change of variables through a Girsanov transform with a left inverse `γ*`:
`∫ g(γ z) f(z) Λ(dz) = ∫ g(u) f(γ* u) φ†(u) Λ(du)`. -/
theorem lintegral_comp_mul (h : IsPoissonGirsanovTransform Λ φ γ) (hφ : Measurable φ)
    (hφ0 : ∀ x, φ x ≠ 0) (hφt : ∀ x, φ x ≠ ∞) {γstar : X → X} (hγs : Measurable γstar)
    (hleft : ∀ z, γstar (γ z) = z) {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ z, g (γ z) * f z ∂Λ = ∫⁻ u, g u * (f (γstar u) * girsanovDaggerFun φ γstar u) ∂Λ := by
  have hm : Measurable fun u => g u * (f (γstar u) * girsanovDaggerFun φ γstar u) :=
    hg.mul ((hf.comp hγs).mul (measurable_girsanovDaggerFun hφ hγs))
  have hm' : Measurable fun a => g (γ a) * (f (γstar (γ a)) * girsanovDaggerFun φ γstar (γ a)) :=
    hm.comp h.1
  conv_rhs => rw [← h.2]
  rw [lintegral_map hm h.1, lintegral_withDensity_eq_lintegral_mul _ hφ hm']
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, hleft, girsanovDaggerFun_comp hleft]
  rw [mul_comm (φ z), mul_assoc, mul_assoc, ENNReal.inv_mul_cancel (hφ0 z) (hφt z), mul_one]

/-- Change of variables through a Girsanov transform, measure form:
`γ_# (fΛ) = (f(γ*) φ†) Λ`. -/
theorem map_withDensity (h : IsPoissonGirsanovTransform Λ φ γ) (hφ : Measurable φ)
    (hφ0 : ∀ x, φ x ≠ 0) (hφt : ∀ x, φ x ≠ ∞) {γstar : X → X} (hγs : Measurable γstar)
    (hleft : ∀ z, γstar (γ z) = z) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (Λ.withDensity f).map γ =
      Λ.withDensity fun u => f (γstar u) * girsanovDaggerFun φ γstar u := by
  ext A hA
  rw [Measure.map_apply h.1 hA, withDensity_apply _ (h.1 hA), withDensity_apply _ hA,
    ← lintegral_indicator (h.1 hA), ← lintegral_indicator hA]
  have := h.lintegral_comp_mul hφ hφ0 hφt hγs hleft hf (measurable_one.indicator hA)
  calc ∫⁻ z, (γ ⁻¹' A).indicator f z ∂Λ = ∫⁻ z, A.indicator 1 (γ z) * f z ∂Λ :=
        lintegral_congr fun z => by by_cases hz : γ z ∈ A <;> simp [hz]
    _ = ∫⁻ u, A.indicator 1 u * (f (γstar u) * girsanovDaggerFun φ γstar u) ∂Λ := this
    _ = _ := lintegral_congr fun u => by by_cases hu : u ∈ A <;> simp [hu]

end IsPoissonGirsanovTransform

end MeasureTheory.Measure

namespace ProbabilityTheory.MarkedPointProcess

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}
  {φ : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}
  {g ginv : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → E}

omit [MeasurableSpace E] in
/-- The inverse change of marks keeps the last time of a history. -/
theorem markChangeHistInv_last_fst (n : ℕ) (y : Fin (n + 1) → ℝ≥0∞ × E) :
    (markChangeHistInv ginv n y (Fin.last n)).1 = (y (Fin.last n)).1 := by
  cases n with
  | zero => rfl
  | succ n => simp [markChangeHistInv]

variable (ν φ g) in
/-- **Girsanov change of marks with a random predictable factor** (measure form): on each stratum,
the mark map `γₙ(t, z) = (t, gₙ(y, t, z))` sends `φₙ(y, t, z) 1{Tₙ < t} dt ν(dz)` to
`1{Tₙ < t} dt ν(dz)`, where `Tₙ` is the last time of the history `y`. -/
def IsMPPGirsanovMarkChange : Prop :=
  ∀ n (y : Fin (n + 1) → ℝ≥0∞ × E),
    ((poissonHazard ν (y (Fin.last n)).1).withDensity fun q => φ n (y, q)).map
      (fun q => (q.1, g n (y, q))) = poissonHazard ν (y (Fin.last n)).1

/-- **The mass condition**: a Girsanov change of
marks keeps the mass of every time set, `∫_{A × E} φₙ(y, ·) dLₙ = Lₙ(A × E)` with
`Lₙ = 1{Tₙ < t} dt ν(dz)`. -/
theorem IsMPPGirsanovMarkChange.setLIntegral_prod_univ (h : IsMPPGirsanovMarkChange ν φ g)
    (hg : ∀ n, Measurable (g n)) (n : ℕ) (y : Fin (n + 1) → ℝ≥0∞ × E) {A : Set ℝ≥0∞}
    (hA : MeasurableSet A) :
    ∫⁻ q in A ×ˢ univ, φ n (y, q) ∂poissonHazard ν (y (Fin.last n)).1 =
      poissonHazard ν (y (Fin.last n)).1 (A ×ˢ univ) := by
  have hm : Measurable fun q : ℝ≥0∞ × E => (q.1, g n (y, q)) :=
    measurable_fst.prodMk ((hg n).comp measurable_prodMk_left)
  rw [← withDensity_apply _ (hA.prod MeasurableSet.univ)]
  conv_rhs => rw [← h n y]
  rw [Measure.map_apply hm (hA.prod MeasurableSet.univ)]
  congr 1

variable (φ ginv) in
/-- **The dual factor** `φ† = 1 / φ(γ*)` as a function of the history `y'` of the changed process:
with `y = markChangeHistInv g* n y'` the old history,
`φ†ₙ(y', t, z) = 1 / φₙ(y, t, g*ₙ(y, t, z))`. -/
noncomputable def mppGirsanovDagger (n : ℕ) (x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E)) :
    ℝ≥0∞ :=
  (φ n (markChangeHistInv ginv n x.1, (x.2.1, ginv n (markChangeHistInv ginv n x.1, x.2))))⁻¹

/-- The dual factor is measurable in the new history and the point. -/
theorem measurable_mppGirsanovDagger (hφ : ∀ n, Measurable (φ n))
    (hginv : ∀ n, Measurable (ginv n)) (n : ℕ) : Measurable (mppGirsanovDagger φ ginv n) := by
  have hY : Measurable fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
      markChangeHistInv ginv n x.1 := (measurable_markChangeHistInv hginv n).comp measurable_fst
  exact ((hφ n).comp (hY.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((hginv n).comp (hY.prodMk measurable_snd))))).inv

omit [MeasurableSpace E] in
/-- **The dual factor along the changed path.** On the canonical space, the predictable factor
process of `φ†` evaluated on the changed path `Γ(ω)` is `1 / φ(ω, t, γ*(t, z))`: on the stratum
`(Tₖ, Tₖ₊₁]` it is `1 / φₖ(Yₖ(ω), t, g*ₖ(Yₖ(ω), t, z))`. So `φ†` is a predictable factor of the
changed process, computed from the original one through `γ*`. -/
theorem mppPredFactor_mppGirsanovDagger_markChangePath
    (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2) (ω : ℕ → ℝ≥0∞ × E)
    (p : ℝ≥0∞ × E) :
    mppPredFactor (mppGirsanovDagger φ ginv) (markChangePath g ω) p =
      (φ (mppIndex seqTime ω p.1) (mppHist seqTime seqMark (mppIndex seqTime ω p.1) ω,
        (p.1, ginv (mppIndex seqTime ω p.1)
          (mppHist seqTime seqMark (mppIndex seqTime ω p.1) ω, p))))⁻¹ := by
  rw [mppPredFactor, mppGirsanovDagger, mppHist_markChangePath,
    markChangeHistInv_markChangeHist hleft]
  rfl

/-- **`φ†` is a Girsanov factor for the changed process.** If `φ` is positive and
finite and `gₙ(y, t, ·)` has a measurable left inverse `g*ₙ(y, t, ·)`, then for every new history
`y'`, the mark map `γₙ` of the old history `y = markChangeHistInv g* n y'` sends
`1{Tₙ < t} dt ν(dz)` to `φ†ₙ(y', t, z) 1{Tₙ < t} dt ν(dz)`. -/
theorem IsMPPGirsanovMarkChange.map_eq_withDensity_dagger (h : IsMPPGirsanovMarkChange ν φ g)
    (hφ : ∀ n, Measurable (φ n)) (hφ0 : ∀ n x, φ n x ≠ 0) (hφt : ∀ n x, φ n x ≠ ⊤)
    (hg : ∀ n, Measurable (g n)) (hginv : ∀ n, Measurable (ginv n))
    (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2) (n : ℕ)
    (y' : Fin (n + 1) → ℝ≥0∞ × E) :
    (poissonHazard ν (y' (Fin.last n)).1).map
        (fun q => (q.1, g n (markChangeHistInv ginv n y', q))) =
      (poissonHazard ν (y' (Fin.last n)).1).withDensity
        fun q => mppGirsanovDagger φ ginv n (y', q) := by
  set y := markChangeHistInv ginv n y' with hy
  have hs : (y (Fin.last n)).1 = (y' (Fin.last n)).1 := markChangeHistInv_last_fst n y'
  have hγ : Measurable fun q : ℝ≥0∞ × E => (q.1, g n (y, q)) :=
    measurable_fst.prodMk ((hg n).comp measurable_prodMk_left)
  have hγs : Measurable fun q : ℝ≥0∞ × E => (q.1, ginv n (y, q)) :=
    measurable_fst.prodMk ((hginv n).comp measurable_prodMk_left)
  have hT : Measure.IsPoissonGirsanovTransform (poissonHazard ν (y' (Fin.last n)).1)
      (fun q => φ n (y, q)) (fun q => (q.1, g n (y, q))) := ⟨hγ, hs ▸ h n y⟩
  have := hT.map_withDensity ((hφ n).comp measurable_prodMk_left) (fun q => hφ0 n _)
    (fun q => hφt n _) hγs (fun q => Prod.ext rfl (hleft n y q)) measurable_one
  simp only [Pi.one_apply, one_mul, withDensity_one] at this
  rw [this]
  rfl

/-- **Quasi-invariance for a Girsanov change of marks with a random predictable factor.** Let `P` be
the Poisson process with finite mark intensity `ν`, `γ_φ` a Girsanov change of marks for the
random predictable factor `0 < φ < ∞`, with a measurable left inverse and keeping the mark `z₀`
at `t = ∞`. Under `P` the changed process `Γ_φ` has the law with compensator
`φ†(t, z) dt ν(dz)`, where `φ† = mppGirsanovDagger φ g*` is predictable for the changed
process. -/
theorem IsMPPGirsanovMarkChange.map_markChangePath_mppLaw_poissonMPPKernel [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (h : IsMPPGirsanovMarkChange ν φ g) (z₀ : E)
    (hφ : ∀ n, Measurable (φ n)) (hφ0 : ∀ n x, φ n x ≠ 0) (hφt : ∀ n x, φ n x ≠ ⊤)
    (hg : ∀ n, Measurable (g n)) (hginv : ∀ n, Measurable (ginv n))
    (hleft : ∀ n y q, ginv n (y, (q.1, g n (y, q))) = q.2)
    (hgtop : ∀ n y, g n (y, (⊤, z₀)) = z₀) {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] :
    letI := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n)
      (measurable_mppGirsanovDagger hφ hginv n)
      fun y' => girsanovAdmissible_poissonNextKernel_of_eq_map z₀
        (measurable_fst.prodMk ((hg n).comp measurable_prodMk_left)) (fun _ => rfl)
        (h.map_eq_withDensity_dagger hφ hφ0 hφt hg hginv hleft n y')
    (mppLaw (poissonMPPKernel ν z₀) μ₀).map (markChangePath g) =
      mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (mppGirsanovDagger φ ginv n))
        μ₀ :=
  MarkedPointProcess.map_markChangePath_mppLaw_poissonMPPKernel ν z₀
    (measurable_mppGirsanovDagger hφ hginv) hg
    hleft (h.map_eq_withDensity_dagger hφ hφ0 hφt hg hginv hleft) hgtop

end ProbabilityTheory.MarkedPointProcess
