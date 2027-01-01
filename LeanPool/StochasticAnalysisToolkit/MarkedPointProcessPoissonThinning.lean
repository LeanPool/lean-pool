/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessCompensatedIntegral

/-!
# Thinning a Poisson random measure: intensities and strong solutions

A random measure with a given predictable intensity `ψ(t, ω, z) dt ν(dz)` is obtained by thinning
a random measure `M` on `ℝ≥0 × E × ℝ≥0` of intensity `dt ⊗ ν ⊗ du` (a Poisson random measure, say):
`ξ(dt, dz) = ∫ 1{u < ψ(t, z)} M(dt, dz, du)` (the Poisson embedding of Lewis–Shedler and
Brémaud–Massoulié). When `ψ = Ψ(ξ)` is a functional of the past of `ξ`, this is an equation for
`ξ`, solved path by path; the linear Hawkes process is its solution for a linear functional.

## Main definitions

* `configThinning π φ`, `poissonThinning M ψ`: the thinning of a configuration, of a random
  measure.
* `IsSelfExcitingFunctional π Ψ`: `Ψ(ξ)(t, z)` is measurable, monotone in `ξ` and continuous along
  increasing limits of thinnings of `π`.
* `thinningPicard π Ψ k`, `thinningSolution π Ψ`: the Picard iterates `φ₀ = 0`,
  `φₖ₊₁ = Ψ(thin π φₖ)` and the solution `thin π (⨆ₖ φₖ)`.
* `IsPredictableThinningFunctional ℱ M Ψ`: `Ψ` maps thinnings of `M` by predictable fields to
  predictable fields.
* `linearHawkesFunctional μ₀ g`, `Ψ(ξ)(t, z) = μ₀(z) + ∫ g((t, z), ·) dξ`, and `hawkesKernel h`,
  `g((t, z), (s, z')) = 1{s < t} h(t - s, z, z')`.

## Main results

* **The thinned measure has the intensity `ψ`**:
  `HasRandomMeasureIntensity.lintegral_poissonThinning` (the compensator identity, for `M` of
  intensity `1` with respect to `ν ⊗ du` in any filtration and `ψ` predictable),
  `HasRandomMeasureIntensity.hasRandomMeasureIntensity_poissonThinning` (form (D), the
  thinning being adapted, `measurable_poissonThinning_apply_Iic_prod`),
  `IsPoissonRandomMeasure.hasRandomMeasureIntensity_poissonThinning` (Poisson `M`, its natural
  filtration).
* **The thinning equation, path by path**: `IsSelfExcitingFunctional.thinningSolution_eq`
  (`ξ = thin π (Ψ ξ)`), `IsSelfExcitingFunctional.thinningSolution_le` (the smallest solution),
  `IsSelfExcitingFunctional.apply_thinningSolution`.
* **Strong solutions and their intensity**:
  `HasRandomMeasureIntensity.hasRandomMeasureIntensity_thinningSolution`, the solution driven by
  `M` is adapted to the filtration of `M` and has the self-exciting intensity `Ψ(ξ)`.
* **Hawkes processes**: `isSelfExcitingFunctional_linearHawkesFunctional`,
  `isPredictableThinningFunctional_linearHawkesFunctional` (for a causal kernel), and
  `IsPoissonRandomMeasure.hasRandomMeasureIntensity_thinningSolution_hawkes`: the linear Hawkes
  process is the strong solution of `ξ = ∫ 1{u < μ₀(z) + ∫_{[0, t) × E} h(t - s, z, z') ξ(ds, dz')}
  M(dt, dz, du)` with `M` Poisson, and has the Hawkes intensity in the natural filtration of `M`.
* Tools: `lintegral_configThinning_iSup`, `nnvolume_setOf_coe_lt`,
  `exists_isSFiniteKernel_eq_restrict_Iic_prod`, `measurableSet_predictable_inter_lt` and
  `measurable_predictable_indicator_lt` (after a time `a`, `𝓑 ⊗ 𝓕_a ⊗ 𝓔` is predictable),
  `lintegral_eq_iSup_dense_lt` (a causal integral is the supremum of its truncations at the
  points of a countable dense set), `sigmaFinite_of_Iic_prod_ne_top`.

## Proof

The compensator identity of `M`, applied to the predictable integrand `H(t, z) 1{u < ψ(t, z)}`,
integrates `u` out: `∫ 1{u < ψ} du = ψ`. Path by path, the Picard iterates increase (`Ψ` is
monotone and `φ₀ = 0`); `u < ⨆ₖ φₖ` iff `u < φₖ` for some `k`, so the thinning by `⨆ₖ φₖ` is the
increasing limit of the thinnings, and continuity of `Ψ` along these limits makes it a fixed
point; by induction every solution lies above every iterate. In the random case the iterates are
predictable by induction, hence so is their supremum. For the Hawkes functional, the integral
over `[0, t)` is the supremum over a countable dense set of `d < t` of `1{t > d}` times an
integral against `M|_{[0, d] × E × ℝ≥0}`, an `𝓕_d`-measurable s-finite kernel (path-by-path
local finiteness), and such functions are predictable.

## Conventions

* Time is `ℝ≥0` with `TauCeti.nnvolume`, `ψ` takes values in `[0, ∞]` and is unbounded, the
  filtration is any filtration in which `M` has the intensity `1` (`HasRandomMeasureIntensity` of
  `MarkedPointProcessIntensityBridge`).
  The thinning uses `u < ψ`: for `M` of intensity `dt ⊗ ν ⊗ du` the points with `u = ψ` form a null
  set, and the strict inequality makes the thinning continuous along increasing limits.
* As in `MarkedPointProcessIntensityBridge`, adaptedness needs `M` finite on `[0, t] × Aₙ`
  for every path, not almost every path (true on the canonical space of locally finite
  configurations); it is the explicit hypothesis `hfin`. Infinite activity is allowed (`ν`
  σ-finite), and `M` need not be Poisson: only its intensity is used.
* **Construction.** The construction is the monotone Picard iteration, not a recursion over the
  points: it needs no finite activity and no non-explosion, but it needs a monotone (excitatory)
  functional, continuous along increasing limits. It covers the linear Hawkes processes with
  `h ≥ 0`, not inhibitory or non-monotone functionals of the past. The solution is the smallest
  one; its uniqueness (pathwise, among non-explosive solutions) and the identification of its law
  with the Hawkes law of `MarkedPointProcessIntensityLaw`
  (`hasPredictableIntensity_mppLaw_hawkesFactor`, through the uniqueness
  `map_eq_mppLaw_girsanovKernel_of_hasPredictableIntensity`) are not proved: the latter needs the
  converse of the bridge of `MarkedPointProcessIntensityBridge`, from a random measure with an
  intensity to lean-pool's enumerated points `(Tₙ, Zₙ)`.
* The thinning is driven by `M` on `ℝ≥0 × E × ℝ≥0`: the solution is adapted to `𝓕^M`, not to
  the natural filtration of the thinned points alone.

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, Springer (1979),
  doi:10.1007/BFb0064907, Chapter III, §3c (compensators of integer-valued random measures).
* P. A. W. Lewis and G. S. Shedler, *Simulation of nonhomogeneous Poisson processes by thinning*,
  Naval Research Logistics Quarterly 26 (1979), 403–413, doi:10.1002/nav.3800260304.
* P. Brémaud and L. Massoulié, *Stability of nonlinear Hawkes processes*, Annals of Probability
  24 (1996), 1563–1588, doi:10.1214/aop/1065725193 (the Poisson embedding of Hawkes processes).
* A. G. Hawkes and D. Oakes, *A cluster process representation of a self-exciting process*,
  J. Appl. Probab. 11 (1974), 493–503, doi:10.2307/3212693.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti
open TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

/-! ### Thinning a configuration -/

section Config

variable {E : Type*} [MeasurableSpace E]

/-- The points `(t, z, u)` under the graph of `φ`: `u < φ(t, z)`. -/
def underGraph (φ : ℝ≥0 × E → ℝ≥0∞) : Set (ℝ≥0 × (E × ℝ≥0)) :=
  {p | (p.2.2 : ℝ≥0∞) < φ (p.1, p.2.1)}

/-- The projection `(t, z, u) ↦ (t, z)`. -/
def dropLevel (p : ℝ≥0 × (E × ℝ≥0)) : ℝ≥0 × E := (p.1, p.2.1)

/-- **The thinning of a configuration** `π` of `ℝ≥0 × E × ℝ≥0` by `φ ≥ 0`: the points
`(t, z, u)` of `π` with `u < φ(t, z)`, projected on `(t, z)`,
`ξ(dt, dz) = ∫ 1{u < φ(t, z)} π(dt, dz, du)`. -/
noncomputable def configThinning (π : Measure (ℝ≥0 × (E × ℝ≥0))) (φ : ℝ≥0 × E → ℝ≥0∞) :
    Measure (ℝ≥0 × E) :=
  (π.restrict (underGraph φ)).map dropLevel

theorem measurable_dropLevel : Measurable (dropLevel (E := E)) :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

theorem measurableSet_underGraph {φ : ℝ≥0 × E → ℝ≥0∞} (hφ : Measurable φ) :
    MeasurableSet (underGraph φ) :=
  measurableSet_lt (measurable_coe_nnreal_ennreal.comp (measurable_snd.comp measurable_snd))
    (hφ.comp measurable_dropLevel)

variable {π : Measure (ℝ≥0 × (E × ℝ≥0))} {φ φ' : ℝ≥0 × E → ℝ≥0∞}

theorem lintegral_configThinning (hφ : Measurable φ) {f : ℝ≥0 × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂configThinning π φ =
      ∫⁻ p, (underGraph φ).indicator (fun p => f (dropLevel p)) p ∂π := by
  rw [configThinning, lintegral_map hf measurable_dropLevel,
    lintegral_indicator (measurableSet_underGraph hφ)]

theorem configThinning_apply {s : Set (ℝ≥0 × E)} (hs : MeasurableSet s) :
    configThinning π φ s = π (underGraph φ ∩ dropLevel ⁻¹' s) := by
  rw [configThinning, Measure.map_apply measurable_dropLevel hs,
    Measure.restrict_apply (measurable_dropLevel hs), inter_comm]

/-- Thinning is monotone in the threshold. -/
theorem configThinning_mono (h : φ ≤ φ') : configThinning π φ ≤ configThinning π φ' :=
  Measure.map_mono (Measure.restrict_mono (fun _ hp => lt_of_lt_of_le hp (h _)) le_rfl)
    measurable_dropLevel

instance [SFinite π] : SFinite (configThinning π φ) := by
  unfold configThinning
  infer_instance

@[simp]
theorem configThinning_zero : configThinning π 0 = 0 := by
  have : underGraph (0 : ℝ≥0 × E → ℝ≥0∞) = ∅ := by
    ext p
    simp [underGraph]
  simp [configThinning, this]

/-- **Thinning by an increasing limit**: `∫ f d(thin π (⨆ₖ φₖ)) = ⨆ₖ ∫ f d(thin π φₖ)`, since
`u < ⨆ₖ φₖ` iff `u < φₖ` for some `k`. -/
theorem lintegral_configThinning_iSup {φ : ℕ → ℝ≥0 × E → ℝ≥0∞} (hφ : ∀ k, Measurable (φ k))
    (hmono : Monotone φ) {f : ℝ≥0 × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂configThinning π (⨆ k, φ k) = ⨆ k, ∫⁻ x, f x ∂configThinning π (φ k) := by
  have hφs : Measurable (⨆ k, φ k) := by
    have : (⨆ k, φ k) = fun x => ⨆ k, φ k x := by
      funext x
      exact iSup_apply
    rw [this]
    exact Measurable.iSup hφ
  simp_rw [lintegral_configThinning (hφ _) hf, lintegral_configThinning hφs hf]
  rw [← lintegral_iSup (f := fun k p => (underGraph (φ k)).indicator (fun p => f (dropLevel p)) p)
    (fun k => (hf.comp measurable_dropLevel).indicator
    (measurableSet_underGraph (hφ k))) fun j k hjk p => indicator_le_indicator_of_subset
      (fun q hq => lt_of_lt_of_le hq (hmono hjk _)) (fun _ => zero_le) p]
  refine lintegral_congr fun p => ?_
  by_cases hp : p ∈ underGraph (⨆ k, φ k)
  · have hp' : (p.2.2 : ℝ≥0∞) < ⨆ k, φ k (p.1, p.2.1) := by
      simpa [underGraph, iSup_apply] using hp
    obtain ⟨k, hk⟩ := lt_iSup_iff.1 hp'
    rw [indicator_of_mem hp]
    refine le_antisymm (le_iSup_of_le k ?_) (iSup_le fun j => indicator_le_self _ _ _)
    rw [indicator_of_mem (show p ∈ underGraph (φ k) from hk)]
  · rw [indicator_of_notMem hp]
    refine (iSup_eq_bot.2 fun k => indicator_of_notMem (fun hk => hp ?_) _).symm
    exact lt_of_lt_of_le hk (le_iSup (fun j => φ j (p.1, p.2.1)) k |>.trans_eq
      (iSup_apply (f := φ) (a := (p.1, p.2.1))).symm)

end Config

/-! ### Thinning a random measure: the intensity -/

section Random

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {M : Ω → Measure (ℝ≥0 × (E × ℝ≥0))} {ν : Measure E}
  {ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞}

/-- **The thinning of a random measure by a random field** (Poisson embedding):
`ξ(ω)(dt, dz) = ∫ 1{u < ψ(t, ω, z)} M(ω)(dt, dz, du)`. -/
noncomputable def poissonThinning (M : Ω → Measure (ℝ≥0 × (E × ℝ≥0)))
    (ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞) (ω : Ω) : Measure (ℝ≥0 × E) :=
  configThinning (M ω) fun x => ψ ((x.1, ω), x.2)

/-- The Lebesgue measure of `{u : u < c}` is `c`, also for `c = ∞`. -/
theorem nnvolume_setOf_coe_lt (c : ℝ≥0∞) : nnvolume {u : ℝ≥0 | (u : ℝ≥0∞) < c} = c := by
  induction c using ENNReal.recTopCoe with
  | top => simpa using nnvolume_setOf_coe_le ⊤
  | coe r =>
    have e : {u : ℝ≥0 | (u : ℝ≥0∞) < r} = Ico 0 r := by
      ext u
      simp
    rw [e, nnvolume_Ico, tsub_zero]

/-- **The compensator identity of a thinning**: if `M` has the intensity `1` with respect to
`ν ⊗ du` (form (D)), then for predictable `ψ, H ≥ 0`,
`E ∫ H dξ = E ∫∫ H ψ dt ν(dz)`: the thinned measure `ξ` has the compensator `ψ(t, ω, z) dt ν(dz)`.
-/
theorem HasRandomMeasureIntensity.lintegral_poissonThinning [SFinite ν]
    (h : HasRandomMeasureIntensity P ℱ M (ν.prod nnvolume) 1)
    (hψ : Measurable[ℱ.predictable.prod inferInstance] ψ) {H : (ℝ≥0 × Ω) × E → ℝ≥0∞}
    (hH : Measurable[ℱ.predictable.prod inferInstance] H) :
    ∫⁻ ω, ∫⁻ x, H ((x.1, ω), x.2) ∂poissonThinning M ψ ω ∂P =
      ∫⁻ ω, ∫⁻ x, H ((x.1, ω), x.2) * ψ ((x.1, ω), x.2) ∂(nnvolume.prod ν) ∂P := by
  have hle := predictable_prod_le (E := E) ℱ
  have hψm : Measurable ψ := hψ.mono hle le_rfl
  have hHm : Measurable H := hH.mono hle le_rfl
  set G : (ℝ≥0 × Ω) × (E × ℝ≥0) → ℝ≥0∞ := fun y =>
    {y : (ℝ≥0 × Ω) × (E × ℝ≥0) | (y.2.2 : ℝ≥0∞) < ψ (y.1, y.2.1)}.indicator
      (fun y => H (y.1, y.2.1)) y
  have hG : Measurable[ℱ.predictable.prod inferInstance] G := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hp : Measurable fun y : (ℝ≥0 × Ω) × (E × ℝ≥0) => (y.1, y.2.1) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    exact (hH.comp hp).indicator (measurableSet_lt
      (measurable_coe_nnreal_ennreal.comp (measurable_snd.comp measurable_snd)) (hψ.comp hp))
  have hGm : Measurable G := hG.mono (predictable_prod_le (E := E × ℝ≥0) ℱ) le_rfl
  have e1 : ∀ ω, ∫⁻ x, H ((x.1, ω), x.2) ∂poissonThinning M ψ ω =
      ∫⁻ x, G ((x.1, ω), x.2) ∂M ω := fun ω => by
    rw [poissonThinning, lintegral_configThinning (φ := fun x => ψ ((x.1, ω), x.2))
      (f := fun x => H ((x.1, ω), x.2)) (hψm.comp (by fun_prop)) (hHm.comp (by fun_prop))]
    rfl
  have e2 : ∀ ω, ∫⁻ x, G ((x.1, ω), x.2) * (1 : (ℝ≥0 × Ω) × (E × ℝ≥0) → ℝ≥0∞) ((x.1, ω), x.2)
      ∂(nnvolume.prod (ν.prod nnvolume)) =
      ∫⁻ x, H ((x.1, ω), x.2) * ψ ((x.1, ω), x.2) ∂(nnvolume.prod ν) := fun ω => by
    simp only [Pi.one_apply, mul_one]
    have hG' : Measurable fun x : ℝ≥0 × (E × ℝ≥0) => G ((x.1, ω), x.2) := hGm.comp (by fun_prop)
    have hHψ : Measurable fun x : ℝ≥0 × E => H ((x.1, ω), x.2) * ψ ((x.1, ω), x.2) :=
      (hHm.comp (by fun_prop)).mul (hψm.comp (by fun_prop))
    rw [lintegral_prod _ hG'.aemeasurable, lintegral_prod _ hHψ.aemeasurable]
    refine lintegral_congr fun t => ?_
    dsimp only
    rw [lintegral_prod (f := fun q : E × ℝ≥0 => G ((t, ω), q))
      (hGm.comp (by fun_prop)).aemeasurable]
    refine lintegral_congr fun z => ?_
    have e : (fun u : ℝ≥0 => G ((t, ω), (z, u))) =
        {u : ℝ≥0 | (u : ℝ≥0∞) < ψ ((t, ω), z)}.indicator fun _ => H ((t, ω), z) := by
      funext u
      simp only [G, indicator, mem_ofPred_eq]
    rw [e, lintegral_indicator_const (measurableSet_lt measurable_coe_nnreal_ennreal
      measurable_const), nnvolume_setOf_coe_lt]
  simp_rw [e1, ← e2]
  exact h.lintegral_eq G hG

/-- An adapted random measure, finite on `[0, t] × Aₙ` path by path, is an `𝓕_t`-measurable
s-finite kernel on `[0, t]`. -/
theorem exists_isSFiniteKernel_eq_restrict_Iic_prod
    (hM : ∀ t, Measurable[ℱ t] fun ω => (M ω).restrict (Iic t ×ˢ univ)) {A : ℕ → Set (E × ℝ≥0)}
    (hA : ∀ n, MeasurableSet (A n)) (hAU : ⋃ n, A n = univ)
    (hfin : ∀ ω t n, M ω (Iic t ×ˢ A n) ≠ ∞) (t : ℝ≥0) :
    ∃ κ : @Kernel Ω (ℝ≥0 × (E × ℝ≥0)) (ℱ t) _, IsSFiniteKernel κ ∧
      ∀ ω, κ ω = (M ω).restrict (Iic t ×ˢ univ) := by
  set D : ℕ → Set (ℝ≥0 × (E × ℝ≥0)) := fun n => (Iic t ×ˢ univ)ᶜ ∪ Iic t ×ˢ A n with hDdef
  have hD : ∀ n, MeasurableSet (D n) := fun n =>
    (measurableSet_Iic.prod MeasurableSet.univ).compl.union (measurableSet_Iic.prod (hA n))
  have hDU : ⋃ n, D n = univ := by
    rw [hDdef, ← union_iUnion, ← prod_iUnion, hAU, compl_union_self]
  obtain ⟨κ, hκ, heq⟩ := exists_isSFiniteKernel_eq_of_ne_top (hM t) hD hDU
  refine ⟨κ, hκ, fun ω => heq ω fun n => ?_⟩
  rw [Measure.restrict_apply (hD n), union_inter_distrib_right, compl_inter_self, empty_union,
    prod_inter_prod, inter_self, inter_univ]
  exact hfin ω t n

/-- **The thinning is adapted** when `M` is adapted and finite on `[0, t] × Aₙ` path by path,
for a countable measurable cover `(Aₙ)` of `E × ℝ≥0`. -/
theorem measurable_poissonThinning_apply_Iic_prod
    (hM : ∀ t, Measurable[ℱ t] fun ω => (M ω).restrict (Iic t ×ˢ univ))
    (hψ : Measurable[ℱ.predictable.prod inferInstance] ψ) {A : ℕ → Set (E × ℝ≥0)}
    (hA : ∀ n, MeasurableSet (A n)) (hAU : ⋃ n, A n = univ)
    (hfin : ∀ ω t n, M ω (Iic t ×ˢ A n) ≠ ∞) (t : ℝ≥0) {B : Set E} (hB : MeasurableSet B) :
    Measurable[ℱ t] fun ω => poissonThinning M ψ ω (Iic t ×ˢ B) := by
  have hψm : Measurable ψ := hψ.mono (predictable_prod_le (E := E) ℱ) le_rfl
  obtain ⟨κ, hκ, hκeq⟩ := exists_isSFiniteKernel_eq_restrict_Iic_prod hM hA hAU hfin t
  set S : Set (Ω × (ℝ≥0 × (E × ℝ≥0))) :=
    {p | p.2.2.1 ∈ B ∧ (p.2.2.2 : ℝ≥0∞) < ψ ((min p.2.1 t, p.1), p.2.2.1)} with hSdef
  have hS : MeasurableSet[(ℱ t).prod inferInstance] S := by
    let _ : MeasurableSpace Ω := ℱ t
    have hmin := measurable_minTime_predictable (E := E) ℱ t
    have hq : Measurable fun p : Ω × (ℝ≥0 × (E × ℝ≥0)) => (p.1, (p.2.1, p.2.2.1)) := by
      fun_prop
    have hψS : Measurable fun p : Ω × (ℝ≥0 × (E × ℝ≥0)) => ψ ((min p.2.1 t, p.1), p.2.2.1) :=
      (hψ.comp hmin).comp hq
    exact ((measurable_snd.comp measurable_snd).fst hB).inter (measurableSet_lt
      (measurable_coe_nnreal_ennreal.comp (measurable_snd.comp (measurable_snd.comp
        measurable_snd))) hψS)
  have e : (fun ω => poissonThinning M ψ ω (Iic t ×ˢ B)) =
      fun ω => κ ω (Prod.mk ω ⁻¹' S) := by
    funext ω
    rw [hκeq, Measure.restrict_apply' (measurableSet_Iic.prod MeasurableSet.univ),
      poissonThinning, configThinning_apply (measurableSet_Iic.prod hB)]
    congr 1
    ext p
    simp only [underGraph, dropLevel, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_prod,
      mem_Iic, hSdef, mem_univ, and_true]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h3, by rwa [min_eq_left h2]⟩, h2⟩
    · rintro ⟨⟨h3, h1⟩, h2⟩
      exact ⟨by rwa [min_eq_left h2] at h1, h2, h3⟩
  rw [e]
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hS

/-- **The thinned measure has the intensity `ψ`** (the Poisson embedding, in form (D)): if `M`
has the intensity `1` with respect to `ν ⊗ du` in the filtration `ℱ`, is adapted and finite on
`[0, t] × Aₙ` path by path for a cover `(Aₙ)` of `E × ℝ≥0`, and `ψ ≥ 0` is `ℱ`-predictable, then
`ξ = ∫ 1{u < ψ} dM` has the intensity `ψ`: its compensator is `ψ(t, ω, z) dt ν(dz)`. -/
theorem HasRandomMeasureIntensity.hasRandomMeasureIntensity_poissonThinning [SFinite ν]
    (h : HasRandomMeasureIntensity P ℱ M (ν.prod nnvolume) 1)
    (hM : ∀ t, Measurable[ℱ t] fun ω => (M ω).restrict (Iic t ×ˢ univ))
    (hψ : Measurable[ℱ.predictable.prod inferInstance] ψ) {A : ℕ → Set (E × ℝ≥0)}
    (hA : ∀ n, MeasurableSet (A n)) (hAU : ⋃ n, A n = univ)
    (hfin : ∀ ω t n, M ω (Iic t ×ˢ A n) ≠ ∞) :
    HasRandomMeasureIntensity P ℱ (poissonThinning M ψ) ν ψ where
  measurable_apply t _ hB := measurable_poissonThinning_apply_Iic_prod hM hψ hA hAU hfin t hB
  measurable_intensity := hψ
  lintegral_eq _ hH := h.lintegral_poissonThinning hψ hH

/-- **Thinning a Poisson random measure** (Poisson embedding, natural filtration): if `M` is a
Poisson random measure on `ℝ≥0 × E × ℝ≥0` of intensity `dt ⊗ ν ⊗ du`, finite on `[0, t] × Aₙ`
path by path, and `ψ ≥ 0` is predictable for its natural filtration, then
`ξ = ∫ 1{u < ψ} dM` has the intensity `ψ` in the natural filtration of `M`. -/
theorem IsPoissonRandomMeasure.hasRandomMeasureIntensity_poissonThinning [SigmaFinite ν]
    (h : IsPoissonRandomMeasure P M (nnvolume.prod (ν.prod nnvolume)))
    {ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞}
    (hψ : Measurable[(poissonFiltration M h.measurable).predictable.prod inferInstance] ψ)
    {A : ℕ → Set (E × ℝ≥0)} (hA : ∀ n, MeasurableSet (A n)) (hAU : ⋃ n, A n = univ)
    (hfin : ∀ ω t n, M ω (Iic t ×ˢ A n) ≠ ∞) :
    HasRandomMeasureIntensity P (poissonFiltration M h.measurable) (poissonThinning M ψ) ν ψ :=
  (IsPoissonRandomMeasure.hasRandomMeasureIntensity h).hasRandomMeasureIntensity_poissonThinning
    (IsPoissonRandomMeasure.measurable_restrict_poissonFiltration h) hψ hA hAU hfin

end Random

/-! ### The thinning equation: Picard iteration, path by path -/

section Picard

variable {E : Type*} [MeasurableSpace E] {π : Measure (ℝ≥0 × (E × ℝ≥0))}
  {Ψ : Measure (ℝ≥0 × E) → ℝ≥0 × E → ℝ≥0∞}

/-- **A self-exciting intensity functional** along the thinnings of `π`: `Ψ(ξ)(t, z)` is the
intensity at `(t, z)` given the points `ξ`. It is measurable, monotone (more points, more
intensity) and continuous along increasing limits of thinnings. -/
structure IsSelfExcitingFunctional (π : Measure (ℝ≥0 × (E × ℝ≥0)))
    (Ψ : Measure (ℝ≥0 × E) → ℝ≥0 × E → ℝ≥0∞) : Prop where
  /-- the intensity of a thinning is measurable -/
  measurable : ∀ φ, Measurable φ → Measurable (Ψ (configThinning π φ))
  /-- more points give more intensity -/
  mono : ∀ ⦃φ φ' : ℝ≥0 × E → ℝ≥0∞⦄, φ ≤ φ' → Ψ (configThinning π φ) ≤ Ψ (configThinning π φ')
  /-- continuity along increasing limits -/
  iSup_eq : ∀ φ : ℕ → ℝ≥0 × E → ℝ≥0∞, (∀ k, Measurable (φ k)) → Monotone φ →
    Ψ (configThinning π (⨆ k, φ k)) = ⨆ k, Ψ (configThinning π (φ k))

/-- The Picard iterates of the thinning equation `ξ = thin π (Ψ ξ)`: `φ₀ = 0`,
`φₖ₊₁ = Ψ(thin π φₖ)`. -/
noncomputable def thinningPicard (π : Measure (ℝ≥0 × (E × ℝ≥0)))
    (Ψ : Measure (ℝ≥0 × E) → ℝ≥0 × E → ℝ≥0∞) : ℕ → ℝ≥0 × E → ℝ≥0∞
  | 0 => 0
  | k + 1 => Ψ (configThinning π (thinningPicard π Ψ k))

/-- **The minimal solution of the thinning equation**, `thin π (⨆ₖ φₖ)`. -/
noncomputable def thinningSolution (π : Measure (ℝ≥0 × (E × ℝ≥0)))
    (Ψ : Measure (ℝ≥0 × E) → ℝ≥0 × E → ℝ≥0∞) : Measure (ℝ≥0 × E) :=
  configThinning π (⨆ k, thinningPicard π Ψ k)

namespace IsSelfExcitingFunctional

variable (hΨ : IsSelfExcitingFunctional π Ψ)
include hΨ

theorem measurable_thinningPicard (k : ℕ) : Measurable (thinningPicard π Ψ k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact hΨ.measurable _ ih

theorem monotone_thinningPicard : Monotone (thinningPicard π Ψ) := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k with
  | zero => exact fun _ => zero_le
  | succ k ih => exact hΨ.mono ih

/-- The intensity of the solution is the limit of the Picard iterates. -/
theorem apply_thinningSolution : Ψ (thinningSolution π Ψ) = ⨆ k, thinningPicard π Ψ k := by
  rw [thinningSolution, hΨ.iSup_eq _ hΨ.measurable_thinningPicard hΨ.monotone_thinningPicard]
  refine le_antisymm (iSup_le fun k => le_iSup_of_le (k + 1) le_rfl)
    (iSup_le fun k => le_iSup_of_le k (hΨ.monotone_thinningPicard k.le_succ))

/-- **The solution solves the thinning equation** `ξ = thin π (Ψ ξ)`. -/
theorem thinningSolution_eq :
    thinningSolution π Ψ = configThinning π (Ψ (thinningSolution π Ψ)) := by
  rw [hΨ.apply_thinningSolution]
  rfl

/-- **The solution is minimal**: it lies below every solution of the thinning equation. -/
theorem thinningSolution_le {ξ : Measure (ℝ≥0 × E)} (hξ : ξ = configThinning π (Ψ ξ)) :
    thinningSolution π Ψ ≤ ξ := by
  have hk : ∀ k, thinningPicard π Ψ k ≤ Ψ ξ := fun k => by
    induction k with
    | zero => exact fun _ => zero_le
    | succ k ih =>
      calc thinningPicard π Ψ (k + 1) ≤ Ψ (configThinning π (Ψ ξ)) := hΨ.mono ih
        _ = Ψ ξ := by rw [← hξ]
  calc thinningSolution π Ψ ≤ configThinning π (Ψ ξ) := configThinning_mono (iSup_le hk)
    _ = ξ := hξ.symm

end IsSelfExcitingFunctional

end Picard

/-! ### Strong solutions of the thinning equation driven by a random measure -/

section StrongSolution

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {M : Ω → Measure (ℝ≥0 × (E × ℝ≥0))} {ν : Measure E}
  {Ψ : Measure (ℝ≥0 × E) → ℝ≥0 × E → ℝ≥0∞}

/-- **A predictable intensity functional**: thinning `M` by an `ℱ`-predictable field and applying
`Ψ` gives an `ℱ`-predictable field. This is where `Ψ(ξ)(t, ·)` depends only on the past
`ξ|_{[0, t) × E}`. -/
def IsPredictableThinningFunctional (ℱ : Filtration ℝ≥0 mΩ)
    (M : Ω → Measure (ℝ≥0 × (E × ℝ≥0))) (Ψ : Measure (ℝ≥0 × E) → ℝ≥0 × E → ℝ≥0∞) : Prop :=
  ∀ ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞, Measurable[ℱ.predictable.prod inferInstance] ψ →
    Measurable[ℱ.predictable.prod inferInstance] fun y => Ψ (poissonThinning M ψ y.1.2) (y.1.1, y.2)

/-- The Picard iterates are predictable. -/
theorem IsPredictableThinningFunctional.measurable_thinningPicard
    (hΨ : IsPredictableThinningFunctional ℱ M Ψ) (k : ℕ) :
    Measurable[ℱ.predictable.prod inferInstance]
      fun y : (ℝ≥0 × Ω) × E => thinningPicard (M y.1.2) Ψ k (y.1.1, y.2) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact hΨ _ ih

/-- **Self-exciting random measures are strong solutions of the thinning equation, with the
self-exciting intensity** (Poisson embedding). Let `M` have the intensity `1` with respect to
`ν ⊗ du` in `ℱ` (a Poisson random measure of intensity `dt ⊗ ν ⊗ du`, say), be adapted and finite on
`[0, t] × Aₙ` path by path. Let `Ψ` be a self-exciting functional along the thinnings of every path
of `M`, predictable in the sense of `IsPredictableThinningFunctional`. Then
`ξ(ω) = thinningSolution (M ω) Ψ` solves `ξ = ∫ 1{u < Ψ(ξ)(t, z)} M(dt, dz, du)` path by path
(`IsSelfExcitingFunctional.thinningSolution_eq`), is the smallest solution
(`IsSelfExcitingFunctional.thinningSolution_le`), and has the intensity `Ψ(ξ)`. -/
theorem HasRandomMeasureIntensity.hasRandomMeasureIntensity_thinningSolution [SFinite ν]
    (h : HasRandomMeasureIntensity P ℱ M (ν.prod nnvolume) 1)
    (hM : ∀ t, Measurable[ℱ t] fun ω => (M ω).restrict (Iic t ×ˢ univ))
    {A : ℕ → Set (E × ℝ≥0)} (hA : ∀ n, MeasurableSet (A n)) (hAU : ⋃ n, A n = univ)
    (hfin : ∀ ω t n, M ω (Iic t ×ˢ A n) ≠ ∞) (hΨ : ∀ ω, IsSelfExcitingFunctional (M ω) Ψ)
    (hΨp : IsPredictableThinningFunctional ℱ M Ψ) :
    HasRandomMeasureIntensity P ℱ (fun ω => thinningSolution (M ω) Ψ) ν
      fun y => Ψ (thinningSolution (M y.1.2) Ψ) (y.1.1, y.2) := by
  set ψ : (ℝ≥0 × Ω) × E → ℝ≥0∞ := fun y => ⨆ k, thinningPicard (M y.1.2) Ψ k (y.1.1, y.2)
  have hψ : Measurable[ℱ.predictable.prod inferInstance] ψ :=
    Measurable.iSup fun k => hΨp.measurable_thinningPicard k
  have e1 : (fun ω => thinningSolution (M ω) Ψ) = poissonThinning M ψ := by
    funext ω
    simp only [thinningSolution, poissonThinning, ψ]
    congr 1
    funext x
    exact iSup_apply
  have e2 : (fun y : (ℝ≥0 × Ω) × E => Ψ (thinningSolution (M y.1.2) Ψ) (y.1.1, y.2)) = ψ := by
    funext y
    rw [(hΨ y.1.2).apply_thinningSolution]
    exact iSup_apply
  rw [e1, e2]
  exact h.hasRandomMeasureIntensity_poissonThinning hM hψ hA hAU hfin

end StrongSolution

/-! ### The linear Hawkes functional -/

section LinearHawkes

variable {E : Type*} [MeasurableSpace E]

/-- **The linear Hawkes functional** `Ψ(ξ)(t, z) = μ₀(z) + ∫ g((t, z), (s, z')) ξ(ds, dz')`. For
the Hawkes process, `g((t, z), (s, z')) = 1{s < t} h(t - s, z, z')` (`hawkesKernel`). -/
noncomputable def linearHawkesFunctional (μ₀ : E → ℝ≥0∞) (g : ℝ≥0 × E → ℝ≥0 × E → ℝ≥0∞)
    (ξ : Measure (ℝ≥0 × E)) (x : ℝ≥0 × E) : ℝ≥0∞ :=
  μ₀ x.2 + ∫⁻ y, g x y ∂ξ

/-- The Hawkes kernel `g((t, z), (s, z')) = 1{s < t} h(t - s, z, z')`. -/
noncomputable def hawkesKernel (h : ℝ≥0 → E → E → ℝ≥0∞) (x y : ℝ≥0 × E) : ℝ≥0∞ :=
  if y.1 < x.1 then h (x.1 - y.1) x.2 y.2 else 0

theorem measurable_hawkesKernel {h : ℝ≥0 → E → E → ℝ≥0∞}
    (hh : Measurable fun p : ℝ≥0 × E × E => h p.1 p.2.1 p.2.2) :
    Measurable (Function.uncurry (hawkesKernel h)) := by
  refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) ?_ measurable_const
  exact hh.comp ((measurable_fst.fst.sub measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd))

/-- **The linear Hawkes functional is self-exciting** along the thinnings of every s-finite
configuration. -/
theorem isSelfExcitingFunctional_linearHawkesFunctional {π : Measure (ℝ≥0 × (E × ℝ≥0))}
    [SFinite π] {μ₀ : E → ℝ≥0∞} (hμ₀ : Measurable μ₀) {g : ℝ≥0 × E → ℝ≥0 × E → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    IsSelfExcitingFunctional π (linearHawkesFunctional μ₀ g) where
  measurable φ _ := (hμ₀.comp measurable_snd).add hg.lintegral_prod_right
  mono _ _ h x := add_le_add le_rfl (lintegral_mono' (configThinning_mono h) le_rfl)
  iSup_eq φ hφ hmono := by
    funext x
    simp only [linearHawkesFunctional, iSup_apply]
    rw [lintegral_configThinning_iSup hφ hmono (f := g x) (hg.comp measurable_prodMk_left),
      ENNReal.add_iSup]

end LinearHawkes

/-! ### The linear Hawkes functional is predictable -/

section HawkesPredictable

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {ℱ : Filtration ℝ≥0 mΩ}
  {M : Ω → Measure (ℝ≥0 × (E × ℝ≥0))}

/-- **After a time `a`, `𝓑 ⊗ 𝓕_a ⊗ 𝓔` is predictable**: for `S` measurable for
`𝓑(ℝ≥0) ⊗ 𝓕_a ⊗ 𝓔`, `S ∩ {t > a}` is `𝒫 ⊗ 𝓔`-measurable. -/
theorem measurableSet_predictable_inter_lt (ℱ : Filtration ℝ≥0 mΩ) {a : ℝ≥0}
    {S : Set ((ℝ≥0 × Ω) × E)}
    (hS : MeasurableSet[((inferInstance : MeasurableSpace ℝ≥0).prod (ℱ a)).prod inferInstance] S) :
    MeasurableSet[ℱ.predictable.prod inferInstance] (S ∩ {y | a < y.1.1}) := by
  let mP : MeasurableSpace ((ℝ≥0 × Ω) × E) := ℱ.predictable.prod inferInstance
  set T : Set ((ℝ≥0 × Ω) × E) := {y | a < y.1.1}
  have htime : ∀ {I : Set ℝ≥0}, MeasurableSet I →
      MeasurableSet[mP] {y : (ℝ≥0 × Ω) × E | y.1.1 ∈ I} := fun hI =>
    @measurable_fst _ _ ℱ.predictable _ _ ((measurable_fst_predictable_nnreal ℱ) hI)
  have hT : MeasurableSet[mP] T := htime measurableSet_Ioi
  let mC : MeasurableSpace ((ℝ≥0 × Ω) × E) :=
    { MeasurableSet' := fun S => MeasurableSet[mP] (S ∩ T)
      measurableSet_empty := by simp
      measurableSet_compl := fun S hS => by
        have e : Sᶜ ∩ T = T \ (S ∩ T) := by ext; simp [and_comm]
        rw [e]
        exact hT.diff hS
      measurableSet_iUnion := fun f hf => by
        rw [iUnion_inter]
        exact MeasurableSet.iUnion hf }
  have h1 : Measurable[mC] fun y : (ℝ≥0 × Ω) × E => y.1.1 := fun I hI => by
    change MeasurableSet[mP] ((fun y : (ℝ≥0 × Ω) × E => y.1.1) ⁻¹' I ∩ T)
    exact htime (hI.inter measurableSet_Ioi)
  have h2 : @Measurable _ _ mC (ℱ a) fun y : (ℝ≥0 × Ω) × E => y.1.2 := fun F hF => by
    change MeasurableSet[mP] ((fun y : (ℝ≥0 × Ω) × E => y.1.2) ⁻¹' F ∩ T)
    have e : (fun y : (ℝ≥0 × Ω) × E => y.1.2) ⁻¹' F ∩ T = (Ioi a ×ˢ F) ×ˢ univ := by
      ext y
      simp [T, and_comm]
    rw [e]
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (measurableSet_predictable_Ioi_prod hF).prod MeasurableSet.univ
  have h3 : Measurable[mC] fun y : (ℝ≥0 × Ω) × E => y.2 := fun B hB => by
    change MeasurableSet[mP] ((fun y : (ℝ≥0 × Ω) × E => y.2) ⁻¹' B ∩ T)
    exact (@measurable_snd _ _ ℱ.predictable _ _ hB).inter hT
  have hid : @Measurable _ _ mC (((inferInstance : MeasurableSpace ℝ≥0).prod (ℱ a)).prod
      inferInstance) fun y : (ℝ≥0 × Ω) × E => y := by
    let _ : MeasurableSpace Ω := ℱ a
    exact (h1.prodMk h2).prodMk h3
  exact hid hS

/-- **After a time `a`, `𝓑 ⊗ 𝓕_a ⊗ 𝓔`-measurable functions are predictable**:
`1{t > a} Q` is `𝒫 ⊗ 𝓔`-measurable. -/
theorem measurable_predictable_indicator_lt (ℱ : Filtration ℝ≥0 mΩ) {a : ℝ≥0}
    {Q : (ℝ≥0 × Ω) × E → ℝ≥0∞}
    (hQ : Measurable[((inferInstance : MeasurableSpace ℝ≥0).prod (ℱ a)).prod inferInstance] Q) :
    Measurable[ℱ.predictable.prod inferInstance] ({y | a < y.1.1}.indicator Q) := by
  intro U hU
  rw [indicator_preimage]
  have hT : MeasurableSet[ℱ.predictable.prod inferInstance] {y : (ℝ≥0 × Ω) × E | a < y.1.1} :=
    @measurable_fst _ _ ℱ.predictable _ _ ((measurable_fst_predictable_nnreal ℱ)
      measurableSet_Ioi)
  exact (measurableSet_predictable_inter_lt ℱ (hQ hU)).union
    ((@measurable_const _ _ _ (ℱ.predictable.prod inferInstance) (0 : ℝ≥0∞) _ hU).diff hT)

/-- **A causal integral is the supremum of its truncations at the points of a dense set**: if
`F(x) = 0` when `τ(x) ≥ t`, then `∫ F dμ = sup_{d ∈ D, d < t} ∫_{τ ≤ d} F dμ`. -/
theorem lintegral_eq_iSup_dense_lt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → ℝ≥0∞} (hF : Measurable F) {τ : X → ℝ≥0} (hτ : Measurable τ) {t : ℝ≥0}
    (hcausal : ∀ x, t ≤ τ x → F x = 0) {D : Set ℝ≥0} [Countable D] (hD : Dense D) :
    ∫⁻ x, F x ∂μ = ⨆ d : D, if (d : ℝ≥0) < t then ∫⁻ x, {x | τ x ≤ d}.indicator F x ∂μ else 0 := by
  refine le_antisymm ?_ (iSup_le fun d => ?_)
  · by_cases ht : t = 0
    · have hF0 : F = 0 := funext fun x => hcausal x (ht ▸ zero_le)
      simp [hF0]
    set S := {d : D // (d : ℝ≥0) < t}
    have hF' : ∀ x, F x = ⨆ s : S, {x | τ x ≤ (s.val : ℝ≥0)}.indicator F x := fun x => by
      refine le_antisymm ?_ (iSup_le fun s => indicator_le_self _ _ _)
      by_cases hx : τ x < t
      · obtain ⟨d, hdD, hd⟩ := hD.exists_between hx
        refine le_iSup_of_le ⟨⟨d, hdD⟩, hd.2⟩ ?_
        rw [indicator_of_mem (show x ∈ {x | τ x ≤ d} from hd.1.le)]
      · rw [hcausal x (not_lt.1 hx)]
        exact zero_le
    have hmono : Monotone fun s : S => {x | τ x ≤ (s.val : ℝ≥0)}.indicator F :=
      fun s s' hss' => indicator_le_indicator_of_subset
        (fun x (hx : τ x ≤ (s.val : ℝ≥0)) => hx.trans hss') fun _ => zero_le
    calc ∫⁻ x, F x ∂μ = ∫⁻ x, ⨆ s : S, {x | τ x ≤ (s.val : ℝ≥0)}.indicator F x ∂μ :=
          lintegral_congr hF'
      _ = ⨆ s : S, ∫⁻ x, {x | τ x ≤ (s.val : ℝ≥0)}.indicator F x ∂μ :=
          lintegral_iSup_directed_of_measurable
            (fun s => hF.indicator (measurableSet_le hτ measurable_const)) hmono.directed_le
      _ ≤ _ := iSup_le fun s => le_iSup_of_le s.val (by simp [s.property])
  · split_ifs
    · exact lintegral_mono (indicator_le_self _ _)
    · exact zero_le

/-- **The linear Hawkes functional is predictable** (for a causal kernel, `g((t, z), (s, z')) = 0`
for `s ≥ t`, such as `hawkesKernel`): thinning an adapted, path-by-path locally finite `M` by a
predictable field and applying `Ψ(ξ)(t, z) = μ₀(z) + ∫ g((t, z), ·) dξ` gives a predictable
field. The integral is the supremum, over a countable dense set of times `d < t`, of integrals
against `M|_{[0, d] × E × ℝ≥0}`, which are `𝓑 ⊗ 𝓕_d ⊗ 𝓔`-measurable. -/
theorem isPredictableThinningFunctional_linearHawkesFunctional
    (hM : ∀ t, Measurable[ℱ t] fun ω => (M ω).restrict (Iic t ×ˢ univ)) {A : ℕ → Set (E × ℝ≥0)}
    (hA : ∀ n, MeasurableSet (A n)) (hAU : ⋃ n, A n = univ)
    (hfin : ∀ ω t n, M ω (Iic t ×ˢ A n) ≠ ∞) {μ₀ : E → ℝ≥0∞} (hμ₀ : Measurable μ₀)
    {g : ℝ≥0 × E → ℝ≥0 × E → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hcausal : ∀ x y, x.1 ≤ y.1 → g x y = 0) :
    IsPredictableThinningFunctional ℱ M (linearHawkesFunctional μ₀ g) := by
  intro ψ hψ
  have hψm : Measurable ψ := hψ.mono (predictable_prod_le (E := E) ℱ) le_rfl
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Countable D := hDc.to_subtype
  -- the integrand against `M`
  set F : (ℝ≥0 × Ω) × E → ℝ≥0 × (E × ℝ≥0) → ℝ≥0∞ := fun y p =>
    (underGraph fun x => ψ ((x.1, y.1.2), x.2)).indicator
      (fun p => g (y.1.1, y.2) (dropLevel p)) p
  have hFm : ∀ y, Measurable (F y) := fun y =>
    (hg.comp (measurable_const.prodMk measurable_dropLevel)).indicator
      (measurableSet_underGraph (hψm.comp (by fun_prop)))
  set Q : ℝ≥0 → (ℝ≥0 × Ω) × E → ℝ≥0∞ := fun d y =>
    ∫⁻ p, {p : ℝ≥0 × (E × ℝ≥0) | p.1 ≤ d}.indicator (F y) p ∂M y.1.2
  have hQ : ∀ d : ℝ≥0, Measurable[((inferInstance : MeasurableSpace ℝ≥0).prod (ℱ d)).prod
      inferInstance] (Q d) := fun d => by
    obtain ⟨κ, hκ, hκeq⟩ := exists_isSFiniteKernel_eq_restrict_Iic_prod hM hA hAU hfin d
    let _ : MeasurableSpace Ω := ℱ d
    set F' : (ℝ≥0 × Ω) × E → ℝ≥0 × (E × ℝ≥0) → ℝ≥0∞ := fun y p =>
      {q : ((ℝ≥0 × Ω) × E) × (ℝ≥0 × (E × ℝ≥0)) |
          (q.2.2.2 : ℝ≥0∞) < ψ ((min q.2.1 d, q.1.1.2), q.2.2.1)}.indicator
        (fun q => g (q.1.1.1, q.1.2) (q.2.1, q.2.2.1)) (y, p)
    have hF' : Measurable (Function.uncurry F') := by
      have hmin := measurable_minTime_predictable (E := E) ℱ d
      have hq : Measurable fun q : ((ℝ≥0 × Ω) × E) × (ℝ≥0 × (E × ℝ≥0)) =>
          (q.1.1.2, (q.2.1, q.2.2.1)) := by fun_prop
      exact (hg.comp (f := fun q : ((ℝ≥0 × Ω) × E) × (ℝ≥0 × (E × ℝ≥0)) =>
          ((q.1.1.1, q.1.2), (q.2.1, q.2.2.1))) (by fun_prop)).indicator (measurableSet_lt
        (measurable_coe_nnreal_ennreal.comp (f := fun q : ((ℝ≥0 × Ω) × E) × (ℝ≥0 × (E × ℝ≥0)) =>
          q.2.2.2) (by fun_prop)) ((hψ.comp hmin).comp hq))
    have e : Q d = fun y => ∫⁻ p, F' y p ∂(κ.comap (fun y : (ℝ≥0 × Ω) × E => y.1.2)
        (by fun_prop)) y := by
      funext y
      rw [Kernel.comap_apply, hκeq, ← lintegral_indicator
        (measurableSet_Iic.prod MeasurableSet.univ)]
      refine lintegral_congr fun p => ?_
      by_cases hp : p.1 ≤ d
      · have hp' : p ∈ Iic d ×ˢ (univ : Set (E × ℝ≥0)) := ⟨hp, mem_univ _⟩
        simp only [F, F', indicator, mem_ofPred_eq, hp, hp', min_eq_left hp, underGraph,
          dropLevel, ite_true]
        congr
      · have hp' : p ∉ Iic d ×ˢ (univ : Set (E × ℝ≥0)) := fun h => hp h.1
        simp only [indicator, mem_ofPred_eq, hp, hp', ite_false]
    rw [e]
    exact hF'.lintegral_kernel_prod_right
  have e : (fun y : (ℝ≥0 × Ω) × E => linearHawkesFunctional μ₀ g (poissonThinning M ψ y.1.2)
      (y.1.1, y.2)) = fun y => μ₀ y.2 + ⨆ d : D, {y | (d : ℝ≥0) < y.1.1}.indicator (Q d) y := by
    funext y
    simp only [linearHawkesFunctional, poissonThinning]
    rw [lintegral_configThinning (φ := fun x => ψ ((x.1, y.1.2), x.2)) (f := g (y.1.1, y.2))
      (hψm.comp (by fun_prop)) (hg.comp measurable_prodMk_left)]
    congr 1
    rw [lintegral_eq_iSup_dense_lt (hFm y) measurable_fst (t := y.1.1) (fun p hp => by
      simp only [F, indicator, dropLevel]
      split_ifs
      · exact hcausal _ _ hp
      · rfl) hDd]
    refine iSup_congr fun d => ?_
    simp only [indicator, mem_ofPred_eq, Q]
    congr
  rw [e]
  exact (hμ₀.comp measurable_snd).add (Measurable.iSup fun d =>
    measurable_predictable_indicator_lt ℱ (hQ d))

end HawkesPredictable

/-! ### The linear Hawkes process as the strong solution of the thinning equation -/

section HawkesSDE

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
  {M : Ω → Measure (ℝ≥0 × (E × ℝ≥0))} {ν : Measure E}

/-- A measure finite on the sets `[0, n] × Aₖ` of a cover is σ-finite. -/
theorem sigmaFinite_of_Iic_prod_ne_top {π : Measure (ℝ≥0 × (E × ℝ≥0))} {A : ℕ → Set (E × ℝ≥0)}
    (hAU : ⋃ n, A n = univ) (hfin : ∀ t n, π (Iic t ×ˢ A n) ≠ ∞) : SigmaFinite π := by
  refine Measure.sigmaFinite_of_countable (S := range fun p : ℕ × ℕ =>
    Iic (p.1 : ℝ≥0) ×ˢ A p.2) (countable_range _) (by
      rintro _ ⟨p, rfl⟩
      exact lt_top_iff_ne_top.2 (hfin _ _)) ?_
  refine eq_univ_of_forall fun x => mem_sUnion.2 ?_
  obtain ⟨n, hn⟩ := exists_nat_ge x.1
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hAU.symm ▸ mem_univ x.2 : x.2 ∈ ⋃ n, A n)
  exact ⟨_, ⟨(n, k), rfl⟩, hn, hk⟩

/-- **The linear Hawkes process is the strong solution of the thinning equation, with the Hawkes
intensity** (Poisson embedding). Let `M` be a Poisson random measure on `ℝ≥0 × E × ℝ≥0` of intensity
`dt ⊗ ν ⊗ du`, finite on `[0, t] × Aₙ` path by path for a cover `(Aₙ)` of `E × ℝ≥0`. For a
measurable baseline `μ₀ ≥ 0` and kernel `h ≥ 0`, let
`Ψ(ξ)(t, z) = μ₀(z) + ∫_{[0, t) × E} h(t - s, z, z') ξ(ds, dz')`. Then `ξ = thinningSolution M Ψ`
solves `ξ = ∫ 1{u < Ψ(ξ)(t, z)} M(dt, dz, du)` path by path, is the smallest solution, is adapted to
the natural filtration of `M` (a strong solution), and has the Hawkes intensity `Ψ(ξ)` in that
filtration. No bound on `μ₀`, `h` or on the branching ratio is assumed: the intensity may be
infinite. -/
theorem IsPoissonRandomMeasure.hasRandomMeasureIntensity_thinningSolution_hawkes [SigmaFinite ν]
    (h : IsPoissonRandomMeasure P M (nnvolume.prod (ν.prod nnvolume))) {A : ℕ → Set (E × ℝ≥0)}
    (hA : ∀ n, MeasurableSet (A n)) (hAU : ⋃ n, A n = univ)
    (hfin : ∀ ω t n, M ω (Iic t ×ˢ A n) ≠ ∞) {μ₀ : E → ℝ≥0∞} (hμ₀ : Measurable μ₀)
    {k : ℝ≥0 → E → E → ℝ≥0∞} (hk : Measurable fun p : ℝ≥0 × E × E => k p.1 p.2.1 p.2.2) :
    HasRandomMeasureIntensity P (poissonFiltration M h.measurable)
      (fun ω => thinningSolution (M ω) (linearHawkesFunctional μ₀ (hawkesKernel k))) ν
      fun y => linearHawkesFunctional μ₀ (hawkesKernel k)
        (thinningSolution (M y.1.2) (linearHawkesFunctional μ₀ (hawkesKernel k))) (y.1.1, y.2) := by
  have hM := IsPoissonRandomMeasure.measurable_restrict_poissonFiltration h
  refine (IsPoissonRandomMeasure.hasRandomMeasureIntensity h
    ).hasRandomMeasureIntensity_thinningSolution hM hA hAU hfin (fun ω => ?_)
    (isPredictableThinningFunctional_linearHawkesFunctional hM hA hAU hfin hμ₀
      (measurable_hawkesKernel hk) fun x y hxy => ?_)
  · have := sigmaFinite_of_Iic_prod_ne_top hAU (hfin ω)
    exact isSelfExcitingFunctional_linearHawkesFunctional hμ₀ (measurable_hawkesKernel hk)
  · simp [hawkesKernel, not_lt.2 hxy]

end HawkesSDE

end ProbabilityTheory.MarkedPointProcess
