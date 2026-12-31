/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ProductTests
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityRepresentatives
public import LeanPool.SolaUnique.Library.Common.Sobolev.CarrierMeasures
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.ScalarComposition
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph

/-!
# The limiting product identity

Identify the diffuse action and assemble the product identity from the
approximate identities and the limits of their terms.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

/-- `|ξ · η| ≤ n ‖ξ‖ ‖η‖` with the sup norms. -/
theorem DE1_abs_dot_le_sup {n : ℕ} (ξ η : Fin n → ℝ) : |dot ξ η| ≤ n * (‖ξ‖ * ‖η‖) := by
  unfold dot
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |ξ i * η i| ≤ ∑ _i : Fin n, ‖ξ‖ * ‖η‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact mul_le_mul (norm_le_pi_norm ξ i) (norm_le_pi_norm η i) (norm_nonneg _)
          (norm_nonneg _)
    _ = n * (‖ξ‖ * ‖η‖) := by simp

/-- Hölder for the dot product: `g ∈ Lᵖ'` and `V ∈ Lᵖ` give `g · V ∈ L¹`. -/
theorem DE1_integrable_dot {n : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    (hp : 1 < p) {g V : α → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) μ) (hV : MemLp V (ENNReal.ofReal p) μ) :
    Integrable (fun x => dot (g x) (V x)) μ := by
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    hpq.ennrealOfReal
  refine ((hg.norm.integrable_mul hV.norm).const_mul n).mono'
    (continuous_dot.comp_aestronglyMeasurable
      (hg.aestronglyMeasurable.prodMk hV.aestronglyMeasurable))
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact DE1_abs_dot_le_sup _ _

/-- The diffuse side of the limit product identity. If `μd = f - div g` on smooth tests
(`f ∈ L¹`, `g ∈ Lᵖ'`) charges no polar set, `(u, G, U)` are compatible truncation representatives
and `h(u) φ ∈ W^{1,p}_0(Ω)` for a Lipschitz `h` constant off `[-M, M]` and a bounded continuous
`φ ∈ W^{1,p}(Ω)`, then `h(T_M U) φ` is `μd`-integrable and
`∫ h(T_M U) φ dμd = ∫ f h(u) φ + ∫ g · (h(u) Dφ) + ∫ g · (φ h'(u) G)`: the diffuse measure action
formula for `h(u) φ` with the
quasi continuous version `h(v~) φ`, `v~` a quasi continuous version of `T_M u`, whose gradient is
`h(u) Dφ + φ h'(u) G` by the chain and product rules for the truncation representative. -/
theorem DE1_diffuse_product {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    (hdiff : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → μd.totalVariation E = 0)
    {f : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hrepr : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      μd.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μd =
        (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hrep : TruncationRep hn Ω hΩ p hp u G U)
    {φ : (Fin n → ℝ) → ℝ} {Gφ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : MemSobolev Ω p Fact.out φ Gφ)
    (hφb : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hφc : ContinuousOn φ (Ω : Set (Fin n → ℝ)))
    {h : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L h) {M : ℝ} (hM : 0 < M)
    (hhM : ∀ t, M ≤ t → h t = h M) (hhm : ∀ t, t ≤ -M → h t = h (-M))
    (hz : ∃ z ∈ zeroTraceSubspace Ω p,
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h (u x) * φ x)) :
    μd.Integrable (fun x => h ((max ((-M : ℝ) : EReal)
        (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) * φ x) ∧
      Integrable (fun x => dot (g x) (h (u x) • Gφ x)) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (g x) (φ x • (deriv h (u x) • G x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (∫ᵛ x, h ((max ((-M : ℝ) : EReal) (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) *
          φ x ∂<•μd) =
        (∫ x in (Ω : Set (Fin n → ℝ)), f x * (h (u x) * φ x)) +
          ((∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (h (u x) • Gφ x)) +
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (φ x • (deriv h (u x) • G x))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨w, hw0, hwv⟩ := hz
  obtain ⟨hu, -, -, -, htr⟩ := hrep
  obtain ⟨v, hv0, hvv, hvg, hvqe⟩ := htr M hM
  obtain ⟨vt, hvtqc, hvtae⟩ := exists_quasiContinuous_zeroTrace_rep (by omega) hp Ω v hv0
  obtain ⟨Cφ, hCφ0, hCφ⟩ : ∃ Cφ : ℝ, 0 ≤ Cφ ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |φ x| ≤ Cφ :=
    ⟨_, lpNorm_nonneg, (ae_le_lpNorm_exponent_top hφb).mono fun x hx => by
      rwa [Real.norm_eq_abs] at hx⟩
  have hCh := abs_le_of_lipschitz_constOutside hL hM hhM hhm
  have hCh0 : 0 ≤ |h 0| + L * M := (abs_nonneg _).trans (hCh 0)
  -- the gradient of `w` is `h(u) Dφ + φ h'(u) G`
  obtain ⟨Z, hZv, hZg⟩ := DE1_comp_mul_jet hΩ hL hCh hφ hφb v
  have hwZ : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] Z.value := by
    filter_upwards [hwv, hZv, hvv] with x h1 h2 h3
    rw [h1, h2, h3, comp_trunc_eq_of_constOutside hM hhM hhm]
  have hDw : (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => h (u x) • Gφ x + φ x • (deriv h (u x) • G x)) := by
    filter_upwards [sobolev_ofLp_grad_ae_eq hwZ, hZg, hvv, hvg] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, comp_trunc_eq_of_constOutside hM hhM hhm]
    by_cases hux : |u x| < M
    · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < M} from hux),
        DE1_trunc_of_abs_le hM hux.le]
    · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < M} from hux),
        deriv_eq_zero_of_constOutside hhM hhm (not_lt.1 hux)]
      simp only [smul_zero, zero_smul]
  -- the quasi continuous version `h(v~) φ` of `w`
  have hwtqc : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) (fun x => h (vt x) * φ x) := by
    intro ε hε
    obtain ⟨O, hO, hc, hfc⟩ := hvtqc ε hε
    exact ⟨O, hO, hc, (hL.continuous.comp_continuousOn hfc).mul (hφc.mono Set.sdiff_subset)⟩
  have hwtae : (fun x => h (vt x) * φ x) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value := by
    filter_upwards [hvtae, hvv, hwv] with x h1 h2 h3
    rw [h3, h1, h2, comp_trunc_eq_of_constOutside hM hhM hhm]
  have hwb : MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) ((|h 0| + L * M) * Cφ)
      (by
        filter_upwards [hwv, hCφ] with x hx hxφ
        rw [hx, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCh _) hxφ (abs_nonneg _) hCh0)
  obtain ⟨hI1, -, hI3, hE⟩ := integral_qc_of_representsLoad hn Ω hΩ p hp hf hg hrepr w hw0 hwb
    (fun x => h (vt x) * φ x) hwtqc hwtae
  -- from `h(v~) φ` to `h(T_M U) φ`, `|μd|`-almost everywhere
  have hS : MeasurableSet (Problem.dirichlet.carrier Ω) := Ω.isOpen.measurableSet
  have hqe := hvqe vt hvtqc hvtae
  have hpol : IsPolar p (Subtype.val '' {x : ↥(Problem.dirichlet.carrier Ω) |
      ¬ (h (vt x) * φ x = h ((max ((-M : ℝ) : EReal)
          (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) * φ x)}) := by
    refine isPolar_mono ?_ hqe
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x.property, fun hx' => hx ?_⟩
    rw [hx']
  have hae := Capacity.ae_of_qe_of_diffuse hp _ hS hdiff hpol
  rw [SignedMeasure.totalVariation_eq_variation] at hae
  have h3 : μd.Integrable (fun x => h ((max ((-M : ℝ) : EReal)
      (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) * φ x) := hI1.congr hae
  -- the two gradient terms
  have hGφp : MemLp (fun x => h (u x) • Gφ x) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine (hφ.2.1.const_smul (|h 0| + L * M)).of_le ?_ (Eventually.of_forall fun x => ?_)
    · exact (hL.continuous.measurable.comp_aemeasurable hu).aestronglyMeasurable.smul
        hφ.2.1.aestronglyMeasurable
    · simp only [Pi.smul_apply, norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hCh0]
      exact hCh _
  have hJ1 : Integrable (fun x => dot (g x) (h (u x) • Gφ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := DE1_integrable_dot hp hg hGφp
  have hsplit : (fun x => dot (g x) (WithLp.ofLp (w.grad x)))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => dot (g x) (h (u x) • Gφ x) + dot (g x) (φ x • (deriv h (u x) • G x))) := by
    filter_upwards [hDw] with x hx
    rw [hx, dot_add_right]
  have hJ2 : Integrable (fun x => dot (g x) (φ x • (deriv h (u x) • G x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((hI3.congr hsplit).sub hJ1).congr (Eventually.of_forall fun x => by
      simp only [Pi.sub_apply]
      ring)
  refine ⟨h3, hJ1, hJ2, ?_⟩
  have e1 : ∫ x in (Ω : Set (Fin n → ℝ)), f x * w.value x =
      ∫ x in (Ω : Set (Fin n → ℝ)), f x * (h (u x) * φ x) :=
    integral_congr_ae (hwv.mono fun x hx => by
      simp only at hx ⊢
      rw [hx])
  rw [← VectorMeasure.integral_congr_ae hae, hE, e1, integral_congr_ae hsplit,
    integral_add hJ1 hJ2]

/-- The glue of the stability argument: the product identity of the limit, for one test pair
`(h, φ)`, from the product identities of the approximants (`DE1_approx_product`, with
`h(w_j) φ ∈ W^{1,p}_0(Ω)` by `DE1_mul_mem_zero_of_trunc`), the limits of the diffuse terms
(dominated convergence) and the diffuse identity of the limit (`DE1_diffuse_product`), given the
four limits `hT1` (energy term), `hT2` (flux term), `hT3` (singular term) and `hT6` (the term
`g · φ h'(w_j) Dw_j`). The approximants solve `-div a(x, Dw_j) = f_j + s_j - div g` in the energy
sense, with `|f_j| ≤ |f|`, `f_j → f` a.e., `s_j ∈ L¹`, and `w_j → u` a.e. -/
theorem DE1_product_of_tendsto {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    (hdiff : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → μd.totalVariation E = 0)
    {f : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hrepr : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      μd.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μd =
        (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hrep : TruncationRep hn Ω hΩ p hp u G U)
    (w : ℕ → SobolevSpace Ω p) (hw0 : ∀ j, w j ∈ zeroTraceSubspace Ω p)
    (fj sj : ℕ → (Fin n → ℝ) → ℝ)
    (hfj : ∀ j, AEStronglyMeasurable (fj j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfjb : ∀ j, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |fj j x| ≤ |f x|)
    (hfjc : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => fj j x) atTop (𝓝 (f x)))
    (hsj : ∀ j, Integrable (sj j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hA : ∀ j, MemLp (fun x => len (a x (WithLp.ofLp ((w j).grad x))))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hw : ∀ j (z : SobolevSpace Ω p), z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), (fj j x + sj j x) * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    {φ : (Fin n → ℝ) → ℝ} {Gφ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : MemSobolev Ω p Fact.out φ Gφ)
    (hφb : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hφc : ContinuousOn φ (Ω : Set (Fin n → ℝ)))
    {h : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L h) {M : ℝ} (hM : 0 < M)
    (hhM : ∀ t, M ≤ t → h t = h M) (hhm : ∀ t, t ≤ -M → h t = h (-M))
    (hz : ∃ z ∈ zeroTraceSubspace Ω p,
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h (u x) * φ x))
    (hT1 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), deriv h ((w j).value x) * φ x *
        dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp ((w j).grad x))) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), deriv h (u x) * φ x * dot (a x (G x)) (G x))))
    (hT1i : Integrable (fun x => deriv h (u x) * φ x * dot (a x (G x)) (G x))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hT2 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
        h ((w j).value x) * dot (a x (WithLp.ofLp ((w j).grad x))) (Gφ x)) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), h (u x) * dot (a x (G x)) (Gφ x))))
    (hT2i : Integrable (fun x => h (u x) * dot (a x (G x)) (Gφ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hT3 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), sj j x * (h ((w j).value x) * φ x))
      atTop (𝓝 (h M * (∫ x, φ (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
        h (-M) * ∫ x, φ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)))))
    (hT6 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (g x) (φ x • (deriv h ((w j).value x) • WithLp.ofLp ((w j).grad x)))) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (φ x • (deriv h (u x) • G x))))) :
    Integrable (fun x => deriv h (u x) * φ x * dot (a x (G x)) (G x))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => h (u x) * dot (a x (G x)) (Gφ x))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      μd.Integrable (fun x => h ((max ((-M : ℝ) : EReal)
        (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) * φ x) ∧
      Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => φ x)
        (μp : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
      Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => φ x)
        (μm : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
      (∫ x in (Ω : Set (Fin n → ℝ)), deriv h (u x) * φ x * dot (a x (G x)) (G x)) +
          ∫ x in (Ω : Set (Fin n → ℝ)), h (u x) * dot (a x (G x)) (Gφ x) =
        (∫ᵛ x, h ((max ((-M : ℝ) : EReal) (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) *
            φ x ∂<•μd) +
          h M * (∫ x, φ (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
          h (-M) * ∫ x, φ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨Cφ, hCφ0, hCφ⟩ : ∃ Cφ : ℝ, 0 ≤ Cφ ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |φ x| ≤ Cφ :=
    ⟨_, lpNorm_nonneg, (ae_le_lpNorm_exponent_top hφb).mono fun x hx => by
      rwa [Real.norm_eq_abs] at hx⟩
  obtain ⟨Ch, hChd⟩ : ∃ Ch : ℝ, Ch = |h 0| + L * M := ⟨_, rfl⟩
  have hCh : ∀ t, |h t| ≤ Ch := fun t => hChd ▸ abs_le_of_lipschitz_constOutside hL hM hhM hhm t
  have hCh0 : 0 ≤ Ch := (abs_nonneg _).trans (hCh 0)
  obtain ⟨v, hv0, hvv, -, -⟩ := hrep.2.2.2.2 M hM
  -- the product identities of the approximants
  have hzj : ∀ j, ∃ z ∈ zeroTraceSubspace Ω p,
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h ((w j).value x) * φ x) :=
    fun j => DE1_mul_mem_zero_of_trunc hΩ hp hL hM hhM hhm hφ hφb v hv0 hvv hz (w j) (hw0 j)
  have happ := fun j => DE1_approx_product hΩ hp ha (w j) (F := fun x => fj j x + sj j x)
    (hA j) (hw j) hL hCh hφ hφb (hzj j)
  have hwm : ∀ j, AEStronglyMeasurable (fun x => (w j).value x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => Lp.aestronglyMeasurable _
  have hXm : ∀ j, AEStronglyMeasurable (fun x => h ((w j).value x) * φ x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    (hL.continuous.comp_aestronglyMeasurable (hwm j)).mul hφb.aestronglyMeasurable
  have hXb : ∀ j, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      |h ((w j).value x) * φ x| ≤ Ch * Cφ := fun j => by
    filter_upwards [hCφ] with x hx
    rw [abs_mul]
    exact mul_le_mul (hCh _) hx (abs_nonneg _) hCh0
  have hb1i : ∀ j, Integrable (fun x => fj j x * (h ((w j).value x) * φ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => by
    refine (hf.abs.mul_const (Ch * Cφ)).mono' ((hfj j).mul (hXm j)) ?_
    filter_upwards [hfjb j, hXb j] with x h1 h2
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
  have hb2i : ∀ j, Integrable (fun x => sj j x * (h ((w j).value x) * φ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => by
    refine ((hsj j).abs.mul_const (Ch * Cφ)).mono' ((hsj j).aestronglyMeasurable.mul (hXm j)) ?_
    filter_upwards [hXb j] with x h2
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hGφp : ∀ j, MemLp (fun x => h ((w j).value x) • Gφ x) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => by
    refine (hφ.2.1.const_smul Ch).of_le ?_ (Eventually.of_forall fun x => ?_)
    · exact (hL.continuous.comp_aestronglyMeasurable (hwm j)).smul hφ.2.1.aestronglyMeasurable
    · simp only [Pi.smul_apply, norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hCh0]
      exact hCh _
  have hb3i : ∀ j, Integrable (fun x => dot (g x) (h ((w j).value x) • Gφ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => DE1_integrable_dot hp hg (hGφp j)
  have hDp : ∀ j, MemLp (fun x => φ x • (deriv h ((w j).value x) • WithLp.ofLp ((w j).grad x)))
      (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => by
    have hD := (memSobolev_of_sobolevSpace (w j)).2.1
    refine (hD.const_smul (Cφ * L)).of_le ?_ ?_
    · exact hφb.aestronglyMeasurable.smul
        (((measurable_deriv h).comp_aemeasurable (hwm j).aemeasurable).aestronglyMeasurable.smul
          hD.aestronglyMeasurable)
    · filter_upwards [hCφ] with x hx
      simp only [Pi.smul_apply, norm_smul]
      have hd : ‖deriv h ((w j).value x)‖ ≤ L := norm_deriv_le_of_lipschitz hL
      have e : ‖Cφ * (L : ℝ)‖ = Cφ * L := Real.norm_of_nonneg (mul_nonneg hCφ0 L.val_nonneg)
      rw [e, ← mul_assoc, Real.norm_eq_abs (φ x)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hx hd (norm_nonneg _) hCφ0) (norm_nonneg _)
  have hb4i : ∀ j, Integrable (fun x => dot (g x)
      (φ x • (deriv h ((w j).value x) • WithLp.ofLp ((w j).grad x))))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => DE1_integrable_dot hp hg (hDp j)
  have hId : ∀ j, (∫ x in (Ω : Set (Fin n → ℝ)), deriv h ((w j).value x) * φ x *
        dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp ((w j).grad x))) +
      (∫ x in (Ω : Set (Fin n → ℝ)),
        h ((w j).value x) * dot (a x (WithLp.ofLp ((w j).grad x))) (Gφ x)) =
      (∫ x in (Ω : Set (Fin n → ℝ)), fj j x * (h ((w j).value x) * φ x)) +
        (∫ x in (Ω : Set (Fin n → ℝ)), sj j x * (h ((w j).value x) * φ x)) +
        (∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (h ((w j).value x) • Gφ x)) +
        ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (g x) (φ x • (deriv h ((w j).value x) • WithLp.ofLp ((w j).grad x))) := by
    intro j
    rw [(happ j).2.2]
    have e1 : ∫ x in (Ω : Set (Fin n → ℝ)), (fj j x + sj j x) * (h ((w j).value x) * φ x) =
        ∫ x in (Ω : Set (Fin n → ℝ)), (fj j x * (h ((w j).value x) * φ x) +
          sj j x * (h ((w j).value x) * φ x)) :=
      integral_congr_ae (Eventually.of_forall fun x => add_mul _ _ _)
    have e2 : ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x)
        (h ((w j).value x) • Gφ x + φ x • (deriv h ((w j).value x) • WithLp.ofLp ((w j).grad x))) =
        ∫ x in (Ω : Set (Fin n → ℝ)), (dot (g x) (h ((w j).value x) • Gφ x) +
          dot (g x) (φ x • (deriv h ((w j).value x) • WithLp.ofLp ((w j).grad x)))) :=
      integral_congr_ae (Eventually.of_forall fun x => dot_add_right _ _ _)
    rw [e1, e2, integral_add (hb1i j) (hb2i j), integral_add (hb3i j) (hb4i j)]
    ring
  -- the limits of the diffuse terms, by dominated convergence
  have hlb1 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), fj j x * (h ((w j).value x) * φ x))
      atTop (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), f x * (h (u x) * φ x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |f x| * (Ch * Cφ))
      (fun j => (hfj j).mul (hXm j)) (hf.abs.mul_const _) (fun j => ?_) ?_
    · filter_upwards [hfjb j, hXb j] with x h1 h2
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
    · filter_upwards [hfjc, hu] with x h1 h2
      exact h1.mul (((hL.continuous.tendsto _).comp h2).mul tendsto_const_nhds)
  have hlb3 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (h ((w j).value x) • Gφ x))
      atTop (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (h (u x) • Gφ x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => Ch * |dot (g x) (Gφ x)|)
      (fun j => (hb3i j).aestronglyMeasurable)
      ((DE1_integrable_dot hp hg hφ.2.1).abs.const_mul Ch) (fun j => ?_) ?_
    · refine Eventually.of_forall fun x => ?_
      rw [dot_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hCh _) (abs_nonneg _)
    · filter_upwards [hu] with x h2
      simp only [dot_smul]
      exact ((hL.continuous.tendsto _).comp h2).mul tendsto_const_nhds
  -- uniqueness of the limit
  have hR := ((hlb1.add hT3).add hlb3).add hT6
  have heq := tendsto_nhds_unique ((hT1.add hT2).congr hId) hR
  obtain ⟨hd1, -, -, hd4⟩ := DE1_diffuse_product hn Ω hΩ p hp hdiff hf hg hrepr hrep hφ hφb hφc
    hL hM hhM hhm hz
  refine ⟨hT1i, hT2i, hd1, integrable_dirichletCarrier_of_memLp_top hφc hφb μp,
      integrable_dirichletCarrier_of_memLp_top hφc hφb μm,
    ?_⟩
  rw [heq, hd4]
  ring

end PLaplace.DMOP

end
