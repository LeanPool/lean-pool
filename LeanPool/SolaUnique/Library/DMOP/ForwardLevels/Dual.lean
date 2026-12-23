/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.Holder
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph

/-!
# The level datum acts on the zero-trace space

For a level family obeying the level laws and a height `k > 0`, with `v` the `W^{1,p}_0(Ω)` class
of `T_k u`, the signed measure `α_k = μd ⌊ {-k < U < k} + βp k - βm k` acts on `W^{1,p}_0(Ω)` by
the continuous linear functional `L w = ∫_Ω a(x, Dv) · Dw`
`PLaplace.DMOP.levelDatum_in_dual`.

* `aestronglyMeasurable_comp_of_caratheodory`: a Carathéodory field composed with an a.e.-strongly
  measurable field is a.e.-strongly measurable.
* `eq_zero_of_continuous_coercive`: a continuous field with `b(z) · z ≥ 0` vanishes at `0`; hence
  `a(x, 0) = 0` a.e.
* `sobolev_grad_ae_eq_of_isBounded`: two Sobolev elements with a.e. equal values have a.e. equal
gradients, so
  `Dv = 1_{|u| < k} G` a.e. `TruncationRep`.
* `memLp_flux`: the growth bound puts `a(·, Dv)` in `Lᵖ'`.
* `DL2_exists_functional`: the Hölder pairing of the flux with the gradients of `W^{1,p}_0(Ω)`
  is a continuous linear functional.
* `DL2_isQuasiContinuousOn_of_continuous`: a continuous function is quasi continuous (the
  exceptional open set is empty).

The target: the level law at height `k` gives `L w = ∫ wt dα_k` for bounded `w` (the flux
`a(x, Dv)` equals `1_{|u| < k} a(x, G)` a.e. since `a(x, 0) = 0`), and a smooth test `φ` is a
bounded, continuous, hence quasi continuous version of its graph class, so the smooth clause is
the bounded clause with `wt = φ`.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.DMOP

section DL2Helpers

/-- The Euclidean inner product in coordinates is the frozen dot product. -/
theorem DL2_inner_toLp {n : ℕ} (z : Fin n → ℝ) (e : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (WithLp.toLp 2 z) e = dot z (WithLp.ofLp e) := by
  rw [PiLp.inner_apply, dot]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- The gradient map `W^{1,p}(Ω) → Lᵖ(Ω; ℝⁿ)`, `w ↦ w.grad`, as a continuous linear map. -/
@[expose] noncomputable def DL2_gradCLM {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) [Fact (1 ≤ p)] :
    SobolevSpace Ω p →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
  { toFun := fun w => w.grad
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := (continuous_snd.comp (WithLp.prod_continuous_ofLp _ _ _)).comp
      continuous_subtype_val }

theorem DL2_gradCLM_apply {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (w : SobolevSpace Ω p) : DL2_gradCLM Ω p w = w.grad :=
  rfl

/-- A flux in `Lᵖ'(Ω; ℝⁿ)` pairs with the gradients of `W^{1,p}_0(Ω)` to a continuous linear
functional, with integrable integrands. -/
theorem DL2_exists_functional {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp : 1 < p) {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : MemLp (fun x => WithLp.toLp 2 (f x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∃ L : zeroTraceSubspace Ω p →L[ℝ] ℝ, ∀ w : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (f x) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        L w = ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (f x) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have : ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) :=
    hpq.symm.ennrealOfReal
  have : Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) :=
    ⟨ENNReal.one_le_ofReal.2 (by rw [le_div_iff₀ (by linarith)]; linarith)⟩
  refine ⟨((innerSL ℝ).lpPairing (volume.restrict (Ω : Set (Fin n → ℝ)))
      (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) (hf.toLp _)).comp
      ((DL2_gradCLM Ω p).comp (zeroTraceSubspace Ω p).subtypeL), fun w => ⟨?_, ?_⟩⟩
  · have h := (innerSL ℝ).memLp_of_bilin (r := 1) hf (Lp.memLp (w : SobolevSpace Ω p).grad)
    refine (memLp_one_iff_integrable.1 h).congr (Eventually.of_forall fun x => ?_)
    exact DL2_inner_toLp _ _
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, Submodule.subtypeL_apply, DL2_gradCLM_apply, innerSL_apply_apply]
    exact DL2_inner_toLp _ _

/-- A continuous function is quasi continuous on every set. -/
theorem DL2_isQuasiContinuousOn_of_continuous {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 0 < p)
    (S : Set (Fin n → ℝ)) {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) :
    IsQuasiContinuousOn p S f := by
  intro ε hε
  refine ⟨∅, isOpen_empty, ?_, by simpa using hf.continuousOn⟩
  have h0 : capacity p (∅ : Set (Fin n → ℝ)) ≤ 0 := by
    rw [capacity]
    refine iInf₂_le_of_le (0 : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)
      ⟨∅, isOpen_empty, subset_rfl, by simp⟩ ?_
    simp [Real.zero_rpow hp.ne']
  exact lt_of_le_of_lt h0 (ENNReal.ofReal_pos.2 hε)

end DL2Helpers

/-- For every level family obeying the level laws and every height `k > 0`, with `v` the
`W^{1,p}_0(Ω)` class of `T_k u`, the signed measure
`α_k = μd ⌊ {-k < U < k} + βp k - βm k` acts on `W^{1,p}_0(Ω)` by a continuous linear functional
`L` agreeing with `∫ φ dα_k` on smooth tests; `L w = ∫_Ω a(x, D T_k u) · Dw` for every
`w ∈ W^{1,p}_0(Ω)`, and `L w = ∫ wt dα_k` for every bounded `w` and quasi continuous version `wt`.
-/
theorem levelDatum_in_dual {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν Λ : ℝ) (k₀ : (Fin n → ℝ) → ℝ)
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hc : TruncationRep hn Ω hΩ p hp u G U)
    (hmom : ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      MemLp (fun x => len (G x) ^ (p - 1)) (ENNReal.ofReal q)
        (volume.restrict (Ω : Set (Fin n → ℝ))))
    (βp βm : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hb : LevelLaws hn Ω hΩ p hp a μd μp μm u G U βp βm)
    (k : ℝ) (hk : 0 < k) (v : SobolevSpace Ω p) (hv0 : v ∈ zeroTraceSubspace Ω p)
    (hv : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x))) :
    let α : SignedMeasure ↥(Problem.dirichlet.carrier Ω) :=
      μd.restrict {x | ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧ U (x : Fin n → ℝ) < (k : EReal)} +
        (βp k : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure -
        (βm k : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure
    ∃ L : zeroTraceSubspace Ω p →L[ℝ] ℝ,
      (∀ (φ : (Fin n → ℝ) → ℝ) (w : zeroTraceSubspace Ω p),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
        (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ →
        (fun x => WithLp.ofLp ((w : SobolevSpace Ω p).grad x))
          =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x i => fderiv ℝ φ x (Pi.single i 1)) →
        α.Integrable (fun x => φ (x : Fin n → ℝ)) ∧ L w = ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•α) ∧
      (∀ w : zeroTraceSubspace Ω p,
        Integrable (fun x => dot (a x (WithLp.ofLp (v.grad x)))
            (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        L w = ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp (v.grad x))) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) ∧
      ∀ w : zeroTraceSubspace Ω p,
        MemLp (w : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
          wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (w : SobolevSpace Ω p).value →
          α.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
            L w = ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•α := by
  intro α
  -- the dimension bound, the ellipticity constant, the decomposition, the moments and the
  -- zero trace of `v` are not needed
  have _ := hpn
  have _ := hΛ
  have _ := hd
  have _ := hmom
  have _ := hv0
  obtain ⟨-, -, -, -, htr⟩ := hc
  obtain ⟨-, -, -, -, hlaw⟩ := hb
  obtain ⟨v', -, hv'val, hv'grad, -⟩ := htr k hk
  -- the gradient of `v` is `1_{|u| < k} G`
  have hgrad : (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < k}.indicator G := by
    filter_upwards [sobolev_grad_ae_eq_of_isBounded hΩ v v' (hv.trans hv'val.symm), hv'grad]
        with x h1 h2
    rw [h1]
    exact h2
  -- `a(x, 0) = 0` a.e.
  have hzero : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), a x 0 = 0 := by
    filter_upwards [ha.2, hfield] with x hx hfx
    refine eq_zero_of_continuous_coercive hx fun z => ?_
    exact (mul_nonneg hν.le (Real.rpow_nonneg (Real.sqrt_nonneg _) p)).trans (hfx.2.1 z).1
  -- the flux is in `Lᵖ'` and pairs to `L`
  have hF := memLp_flux hp ha.1 ha.2 hk₀
    (hfield.mono fun x hx z => (hx.2.1 z).2) (Lp.memLp v.grad)
  obtain ⟨L, hL⟩ := DL2_exists_functional (Ω := Ω) hp hF
  -- bounded tests
  have hbdd : ∀ w : zeroTraceSubspace Ω p,
      MemLp (w : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
        wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (w : SobolevSpace Ω p).value →
        α.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
          L w = ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•α := by
    intro w hw wt hwt hwte
    obtain ⟨-, hId, hIp, hIm, heq⟩ :=
      hlaw k hk (w : SobolevSpace Ω p) w.2 hw wt hwt hwte
    have hIp' : (βp k : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure.Integrable
        (fun x => wt (x : Fin n → ℝ)) := by
      simpa [VectorMeasure.Integrable] using hIp
    have hIm' : (βm k : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure.Integrable
        (fun x => wt (x : Fin n → ℝ)) := by
      simpa [VectorMeasure.Integrable] using hIm
    have hIdp := hId.add_vectorMeasure hIp'
    refine ⟨hIdp.sub_vectorMeasure hIm', ?_⟩
    rw [VectorMeasure.integral_sub_vectorMeasure hIdp hIm',
      VectorMeasure.integral_add_vectorMeasure hId hIp',
      VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure, ← heq,
      (hL w).2]
    refine integral_congr_ae ?_
    filter_upwards [hgrad, hzero] with x h1 h2
    rw [h1]
    by_cases hx : |u x| < k
    · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hx),
        Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hx)]
    · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx),
        Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx), h2]
      simp [dot]
  refine ⟨L, fun φ w hφ hφc _ hwv _ => ?_, fun w => hL w, hbdd⟩
  have hφb : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _
  exact hbdd w (hφb.ae_eq hwv.symm) φ
    (DL2_isQuasiContinuousOn_of_continuous (by linarith) _ hφ.continuous) hwv.symm

end PLaplace.DMOP

end
