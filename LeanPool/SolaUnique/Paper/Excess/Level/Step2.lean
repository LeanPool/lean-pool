/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.THyp
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure
import LeanPool.SolaUnique.Paper.Prelim.Chain
import LeanPool.SolaUnique.Paper.Prelim.Qc.ClosureRepresentative
import LeanPool.SolaUnique.Paper.Prelim.Qc.Identities
import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.RampTests
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ProductTests
import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
import LeanPool.SolaUnique.Library.Common.Sobolev.MeasureBasics
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import LeanPool.SolaUnique.Library.Measure.SignedRadon.Variation

/-!
# Upper level measures, Step 2: properties of `ς_ℓ` (`lem:level#step2`)

Step 2 of the proof of Lemma `lem:level`, in the setting of
Section 7 under Assumption (T), for an integer `ℓ ≥ 1`.

The data fixed before the lemma are arguments, in the form of `lem_level`: (T) with its constant
`M₀`; the measures `m_k`; the real Borel `ū̃` (`ut`, with `T_k ut` the quasi
continuous representative of `T_k ū` on `𝓜`); `m_*` of `lem_trunc` (ts2). `β_k^+` is
`m_k ⌞ {ū̃ ≥ k}`. `Dū` is not used.

What Step 1 provides and Step 2 uses: a real `k > ℓ` (the arbitrary `k` of Step 1) and a finite
nonnegative measure `ς_ℓ` on `𝓜` with `ς_ℓ(𝓜) ≤ M₀` such that `(eq:Y-eq)` holds for every
admissible `φ` (`P.IsSmoothTest Ω`) and every Sobolev class `Y` with value
`Y_{ℓ,k} = (min{ū, k} - ℓ)_+` a.e., the integrand being integrable.

The conclusion, in the manuscript's order, for every such class `Y` (`DY_{ℓ,k}` is its gradient):
* `𝒯 : φ ↦ ∫_Ω a(x, DY_{ℓ,k})·Dφ` is the finite signed measure `m_k ⌞ {ū̃ > ℓ} - ς_ℓ` on `𝓜`
  (the identity for admissible `φ`), and this measure is an energy measure;
* `ς_ℓ` does not charge polar sets (Borel subsets of `𝓜` with polar image);
* `∫_𝓜 w̃ dς_ℓ = ∫_{ū̃ > ℓ} w̃ dm_k - ∫_Ω a(x, DY_{ℓ,k})·Dw` for all `w ∈ V ∩ L^∞(Ω)` and every
  quasi continuous representative `w̃` of `w` on `𝓜`, all integrands integrable;
* `ς_ℓ({ū̃ ≤ ℓ - δ}) = 0` for every `δ ∈ (0, k]`, hence `ς_ℓ({ū̃ < ℓ}) = 0`.
-/

public section

open MeasureTheory Filter Topology Set PLaplace.DMOP
open scoped ContDiff

namespace PLaplace.Paper

private theorem smooth_test_class {n : ℕ} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    {φ : (Fin n → ℝ) → ℝ} (hφ : P.IsSmoothTest Ω φ) :
    ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) =ᵐ[
        volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1) := by
  cases P with
  | dirichlet =>
    obtain ⟨w, hw, hv, hg⟩ := exists_zeroTrace_of_smooth_compactSupport Ω p
      φ hφ.1 hφ.2.1 hφ.2.2
    exact ⟨⟨w, hw⟩, hv, hg⟩
  | neumann =>
    have hφ' : ContDiff ℝ ∞ φ := hφ
    obtain ⟨χ, hχ, hχc, _, _, U, hU, hcl, _, hχone⟩ :=
      exists_smooth_cutoff_eq_one (G := univ) isOpen_univ hΩb.isCompact_closure (subset_univ _)
    obtain ⟨w, hw, hg⟩ := exists_sobolev_of_smooth_compactSupport (Ω := Ω) (r := p)
      (hχ.mul hφ') (hχc.mul_right (f' := φ))
    have hOn : EqOn (fun x => χ x * φ x) φ U := fun x hx => by simp [hχone x hx]
    have hAe := ae_restrict_mem Ω.isOpen.measurableSet (μ := volume)
    refine ⟨⟨w, Submodule.mem_top⟩, ?_, ?_⟩
    · filter_upwards [hw, hAe] with x hx hxΩ
      exact hx.trans (hOn (hcl (subset_closure hxΩ)))
    · filter_upwards [hg, hAe] with x hx hxΩ
      rw [hx, (hOn.eventuallyEq_of_mem (hU.mem_nhds (hcl (subset_closure hxΩ)))).fderiv_eq]


private theorem flux_pairing {n : ℕ} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (Y : SobolevSpace Ω p) :
    ∃ L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ, ∀ w : ↥(P.testSubmodule Ω p),
      Integrable (fun x => dot (a x (WithLp.ofLp (Y.grad x)))
        (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      L w = ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Y.grad x)))
        (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let r := ENNReal.ofReal p
  let q := ENNReal.ofReal (p / (p - 1))
  let E := EuclideanSpace ℝ (Fin n)
  have hp₁ : 1 < p := one_lt_two.trans hp
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.2 ((one_le_div (sub_pos.mpr hp₁)).2 (by linarith))⟩
  let : q.HolderConjugate r := (Real.HolderConjugate.conjExponent hp₁).symm.ennrealOfReal
  let A (x : Fin n → ℝ) : E := WithLp.toLp 2 (a x (WithLp.ofLp (Y.grad x)))
  have hA : MemLp A q μ := memLp_flux (μ := μ) hp₁ ha.1 ha.2 (memLp_const (1 : ℝ))
    (hg.mono fun _ hx z => (hx z z z).1) (Lp.memLp Y.grad)
  let grad : ↥(P.testSubmodule Ω p) →L[ℝ] Lp E r μ :=
    ((WithLp.sndL r ℝ _ _).comp (sobolevSubmodule Ω p).subtypeL).comp
      (P.testSubmodule Ω p).subtypeL
  let ip : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hip (x y : E) : ip x y = dot (WithLp.ofLp x) (WithLp.ofLp y) := by
    rw [show ip x y = inner ℝ x y from rfl, PiLp.inner_apply]
    unfold dot
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  refine ⟨(ip.lpPairing μ q r (hA.toLp A)).comp grad, fun w => ⟨?_, ?_⟩⟩
  · have h := memLp_one_iff_integrable.1 (ip.memLp_of_bilin 1 hA (Lp.memLp (grad w)))
    exact h.congr (Eventually.of_forall fun x => hip (A x) (grad w x))
  · change ip.lpPairing μ q r (hA.toLp A) (grad w) = _
    rw [ip.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp] with x hx
    rw [hx, hip]
    rfl

private theorem energy_of_flux {n : ℕ} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] {hp : 2 < p} {hpn : p < n}
    {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (Y : SobolevSpace Ω p) (σ : SignedMeasure ↥(P.carrier Ω))
    (hEq : ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
      σ.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      (∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Y.grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1))) = ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•σ) :
    IsEnergyMeasure P Ω hΩb p σ ∧
      ∃ L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ, IsEnergyPairing P Ω hΩb hΩL p σ L ∧
        ∀ w : ↥(P.testSubmodule Ω p),
          Integrable (fun x => dot (a x (WithLp.ofLp (Y.grad x)))
            (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          L w = ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Y.grad x)))
            (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) := by
  obtain ⟨L, hL⟩ := flux_pairing (P := P) hΩb ha hg Y
  have hPair : IsEnergyPairing P Ω hΩb hΩL p σ L := by
    intro φ hφ
    obtain ⟨w, hwv, hwg⟩ := smooth_test_class (p := p) hΩb hφ
    refine ⟨w, hwv, (hEq φ hφ).1, ?_⟩
    rw [(hL w).2, ← (hEq φ hφ).2]
    exact integral_congr_ae (hwg.mono fun x hx => congrArg (dot (a x (WithLp.ofLp (Y.grad x)))) hx)
  refine ⟨⟨‖L‖, ?_⟩, L, hPair, hL⟩
  intro φ hφ
  obtain ⟨w, hwv, hwi, hwe⟩ := hPair φ hφ
  refine ⟨w, hwv, hwi, ?_⟩
  rw [← hwe, ← Real.norm_eq_abs]
  exact @ContinuousLinearMap.le_opNorm ℝ ℝ ↥(P.testSubmodule Ω p) ℝ _ _ _ _
    (Submodule.normedSpace _) _ (RingHom.id ℝ) _ L w

private theorem qe_on_carrier {n : ℕ} {P : Problem} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {R : (Fin n → ℝ) → Prop}
    (hR : QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) R) :
    QuasiEverywhereOn p (P.carrier Ω) R := by
  refine isPolar_mono ?_ hR
  intro x hx
  change x ∈ closure (Ω : Set (Fin n → ℝ)) ∧ ¬ R x
  refine ⟨?_, hx.2⟩
  cases P
  · exact subset_closure hx.1
  · exact hx.1

private theorem restrict_rep {n : ℕ} {P : Problem} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    {W : SobolevSpace Ω p} {F : (Fin n → ℝ) → ℝ}
    (hF : IsQuasiRepOn p Problem.neumann Ω hΩb hΩL W F) :
    IsQuasiRepOn p P Ω hΩb hΩL W F := by
  refine ⟨?_, hF.2.1, fun V g hV hg => qe_on_carrier (hF.2.2 V g hV hg)⟩
  intro ε hε
  obtain ⟨U, hU, hcap, hcont⟩ := hF.1 ε hε
  refine ⟨U, hU, hcap, hcont.mono ?_⟩
  intro x hx
  refine ⟨?_, hx.2⟩
  cases P
  · exact subset_closure hx.1
  · exact hx.1

private theorem product_rep {n : ℕ} {P : Problem} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (W Z : SobolevSpace Ω p)
    {F : (Fin n → ℝ) → ℝ} (hF : IsQuasiRepOn p P Ω hΩb hΩL W F)
    {g : ℝ → ℝ} {K : NNReal} (hg : LipschitzWith K g) (hgB : ∀ t, |g t| ≤ 1)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hZ : Z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => g (W.value x) * φ x)) :
    ∃ f : (Fin n → ℝ) → ℝ, IsQuasiRepOn p P Ω hΩb hΩL Z f ∧
      QuasiEverywhereOn p (P.carrier Ω) (fun x => f x = g (F x) * φ x) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hp₁ : 1 < p := one_lt_two.trans hp
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨f, hf, -⟩ := (lem_qc.closure_representative p hp hpn).1 Ω hΩb hΩc hΩL |>.1 Z
  refine ⟨f, restrict_rep hf, ?_⟩
  cases P with
  | dirichlet =>
    have hQC : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) (fun x => g (F x) * φ x) := by
      intro ε hε
      obtain ⟨O, hO, hcap, hcont⟩ := hF.1 ε hε
      exact ⟨O, hO, hcap, (hg.continuous.comp_continuousOn hcont).mul
        hφ.continuous.continuousOn⟩
    exact Capacity.qe_eq_of_ae_eq hp₁ Ω (restrict_rep (P := .dirichlet) hf).1 hQC
      (hf.2.1.trans (hZ.trans (hF.2.1.mono fun x hx => congrArg (fun r => g r * φ x) hx.symm)))
  | neumann =>
    have hrep := (lem_qc.closure_representative p hp hpn).1 Ω hΩb hΩc hΩL
    have hId := (lem_qc.identities p hp hpn).1 Ω hΩb hΩc hΩL
    obtain ⟨V, hV, -⟩ := exists_sobolev_of_smooth_compactSupport (Ω := Ω) (r := p) hφ hφc
    obtain ⟨v, hv, -⟩ := hrep.1 V
    have hvEq := hrep.2 V φ hφ.continuous.continuousOn hV.symm v hv
    obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    have hVb : MemLp V.value ⊤ μ :=
      MemLp.of_bound (Lp.aestronglyMeasurable _) C (hV.mono fun x hx => hx ▸ hC x)
    obtain ⟨Wc, hWc⟩ := (hId W V F v hF hv).2.1 K g hg |>.1
    obtain ⟨wc, hwc, -⟩ := hrep.1 Wc
    have hwcEq := (hId W V F v hF hv).2.1 K g hg |>.2 Wc hWc wc hwc
    have hWcb : MemLp Wc.value ⊤ μ := MemLp.of_bound (Lp.aestronglyMeasurable _) 1
      (hWc.mono fun x hx => by rw [hx, Real.norm_eq_abs]; exact hgB _)
    have hZc : Z.value =ᵐ[μ] (fun x => Wc.value x * V.value x) := by
      filter_upwards [hZ, hWc, hV] with x hx hxw hxv
      rw [hx, hxw, hxv]
    have hfEq := (hId Wc V wc v hwc hv).2.2.1 hWcb hVb |>.2 Z hZc f hf
    refine isPolar_mono ?_ (isPolar_union hp₁ hfEq (isPolar_union hp₁ hwcEq hvEq))
    intro x hx
    by_contra hn
    have e₁ : f x = wc x * v x := by
      by_contra hh
      exact hn (Or.inl ⟨hx.1, hh⟩)
    have e₂ : wc x = g (F x) := by
      by_contra hh
      exact hn (Or.inr (Or.inl ⟨hx.1, hh⟩))
    have e₃ : v x = φ x := by
      by_contra hh
      exact hn (Or.inr (Or.inr ⟨hx.1, hh⟩))
    exact hx.2 (show f x = g (F x) * φ x by rw [e₁, e₂, e₃])

private theorem lower_level_cutoff {ℓ δ k : ℝ} (hℓ : 0 ≤ ℓ) (hδ : 0 < δ) (hδk : δ ≤ k)
    (hk₀ : 0 < k) :
    let g (t : ℝ) := dl1Cut (-ℓ) (-ℓ + δ) (-t)
    LipschitzWith (Real.toNNReal (-ℓ + δ - (-ℓ))⁻¹) g ∧
      (∀ t, 0 ≤ g t) ∧ (∀ t, |g t| ≤ 1) ∧
      (∀ {t}, ℓ ≤ t → g t = 0) ∧ (∀ {t}, ℓ < t → deriv g t = 0) ∧
      (∀ {t}, t ≤ ℓ - δ → g (trunc k hk₀ t) = 1) := by
  intro g
  have hδ' : -ℓ < -ℓ + δ := by linarith
  have hNeg : LipschitzWith 1 (fun t : ℝ => -t) := LipschitzWith.id.neg
  have hLip : LipschitzWith (Real.toNNReal (-ℓ + δ - (-ℓ))⁻¹) g := by
    simpa only [mul_one, Function.comp_def, g] using (DL1_lipschitz_cut hδ').comp hNeg
  have hgNonneg (t : ℝ) : 0 ≤ g t := DL1_cut_nonneg _ _ _
  have hgB (t : ℝ) : |g t| ≤ 1 := by
    rw [abs_of_nonneg (hgNonneg t)]
    exact DL1_cut_le_one _ _ _
  have hgZero {t : ℝ} (ht : ℓ ≤ t) : g t = 0 :=
    DL1_cut_of_le hδ' (by linarith)
  have hgDeriv {t : ℝ} (ht : ℓ < t) : deriv g t = 0 := by
    have heft : g =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      exact hgZero hr.le
    exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heft).deriv
  have hOne {t : ℝ} (ht : t ≤ ℓ - δ) : g (trunc k hk₀ t) = 1 := by
    apply DL1_cut_of_ge hδ'
    change -ℓ + δ ≤ -(max (-k) (min t k))
    have hmax : max (-k) (min t k) ≤ ℓ - δ :=
      max_le (by linarith) ((min_le_left _ _).trans ht)
    linarith
  exact ⟨hLip, hgNonneg, hgB, @hgZero, @hgDeriv, @hOne⟩

private theorem variation_bound_difference {X : Type*} [MeasurableSpace X]
    (m : SignedMeasure X) (ς : Measure X) [IsFiniteMeasure ς] :
    ς ≤ m.variation + (m - ς.toSignedMeasure).variation := by
  have h : m - (m - ς.toSignedMeasure) = ς.toSignedMeasure := sub_sub_cancel _ _
  simpa only [h, Measure.variation_toSignedMeasure] using
    (VectorMeasure.variation_sub_le (μ := m) (ν := m - ς.toSignedMeasure))

private theorem measure_eq_zero_of_variation_bound {X : Type*} [MeasurableSpace X]
    {μ m σ M : Measure X} {E : Set X} (h : μ ≤ m + σ) (hm : m ≤ M)
    (hM : M E = 0) (hσ : σ E = 0) : μ E = 0 := by
  exact le_antisymm ((h E).trans (by
    rw [add_apply, hσ, add_zero]
    exact (hm E).trans_eq hM)) bot_le

private theorem smooth_test_signed_integrable {n : ℕ} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) (σ : SignedMeasure ↥(P.carrier Ω)) :
    σ.Integrable (fun x => φ (x : Fin n → ℝ)) := by
  let X := ↥(P.carrier Ω)
  have hbounded (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) :
      ∃ D : ℝ, ∀ x : X, ‖φ (x : Fin n → ℝ)‖ ≤ D := by
    have hφc : Continuous φ := by
      cases P
      · exact hφ.1.continuous
      · exact (show ContDiff ℝ ∞ φ from hφ).continuous
    obtain ⟨D, hD⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hφc.continuousOn
    refine ⟨D, fun x => hD _ ?_⟩
    have hx := x.property
    cases P
    · exact subset_closure hx
    · exact hx
  obtain ⟨D, hD⟩ := hbounded φ hφ
  have hm : Measurable φ := by
    cases P
    · exact hφ.1.continuous.measurable
    · exact (show ContDiff ℝ ∞ φ from hφ).continuous.measurable
  let : IsFiniteMeasure σ.variation := σ.totalVariation_eq_variation ▸
    inferInstanceAs (IsFiniteMeasure σ.totalVariation)
  exact Integrable.mono' (integrable_const D)
    (hm.comp measurable_subtypeVal).aestronglyMeasurable (ae_of_all _ hD)

/-- A measure which vanishes on `{f ≤ l - δ}` for all small `δ > 0` vanishes on `{f < l}`. -/
private theorem measure_lt_eq_zero {X : Type*} [MeasurableSpace X] {ς : Measure X} {f : X → ℝ}
    {l k : ℝ} (hk₀ : 0 < k) (h : ∀ δ : ℝ, 0 < δ → δ ≤ k → ς {x | f x ≤ l - δ} = 0) :
    ς {x | f x < l} = 0 := by
  have hsub : {x | f x < l} ⊆ ⋃ j : ℕ, {x | f x ≤ l - k / (j + 1)} := by
    intro x hx
    have hd : 0 < l - f x := sub_pos.2 hx
    obtain ⟨j, hj⟩ := exists_nat_gt (k / (l - f x))
    have hj₁ : 0 < (j : ℝ) + 1 := by positivity
    have hbound : k / ((j : ℝ) + 1) ≤ l - f x := by
      apply (div_le_iff₀ hj₁).2
      have hh := (div_lt_iff₀ hd).1 hj
      nlinarith
    exact Set.mem_iUnion.2 ⟨j, by change f x ≤ l - k / ((j : ℝ) + 1); linarith⟩
  refine measure_mono_null hsub (measure_iUnion_null fun j => h _ (by positivity) ?_)
  exact div_le_self hk₀.le (le_add_of_nonneg_left (Nat.cast_nonneg j))

/-- A compact subset of the carrier has a smooth cutoff which is admissible for the problem. -/
private theorem exists_carrier_cutoff {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    {K : Set ↥(P.carrier Ω)} (hK : IsCompact K) :
    ∃ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (P = .dirichlet → tsupport φ ⊆ (Ω : Set (Fin n → ℝ))) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      ∀ x ∈ K, φ x = 1 := by
  classical
  let G : Set (Fin n → ℝ) := if P = .dirichlet then Ω else univ
  have hG : IsOpen G := by
    cases P <;> simp [G, Ω.isOpen, isOpen_univ]
  have hKG : Subtype.val '' K ⊆ G := by
    rintro x ⟨y, _, rfl⟩
    cases P
    · have hy : (y : Fin n → ℝ) ∈ (Ω : Set (Fin n → ℝ)) := y.property
      rw [show G = (Ω : Set (Fin n → ℝ)) by simp [G]]
      exact hy
    · simp [G]
  obtain ⟨φ, hφ, hφc, hφs, hφr, U, _, hKU, _, hφone⟩ :=
    exists_smooth_cutoff_eq_one hG (hK.image continuous_subtypeVal) hKG
  exact ⟨φ, hφ, hφc, fun hP => by simpa [G, hP] using hφs, hφr,
    fun x hx => hφone _ (hKU ⟨x, hx, rfl⟩)⟩

/-- A Sobolev class with an admissible cutoff as a factor is a test function of the problem. -/
private theorem mem_testSubmodule_of_cutoff {n : ℕ} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)] {Z : SobolevSpace Ω p}
    {h φ : (Fin n → ℝ) → ℝ} (hφc : HasCompactSupport φ)
    (hφs : P = .dirichlet → tsupport φ ⊆ (Ω : Set (Fin n → ℝ)))
    (hZ : Z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => h x * φ x) :
    Z ∈ P.testSubmodule Ω p := by
  cases P with
  | neumann => exact Submodule.mem_top
  | dirichlet =>
    refine mem_zeroTraceSubspace_of_isCompact Z hφc (hφs rfl) ?_
    filter_upwards [hZ] with x hx hx'
    rw [hx, image_eq_zero_of_notMem_tsupport hx', mul_zero]

/-- The flux of `(min(u, k) - l)₊` is orthogonal to the gradient of a test which depends on
`T_k u` through a function vanishing above the level `l`. -/
private theorem lower_level_pairing_eq_zero {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha0 : ∀ᵐ x ∂μ, a x 0 = 0)
    {l k : ℝ} (hk₀ : 0 < k) (hk : l < k) {g : ℝ → ℝ} (hg : ∀ {t}, l ≤ t → g t = 0)
    (hg' : ∀ {t}, l < t → deriv g t = 0) {u y w φ : (Fin n → ℝ) → ℝ}
    {Gy Gw Gz Gφ : (Fin n → ℝ) → (Fin n → ℝ)} (hy : y =ᵐ[μ] fun x => max (min (u x) k - l) 0)
    (hGy : ∀ᵐ x ∂μ, y x = 0 → Gy x = 0) (hw : w =ᵐ[μ] fun x => trunc k hk₀ (u x))
    (hGz : Gz =ᵐ[μ] fun x => g (w x) • Gφ x + φ x • (deriv g (w x) • Gw x)) :
    ∫ x, dot (a x (Gy x)) (Gz x) ∂μ = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hy, hGy, hGz, hw, ha0] with x hx hy hz ht ha0
  by_cases h : l < u x
  · have ht' : l < trunc k hk₀ (u x) := by
      change l < max (-k) (min (u x) k)
      exact (lt_min h hk).trans_le (le_max_right _ _)
    simp [hz, ht, hg ht'.le, hg' ht', dot]
  · have hz' : y x = 0 := by
      rw [hx, max_eq_right (sub_nonpos.2 ((min_le_left _ _).trans (le_of_not_gt h)))]
    simp [hy hz', ha0, dot]

section LevelStep2

variable {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    -- Assumption (T), with its constant `M₀`
    (u : (Fin n → ℝ) → ℝ) (_hu : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (M₀ : ℝ)
    (_hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (u x)) ∧
      ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
        Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
          M₀ * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|))
    -- the measures `m_k`
    (m : ℝ → SignedMeasure ↥(P.carrier Ω))
    (_hm : ∀ (k : ℝ) (hk : 0 < k) (φ : (Fin n → ℝ) → ℝ), P.IsSmoothTest Ω φ →
      (m k).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∀ w : SobolevSpace Ω p,
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k))
    -- `ū̃`
    (ut : (Fin n → ℝ) → ℝ) (_hutm : Measurable ut)
    (_hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x)))

include P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0 u _hu M₀ _hT m _hm ut _hutm _hut

/-- `lem:level#step2`: `𝒯 = m_k ⌞ {ū̃ > ℓ} - ς_ℓ` is an energy measure,
`ς_ℓ` does not charge polar sets, the identity for `w ∈ V ∩ L^∞(Ω)`, and `ς_ℓ({ū̃ < ℓ}) = 0`. -/
theorem lem_level.step2
    -- `m_*` (lem:trunc, (ts2))
    (mstar : SignedMeasure ↥(P.carrier Ω))
    (_hmstar : ∀ k : ℝ, 0 < k →
      (m k).restrict {x | |ut (x : Fin n → ℝ)| < k} =
        mstar.restrict {x | |ut (x : Fin n → ℝ)| < k})
    (ℓ : ℕ) (_hℓ : 1 ≤ ℓ)
    -- the real `k > ℓ` of Step 1
    (k : ℝ) (hk : (ℓ : ℝ) < k)
    -- `ς_ℓ` of Step 1, with (eq:Y-eq) for admissible tests
    (ς : Measure ↥(P.carrier Ω)) [IsFiniteMeasure ς]
    (_hςM : ς Set.univ ≤ ENNReal.ofReal M₀)
    (_hYeq : ∀ Y : SobolevSpace Ω p,
      Y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => max (min (u x) k - ℓ) 0) →
      ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
        Integrable (fun x => dot (a x (WithLp.ofLp (Y.grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Y.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(mstar.restrict
              {x | (ℓ : ℝ) < ut (x : Fin n → ℝ) ∧ ut (x : Fin n → ℝ) < k})) +
            (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•((m k).restrict {x | k ≤ ut (x : Fin n → ℝ)})) -
            ∫ x, φ (x : Fin n → ℝ) ∂ς) :
    ∀ Y : SobolevSpace Ω p,
      Y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => max (min (u x) k - ℓ) 0) →
      -- `𝒯 = m_k ⌞ {ū̃ > ℓ} - ς_ℓ` on admissible tests
      (∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Y.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•((m k).restrict {x | (ℓ : ℝ) < ut (x : Fin n → ℝ)} -
            ς.toSignedMeasure)) ∧
      -- `𝒯` is an energy measure
      IsEnergyMeasure P Ω hΩb p
        ((m k).restrict {x | (ℓ : ℝ) < ut (x : Fin n → ℝ)} - ς.toSignedMeasure) ∧
      -- `ς_ℓ` does not charge polar sets
      (∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) → ς E = 0) ∧
      -- the identity for `w ∈ V ∩ L^∞(Ω)`
      (∀ w : ↥(P.testSubmodule Ω p),
        MemLp (w : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        ∀ f : (Fin n → ℝ) → ℝ, IsQuasiRepOn p P Ω hΩb hΩL (w : SobolevSpace Ω p) f →
          Integrable (fun x : ↥(P.carrier Ω) => f (x : Fin n → ℝ)) ς ∧
          ((m k).restrict {x | (ℓ : ℝ) < ut (x : Fin n → ℝ)}).Integrable
            (fun x => f (x : Fin n → ℝ)) ∧
          Integrable (fun x => dot (a x (WithLp.ofLp (Y.grad x)))
              (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          ∫ x, f (x : Fin n → ℝ) ∂ς =
            (∫ᵛ x, f (x : Fin n → ℝ) ∂<•((m k).restrict {x | (ℓ : ℝ) < ut (x : Fin n → ℝ)})) -
              ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Y.grad x)))
                (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) ∧
      -- `ς_ℓ({ū̃ ≤ ℓ - δ}) = 0` for `0 < δ ≤ k`, hence `ς_ℓ({ū̃ < ℓ}) = 0`
      (∀ δ : ℝ, 0 < δ → δ ≤ k → ς {x | ut (x : Fin n → ℝ) ≤ ℓ - δ} = 0) ∧
      ς {x | ut (x : Fin n → ℝ) < ℓ} = 0 := by
  classical
  intro Y hY
  let X := ↥(P.carrier Ω)
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let f₀ : X → ℝ := fun x => ut x
  let A := {x : X | (ℓ : ℝ) < f₀ x}
  let B := {x : X | (ℓ : ℝ) < f₀ x ∧ f₀ x < k}
  let C := {x : X | k ≤ f₀ x}
  let mA := (m k).restrict A
  let σ := mA - ς.toSignedMeasure
  have hk₀ : 0 < k := lt_of_le_of_lt (by positivity) hk
  have hf₀ : Measurable f₀ := _hutm.comp measurable_subtypeVal
  have hA : MeasurableSet A := measurableSet_lt measurable_const hf₀
  have hsplit : mA = mstar.restrict B + (m k).restrict C :=
    Radon.split_upper_restriction hf₀ (by positivity) hk (m k) mstar (_hmstar k hk₀)
  have hIntegrable (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ)
      (σ : SignedMeasure X) := smooth_test_signed_integrable hΩb φ hφ σ
  have hEq : ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
      (∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Y.grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1))) = ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•σ := by
    intro φ hφ
    rw [(_hYeq Y hY φ hφ).2]
    dsimp only [σ]
    rw [VectorMeasure.integral_sub_vectorMeasure (hIntegrable φ hφ _)
      (hIntegrable φ hφ _), VectorMeasure.integral_toSignedMeasure, hsplit,
      VectorMeasure.integral_add_vectorMeasure (hIntegrable φ hφ _) (hIntegrable φ hφ _)]
  obtain ⟨hEnergy, L, hPair, hL⟩ :=
    energy_of_flux hΩb hΩL _ha _hgrowth Y σ (fun φ hφ => ⟨hIntegrable φ hφ σ, hEq φ hφ⟩)
  obtain ⟨W, hW, -⟩ := _hT k hk₀
  obtain ⟨hEnergyM, LM, hPairM, -⟩ :=
    energy_of_flux hΩb hΩL _ha _hgrowth (W : SobolevSpace Ω p) (m k)
      (fun φ hφ => ⟨(_hm k hk₀ φ hφ).1, (_hm k hk₀ φ hφ).2 W hW⟩)
  have hEnergyProps := (energylem_measure Ω hΩb _hΩc hΩL p hp hpn).1
  obtain ⟨hSigmapolar, _, hSigmaact⟩ := hEnergyProps P σ hEnergy
  obtain ⟨hmpolar, _, hmact⟩ := hEnergyProps P (m k) hEnergyM
  have hVars : ς ≤ mA.variation + σ.variation := variation_bound_difference mA ς
  have hRest : mA.variation ≤ (m k).variation :=
    VectorMeasure.variation_restrict_le.trans Measure.restrict_le_self
  have hςpolar (E : Set X) (hE : MeasurableSet E) (hpol : IsPolar p (Subtype.val '' E)) :
      ς E = 0 := by
    have hmZ : (m k).variation E = 0 :=
      (SignedMeasure.totalVariation_eq_variation (m k)) ▸ hmpolar E hE hpol
    have hSigmaZ : σ.variation E = 0 :=
      (SignedMeasure.totalVariation_eq_variation σ) ▸ hSigmapolar E hE hpol
    exact measure_eq_zero_of_variation_bound hVars hRest hmZ hSigmaZ
  have hWT (w : ↥(P.testSubmodule Ω p)) (hw : MemLp (w : SobolevSpace Ω p).value ⊤ μ)
      (f : (Fin n → ℝ) → ℝ) (hf : IsQuasiRepOn p P Ω hΩb hΩL w f) :
      Integrable (fun x : X => f x) ς ∧ mA.Integrable (fun x : X => f x) ∧
      Integrable (fun x => dot (a x (WithLp.ofLp (Y.grad x)))
        (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) μ ∧
      (∫ x : X, f x ∂ς) = (∫ᵛ x : X, f x ∂<•mA) -
        ∫ x, dot (a x (WithLp.ofLp (Y.grad x)))
          (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) ∂μ := by
    obtain ⟨hSigmai, hSigmae⟩ := hSigmaact L hPair w hw f hf
    obtain ⟨hmi, _⟩ := hmact LM hPairM w hw f hf
    have hAi : mA.Integrable (fun x : X => f x) := hmi.mono_measure hRest
    have hςi : Integrable (fun x : X => f x) ς :=
      (hAi.add_measure hSigmai).mono_measure hVars
    refine ⟨hςi, hAi, (hL w).1, ?_⟩
    rw [(hL w).2.symm, hSigmae]
    have hςi' : ς.toSignedMeasure.Integrable (fun x : X => f x) := by
      simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hςi
    dsimp only [σ]
    rw [VectorMeasure.integral_sub_vectorMeasure hAi hςi', VectorMeasure.integral_toSignedMeasure]
    ring
  refine ⟨hEq, hEnergy, hςpolar, hWT, ?_⟩
  have hp₁ : 1 < p := one_lt_two.trans hp
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have : LocallyCompactSpace X := locallyCompactSpace_problemCarrier P Ω
  have hpExp : ENNReal.ofReal 1 ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_le_ofReal (Fact.out : 1 ≤ p)
  have hyJet := memSobolev_of_sobolevSpace Y
  have hyJet₁ : MemSobolev Ω 1 le_rfl Y.value (fun x => WithLp.ofLp (Y.grad x)) :=
    ⟨hyJet.1.mono_exponent hpExp, hyJet.2.1.mono_exponent hpExp, hyJet.2.2⟩
  have hYZero := DL1_grad_eq_zero hyJet₁
  have hshell (δ : ℝ) (hδ : 0 < δ) (hδk : δ ≤ k) :
      ς {x : X | f₀ x ≤ ℓ - δ} = 0 := by
    let S := {x : X | f₀ x ≤ ℓ - δ}
    have hS : MeasurableSet S := measurableSet_le hf₀ measurable_const
    by_contra hn
    obtain ⟨K, hKS, hK, hKpos⟩ :=
      hS.exists_lt_isCompact_of_ne_top (measure_ne_top ς S) (bot_lt_iff_ne_bot.mpr hn)
    obtain ⟨φ, hφ, hφc, hφs, hφr, hφone⟩ := exists_carrier_cutoff P Ω hK
    let g (t : ℝ) := dl1Cut (-(ℓ : ℝ)) (-(ℓ : ℝ) + δ) (-t)
    obtain ⟨hLip, hgNonneg, hgB, hgZero, hgDeriv, hOne⟩ :=
      lower_level_cutoff (ℓ := (ℓ : ℝ)) (by positivity) hδ hδk hk₀
    change ∀ {t}, (ℓ : ℝ) ≤ t → g t = 0 at hgZero
    change ∀ {t}, (ℓ : ℝ) < t → deriv g t = 0 at hgDeriv
    change ∀ {t}, t ≤ (ℓ : ℝ) - δ → g (trunc k hk₀ t) = 1 at hOne
    have hφB : MemLp φ ⊤ μ :=
      MemLp.of_bound hφ.continuous.aestronglyMeasurable 1 (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφr x).1]
        exact (hφr x).2)
    obtain ⟨V, hVv, hVg⟩ := exists_sobolev_of_smooth_compactSupport (Ω := Ω) (r := p) hφ hφc
    have hφJet : MemSobolev Ω p Fact.out φ (fun x i => fderiv ℝ φ x (Pi.single i 1)) := by
      have h := memSobolev_of_sobolevSpace V
      exact ⟨h.1.ae_eq hVv, h.2.1.ae_eq hVg, hasWeakGradient_of_contDiff hφ⟩
    obtain ⟨Z, hZv, hZg⟩ := DE1_comp_mul_jet hΩb hLip hgB hφJet hφB (W : SobolevSpace Ω p)
    let w : ↥(P.testSubmodule Ω p) := ⟨Z, mem_testSubmodule_of_cutoff hφc hφs hZv⟩
    have hwB : MemLp (w : SobolevSpace Ω p).value ⊤ μ :=
      MemLp.of_bound (Lp.aestronglyMeasurable Z.value) 1 (hZv.mono fun x hx => by
        rw [hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφr x).1]
        exact (mul_le_mul_of_nonneg_right (hgB _) (hφr x).1).trans
          (by simpa only [one_mul] using (hφr x).2))
    let Ft (x : Fin n → ℝ) := trunc k hk₀ (ut x)
    obtain ⟨f, hf, hfeq⟩ := product_rep hΩb _hΩc hΩL hp hpn W Z
      (_hut k hk₀ W hW : IsQuasiRepOn p P Ω hΩb hΩL W Ft) hLip hgB hφ hφc hZv
    have hpull : IsPolar p (Subtype.val '' {x : X | ¬ f x = g (Ft x) * φ x}) :=
      isPolar_mono (by rintro x ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩) hfeq
    have hfς : (fun x : X => f x) =ᵐ[ς] fun x => g (Ft x) * φ x :=
      ae_of_isPolar_exception hςpolar hpull
    have hApol (E : Set X) (hE : MeasurableSet E) (hpol : IsPolar p (Subtype.val '' E)) :
        mA.variation E = 0 := by
      apply le_antisymm ((hRest E).trans_eq ?_) bot_le
      rw [← SignedMeasure.totalVariation_eq_variation]
      exact hmpolar E hE hpol
    have hfA : (fun x : X => f x) =ᵐ[mA.variation] fun x => g (Ft x) * φ x :=
      ae_of_isPolar_exception hApol hpull
    have htruncGe (t : ℝ) (ht : (ℓ : ℝ) ≤ t) : (ℓ : ℝ) ≤ trunc k hk₀ t := by
      change (ℓ : ℝ) ≤ max (-k) (min t k)
      exact (le_min ht hk.le).trans (le_max_right _ _)
    have he : ∫ᵛ x : X, f x ∂<•mA = 0 := by
      refine VectorMeasure.integral_eq_zero_of_ae ?_
      have hae : ∀ᵐ x ∂mA.variation, x ∈ A := by
        rw [show mA = (m k).restrict A from rfl, VectorMeasure.variation_restrict hA]
        exact ae_restrict_mem hA
      filter_upwards [hfA, hae] with x hx hxA
      have huℓ : (ℓ : ℝ) < ut x := hxA
      rw [hx]
      change g (trunc k hk₀ (ut x)) * φ x = 0
      rw [hgZero (htruncGe _ huℓ.le), zero_mul]
    have he' : (∫ x, dot (a x (WithLp.ofLp (Y.grad x)))
        (WithLp.ofLp (Z.grad x)) ∂μ) = 0 :=
      lower_level_pairing_eq_zero _ha0 hk₀ hk hgZero hgDeriv hY hYZero hW hZg
    obtain ⟨hfi, _, _, hE⟩ := hWT w hwB f hf
    have hE0 : (∫ x : X, f x ∂ς) = 0 := by
      rw [hE, he, he', sub_zero]
    have hInt : Integrable (fun x : X => g (Ft x) * φ x) ς := hfi.congr hfς
    have hAE : ∀ᵐ x : X ∂ς, g (Ft x) * φ x = 0 := by
      apply (integral_eq_zero_iff_of_nonneg (fun x : X => mul_nonneg (hgNonneg _) (hφr x).1) hInt).1
      rwa [← integral_congr_ae hfς]
    have hKzero : ς K = 0 := by
      refine measure_mono_null (fun x hxK => ?_) (ae_iff.1 hAE)
      have hxS : ut x ≤ (ℓ : ℝ) - δ := hKS hxK
      change g (trunc k hk₀ (ut x)) * φ x ≠ 0
      rw [hOne hxS, hφone x hxK, mul_one]
      exact one_ne_zero
    exact hKpos.ne' hKzero
  exact ⟨hshell, measure_lt_eq_zero hk₀ hshell⟩

end LevelStep2

end PLaplace.Paper

end
