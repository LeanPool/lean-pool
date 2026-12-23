/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.THyp
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

import LeanPool.SolaUnique.Paper.Excess.Level.Step1
import LeanPool.SolaUnique.Paper.Excess.Level.Step2
import LeanPool.SolaUnique.Paper.Excess.Level.Step3
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevLattice
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Common.ZeroTraceTruncation
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
import LeanPool.SolaUnique.Library.Measure.SignedRadon.Variation
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Upper level measures (`lem:level`)

Lemma `lem:level`, in the setting of Section 7
under Assumption (T), for an integer `ℓ ≥ 1`.

The data fixed before the lemma are arguments, in the form of `lem_trunc`:
* (T) with its constant `M₀`, and the measures `m_k` of Section 7.2;
* `ū̃`, a real Borel `ut` with `T_k ut` the quasi continuous representative of
  `T_k ū` on `𝓜` for every `k > 0` (it exists by `lem_trunc`, (ts1));
* `Dū`, a field `G` with `DT_k ū = 1_{|ū| < k} G` for every `k > 0` (`lem_trunc`, (ts1)); this
  determines `G` a.e. on `Ω`;
* `m_*` of `lem_trunc` (ts2), given by `m_k ⌞ {|ū̃| < k} = m_* ⌞ {|ū̃| < k}` for every `k > 0`;
  since `ū̃` is real valued, this determines `m_*`.

`β_k^+ = m_k ⌞ {ū̃ ≥ k}` (ts3). The conclusion: a nonnegative measure `ς_ℓ` on `𝓜` with
`ς_ℓ(𝓜) ≤ M₀`, not charging polar sets, with `ς_ℓ({ū̃ < ℓ}) = 0`, such that for every real
`k > ℓ` the function `Y_{ℓ,k} = (min{ū, k} - ℓ)_+` lies in `V`, its gradient is
`1_{ℓ < ū < k} Dū`, and `(eq:Y-eq)`
`∫_Ω a(x, DY_{ℓ,k})·Dφ = ∫_{{ℓ < ū̃ < k}} φ dm_* + ∫ φ dβ_k^+ - ∫ φ dς_ℓ` holds for all
`φ ∈ C_c^∞(ℝⁿ)`, also in the Dirichlet problem. The gradient and the equation
are stated for every Sobolev class with value `Y_{ℓ,k}` a.e.; the left integrand is stated
integrable, and the right integrals are of a bounded continuous function against finite measures.
`ς_ℓ` is chosen before `k` and `φ`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace PLaplace.Paper

private theorem upper_level_class {n : ℕ} (P : Problem)
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    {l k : ℝ} (hl : 0 ≤ l) (hk : l < k)
    (W : ↥(P.testSubmodule Ω p))
    (hW : (W : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => trunc k (hl.trans_lt hk) (u x))
    (hG : (fun x => WithLp.ofLp ((W : SobolevSpace Ω p).grad x)) =ᵐ[
      volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => if |u x| < k then G x else 0) :
    (∃ Y : ↥(P.testSubmodule Ω p),
      (Y : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => max (min (u x) k - l) 0) ∧
    ∀ Y : SobolevSpace Ω p,
      Y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => max (min (u x) k - l) 0) →
      (fun x => WithLp.ofLp (Y.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => if l < u x ∧ u x < k then G x else 0 := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let F (t : ℝ) := max (t - l) 0
  have hLip : LipschitzWith 1 F := lipschitzWith_shifted_posPart l
  have hB (t : ℝ) : |F t| ≤ |t| := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_abs_self t]) (abs_nonneg _)
  have he (t : ℝ) : F (trunc k (hl.trans_lt hk) t) = max (min t k - l) 0 := by
    unfold F trunc
    by_cases h : min t k ≤ l
    · have h' : max (-k) (min t k) ≤ l := max_le (by linarith) h
      rw [max_eq_right (sub_nonpos.2 h'), max_eq_right (sub_nonpos.2 h)]
    · rw [show max (-k) (min t k) = min t k from max_eq_right (by linarith [lt_of_not_ge h])]
  have hWv : (fun x => F ((W : SobolevSpace Ω p).value x)) =ᵐ[μ]
      fun x => max (min (u x) k - l) 0 := hW.mono fun x hx => (congrArg F hx).trans (he (u x))
  obtain ⟨Z, hZv, hZg⟩ := exists_sobolev_lipschitz_comp (W : SobolevSpace Ω p) hLip hB
  have hZv' : Z.value =ᵐ[μ] fun x => F ((W : SobolevSpace Ω p).value x) := hZv
  have hZval := hZv'.trans hWv
  constructor
  · cases P with
    | dirichlet =>
      obtain ⟨Z₀, hZ₀⟩ := exists_posPart_zeroTrace hp (LipschitzWith.const (α := Fin n → ℝ) l)
        (fun _ => hl) (show zeroTraceSubspace Ω p from W)
      exact ⟨Z₀, hZ₀.trans hWv⟩
    | neumann => exact ⟨⟨Z, Submodule.mem_top⟩, hZval⟩
  · intro Y hY
    have hYZ := sobolev_ofLp_grad_ae_eq (hY.trans hZval.symm)
    filter_upwards [hYZ, hZg, hW, hG] with x hy hz hw hGx
    change WithLp.ofLp (Y.grad x) = _
    rw [hy, hz, WithLp.ofLp_smul, show deriv F ((W : SobolevSpace Ω p).value x) =
      (if l < (W : SobolevSpace Ω p).value x then 1 else 0) from deriv_shifted_posPart l _,
      hGx]
    by_cases hab : |u x| < k
    · have hWx : (W : SobolevSpace Ω p).value x = u x := by
        rw [hw, trunc, min_eq_left (abs_lt.1 hab).2.le, max_eq_right (abs_lt.1 hab).1.le]
      simp only [hWx, ite_eq_left hab, (abs_lt.1 hab).2, and_true]
      split_ifs <;> simp
    · have hn : ¬ (l < u x ∧ u x < k) := fun H => hab (abs_lt.2 ⟨by linarith [H.1], H.2⟩)
      simp [hab, hn]

private theorem smooth_test_bounds {n : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∃ (K : NNReal) (C : ℝ), LipschitzWith K φ ∧ (∀ x, |φ x| ≤ C) := by
  obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨D, hD⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hφc.fderiv (𝕜 := ℝ))
  refine ⟨D.toNNReal, C, lipschitzWith_of_nnNorm_fderiv_le (hφ.differentiable (by simp))
    (fun x => ?_), fun x => by simpa [Real.norm_eq_abs] using hC x⟩
  exact_mod_cast (hD x).trans (Real.le_coe_toNNReal _)

/-- `lem:level`: the upper level measure `ς_ℓ` and `(eq:Y-eq)`. -/
theorem lem_level {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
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
    -- `Dū` (lem:trunc, (ts1))
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (_hG : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => if |u x| < k then G x else 0)
    -- `m_*` (lem:trunc, (ts2))
    (mstar : SignedMeasure ↥(P.carrier Ω))
    (_hmstar : ∀ k : ℝ, 0 < k →
      (m k).restrict {x | |ut (x : Fin n → ℝ)| < k} =
        mstar.restrict {x | |ut (x : Fin n → ℝ)| < k})
    (ℓ : ℕ) (_hℓ : 1 ≤ ℓ) :
    ∃ ς : Measure ↥(P.carrier Ω),
      ς Set.univ ≤ ENNReal.ofReal M₀ ∧
      (∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) → ς E = 0) ∧
      ς {x | ut (x : Fin n → ℝ) < ℓ} = 0 ∧
      ∀ k : ℝ, (ℓ : ℝ) < k →
        -- `Y_{ℓ,k} ∈ V`
        (∃ Y : ↥(P.testSubmodule Ω p),
          (Y : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            fun x => max (min (u x) k - ℓ) 0) ∧
        ∀ Y : SobolevSpace Ω p,
          Y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            (fun x => max (min (u x) k - ℓ) 0) →
          -- `DY_{ℓ,k} = 1_{ℓ < ū < k} Dū`
          (fun x => WithLp.ofLp (Y.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
            (fun x => if (ℓ : ℝ) < u x ∧ u x < k then G x else 0) ∧
          -- (eq:Y-eq)
          ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            Integrable (fun x => dot (a x (WithLp.ofLp (Y.grad x)))
              (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Y.grad x)))
                (fun i => fderiv ℝ φ x (Pi.single i 1)) =
              (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(mstar.restrict
                  {x | (ℓ : ℝ) < ut (x : Fin n → ℝ) ∧ ut (x : Fin n → ℝ) < k})) +
                (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•((m k).restrict {x | k ≤ ut (x : Fin n → ℝ)})) -
                ∫ x, φ (x : Fin n → ℝ) ∂ς := by
  classical
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let X := ↥(P.carrier Ω)
  let e := levelEnergyDensity a u G (ℓ : ℝ)
  let k₀ := (ℓ : ℝ) + 1
  have hp₁ : 1 < p := one_lt_two.trans hp
  have hℓ₀ : (0 : ℝ) < ℓ := by exact_mod_cast (zero_lt_one.trans_le _hℓ)
  have hk₀ : (ℓ : ℝ) < k₀ := by dsimp [k₀]; linarith
  have hY (k : ℝ) (hk : (ℓ : ℝ) < k) :
      (∃ Y : ↥(P.testSubmodule Ω p),
        (Y : SobolevSpace Ω p).value =ᵐ[μ] fun x => max (min (u x) k - ℓ) 0) ∧
      ∀ Y : SobolevSpace Ω p, Y.value =ᵐ[μ] (fun x => max (min (u x) k - ℓ) 0) →
        (fun x => WithLp.ofLp (Y.grad x)) =ᵐ[μ]
          fun x => if (ℓ : ℝ) < u x ∧ u x < k then G x else 0 := by
    obtain ⟨W, hW, -⟩ := _hT k (hℓ₀.trans hk)
    exact upper_level_class P hΩb hp₁ u G hℓ₀.le hk W hW (_hG k (hℓ₀.trans hk) W hW)
  obtain ⟨hRamp, hId, hLim, ς, hςM, _, hAdmissible⟩ :=
    lem_level.step1 P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0
      u _hu M₀ _hT m _hm ut _hutm _hut G _hG mstar _hmstar ℓ _hℓ hY
  have : IsFiniteMeasure ς := ⟨hςM.trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨Y₀, hY₀⟩ := (hY k₀ hk₀).1
  obtain ⟨hTestEnergy, _, hPolar, _, _, hSupport⟩ :=
    lem_level.step2 P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0
      u _hu M₀ _hT m _hm ut _hutm _hut mstar _hmstar ℓ _hℓ k₀ hk₀ ς hςM
      (hAdmissible k₀ hk₀) Y₀ hY₀
  have hLimSmooth (k : ℝ) (hk : (ℓ : ℝ) < k) (Y : SobolevSpace Ω p)
      (hYv : Y.value =ᵐ[μ] (fun x => max (min (u x) k - ℓ) 0))
      (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
      Integrable (fun x => dot (a x (WithLp.ofLp (Y.grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1))) μ ∧
      Tendsto (fun ε : ℝ => ∫ x, φ x * e ε x ∂μ) (𝓝[>] 0)
        (𝓝 ((∫ᵛ x, φ (x : Fin n → ℝ) ∂<•((m k).restrict {x | (ℓ : ℝ) < ut (x : Fin n → ℝ)})) -
          ∫ x, dot (a x (WithLp.ofLp (Y.grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1)) ∂μ)) := by
    obtain ⟨K, C, hLip, hC⟩ := smooth_test_bounds hφ hφc
    have h := hLim k hk Y hYv φ K hLip ⟨C, hC⟩
    simpa only [(hφ.differentiable (by simp) _).lineDeriv_eq_fderiv] using And.intro h.1 h.2.2
  have hInterior (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ)
      (hφs : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
      Tendsto (fun ε : ℝ => ∫ x, φ x * e ε x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, φ (x : Fin n → ℝ) ∂ς)) := by
    obtain ⟨_, C, _, hC⟩ := smooth_test_bounds hφs hφc
    have hfi (σ : SignedMeasure X) : σ.Integrable (fun x : X => φ x) := by
      rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
      exact Integrable.mono' (integrable_const C)
        (hφs.continuous.measurable.comp measurable_subtype_coe).aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
    have hEq := hTestEnergy φ hφ
    rw [VectorMeasure.integral_sub_vectorMeasure (hfi _) (hfi _),
      VectorMeasure.integral_toSignedMeasure] at hEq
    convert (hLimSmooth k₀ hk₀ Y₀ hY₀ φ hφs hφc).2 using 2
    linarith
  refine ⟨ς, hςM, hPolar, hSupport, ?_⟩
  cases P with
  | neumann =>
    intro k hk
    refine ⟨(hY k hk).1, fun Y hYv => ⟨(hY k hk).2 Y hYv, fun φ hφ _ => ?_⟩⟩
    exact hAdmissible k hk Y hYv φ hφ
  | dirichlet =>
    obtain ⟨V, hV, -⟩ := _hT ℓ hℓ₀
    obtain ⟨W, hW, -⟩ := _hT k₀ (hℓ₀.trans hk₀)
    have hStep3 := lem_level.step3 Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth
      u ut _hutm G m mstar _hmstar ℓ _hℓ M₀ V hV W hW hRamp
      (fun ε hε he φ K hLip hB => (hId k₀ hk₀ W hW ε hε
        (by dsimp [k₀]; linarith) φ K hLip hB).2.2)
      ⟨Y₀, hY₀⟩ ς (fun φ hφ => hInterior φ hφ hφ.1 hφ.2.1) hLimSmooth
    intro k hk
    exact ⟨(hY k hk).1, fun Y hYv => ⟨(hY k hk).2 Y hYv,
      fun φ hφ hφc => hStep3.2.2 k hk Y hYv φ hφ hφc⟩⟩

end PLaplace.Paper

end
