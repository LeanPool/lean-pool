/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Frozen.Theorem.AbsoluteRenormalizedNeumannWellPosed
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.WeakGradient
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Paper.Pure.Compact
import LeanPool.SolaUnique.Paper.Pure.PureEq.UnitBump.Spec
import LeanPool.SolaUnique.Paper.Approximations.ScR.CorrectedEquations
import LeanPool.SolaUnique.Paper.Approximations.ScR.LoadDensity
import LeanPool.SolaUnique.Paper.Approximations.ScR.PureLimits
import LeanPool.SolaUnique.Paper.Approximations.ScR.StrictDiagonal
import LeanPool.SolaUnique.Paper.Approximations.ScR.IdentifyNeumann
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Selection by weak Neumann approximations
-/

public section

open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal

namespace PLaplace.Provider

open PLaplace.Paper

private theorem dense_neumann_tests {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) :
    ∃ tests : ℕ → C(↥(Problem.neumann.carrier Ω), ℝ),
      ∀ φ : C(↥(Problem.neumann.carrier Ω), ℝ), ∀ ε > 0,
        ∃ i, ∀ x, |tests i x - φ x| ≤ ε := by
  let X := ↥(Problem.neumann.carrier Ω)
  have : CompactSpace X := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  refine ⟨denseSeq C(X, ℝ), fun φ ε hε => ?_⟩
  obtain ⟨i, hi⟩ := (denseRange_denseSeq C(X, ℝ)).exists_dist_lt φ hε
  refine ⟨i, fun x => ?_⟩
  rw [dist_comm, dist_eq_norm] at hi
  exact ((denseSeq C(X, ℝ) i - φ).norm_coe_le_norm x).trans hi.le

private theorem remainder_load {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {Q : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hQ : IsCaratheodory Ω Q)
    {M : (Fin n → ℝ) → ℝ} (hM : MemLp M (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hbound : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z, len (Q x z) ≤ M x)
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : AEStronglyMeasurable g (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∃ R : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ,
      ∀ φ : Problem.neumann.testSubmodule Ω p,
        Integrable (fun x => dot (Q x (g x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        R φ = ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (Q x (g x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let E := EuclideanSpace ℝ (Fin n)
  let q := ENNReal.ofReal (p / (p - 1))
  have : ENNReal.HolderConjugate q (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent hp).symm.ennrealOfReal
  have : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr
    ((le_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith))⟩
  let A (x : Fin n → ℝ) : E := WithLp.toLp 2 (Q x (g x))
  have hA : MemLp A q μ := by
    refine hM.of_le ((PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
      (aestronglyMeasurable_caratheodory_comp hQ hg)) ?_
    filter_upwards [hbound] with x hx
    exact (norm_toLp_eq_len _).le.trans ((hx _).trans (Real.le_norm_self _))
  let D : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] Lp E (ENNReal.ofReal p) μ :=
    ((ContinuousLinearMap.snd ℝ (Lp ℝ (ENNReal.ofReal p) μ) (Lp E (ENNReal.ofReal p) μ)).comp
      ((WithLp.prodContinuousLinearEquiv (ENNReal.ofReal p) ℝ _ _).toContinuousLinearMap.comp
        (sobolevSubmodule Ω p).subtypeL)).comp (Problem.neumann.testSubmodule Ω p).subtypeL
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  refine ⟨(B.lpPairing μ q (ENNReal.ofReal p) (hA.toLp A)).comp D, fun φ => ?_⟩
  have heq : (fun x => B ((hA.toLp A) x) ((φ : SobolevSpace Ω p).grad x)) =ᵐ[μ]
      fun x => dot (Q x (g x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) := by
    filter_upwards [hA.coeFn_toLp] with x hx
    rw [hx]
    change inner ℝ (A x) ((φ : SobolevSpace Ω p).grad x) = _
    rw [PiLp.inner_apply, dot]
    exact Finset.sum_congr rfl fun i _ => Real.inner_apply _ _
  refine ⟨(memLp_one_iff_integrable.mp
    (B.memLp_of_bilin 1 (Lp.memLp (hA.toLp A)) (Lp.memLp (φ : SobolevSpace Ω p).grad))).congr
        heq, ?_⟩
  change B.lpPairing μ q (ENNReal.ofReal p) (hA.toLp A) (φ : SobolevSpace Ω p).grad = _
  rw [B.lpPairing_eq_integral]
  exact integral_congr_ae heq

private theorem tendsto_zero_of_norm_rpow_le {E : Type*} [NormedAddCommGroup E]
    {d : ℕ → E} {r : ℝ} (hr : 0 < r) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {c : ℝ} (hd : ∀ l, ‖d l‖ ^ r ≤ c * ε l) : Tendsto d atTop (𝓝 0) := by
  have hpow : Tendsto (fun l => ‖d l‖ ^ r) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) hd (by simpa only [mul_zero] using hε.const_mul c)
  have hnorm := (Real.continuous_rpow_const (by positivity : 0 ≤ r⁻¹)).continuousAt.tendsto.comp
      hpow
  rw [Real.zero_rpow (inv_ne_zero hr.ne')] at hnorm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  refine hnorm.congr fun l => ?_
  rw [Function.comp_apply, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hr.ne', Real.rpow_one]

private theorem neumann_pure_rows {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    {ν₁ Λ₁ : ℝ} (hν₁ : 0 < ν₁)
    (hbStruct : SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b)
    (lam : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (lams : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
    (henergy : ∀ j, IsEnergyMeasure Problem.neumann Ω hΩb p (lams j))
    (hTV : (⨆ j, (lams j).totalVariation Set.univ) < ⊤)
    (hweak : CarrierMeasureConverges .neumann Ω lams lam)
    (L : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (Ls : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (hLt : Tendsto Ls atTop (𝓝 L))
    (hLsbal : ∀ j, IsNeumannBalanced Ω hΩb p (lams j) (Ls j))
    (v : ℕ → SobolevSpace Ω p)
    (hEq : ∀ j, v j ∈ Problem.neumann.testSubmodule Ω p ∧
      SatisfiesEnergyEquation Problem.neumann Ω hΩb hΩL p b (lams j) (Ls j) (v j))
    (hmean : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (v j).value x = 0)
    (v₀ : (Fin n → ℝ) → ℝ) :
    let P := Problem.neumann
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    Integrable v₀ μ →
    Tendsto (fun j => eLpNorm (fun x => (v j).value x - v₀ x) 1 μ) atTop (𝓝 0) →
    ∃ (f : ℕ → (Fin n → ℝ) → ℝ) (F : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
      (w : ℕ → (Fin n → ℝ) → ℝ) (Dw : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
      (m : ℕ → ℝ → SignedMeasure ↥(P.carrier Ω)) (d : ℕ → SobolevSpace Ω p)
      (T : ℕ → ℕ → SobolevSpace Ω p) (c : ℝ),
      (∀ l, Problem.dirichlet.IsSmoothTest Ω (f l)) ∧
      (∀ l (φ : P.testSubmodule Ω p), F l φ = ∫ x, f l x * (φ : SobolevSpace Ω p).value x ∂μ) ∧
      Tendsto (fun l => ‖F l - L‖) atTop (𝓝 0) ∧
      (∀ l, MemSobolev Ω 1 le_rfl (w l) (Dw l)) ∧
      (∀ l, (d l).value =ᵐ[μ] (fun x => w l x - v₀ x)) ∧
      (∀ l, ‖d l‖ ^ (p - 1) ≤ c * ‖F l - L‖) ∧
      (∀ l k, (T l k).value =ᵐ[μ] fun x => trunc ((k : ℝ) + 1) (by positivity) (w l x)) ∧
      (∀ l k : ℕ, T l k ∈ P.testSubmodule Ω p ∧
        SatisfiesEnergyEquation P Ω hΩb hΩL p b (m l ((k : ℝ) + 1)) 0 (T l k) ∧
        m l ((k : ℝ) + 1) Set.univ = 0) ∧
      ∀ l (ks : ℕ → ℝ), (∀ j, 0 < ks j) → Tendsto ks atTop atTop →
        IsStrictlyConvergent P Ω hΩb
          (fun j => m l (ks j) - (volume.comap
            (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ (fun x => f l x)) lam := by
  dsimp only
  intro hv₀ hvL1
  classical
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let P := Problem.neumann
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have h₁ : 1 < sStar n p hp hpn := (by linarith : 1 < p - 1).trans (sStar_spec n p hp hpn).1
  -- Approximate each corrected load by a balanced smooth density, then take pure limits.
  obtain ⟨η, hη⟩ := exists_isUnitBump Ω hΩc.nonempty
  obtain ⟨f, F, fs, Fs, hf, hfs, hFt, _, _, hmass, hFlim⟩ :=
    (eq_sc_R.load_density P Ω hΩb p hp hpn).2 L Ls hLt η hη lams hLsbal
  have hpureAll := @eq_sc_R.pure_limits n Ω hΩb hΩc hΩL p ‹Fact (1 ≤ p)› hp hpn ν₁ hν₁
  let c := hpureAll.choose
  have hpure := hpureAll.choose_spec.2
  have hfixed (l : ℕ) := hpure P Λ₁ b (fun _ => b) hbStruct (fun _ => hbStruct)
    (hbStruct.1.2.mono fun _ hx _ _ ht => hx.continuousAt.tendsto.comp ht)
    lam lams henergy hTV hweak v v₀ L Ls hEq (fun _ => hmean) hv₀ hvL1
    (f l) (fs l) (F l) (Fs l) (hf l).1 (fun j => (hfs l j).1)
    (fun φ => ((hf l).2 φ).2) (fun j φ => ((hfs l j).2 φ).2) (hFlim l).1
    (fun _ j => (hmass l j).1.trans (hmass l j).2)
    (fun δ hδ => ((hFlim l).2.1.eventually_lt_const (lt_add_of_pos_right _ hδ)).mono fun _ h =>
        h.le)
  have hrows (l : ℕ) :
      ∃ (w : (Fin n → ℝ) → ℝ) (Dw : (Fin n → ℝ) → (Fin n → ℝ))
        (m : ℝ → SignedMeasure ↥(P.carrier Ω)) (d : SobolevSpace Ω p),
        MemSobolev Ω 1 le_rfl w Dw ∧
        d.value =ᵐ[μ] (fun x => w x - v₀ x) ∧ ‖d‖ ^ (p - 1) ≤ c * ‖F l - L‖ ∧
        (∀ k : ℝ, ∀ hk : 0 < k, ∃ T : SobolevSpace Ω p,
          (T.value =ᵐ[μ] fun x => trunc k hk (w x)) ∧
          T ∈ P.testSubmodule Ω p ∧ SatisfiesEnergyEquation P Ω hΩb hΩL p b (m k) 0 T ∧
          m k Set.univ = 0) ∧
        ∀ ks : ℕ → ℝ, (∀ j, 0 < ks j) → Tendsto ks atTop atTop →
          IsStrictlyConvergent P Ω hΩb
            (fun j => m (ks j) - (volume.comap
              (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ (fun x => f l x)) lam := by
    refine (hfixed l).elim fun W hW => ?_
    have hlim := hW.2.2.2.1
    have hclose := hW.2.2.2.2
    refine hlim.elim fun σ hσ => hσ.2.elim fun w hDw => hDw.elim fun Dw hw =>
      hw.2.elim fun m hm => ?_
    have hwSob := (hw.1 1 le_rfl h₁).1
    have hwL1 := (hw.1 1 le_rfl h₁).2.1
    refine (hclose σ hσ.1 w (hwSob.1.integrable (by simp))
      (by simpa only [ENNReal.ofReal_one] using hwL1)).elim fun d hd => ?_
    refine ⟨w, Dw, m, d, hwSob, hd.1, ?_, ?_, hm.2⟩
    · exact hd.2
    · intro k hk
      have hkT := hm.1 k hk
      refine hkT.2.2.1.elim fun T hT => ?_
      exact ⟨T, hT, (hkT.2.2.2 T hT).1, (hkT.2.2.2 T hT).2, hkT.2.1 rfl⟩
  choose w Dw m d hw hd hdB htrunc hm using hrows
  have htruncNat (l k : ℕ) := htrunc l ((k : ℝ) + 1) (by positivity)
  choose T hT hTm using htruncNat
  exact ⟨f, F, w, Dw, m, d, T, c, (fun l => (hf l).1), (fun l φ => ((hf l).2 φ).2),
    hFt, hw, hd, hdB, hT, hTm, hm⟩

private theorem strict_approximation_from_centered {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (a b Q : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    {ν₁ Λ₁ C_P : ℝ} (hν₁ : 0 < ν₁)
    (hbStruct : SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b)
    (hQ : IsCaratheodory Ω Q)
    (lam : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (lams : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
    (henergy : ∀ j, IsEnergyMeasure Problem.neumann Ω hΩb p (lams j))
    (hTV : (⨆ j, (lams j).totalVariation Set.univ) < ⊤)
    (hweak : CarrierMeasureConverges .neumann Ω lams lam)
    (ℒ L R : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (Ls : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (hLt : Tendsto Ls atTop (𝓝 L)) (hℒ : ℒ = L + R)
    (hLsbal : ∀ j, IsNeumannBalanced Ω hΩb p (lams j) (Ls j))
    (v : ℕ → SobolevSpace Ω p)
    (hEq : ∀ j, v j ∈ Problem.neumann.testSubmodule Ω p ∧
      SatisfiesEnergyEquation Problem.neumann Ω hΩb hΩL p b (lams j) (Ls j) (v j))
    (hmean : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (v j).value x = 0)
    (v₀ : (Fin n → ℝ) → ℝ) (Dv₀ : (Fin n → ℝ) → (Fin n → ℝ)) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    (∀ᵐ x ∂μ, ∀ z, a x (WithLp.ofLp ((0 : SobolevSpace Ω p).grad x) + z) = b x z + Q x z ∧
      len (Q x z) ≤ C_P * (1 : ℝ) ^ (p - 1)) →
    MemLp (fun _ => C_P * (1 : ℝ) ^ (p - 1)) (ENNReal.ofReal (p / (p - 1))) μ →
    MemSobolev Ω 1 le_rfl v₀ Dv₀ →
    Tendsto (fun j => eLpNorm (fun x => (v j).value x - v₀ x) 1 μ) atTop (𝓝 0) →
    (∀ φ : Problem.neumann.testSubmodule Ω p,
      R φ = ∫ x, dot (Q x (Dv₀ x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) ∂μ) →
    ∃ (lamsDiag : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
      (LsDiag : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
      (T : ℕ → SobolevSpace Ω p),
      IsStrictEnergyApproximationNeumann Ω hΩb hΩL p a lam ℒ lamsDiag LsDiag
        (fun j => T j - ((volume.real (Ω : Set (Fin n → ℝ)))⁻¹ * ∫ x, (T j).value x ∂μ) •
          oneSobolev Ω hΩb p) ∧
      Tendsto (fun j => eLpNorm (fun x => (T j).value x - v₀ x) 1 μ) atTop (𝓝 0) := by
  dsimp only
  intro hsplit₀ hM hSob hvL1 hR
  classical
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let P := Problem.neumann
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hv₀ : Integrable v₀ μ := hSob.1.integrable (by simp)
  have hrowsAll := neumann_pure_rows Ω hΩb hΩc hΩL p hp hpn b hν₁ hbStruct
    lam lams henergy hTV hweak L Ls hLt hLsbal v hEq hmean v₀ hv₀ hvL1
  refine hrowsAll.elim fun f hf' => hf'.elim fun F hF' => hF'.elim fun w hw' =>
    hw'.elim fun Dw hDw' => hDw'.elim fun m hm' => hm'.elim fun d hd' =>
    hd'.elim fun T hT' => hT'.elim fun c hrows => ?_
  have hf := hrows.1
  have hFrep := hrows.2.1
  have hFt := hrows.2.2.1
  have hw := hrows.2.2.2.1
  have hd := hrows.2.2.2.2.1
  have hdB := hrows.2.2.2.2.2.1
  have hT := hrows.2.2.2.2.2.2.1
  have hTm := hrows.2.2.2.2.2.2.2.1
  have hm := hrows.2.2.2.2.2.2.2.2
  have hdt : Tendsto d atTop (𝓝 0) :=
    tendsto_zero_of_norm_rpow_le (d := d) (r := p - 1) (ε := fun l => ‖F l - L‖)
      (c := c) (by linarith) hFt hdB
  have hF : Tendsto F atTop (𝓝 L) :=
    (tendsto_iff_norm_sub_tendsto_zero (f := F) (b := L)).mpr hFt
  -- Choose the strict diagonal with the original field and identify its value limit.
  obtain ⟨tests, hdense⟩ := dense_neumann_tests Ω hΩb
  have hbound : ∀ᵐ x ∂μ, ∀ z, len (Q x z) ≤ C_P * (1 : ℝ) ^ (p - 1) :=
    hsplit₀.mono fun _ hx z => (hx z).2
  choose Rw hRw using fun l => remainder_load (p := p) (by linarith : 1 < p)
    hQ hM hbound (hw l).2.1.aestronglyMeasurable
  choose Rt hRt using fun l k => remainder_load (p := p) (by linarith : 1 < p)
    hQ hM hbound
    ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable (T l k).grad))
  have hdiagExists := eq_sc_R.strict_diagonal P Ω hΩb hΩc hΩL p hp hpn a b Q hQ
    0 (fun _ => rfl) (fun _ => 1) C_P lam ℒ L m f F w Dw v₀ Dv₀ d T R Rw Rt
    (fun i => tests i) (fun i => ⟨(tests i).continuous, fun h => nomatch h⟩)
    (fun φ hφ ε hε => hdense ⟨φ, hφ.1⟩ ε hε) hM hsplit₀
    hf hFrep hF hℒ
    hw hSob hd hdt hT (fun l k => ⟨(hTm l k).1, (hTm l k).2.1, fun _ => (hTm l k).2.2⟩)
    hm hR (fun l φ => (hRw l φ).2) hRt
  refine hdiagExists.elim fun k hk => ?_
  have hstrict := hk.2
  obtain ⟨_, hdiag⟩ := eq_sc_R.diagonal_values Ω hΩb p hp w v₀ k
    (fun l => ‖F l - L‖) hFt c d hv₀ (fun l => (hw l).1.integrable (by simp))
    hd hdB (fun l => (hk.1 l).2.2.2)
  let Td := fun l => T l (k l)
  have hTd : Tendsto (fun l => eLpNorm (fun x => (Td l).value x - v₀ x) 1 μ) atTop (𝓝 0) := by
    refine hdiag.congr fun l => eLpNorm_congr_ae ?_
    filter_upwards [hT l (k l)] with x hx
    exact congrArg (· - v₀ x) hx.symm
  exact ⟨_, _, Td, hstrict, hTd⟩

private theorem identify_neumann_cluster {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hA : IsCaratheodory Ω A) (hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (lam : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (u : (Fin n → ℝ) → ℝ)
    (hu : IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a lam ℒ u)
    (humean : ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0)
    (lams : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (henergy : ∀ j, IsEnergyMeasure Problem.neumann Ω hΩb p (lams j))
    (hTV : (⨆ j, (lams j).totalVariation Set.univ) < ⊤)
    (hweak : CarrierMeasureConverges .neumann Ω lams lam)
    (hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (hbal : ∀ j, IsNeumannBalanced Ω hΩb p (lams j) (ℒs j))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergyNeumannSolution Ω hΩb hΩL p a (lams j) (ℒs j) (U j))
    (hUmean : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (U j).value x = 0)
    (u₀ : (Fin n → ℝ) → ℝ) (Du₀ : (Fin n → ℝ) → (Fin n → ℝ)) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    (∀ᵐ x ∂μ, Tendsto (fun j => (U j).value x) atTop (𝓝 (u₀ x))) →
    (∀ᵐ x ∂μ, Tendsto (fun j => WithLp.ofLp ((U j).grad x)) atTop (𝓝 (Du₀ x))) →
    (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
      MemSobolev Ω s hs u₀ Du₀ ∧
      Tendsto (fun j => eLpNorm (fun x => (U j).value x - u₀ x) (ENNReal.ofReal s) μ +
        eLpNorm (fun x => len (WithLp.ofLp ((U j).grad x) - Du₀ x)) (ENNReal.ofReal s) μ)
        atTop (𝓝 0)) →
    u₀ =ᵐ[μ] u := by
  dsimp only
  intro hval hgrad hconv
  classical
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let P := Problem.neumann
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have h₁ : 1 < sStar n p hp hpn := (by linarith : 1 < p - 1).trans (sStar_spec n p hp hpn).1
  -- Both lifts vanish in the Neumann problem.
  obtain ⟨τ, hτ, hremoved, hmean, hmean₀⟩ :=
    eq_sc_R.trace_removal P Ω hΩb hΩL p hp hpn U u₀ Du₀ hval hgrad hconv hUmean
  let v₀ := fun x => u₀ x - (0 : SobolevSpace Ω p).value x
  let Dv₀ := fun x => Du₀ x - WithLp.ofLp ((0 : SobolevSpace Ω p).grad x)
  obtain ⟨hH, hV, _, _, hDv, hvSob⟩ := hremoved
  have hSob : MemSobolev Ω 1 le_rfl v₀ Dv₀ := (hvSob 1 le_rfl h₁).1
  have hv₀ : Integrable v₀ μ := hSob.1.integrable (by simp)
  have hvL1 : Tendsto (fun j => eLpNorm (fun x => (U (τ j)).value x - v₀ x) 1 μ) atTop (𝓝 0) := by
    simpa only [sub_zero, ENNReal.ofReal_one] using (hvSob 1 le_rfl h₁).2.1
  have h0grad : (fun x => WithLp.ofLp ((0 : SobolevSpace Ω p).grad x)) =ᵐ[μ] (fun _ => 0) := by
    change (fun x => WithLp.ofLp ((0 : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ) x))
        =ᵐ[μ] _
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ] with x hx
    rw [hx, Pi.zero_apply, WithLp.ofLp_zero]
  obtain ⟨ν₁, Λ₁, C_P, hν₁, hν₁le, hΛ₁, _, _, _, _, _, hcenter⟩ :=
    centerlem p hp ν Λ hν hνΛ
  obtain ⟨bField, QField, hsplit, _, _⟩ :=
    hcenter hpn Ω hΩb hΩc hΩL a ha hgrowth (fun _ => 1) aemeasurable_const (fun _ _ => le_rfl)
  let b := bField (fun _ => 0)
  let Q := QField (fun _ => 0)
  obtain ⟨hb, hQ, hsplit⟩ := hsplit (fun _ => 0) aemeasurable_const
    (fun _ _ => by simp [len, dot])
  have hbStruct : SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b := by
    refine ⟨hb, hν₁, hν₁le, hΛ₁, ?_⟩
    filter_upwards [hsplit] with x hx z z₁ z₂
    exact ⟨(hx z z₁ z₂).2.1, (hx z z₁ z₂).2.2.1⟩
  have hsplit₀ : ∀ᵐ x ∂μ, ∀ z,
      a x (WithLp.ofLp ((0 : SobolevSpace Ω p).grad x) + z) = b x z + Q x z ∧
        len (Q x z) ≤ C_P * (1 : ℝ) ^ (p - 1) := by
    filter_upwards [hsplit, h0grad] with x hx hzero z
    simpa only [hzero, zero_add] using
      And.intro (hx z z z).1 (hx z z z).2.2.2
  have hQcont : ∀ᵐ x ∂μ, ∀ (zs : ℕ → Fin n → ℝ) (z : Fin n → ℝ), Tendsto zs atTop (𝓝 z) →
      Tendsto (fun j => Q x (zs j)) atTop (𝓝 (Q x z)) :=
    hQ.2.mono fun _ hx _ _ ht => hx.continuousAt.tendsto.comp ht
  -- Correct the loads using the bounded remainder.
  obtain ⟨hM, _, _, _, R, Rs, hR, _, hLt, hEq, hBal⟩ :=
    eq_sc_R.corrected_equations P Ω hΩb hΩL p hp hpn ν₁ Λ₁ C_P a b Q
      (fun _ => b) (fun _ => Q) (fun _ => 1) 0 (fun _ => 0) (fun j => U (τ j)) Dv₀
      (fun j => lams (τ j)) ℒ (fun j => ℒs (τ j)) (hℒ.comp hτ.tendsto_atTop)
      (fun j => hU (τ j)) hH (Eventually.of_forall fun _ => le_rfl)
      hSob.2.1.aemeasurable hV hDv ⟨fun j => hbal (τ j), hmean⟩
      ⟨hQ, hbStruct, hsplit₀⟩ (fun _ => ⟨hQ, hbStruct, hsplit₀⟩) hQcont
  let L := ℒ - R
  let Ls := fun j => ℒs (τ j) - Rs j
  have hLsbal (j : ℕ) : IsNeumannBalanced Ω hΩb p (lams (τ j)) (Ls j) := by
    change lams (τ j) Set.univ + Ls j ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ = 0
    rw [(hBal.2 j).1, (hBal.2 j).2, add_neg_cancel]
  have hTVτ : (⨆ j, (lams (τ j)).totalVariation Set.univ) < ⊤ :=
    (iSup_le fun j => le_iSup (fun i => (lams i).totalVariation Set.univ) (τ j)).trans_lt hTV
  have hweakτ : CarrierMeasureConverges P Ω (fun j => lams (τ j)) lam :=
    fun φ => (hweak φ).comp hτ.tendsto_atTop
  obtain ⟨lamD, LD, Td, hstrict, hTd⟩ :=
    strict_approximation_from_centered Ω hΩb hΩc hΩL p hp hpn a b Q hν₁ hbStruct hQ
      lam (fun j => lams (τ j)) (fun j => henergy (τ j)) hTVτ hweakτ
      ℒ L R Ls hLt (sub_add_cancel ℒ R).symm hLsbal (fun j => U (τ j))
      (by simpa only [sub_zero] using hEq) (fun j => hUmean (τ j))
      v₀ Dv₀ hsplit₀ hM hSob hvL1 hR
  let Z := fun l => Td l -
    ((volume.real (Ω : Set (Fin n → ℝ)))⁻¹ * ∫ x, (Td l).value x ∂μ) • oneSobolev Ω hΩb p
  have heq := (eq_sc_R.identify_neumann Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth
    hA hhom hrate lam ℒ lams ℒs hweak hℒ hbal u v₀ hu humean lamD LD Td Z hstrict
    (fun _ => rfl) hv₀ hmean₀ hTd).2.2
  have hzero : (0 : SobolevSpace Ω p).value =ᵐ[μ] fun _ => 0 := Lp.coeFn_zero ℝ _ _
  have hv₀u : u₀ =ᵐ[μ] v₀ := hzero.mono fun x hx => (sub_eq_self.mpr hx : v₀ x = u₀ x).symm
  exact hv₀u.trans heq

private theorem tendsto_of_strict_subsequences {α : Type*} [TopologicalSpace α]
    {f : ℕ → α} {x : α}
    (h : ∀ τ : ℕ → ℕ, StrictMono τ →
      ∃ σ : ℕ → ℕ, Tendsto (fun j => f (τ (σ j))) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  refine Filter.tendsto_of_subseq_tendsto fun τ hτ => ?_
  obtain ⟨ρ, _, hτρ⟩ := strictMono_subseq_of_tendsto_atTop hτ
  obtain ⟨σ, hσ⟩ := h (τ ∘ ρ) hτρ
  exact ⟨ρ ∘ σ, hσ⟩

private theorem gradient_eq_of_value_eq {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u v : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemSobolev Ω 1 le_rfl u G) (hv : MemSobolev Ω 1 le_rfl v H)
    (heq : u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v) :
    G =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] H := by
  have hG := hasWeakGradient_congr_ae hu.2.2 heq (EventuallyEq.rfl : G =ᵐ[_] G)
  have hGl := locallyIntegrableOn_of_locallyIntegrable_restrict (hu.2.1.locallyIntegrable (by simp))
  have hHl := locallyIntegrableOn_of_locallyIntegrable_restrict (hv.2.1.locallyIntegrable (by simp))
  simpa only [inf_idem] using ae_eq_of_hasWeakGradient hG hv.2.2 hGl hHl

/-- Theorem `thm3.n` (arbitrary approximations: the Neumann problem). -/
theorem selects_of_weak_neumann {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hA : IsCaratheodory Ω A) (hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
    (hμs : ∀ j, IsEnergyMeasure Problem.neumann Ω hΩb p (μs j))
    (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (hμbd : ∃ M : NNReal, ∀ j, (μs j).totalVariation Set.univ ≤ (M : ENNReal))
    (hμconv : ∀ φ : C(↥(Problem.neumann.carrier Ω), ℝ),
      Tendsto (fun j => ∫ᵛ x, φ x ∂<•(μs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ)))
    (hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (hbal : ∀ j, IsNeumannBalanced Ω hΩb p (μs j) (ℒs j))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergyNeumannSolution Ω hΩb hΩL p a (μs j) (ℒs j) (U j))
    (hUmean : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (U j).value x = 0) :
    IsNeumannBalanced Ω hΩb p μ ℒ ∧
      ∃ u : (Fin n → ℝ) → ℝ,
        (IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ u ∧
          ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0) ∧
        (∀ v : (Fin n → ℝ) → ℝ,
          IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ v ∧
            ∫ x in (Ω : Set (Fin n → ℝ)), v x = 0 →
          v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) ∧
        Selects Ω hΩb p hp hpn a U u := by
  classical
  let P := Problem.neumann
  let mΩ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hbalance := thm3_n.balance Ω hΩb hΩc hΩL p hp hpn μ ℒ μs ℒs hμconv hℒ hbal
  obtain ⟨u, hu, hunique, _, hselect, _, V, _, hstrict⟩ :=
    (absoluteRenormalized_neumann_wellPosed Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A
      ha hgrowth hA hhom hrate μ ℒ).2 hbalance
  -- The strict approximation supplies the weak gradient of the normalized solution.
  obtain ⟨G, hSob, hflux⟩ := hselect _ (fun _ => ℒ) V hstrict
  have h₁ : 1 < sStar n p hp hpn := (by linarith : 1 < p - 1).trans (sStar_spec n p hp hpn).1
  have hTV : (⨆ j, (μs j).totalVariation Set.univ) < ⊤ := by
    obtain ⟨M, hM⟩ := hμbd
    exact (iSup_le hM).trans_lt ENNReal.coe_lt_top
  obtain ⟨⟨_, hfluxBd⟩, hcompact, _⟩ :=
    lem_compact Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ P a ha hgrowth ℒ ℒs μs hμs U
      hU hTV hℒ ⟨hbal, hUmean⟩
  have hUflux (j : ℕ) :
      AEStronglyMeasurable (fun x => a x (WithLp.ofLp ((U j).grad x))) mΩ :=
    aestronglyMeasurable_caratheodory_comp ha
      (memSobolev_of_sobolevSpace (U j)).2.1.aestronglyMeasurable
  have hclusters (τ : ℕ → ℕ) (hτ : StrictMono τ) :
      ∃ σ : ℕ → ℕ, ∃ (v : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)),
        v =ᵐ[mΩ] u ∧ H =ᵐ[mΩ] G ∧
        (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
          MemSobolev Ω s hs v H ∧
          Tendsto (fun j => eLpNorm (fun x => (U (τ (σ j))).value x - v x) (ENNReal.ofReal s) mΩ +
            eLpNorm (fun x => len (WithLp.ofLp ((U (τ (σ j))).grad x) - H x))
              (ENNReal.ofReal s) mΩ) atTop (𝓝 0)) ∧
        (∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
          Tendsto (fun j => eLpNorm
            (fun x => len (a x (WithLp.ofLp ((U (τ (σ j))).grad x)) - a x (H x)))
              (ENNReal.ofReal q) mΩ) atTop (𝓝 0)) := by
    obtain ⟨σ, hσ, v, H, hv, hH, hc, hq⟩ := hcompact τ hτ
    let ρ := τ ∘ σ
    have hρ := (hτ.comp hσ).tendsto_atTop
    have hTVρ : (⨆ j, (μs (ρ j)).totalVariation Set.univ) < ⊤ :=
      (iSup_le fun j => le_iSup (fun i => (μs i).totalVariation Set.univ) (ρ j)).trans_lt hTV
    have hvu := identify_neumann_cluster Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A
      ha hgrowth hA hhom hrate μ ℒ u hu.1 hu.2 (fun j => μs (ρ j)) (fun j => ℒs (ρ j))
      (fun j => hμs (ρ j)) hTVρ (fun φ => (hμconv φ).comp hρ) (hℒ.comp hρ)
      (fun j => hbal (ρ j)) (fun j => U (ρ j)) (fun j => hU (ρ j)) (fun j => hUmean (ρ j))
      v H hv hH hc
    exact ⟨σ, v, H, hvu, gradient_eq_of_value_eq (hc 1 le_rfl h₁).1 (hSob 1 le_rfl h₁).1 hvu,
        hc, hq⟩
  refine ⟨hbalance, u, hu, hunique, G, ?_, ?_⟩
  · intro s hs hsStar
    refine ⟨(hSob s hs hsStar).1, ?_, ?_⟩
    · refine tendsto_of_strict_subsequences fun τ hτ => ?_
      obtain ⟨σ, v, _, hv, _, hc, _⟩ := hclusters τ hτ
      have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc s hs hsStar).2
        (fun _ => zero_le) (fun _ => le_self_add)
      refine ⟨σ, ht.congr (fun j => eLpNorm_congr_ae ?_)⟩
      filter_upwards [hv] with x hx
      rw [hx]
    · refine tendsto_of_strict_subsequences fun τ hτ => ?_
      obtain ⟨σ, v, H, _, hH, hc, _⟩ := hclusters τ hτ
      have ht : Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U (τ (σ j))).grad x) - H x)
          (ENNReal.ofReal s) mΩ) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc s hs hsStar).2
          (fun _ => zero_le) fun j => ?_
        have hmeas := (memSobolev_of_sobolevSpace (U (τ (σ j)))).2.1.aestronglyMeasurable.sub
          (hc s hs hsStar).1.2.1.aestronglyMeasurable
        exact (eLpNorm_mono_real hmeas (fun x => norm_le_len _)).trans le_add_self
      refine ⟨σ, ht.congr (fun j => eLpNorm_congr_ae ?_)⟩
      filter_upwards [hH] with x hx
      rw [hx]
  · intro q hq hqn
    refine ⟨?_, (hflux q hq hqn).2.1, ?_⟩
    · intro j
      exact (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 (by linarith))).2 <|
        (eLpNorm_mono_real (hUflux j) (fun x => norm_le_len _)).trans_lt
          ((le_iSup (fun j => eLpNorm (fun x => len (a x (WithLp.ofLp ((U j).grad x))))
            (ENNReal.ofReal q) mΩ) j).trans_lt (hfluxBd q hq hqn))
    · refine tendsto_of_strict_subsequences fun τ hτ => ?_
      obtain ⟨σ, _, H, _, hH, hc, hf⟩ := hclusters τ hτ
      have ht : Tendsto (fun j => eLpNorm
          (fun x => a x (WithLp.ofLp ((U (τ (σ j))).grad x)) - a x (H x))
            (ENNReal.ofReal q) mΩ) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf q hq hqn)
          (fun _ => zero_le) fun j => ?_
        exact eLpNorm_mono_real ((hUflux _).sub (aestronglyMeasurable_caratheodory_comp ha
          (hc 1 le_rfl h₁).1.2.1.aestronglyMeasurable)) (fun x => norm_le_len _)
      refine ⟨σ, ht.congr (fun j => eLpNorm_congr_ae ?_)⟩
      filter_upwards [hH] with x hx
      rw [hx]

end PLaplace.Provider

end
