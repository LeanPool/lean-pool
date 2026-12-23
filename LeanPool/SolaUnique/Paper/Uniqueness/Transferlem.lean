/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedDirichletSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedNeumannSolution
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesHomogeneity
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesRate
public import LeanPool.SolaUnique.Paper.Prelim.Centered
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.WeakGradient

/-!
# Transfer of the absolute identities (`transferlem`)

With the standing assumptions of Section 9.2: `a` and `A` satisfy
(growth)–(rate), and `a = b + P` is the decomposition of Lemma `centerlem` with `ξ ≡ 0`, `H ≡ 1`:
`b` and `P` are Carathéodory, `a(x, z) = b(x, z) + P(x, z)` for a.e. `x` and all `z` (sc1), `b` is
centered with constants `ν₁ ∈ (0, 1]`, `Λ₁ ≥ 1` and `|P| ≤ C_P` (sc2), and `b = A + E` is a centered
field with recession rate. The bounded field `P` is called `Pf` here, since `P` names the problem.

`𝒫_u(φ) = -∫_Ω P(x, Du) · Dφ dx` (eq:Pu) is defined for `u ∈ W^{1,1}(Ω)`; `u` is given
with its weak gradient `G`, and `𝒫_u ∈ V'` enters as a functional `Pu` characterized by its values.
The integrand is integrable, since `P` is bounded and `Dφ ∈ Lᵖ(Ω)` on the bounded `Ω`.

The Dirichlet clause keeps the trace: `u` has trace `g` for `a` exactly when it has trace `g` for
`b` (R3 does not involve the field).
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

open Filter Topology
open scoped BoundedContinuousFunction

/-- Adding an integrable function preserves integrability in both directions. -/
private theorem integrable_iff_of_ae_add {X : Type*} [MeasurableSpace X] {m : Measure X}
    {a b d : X → ℝ} (hd : Integrable d m) (heq : a =ᵐ[m] (fun x => b x + d x)) :
    Integrable a m ↔ Integrable b m := by
  constructor
  · intro ha
    refine (ha.sub hd).congr ?_
    filter_upwards [heq] with x hx
    change a x - d x = b x
    rw [hx, add_sub_cancel_right]
  · intro hb
    exact (hb.add hd).congr heq.symm

/-- A bounded field paired with an integrable gradient gives an integrable scalar flux. -/
private theorem integrable_bounded_flux {n : ℕ} {m : Measure (Fin n → ℝ)}
    {F D : (Fin n → ℝ) → (Fin n → ℝ)} {C : ℝ}
    (hF : AEStronglyMeasurable F m) (hD : Integrable D m)
    (hbound : ∀ᵐ x ∂m, len (F x) ≤ C) :
    Integrable (fun x => dot (F x) (D x)) m := by
  refine ((hD.norm.const_mul C).const_mul (n : ℝ)).mono'
    (continuous_dot.comp_aestronglyMeasurable (hF.prodMk hD.aestronglyMeasurable)) ?_
  filter_upwards [hbound] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_dot_le_mul_norm (F x) (D x)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) (Nat.cast_nonneg _))

/-- The normalized integrals of a bounded test against bands of an L¹ density tend to zero.
Only null measurability is needed for the bands. -/
private theorem transfer_band {X : Type*} [MeasurableSpace X] {m : Measure X}
    (S : ℝ → Set X) (hS : ∀ N, NullMeasurableSet (S N) m)
    {ψ a b d : X → ℝ} {M t : ℝ}
    (hψ : AEStronglyMeasurable ψ m) (hψbd : ∀ x, ‖ψ x‖ ≤ M)
    (hd : Integrable d m) (heq : a =ᵐ[m] (fun x => b x + d x)) :
    ((∀ N : ℝ, 0 < N → Integrable (fun x => (S N).indicator a x * ψ x) m) ∧
      Tendsto (fun N : ℝ => N⁻¹ * ∫ x, (S N).indicator a x * ψ x ∂m) atTop (𝓝 t)) ↔
    ((∀ N : ℝ, 0 < N → Integrable (fun x => (S N).indicator b x * ψ x) m) ∧
      Tendsto (fun N : ℝ => N⁻¹ * ∫ x, (S N).indicator b x * ψ x ∂m) atTop (𝓝 t)) := by
  let band (f : X → ℝ) (N : ℝ) (x : X) := (S N).indicator f x * ψ x
  let mass (f : X → ℝ) (N : ℝ) := N⁻¹ * ∫ x, band f N x ∂m
  have hdom (N : ℝ) (x : X) : ‖band d N x‖ ≤ M * ‖d x‖ := by
    have hM : 0 ≤ M := (norm_nonneg (ψ x)).trans (hψbd x)
    by_cases hx : x ∈ S N
    · simpa only [band, Set.indicator_of_mem hx, norm_mul, mul_comm M] using
        mul_le_mul_of_nonneg_left (hψbd x) (norm_nonneg (d x))
    · simpa only [band, Set.indicator_of_notMem hx, zero_mul, norm_zero] using
        mul_nonneg hM (norm_nonneg (d x))
  have hbound : Integrable (fun x => M * ‖d x‖) m := hd.norm.const_mul M
  have hdBand (N : ℝ) : Integrable (band d N) m :=
    hbound.mono' ((hd.aestronglyMeasurable.indicator₀ (hS N)).mul hψ)
      (Eventually.of_forall (hdom N))
  have hband (N : ℝ) : band a N =ᵐ[m] (fun x => band b N x + band d N x) := by
    filter_upwards [heq] with x hx
    by_cases hs : x ∈ S N
    · simp only [band, Set.indicator_of_mem hs, hx, add_mul]
    · simp [band, Set.indicator_of_notMem hs]
  have hi (N : ℝ) : Integrable (band a N) m ↔ Integrable (band b N) m :=
    integrable_iff_of_ae_add (hdBand N) (hband N)
  have he (N : ℝ) (hb : Integrable (band b N) m) : mass a N = mass b N + mass d N := by
    change N⁻¹ * (∫ x, band a N x ∂m) = _
    rw [integral_congr_ae (hband N), integral_add hb (hdBand N), mul_add]
  have hz : Tendsto (mass d) atTop (𝓝 0) := by
    let B := ∫ x, M * ‖d x‖ ∂m
    have hlim : Tendsto (fun N : ℝ => N⁻¹ * B) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_inv_atTop_zero : Tendsto (fun N : ℝ => N⁻¹) atTop (𝓝 0)).mul_const B
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    change ‖N⁻¹ * (∫ x, band d N x ∂m)‖ ≤ N⁻¹ * B
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
    exact mul_le_mul_of_nonneg_left
      ((norm_integral_le_integral_norm _).trans
        (integral_mono_ae (hdBand N).norm hbound (Eventually.of_forall (hdom N))))
      (inv_nonneg.mpr hN.le)
  change ((∀ N : ℝ, 0 < N → Integrable (band a N) m) ∧ Tendsto (mass a) atTop (𝓝 t)) ↔
    ((∀ N : ℝ, 0 < N → Integrable (band b N) m) ∧ Tendsto (mass b) atTop (𝓝 t))
  constructor
  · rintro ⟨ha, hat⟩
    refine ⟨fun N hN => (hi N).1 (ha N hN), ?_⟩
    have ht : Tendsto (fun N => mass a N - mass d N) atTop (𝓝 t) := by
      simpa only [sub_zero] using hat.sub hz
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    rw [he N ((hi N).1 (ha N hN)), add_sub_cancel_right]
  · rintro ⟨hb, hbt⟩
    refine ⟨fun N hN => (hi N).2 (hb N hN), ?_⟩
    have ht : Tendsto (fun N => mass b N + mass d N) atTop (𝓝 t) := by
      simpa only [add_zero] using hbt.add hz
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    exact (he N (hb N hN)).symm

open Classical in
/-- Apply the band estimate to a bounded continuous test extended by zero off the carrier. -/
private theorem transfer_carrier_band {n : ℕ} {m : Measure (Fin n → ℝ)}
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) (φ : s →ᵇ ℝ)
    {v a b d : (Fin n → ℝ) → ℝ} {t : ℝ}
    (hv : AEMeasurable v m) (hd : Integrable d m)
    (heq : a =ᵐ[m] (fun x => b x + d x)) :
    let ψ := fun x => if hx : x ∈ s then φ ⟨x, hx⟩ else 0
    ((∀ N : ℝ, 0 < N → Integrable (fun x =>
      {y | N < v y ∧ v y < 2 * N}.indicator a x * ψ x) m) ∧
      Tendsto (fun N : ℝ => N⁻¹ * ∫ x, {y | N < v y ∧ v y < 2 * N}.indicator a x * ψ x ∂m)
        atTop (𝓝 t)) ↔
    ((∀ N : ℝ, 0 < N → Integrable (fun x =>
      {y | N < v y ∧ v y < 2 * N}.indicator b x * ψ x) m) ∧
      Tendsto (fun N : ℝ => N⁻¹ * ∫ x, {y | N < v y ∧ v y < 2 * N}.indicator b x * ψ x ∂m)
        atTop (𝓝 t)) := by
  let ψ := fun x => if hx : x ∈ s then φ ⟨x, hx⟩ else 0
  have hψ : Measurable ψ := φ.continuous.measurable.dite measurable_const hs
  have hψbd (x : Fin n → ℝ) : ‖ψ x‖ ≤ ‖φ‖ := by
    by_cases hx : x ∈ s
    · simpa only [ψ, dite_eq_left hx] using φ.norm_coe_le_norm ⟨x, hx⟩
    · simp [ψ, hx]
  exact transfer_band (fun N => v ⁻¹' Set.Ioo N (2 * N))
    (fun _ => hv.nullMeasurableSet_preimage measurableSet_Ioo)
    hψ.aestronglyMeasurable hψbd hd heq

private theorem transfer_absolute_conditions {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (a b Pf : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (C : ℝ)
    (hsc : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z, a x z = b x z + Pf x z)
    (hPf : IsCaratheodory Ω Pf)
    (hbd : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z, len (Pf x z) ≤ C)
    (μ : SignedMeasure ↥(P.carrier Ω)) (ℒ Pu : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (huG : MemSobolev Ω 1 le_rfl u G)
    (hPu : ∀ v : ↥(P.testSubmodule Ω p), Pu v =
      -∫ x in (Ω : Set (Fin n → ℝ)), dot (Pf x (G x)) (WithLp.ofLp ((v : SobolevSpace Ω p).grad
          x))) :
    SatisfiesAbsoluteRenormalizedConditions P Ω hΩb hΩL p hp hpn a μ ℒ u ↔
      SatisfiesAbsoluteRenormalizedConditions P Ω hΩb hΩL p hp hpn b μ (ℒ + Pu) u := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hstar : 1 < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by
    have hn : (0 : ℝ) < n := by linarith
    rw [lt_div_iff₀ (by linarith), one_mul]
    nlinarith [mul_pos hn (show 0 < p - 2 by linarith)]
  have hs : MeasurableSet (P.carrier Ω) := by
    cases P
    · exact Ω.isOpen.measurableSet
    · exact isClosed_closure.measurableSet
  unfold SatisfiesAbsoluteRenormalizedConditions
  refine and_congr_right fun humeas => ?_
  refine exists_congr fun H => exists_congr fun ut => exists_congr fun μd =>
    exists_congr fun μp => exists_congr fun μm => ?_
  refine and_congr_right fun _ => and_congr_right fun hSob =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  have hH := hSob 1 le_rfl hstar
  have hGi : Integrable G m := memLp_one_iff_integrable.1 (by simpa using huG.2.1)
  have hHi : Integrable H m := memLp_one_iff_integrable.1 (by simpa using hH.2.1)
  have hHG : H =ᵐ[m] G := by
    simpa only [inf_idem] using ae_eq_of_hasWeakGradient hH.2.2 huG.2.2
      (IntegrableOn.locallyIntegrableOn hHi) (IntegrableOn.locallyIntegrableOn hGi)
  have hF := aestronglyMeasurable_caratheodory_comp hPf hHi.aestronglyMeasurable
  have hbounded : ∀ᵐ x ∂m, len (Pf x (H x)) ≤ C := hbd.mono fun x hx => hx (H x)
  have hflux (D : (Fin n → ℝ) → (Fin n → ℝ)) :
      (fun x => dot (a x (H x)) (D x)) =ᵐ[m]
        (fun x => dot (b x (H x)) (D x) + dot (Pf x (H x)) (D x)) := by
    filter_upwards [hsc] with x hx
    rw [hx (H x)]
    simp [dot, add_mul, Finset.sum_add_distrib]
  have hband := integrable_bounded_flux hF hHi hbounded
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall_congr' fun f => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun η => forall_congr' fun _ => forall_congr' fun v => forall_congr' fun _ =>
      forall_congr' fun ηt => forall_congr' fun _ => ?_
    let D := fun x => WithLp.ofLp ((v : SobolevSpace Ω p).grad x)
    have hDi : Integrable D m := by
      have hv : Integrable (fun x => (v : SobolevSpace Ω p).grad x) m :=
        (Lp.memLp _).integrable (by simpa using ENNReal.ofReal_le_ofReal (Fact.out : 1 ≤ p))
      exact (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.integrable_comp hv
    have hpert := integrable_bounded_flux hF hDi hbounded
    have hload : Pu v = -∫ x, dot (Pf x (H x)) (D x) ∂m := by
      rw [hPu v]
      congr 1
      exact integral_congr_ae (hHG.symm.mono fun x hx => by dsimp [D]; rw [hx])
    have hi := integrable_iff_of_ae_add hpert (hflux D)
    rw [hi]
    refine and_congr_right fun hb => and_congr_right fun _ => ?_
    rw [integral_congr_ae (hflux D), integral_add hb hpert,
      add_apply, hload]
    constructor <;> intro he <;> linarith
  · exact forall_congr' fun φ => transfer_carrier_band hs φ humeas hband (hflux H)
  · exact forall_congr' fun φ => transfer_carrier_band hs φ humeas.neg hband (hflux H)

/-- `transferlem`. A function `u` is an absolute renormalized solution for
`(a, λ, ℒ)` if and only if it is one for `(b, λ, ℒ + 𝒫_u)`, with the same trace `g` in the
Dirichlet problem. -/
theorem transferlem {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hA : IsCaratheodory Ω A) (hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    -- the decomposition `a = b + P` of Lemma `centerlem`
    (b Pf : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν₁ Λ₁ C_P : ℝ)
    (hsc1 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ,
      a x z = b x z + Pf x z)
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b)
    (hPf : IsCaratheodory Ω Pf) (hC_P : 1 ≤ C_P)
    (hPfbd : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ, len (Pf x z) ≤ C_P)
    (hbrate : IsCenteredFieldWithRecessionRate Ω p hp hpn b) :
    -- Dirichlet problem, with the same trace `g`
    (∀ (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
      (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) (g : TraceSpace Ω hΩb hΩL p)
      (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)), MemSobolev Ω 1 le_rfl u G →
      ∀ Pu : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ,
        (∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p), Pu φ =
          -∫ x in (Ω : Set (Fin n → ℝ)),
            dot (Pf x (G x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) →
        (IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g u ↔
          IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn b μ (ℒ + Pu) g u)) ∧
    -- Neumann problem
    (∀ (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
      (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
      (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)), MemSobolev Ω 1 le_rfl u G →
      ∀ Pu : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ,
        (∀ φ : ↥(Problem.neumann.testSubmodule Ω p), Pu φ =
          -∫ x in (Ω : Set (Fin n → ℝ)),
            dot (Pf x (G x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) →
        (IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ u ↔
          IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (ℒ + Pu) u)) := by
  -- The standing structure hypotheses are part of the frozen statement.
  have _ : IsConnected (Ω : Set (Fin n → ℝ)) := hΩc
  have _ :
    IsCaratheodory Ω a ∧ SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a ∧
      IsCaratheodory Ω A ∧ SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A ∧
      SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A ∧ SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b ∧
      1 ≤ C_P ∧ IsCenteredFieldWithRecessionRate Ω p hp hpn b :=
    ⟨ha, hgrowth, hA, hhom, hrate, hb, hC_P, hbrate⟩
  constructor
  · intro μ ℒ g u G huG Pu hPu
    exact and_congr
      (transfer_absolute_conditions .dirichlet Ω hΩb hΩL p hp hpn a b Pf C_P hsc1 hPf hPfbd
        μ ℒ Pu u G huG hPu)
      Iff.rfl
  · intro μ ℒ u G huG Pu hPu
    exact transfer_absolute_conditions .neumann Ω hΩb hΩL p hp hpn a b Pf C_P hsc1 hPf hPfbd
      μ ℒ Pu u G huG hPu

end PLaplace.Paper

end
