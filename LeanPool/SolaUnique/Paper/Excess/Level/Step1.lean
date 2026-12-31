/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.TEq
public import LeanPool.SolaUnique.Paper.Prelim.Ramps
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import LeanPool.SolaUnique.Paper.Excess.A0.Calculus
import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
import LeanPool.SolaUnique.Paper.Prelim.Qc.ClosureRepresentative
import LeanPool.SolaUnique.Paper.Prelim.Qc.Identities
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Positive
import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.RampTests
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ProductTests
import LeanPool.SolaUnique.Library.Measure.SignedRadon.Dual
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import LeanPool.SolaUnique.Library.Measure.SignedRadon.Variation

/-! # Level: Step1 -/

public section

open MeasureTheory Filter Topology Set PLaplace.DMOP
open scoped ContDiff CompactlySupported ZeroAtInfty

namespace PLaplace.Paper

/-- `lem:level#step1`: the density of energy in the upper ramp. -/
noncomputable def levelEnergyDensity {n : ℕ} (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (ℓ ε : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  if ℓ < u x ∧ u x < ℓ + ε then ε⁻¹ * dot (a x (G x)) (G x) else 0

/-- `lem:level#step1`: the ramp density times volume, on the carrier. -/
noncomputable def levelRampMeasure {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (ℓ ε : ℝ) :
    Measure ↥(P.carrier Ω) :=
  ((volume.restrict (Ω : Set (Fin n → ℝ))).withDensity
    (fun x => ENNReal.ofReal (levelEnergyDensity a u G ℓ ε x))).comap Subtype.val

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
    {φ : (Fin n → ℝ) → ℝ} (hφ : Continuous φ)
    (V : SobolevSpace Ω p) (hV : V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ)
    (hVb : MemLp V.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hZ : Z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => g (W.value x) * φ x)) :
    ∃ f : (Fin n → ℝ) → ℝ, IsQuasiRepOn p P Ω hΩb hΩL Z f ∧
      QuasiEverywhereOn p (P.carrier Ω) (fun x => f x = g (F x) * φ x) := by
  have hp₁ : 1 < p := one_lt_two.trans hp
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨f, hf, -⟩ := (lem_qc.closure_representative p hp hpn).1 Ω hΩb hΩc hΩL |>.1 Z
  refine ⟨f, restrict_rep hf, ?_⟩
  cases P with
  | dirichlet =>
    have hQC : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) (fun x => g (F x) * φ x) := by
      intro ε hε
      obtain ⟨O, hO, hcap, hcont⟩ := hF.1 ε hε
      exact ⟨O, hO, hcap, (hg.continuous.comp_continuousOn hcont).mul
        hφ.continuousOn⟩
    exact Capacity.qe_eq_of_ae_eq hp₁ Ω (restrict_rep (P := .dirichlet) hf).1 hQC
      (hf.2.1.trans (hZ.trans (hF.2.1.mono fun x hx => congrArg (fun r => g r * φ x) hx.symm)))
  | neumann =>
    have hrep := (lem_qc.closure_representative p hp hpn).1 Ω hΩb hΩc hΩL
    have hId := (lem_qc.identities p hp hpn).1 Ω hΩb hΩc hΩL
    obtain ⟨v, hv, -⟩ := hrep.1 V
    have hvEq := hrep.2 V φ hφ.continuousOn hV.symm v hv
    obtain ⟨Wc, hWc⟩ := (hId W V F v hF hv).2.1 K g hg |>.1
    obtain ⟨wc, hwc, -⟩ := hrep.1 Wc
    have hwcEq := (hId W V F v hF hv).2.1 K g hg |>.2 Wc hWc wc hwc
    have hWcb : MemLp Wc.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) := MemLp.of_bound
        (Lp.aestronglyMeasurable _) 1
      (hWc.mono fun x hx => by rw [hx, Real.norm_eq_abs]; exact hgB _)
    have hZc : Z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => Wc.value x * V.value
        x) := by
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

private theorem ramp_eq_cut (l ε : ℝ) (hε : 0 < ε) :
    ramp l ε hε = dl1Cut l (l + ε) := by
  funext t
  have he : l < l + ε := by linarith
  obtain ⟨h0, h1, _⟩ := ramp_spec l ε hε
  rcases le_or_gt t l with h | h
  · rw [h0 t h, DL1_cut_of_le he h]
  rcases le_or_gt (l + ε) t with H | H
  · rw [h1 t H, DL1_cut_of_ge he H]
  rw [DL1_cut_mid he h.le H.le, ramp, max_eq_left (sub_nonneg.2 h.le), add_sub_cancel_left,
    min_eq_right ((div_le_one hε).2 (by linarith))]

theorem ramp_abs_le_one (l ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    |ramp l ε hε t| ≤ 1 := by
  rw [ramp_eq_cut l ε hε, abs_of_nonneg (DL1_cut_nonneg _ _ _)]
  exact DL1_cut_le_one _ _ _

private theorem ramp_trunc {l ε k : ℝ} (hl : 0 ≤ l) (hε : 0 < ε)
    (hek : l + ε < k) (t : ℝ) :
    ramp l ε hε (trunc k (by linarith) t) = ramp l ε hε t := by
  obtain ⟨h0, h1, _⟩ := ramp_spec l ε hε
  by_cases h : t ≤ l
  · rw [h0 t h]
    exact h0 _ (max_le (by linarith) ((min_le_left _ _).trans h))
  by_cases H : k ≤ t
  · rw [h1 t (hek.le.trans H)]
    exact h1 _ (by rw [trunc, min_eq_right H, max_eq_right (by linarith)]; exact hek.le)
  congr 1
  exact DL1_trunc_of_abs_lt (by linarith) (abs_lt.2 ⟨by linarith, lt_of_not_ge H⟩)

private theorem ramp_strip_grad {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    {l ε k : ℝ} (hl : 0 ≤ l) (hε : 0 < ε) (hek : l + ε < k)
    (W : SobolevSpace Ω p)
    (hW : W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => trunc k (by linarith) (u x)))
    (hG : (fun x => WithLp.ofLp (W.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => if |u x| < k then G x else 0) :
    (fun x => deriv (ramp l ε hε) (W.value x) • WithLp.ofLp (W.grad x)) =ᵐ[
      volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => if l < u x ∧ u x < l + ε then ε⁻¹ • G x else 0 := by
  have hzero := grad_zero_on_null_preimage Fact.out (memSobolevLoc_of_sobolevSpace Fact.out W)
    (((Set.finite_singleton (l + ε)).insert l).measure_zero volume)
  have he : l < l + ε := by linarith
  filter_upwards [hW, hG, hzero] with x hx hxG hz
  change deriv (ramp l ε hε) (W.value x) • WithLp.ofLp (W.grad x) =
    (if l < u x ∧ u x < l + ε then ε⁻¹ • G x else 0)
  by_cases h : |u x| < k
  · have hval : W.value x = u x := hx.trans (DL1_trunc_of_abs_lt (by linarith) h)
    by_cases h1 : u x = l
    · have hmem : W.value x ∈ ({l, l + ε} : Set ℝ) := by simp [hval, h1]
      have hzg : WithLp.ofLp (W.grad x) = 0 := hz hmem
      simp [h1, hzg]
    by_cases h2 : u x = l + ε
    · have hmem : W.value x ∈ ({l, l + ε} : Set ℝ) := by simp [hval, h2]
      have hzg : WithLp.ofLp (W.grad x) = 0 := hz hmem
      simp [h2, hzg]
    have hdr := (DL1_hasDerivAt_cut he h1 h2).deriv
    rw [hval, ramp_eq_cut l ε hε, hdr, hxG, ite_eq_left h, add_sub_cancel_left]
    split_ifs <;> simp
  · have hs : ¬ (l < u x ∧ u x < l + ε) := fun H => h (abs_lt.2 ⟨by linarith [H.1], H.2.trans hek⟩)
    simp [hxG, h, hs]

private theorem dot_lipschitz_integrable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ}
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (W : SobolevSpace Ω p) {φ : (Fin n → ℝ) → ℝ} {K : NNReal} (hφ : LipschitzWith K φ) :
    Integrable (fun x => dot (a x (WithLp.ofLp (W.grad x)))
      (fun i => lineDeriv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hp₁ : 1 < p := one_lt_two.trans hp
  have hFlux := memLp_flux (μ := μ) hp₁ ha.1 ha.2 (memLp_const (1 : ℝ))
    (hg.mono fun _ hx z => (hx z z z).1) (Lp.memLp W.grad)
  have hA := hFlux.norm.integrable (ENNReal.one_le_ofReal.2
    ((one_le_div (sub_pos.mpr hp₁)).2 (by linarith)))
  have hD := memLp_lipschitzGrad hφ (μ := μ) ⊤
  refine (hA.const_mul (n * lpNorm (fun x (i : Fin n) => lineDeriv ℝ φ x (Pi.single i 1)) ⊤
      μ)).mono'
    (continuous_dot.comp_aestronglyMeasurable
      (((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable hFlux.aestronglyMeasurable).prodMk
        hD.aestronglyMeasurable)) ?_
  filter_upwards [ae_le_lpNorm_exponent_top hD] with x hx
  rw [Real.norm_eq_abs, norm_ofLp_eq_len, WithLp.ofLp_toLp]
  exact (abs_dot_le_mul_norm _ _).trans (by
    calc _ ≤ (n : ℝ) * (len (a x (WithLp.ofLp (W.grad x))) * _) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (len_nonneg _)) (by positivity)
    _ = _ := by ring)

private theorem ramp_flux_test {n : ℕ} (P : Problem)
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (W : ↥(P.testSubmodule Ω p)) {F : (Fin n → ℝ) → ℝ}
    (hF : IsQuasiRepOn p P Ω hΩb hΩL W F)
    {l ε : ℝ} (hl : 0 ≤ l) (hε : 0 < ε)
    {φ : (Fin n → ℝ) → ℝ} {K : NNReal} (hφ : LipschitzWith K φ) {C : ℝ}
    (hC : ∀ x, |φ x| ≤ C) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let g := ramp l ε hε
    ∃ (Z : ↥(P.testSubmodule Ω p)) (f : (Fin n → ℝ) → ℝ),
      MemLp (Z : SobolevSpace Ω p).value ⊤ μ ∧
      IsQuasiRepOn p P Ω hΩb hΩL Z f ∧
      QuasiEverywhereOn p (P.carrier Ω) (fun x => f x = φ x * g (F x)) ∧
      (fun x => WithLp.ofLp ((Z : SobolevSpace Ω p).grad x)) =ᵐ[μ]
        fun x => g ((W : SobolevSpace Ω p).value x) • (fun i => lineDeriv ℝ φ x (Pi.single i 1)) +
          φ x • (deriv g ((W : SobolevSpace Ω p).value x) • WithLp.ofLp ((W : SobolevSpace Ω
              p).grad x)) := by
  dsimp only
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let g := ramp l ε hε
  let Dφ := fun x (i : Fin n) => lineDeriv ℝ φ x (Pi.single i 1)
  have hp₁ : 1 < p := one_lt_two.trans hp
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hL : LipschitzWith (Real.toNNReal (l + ε - l)⁻¹) g := by
    rw [show g = dl1Cut l (l + ε) from ramp_eq_cut l ε hε]
    exact DL1_lipschitz_cut (by linarith)
  have h0 : g 0 = 0 := (ramp_spec l ε hε).1 0 hl
  have hB := ramp_abs_le_one l ε hε
  have hφB : MemLp φ ⊤ μ := MemLp.of_bound hφ.continuous.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  have hφJet : MemSobolev Ω p Fact.out φ Dφ :=
    ⟨hφB.mono_exponent le_top, memLp_lipschitzGrad hφ _, hasWeakGradient_of_lipschitz hφ⟩
  obtain ⟨V, hVv, -⟩ := exists_sobolev_of_memSobolev_fact hφJet
  obtain ⟨Z, hZv, hZg⟩ := DE1_comp_mul_jet hΩb hL hB hφJet hφB (W : SobolevSpace Ω p)
  have hZMem : Z ∈ P.testSubmodule Ω p := by
    cases P with
    | neumann => exact Submodule.mem_top
    | dirichlet =>
      obtain ⟨Z₀, hZ₀, hZ₀v⟩ := DE1_comp_mul_mem_zero hΩb hp₁ hL h0 hB hφJet hφB
        (W : SobolevSpace Ω p) W.property
      rw [DL1_ext_of_value hΩb (hZv.trans hZ₀v.symm)]
      exact hZ₀
  have hVb : MemLp V.value ⊤ μ := hφB.ae_eq hVv.symm
  obtain ⟨f, hf, hfeq⟩ := product_rep hΩb hΩc hΩL hp hpn W Z hF hL hB hφ.continuous V hVv hVb hZv
  refine ⟨⟨Z, hZMem⟩, f, ?_, hf, ?_, hZg⟩
  · refine MemLp.of_bound (Lp.aestronglyMeasurable Z.value) C (hZv.mono fun x hx => ?_)
    rw [hx, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _)).trans (by simpa using hC x)
  · simpa only [mul_comm] using hfeq

private theorem eventually_ramp (l t : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (if h : 0 < ε then ramp l ε h t else 0) = if l < t then 1 else 0 := by
  by_cases ht : l < t
  · have hδ : 0 < t - l := sub_pos.2 ht
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with ε hε hε'
    change 0 < ε at hε
    simp only [dite_eq_left hε, ite_eq_left ht]
    exact (ramp_spec l ε hε).2.1 t (by linarith [show ε < t - l from hε'])
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
    change 0 < ε at hε
    simp only [dite_eq_left hε, ite_eq_right ht]
    exact (ramp_spec l ε hε).1 t (le_of_not_gt ht)

private theorem ramp_measure_map {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) (l ε : ℝ) :
    (levelRampMeasure P Ω a u G l ε).map Subtype.val =
      (volume.restrict (Ω : Set (Fin n → ℝ))).withDensity
        (fun x => ENNReal.ofReal (levelEnergyDensity a u G l ε x)) := by
  have hc : MeasurableSet (P.carrier Ω) := by
    cases P
    · exact Ω.isOpen.measurableSet
    · exact isClosed_closure.measurableSet
  have hsub : (Ω : Set (Fin n → ℝ)) ⊆ P.carrier Ω := by
    cases P
    · exact Subset.rfl
    · exact subset_closure
  rw [levelRampMeasure, map_comap_subtypeVal hc, restrict_withDensity hc,
      Measure.restrict_restrict hc,
    Set.inter_eq_right.2 hsub]

private theorem compact_smooth_test {n : ℕ} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {φ : (Fin n → ℝ) → ℝ} (hφ : P.IsSmoothTest Ω φ) :
    ∃ (ψ : (Fin n → ℝ) → ℝ) (K : NNReal) (C : ℝ),
      ContDiff ℝ ∞ ψ ∧ LipschitzWith K ψ ∧ (∀ x, |ψ x| ≤ C) ∧
      (∀ x : ↥(P.carrier Ω), ψ x = φ x) ∧
      (∀ x ∈ (Ω : Set (Fin n → ℝ)), fderiv ℝ ψ x = fderiv ℝ φ x) := by
  have hC (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
      ∃ (K : NNReal) (C : ℝ), LipschitzWith K ψ ∧ ∀ x, |ψ x| ≤ C := by
    obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hc
    obtain ⟨D, hD⟩ := (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (hc.fderiv (𝕜 := ℝ))
    refine ⟨D.toNNReal, C, lipschitzWith_of_nnNorm_fderiv_le (hψ.differentiable (by simp))
      (fun x => ?_), fun x => by simpa [Real.norm_eq_abs] using hC x⟩
    exact_mod_cast (hD x).trans (Real.le_coe_toNNReal _)
  cases P with
  | dirichlet =>
    obtain ⟨K, C, hK, hB⟩ := hC φ hφ.1 hφ.2.1
    exact ⟨φ, K, C, hφ.1, hK, hB, fun _ => rfl, fun _ _ => rfl⟩
  | neumann =>
    have hφ' : ContDiff ℝ ∞ φ := hφ
    obtain ⟨χ, hχ, hχc, _, _, U, hU, hcl, _, hχone⟩ :=
      exists_smooth_cutoff_eq_one (G := univ) isOpen_univ hΩb.isCompact_closure (subset_univ _)
    let ψ (x : Fin n → ℝ) := χ x * φ x
    have hψ : ContDiff ℝ ∞ ψ := hχ.mul hφ'
    obtain ⟨K, C, hK, hB⟩ := hC ψ hψ (hχc.mul_right (f' := φ))
    have hOn : EqOn ψ φ U := fun x hx => by simp [ψ, hχone x hx]
    exact ⟨ψ, K, C, hψ, hK, hB, fun x => hOn (hcl x.property),
      fun x hx => (hOn.eventuallyEq_of_mem (hU.mem_nhds (hcl (subset_closure hx)))).fderiv_eq⟩

private theorem c0_of_smooth {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {φ : (Fin n → ℝ) → ℝ} (hφ : P.IsSmoothTest Ω φ) :
    ∃ f : C₀(↥(P.carrier Ω), ℝ), ∀ x : ↥(P.carrier Ω), f x = φ x := by
  cases P with
  | dirichlet => exact ⟨dl1TestC0 φ hφ, fun _ => rfl⟩
  | neumann =>
    have : CompactSpace ↥(Problem.neumann.carrier Ω) := isCompact_iff_compactSpace.1
        hΩb.isCompact_closure
    have hφ' : ContDiff ℝ ∞ φ := hφ
    exact ⟨⟨⟨fun x => φ x, hφ'.continuous.comp continuous_subtypeVal⟩,
      by rw [Filter.cocompact_eq_bot]; exact tendsto_bot⟩, fun _ => rfl⟩

private theorem positive_limit_from_dense {X I : Type*} [MetricSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter I} [l.NeBot] (S : Submodule ℝ C₀(X, ℝ)) (hS : Dense (S : Set C₀(X, ℝ)))
    (hmul : ∀ f ∈ S, f * f ∈ S) (ρ : I → Measure X) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᶠ i in l, ρ i univ ≤ ENNReal.ofReal M)
    (h : ∀ f : S, ∃ t : ℝ, Tendsto (fun i => ∫ x, (f : C₀(X, ℝ)) x ∂ρ i) l (𝓝 t)) :
    ∃ ς : Measure X, ς univ ≤ ENNReal.ofReal M ∧
      ∀ f : C₀(X, ℝ), Tendsto (fun i => ∫ x, f x ∂ρ i) l (𝓝 (∫ x, f x ∂ς)) := by
  choose v hv using h
  let T : S →ₗ[ℝ] ℝ :=
    { toFun := v
      map_add' := fun f g => tendsto_nhds_unique (hv (f + g)) (((hv f).add (hv g)).congr' (by
        filter_upwards [hb] with i hi
        have : IsFiniteMeasure (ρ i) := ⟨hi.trans_lt ENNReal.ofReal_lt_top⟩
        exact (integral_add ((f : C₀(X, ℝ)).toBCF.integrable _)
          ((g : C₀(X, ℝ)).toBCF.integrable _)).symm))
      map_smul' := fun c f => tendsto_nhds_unique (hv (c • f)) (((hv f).const_mul c).congr
        (fun i => (integral_const_mul c (fun x => (f : C₀(X, ℝ)) x)).symm)) }
  have hBound (σ : Measure X) (hσ : σ univ ≤ ENNReal.ofReal M) (f : C₀(X, ℝ)) :
      ‖∫ x, f x ∂σ‖ ≤ M * ‖f‖ := by
    have : IsFiniteMeasure σ := ⟨hσ.trans_lt ENNReal.ofReal_lt_top⟩
    calc ‖∫ x, f x ∂σ‖ ≤ ‖f‖ * σ.real univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ fun x => by
        simpa using f.toBCF.norm_coe_le_norm x)
    _ ≤ M * ‖f‖ := by
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hM hσ) (norm_nonneg _)
  have hT (f : S) : |T f| ≤ (M.toNNReal : ℝ) * ‖(f : C₀(X, ℝ))‖ := by
    rw [Real.coe_toNNReal _ hM, ← Real.norm_eq_abs]
    exact le_of_tendsto (hv f).norm (hb.mono fun i hi => hBound (ρ i) hi f)
  obtain ⟨s, hs, hsM, -⟩ := Radon.existsUnique_of_dense_tests S hS T M.toNNReal hT
  obtain ⟨L, hL⟩ := (Radon.c0Action_bijective (X := X)).1 s
  have hPos : 0 ≤[univ] s := by
    apply VectorMeasure.restrict_le_restrict_of_subset_le
    intro E hE _
    simp only [zero_apply]
    apply M4_nonneg_of_integral_nonneg s ?_ E hE
    intro f hf
    rw [← hL]
    refine M4_nonneg_of_dense hS hmul L L.continuous (fun g hg hg0 => ?_) f hf
    have hev : ∀ᶠ i in l, 0 ≤ ∫ x, g x ∂ρ i :=
      Eventually.of_forall fun _ => integral_nonneg hg0
    have hNonneg : 0 ≤ T ⟨g, hg⟩ := ge_of_tendsto (hv ⟨g, hg⟩) hev
    rwa [← hs, ← hL] at hNonneg
  let ς := s.toMeasureOfZeroLE univ MeasurableSet.univ hPos
  have hς : ς.toSignedMeasure = s := SignedMeasure.toMeasureOfZeroLE_toSignedMeasure s hPos
  have hsV : s.totalVariation = ς := by
    rw [← hς, SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]
  have hςM : ς univ ≤ ENNReal.ofReal M := by
    rw [hsV, Real.coe_toNNReal _ hM, measureReal_def] at hsM
    rwa [← ENNReal.ofReal_toReal (measure_ne_top ς univ), ENNReal.ofReal_le_ofReal_iff hM]
  refine ⟨ς, hςM, fun f => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  let δ := ε / (3 * (M + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.1 (hS f) δ hδ
  have hgLim := hv ⟨g, hg⟩
  have ht : v ⟨g, hg⟩ = ∫ x, g x ∂ς := by
    change T ⟨g, hg⟩ = _
    rw [← hs, ← hς, VectorMeasure.integral_toSignedMeasure]
  rw [ht] at hgLim
  filter_upwards [hb, Metric.tendsto_nhds.1 hgLim δ hδ] with i hi hgi
  have : IsFiniteMeasure (ρ i) := ⟨hi.trans_lt ENNReal.ofReal_lt_top⟩
  have hb' (σ : Measure X) [IsFiniteMeasure σ] (hσ : σ univ ≤ ENNReal.ofReal M) :
      dist (∫ x, f x ∂σ) (∫ x, g x ∂σ) ≤ M * δ := by
    have hfi : Integrable (fun x => f x) σ := f.toBCF.integrable _
    have hgi' : Integrable (fun x => g x) σ := g.toBCF.integrable _
    rw [dist_eq_norm, ← integral_sub hfi hgi']
    refine (hBound σ hσ (f - g)).trans (mul_le_mul_of_nonneg_left ?_ hM)
    rw [← dist_eq_norm]
    exact hd.le
  calc dist (∫ x, f x ∂ρ i) (∫ x, f x ∂ς)
      ≤ dist (∫ x, f x ∂ρ i) (∫ x, g x ∂ρ i) +
        (dist (∫ x, g x ∂ρ i) (∫ x, g x ∂ς) + dist (∫ x, g x ∂ς) (∫ x, f x ∂ς)) :=
      (dist_triangle _ (∫ x, g x ∂ρ i) _).trans
        (add_le_add_right (dist_triangle _ (∫ x, g x ∂ς) _) _)
    _ ≤ M * δ + (δ + M * δ) := by
      rw [dist_comm (∫ x, g x ∂ς) (∫ x, f x ∂ς)]
      exact add_le_add (hb' _ hi) (add_le_add hgi.le (hb' _ hςM))
    _ < ε := by
      have heq : 3 * (M + 1) * δ = ε := by
        unfold δ
        field_simp
      nlinarith

private theorem level_ramp_identity {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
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
    -- `ū~`
    (ut : (Fin n → ℝ) → ℝ)
    (_hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    -- `Dū` (lem:trunc, (ts1))
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (_hG : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => if |u x| < k then G x else 0)
    (ℓ : ℕ) :
    0 ≤ M₀ ∧
    (∀ ε : ℝ, 0 < ε →
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), 0 ≤ levelEnergyDensity a u G ℓ ε x) ∧
      Integrable (levelEnergyDensity a u G ℓ ε) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (∫ x in (Ω : Set (Fin n → ℝ)), levelEnergyDensity a u G ℓ ε x) ≤ M₀) ∧
    -- (eq:level-id), with the weak gradient of each bounded Lipschitz test.
    (∀ (k : ℝ) (hk : (ℓ : ℝ) < k) (W : SobolevSpace Ω p),
      W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k (lt_of_le_of_lt (by positivity) hk) (u x)) →
      ∀ (ε : ℝ) (hε : 0 < ε), ε < k - ℓ →
      ∀ (φ : (Fin n → ℝ) → ℝ) (K : NNReal), LipschitzWith K φ →
        (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
        Integrable (fun x => φ x * levelEnergyDensity a u G ℓ ε x)
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        (m k).Integrable (fun x => φ (x : Fin n → ℝ) * ramp ℓ ε hε (ut x)) ∧
        Integrable (fun x => ramp ℓ ε hε (trunc k (lt_of_le_of_lt (by positivity) hk) (u x)) *
          dot (a x (WithLp.ofLp (W.grad x))) (fun i => lineDeriv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        (∫ x in (Ω : Set (Fin n → ℝ)), φ x * levelEnergyDensity a u G ℓ ε x) =
          (∫ᵛ x, φ (x : Fin n → ℝ) * ramp ℓ ε hε (ut x) ∂<•(m k)) -
          ∫ x in (Ω : Set (Fin n → ℝ)),
            ramp ℓ ε hε (trunc k (lt_of_le_of_lt (by positivity) hk) (u x)) *
              dot (a x (WithLp.ofLp (W.grad x))) (fun i => lineDeriv ℝ φ x (Pi.single i 1))) := by
  classical
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let X := ↥(P.carrier Ω)
  let e := levelEnergyDensity a u G (ℓ : ℝ)
  let D (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :=
    lineDeriv ℝ φ x (Pi.single i 1)
  have := locallyCompactSpace_problemCarrier P Ω
  have hℓ₀ : (0 : ℝ) ≤ ℓ := by positivity
  have hkm := (eq_T_eq P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0
    u _hu M₀ _hT).2.1 m _hm
  have hCoer := (eq_a0.calculus Ω p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0).1
  have hnonneg (ε : ℝ) (hε : 0 < ε) : ∀ᵐ x ∂μ, 0 ≤ e ε x := by
    filter_upwards [hCoer] with x hx
    by_cases h : (ℓ : ℝ) < u x ∧ u x < ℓ + ε
    · have hdot : 0 ≤ dot (a x (G x)) (G x) :=
        (mul_nonneg hν.le (Real.rpow_nonneg (len_nonneg _) _)).trans (hx _)
      simpa only [e, levelEnergyDensity, ite_eq_left h] using mul_nonneg (inv_nonneg.2 hε.le) hdot
    · simp [e, levelEnergyDensity, h]
  have hM : 0 ≤ M₀ := by
    obtain ⟨x, hx⟩ := _hΩc.nonempty
    obtain ⟨φ, hφ, hφc, hφs, hφb, U, _, hU, _, hφone⟩ :=
      exists_smooth_cutoff_eq_one Ω.isOpen (isCompact_singleton (x := x))
          (singleton_subset_iff.2 hx)
    have hTest : P.IsSmoothTest Ω φ := by
      cases P
      · exact ⟨hφ, hφc, hφs⟩
      · exact hφ
    obtain ⟨W, _, hT⟩ := _hT 1 zero_lt_one
    have hsup : (1 : ℝ) ≤ ⨆ y : ↥(Ω : Set (Fin n → ℝ)), |φ y| := by
      have e₁ : φ x = 1 := hφone x (hU (mem_singleton x))
      rw [← abs_one, ← e₁]
      have hb : BddAbove (range (fun y : ↥(Ω : Set (Fin n → ℝ)) => |φ y|)) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨y, rfl⟩
        change |φ (y : Fin n → ℝ)| ≤ 1
        rw [abs_of_nonneg (hφb y).1]
        exact (hφb y).2
      exact le_ciSup hb (⟨x, hx⟩ : ↥(Ω : Set (Fin n → ℝ)))
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hT φ hTest).2)
      (zero_lt_one.trans_le hsup)
    -- (eq:level-id), with the weak gradient of each bounded Lipschitz test.
  have hId : ∀ (k : ℝ) (hk : (ℓ : ℝ) < k) (W : SobolevSpace Ω p),
      W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k (lt_of_le_of_lt (by positivity) hk) (u x)) →
      ∀ (ε : ℝ) (hε : 0 < ε), ε < k - ℓ →
      ∀ (φ : (Fin n → ℝ) → ℝ) (K : NNReal), LipschitzWith K φ →
        (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
        Integrable (fun x => φ x * levelEnergyDensity a u G ℓ ε x)
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        (m k).Integrable (fun x => φ (x : Fin n → ℝ) * ramp ℓ ε hε (ut x)) ∧
        Integrable (fun x => ramp ℓ ε hε (trunc k (lt_of_le_of_lt (by positivity) hk) (u x)) *
          dot (a x (WithLp.ofLp (W.grad x))) (fun i => lineDeriv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        (∫ x in (Ω : Set (Fin n → ℝ)), φ x * levelEnergyDensity a u G ℓ ε x) =
          (∫ᵛ x, φ (x : Fin n → ℝ) * ramp ℓ ε hε (ut x) ∂<•(m k)) -
          ∫ x in (Ω : Set (Fin n → ℝ)),
            ramp ℓ ε hε (trunc k (lt_of_le_of_lt (by positivity) hk) (u x)) *
              dot (a x (WithLp.ofLp (W.grad x))) (fun i => lineDeriv ℝ φ x (Pi.single i 1)) := by
    intro k hk W hW ε hε he φ K hφ hφC
    obtain ⟨C, hC⟩ := hφC
    have hk₀ : 0 < k := hℓ₀.trans_lt hk
    have hek : (ℓ : ℝ) + ε < k := by linarith
    have hm := hkm k hk₀
    let V : ↥(P.testSubmodule Ω p) := ⟨W, (hm.2.2.1 W hW).1⟩
    obtain ⟨Z, f, hZB, hf, hfe, hZg⟩ := ramp_flux_test P hΩb _hΩc hΩL hp hpn V
      (_hut k hk₀ W hW) hℓ₀ hε hφ hC
    let g := ramp (ℓ : ℝ) ε hε
    have hgC : Continuous g := by
      rw [show g = dl1Cut ℓ (ℓ + ε) from ramp_eq_cut ℓ ε hε]
      exact DL1_continuous_cut _ _
    let F (x : X) := φ (x : Fin n → ℝ) * g (ut x)
    have hdiff (E : Set X) (hE : MeasurableSet E) (hpE : IsPolar p (Subtype.val '' E)) :
        (m k).variation E = 0 := by
      rw [← SignedMeasure.totalVariation_eq_variation]
      exact hm.2.2.2.2.1 E hE hpE
    have hfe' : (fun x : X => f x) =ᵐ[(m k).variation] F := by
      have h := ae_of_isPolar_exception hdiff
        (P₀ := fun x : X => f x = φ (x : Fin n → ℝ) * g (trunc k hk₀ (ut x)))
        (isPolar_mono (by rintro x ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩) hfe)
      exact h.mono fun x hx => hx.trans (congrArg (φ (x : Fin n → ℝ) * ·)
        (ramp_trunc hℓ₀ hε hek (ut x)))
    obtain ⟨hZInt, hfInt, hEq⟩ := hm.2.2.2.2.2 W hW Z hZB f hf
    let b x := g (trunc k hk₀ (u x)) * dot (a x (WithLp.ofLp (W.grad x))) (D φ x)
    have hbi : Integrable b μ := by
      refine (dot_lipschitz_integrable hΩb _ha _hgrowth W hφ).bdd_mul (c := 1) ?_
        (Eventually.of_forall fun x => ?_)
      · exact hgC.comp_aestronglyMeasurable
          ((T4_lipschitzWith_trunc k hk₀).continuous.comp_aestronglyMeasurable
              _hu.aestronglyMeasurable)
      · rw [Real.norm_eq_abs]
        exact ramp_abs_le_one _ _ _ _
    have hband := ramp_strip_grad hℓ₀ hε hek W hW (_hG k hk₀ W hW)
    have hsplit : (fun x => dot (a x (WithLp.ofLp (W.grad x)))
        (WithLp.ofLp ((Z : SobolevSpace Ω p).grad x))) =ᵐ[μ] fun x => b x + φ x * e ε x := by
      filter_upwards [hZg, hW, hband, _hG k hk₀ W hW] with x hz hw hb hg
      change deriv g (W.value x) • WithLp.ofLp (W.grad x) =
        (if (ℓ : ℝ) < u x ∧ u x < ℓ + ε then ε⁻¹ • G x else 0) at hb
      rw [hz, hb, dot_add_right, dot_smul, dot_smul, hw]
      dsimp only [b, e, levelEnergyDensity]
      by_cases h : (ℓ : ℝ) < u x ∧ u x < ℓ + ε
      · have hab : |u x| < k := abs_lt.2 ⟨by linarith [h.1], h.2.trans hek⟩
        rw [ite_eq_left h, ite_eq_left h, dot_smul, hg, ite_eq_left hab]
      · simp [h, dot_zero, g, D]
    have hEi : Integrable (fun x => φ x * e ε x) μ :=
      (hZInt.sub hbi).congr (hsplit.mono fun x hx => by
        change dot (a x (WithLp.ofLp (W.grad x))) (WithLp.ofLp ((Z : SobolevSpace Ω p).grad x))
          = b x + φ x * e ε x at hx
        dsimp
        rw [hx, add_sub_cancel_left])
    refine ⟨hEi, hfInt.congr hfe', hbi, ?_⟩
    have hresult := (integral_congr_ae hsplit).symm.trans hEq
    rw [integral_add hbi hEi, VectorMeasure.integral_congr_ae hfe'] at hresult
    linarith
  have hmass (ε : ℝ) (hε : 0 < ε) :
      Integrable (e ε) μ ∧ ∫ x, e ε x ∂μ ≤ M₀ := by
    let k := (ℓ : ℝ) + ε + 1
    have hk : (ℓ : ℝ) < k := by dsimp [k]; linarith
    have hk₀ : 0 < k := hℓ₀.trans_lt hk
    obtain ⟨W, hW, -⟩ := _hT k hk₀
    obtain ⟨hInt, _, _, hE⟩ := hId k hk W hW ε hε (by dsimp [k]; linarith)
      (fun _ => 1) 0 (LipschitzWith.const 1) ⟨1, fun _ => by simp⟩
    have hDc (x : Fin n → ℝ) (i : Fin n) :
        lineDeriv ℝ (fun _ : Fin n → ℝ => (1 : ℝ)) x (Pi.single i 1) = 0 := by
      rw [(differentiableAt_const (c := (1 : ℝ))).lineDeriv_eq_fderiv]
      change fderiv ℝ (Function.const _ (1 : ℝ)) x (Pi.single i 1) = 0
      rw [fderiv_const]
      rfl
    simp only [one_mul, hDc, show (fun _ : Fin n => (0 : ℝ)) = 0 from rfl, dot_zero, mul_zero,
      integral_zero, sub_zero] at hInt hE
    refine ⟨hInt, ?_⟩
    have hbound := Radon.R2_abs_integral_le (m k) (f := fun x : X => ramp ℓ ε hε (ut x))
      zero_le_one (fun x => ramp_abs_le_one _ _ _ _)
    apply (le_abs_self _).trans
    rw [hE]
    calc _ ≤ 1 * (m k).totalVariation.real univ := hbound
      _ ≤ M₀ := by
        rw [one_mul, measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal hM (hkm k hk₀).1
  exact ⟨hM, fun ε hε => ⟨hnonneg ε hε, (hmass ε hε).1, (hmass ε hε).2⟩, hId⟩

private theorem abs_ramp_dite_le_one (l ε t : ℝ) :
    |if h : 0 < ε then ramp l ε h t else 0| ≤ 1 := by
  by_cases h : 0 < ε
  · simpa only [dite_eq_left h] using ramp_abs_le_one _ _ h t
  · simp [h]

private theorem continuous_ramp_dite (l ε : ℝ) :
    Continuous fun t => if h : 0 < ε then ramp l ε h t else 0 := by
  by_cases h : 0 < ε
  · simpa only [dite_eq_left h, ramp_eq_cut] using DL1_continuous_cut l (l + ε)
  · simpa only [dite_eq_right h] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))

/-- As the width of the ramp tends to zero, its signed integrals tend to the integral over the
upper level set. -/
private theorem tendsto_signed_ramp_integral {X : Type*} [MeasurableSpace X] (m : SignedMeasure X)
    {φ v : X → ℝ} (hφ : Measurable φ) (hv : Measurable v) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) (l : ℝ) :
    Tendsto (fun ε : ℝ => ∫ᵛ x, φ x * (if h : 0 < ε then ramp l ε h (v x) else 0) ∂<•m) (𝓝[>] 0)
      (𝓝 (∫ᵛ x, φ x ∂<•(m.restrict {x | l < v x}))) := by
  have : IsFiniteMeasure m.variation :=
    m.totalVariation_eq_variation ▸ inferInstanceAs (IsFiniteMeasure m.totalVariation)
  rw [← VectorMeasure.integral_indicator (measurableSet_lt measurable_const hv)]
  refine VectorMeasure.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun ε =>
      (hφ.mul ((continuous_ramp_dite l ε).measurable.comp hv)).aestronglyMeasurable)
    (Eventually.of_forall fun ε => ae_of_all _ fun x => ?_) (integrable_const C)
    (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_ramp_dite_le_one _ _ _) (abs_nonneg _)).trans
      (by simpa using hC x)
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ramp l (v x)] with ε he
    rw [he]
    by_cases hx : l < v x <;> simp [hx]

/-- As the width of the ramp tends to zero, its volume integrals tend to the integral over the
upper level set. -/
private theorem tendsto_volume_ramp_integral {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {v B : (Fin n → ℝ) → ℝ} (hv : AEStronglyMeasurable v μ) (hB : Integrable B μ) (l : ℝ) :
    Tendsto (fun ε : ℝ => ∫ x, (if h : 0 < ε then ramp l ε h (v x) else 0) * B x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, if l < v x then B x else 0 ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |B x|)
    (Eventually.of_forall fun ε => ((continuous_ramp_dite l ε).comp_aestronglyMeasurable hv).mul
      hB.aestronglyMeasurable)
    (Eventually.of_forall fun ε => ae_of_all _ fun x => ?_) hB.abs (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_ramp_dite_le_one _ _ _) (abs_nonneg _)).trans_eq
      (one_mul _)
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ramp l (v x)] with ε he
    rw [he]
    split_ifs <;> simp

/-- On the upper level set the flux of `T_k u` is the flux of `(min(u, k) - l)₊`. -/
private theorem upper_level_flux_eq {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha0 : ∀ᵐ x ∂μ, a x 0 = 0)
    {u : (Fin n → ℝ) → ℝ} {G Gw Gy V : (Fin n → ℝ) → (Fin n → ℝ)} {l k : ℝ} (hl : 0 ≤ l)
    (hk₀ : 0 < k) (hk : l < k) (hw : Gw =ᵐ[μ] fun x => if |u x| < k then G x else 0)
    (hy : Gy =ᵐ[μ] fun x => if l < u x ∧ u x < k then G x else 0) :
    (fun x => if l < trunc k hk₀ (u x) then dot (a x (Gw x)) (V x) else 0) =ᵐ[μ]
      fun x => dot (a x (Gy x)) (V x) := by
  filter_upwards [hw, hy, ha0] with x hw hy ha
  have ht : l < trunc k hk₀ (u x) ↔ l < u x := by
    unfold trunc
    rw [lt_max_iff, lt_min_iff]
    simp [hk, show ¬ l < -k by linarith]
  simp only [ht]
  rw [hw, hy]
  by_cases h : l < u x
  · by_cases H : u x < k
    · have hab : |u x| < k := abs_lt.2 ⟨by linarith, H⟩
      simp [h, H, hab]
    · have hab : ¬ |u x| < k := fun h' => H (abs_lt.1 h').2
      simp [h, H, hab]
  · simp [h, ha, dot]

private theorem ramp_measure_univ_le {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {l ε M₀ : ℝ}
    (h0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), 0 ≤ levelEnergyDensity a u G l ε x)
    (hi : Integrable (levelEnergyDensity a u G l ε) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hM : (∫ x in (Ω : Set (Fin n → ℝ)), levelEnergyDensity a u G l ε x) ≤ M₀) :
    levelRampMeasure P Ω a u G l ε univ ≤ ENNReal.ofReal M₀ := by
  have hApply : (levelRampMeasure P Ω a u G l ε).map Subtype.val univ =
      levelRampMeasure P Ω a u G l ε univ := by
    rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ]
  rw [← hApply, ramp_measure_map, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal hi h0).symm.le.trans (ENNReal.ofReal_le_ofReal hM)

private theorem integral_ramp_measure {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {l ε : ℝ}
    (h0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), 0 ≤ levelEnergyDensity a u G l ε x)
    (hi : Integrable (levelEnergyDensity a u G l ε) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (φ : (Fin n → ℝ) → ℝ) :
    ∫ x : ↥(P.carrier Ω), φ x ∂levelRampMeasure P Ω a u G l ε =
      ∫ x in (Ω : Set (Fin n → ℝ)), φ x * levelEnergyDensity a u G l ε x := by
  have hc : MeasurableSet (P.carrier Ω) := by
    cases P
    · exact Ω.isOpen.measurableSet
    · exact isClosed_closure.measurableSet
  rw [← (MeasurableEmbedding.subtypeVal hc).integral_map, ramp_measure_map,
    integral_withDensity_eq_integral_toReal_smul₀
      (f := fun x => ENNReal.ofReal (levelEnergyDensity a u G l ε x))
      (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hi.aemeasurable)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [h0] with x hx
  dsimp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal hx, mul_comm]

section LevelStep1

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

include P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0 u _hu M₀ _hT m _hm

/-- `lem:level#step1`: the ramp identity, its limit and the common upper
level measure on the Dirichlet or Neumann carrier. -/
theorem lem_level.step1
    -- `ū~`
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
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    -- The class and gradient of `Y_{ℓ,k}` from the setup of the proof.
    (hY : ∀ k : ℝ, (ℓ : ℝ) < k →
      (∃ Y : ↥(P.testSubmodule Ω p),
        (Y : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          fun x => max (min (u x) k - ℓ) 0) ∧
      ∀ Y : SobolevSpace Ω p,
        Y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => max (min (u x) k - ℓ) 0) →
        (fun x => WithLp.ofLp (Y.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          fun x => if (ℓ : ℝ) < u x ∧ u x < k then G x else 0) :
    (∀ ε : ℝ, 0 < ε →
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), 0 ≤ levelEnergyDensity a u G ℓ ε x) ∧
      Integrable (levelEnergyDensity a u G ℓ ε) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (∫ x in (Ω : Set (Fin n → ℝ)), levelEnergyDensity a u G ℓ ε x) ≤ M₀) ∧
    -- (eq:level-id), with the weak gradient of each bounded Lipschitz test.
    (∀ (k : ℝ) (hk : (ℓ : ℝ) < k) (W : SobolevSpace Ω p),
      W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k (lt_of_le_of_lt (by positivity) hk) (u x)) →
      ∀ (ε : ℝ) (hε : 0 < ε), ε < k - ℓ →
      ∀ (φ : (Fin n → ℝ) → ℝ) (K : NNReal), LipschitzWith K φ →
        (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
        Integrable (fun x => φ x * levelEnergyDensity a u G ℓ ε x)
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        (m k).Integrable (fun x => φ (x : Fin n → ℝ) * ramp ℓ ε hε (ut x)) ∧
        Integrable (fun x => ramp ℓ ε hε (trunc k (lt_of_le_of_lt (by positivity) hk) (u x)) *
          dot (a x (WithLp.ofLp (W.grad x))) (fun i => lineDeriv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        (∫ x in (Ω : Set (Fin n → ℝ)), φ x * levelEnergyDensity a u G ℓ ε x) =
          (∫ᵛ x, φ (x : Fin n → ℝ) * ramp ℓ ε hε (ut x) ∂<•(m k)) -
          ∫ x in (Ω : Set (Fin n → ℝ)),
            ramp ℓ ε hε (trunc k (lt_of_le_of_lt (by positivity) hk) (u x)) *
              dot (a x (WithLp.ofLp (W.grad x))) (fun i => lineDeriv ℝ φ x (Pi.single i 1))) ∧
    -- (eq:level-lim)
    (∀ (k : ℝ), (ℓ : ℝ) < k → ∀ Y : SobolevSpace Ω p,
      Y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => max (min (u x) k - ℓ) 0) →
      ∀ (φ : (Fin n → ℝ) → ℝ) (K : NNReal), LipschitzWith K φ →
        (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
        Integrable (fun x => dot (a x (WithLp.ofLp (Y.grad x)))
          (fun i => lineDeriv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ((m k).restrict {x | (ℓ : ℝ) < ut (x : Fin n → ℝ)}).Integrable
          (fun x => φ (x : Fin n → ℝ)) ∧
        Tendsto (fun ε : ℝ => ∫ x in (Ω : Set (Fin n → ℝ)), φ x * levelEnergyDensity a u G ℓ ε x)
          (𝓝[>] 0) (𝓝 ((∫ᵛ x, φ (x : Fin n → ℝ) ∂<•((m k).restrict
            {x | (ℓ : ℝ) < ut (x : Fin n → ℝ)})) -
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Y.grad x)))
              (fun i => lineDeriv ℝ φ x (Pi.single i 1))))) ∧
    -- Vague convergence on Ω, weak convergence on the compact Neumann carrier.
    ∃ ς : Measure ↥(P.carrier Ω), ς Set.univ ≤ ENNReal.ofReal M₀ ∧
      (∀ φ : C_c(↥(P.carrier Ω), ℝ),
        Tendsto (fun ε : ℝ => ∫ x, φ x ∂(levelRampMeasure P Ω a u G ℓ ε)) (𝓝[>] 0)
          (𝓝 (∫ x, φ x ∂ς))) ∧
      -- (eq:Y-eq) for admissible tests with one measure for all k and φ.
      ∀ (k : ℝ), (ℓ : ℝ) < k → ∀ Y : SobolevSpace Ω p,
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
              ∫ x, φ (x : Fin n → ℝ) ∂ς := by
  classical
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let X := ↥(P.carrier Ω)
  let e := levelEnergyDensity a u G (ℓ : ℝ)
  let D (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :=
    lineDeriv ℝ φ x (Pi.single i 1)
  have := locallyCompactSpace_problemCarrier P Ω
  have hℓ₀ : (0 : ℝ) ≤ ℓ := by positivity
  obtain ⟨hM, hMass, hId⟩ := level_ramp_identity P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a
    _ha _hgrowth _ha0 u _hu M₀ _hT m _hm ut _hut G _hG ℓ
  have hnonneg (ε : ℝ) (hε : 0 < ε) := (hMass ε hε).1
  have hmass (ε : ℝ) (hε : 0 < ε) := (hMass ε hε).2
  have hLim : ∀ (k : ℝ), (ℓ : ℝ) < k → ∀ Y : SobolevSpace Ω p,
      Y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => max (min (u x) k - ℓ) 0) →
      ∀ (φ : (Fin n → ℝ) → ℝ) (K : NNReal), LipschitzWith K φ →
        (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
        Integrable (fun x => dot (a x (WithLp.ofLp (Y.grad x)))
          (fun i => lineDeriv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ((m k).restrict {x | (ℓ : ℝ) < ut (x : Fin n → ℝ)}).Integrable
          (fun x => φ (x : Fin n → ℝ)) ∧
        Tendsto (fun ε : ℝ => ∫ x in (Ω : Set (Fin n → ℝ)), φ x * levelEnergyDensity a u G ℓ ε x)
          (𝓝[>] 0) (𝓝 ((∫ᵛ x, φ (x : Fin n → ℝ) ∂<•((m k).restrict
            {x | (ℓ : ℝ) < ut (x : Fin n → ℝ)})) -
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Y.grad x)))
              (fun i => lineDeriv ℝ φ x (Pi.single i 1)))) := by
    intro k hk Y hYv φ K hφ hφC
    obtain ⟨C, hC⟩ := hφC
    have hk₀ : 0 < k := hℓ₀.trans_lt hk
    obtain ⟨W, hW, -⟩ := _hT k hk₀
    have hφmeas : Measurable (fun x : X => φ x) := hφ.continuous.measurable.comp
        measurable_subtypeVal
    have : IsFiniteMeasure (m k).variation :=
      (m k).totalVariation_eq_variation ▸ inferInstanceAs (IsFiniteMeasure (m k).totalVariation)
    have hφi : (m k).Integrable (fun x : X => φ x) :=
      Integrable.mono' (integrable_const C) hφmeas.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact hC x)
    refine ⟨dot_lipschitz_integrable hΩb _ha _hgrowth Y hφ,
      hφi.mono_measure (VectorMeasure.variation_restrict_le.trans Measure.restrict_le_self), ?_⟩
    let B x := dot (a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x))) (D φ x)
    have hBi : Integrable B μ := dot_lipschitz_integrable hΩb _ha _hgrowth W hφ
    have hSigned := tendsto_signed_ramp_integral (m k) hφmeas
      (_hutm.comp measurable_subtypeVal) (fun x => hC x) (ℓ : ℝ)
    have hVol := tendsto_volume_ramp_integral
      ((T4_lipschitzWith_trunc k hk₀).continuous.comp_aestronglyMeasurable
        _hu.aestronglyMeasurable) hBi (ℓ : ℝ)
    rw [integral_congr_ae (upper_level_flux_eq _ha0 hℓ₀ hk₀ hk (_hG k hk₀ W hW)
      ((hY k hk).2 Y hYv))] at hVol
    refine (hSigned.sub hVol).congr' ?_
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < k - ℓ :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 hk))
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hsmall] with ε hε he
    change 0 < ε at hε
    simpa only [B, D, dite_eq_left hε, Function.comp_apply] using
      (hId k hk W hW ε hε he φ K hφ ⟨C, hC⟩).2.2.2.symm
  refine ⟨fun ε hε => ⟨hnonneg ε hε, (hmass ε hε).1, (hmass ε hε).2⟩, hId, hLim, ?_⟩
  let ρ := levelRampMeasure P Ω a u G (ℓ : ℝ)
  have hρM (ε : ℝ) (hε : 0 < ε) : ρ ε univ ≤ ENNReal.ofReal M₀ :=
    ramp_measure_univ_le P Ω (hnonneg ε hε) (hmass ε hε).1 (hmass ε hε).2
  have hρφ (φ : (Fin n → ℝ) → ℝ) (ε : ℝ) (hε : 0 < ε) :
      ∫ x : X, φ x ∂ρ ε = ∫ x, φ x * e ε x ∂μ :=
    integral_ramp_measure P Ω (hnonneg ε hε) (hmass ε hε).1 φ
  have hρTest (φ : (Fin n → ℝ) → ℝ) (hφ : P.IsSmoothTest Ω φ) :
      ∃ t : ℝ, Tendsto (fun ε : ℝ => ∫ x : X, φ x ∂ρ ε) (𝓝[>] 0) (𝓝 t) := by
    obtain ⟨ψ, K, C, _, hLip, hB, hψφ, _⟩ := compact_smooth_test hΩb hφ
    let k := (ℓ : ℝ) + 1
    have hk : (ℓ : ℝ) < k := by dsimp [k]; linarith
    obtain ⟨Y, hYv⟩ := (hY k hk).1
    refine ⟨_, ((hLim k hk Y hYv ψ K hLip ⟨C, hB⟩).2.2).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
    rw [← hρφ ψ ε hε]
    exact integral_congr_ae (ae_of_all _ hψφ)
  let S := smoothTestSubmodule P Ω hΩb
  obtain ⟨ς, hςM, hς⟩ := positive_limit_from_dense S (dense_smooth_testSpace P Ω hΩb)
    (fun f hf => M4_mul_mem P Ω hΩb hf hf) ρ hM
    (show ∀ᶠ ε : ℝ in 𝓝[>] 0, ρ ε univ ≤ ENNReal.ofReal M₀ from by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
      exact hρM ε hε)
    (fun f => by
      obtain ⟨φ, hφ, hfφ⟩ := M4_exists_of_mem P Ω hΩb f.property
      obtain ⟨t, ht⟩ := hρTest φ hφ
      exact ⟨t, ht.congr (fun ε => integral_congr_ae (ae_of_all _ fun x => (hfφ x).symm))⟩)
  have : IsFiniteMeasure ς := ⟨hςM.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨ς, hςM, fun φ => hς (Radon.r3Incl φ), ?_⟩
  intro k hk Y hYv φ hφ
  obtain ⟨ψ, K, C, hψ, hLip, hB, hψφ, hD⟩ := compact_smooth_test hΩb hφ
  have hav := hLim k hk Y hYv ψ K hLip ⟨C, hB⟩
  obtain ⟨f, hf⟩ := c0_of_smooth P Ω hΩb hφ
  have hfψ (x : X) : f x = ψ x := (hf x).trans (hψφ x).symm
  have hv : Tendsto (fun ε : ℝ => ∫ x, ψ x * e ε x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, f x ∂ς)) :=
    (hς f).congr' (by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
      rw [← hρφ ψ ε hε]
      exact integral_congr_ae (ae_of_all _ hfψ))
  have hF := tendsto_nhds_unique hav.2.2 hv
  have hFderiv :
      (fun x => dot (a x (WithLp.ofLp (Y.grad x))) (D ψ x)) =ᵐ[μ]
        fun x => dot (a x (WithLp.ofLp (Y.grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet (μ := volume)] with x hx
    congr 1
    funext j
    change lineDeriv ℝ ψ x (Pi.single j 1) = _
    rw [(hψ.differentiable (by simp) x).lineDeriv_eq_fderiv, hD x hx]
  refine ⟨hav.1.congr hFderiv, ?_⟩
  have hsplit : (m k).restrict {x : X | (ℓ : ℝ) < ut x} =
      mstar.restrict {x : X | (ℓ : ℝ) < ut x ∧ ut x < k} + (m k).restrict {x : X | k ≤ ut x} :=
    Radon.split_upper_restriction (_hutm.comp measurable_subtypeVal) hℓ₀ hk (m k) mstar
      (_hmstar k (hℓ₀.trans_lt hk))
  have hfi (s : SignedMeasure X) : s.Integrable (fun x : X => φ x) := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    exact (f.toBCF.integrable _).congr (ae_of_all _ hf)
  rw [integral_congr_ae hFderiv, integral_congr_ae (ae_of_all _ hf),
    VectorMeasure.integral_congr_ae (ae_of_all _ hψφ), hsplit,
    VectorMeasure.integral_add_vectorMeasure (hfi _) (hfi _)] at hF
  linarith

end LevelStep1

end PLaplace.Paper

end
