/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.TEq
public import LeanPool.SolaUnique.Paper.Excess.Trunc
public import LeanPool.SolaUnique.Paper.Excess.NoExcessp

import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
import LeanPool.SolaUnique.Library.DMOP.Products.Compact
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.NullPreimage
import LeanPool.SolaUnique.Paper.Prelim.Qc
import LeanPool.SolaUnique.Paper.Prelim.Qc.BorelVersion
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-! # Tcor: Compact Value -/

public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace PLaplace.Paper

private theorem eq_trunc_of_supported {f : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hf : Function.support f ⊆ {t | |t| < k}) (t : ℝ) :
    f (trunc k hk t) = f t := by
  by_cases ht : |t| < k
  · rw [trunc, min_eq_left (abs_lt.1 ht).2.le, max_eq_right (abs_lt.1 ht).1.le]
  · have hzero (s : ℝ) (hs : ¬ |s| < k) : f s = 0 := by
      by_contra hn
      exact hs (hf hn)
    rw [hzero t ht]
    rcases (le_abs.1 (le_of_not_gt ht)) with hs | hs
    · rw [trunc, min_eq_right hs, max_eq_right (by linarith : -k ≤ k)]
      exact hzero _ (by simp [abs_of_pos hk])
    · rw [trunc, min_eq_left (by linarith : t ≤ k), max_eq_left (by linarith : t ≤ -k)]
      exact hzero _ (by simp [abs_of_pos hk])

private theorem compact_rep_eq {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (W η v : SobolevSpace Ω p) {Wt ηt vt : (Fin n → ℝ) → ℝ}
    (hWt : IsQuasiRepOn p P Ω hΩb hΩL W Wt)
    (hηt : IsQuasiRepOn p P Ω hΩb hΩL η ηt)
    (hvt : IsQuasiRepOn p P Ω hΩb hΩL v vt)
    (hη : MemLp η.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (C : ℝ)
    (hC : ∀ t, ‖f t‖ ≤ C)
    (hv : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => f (W.value x) * η.value x) :
    QuasiEverywhereOn p (P.carrier Ω) (fun x => vt x = f (Wt x) * ηt x) := by
  cases P with
  | dirichlet =>
    refine Capacity.qe_eq_of_ae_eq (by linarith) Ω hvt.1
      (DMOP.DF2_isQuasiContinuousOn_comp_mul hWt.1 hf.continuous hηt.1) ?_
    filter_upwards [hvt.2.1, hv, hWt.2.1, hηt.2.1] with x hx h1 h2 h3
    rw [hx, h1, h2, h3]
  | neumann =>
    have hq2 := (lem_qc (n := n) p hp hpn).2.1 Ω hΩb hΩc hΩL
    have hq4 := (lem_qc (n := n) p hp hpn).2.2.2.2.2.1 Ω hΩb hΩc hΩL
    obtain ⟨⟨FW, hFW⟩, hF⟩ := (hq4 W η Wt ηt hWt hηt).2.1 K f hf
    obtain ⟨FWt, hFWt, _⟩ := hq2.1 FW
    have hFe := hF FW hFW FWt hFWt
    have hFbounded : MemLp FW.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (memLp_top_of_bound (hf.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable
          W.value)) C
        (Eventually.of_forall fun x => hC (W.value x))).ae_eq hFW.symm
    have hve : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => FW.value x * η.value x := by
      filter_upwards [hv, hFW] with x hx hy
      rw [hx, hy]
    have hProd := ((hq4 FW η FWt ηt hFWt hηt).2.2.1 hFbounded hη).2 v hve vt hvt
    unfold QuasiEverywhereOn at hProd hFe ⊢
    refine isPolar_mono ?_ (isPolar_union (by linarith) hProd hFe)
    rintro x ⟨hx, hne⟩
    by_cases h : FWt x = f (Wt x)
    · exact Or.inl ⟨hx, fun he => hne (he.trans (congrArg (· * ηt x) h))⟩
    · exact Or.inr ⟨hx, h⟩

private theorem integral_of_sublevel_restrict {X : Type*} [MeasurableSpace X]
    (m μd : SignedMeasure X) {S : Set X} (hS : MeasurableSet S)
    (h : m.restrict S = μd.restrict S) {g : X → ℝ} (hg : ∀ x ∉ S, g x = 0) :
    ∫ᵛ x, g x ∂<•m = ∫ᵛ x, g x ∂<•μd := by
  have he : S.indicator g = g := by
    funext x
    by_cases hx : x ∈ S
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hg x hx]
  calc
    ∫ᵛ x, g x ∂<•m = ∫ᵛ x, g x ∂<•(m.restrict S) := by
      rw [← VectorMeasure.integral_indicator hS, he]
    _ = ∫ᵛ x, g x ∂<•(μd.restrict S) := by rw [h]
    _ = ∫ᵛ x, g x ∂<•μd := by rw [← VectorMeasure.integral_indicator hS, he]

/-- `Tcor#compact-value`: under (T),
the compact-value identity (R4) holds for the diffuse part of the limiting measure and zero load. -/
theorem Tcor.compact_value {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    (u : (Fin n → ℝ) → ℝ)
    (hT : HasUniformTruncationFluxBound P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0 u)
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hG : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => if |u x| < k then G x else 0)
    (ut : (Fin n → ℝ) → ℝ) (hutm : Measurable ut)
    (hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    (μ : SignedMeasure ↥(P.carrier Ω))
    (hμ : ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
      μ.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
        ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ)
    (μd : SignedMeasure ↥(P.carrier Ω)) (μp μm : FiniteMeasure ↥(P.carrier Ω))
    (hdec : IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm) :
    ∀ f : ℝ → ℝ, (∃ K, LipschitzWith K f) → HasCompactSupport f →
      ∀ η : SobolevSpace Ω p, MemLp η.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ v : ↥(P.testSubmodule Ω p),
        (v : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => f (u x) * η.value x) →
      ∀ ηt : (Fin n → ℝ) → ℝ, IsQuasiRepOn p P Ω hΩb hΩL η ηt →
        Integrable (fun x => dot (a x (G x)) (WithLp.ofLp ((v : SobolevSpace Ω p).grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        μd.Integrable (fun x => f (ut (x : Fin n → ℝ)) * ηt (x : Fin n → ℝ)) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (G x)) (WithLp.ofLp ((v : SobolevSpace Ω p).grad x)) =
          ∫ᵛ x, f (ut (x : Fin n → ℝ)) * ηt (x : Fin n → ℝ) ∂<•μd := by
  intro f ⟨K, hLip⟩ hSupp η hη v hv ηt hηt
  obtain ⟨hu, M₀, hT⟩ := hT
  obtain ⟨⟨m, hm⟩, hmProps, _⟩ :=
    eq_T_eq P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0 u hu M₀ hT
  obtain ⟨_, _, _, _, _, _, _, mstar, _, _, hstar, _⟩ :=
    lem_trunc P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0 u hu M₀ hT m hm
  obtain ⟨hsublevel, _⟩ := hstar ut hutm hut
  have hdiff := (no_excessp P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0
    u hu M₀ hT m hm ut hutm hut G hG mstar hsublevel μ hμ).1 μd μp μm hdec
  obtain ⟨k, hk, hball⟩ := hSupp.isBounded.subset_ball_lt 0 (0 : ℝ)
  have hs : Function.support f ⊆ {t | |t| < k} := by
    intro t ht
    simpa [Real.dist_eq] using hball (subset_tsupport _ ht)
  obtain ⟨W, hW, _⟩ := hT k hk
  let ρ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hFvanish (t : ℝ) (ht : ¬ |t| < k) : f t = 0 := by
    by_contra hn
    exact ht (hs hn)
  have hFclip := eq_trunc_of_supported hk hs
  have hFbound (t : ℝ) : ‖f t‖ ≤ ‖f 0‖ + K * k := by
    rw [← hFclip t]
    have h := hLip.dist_le_mul (trunc k hk t) 0
    rw [dist_eq_norm, dist_zero_right, Real.norm_eq_abs] at h
    calc
      ‖f (trunc k hk t)‖ ≤ ‖f (trunc k hk t) - f 0‖ + ‖f 0‖ := norm_le_norm_sub_add _ _
      _ ≤ ‖f 0‖ + K * k := by
        rw [add_comm]
        exact add_le_add_right (h.trans (mul_le_mul_of_nonneg_left
          (abs_trunc_le_height k hk t) K.coe_nonneg)) _
  have hvbounded : MemLp (v : SobolevSpace Ω p).value ⊤ ρ :=
    ((memLp_top_of_bound (hLip.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      _ (Eventually.of_forall fun x => hFbound (u x))).mul hη).ae_eq hv.symm
  obtain ⟨vt, hvtm, hvtb, hvt, _⟩ :=
    lem_qc.borel_version p hp hpn P Ω hΩb hΩc hΩL v hvbounded
  have hvW : (v : SobolevSpace Ω p).value =ᵐ[ρ]
      fun x => f ((W : SobolevSpace Ω p).value x) * η.value x := by
    filter_upwards [hv, hW] with x hx hWx
    rw [hx, hWx, hFclip]
  have hqe := compact_rep_eq P Ω hΩb hΩc hΩL p hp hpn W η v (hut k hk W hW)
    hηt hvt hη hLip _ hFbound hvW
  have hP : MeasurableSet (P.carrier Ω) := by
    cases P
    · exact Ω.isOpen.measurableSet
    · exact isClosed_closure.measurableSet
  let g : ↥(P.carrier Ω) → ℝ := fun x => f (ut x) * ηt x
  let vg : ↥(P.carrier Ω) → ℝ := fun x => vt x
  have hae {s : SignedMeasure ↥(P.carrier Ω)}
      (hd : ∀ E, MeasurableSet E → IsPolar p (Subtype.val '' E) → s.totalVariation E = 0) :
      vg =ᵐ[s.variation] g := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    refine Capacity.ae_of_qe_of_diffuse (by linarith) _ hP hd (isPolar_mono ?_ hqe)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.property, fun he => hx (by simpa only [vg, g, hFclip] using he)⟩
  obtain ⟨_, _, _, _, hmdiff, htest⟩ := hmProps m hm k hk
  obtain ⟨hInt, _, hEq⟩ := htest W hW v hvbounded vt hvt
  have hvloc : MemSobolevLoc Ω p (Fact.out : 1 ≤ p) (v : SobolevSpace Ω p).value
      (fun x => WithLp.ofLp ((v : SobolevSpace Ω p).grad x)) := by
    have hj := DMOP.DF2_memSobolev (Fact.out : 1 ≤ p) (v : SobolevSpace Ω p)
    exact ⟨fun _ _ hV => P2_memLp_restrict hj.1 hV, fun _ _ hV => P2_memLp_restrict hj.2.1 hV,
        hj.2.2⟩
  have hz := grad_zero_on_null_preimage (Fact.out : 1 ≤ p) hvloc
    (Z := {0}) (measure_singleton (0 : ℝ))
  have hFlux :
      (fun x => dot (a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((v : SobolevSpace Ω p).grad x))) =ᵐ[ρ]
      fun x => dot (a x (G x)) (WithLp.ofLp ((v : SobolevSpace Ω p).grad x)) := by
    filter_upwards [hG k hk W hW, hv, hz] with x hWx hvx hzx
    by_cases hx : |u x| < k
    · rw [hWx, ite_eq_left hx]
    · have h0 := hzx (by simp [hvx, hFvanish _ hx])
      simp [h0, dot]
  have hvgInt : μd.Integrable vg := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    refine (integrable_const ((eLpNorm (v : SobolevSpace Ω p).value ⊤ ρ).toReal)).mono'
      (hvtm.comp measurable_subtype_coe).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by simpa [vg, Real.norm_eq_abs] using hvtb (x : Fin n → ℝ)
  refine ⟨hInt.congr hFlux, hvgInt.congr (hae hdec.2.1), ?_⟩
  rw [← integral_congr_ae hFlux, hEq, VectorMeasure.integral_congr_ae (hae hmdiff)]
  refine integral_of_sublevel_restrict (m k) μd (S := {x | |ut (x : Fin n → ℝ)| < k}) ?_ ?_ ?_
  · exact measurableSet_lt (continuous_abs.measurable.comp (hutm.comp measurable_subtype_coe))
      measurable_const
  · rw [hdiff]
    exact hsublevel k hk
  · intro x hx
    dsimp [g]
    rw [hFvanish _ hx, zero_mul]

end PLaplace.Paper

end
