/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.L1
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyPairing
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
public import LeanPool.SolaUnique.Paper.Ratio.UVS
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension

/-! # Sosilem: Constant Local Data -/

public section

open MeasureTheory Filter Topology TopologicalSpace
open scoped ContDiff

namespace PLaplace.Paper

section Restriction

variable {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
variable {B Q : Opens (Fin n → ℝ)}

omit [Fact (1 ≤ p)] in
private theorem smooth_extension_value (φ : (Fin n → ℝ) → ℝ)
    (hφ : tsupport φ ⊆ (B : Set (Fin n → ℝ))) (w : SobolevSpace B p)
    (hw : w.value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] φ)
    (z : SobolevSpace (⊤ : Opens (Fin n → ℝ)) p)
    (hz : z.value =ᵐ[volume] (B : Set (Fin n → ℝ)).indicator ⇑w.value) :
    z.value =ᵐ[volume] φ := by
  refine hz.trans ?_
  have h := (ae_restrict_iff' B.isOpen.measurableSet).1 hw
  filter_upwards [h] with x hx
  by_cases hxB : x ∈ (B : Set (Fin n → ℝ))
  · simpa only [Set.indicator_of_mem hxB] using hx hxB
  · rw [Set.indicator_of_notMem hxB, image_eq_zero_of_notMem_tsupport (fun hs => hxB (hφ hs))]

private theorem smooth_norm_eq (hBQ : B ≤ Q) (φ : (Fin n → ℝ) → ℝ)
    (hφ : Problem.dirichlet.IsSmoothTest B φ) (w : SobolevSpace Q p)
    (hw : w.value =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] φ) :
    ∃ z : SobolevSpace B p, z.value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] φ ∧ ‖z‖ = ‖w‖ := by
  have hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ)) := hφ.2.2.trans hBQ
  obtain ⟨wQ, hQ, hwQ, _⟩ := exists_zeroTrace_of_smooth_compactSupport Q p φ hφ.1 hφ.2.1 hφQ
  obtain ⟨wB, hB, hwB, _⟩ := exists_zeroTrace_of_smooth_compactSupport B p φ hφ.1 hφ.2.1 hφ.2.2
  obtain ⟨ZQ, hZQ⟩ := exists_zeroExtension Q p
  obtain ⟨ZB, hZB⟩ := exists_zeroExtension B p
  let vQ : zeroTraceSubspace Q p := ⟨wQ, hQ⟩
  let vB : zeroTraceSubspace B p := ⟨wB, hB⟩
  have hExt : (ZB vB).value =ᵐ[volume] (ZQ vQ).value :=
    (smooth_extension_value φ hφ.2.2 wB hwB _ (hZB vB).1).trans
      (smooth_extension_value φ hφQ wQ hwQ _ (hZQ vQ).1).symm
  have ext {U : Opens (Fin n → ℝ)} {f g : SobolevSpace U p}
      (h : f.value =ᵐ[volume.restrict (U : Set (Fin n → ℝ))] g.value) : f = g := by
    apply Subtype.ext
    exact WithLp.ofLp_injective _ (Prod.ext (Lp.ext h) (Lp.ext (sobolev_grad_ae_eq h)))
  have hext : ZB vB = ZQ vQ := ext (by simpa only [Opens.coe_top, Measure.restrict_univ] using hExt)
  refine ⟨wB, hwB, ?_⟩
  calc
    ‖wB‖ = ‖ZB vB‖ := (ZB.norm_map vB).symm
    _ = ‖ZQ vQ‖ := congrArg norm hext
    _ = ‖wQ‖ := ZQ.norm_map vQ
    _ = ‖w‖ := congrArg norm (ext (hwQ.trans hw.symm))

private theorem integral_comap_smooth (hBQ : B ≤ Q) (κ : Measure Q)
    (φ : (Fin n → ℝ) → ℝ) (hφ : tsupport φ ⊆ (B : Set (Fin n → ℝ))) :
    ∫ x : B, φ x ∂κ.comap (Set.inclusion hBQ) = ∫ x : Q, φ x ∂κ := by
  let incl : B → Q := Set.inclusion hBQ
  have hIncl := (Opens.isOpenEmbedding_of_le hBQ).measurableEmbedding
  have hmap : (κ.comap incl).map incl = κ.restrict (Set.range incl) := hIncl.map_comap κ
  calc
    (∫ x : B, φ x ∂κ.comap incl) = ∫ x : Q, φ x ∂(κ.comap incl).map incl :=
      (hIncl.integral_map (fun x : Q => φ x)).symm
    _ = ∫ x : Q, φ x ∂κ := by
      rw [hmap]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      exact image_eq_zero_of_notMem_tsupport (fun hs => hx ⟨⟨x, hφ hs⟩, Subtype.ext rfl⟩)

private theorem energy_comap (hBQ : B ≤ Q)
    (hB : Bornology.IsBounded (B : Set (Fin n → ℝ)))
    (hQ : Bornology.IsBounded (Q : Set (Fin n → ℝ)))
    (κ : Measure Q) [IsFiniteMeasure κ] [IsFiniteMeasure (κ.comap (Set.inclusion hBQ))]
    (hκ : IsEnergyMeasure .dirichlet Q hQ p κ.toSignedMeasure) :
    IsEnergyMeasure .dirichlet B hB p (κ.comap (Set.inclusion hBQ)).toSignedMeasure := by
  obtain ⟨C, hC⟩ := hκ
  refine ⟨C, fun φ hφ => ?_⟩
  obtain ⟨w, hw, hi, hI⟩ := hC φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hBQ⟩
  obtain ⟨z, hz, hzn⟩ := smooth_norm_eq hBQ φ hφ w hw
  have hiQ : Integrable (fun x : Q => φ x) κ := by
    have hh : κ.toSignedMeasure.Integrable (fun x : Q => φ x) := hi
    rwa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] at hh
  let incl : B → Q := Set.inclusion hBQ
  have hIncl := (Opens.isOpenEmbedding_of_le hBQ).measurableEmbedding
  have hiR : Integrable (fun x : Q => φ x) ((κ.comap incl).map incl) :=
    (hIncl.map_comap κ).symm ▸ hiQ.restrict
  have hiB := hIncl.integrable_map_iff.mp hiR
  change Integrable (fun x : B => φ x) (κ.comap incl) at hiB
  have hiB' : (κ.comap incl).toSignedMeasure.Integrable (fun x : B => φ x) := by
    rwa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
  refine ⟨z, hz, hiB', ?_⟩
  change |∫ᵛ x, φ ((x : B) : Fin n → ℝ) ∂<•(κ.comap incl).toSignedMeasure| ≤ C * ‖z‖
  change |∫ᵛ x, φ ((x : Q) : Fin n → ℝ) ∂<•κ.toSignedMeasure| ≤ C * ‖w‖ at hI
  rw [VectorMeasure.integral_toSignedMeasure, integral_comap_smooth hBQ κ φ hφ.2.2, hzn]
  rwa [VectorMeasure.integral_toSignedMeasure] at hI

end Restriction

section Local

variable {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
variable {B : Opens (Fin n → ℝ)}

local notation "W" => SobolevSpace B p
local notation "mB" => volume.restrict (B : Set (Fin n → ℝ))

omit [Fact (1 ≤ p)] in
private theorem constant_limit (hp : 2 < p) (hpn : p < n) (v : W) :
    let G : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => v.grad x i
    (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolevLoc B s hs (⇑v.value) G) ∧
    ∀ (k : ℝ), 0 < k → ∀ (y : Fin n → ℝ) (R : ℝ), 0 < R →
      closure (euclidBall y R : Set (Fin n → ℝ)) ⊆ B →
      (∫⁻ x in (euclidBall y R : Set (Fin n → ℝ)),
        ENNReal.ofReal (len (if |v.value x| < k then G x else 0) ^ p)) < ⊤ := by
  intro G
  have hWp := memSobolevLoc_of_sobolevSpace (one_lt_two.trans hp).le v
  have hsp : sStar n p hp hpn < p := by
    have hN : 0 < (n : ℝ) - 1 := by linarith
    apply (div_lt_iff₀ hN).2
    rw [mul_sub, mul_sub, mul_one, mul_one, mul_comm (n : ℝ) p]
    exact sub_lt_sub_left hpn _
  constructor
  · intro s hs hs'
    have hle : ENNReal.ofReal s ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal (hs'.trans hsp).le
    have hf (V : Opens (Fin n → ℝ)) (hV : IsCompact (closure (V : Set (Fin n → ℝ)))) :
        IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hV.measure_lt_top).ne
    refine ⟨fun V hV hVB => ?_, fun V hV hVB => ?_, hWp.2.2⟩
    · let := hf V hV
      exact MemLp.mono_exponent (hWp.1 V hV hVB) hle
    · let := hf V hV
      exact MemLp.mono_exponent (hWp.2.1 V hV hVB) hle
  · intro k _ y R _ hRB
    have hm : volume.restrict (euclidBall y R : Set (Fin n → ℝ)) ≤ mB :=
      Measure.restrict_mono (subset_closure.trans hRB) le_rfl
    refine lt_of_le_of_lt (lintegral_mono' hm (fun x => ?_))
      (show (∫⁻ x, ‖v.grad x‖ₑ ^ p ∂mB) < ⊤ by
        rw [lintegral_enorm_rpow_eq (zero_lt_two.trans hp)]
        exact ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
    change ENNReal.ofReal (len (if |v.value x| < k then G x else 0) ^ p) ≤ ‖v.grad x‖ₑ ^ p
    split_ifs
    · change ENNReal.ofReal (len (WithLp.ofLp (v.grad x)) ^ p) ≤ _
      rw [← norm_ofLp_eq_len (v.grad x), ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by
          linarith),
        ofReal_norm]
    · simp [len_zero, Real.zero_rpow (zero_lt_two.trans hp).ne']

end Local

/-- `sosilem#constant-local-data`: the constant positive family associated
with a zero-trace comparison solution satisfies (L), including the energy-dual condition on each
relatively compact subball via extension of its smooth tests by zero. -/
theorem sosilem.constant_local_data {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (x₀ : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure (euclidBall x₀ r) p hp hpn ν Λ b) :
    let B := euclidBall x₀ r
    let hB := Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ r)
    let W := SobolevSpace B p
    let V := ↥(zeroTraceSubspace B p)
    let mB := volume.restrict (B : Set (Fin n → ℝ))
    ∀ (hBL : IsLipschitzDomain (B : Set (Fin n → ℝ))) (κ : Measure B) [IsFiniteMeasure κ],
      IsBallEnergyMeasure x₀ r hr p κ.toSignedMeasure →
    ∀ (L : V →L[ℝ] ℝ) (v : V),
      IsEnergyPairing .dirichlet B hB hBL p κ.toSignedMeasure L →
      (∀ φ : V,
        let f := fun x => dot (b x (WithLp.ofLp ((v : W).grad x))) (WithLp.ofLp ((φ : W).grad x))
        Integrable f mB ∧ ∫ x, f x ∂mB = L φ) →
      ∃ m : Radon.LocalSigned B, m.pos = κ ∧ m.neg = 0 ∧
        SatisfiesLocalFluxAssumptions B p hp hpn b 1 le_rfl (fun _ _ => m) (fun _ _ => ⇑(v :
            W).value) ∧
        IsLocalFluxLimit B p hp hpn (fun _ => ⇑(v : W).value) (⇑(v : W).value) (fun x i => (v :
            W).grad x i) := by
  dsimp only
  intro hBL κ _ hκ L v hL hv
  let B := euclidBall x₀ r
  let W := SobolevSpace B p
  let hB := Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ r)
  let m : Radon.LocalSigned B := ⟨κ, 0, inferInstance, inferInstance,
      Measure.MutuallySingular.zero_right⟩
  let G : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => (v : W).grad x i
  obtain ⟨hs, hTr⟩ := constant_limit hp hpn (v : W)
  have hWp := memSobolevLoc_of_sobolevSpace (one_lt_two.trans hp).le (v : W)
  have hlimit : ∀ (s : ℝ) (h₁ : 1 ≤ s), s < sStar n p hp hpn →
      MemSobolevLoc B s h₁ (⇑(v : W).value) G ∧
      ∀ V' : Opens (Fin n → ℝ), IsCompact (closure (V' : Set (Fin n → ℝ))) →
        closure (V' : Set (Fin n → ℝ)) ⊆ B →
        let μ := volume.restrict (V' : Set (Fin n → ℝ))
        Tendsto (fun _ : ℕ => eLpNorm (⇑(v : W).value - ⇑(v : W).value) (ENNReal.ofReal s) μ)
          atTop (𝓝 0) ∧
        Tendsto (fun _ : ℕ => eLpNorm (fun x => len (G x - G x)) (ENNReal.ofReal s) μ)
          atTop (𝓝 0) := by
    intro s h₁ h₂
    exact ⟨hs s h₁ h₂, fun _ _ _ => by
      simp only [sub_self, len_zero, eLpNorm_fun_zero, eLpNorm_zero, and_self, tendsto_const_nhds]⟩
  have htr' (k : ℝ) (hk : 0 < k) (y : Fin n → ℝ) (R : ℝ) (hR : 0 < R)
      (hRB : closure (euclidBall y R : Set (Fin n → ℝ)) ⊆ B) :
      (⨆ _ : ℕ, ∫⁻ x in (euclidBall y R : Set (Fin n → ℝ)),
        ENNReal.ofReal (len (if |(v : W).value x| < k then G x else 0) ^ p)) < ⊤ := by
    rw [iSup_const]
    exact hTr k hk y R hR hRB
  refine ⟨m, rfl, rfl, ?_, ⟨fun _ => G, fun _ => hWp, hlimit, htr'⟩⟩
  refine ⟨⟨ν, Λ, hb⟩, fun _ _ => G, fun _ _ => hWp, ?_,
    ⟨m, fun _ _ => tendsto_const_nhds⟩,
    ⟨fun _ => ⇑(v : W).value, fun _ => G, fun _ => ⟨hlimit, htr'⟩⟩⟩
  · intro i j
    constructor
    · intro y R hR hRB
      dsimp only
      have hNeg : ((0 : Measure B).comap (Set.inclusion (subset_closure.trans
          hRB))).toSignedMeasure = 0 :=
        (Measure.toSignedMeasure_congr (Measure.comap_zero _)).trans Measure.toSignedMeasure_zero
      change IsBallEnergyMeasure y R hR p
        ((κ.comap (Set.inclusion (subset_closure.trans hRB))).toSignedMeasure -
          ((0 : Measure B).comap (Set.inclusion (subset_closure.trans hRB))).toSignedMeasure)
      rw [hNeg, sub_zero]
      exact energy_comap (show euclidBall y R ≤ B from subset_closure.trans hRB)
        (Metric.isBounded_ball.subset (euclidBall_subset_ball y R)) hB κ hκ
    · intro φ hφ
      obtain ⟨w, hval, _, heq⟩ := hL φ hφ
      obtain ⟨z, hz, hzD⟩ := exists_sobolev_of_smooth_compactSupport (Ω := B) (r := p) hφ.1 hφ.2.1
      have hD := (sobolev_ofLp_grad_ae_eq (hval.trans hz.symm)).trans hzD
      have hg : (fun x => dot (b x (G x)) (WithLp.ofLp (smoothGradient φ x))) =ᵐ[
          volume.restrict (B : Set (Fin n → ℝ))]
          fun x => dot (b x (WithLp.ofLp ((v : W).grad x))) (WithLp.ofLp ((w : W).grad x)) := by
        filter_upwards [hD] with x hx
        rw [ofLp_smoothGradient, hx]
      refine ⟨(hv w).1.congr hg.symm, ?_⟩
      rw [integral_congr_ae hg, (hv w).2]
      change L w = (∫ x : B, φ x ∂κ) - ∫ x : B, φ x ∂(0 : Measure B)
      change L w = ∫ᵛ x, φ ((x : B) : Fin n → ℝ) ∂<•κ.toSignedMeasure at heq
      rw [heq, VectorMeasure.integral_toSignedMeasure, integral_zero_measure, sub_zero]
end PLaplace.Paper

end
