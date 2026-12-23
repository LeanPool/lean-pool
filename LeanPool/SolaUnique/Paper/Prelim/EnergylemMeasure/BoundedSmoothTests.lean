/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Library.Common.Sobolev.MollifierSequence

import LeanPool.SolaUnique.Library.Common.Sobolev.DomainRestriction
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import all LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.AmbientDensity
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Continuity
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Limit
import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension

/-! # Energylem Measure: Bounded Smooth Tests -/

public section

open MeasureTheory Filter Topology TopologicalSpace Set
open scoped ContDiff ENNReal Convolution

namespace PLaplace.Paper.energylem_measure

private theorem eq_of_ae_value {n : ℕ} {Ω : Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {u v : SobolevSpace Ω p}
    (h : u.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value) : u = v := by
  have hv : u.value = v.value := Lp.ext h
  have hg : u.grad = v.grad := Lp.ext (sobolev_grad_ae_eq h)
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext hv hg

private theorem ae_le_essential_amplitude {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : MemLp f ⊤ μ) :
    ∀ᵐ x ∂μ, |f x| ≤ (eLpNorm f ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
  simpa only [toReal_eNorm, Real.norm_eq_abs] using ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hx

private theorem memLp_mollifyAtLevel {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {f : (Fin n → ℝ) → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume) (j : ℕ) :
    MemLp (mollifyAtLevel j f) (ENNReal.ofReal p) volume := by
  have hp' := ENNReal.one_le_ofReal.2 hp
  exact (eLpNorm_mollify_le hp' ENNReal.ofReal_ne_top (mollifierBumpAtLevel n j)
    hf.aestronglyMeasurable).trans_lt hf.eLpNorm_lt_top

/-- Mollification of any representative of a whole-space Sobolev element gives smooth graph
elements converging in the whole-space graph norm. -/
private theorem whole_mollifications {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    (w : SobolevSpace (⊤ : Opens (Fin n → ℝ)) p)
    {f : (Fin n → ℝ) → ℝ} (hf : w.value =ᵐ[volume] f) :
    ∃ s : ℕ → SobolevSpace (⊤ : Opens (Fin n → ℝ)) p,
      (∀ j, ContDiff ℝ ∞ (mollifyAtLevel j f) ∧ (s j).value =ᵐ[volume] mollifyAtLevel j f) ∧
      Tendsto s atTop (𝓝 w) := by
  have hp : 1 ≤ p := Fact.out
  have hfp : MemLp f (ENNReal.ofReal p) volume := (X9_memLp_top (Lp.memLp w.value)).ae_eq hf
  have hfl := hfp.locallyIntegrable (ENNReal.one_le_ofReal.2 hp)
  have hsmooth (j : ℕ) := contDiff_mollifyAtLevel j hfl
  have hg (i : Fin n) : MemLp (fun x => w.grad x i) (ENNReal.ofReal p) volume :=
    X9_memLp_top ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (Lp.memLp w.grad))
  have hwhole (j : ℕ) : MemSobolev (⊤ : Opens (Fin n → ℝ)) p hp (mollifyAtLevel j f)
      (fun x i => fderiv ℝ (mollifyAtLevel j f) x (Pi.single i 1)) := by
    simp only [MemSobolev, Opens.coe_top, Measure.restrict_univ]
    refine ⟨memLp_mollifyAtLevel hp hfp j, memLp_pi_iff.2 fun i => ?_,
      hasWeakGradient_of_contDiff (hsmooth j)⟩
    simpa only [fderiv_mollifyAtLevel j hfl i (X9_weak_whole w hf i)] using
      memLp_mollifyAtLevel hp (hg i) j
  choose s hsv hsg using fun j => exists_sobolev_of_memSobolev hp (hwhole j)
  refine ⟨s, fun j => ⟨hsmooth j, X9_ae_eq_top (hsv j)⟩, tendsto_of_sobolev_components ?_ ?_⟩
  · have hlim := tendsto_mollify (ENNReal.one_le_ofReal.2 hp) ENNReal.ofReal_ne_top
      (ρ := mollifierBumpAtLevel n) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) hfp
    refine X9_tendsto_Lp (F := fun j => mollifyAtLevel j f - f) (fun j => ?_) (fun η hη => ?_)
    · filter_upwards [Lp.coeFn_sub (s j).value w.value, hsv j, X9_ae_eq_top' hf] with x hx hv hw
      simp only [hx, Pi.sub_apply, hv, hw]
    · filter_upwards [(ENNReal.tendsto_nhds_zero.1 hlim) _ (ENNReal.ofReal_pos.2 hη)] with j hj
      simpa only [X9_eLpNorm_top, mollifyAtLevel, mollifierAtLevel] using hj
  · refine X9_tendsto_Lp (F := fun j x => WithLp.toLp 2
      (fun i => fderiv ℝ (mollifyAtLevel j f) x (Pi.single i 1)) - w.grad x)
      (fun j => ?_) (fun η hη => ?_)
    · filter_upwards [Lp.coeFn_sub (s j).grad w.grad, hsg j] with x hx hgx
      rw [hx, Pi.sub_apply, ← hgx, WithLp.toLp_ofLp]
    · filter_upwards [X9_grad_err w hfl hf hη] with j hj
      simpa only [X9_eLpNorm_top, X9_conv] using hj

private theorem clip_zero (k : ℝ) (hk : 0 ≤ k) : max (-k) (min 0 k) = 0 := by
  rw [min_eq_left hk, max_eq_right (neg_nonpos.mpr hk)]

private theorem abs_clip_le (k : ℝ) (hk : 0 ≤ k) (t : ℝ) : |max (-k) (min t k)| ≤ k := by
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- Extend the continuous Sobolev truncation to the height zero by the constant zero map. -/
private theorem continuous_clip {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {k : ℝ} (hk : 0 ≤ k) :
    ∃ T : SobolevSpace (⊤ : Opens (Fin n → ℝ)) p → SobolevSpace (⊤ : Opens (Fin n → ℝ)) p,
      Continuous T ∧ ∀ u, (T u).value =ᵐ[volume] fun x => max (-k) (min (u.value x) k) := by
  rcases hk.eq_or_lt with rfl | hpos
  · refine ⟨fun _ => 0, continuous_const, fun u => ?_⟩
    rw [sobolev_value_zero]
    filter_upwards [X9_ae_eq_top (Lp.coeFn_zero ℝ (ENNReal.ofReal p)
      (volume.restrict ((⊤ : Opens (Fin n → ℝ)) : Set (Fin n → ℝ))))] with x hx
    simp only [hx, Pi.zero_apply, neg_zero, max_eq_left (min_le_right (u.value x) 0)]
  · obtain ⟨T, hTc, hT⟩ := continuous_truncW (Ω := (⊤ : Opens (Fin n → ℝ))) (r := p) k hpos
    exact ⟨T, hTc, fun u => X9_ae_eq_top (hT u).1⟩

/-- A compactly supported input has mollifications with compact support in any open set
containing its support, for all sufficiently large levels. -/
private theorem eventually_mollify_support {n : ℕ} {Ω : Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hf : ∀ x ∉ K, f x = 0) :
    ∀ᶠ j in atTop, HasCompactSupport (mollifyAtLevel j f) ∧
      tsupport (mollifyAtLevel j f) ⊆ (Ω : Set (Fin n → ℝ)) := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_thickening_subset_open Ω.isOpen hKΩ
  have hrad : Tendsto (fun j => (mollifierBumpAtLevel n j).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hrad.eventually (gt_mem_nhds hδ)] with j hj
  have hs : tsupport (mollifyAtLevel j f) ⊆ Metric.cthickening (mollifierBumpAtLevel n j).rOut K :=
    tsupport_mollify_subset (mollifierBumpAtLevel n j) hf
  exact ⟨hK.cthickening.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans ((Metric.cthickening_subset_thickening' hδ hj K).trans hδΩ)⟩

private theorem zero_extension_value {n : ℕ} {Ω : Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {u : zeroTraceSubspace Ω p} {v : SobolevSpace (⊤ : Opens (Fin n → ℝ)) p}
    (hv : v.value =ᵐ[volume] (Ω : Set (Fin n → ℝ)).indicator ⇑(u : SobolevSpace Ω p).value)
    {f : (Fin n → ℝ) → ℝ}
    (hf : (u : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f)
    (hs : tsupport f ⊆ (Ω : Set (Fin n → ℝ))) :
    v.value =ᵐ[volume] f := by
  filter_upwards [hv, (ae_restrict_iff' Ω.isOpen.measurableSet).1 hf] with x hx hfx
  rw [hx]
  by_cases h : x ∈ (Ω : Set (Fin n → ℝ))
  · exact (indicator_of_mem h _).trans (hfx h)
  · exact (indicator_of_notMem h _).trans
      (image_eq_zero_of_notMem_tsupport (fun hsx => h (hs hsx))).symm

section Dirichlet

variable {n : ℕ} {Ω : Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]

local notation "W₀" => zeroTraceSubspace Ω p
local notation "Wℝ" => SobolevSpace (⊤ : Opens (Fin n → ℝ)) p
local notation "μ" => volume.restrict (Ω : Set (Fin n → ℝ))

private theorem zero_trace_smooth_sequence (w : W₀) :
    ∃ (ψ : ℕ → (Fin n → ℝ) → ℝ) (u : ℕ → W₀),
      (∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧ tsupport (ψ i) ⊆ Ω ∧
        (u i : SobolevSpace Ω p).value =ᵐ[μ] ψ i) ∧ Tendsto u atTop (𝓝 w) := by
  have hw : w.val ∈ (Submodule.span ℝ (smoothSobolevTests Ω p)).topologicalClosure := w.2
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hw
  have hclosure : w.val ∈ closure (smoothSobolevTests Ω p) :=
    closure_mono span_smoothSobolevTests_subset hw
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.1 hclosure
  let u (i : ℕ) : W₀ :=
    ⟨v i, Submodule.le_topologicalClosure _ (Submodule.subset_span (hv i))⟩
  have hu (i : ℕ) := hv i
  choose ψ hψs hψc hψΩ hvψ _ using hu
  exact ⟨ψ, u, fun i => ⟨hψs i, hψc i, hψΩ i, hvψ i⟩, tendsto_subtype_rng.2 hvlim⟩

private theorem choose_mollification_level
    {ψ : (Fin n → ℝ) → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ (Ω : Set (Fin n → ℝ)))
    {s : ℕ → Wℝ} {z : Wℝ} (hlim : Tendsto s atTop (𝓝 z)) (i : ℕ) :
    let f := fun x => max (-k) (min (ψ x) k)
    ∃ j, i ≤ j ∧ HasCompactSupport (mollifyAtLevel j f) ∧
      tsupport (mollifyAtLevel j f) ⊆ (Ω : Set (Fin n → ℝ)) ∧
      dist (s j) z < 1 / ((i : ℝ) + 1) := by
  let f := fun x => max (-k) (min (ψ x) k)
  have hsup := eventually_mollify_support hψc hψΩ (f := f)
    (fun x hx => by
      change max (-k) (min (ψ x) k) = 0
      rw [image_eq_zero_of_notMem_tsupport hx, clip_zero k hk])
  have hdist : ∀ᶠ j in atTop, dist (s j) z < 1 / ((i : ℝ) + 1) :=
    (Metric.tendsto_nhds.1 hlim) _ (by positivity)
  have hgood := (eventually_ge_atTop i).and (hsup.and hdist)
  exact (hgood.mono fun _ ⟨hj, ⟨hc, hsub⟩, hd⟩ => ⟨hj, hc, hsub, hd⟩).exists

private theorem dirichlet_approximation
    (Z : W₀ →ₗᵢ[ℝ] Wℝ)
    (hZ : ∀ w : W₀, (Z w).value =ᵐ[volume]
      (Ω : Set (Fin n → ℝ)).indicator ⇑(w : SobolevSpace Ω p).value)
    (w : W₀) {k : ℝ} (hk : 0 ≤ k)
    (hw : ∀ᵐ x ∂μ, |(w : SobolevSpace Ω p).value x| ≤ k) :
    ∃ (ψ : ℕ → (Fin n → ℝ) → ℝ) (u : ℕ → W₀) (level : ℕ → ℕ) (t : ℕ → W₀),
      (∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧ tsupport (ψ i) ⊆ Ω ∧
        (u i : SobolevSpace Ω p).value =ᵐ[μ] ψ i) ∧
      Tendsto u atTop (𝓝 w) ∧ Tendsto level atTop atTop ∧
      (∀ i,
        let φ := mollifyAtLevel (level i) (fun x => max (-k) (min (ψ i x) k))
        ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
          (∀ x, |φ x| ≤ k) ∧ (t i : SobolevSpace Ω p).value =ᵐ[μ] φ ∧
          (Z (t i)).value =ᵐ[volume] φ) ∧
      Tendsto t atTop (𝓝 w) ∧ Tendsto (fun i => Z (t i)) atTop (𝓝 (Z w)) := by
  have hZb : ∀ᵐ x ∂volume, |(Z w).value x| ≤ k := by
    filter_upwards [hZ w, (ae_restrict_iff' Ω.isOpen.measurableSet).1 hw] with x hx hbound
    rw [hx]
    by_cases h : x ∈ (Ω : Set (Fin n → ℝ))
    · rw [indicator_of_mem h]
      exact hbound h
    · rw [indicator_of_notMem h, abs_zero]
      exact hk
  obtain ⟨ψ, u, hψ, hulim⟩ := zero_trace_smooth_sequence w
  have hZu (i : ℕ) : (Z (u i)).value =ᵐ[volume] ψ i :=
    zero_extension_value (hZ (u i)) (hψ i).2.2.2 (hψ i).2.2.1
  obtain ⟨T, hTc, hT⟩ := continuous_clip (n := n) (p := p) hk
  have hTw : T (Z w) = Z w := by
    refine eq_of_ae_value (X9_ae_eq_top' ?_)
    filter_upwards [hT (Z w), hZb] with x hx hb
    rcases abs_le.1 hb with ⟨hl, hh⟩
    rw [hx, min_eq_left hh, max_eq_right hl]
  have hTlim : Tendsto (fun i => T (Z (u i))) atTop (𝓝 (Z w)) := by
    have hlim : Tendsto (fun i => T (Z (u i))) atTop (𝓝 (T (Z w))) :=
      (hTc.tendsto (Z w)).comp ((Z.continuous.tendsto w).comp hulim)
    rwa [hTw] at hlim
  let clipped (i : ℕ) (x : Fin n → ℝ) := max (-k) (min (ψ i x) k)
  have hclip (i : ℕ) : (T (Z (u i))).value =ᵐ[volume] clipped i := by
    filter_upwards [hT (Z (u i)), hZu i] with x hx hux
    simpa only [clipped, hux] using hx
  choose s hs hslim using fun i => whole_mollifications (T (Z (u i))) (hclip i)
  choose level hlevel hcompact hsupport hdist using fun i =>
    choose_mollification_level hk (hψ i).2.1 (hψ i).2.2.1 (hslim i) i
  let φ (i : ℕ) := mollifyAtLevel (level i) (clipped i)
  have htest (i : ℕ) : ∃ t : W₀, (t : SobolevSpace Ω p).value =ᵐ[μ] φ i := by
    obtain ⟨z, hz, hzv, _⟩ := exists_zeroTrace_of_smooth_compactSupport Ω p (φ i)
      (hs i (level i)).1 (hcompact i) (hsupport i)
    exact ⟨⟨z, hz⟩, hzv⟩
  choose t ht using htest
  have hZφ (i : ℕ) : (Z (t i)).value =ᵐ[volume] φ i :=
    zero_extension_value (hZ (t i)) (ht i) (hsupport i)
  have hZs (i : ℕ) : Z (t i) = s i (level i) :=
    eq_of_ae_value (X9_ae_eq_top' ((hZφ i).trans (hs i (level i)).2.symm))
  have hZlim : Tendsto (fun i => Z (t i)) atTop (𝓝 (Z w)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
      (tendsto_iff_dist_tendsto_zero.1 hTlim)
    rw [add_zero] at h
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h
    rw [hZs i]
    exact (dist_triangle _ (T (Z (u i))) _).trans (add_le_add (hdist i).le le_rfl)
  refine ⟨ψ, u, level, t, hψ, hulim, tendsto_atTop_mono hlevel tendsto_id,
    fun i => ⟨(hs i (level i)).1, hcompact i, hsupport i, fun x => ?_, ht i, hZφ i⟩, ?_, hZlim⟩
  · exact X9_abs_conv_le (level i) (Eventually.of_forall fun x => abs_clip_le k hk (ψ i x)) x
  · rw [tendsto_iff_dist_tendsto_zero] at hZlim ⊢
    simpa only [Z.isometry.dist_eq] using hZlim

end Dirichlet

/-- `energylem-measure#bounded-smooth-tests`. For a bounded energy
test, mollification of the fixed reflected extension in the Neumann problem, and interior
mollification after clipping a compact smooth approximation in the Dirichlet problem, preserve
the exact essential amplitude. Both sequences converge on the domain and after extension. -/
theorem bounded_smooth_tests {n : ℕ} (Ω : Opens (Fin n → ℝ))
    (_hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hc : IsConnected (Ω : Set (Fin n → ℝ)))
    (_hL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (_hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
    let W := SobolevSpace Ω p
    let W₀ := zeroTraceSubspace Ω p
    let Wℝ := SobolevSpace (⊤ : Opens (Fin n → ℝ)) p
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let amplitude (w : W) := (eLpNorm ⇑w.value ⊤ μ).toReal
    (∀ (E : W →L[ℝ] Wℝ)
        (_ : ∀ w, (E w).value =ᵐ[μ] w.value)
        (_ : ∀ (w : W) (a b : ℝ), (∀ᵐ x ∂μ, a ≤ w.value x ∧ w.value x ≤ b) →
          ∀ᵐ x ∂volume, min a 0 ≤ (E w).value x ∧ (E w).value x ≤ max b 0)
        (w : W), MemLp ⇑w.value ⊤ μ →
      ∀ f : (Fin n → ℝ) → ℝ, (E w).value =ᵐ[volume] f →
      ∃ (s : ℕ → Wℝ) (t : ℕ → W),
        (∀ i, ContDiff ℝ ∞ (mollifyAtLevel i f) ∧
          (∀ x, |mollifyAtLevel i f x| ≤ amplitude w) ∧
          (s i).value =ᵐ[volume] mollifyAtLevel i f ∧
          (t i).value =ᵐ[μ] mollifyAtLevel i f) ∧
        Tendsto s atTop (𝓝 (E w)) ∧ Tendsto t atTop (𝓝 w)) ∧
    (∀ (Z : W₀ →ₗᵢ[ℝ] Wℝ)
        (_ : ∀ w : W₀, (Z w).value =ᵐ[volume] (Ω : Set (Fin n → ℝ)).indicator ⇑(w : W).value)
        (w : W₀), MemLp ⇑(w : W).value ⊤ μ →
      ∃ (ψ : ℕ → (Fin n → ℝ) → ℝ) (u : ℕ → W₀) (level : ℕ → ℕ) (t : ℕ → W₀),
        (∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧ tsupport (ψ i) ⊆ Ω ∧
          (u i : W).value =ᵐ[μ] ψ i) ∧
        Tendsto u atTop (𝓝 w) ∧ Tendsto level atTop atTop ∧
        (∀ i,
          let φ := mollifyAtLevel (level i)
            (fun x => max (-amplitude w) (min (ψ i x) (amplitude w)))
          ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
            (∀ x, |φ x| ≤ amplitude w) ∧ (t i : W).value =ᵐ[μ] φ ∧
            (Z (t i)).value =ᵐ[volume] φ) ∧
        Tendsto t atTop (𝓝 w) ∧ Tendsto (fun i => Z (t i)) atTop (𝓝 (Z w))) := by
  let : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
  dsimp only
  constructor
  · intro E hE hEb w hw f hf
    let k := (eLpNorm ⇑w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal
    have hk : 0 ≤ k := ENNReal.toReal_nonneg
    have hbound := ae_le_essential_amplitude hw
    have hfb : ∀ᵐ x ∂volume, |f x| ≤ k := by
      have h := hEb w (-k) k (hbound.mono fun _ hx => abs_le.1 hx)
      rw [min_eq_left (neg_nonpos.mpr hk), max_eq_left hk] at h
      filter_upwards [h, hf] with x hx hfx
      rw [← hfx]
      exact abs_le.2 hx
    obtain ⟨s, hs, hlim⟩ := whole_mollifications (E w) hf
    obtain ⟨R, hR⟩ := exists_sobolev_restrict (U := (⊤ : Opens (Fin n → ℝ))) (V := Ω)
      (by simp) p
    have hRw : R (E w) = w := eq_of_ae_value ((hR _).trans (hE w))
    refine ⟨s, fun i => R (s i), fun i => ⟨(hs i).1, fun x => ?_, (hs i).2,
      (hR _).trans (ae_restrict_of_ae (hs i).2)⟩, hlim, ?_⟩
    · exact X9_abs_conv_le i hfb x
    · have hlocal : Tendsto (fun i => R (s i)) atTop (𝓝 (R (E w))) :=
        (R.continuous.tendsto (E w)).comp hlim
      rwa [hRw] at hlocal
  · intro Z hZ w hw
    exact dirichlet_approximation Z hZ w ENNReal.toReal_nonneg (ae_le_essential_amplitude hw)

end PLaplace.Paper.energylem_measure

end
