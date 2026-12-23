/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.L1
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Potential.SmoothCutoff
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport

/-!
# The local equation for bounded Sobolev tests (`eq:L-eq2`)

In the paper: under (L), "by density and Lemma `energylem-measure`, (eq:L-eq)
extends to all bounded `φ ∈ W^{1,p}(Q)` with compact support in `Q`, and to all bounded
`φ ∈ W^{1,p}_0(B)`, `B ⋐ Q`, in the form `∫_Q b(x,Dv_{i,j})·Dφ dx = ∫_Q φ̃ dm_{i,j}`."

* The setting is (L) (`SatisfiesLocalFluxAssumptions`). `Dv_{i,j}` is any weak gradient of
  `v_{i,j}` in `W^{1,p}_loc(Q)` (gradients are unique a.e.), and `∫_Q φ̃ dm = ∫ φ̃ dm⁺ - ∫ φ̃ dm⁻`
  for the Jordan pair of `m_{i,j}`, as in (L1). `φ̃` is every quasi continuous representative of
  `φ` on `Q` (quasi continuous on `Q`, equal to `φ` a.e. in `Q`).
* First clause: `φ ∈ W^{1,p}(Q)` with weak gradient `Dφ`, bounded on `Q`, vanishing a.e. outside
  a compact `K ⊂ Q` (the compact support as in `energylem_measure`).
* Second clause: `B = B_R(x₀)` with closed ball in `Q` (as in `lem_comp`), `φ ∈ W^{1,p}(B)` with
  weak gradient `Dφ`, bounded on `B`, and `φ ∈ W^{1,p}_0(B)` (some element of `zeroTraceSubspace`
  has value `φ` a.e. on `B`), extended by zero to `Q`: the left side is the integral over `B`, and
  `φ̃` represents the extension `1_B φ`.
* Each clause states that the integrand on the left is integrable and that `φ̃` is integrable for
  `m⁺` and `m⁻`, so no side reads a filled-in value.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

open Filter Topology Metric
open scoped ContDiff Convolution ENNReal NNReal

private theorem len_sq {n : ℕ} (x : Fin n → ℝ) : len x ^ 2 = dot x x :=
  Real.sq_sqrt (dot_self_nonneg x)

private theorem unitBall_isLipschitzDomain {n : ℕ} :
    IsLipschitzDomain (euclidBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ)) := by
  intro x hx
  have hc : closure (euclidBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ)) ⊆ {y | len y ≤ 1} :=
    closure_minimal (fun y hy => by
      have hy' : len (y - 0) < 1 := hy
      simpa only [Set.mem_ofPred_eq, sub_zero] using hy'.le)
      (isClosed_le continuous_len continuous_const)
  rw [frontier, (euclidBall (0 : Fin n → ℝ) 1).isOpen.interior_eq] at hx
  have hxlen : len x = 1 := le_antisymm (hc hx.1) (le_of_not_gt fun h => hx.2 (by
    change len (x - 0) < 1
    simpa only [sub_zero] using h))
  let a : (Fin n → ℝ) → ℝ := fun y => min (len y) (1 / 2)
  let s : (Fin n → ℝ) → ℝ := fun y => Real.sqrt (1 - a y ^ 2)
  have han (y) : 0 ≤ a y := le_min (len_nonneg _) (by norm_num)
  have hab (y) : a y ≤ 1 / 2 := min_le_right _ _
  have hs2 (y) : s y ^ 2 = 1 - a y ^ 2 := Real.sq_sqrt (by nlinarith [han y, hab y])
  have hs (y) : 1 / 2 ≤ s y := by
    have hsn := Real.sqrt_nonneg (1 - a y ^ 2)
    change 0 ≤ s y at hsn
    nlinarith [hs2 y, han y, hab y]
  refine ⟨-x, by rw [len_neg, hxlen], 1 / 2, 1 / 2, 1, by norm_num, by norm_num,
    zero_le_one, fun y => 1 - s y, ?_, ?_, ?_⟩
  · norm_num [s, a, len_zero]
  · intro y z _ _
    have hdiff : |a y - a z| ≤ len (y - z) := by
      calc
        |a y - a z| ≤ |len y - len z| := by
          simpa only [a, sub_self, abs_zero, max_eq_left (abs_nonneg (len y - len z))] using
            (abs_min_sub_min_le_max (len y) (1 / 2) (len z) (1 / 2))
        _ ≤ len (y - z) := by
          rw [abs_sub_le_iff]
          have hy := len_sub_le y z 0
          have hz := len_sub_le z y 0
          simp only [sub_zero] at hy hz
          rw [len_sub_comm z y] at hz
          exact ⟨by linarith only [hy], by linarith only [hz]⟩
    have hsum : 1 ≤ s y + s z := by linarith only [hs y, hs z]
    have hasum : a y + a z ≤ 1 := by linarith only [hab y, hab z]
    have hpos : 0 ≤ s y + s z := zero_le_one.trans hsum
    have hapos : 0 ≤ a y + a z := add_nonneg (han y) (han z)
    rw [one_mul, show 1 - s y - (1 - s z) = s z - s y by ring]
    calc
      |s z - s y| ≤ |s z - s y| * (s z + s y) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (show 1 ≤ s z + s y by linarith only [hsum]) (abs_nonneg (s z - s y))
      _ = |a y - a z| * (a y + a z) := by
        rw [← abs_of_nonneg (show 0 ≤ s z + s y by linarith only [hpos]),
          ← abs_mul, ← abs_of_nonneg hapos, ← abs_mul]
        congr 1
        calc
          (s z - s y) * (s z + s y) = s z ^ 2 - s y ^ 2 := by ring
          _ = (a y - a z) * (a y + a z) := by rw [hs2, hs2]; ring
      _ ≤ |a y - a z| := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hasum (abs_nonneg (a y - a z))
      _ ≤ _ := hdiff
  · intro y t hy hylen ht
    have ha_eq : a y = len y := min_eq_left hylen.le
    have htx : 0 < 1 - t := by linarith only [(abs_lt.mp ht).2]
    have hxy : dot y x = 0 := by
      have : dot y (-x) = -dot y x := by simp only [dot, Pi.neg_apply, mul_neg,
          Finset.sum_neg_distrib]
      linarith only [hy, this]
    have hvec : x + y + t • (-x) = y + (1 - t) • x := by
      ext k
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have he : len (y + (1 - t) • x) ^ 2 = len y ^ 2 + (1 - t) ^ 2 := by
      have hcomm (u v : Fin n → ℝ) : dot u v = dot v u := by
        unfold dot
        exact Finset.sum_congr rfl fun k _ => mul_comm (u k) (v k)
      rw [len_sq, len_sq, dot_add_right, hcomm (y + (1 - t) • x) y,
        dot_add_right, dot_smul, hxy, mul_zero, add_zero,
        dot_smul, hcomm (y + (1 - t) • x) x, dot_add_right, dot_smul,
        hcomm x y, hxy, zero_add, ← len_sq x, hxlen]
      ring
    change len (x + y + t • (-x) - 0) < 1 ↔ 1 - s y < t
    rw [sub_zero, hvec]
    have hs2' := hs2 y
    rw [ha_eq] at hs2'
    have hnon := len_nonneg (y + (1 - t) • x)
    constructor <;> intro h
    · have hlt : len (y + (1 - t) • x) ^ 2 < 1 := by nlinarith
      have hslt : (1 - t) ^ 2 < s y ^ 2 := by linarith only [hlt, he, hs2']
      have := (sq_lt_sq₀ htx.le ((by linarith only [hs y]) : 0 ≤ s y)).mp hslt
      linarith only [this]
    · have hst : 1 - t < s y := by linarith only [h]
      have hlt := (sq_lt_sq₀ htx.le ((by linarith only [hs y]) : 0 ≤ s y)).mpr hst
      have hslt : len (y + (1 - t) • x) ^ 2 < (1 : ℝ) ^ 2 := by
        linarith only [hlt, he, hs2']
      exact (sq_lt_sq₀ hnon zero_le_one).mp hslt

/-- Mollification supplies a common interior compact support and convergence of both parts
of the Sobolev jet. -/
private theorem compact_smooth_approx {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} (hp : 1 ≤ p) {u : (Fin n → ℝ) → ℝ} {D : (Fin n → ℝ) → (Fin n → ℝ)}
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKQ : K ⊆ Q)
    (huK : ∀ x, x ∉ K → u x = 0) (hDK : ∀ x, x ∉ K → D x = 0)
    (hu : MemLp u (ENNReal.ofReal p) volume) (hD : MemLp D (ENNReal.ofReal p) volume)
    (hW : HasWeakGradient Q u D) :
    ∃ (L : Set (Fin n → ℝ)) (ψ : ℕ → (Fin n → ℝ) → ℝ),
      IsCompact L ∧ L ⊆ Q ∧ K ⊆ L ∧
      (∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ L) ∧
      Tendsto (fun j => eLpNorm (fun x => ψ j x - u x) (ENNReal.ofReal p) volume) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => (fun i => fderiv ℝ (ψ j) x (Pi.single i 1)) - D x)
        (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hδQ⟩ := hK.exists_thickening_subset_open Q.isOpen hKQ
  let L := cthickening (δ / 2) K
  have hL : IsCompact L := hK.cthickening
  have hLQ : L ⊆ Q :=
    (cthickening_subset_thickening' hδ (half_lt_self hδ) K).trans hδQ
  obtain ⟨ρ, hρ, hρδ, _⟩ := exists_bumps (n := n) (half_pos hδ)
  let ψ := fun j => (ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  let H := fun j => (ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D
  have hq : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hul := hu.locallyIntegrable hq
  have hDl := hD.locallyIntegrable hq
  have hts (j) : tsupport (ψ j) ⊆ cthickening (ρ j).rOut K := tsupport_mollify_subset (ρ j) huK
  have hth (j) : cthickening (ρ j).rOut K ⊆ thickening (δ / 2) K :=
    cthickening_subset_thickening' (half_pos hδ) (hρδ j) K
  have hg (j) (x) : (fun i => fderiv ℝ (ψ j) x (Pi.single i 1)) = H j x := by
    by_cases hx : x ∈ thickening (δ / 2) K
    · funext i
      refine fderiv_mollify hW (fun y hy => huK y fun hyK => hy (hKQ hyK))
        (fun y hy => hDK y fun hyK => hy (hKQ hyK)) hul hDl (ρ j) x ?_ i
      intro y hy
      obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.mp hx
      refine hδQ (mem_thickening_iff.mpr ⟨z, hz, ?_⟩)
      have hyx : dist y x ≤ (ρ j).rOut := hy
      exact (dist_triangle y x z).trans_lt (by linarith only [hyx, hxz, hρδ j])
    · have hdx : x ∉ tsupport (fderiv ℝ (ψ j)) :=
        fun h => hx (hth j (hts j (tsupport_fderiv_subset ℝ h)))
      rw [image_eq_zero_of_notMem_tsupport hdx]
      change (fun i => (0 : (Fin n → ℝ) →L[ℝ] ℝ) (Pi.single i 1)) =
        ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D) x
      rw [mollify_eq_zero_of_notMem_cthickening (ρ j) hDK le_rfl fun h => hx (hth j h)]
      rfl
  refine ⟨L, ψ, hL, hLQ, self_subset_cthickening K, fun j => ?_, ?_, ?_⟩
  · have hs : tsupport (ψ j) ⊆ L := (hts j).trans ((hth j).trans (thickening_subset_cthickening
      _ _))
    exact ⟨(ρ j).hasCompactSupport_normed.contDiff_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) ((ρ j).contDiff_normed (n := ⊤)) hul,
      hL.of_isClosed_subset (isClosed_tsupport _) hs, hs⟩
  · exact tendsto_mollify hq ENNReal.ofReal_ne_top hρ hu
  · simp only [hg]
    exact tendsto_mollify hq ENNReal.ofReal_ne_top hρ hD

/-- Continuity of the flux pairing along strong convergence of the test gradients. -/
private theorem tendsto_integral_dot {n : ℕ} {μ : Measure (Fin n → ℝ)} {p : ℝ}
    (hp : 1 < p) {B D : (Fin n → ℝ) → (Fin n → ℝ)}
    {D' : ℕ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hB : MemLp B (ENNReal.ofReal (p / (p - 1))) μ)
    (hD : MemLp D (ENNReal.ofReal p) μ)
    (hD' : ∀ j, MemLp (D' j) (ENNReal.ofReal p) μ)
    (hlim : Tendsto (fun j => eLpNorm (D' j - D) (ENNReal.ofReal p) μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, dot (B x) (D' j x) ∂μ) atTop (𝓝 (∫ x, dot (B x) (D x) ∂μ)) := by
  let _ : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp).symm.ennrealOfReal
  have hlin := integrable_dot hB hD
  refine tendsto_integral_of_L1 _ hlin.aestronglyMeasurable
    (Eventually.of_forall fun j => integrable_dot hB (hD' j)) ?_
  have hmul := ENNReal.Tendsto.const_mul
    (a := (n : ℝ≥0) * eLpNorm B (ENNReal.ofReal (p / (p - 1))) μ) hlim
    (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top hB.eLpNorm_lt_top.ne))
  rw [mul_zero] at hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ => zero_le)
      fun j => ?_
  have hDdiff := ((hD' j).sub hD).aestronglyMeasurable
  simp_rw [dot_sub_right]
  change ∫⁻ x, ‖dot (B x) ((D' j - D) x)‖ₑ ∂μ ≤ _
  rw [← eLpNorm_one_eq_lintegral_eNorm
    (continuous_dot.comp_aestronglyMeasurable (hB.aestronglyMeasurable.prodMk hDdiff))]
  exact eLpNorm_dot_le hB.aestronglyMeasurable hDdiff

/-- A smooth test supported inside an open subset has the same integral against the
pullback as against the original measure. -/
private theorem integral_comap_inclusion {n : ℕ} {U Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (hUQ : U ≤ Q) (μ : Measure Q) {φ : (Fin n → ℝ) → ℝ} (hφ : tsupport φ ⊆ U) :
    ∫ y : U, φ y ∂(μ.comap (Set.inclusion hUQ)) = ∫ y : Q, φ y ∂μ := by
  let i : U → Q := Set.inclusion hUQ
  have hi : MeasurableEmbedding i :=
    (TopologicalSpace.Opens.isOpenEmbedding_of_le hUQ).measurableEmbedding
  change ∫ y : U, φ (i y) ∂(μ.comap i) = _
  rw [← hi.integral_map (fun y : Q => φ y), hi.map_comap]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy ⟨⟨y, hφ h⟩, Subtype.ext rfl⟩

private theorem finiteMeasure_comap_ball {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {x : Fin n → ℝ} {r : ℝ} (hBQ : {y | len (y - x) ≤ r} ⊆ Q)
    (hle : euclidBall x r ≤ Q) (μ : Measure Q) [IsLocallyFiniteMeasure μ] :
    IsFiniteMeasure (μ.comap (Set.inclusion hle : euclidBall x r → Q)) := by
  refine ⟨?_⟩
  rw [(TopologicalSpace.Opens.isOpenEmbedding_of_le hle).measurableEmbedding.comap_apply]
  refine (measure_mono ?_).trans_lt ((isCompact_preimage Q x r hBQ).measure_lt_top (μ := μ))
  rintro _ ⟨y, _, rfl⟩
  exact ((mem_euclidBall_iff.mp y.property).le)

private theorem integrable_smooth_on_opens {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (μ : Measure Q) [IsLocallyFiniteMeasure μ]
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hφQ : tsupport φ ⊆ Q) : Integrable (fun y : Q => φ y) μ := by
  have hK : IsCompact ((Subtype.val : Q → Fin n → ℝ) ⁻¹' tsupport φ) := by
    rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset
      (fun x hx => ⟨⟨x, hφQ hx⟩, rfl⟩)]
    exact hc
  exact (hφ.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK fun _ h => subset_tsupport _ h)

/-- The indicator of a zero-trace jet and its gradient form a Sobolev jet on every larger open
set. -/
private theorem memSobolev_indicator_of_zeroTrace {n : ℕ}
    {B Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {u : (Fin n → ℝ) → ℝ} {D : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemSobolev B p Fact.out u D)
    (hw : ∃ w ∈ zeroTraceSubspace B p, w.value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] u) :
    MemSobolev Q p Fact.out ((B : Set (Fin n → ℝ)).indicator u)
      ((B : Set (Fin n → ℝ)).indicator D) := by
  obtain ⟨w, hw0, hwv⟩ := hw
  obtain ⟨z, hzv, hzD⟩ := exists_sobolev_of_memSobolev_fact hu
  have hwD := (sobolev_ofLp_grad_ae_eq (hwv.trans hzv.symm)).trans hzD
  obtain ⟨Z, hZ⟩ := exists_zeroExtension B p
  let e := Z ⟨w, hw0⟩
  have hev : ⇑e.value =ᵐ[volume] (B : Set (Fin n → ℝ)).indicator u :=
    (hZ ⟨w, hw0⟩).1.trans ((ae_eq_restrict_iff_indicator_ae_eq B.isOpen.measurableSet).mp hwv)
  have heD : (fun x => WithLp.ofLp (e.grad x)) =ᵐ[volume] (B : Set (Fin n → ℝ)).indicator D := by
    refine ((hZ ⟨w, hw0⟩).2.fun_comp (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)).trans ?_
    have h := (ae_eq_restrict_iff_indicator_ae_eq B.isOpen.measurableSet).mp hwD
    filter_upwards [h] with x hx
    change WithLp.ofLp ((B : Set (Fin n → ℝ)).indicator (⇑w.grad) x) =
      (B : Set (Fin n → ℝ)).indicator D x
    by_cases hxb : x ∈ (B : Set (Fin n → ℝ))
    · simpa only [Set.indicator_of_mem hxb] using hx
    · simp [Set.indicator_of_notMem hxb]
  have he := memSobolev_of_sobolevSpace e
  have hevQ := ae_mono (Measure.restrict_le_self (s := (Q : Set (Fin n → ℝ)))) hev
  have heDQ := ae_mono (Measure.restrict_le_self (s := (Q : Set (Fin n → ℝ)))) heD
  have hle : volume.restrict (Q : Set (Fin n → ℝ)) ≤
      volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
    Measure.restrict_mono (Set.subset_univ _) le_rfl
  exact ⟨(he.1.mono_measure hle).ae_eq hevQ, (he.2.1.mono_measure hle).ae_eq heDQ,
    hasWeakGradient_congr_ae (hasWeakGradient_mono he.2.2 (Set.subset_univ _)) hevQ heDQ⟩

/-- For an interior compactly supported Sobolev test, the smooth approximants converge
in both jet components and in the flux pairing. -/
private theorem compact_flux_approx {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) {A : (Fin n → ℝ) → (Fin n → ℝ)}
    (hA : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ Q →
      MemLp A (ENNReal.ofReal (p / (p - 1))) (volume.restrict L))
    {u : (Fin n → ℝ) → ℝ} {D : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemSobolev Q p Fact.out u D)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKQ : K ⊆ Q)
    (huK : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), x ∉ K → u x = 0) :
    IntegrableOn (fun x => dot (A x) (D x)) Q ∧
    ∃ (L : Set (Fin n → ℝ)) (ψ : ℕ → (Fin n → ℝ) → ℝ),
      IsCompact L ∧ L ⊆ Q ∧
      (∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ L) ∧
      Tendsto (fun j => eLpNorm (fun x => ψ j x - u x) (ENNReal.ofReal p)
        (volume.restrict (Q : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => (fun i => fderiv ℝ (ψ j) x (Pi.single i 1)) - D x)
        (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x in (Q : Set (Fin n → ℝ)), dot (A x)
        (fun i => fderiv ℝ (ψ j) x (Pi.single i 1))) atTop
        (𝓝 (∫ x in (Q : Set (Fin n → ℝ)), dot (A x) (D x))) := by
  obtain ⟨z, hzv, hzD⟩ := exists_sobolev_of_memSobolev_fact hu
  have hz0 : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), x ∉ K → z.value x = 0 := by
    filter_upwards [hzv, huK] with x hx h0 hxK
    rw [hx, h0 hxK]
  have hDK : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), x ∉ K → D x = 0 := by
    filter_upwards [hzD, P3_grad_ae_eq_zero z hK.isClosed hz0] with x hx h0 hxK
    rw [← hx, h0 hxK]
    rfl
  have hind {E : Type} [Zero E] {f : (Fin n → ℝ) → E}
      (h0 : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), x ∉ K → f x = 0) :
      K.indicator f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] f := by
    filter_upwards [h0] with x hx
    by_cases h : x ∈ K
    · exact Set.indicator_of_mem h _
    · rw [Set.indicator_of_notMem h, hx h]
  have hμ : volume.restrict K ≤ volume.restrict (Q : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hKQ le_rfl
  have hv := (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr
    (hu.1.mono_measure hμ)
  have hg := (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr
    (hu.2.1.mono_measure hμ)
  obtain ⟨L, ψ, hL, hLQ, hKL, hψ, hval, hgrad⟩ :=
    compact_smooth_approx hp.le hK hKQ (fun _ hx => Set.indicator_of_notMem hx _)
      (fun _ hx => Set.indicator_of_notMem hx _) hv hg
      (hasWeakGradient_congr_ae hu.2.2 (hind (f := u) huK).symm (hind (f := D) hDK).symm)
  let Ψ := fun j x i => fderiv ℝ (ψ j) x (Pi.single i 1)
  have hΨ0 (j x) (hx : x ∉ L) : Ψ j x = 0 := by
    have hdx : x ∉ tsupport (fderiv ℝ (ψ j)) :=
      fun h => hx ((hψ j).2.2 (tsupport_fderiv_subset ℝ h))
    funext i
    change fderiv ℝ (ψ j) x (Pi.single i 1) = 0
    rw [image_eq_zero_of_notMem_tsupport hdx]
    rfl
  have hD0 : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), x ∉ L → D x = 0 :=
    hDK.mono fun _ hx hxL => hx (fun h => hxL (hKL h))
  have hre {E : Type} [NormedAddCommGroup E] {F : ℕ → (Fin n → ℝ) → E} {f g : (Fin n → ℝ) → E}
      (hfg : f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] g)
      (hlim : Tendsto (fun j => eLpNorm (F j - f) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
      Tendsto (fun j => eLpNorm (F j - g) (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n →
          ℝ))))
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun j => ?_
    rw [eLpNorm_congr_ae ((EventuallyEq.rfl : F j =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] F
        j).sub hfg.symm)]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hvalQ := hre (hind huK) hval
  have hgradQ : Tendsto (fun j => eLpNorm (Ψ j - D) (ENNReal.ofReal p)
      (volume.restrict (Q : Set (Fin n → ℝ)))) atTop (𝓝 0) :=
    hre (hind hDK) hgrad
  have hLμ : volume.restrict L ≤ volume.restrict (Q : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hLQ le_rfl
  have hgradL : Tendsto (fun j => eLpNorm (Ψ j - D) (ENNReal.ofReal p) (volume.restrict L))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgradQ
      (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hLμ)
  let _ : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp).symm.ennrealOfReal
  have hAL := hA L hL hLQ
  have hIL : IntegrableOn (fun x => dot (A x) (D x)) L :=
    integrable_dot hAL (hu.2.1.mono_measure hLμ)
  have hΨLp (j) : MemLp (Ψ j) (ENNReal.ofReal p) (volume.restrict L) := by
    have hc : Continuous (Ψ j) :=
      continuous_pi fun _ => ((hψ j).1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcs : HasCompactSupport (Ψ j) :=
      HasCompactSupport.of_support_subset_isCompact hL fun x hx => by
        by_contra hn
        exact hx (hΨ0 j x hn)
    exact (hc.memLp_of_hasCompactSupport (μ := volume) hcs).restrict _
  have hdot0 : (L.indicator (fun x => dot (A x) (D x))) =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
      fun x => dot (A x) (D x) := by
    filter_upwards [hD0] with x hx
    by_cases hxL : x ∈ L
    · exact Set.indicator_of_mem hxL _
    · rw [Set.indicator_of_notMem hxL, hx hxL, dot_zero]
  have hI : IntegrableOn (fun x => dot (A x) (D x)) Q := by
    have hIL' : Integrable (fun x => dot (A x) (D x)) ((volume.restrict (Q : Set (Fin n →
        ℝ))).restrict L) := by
      rwa [Measure.restrict_restrict_of_subset hLQ]
    exact ((integrable_indicator_iff hL.measurableSet).mpr hIL').congr hdot0
  have he : ∫ x in L, dot (A x) (D x) = ∫ x in (Q : Set (Fin n → ℝ)), dot (A x) (D x) := by
    rw [← Measure.restrict_restrict_of_subset hLQ, ← integral_indicator hL.measurableSet]
    exact integral_congr_ae hdot0
  have hej (j) : ∫ x in L, dot (A x) (Ψ j x) =
      ∫ x in (Q : Set (Fin n → ℝ)), dot (A x) (Ψ j x) :=
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hLQ
      (fun x hx => by rw [hΨ0 j x hx.2, dot_zero])).symm
  have hflux := tendsto_integral_dot hp hAL (hu.2.1.mono_measure hLμ) hΨLp hgradL
  simp_rw [hej, he] at hflux
  exact ⟨hI, L, ψ, hL, hLQ, hψ, hvalQ, hgradQ, hflux⟩

/-- `eq:L-eq2`: under (L), `∫_Q b(x,Dv_{i,j})·Dφ dx = ∫_Q φ̃ dm_{i,j}` for
every bounded `φ ∈ W^{1,p}(Q)` with compact support in `Q`, and for every bounded
`φ ∈ W^{1,p}_0(B)`, `B ⋐ Q`, extended by zero. -/
theorem eq_L_eq2 {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) (hp : 2 < p)
    (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ) (hI : 1 ≤ I)
    (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (hL : SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    ∀ (i : Fin I) (j : ℕ) (Dv : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolevLoc Q p (le_of_lt (one_lt_two.trans hp)) (vSeq i j) Dv →
      -- bounded `φ ∈ W^{1,p}(Q)` with compact support in `Q`
      (∀ (φ : (Fin n → ℝ) → ℝ) (Dφ : (Fin n → ℝ) → (Fin n → ℝ)),
        MemSobolev Q p (le_of_lt (one_lt_two.trans hp)) φ Dφ →
        MemLp φ ⊤ (volume.restrict (Q : Set (Fin n → ℝ))) →
        (∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ (Q : Set (Fin n → ℝ)) ∧
          ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), x ∉ K → φ x = 0) →
        ∀ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f →
          f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] φ →
          IntegrableOn (fun x => dot (b x (Dv x)) (Dφ x)) Q ∧
          Integrable (fun y : Q => f (y : Fin n → ℝ)) (mSeq i j).pos ∧
          Integrable (fun y : Q => f (y : Fin n → ℝ)) (mSeq i j).neg ∧
          ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (Dv x)) (Dφ x) =
            (∫ y, f (y : Fin n → ℝ) ∂(mSeq i j).pos) - ∫ y, f (y : Fin n → ℝ) ∂(mSeq i j).neg) ∧
      -- bounded `φ ∈ W^{1,p}_0(B)`, `B ⋐ Q`, extended by zero
      (∀ (x₀ : Fin n → ℝ) (R : ℝ), 0 < R → {y | len (y - x₀) ≤ R} ⊆ (Q : Set (Fin n → ℝ)) →
        ∀ (φ : (Fin n → ℝ) → ℝ) (Dφ : (Fin n → ℝ) → (Fin n → ℝ)),
          MemSobolev (euclidBall x₀ R) p (le_of_lt (one_lt_two.trans hp)) φ Dφ →
          (∃ w ∈ zeroTraceSubspace (euclidBall x₀ R) p,
            w.value =ᵐ[volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))] φ) →
          MemLp φ ⊤ (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) →
          ∀ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f →
            f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
              (euclidBall x₀ R : Set (Fin n → ℝ)).indicator φ →
            IntegrableOn (fun x => dot (b x (Dv x)) (Dφ x)) (euclidBall x₀ R) ∧
            Integrable (fun y : Q => f (y : Fin n → ℝ)) (mSeq i j).pos ∧
            Integrable (fun y : Q => f (y : Fin n → ℝ)) (mSeq i j).neg ∧
            ∫ x in (euclidBall x₀ R : Set (Fin n → ℝ)), dot (b x (Dv x)) (Dφ x) =
              (∫ y, f (y : Fin n → ℝ) ∂(mSeq i j).pos) -
                ∫ y, f (y : Fin n → ℝ) ∂(mSeq i j).neg) := by
  intro i j Dv hDv
  have hp' : 1 < p := one_lt_two.trans hp
  let _ : Fact (1 ≤ p) := ⟨hp'.le⟩
  obtain ⟨hb, G, hG, hL1, _, _⟩ := hL
  obtain ⟨henergy, hsmooth⟩ := hL1 i j
  obtain ⟨ν, Λ, hcar, _, _, hΛ, hstr⟩ := hb
  have hb' : Positive.StructureOn Q p ν Λ b := by
    refine ⟨hp', hcar, ?_⟩
    filter_upwards [hstr] with x hx z
    have hz : b x 0 = 0 := by
      apply norm_le_zero_iff.mp
      calc
        ‖b x 0‖ ≤ len (b x 0) := norm_le_len _
        _ ≤ Λ * len (0 : Fin n → ℝ) ^ (p - 1) := (hx 0 0 0).1
        _ = 0 := by rw [len_zero, Real.zero_rpow (by linarith only [hp']), mul_zero]
    refine ⟨?_, (hx z z 0).1⟩
    simpa only [hz, sub_zero] using (hx z z 0).2
  have hflux : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ Q →
      MemLp (fun x => b x (Dv x)) (ENNReal.ofReal (p / (p - 1))) (volume.restrict L) :=
    fun _ hLc hLQ => memLp_flux_on_compact hb' (zero_le_one.trans hΛ) hDv.2.1 hLc hLQ
  have hGae := weakGradient_ae_eq_of_memLpLoc (hG i j) hDv
  let m := mSeq i j
  let _ := m.pos_lf
  let _ := m.neg_lf
  -- The local clause of the energy-measure lemma is independent of its global domain.
  let Ω := euclidBall (0 : Fin n → ℝ) 1
  have hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)) :=
    Metric.isBounded_ball.subset (euclidBall_subset_ball _ _)
  have hΩc : IsConnected (Ω : Set (Fin n → ℝ)) :=
    ⟨⟨0, mem_euclidBall_self 0 zero_lt_one⟩, isPreconnected_ball 0 zero_lt_one⟩
  have hpair := (energylem_measure Ω hΩb hΩc unitBall_isLipschitzDomain p hp hpn).2 Q m
  have hlocal := (hpair (by
    intro x r hr hBQ
    let B := euclidBall x r
    have hcl : closure (B : Set (Fin n → ℝ)) ⊆ Q :=
      (closure_minimal (fun y hy => (mem_euclidBall_iff.mp hy).le)
        (isClosed_le (continuous_len_sub x) continuous_const)).trans hBQ
    let hle : B ≤ Q := subset_closure.trans hcl
    let incl : B → Q := Set.inclusion hle
    let _ := finiteMeasure_comap_ball hBQ hle m.pos
    let _ := finiteMeasure_comap_ball hBQ hle m.neg
    have hE : IsBallEnergyMeasure x r hr p
        ((m.pos.comap incl).toSignedMeasure - (m.neg.comap incl).toSignedMeasure) :=
      henergy x r hr hcl
    obtain ⟨c, hc⟩ := hE
    refine ⟨c, fun φ hφ hφc hφB => ?_⟩
    obtain ⟨w, hw, _, hbound⟩ := hc φ ⟨hφ, hφc, hφB⟩
    have hφQ : tsupport φ ⊆ Q := hφB.trans hle
    have hpos := integrable_smooth_on_opens m.pos hφ hφc hφQ
    have hneg := integrable_smooth_on_opens m.neg hφ hφc hφQ
    have hInt (μ : Measure B) [IsFiniteMeasure μ] :
        μ.toSignedMeasure.Integrable (fun y : B => φ y) := by
      change Integrable _ μ.toSignedMeasure.variation
      rw [Measure.variation_toSignedMeasure]
      obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hφc
      exact (integrable_const C).mono' (hφ.continuous.comp
          continuous_subtype_val).aestronglyMeasurable
        (Eventually.of_forall fun y => hC (y : Fin n → ℝ))
    change |∫ᵛ y : B, φ y ∂<•((m.pos.comap incl).toSignedMeasure -
      (m.neg.comap incl).toSignedMeasure)| ≤ c * ‖w‖ at hbound
    rw [VectorMeasure.integral_sub_vectorMeasure (hInt (m.pos.comap incl)) (hInt (m.neg.comap
        incl)),
      VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
      integral_comap_inclusion hle m.pos hφB, integral_comap_inclusion hle m.neg hφB] at hbound
    exact ⟨w, hw, hpos, hneg, hbound⟩)).2
  have hcompact (φ : (Fin n → ℝ) → ℝ) (Dφ : (Fin n → ℝ) → (Fin n → ℝ))
      (hφ : MemSobolev Q p Fact.out φ Dφ)
      (hφb : MemLp φ ⊤ (volume.restrict (Q : Set (Fin n → ℝ))))
      (hφK : ∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ Q ∧
        ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), x ∉ K → φ x = 0)
      (f : (Fin n → ℝ) → ℝ) (hf : IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f)
      (hfae : f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] φ) :
      IntegrableOn (fun x => dot (b x (Dv x)) (Dφ x)) Q ∧
      Integrable (fun y : Q => f (y : Fin n → ℝ)) m.pos ∧
      Integrable (fun y : Q => f (y : Fin n → ℝ)) m.neg ∧
      ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (Dv x)) (Dφ x) =
        (∫ y, f (y : Fin n → ℝ) ∂m.pos) - ∫ y, f (y : Fin n → ℝ) ∂m.neg := by
    obtain ⟨K, hK, hKQ, hφ0⟩ := hφK
    obtain ⟨hI, L, ψ, hL, hLQ, hψ, hval, hgrad, hFlim⟩ :=
      compact_flux_approx hp' hflux hφ hK hKQ hφ0
    obtain ⟨hpI, hnI, hmLim⟩ := hlocal φ Dφ hφ hφb ⟨K, hK, hKQ, hφ0⟩ f hf hfae
    have hmLim' := hmLim ψ (fun k => ⟨(hψ k).1, (hψ k).2.1⟩)
      ⟨L, hL, hLQ, fun k => (hψ k).2.2⟩ hval hgrad
    have he (k) : ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (Dv x))
          (fun d => fderiv ℝ (ψ k) x (Pi.single d 1)) =
        (∫ y : Q, ψ k y ∂m.pos) - ∫ y : Q, ψ k y ∂m.neg := by
      calc
        _ = ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (G i j x)) (WithLp.ofLp (smoothGradient (ψ k)
            x)) := by
          refine integral_congr_ae (hGae.mono fun x hx => ?_)
          change dot (b x (Dv x)) _ = dot (b x (G i j x)) _
          rw [hx, ofLp_smoothGradient]
        _ = _ := (hsmooth _ ⟨(hψ k).1, (hψ k).2.1, (hψ k).2.2.trans hLQ⟩).2
    simp_rw [he] at hFlim
    exact ⟨hI, hpI, hnI, tendsto_nhds_unique hFlim hmLim'⟩
  refine ⟨hcompact, ?_⟩
  intro x R _ hBQ φ Dφ hφ htrace hφb f hf hfae
  let B := euclidBall x R
  let K := {y : Fin n → ℝ | len (y - x) ≤ R}
  have hBK : (B : Set (Fin n → ℝ)) ⊆ K := fun _ hy => (mem_euclidBall_iff.mp hy).le
  have hφK : ∀ᵐ y ∂volume.restrict (Q : Set (Fin n → ℝ)), y ∉ K →
      (B : Set (Fin n → ℝ)).indicator φ y = 0 :=
    Eventually.of_forall fun y hy => Set.indicator_of_notMem (fun hyB => hy (hBK hyB)) _
  have hBmem : MeasurableSet (B : Set (Fin n → ℝ)) := B.isOpen.measurableSet
  have hφb' : MemLp ((B : Set (Fin n → ℝ)).indicator φ) ⊤ (volume.restrict (Q : Set (Fin n →
      ℝ))) := by
    apply (memLp_indicator_iff_restrict hBmem.nullMeasurableSet).mpr
    rwa [Measure.restrict_restrict_of_subset (hBK.trans hBQ)]
  obtain ⟨hi, hpos, hneg, hEq⟩ := hcompact _ _
    (memSobolev_indicator_of_zeroTrace hφ htrace) hφb'
    ⟨K, isCompact_euclidClosedBall x R, hBQ, hφK⟩ f hf hfae
  have hd : (fun y => dot (b y (Dv y)) ((B : Set (Fin n → ℝ)).indicator Dφ y)) =
      (B : Set (Fin n → ℝ)).indicator (fun y => dot (b y (Dv y)) (Dφ y)) := by
    funext y
    by_cases hy : y ∈ (B : Set (Fin n → ℝ))
    · simp only [Set.indicator_of_mem hy]
    · simp only [Set.indicator_of_notMem hy, dot_zero]
  rw [hd, setIntegral_indicator hBmem, Set.inter_eq_right.mpr (hBK.trans hBQ)] at hEq
  refine ⟨?_, hpos, hneg, hEq⟩
  rw [IntegrableOn, hd, integrable_indicator_iff hBmem, IntegrableOn,
    Measure.restrict_restrict_of_subset (hBK.trans hBQ)] at hi
  exact hi

end PLaplace.Paper

end
