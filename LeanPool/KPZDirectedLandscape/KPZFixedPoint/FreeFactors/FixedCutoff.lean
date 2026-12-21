/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.CompactMesh
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.CompactContinuum
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Deform.CompactLimit
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.PackedWindows
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
The mesh and continuum entries converge uniformly on each bounded output strip.
An integrable square majorant gives one strip and one entry tolerance for a
prescribed (L^2) error on the entire threshold domain.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem packedFactors_deform_uniform (r : TASEP.Positive) {K τ : ℝ}
    (hK : 0 < K) (hτ : 0 < τ) :
    ∀ᶠ ε in positiveAtZero, ∀ (bar : Bool) (n : ℕ+) (y p : ℤ) (x H : ℝ),
      |airySpatialCoord ε y p| ≤ K → |airyHeightCoord ε r n y p| ≤ K →
      |(if bar then -1 else 1) * airySpatialCoord ε y p - x| ≤ K * Real.sqrt ε.val →
      |airyHeightCoord ε r n y p - H| ≤ K * Real.sqrt ε.val →
      |scaledDiscreteAiry bar ε r n y p - airyKernel r x H 0| ≤ τ := by
  let U := Metric.closedBall (0 : HitPoint) (2 * K)
  have hc : UniformContinuousOn (fun p : HitPoint => airyKernel r p.1 p.2.1 p.2.2) U :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous (packedFactors_airy_continuous
      r).continuousOn
  obtain ⟨σ, hσ, hu⟩ := Metric.uniformContinuousOn_iff.mp hc (τ / 2) (by positivity)
  have hsmall : Tendsto (fun ε : TASEP.Positive => K * Real.sqrt ε.val) positiveAtZero (𝓝 0) := by
    simpa only [mul_zero] using packedHit_sqrt_mesh_tendsto_zero.const_mul K
  filter_upwards [hsmall.eventually_lt_const hσ,
    packedHit_sqrt_mesh_tendsto_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    scaledDiscreteAiry_compact_limit r K (τ / 2) hK.le (by positivity)] with ε hε hδ hlim
  intro bar n y p x H hX hH hx hh
  let W := (if bar then -1 else 1) * airySpatialCoord ε y p
  let J := airyHeightCoord ε r n y p
  let q : HitPoint := (W, J, 0)
  let q' : HitPoint := (x, H, 0)
  have hW : |W| ≤ K := by cases bar <;> simpa only [W, Bool.false_eq_true, ite_false,
    ite_true, one_mul, neg_one_mul, abs_neg] using hX
  have hbox : K * Real.sqrt ε.val ≤ K := mul_le_of_le_one_right hK.le hδ
  have hmem {x y : ℝ} (hx : |x| ≤ 2 * K) (hy : |y| ≤ 2 * K) :
      (x, y, (0 : ℝ)) ∈ U := by
    change dist (x, y, (0 : ℝ)) (0 : HitPoint) ≤ 2 * K
    simpa only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_0_eq_abs, dist_self,
      max_le_iff] using ⟨hx, hy, show (0 : ℝ) ≤ 2 * K by positivity⟩
  have hq : q ∈ U := hmem (by linarith only [hW, hK]) (by linarith only [hH, hK])
  have hxt : |x - W| ≤ K * Real.sqrt ε.val := by rw [abs_sub_comm]; exact hx
  have hHt : |H - J| ≤ K * Real.sqrt ε.val := by rw [abs_sub_comm]; exact hh
  have hbound {a b : ℝ} (ha : |a - b| ≤ K * Real.sqrt ε.val) (hb : |b| ≤ K) :
      |a| ≤ 2 * K := by
    have hh' := (abs_sub_le a b 0).trans (by
      simpa only [sub_zero] using add_le_add (ha.trans hbox) hb)
    simpa only [sub_zero, two_mul] using hh'
  have hq' : q' ∈ U := hmem (hbound hxt hW) (hbound hHt hH)
  have hdist : dist q q' < σ := by
    simp only [q, q', Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, max_lt_iff]
    exact ⟨hx.trans_lt hε, hh.trans_lt hε, hσ⟩
  have hclose : |airyKernel r W J 0 - airyKernel r x H 0| ≤ τ / 2 := (hu q hq q' hq' hdist).le
  exact (abs_sub_le _ (airyKernel r W J 0) _).trans
    ((add_le_add (hlim bar n y p hX hH) hclose).trans_eq (by ring))

private theorem packedFactors_cutoff_error {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) {R L τ : ℝ}
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hτ : 0 < τ) :
    ∀ᶠ ε in positiveAtZero, ∀ p : HitPoint,
      |p.1| ≤ R → 0 ≤ p.2.1 → p.2.1 ≤ R → |p.2.2| ≤ R →
      ∀ u ∈ Fredholm.thresholdSet b, u.2 - b u.1 ≤ L →
        |packedFreeFactor h ε r ξ b p.1 u - continuumFreeFactor h r ξ p.1 u| ≤
          τ * (1 + u.2 ^ 2) ^ (m + 1) ∧
        |packedHittingFactor h ε r ξ b p u - continuumHittingFactor h r ξ p u| ≤
          τ * (1 + u.2 ^ 2) ^ (m + 1) := by
  obtain ⟨K, hK, hbox⟩ := packedFactors_phase_box h r ξ b R L hR hL
  filter_upwards [packedFactors_deform_uniform r hK hτ, packedFactors_labels_large h r ξ b R hR,
    packedHit_sqrt_mesh_tendsto_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1)]
    with ε he hn hδ p hz hS hSR hβ u hu huL
  let i := u.1
  let n₀ := packedLabel h ε r (ξ i) (b i)
  have hn₀ : 0 < n₀ := by
    unfold n₀ packedLabel
    have hi := (hn i).1
    omega
  let n : ℕ+ := ⟨n₀, hn₀⟩
  have hncast : (n.val : ℤ) = TASEP.observationLabel h ε r (ξ i) (b i) :=
    Int.toNat_of_nonneg (hn i).1.le
  let d := ⌊p.2.1 / ε.val⌋.toNat
  have hr : 0 < n₀ - d := packedFactors_remaining_pos ε hS hSR (hn i).2
  let n' : ℕ+ := ⟨n₀ - d, hr⟩
  have hrem : n'.val + d = n.val := by dsimp [n', n]; omega
  have hzero : ⌊(0 : ℝ) / ε.val⌋.toNat = 0 := by simp
  have hv : |u.2 - b i| ≤ L := by rwa [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hu))]
  have hf := hbox ε hδ i p.1 u.2 0 n n hncast hz hv le_rfl hR (by rw [hzero, add_zero])
  simp only [hzero, Nat.cast_zero, mul_zero, sub_zero, add_zero] at hf
  have hg := hbox ε hδ i p.2.2 u.2 p.2.1 n n' hncast hβ hv hS hSR hrem
  let a := ξ i + h.time 0
  let c := packedCell h ε (ξ i) (b i) u.2
  have hfree := he false n (packedStart h ε p.1) c a (p.1 - u.2)
    hf.2.2.1 hf.2.2.2 (by simpa only [Bool.false_eq_true, ite_false, one_mul] using hf.1) hf.2.1
  have hhit := he true n' (packedStart h ε p.2.2 - 2 * (d : ℤ)) c (-a - p.2.1) (p.2.2 - u.2)
    hg.2.2.1 hg.2.2.2 (by
      simp only [ite_true, neg_one_mul]
      rw [show ∀ x a s : ℝ, -x - (-a - s) = -(x - (a + s)) from fun _ _ _ => by ring, abs_neg]
      exact hg.1) hg.2.1
  rw [packedFactors_airy_sub_zero] at hfree hhit
  have hw := packedConjugatingWeight_pos ξ u
  have hw1 := packedConjugatingWeight_one_le ξ u
  have hwu := packedFactors_weight_le ξ u
  constructor
  · unfold packedFreeFactor continuumFreeFactor
    dsimp only
    rw [dite_eq_left (show 0 < packedLabel h ε r (ξ u.1) (b u.1) from hn₀),
      ← sub_div, abs_div, abs_of_pos hw]
    exact ((div_le_self (abs_nonneg _) hw1).trans hfree).trans
      (le_mul_of_one_le_right hτ.le (hw1.trans hwu))
  · unfold packedHittingFactor continuumHittingFactor
    dsimp only
    rw [dite_eq_left (show 0 < packedLabel h ε r (ξ u.1) (b u.1) - ⌊p.2.1 / ε.val⌋.toNat from hr),
      ← mul_sub, abs_mul, abs_of_pos hw, mul_comm (packedConjugatingWeight ξ u)]
    exact mul_le_mul hhit hwu hw.le hτ.le

private theorem packedFactors_cutoff_majorant {m : ℕ} (b : Fin m → ℝ)
    {C c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∃ (L τ : ℝ), 0 ≤ L ∧ 0 < τ ∧
      ∀ f : Fin m × ℝ → ℝ, Measurable f →
        (∀ u ∈ Fredholm.thresholdSet b, |f u| ≤ C * packedFactorsEnvelope b c u) →
        (∀ u ∈ Fredholm.thresholdSet b, u.2 - b u.1 ≤ L →
          |f u| ≤ τ * (1 + u.2 ^ 2) ^ (m + 1)) →
        factorL2 (fredholmMeasure b) f ≤ η := by
  let μ := fredholmMeasure b
  let D := fun u => C ^ 2 * packedFactorsEnvelope b c u ^ 2
  let P := fun u : Fin m × ℝ => (1 + u.2 ^ 2) ^ (m + 1)
  let a := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let G := fun (n : ℕ) (u : Fin m × ℝ) => if u.2 - b u.1 ≤ (n : ℝ) then min (D u) ((a n * P u) ^ 2)
    else D u
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hD : Integrable D μ := (packedFactors_square_envelope b hc).const_mul _
  have hp : Measurable P := by dsimp [P]; fun_prop
  have hstrip (n : ℕ) : MeasurableSet {u : Fin m × ℝ | u.2 - b u.1 ≤ (n : ℝ)} :=
    measurableSet_le (measurable_snd.sub (Measurable.of_discrete.comp measurable_fst))
      measurable_const
  have hDm : Measurable D := by
    apply measurable_from_prod_countable_right
    intro i
    unfold D packedFactorsEnvelope
    fun_prop
  have hm (n : ℕ) : AEStronglyMeasurable (G n) μ :=
    (((hDm.min ((hp.const_mul (a n)).pow_const 2)).piecewise (hstrip n) hDm)).aestronglyMeasurable
  have h0 (n : ℕ) (u : Fin m × ℝ) : 0 ≤ G n u := by
    dsimp only [G, D]
    split_ifs
    · exact le_min (by positivity) (sq_nonneg _)
    · positivity
  have hle (n : ℕ) (u : Fin m × ℝ) : ‖G n u‖ ≤ D u := by
    rw [Real.norm_of_nonneg (h0 n u)]
    dsimp only [G]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hlim (u : Fin m × ℝ) : Tendsto (fun n => G n u) atTop (𝓝 0) := by
    have hb : ∀ᶠ n : ℕ in atTop, u.2 - b u.1 ≤ (n : ℝ) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
    have hlim' := (tendsto_const_nhds (x := D u)).min ((ha.mul_const (P u)).pow 2)
    have hD0 : 0 ≤ D u := by dsimp [D]; positivity
    simp only [zero_mul, zero_pow (by decide : 2 ≠ (0 : ℕ)), min_eq_right hD0] at hlim'
    refine hlim'.congr' ?_
    filter_upwards [hb] with n hn
    simp only [G, ite_eq_left hn]
  have hI : Tendsto (fun n => ∫ u, G n u ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (f := fun _ => (0 : ℝ)) D hm hD (fun n => ae_of_all _ (hle n)) (ae_of_all _ hlim)
  obtain ⟨n, hn⟩ := (hI.eventually_le_const (sq_pos_of_pos hη)).exists
  refine ⟨n, a n, Nat.cast_nonneg _, by dsimp [a]; positivity, ?_⟩
  intro f hf htail hcut
  have hG := hD.mono' (hm n) (ae_of_all _ (hle n))
  have hfG : ∀ᵐ u ∂μ, f u ^ 2 ≤ G n u := by
    filter_upwards [packedFactors_ae_threshold b] with u hu
    have ht : f u ^ 2 ≤ D u := by
      simpa only [sq_abs, mul_pow, D] using
        pow_le_pow_left₀ (abs_nonneg _) (htail u hu) 2
    dsimp only [G]
    split_ifs with hs
    · apply le_min ht
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcut u hu hs) 2
    · exact ht
  have hfi := hG.mono' (hf.pow_const 2).aestronglyMeasurable
    (hfG.mono fun u hu => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  unfold factorL2
  exact (Real.sqrt_le_sqrt ((integral_mono_ae hfi hG hfG).trans hn)).trans_eq (Real.sqrt_sq hη.le)

theorem packedAiryFactors_compact_L2 {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (R η : ℝ) (hR : 0 ≤ R) (hη : 0 < η) :
    let μ := fredholmMeasure b
    ∀ᶠ ε in positiveAtZero, ∀ p : HitPoint,
      |p.1| ≤ R → 0 ≤ p.2.1 → p.2.1 ≤ R → |p.2.2| ≤ R →
      MemLp (packedFreeFactor h ε r ξ b p.1) 2 μ ∧
      MemLp (packedHittingFactor h ε r ξ b p) 2 μ ∧
      MemLp (continuumFreeFactor h r ξ p.1) 2 μ ∧
      MemLp (continuumHittingFactor h r ξ p) 2 μ ∧
      factorL2 μ (packedFreeFactor h ε r ξ b p.1 - continuumFreeFactor h r ξ p.1) +
          factorL2 μ (packedHittingFactor h ε r ξ b p - continuumHittingFactor h r ξ p) ≤ η := by
  obtain ⟨A, c, hA, hc, hmesh⟩ := packedFactors_mesh_envelope h r ξ b R hR
  obtain ⟨B, hB, hcont⟩ := packedFactors_continuum_bounds h r ξ b R c hR hc
  obtain ⟨L, τ, hL, hτ, hnorm⟩ := packedFactors_cutoff_majorant b (C := A + B) hc
    (show 0 < η / 2 by positivity)
  filter_upwards [hmesh, packedFactors_cutoff_error h r ξ b hR hL hτ] with ε hm herr p hz hS hSR hβ
  have hF := packedFreeFactor_measurable h ε r ξ b p.1
  have hG := packedHittingFactor_measurable h ε r ξ b p
  have hf := continuumFreeFactor_measurable h r ξ p.1
  have hg := continuumHittingFactor_measurable h r ξ p
  have hm' := hm p hz hS hSR hβ
  have hcont' := hcont p hz (by rwa [abs_of_nonneg hS]) hβ
  refine ⟨(packedFactors_norm_of_bound b hc hA hF (fun u hu => (hm' u hu).1)).1,
    (packedFactors_norm_of_bound b hc hA hG (fun u hu => (hm' u hu).2)).1,
    (packedFactors_norm_of_bound b hc hB hf (fun u hu => (hcont' u hu).1)).1,
    (packedFactors_norm_of_bound b hc hB hg (fun u hu => (hcont' u hu).2)).1, ?_⟩
  have hdiff {f g : Fin m × ℝ → ℝ} {u : Fin m × ℝ}
      (hfm : |f u| ≤ A * packedFactorsEnvelope b c u)
      (hgm : |g u| ≤ B * packedFactorsEnvelope b c u) :
      |(f - g) u| ≤ (A + B) * packedFactorsEnvelope b c u := by
    rw [Pi.sub_apply, add_mul]
    exact (abs_sub_le (f u) 0 (g u)).trans
      (by simpa only [sub_zero, zero_sub, abs_neg] using add_le_add hfm hgm)
  have hfL := hnorm _ (hF.sub hf) (fun u hu => hdiff (hm' u hu).1 (hcont' u hu).1)
    (fun u hu hcut => (herr p hz hS hSR hβ u hu hcut).1)
  have hgL := hnorm _ (hG.sub hg) (fun u hu => hdiff (hm' u hu).2 (hcont' u hu).2)
    (fun u hu hcut => (herr p hz hS hSR hβ u hu hcut).2)
  linarith only [hfL, hgL]

end KPZDirectedLandscape.KPZFixedPoint
