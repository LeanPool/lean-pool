/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Capacity.Representative.Existence

/-!
# Capacity estimates for Sobolev representatives
-/

public section

namespace PLaplace

open Capacity

section

open MeasureTheory Filter Topology Set
variable {n : ℕ}

/-- Set averages are monotone. -/
theorem setAverage_mono_of_integrableOn {B : Set (Fin n → ℝ)} (hBm : MeasurableSet B) {u v :
    (Fin n → ℝ) → ℝ}
    (hu : IntegrableOn u B) (hv : IntegrableOn v B) (h : ∀ y ∈ B, u y ≤ v y) :
    ⨍ y in B, u y ≤ ⨍ y in B, v y := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on hu hv hBm h)
    (inv_nonneg.2 measureReal_nonneg)

/-- If the ball mean of `|u - c|` is below `|c| - t`, the ball mean of `|u|` is above `t`. -/
theorem lt_avg_abs_of_avg_abs_sub_lt {p : ℝ} (hp : 1 ≤ p) {u : (Fin n → ℝ) → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) volume) (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) {c t : ℝ}
    (h : ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |u y - c| < |c| - t) :
    t < ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |u y| := by
  have hB0 := volume_euclidBall_ne_zero x hr
  have hBt := volume_euclidBall_ne_top x r
  have hi := integrableOn_euclidBall hp hu x r
  have i₁ : IntegrableOn (fun y => |u y|) (euclidBall x r : Set (Fin n → ℝ)) := hi.abs
  have i₂ : IntegrableOn (fun y => |u y - c|) (euclidBall x r : Set (Fin n → ℝ)) :=
    (hi.sub (integrableOn_const (C := c) hBt)).abs
  have hle := setAverage_mono_of_integrableOn (u := fun _ => |c|) (v := fun y => |u y| + |u y - c|)
    (measurableSet_euclidBall x r) (integrableOn_const hBt) (i₁.add i₂) fun y _ => by
      have h' := abs_sub_abs_le_abs_sub c (u y)
      rw [abs_sub_comm c (u y)] at h'
      linarith
  have hadd : ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), (|u y| + |u y - c|) =
      (⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |u y|) +
        ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |u y - c| :=
    average_add i₁ i₂
  rw [setAverage_const hB0 hBt, hadd] at hle
  linarith

end

section

open MeasureTheory Filter Topology

/-- Capacitary Chebyshev bound for quasi continuous representatives, with the constant of
`capacity_maximal_superlevel_le`. -/
theorem capacity_superlevel_le_of_quasiContinuousRep {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)
      (f : (Fin n → ℝ) → ℝ), IsQuasiContinuousRep p w f → ∀ t : ℝ, 0 < t →
        capacity p {x | t < |f x|} ≤ ENNReal.ofReal (C * t ^ (-p) * ‖w‖ ^ p) := by
  obtain ⟨C, hC, hcap⟩ := capacity_maximal_superlevel_le hn hp
  refine ⟨C, hC, fun w f hf t ht => ?_⟩
  obtain ⟨g, -, hg, hgood⟩ := exists_preciseRep hn hp w
  have hfq : IsQuasiContinuousOn p
      ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) f := by
    simpa only [TopologicalSpace.Opens.coe_top] using hf.1
  have hgq : IsQuasiContinuousOn p
      ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) g := by
    simpa only [TopologicalSpace.Opens.coe_top] using hg.1
  have hfg : f =ᵐ[volume.restrict
      ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))] g := by
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    exact hf.2.trans hg.2.symm
  have hq : QuasiEverywhereOn p Set.univ (fun x => f x = g x) := by
    simpa only [TopologicalSpace.Opens.coe_top] using qe_eq_of_ae_eq hp ⊤ hfq hgq hfg
  have hmem : MemLp (⇑w.value) (ENNReal.ofReal p) volume := by
    have h := Lp.memLp w.value
    simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h
    exact h
  have hsub : {x | t < |f x|} ⊆
      ({x : Fin n → ℝ | ∃ r : ℝ, 0 < r ∧
          t < ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |w.value y|} ∪
        {x | x ∈ ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) ∧
          ¬ f x = g x}) ∪
      {x | x ∈ Set.univ ∧ ¬ Tendsto
        (fun r : ℝ => ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |w.value y - g x|)
        (𝓝[>] 0) (𝓝 0)} := by
    intro x hx
    by_cases h1 : f x = g x
    swap
    · exact Or.inl (Or.inr ⟨trivial, h1⟩)
    by_cases h2 : Tendsto
        (fun r : ℝ => ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |w.value y - g x|)
        (𝓝[>] 0) (𝓝 0)
    swap
    · exact Or.inr ⟨Set.mem_univ x, h2⟩
    refine Or.inl (Or.inl ?_)
    have hx' : t < |g x| := by
      rw [← h1]
      exact hx
    obtain ⟨r, hr1, hr2⟩ := ((h2.eventually (gt_mem_nhds (sub_pos.2 hx'))).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨r, hr2, lt_avg_abs_of_avg_abs_sub_lt hp.le hmem x hr2 hr1⟩
  exact ((wholeCap_mono hp hsub).trans ((capacity_union_polar_le hp _ hgood).trans
    (capacity_union_polar_le hp _ hq))).trans (hcap w t ht)

/-- Every `w ∈ W^{1,p}_0(Ω)` has a zero extension `wExt ∈ W^{1,p}(ℝⁿ)` with a quasi continuous
representative `f`, which is a quasi continuous version of `w` on `Ω`. -/
theorem exists_quasiContinuous_zeroTrace_extension {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (w : zeroTraceSubspace Ω p) :
    ∃ (wExt : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)
      (f : (Fin n → ℝ) → ℝ),
      wExt.value =ᵐ[volume] (Ω : Set (Fin n → ℝ)).indicator ⇑(w : SobolevSpace Ω p).value ∧
      IsQuasiContinuousRep p wExt f ∧ IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) f ∧
      f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (w : SobolevSpace Ω p).value := by
  obtain ⟨Z, hZ⟩ := exists_zeroExtension Ω p
  obtain ⟨f, -, hf, -⟩ := Capacity.exists_preciseRep hn hp (Z w)
  refine ⟨Z w, f, (hZ w).1, hf, fun ε hε => ?_, ?_⟩
  · obtain ⟨G, hG, hGc, hc⟩ := hf.1 ε hε
    exact ⟨G, hG, hGc, hc.mono (Set.sdiff_subset_sdiff_left (Set.subset_univ _))⟩
  · have h1 : f =ᵐ[volume] (Ω : Set (Fin n → ℝ)).indicator ⇑(w : SobolevSpace Ω p).value :=
      hf.2.trans (hZ w).1
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [hx, Set.indicator_of_mem hxΩ]

end

section

open MeasureTheory Filter Topology
open scoped ContDiff

/-- A quasi continuous version of an element of `W^{1,p}_0(Ω)`: the precise representative of its
zero extension. -/
theorem exists_quasiContinuous_zeroTrace_rep {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1
    < p)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (v : SobolevSpace Ω p)
    (hv : v ∈ zeroTraceSubspace Ω p) :
    ∃ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) f ∧
      f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value := by
  obtain ⟨_, f, _, _, hqc, hae⟩ := exists_quasiContinuous_zeroTrace_extension hn hp Ω ⟨v, hv⟩
  exact ⟨f, hqc, hae⟩

end

end PLaplace

end
