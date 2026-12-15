/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Deterministic site bounds and the integral estimate for the meeting mark (pl:4348–4350). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem late_siteCell_index {d : ℕ} {a b z : ℤ}
    (ha : z ∈ siteCell d a) (hb : z ∈ siteCell d b) : a = b := by
  simp only [siteCell, Finset.mem_Ico, add_mul, one_mul] at ha hb
  have hd : (0 : ℤ) ≤ d := Int.natCast_nonneg d
  rcases lt_trichotomy a b with h | h | h
  · have hm := mul_le_mul_of_nonneg_right (show a + 1 ≤ b by omega) hd
    rw [add_mul, one_mul] at hm
    omega
  · exact h
  · have hm := mul_le_mul_of_nonneg_right (show b + 1 ≤ a by omega) hd
    rw [add_mul, one_mul] at hm
    omega

theorem late_siteY_zero_or_one (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (ω : RSample) (o : Site) :
    siteY μ t L d pr ω o = 0 ∨ siteY μ t L d pr ω o = 1 := by
  unfold siteY
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem late_siteLambda_nonneg (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem)
    (bL : ℝ) (hbL : 0 ≤ bL) (ω : RSample) (o : Site) :
    0 ≤ siteLambda μ t L d n pr bL ω o := by
  have hX : 0 ≤ siteXabs μ t L d n pr bL ω o := by
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) ?_)
    exact fun _ _ => abs_nonneg _
  rcases late_siteY_zero_or_one μ t L d pr ω o with h | h <;>
    rw [siteLambda, h] <;> positivity

theorem late_siteY_unique (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (ω : RSample) (huniq : ∀ J : Cls, ∃! W : FullWalk L pr.m, IsLexOptimal μ t L pr J ω W)
    {o o' : Site} (ho : siteY μ t L d pr ω o ≠ 0) (ho' : siteY μ t L d pr ω o' ≠ 0) :
    o = o' := by
  obtain ⟨A, _, hA⟩ := huniq .A
  obtain ⟨B, _, hB⟩ := huniq .B
  unfold siteY at ho ho'
  split at ho
  · rename_i h
    obtain ⟨WA, WB, hWA, hWB, hcuts, hnext, hmem⟩ := h
    split at ho'
    · rename_i h'
      obtain ⟨WA', WB', hWA', hWB', hcuts', hnext', hmem'⟩ := h'
      rw [hA WA hWA, hB WB hWB] at hcuts hnext
      rw [hA WA' hWA', hB WB' hWB'] at hcuts' hnext'
      have hi : o.1 = o'.1 := by
        rcases lt_trichotomy o.1 o'.1 with hlt | heq | hgt
        · exact (hcuts' (o.1 + 1) (Nat.succ_le_of_lt hlt) hnext).elim
        · exact heq
        · exact (hcuts (o'.1 + 1) (Nat.succ_le_of_lt hgt) hnext').elim
      rw [hA WA hWA, hi] at hmem
      rw [hA WA' hWA'] at hmem'
      exact Prod.ext hi (late_siteCell_index hmem hmem')
    · contradiction
  · contradiction

theorem late_sum_siteY_zero_or_one (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (ω : RSample) (huniq : ∀ J : Cls, ∃! W : FullWalk L pr.m, IsLexOptimal μ t L pr J ω W)
    (S : Finset Site) :
    (∑ o ∈ S, siteY μ t L d pr ω o) = 0 ∨ (∑ o ∈ S, siteY μ t L d pr ω o) = 1 := by
  classical
  by_cases h : ∃ o ∈ S, siteY μ t L d pr ω o ≠ 0
  · obtain ⟨o, ho, hn⟩ := h
    right
    rw [Finset.sum_eq_single_of_mem o ho]
    · exact (late_siteY_zero_or_one μ t L d pr ω o).resolve_left hn
    · intro o' _ hne
      by_contra hn'
      exact hne (late_siteY_unique μ t L d pr ω huniq hn' hn)
  · left
    exact Finset.sum_eq_zero fun o ho => not_not.mp fun hn => h ⟨o, ho, hn⟩

/-- The first positive meeting cut places exactly one mark in the retained site set,
provided the early sites carry no mass and the optimizer stays within the height bound. -/
theorem late_sum_siteY_eq_one (μ : PtNorm 1) (t h₀ : ℝ) (L d n : ℕ) (pr : LayerProblem)
    (bL : ℝ) (hbL : 0 ≤ bL) (ω : RSample) (hd : 0 < d)
    (huniq : ∀ J : Cls, ∃! W : FullWalk L pr.m, IsLexOptimal μ t L pr J ω W)
    (A B : FullWalk L pr.m) (hA : IsLexOptimal μ t L pr .A ω A)
    (hB : IsLexOptimal μ t L pr .B ω B)
    (hstart : walkCutHeight L 0 A.walk ≠ walkCutHeight L 0 B.walk)
    (c : ℕ) (hcm : c ≤ pr.m)
    (hct : (c : ℝ) * L ≤ (pr.m : ℝ) * L / 2)
    (hc : walkCutHeight L (c : ℤ) A.walk = walkCutHeight L (c : ℤ) B.walk)
    (hheight : ∀ i : ℕ, i < c →
      |(walkCutHeight L (i : ℤ) A.walk : ℝ)| + d ≤ (n : ℝ) ^ 3 / 2)
    (hearly : ∀ o : Site, o.1 < pr.m → |(o.2 * d : ℝ)| ≤ (n : ℝ) ^ 3 / 2 →
      (o.1 : ℝ) * L < (n : ℝ) ^ (1 - h₀ / 16) → siteLambda μ t L d n pr bL ω o = 0)
    (hL : 0 < L) :
    ∑ o ∈ siteSet h₀ n L d pr.m, siteY μ t L d pr ω o = 1 := by
  classical
  let meets (j : ℕ) : Prop := walkCutHeight L (j : ℤ) A.walk = walkCutHeight L (j : ℤ) B.walk
  have hex : ∃ j, meets j := ⟨c, hc⟩
  let f := Nat.find hex
  have hf : meets f := Nat.find_spec hex
  have hfc : f ≤ c := Nat.find_min' hex hc
  have hfp : 0 < f := by
    by_contra! h
    exact hstart (by simpa only [meets, show f = 0 by omega, Nat.cast_zero] using hf)
  let i := f - 1
  have hif : i + 1 = f := by dsimp [i]; omega
  have hic : i < c := by omega
  let y := walkCutHeight L (i : ℤ) A.walk
  let j := y / (d : ℤ)
  let o : Site := (i, j)
  have hdZ : 0 < (d : ℤ) := by exact_mod_cast hd
  have hcell := (Int.ediv_eq_iff_of_pos hdZ).mp (rfl : y / (d : ℤ) = j)
  have hmem : y ∈ siteCell d j := by
    rw [siteCell, Finset.mem_Ico]
    simpa only [add_mul, one_mul] using hcell
  have hifZ : (i : ℤ) + 1 = (f : ℤ) := by exact_mod_cast hif
  have hY : siteY μ t L d pr ω o = 1 := by
    rw [siteY]
    exact ite_eq_left ⟨A, B, hA, hB, fun c' hc' => Nat.find_min hex (show c' < f by
      change c' ≤ i at hc'
      omega), by simpa only [o, hifZ] using (show walkCutHeight L (f : ℤ) A.walk = walkCutHeight L
      (f : ℤ) B.walk from hf), hmem⟩
  have hy : |(y : ℝ)| + d ≤ (n : ℝ) ^ 3 / 2 := hheight i hic
  have hleft : (j : ℝ) * d ≤ (y : ℝ) := by exact_mod_cast hcell.1
  have hright : (y : ℝ) < (j : ℝ) * d + d := by exact_mod_cast hcell.2
  have hgrid : |(j : ℝ) * d| ≤ (n : ℝ) ^ 3 / 2 := by
    have hu := le_abs_self (y : ℝ)
    have hl := neg_abs_le (y : ℝ)
    have hd' : 0 ≤ (d : ℝ) := by positivity
    rw [abs_le]
    constructor <;> linarith only [hy, hleft, hright, hu, hl, hd']
  have him : i < pr.m := hic.trans_le hcm
  have htime : (i : ℝ) * L < (pr.m : ℝ) * L / 2 :=
    (mul_lt_mul_of_pos_right (by exact_mod_cast hic) (by exact_mod_cast hL)).trans_le hct
  have hlo : (n : ℝ) ^ (1 - h₀ / 16) ≤ (i : ℝ) * L := by
    by_contra! h
    have hz := hearly o him hgrid h
    rw [siteLambda, hY] at hz
    have hX : 0 ≤ siteXabs μ t L d n pr bL ω o :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
      abs_nonneg _)
    linarith only [hX, hz]
  have hnd : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hjbound : |(j : ℝ)| ≤ (n : ℝ) ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ))] at hgrid
    have hb := mul_le_mul_of_nonneg_left hnd (abs_nonneg (j : ℝ))
    have hn' : 0 ≤ (n : ℝ) ^ 3 := by positivity
    linarith only [hgrid, hb, hn']
  have hJ : j ∈ Finset.Icc (-((n : ℤ) ^ 3)) ((n : ℤ) ^ 3) := by
    rw [Finset.mem_Icc]
    obtain ⟨h₁, h₂⟩ := abs_le.mp hjbound
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  have ho : o ∈ siteSet h₀ n L d pr.m := by
    simp only [siteSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨him, hJ⟩, hlo, htime, hgrid⟩
  rw [Finset.sum_eq_single_of_mem o ho]
  · exact hY
  · intro o' _ hne
    by_contra h'
    exact hne (late_siteY_unique μ t L d pr ω huniq h' (hY ▸ one_ne_zero))

/-- An almost surely unique mark approximates the unmarked integral by the probability
of the complement of any measurable event on which the mark is present. -/
theorem late_integral_sub_siteY_sum_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (S : Finset Site)
    (g : RSample → ℝ) (hgm : Measurable g) (hg : ∀ ω, |g ω| ≤ 1)
    (hm : ∀ o ∈ S, Measurable fun ω => siteY μ t L d pr ω o)
    (hu : ∀ᵐ ω ∂sampleLaw F, ∀ J : Cls, ∃! W : FullWalk L pr.m, IsLexOptimal μ t L pr J ω W)
    {G : Set RSample} (hG : MeasurableSet G)
    (heq : ∀ ω ∈ G, ∑ o ∈ S, siteY μ t L d pr ω o = 1) :
    |(∫ ω, g ω ∂sampleLaw F) -
        ∑ o ∈ S, ∫ ω, siteY μ t L d pr ω o * g ω ∂sampleLaw F| ≤ (sampleLaw F).real Gᶜ := by
  let : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  let f (ω : RSample) := g ω - ∑ o ∈ S, siteY μ t L d pr ω o * g ω
  have hig : Integrable g (sampleLaw F) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hg ω
  have hi (o : Site) (ho : o ∈ S) :
      Integrable (fun ω => siteY μ t L d pr ω o * g ω) (sampleLaw F) := by
    refine Integrable.of_bound ((hm o ho).mul hgm).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun ω => by
      rcases late_siteY_zero_or_one μ t L d pr ω o with h | h
      · simp only [h, zero_mul, norm_zero, zero_le_one]
      · simpa only [h, one_mul, Real.norm_eq_abs] using hg ω
  have hsum : (∫ ω, ∑ o ∈ S, siteY μ t L d pr ω o * g ω ∂sampleLaw F) =
      ∑ o ∈ S, ∫ ω, siteY μ t L d pr ω o * g ω ∂sampleLaw F :=
    integral_finsetSum S hi
  rw [← hsum, ← integral_sub hig (integrable_finsetSum S hi)]
  change |∫ ω, f ω ∂sampleLaw F| ≤ _
  have hfi : Integrable f (sampleLaw F) := hig.sub (integrable_finsetSum S hi)
  have hzero : ∀ ω ∈ G, f ω = 0 := by
    intro ω hω
    simp only [f, ← Finset.sum_mul, heq ω hω, one_mul, sub_self]
  have hb : ∀ᵐ ω ∂sampleLaw F, ‖f ω‖ ≤ Gᶜ.indicator (fun _ => (1 : ℝ)) ω := by
    filter_upwards [hu] with ω hω
    by_cases h : ω ∈ G
    · simp [hzero ω h, Set.indicator_nonneg]
    · rw [Set.indicator_of_mem (show ω ∈ Gᶜ from h)]
      rcases late_sum_siteY_zero_or_one μ t L d pr ω hω S with hh | hh
      · simpa only [f, ← Finset.sum_mul, hh, zero_mul, sub_zero, Real.norm_eq_abs] using hg ω
      · simp only [f, ← Finset.sum_mul, hh, one_mul, sub_self, norm_zero, zero_le_one]
  calc
    |∫ ω, f ω ∂sampleLaw F| ≤ ∫ ω, ‖f ω‖ ∂sampleLaw F := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ ω, Gᶜ.indicator (fun _ => (1 : ℝ)) ω ∂sampleLaw F := by
      exact integral_mono_ae hfi.norm ((integrable_const 1).indicator hG.compl) hb
    _ = _ := by rw [integral_indicator hG.compl, setIntegral_const, smul_eq_mul, mul_one]

end FPPCurvature
