/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.EnergylemPieces.Variation
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn

import LeanPool.SolaUnique.Paper.Prelim.Qc.WholePrecise
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Energylem Pieces: Exhaustion -/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff

namespace PLaplace.Paper.energylem_pieces

local notation "W[" n "," p "]" => SobolevSpace (⊤ : Opens (Fin n → ℝ)) p

private theorem summable_of_dyadic {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (u : ℕ → ℝ) (hu₀ : ∀ i, 0 ≤ u i) (hu : ∀ i, u i ^ p ≤ M * (1 / 2 : ℝ) ^ i) :
    Summable u := by
  let r := (1 / 2 : ℝ) ^ p⁻¹
  have hr₀ : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr₁ : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr hp)
  refine Summable.of_nonneg_of_le hu₀
    (f := fun i => M ^ p⁻¹ * r ^ i) (fun i => ?_)
    ((summable_geometric_of_lt_one hr₀ hr₁).mul_left (M ^ p⁻¹))
  calc
    u i ≤ (M * (1 / 2 : ℝ) ^ i) ^ p⁻¹ :=
      (Real.le_rpow_inv_iff_of_pos (hu₀ i) (by positivity) hp).2 (hu i)
    _ = _ := by
      rw [Real.mul_rpow hM (by positivity)]
      exact congrArg (M ^ p⁻¹ * ·)
        (Real.rpow_pow_comm (by norm_num : 0 ≤ (1 / 2 : ℝ)) p⁻¹ i).symm

variable {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]

private theorem abs_rep {v : W[n, p]} (hv : v ∈ positiveCone n p)
    {f : (Fin n → ℝ) → ℝ} (hf : IsQuasiContinuousRep p v f) :
    IsQuasiContinuousRep p v (fun x => |f x|) := by
  constructor
  · intro ε hε
    obtain ⟨G, hG, hGc, hfc⟩ := hf.1 ε hε
    exact ⟨G, hG, hGc, by simpa only [Real.norm_eq_abs] using ContinuousOn.norm hfc⟩
  · filter_upwards [hf.2, hv] with x hx hx₀
    rw [hx, abs_of_nonneg hx₀]

private theorem add_rep (hp : 1 < p) {v w : W[n, p]}
    {f g : (Fin n → ℝ) → ℝ} (hf : IsQuasiContinuousRep p v f)
    (hg : IsQuasiContinuousRep p w g) :
    IsQuasiContinuousRep p (v + w) (fun x => f x + g x) := by
  constructor
  · intro ε hε
    obtain ⟨F, hF, hFc, hfc⟩ := hf.1 (ε / 2) (by positivity)
    obtain ⟨G, hG, hGc, hgc⟩ := hg.1 (ε / 2) (by positivity)
    refine ⟨F ∪ G, hF.union hG, ?_, ?_⟩
    · calc
        capacity p (F ∪ G) ≤ capacity p F + capacity p G := capacity_union_le hp F G
        _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hFc hGc
        _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    · exact (hfc.mono (sdiff_subset_sdiff_right subset_union_left)).add
        (hgc.mono (sdiff_subset_sdiff_right subset_union_right))
  · have h : (v + w).value =ᵐ[volume.restrict (⊤ : Opens (Fin n → ℝ))]
        fun x => v.value x + w.value x := by
      rw [sobolev_value_add]
      exact Lp.coeFn_add v.value w.value
    have h' : (v + w).value =ᵐ[volume] fun x => v.value x + w.value x := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using h
    filter_upwards [hf.2, hg.2, h'] with x hfx hgx hx
    rw [hx, hfx, hgx]

private theorem qe_tendsto_zero_of_summable (hp : 2 < p) (hpn : p < n)
    (v : ℕ → W[n, p]) (hv : ∀ i, v i ∈ positiveCone n p) (hvs : Summable fun i => ‖v i‖)
    (f : ℕ → (Fin n → ℝ) → ℝ) (hf : ∀ i, IsQuasiContinuousRep p (v i) (f i)) :
    QuasiEverywhereOn p univ (fun x => Tendsto (fun i => f i x) atTop (𝓝 0)) := by
  have hp₁ : 1 < p := by linarith
  have hn : 0 < n := Nat.cast_pos.mp (lt_trans (by linarith) hpn)
  let u (k : ℕ) := ∑ i ∈ Finset.range k, v i
  let S (k : ℕ) (x : Fin n → ℝ) := ∑ i ∈ Finset.range k, |f i x|
  have hS (k : ℕ) : IsQuasiContinuousRep p (u k) (S k) := by
    induction k with
    | zero =>
      have hz : ⇑(0 : W[n, p]).value =ᵐ[volume] fun _ => (0 : ℝ) := by
        have h : ⇑(0 : W[n, p]).value =ᵐ[volume.restrict (⊤ : Opens (Fin n → ℝ))]
            fun _ => (0 : ℝ) := by
          rw [sobolev_value_zero]
          exact Lp.coeFn_zero ℝ (ENNReal.ofReal p) _
        simpa only [Opens.coe_top, Measure.restrict_univ] using h
      simpa only [u, S, Finset.range_zero, Finset.sum_empty] using
        Capacity.PR5_rep_of_continuous continuous_const hz.symm
    | succ k ih =>
      simpa only [u, S, Finset.sum_range_succ] using add_rep hp₁ ih (abs_rep (hv k) (hf k))
  let w := ∑' i, v i
  have hu : Tendsto u atTop (𝓝 w) := hvs.of_norm.hasSum.tendsto_sum_nat
  obtain ⟨a, ha, _⟩ := (lem_qc.whole_precise hp hpn w).1
  obtain ⟨σ, hσ, hqe⟩ := Capacity.exists_subseq_qe_tendsto hn hp₁ hu ha hS
  unfold QuasiEverywhereOn at hqe ⊢
  refine isPolar_mono ?_ hqe
  intro x hx
  refine ⟨hx.1, ?_⟩
  intro hlim
  have hSmono : Monotone (fun k => S k x) := by
    apply monotone_nat_of_le_succ
    intro k
    simp only [S, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have ht := (tendsto_iff_tendsto_subseq_of_monotone hSmono hσ.tendsto_atTop).2 hlim
  have hs : Tendsto (fun i => S (i + 1) x) atTop (𝓝 (a x)) :=
    ht.comp (tendsto_add_atTop_nat 1)
  apply hx.2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [S, Finset.sum_range_succ, add_sub_cancel_left, sub_self, Real.norm_eq_abs]
    using hs.sub ht

/-- `energylem-pieces#exhaustion`: the dyadic minimizers converge
quasi everywhere to zero. Using Borel versions of their representatives, the intersections of
strict sublevels form an increasing sequence with polar and hence null complement, and with
the energy constants from `(eq:en-pieces-b)`. -/
theorem exhaustion (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ϖ : Measure (Fin n → ℝ)) [IsFiniteMeasure ϖ]
    (hϖ : ∀ E : Set (Fin n → ℝ), MeasurableSet E → IsPolar p E → ϖ E = 0)
    (v : ℕ → W[n, p]) :
    let s (i : ℕ) := (1 / 2 : ℝ) ^ i
    (∀ i, v i ∈ positiveCone n p ∧
      IsMinOn (penalizedEnergy hp hpn ϖ (s i)) (positiveCone n p) (v i) ∧
      ‖v i‖ ^ p ≤ p * s i * ϖ.real univ) →
    ∀ f : ℕ → (Fin n → ℝ) → ℝ, (∀ i, IsQuasiContinuousRep p (v i) (f i)) →
      ∃ (g : ℕ → (Fin n → ℝ) → ℝ) (N : Set (Fin n → ℝ)),
        MeasurableSet N ∧ IsPolar p N ∧
        (∀ i, Measurable (g i) ∧ ∀ x ∉ N, f i x = g i x) ∧
        QuasiEverywhereOn p univ (fun x => Tendsto (fun i => f i x) atTop (𝓝 0)) ∧
        let F (i : ℕ) := {x | g i x < 1}
        let E (m : ℕ) := ⋂ i ∈ Ici m, F i
        (∀ m, MeasurableSet (E m)) ∧ Monotone E ∧
        IsPolar p (⋃ m, E m)ᶜ ∧ ϖ (⋃ m, E m)ᶜ = 0 ∧
        ∀ (m : ℕ) (φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          ∀ w : W[n, p], w.value =ᵐ[volume] φ →
            IntegrableOn (fun x => |φ x|) (E m) ϖ ∧
              ∫ x in E m, |φ x| ∂ϖ ≤ (s m)⁻¹ * ‖v m‖ ^ (p - 1) * ‖w‖ := by
  classical
  intro s hv f hf
  have hs (i : ℕ) : 0 < s i := by dsimp [s]; positivity
  have hp₁ : 1 < p := by linarith
  have hp₀ : 0 < p := by linarith
  have hsum : Summable fun i => ‖v i‖ :=
    summable_of_dyadic hp₀ (M := p * ϖ.real univ)
      (mul_nonneg hp₀.le measureReal_nonneg) (fun i => ‖v i‖) (fun _ => norm_nonneg _) (fun i => by
        change ‖v i‖ ^ p ≤ (p * ϖ.real univ) * s i
        simpa only [mul_assoc, mul_comm, mul_left_comm] using (hv i).2.2)
  have hq := qe_tendsto_zero_of_summable hp hpn v (fun i => (hv i).1) hsum f hf
  have hB (i : ℕ) := borel_representative p hp hpn univ MeasurableSet.univ (f i) (hf i).1
  choose A hAm hAp g hgm hgeq hgae using hB
  let N := ⋃ i, A i
  have hNm : MeasurableSet N := MeasurableSet.iUnion hAm
  have hNp : IsPolar p N := isPolar_iUnion hp₁ hAp
  have hgin (i : ℕ) (x : Fin n → ℝ) (hx : x ∉ N) : f i x = g i x :=
    hgeq i x (mem_univ _) fun hxA => hx (mem_iUnion.2 ⟨i, hxA⟩)
  let F (i : ℕ) := {x | g i x < 1}
  let E (m : ℕ) := ⋂ i ∈ Ici m, F i
  have hFm (i : ℕ) : MeasurableSet (F i) := measurableSet_lt (hgm i) measurable_const
  have hEm (m : ℕ) : MeasurableSet (E m) :=
    MeasurableSet.biInter (to_countable (Ici m)) fun i _ => hFm i
  have hEmono : Monotone E := by
    intro k m hkm x hx
    exact mem_iInter₂.2 fun i hmi => mem_iInter₂.1 hx i (hkm.trans hmi)
  have hEp : IsPolar p (⋃ m, E m)ᶜ := by
    refine isPolar_mono (fun x hx => ?_) (isPolar_union hp₁ hNp hq)
    by_cases hxN : x ∈ N
    · exact Or.inl hxN
    · refine Or.inr ⟨mem_univ x, fun ht => hx ?_⟩
      obtain ⟨m, hm⟩ := eventually_atTop.1 (ht.eventually_lt_const zero_lt_one)
      exact mem_iUnion.2 ⟨m, mem_iInter₂.2 fun i hi => by
        change g i x < 1
        rw [← hgin i x hxN]
        exact hm i hi⟩
  refine ⟨g, N, hNm, hNp, fun i => ⟨hgm i, hgin i⟩, hq,
    hEm, hEmono, hEp, hϖ _ (MeasurableSet.iUnion hEm).compl hEp, ?_⟩
  intro m φ hφ hc w hw
  obtain ⟨hint, hest⟩ := (variation p hp hpn ϖ hϖ (s m) (hs m) (v m)
    (hv m).1 (hv m).2.1 (f m) (hf m)).2 φ hφ hc w hw
  have heq : {x | f m x < 1} =ᵐ[ϖ] F m := by
    have h := hgae m ϖ hϖ
    rw [Measure.restrict_univ] at h
    filter_upwards [h] with x hx
    simp [F, hx]
  rw [IntegrableOn, Measure.restrict_congr_set heq] at hint
  rw [Measure.restrict_congr_set heq] at hest
  have hsubset : E m ⊆ F m := fun _ hx => mem_iInter₂.1 hx m (mem_Ici.mpr le_rfl)
  exact ⟨IntegrableOn.mono_set hint hsubset, (setIntegral_mono_set hint
    (Eventually.of_forall fun x => abs_nonneg (φ x)) hsubset.eventuallyLE).trans hest⟩

end PLaplace.Paper.energylem_pieces

end
