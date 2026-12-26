/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Compact sets from bounds on interval moduli

The compact-containment construction in Billingsley, Theorem 7.3.
-/

@[expose] public section

namespace PathLaws

open Filter Set
open scoped Topology BoundedContinuousFunction

-- Subdivision propagates a bound at the left endpoint across the whole interval.
private theorem interval_bound_of_modulus (s t : ℝ) (h : s ≤ t) (M δ ε : ℝ)
    (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ f : C(Icc s t, ℝ),
      |f ⟨s, le_rfl, h⟩| ≤ M →
      (∀ u v : Icc s t, dist u v ≤ δ → dist (f u) (f v) ≤ ε) →
      ∀ u, |f u| ≤ B := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((t - s) / δ) 0)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hlength : t - s ≤ (N : ℝ) * δ :=
    ((div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_left _ _) hN)).le
  refine ⟨M + (N : ℝ) * ε, ?_⟩
  intro f hf hmod u
  let d : ℝ := ((u : ℝ) - s) / N
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr u.property.1) hNpos.le
  have hNd : (N : ℝ) * d = (u : ℝ) - s := by
    dsimp only [d]
    exact mul_div_cancel₀ _ (ne_of_gt hNpos)
  have hdδ : d ≤ δ := by
    apply (mul_le_mul_iff_right₀ hNpos).mp
    calc
      (N : ℝ) * d = (u : ℝ) - s := hNd
      _ ≤ t - s := sub_le_sub_right u.property.2 s
      _ ≤ (N : ℝ) * δ := hlength
  let p (i : ℕ) (hi : i ≤ N) : Icc s t :=
    ⟨s + (i : ℝ) * d, by
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hd)
      · have hi' : (i : ℝ) ≤ N := Nat.cast_le.mpr hi
        have := mul_le_mul_of_nonneg_right hi' hd
        linarith only [this, hNd, u.property.2]⟩
  have hp0 : p 0 (Nat.zero_le N) = ⟨s, le_rfl, h⟩ := by
    apply Subtype.ext
    simp only [p, Nat.cast_zero, zero_mul, add_zero]
  have hpN : p N le_rfl = u := by
    apply Subtype.ext
    change s + (N : ℝ) * d = (u : ℝ)
    rw [hNd, add_sub_cancel]
  have hstep (i : ℕ) (hi : i + 1 ≤ N) :
      dist (p (i + 1) hi) (p i (by omega)) ≤ δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(s + ((i + 1 : ℕ) : ℝ) * d) - (s + (i : ℝ) * d)| ≤ δ
    rw [show (s + ((i + 1 : ℕ) : ℝ) * d) - (s + (i : ℝ) * d) = d by
      push_cast
      ring, abs_of_nonneg hd]
    exact hdδ
  have hchain : dist (f (p 0 (Nat.zero_le N))) (f (p N le_rfl)) ≤
      ∑ _i ∈ Finset.range N, ε := by
    have hsum := dist_le_range_sum_of_dist_le
      (f := fun i => f (p (min i N) (min_le_right _ _))) (d := fun _ => ε) N
      (fun {i} hi => by
        rw [dist_comm]
        simpa only [min_eq_left (Nat.le_of_lt hi), min_eq_left (Nat.succ_le_of_lt hi)]
          using hmod _ _ (hstep i (Nat.succ_le_of_lt hi)))
    simpa only [Nat.zero_min, min_self] using hsum
  have hdist : dist (f u) (f ⟨s, le_rfl, h⟩) ≤ (N : ℝ) * ε := by
    rw [dist_comm]
    simpa only [hp0, hpN, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hchain
  have htri := dist_triangle (f u) (f ⟨s, le_rfl, h⟩) 0
  simpa only [Real.dist_eq, sub_zero, add_comm] using
    htri.trans (add_le_add hdist (show dist (f ⟨s, le_rfl, h⟩) 0 ≤ M by
      simpa only [Real.dist_eq, sub_zero] using hf))

/-- Billingsley, Theorem 7.3: an initial-value bound and a sequence of vanishing
modulus bounds define a compact family of continuous paths on a closed interval. -/
theorem isCompact_interval_modulus_set :
    ∀ (s t : ℝ) (h : s ≤ t) (M : ℝ) (δ ε : ℕ → ℝ),
      (∀ n, 0 < δ n) → Tendsto ε atTop (𝓝 0) →
      IsCompact {f : C(Icc s t, ℝ) |
        abs (f ⟨s, le_rfl, h⟩) ≤ M ∧ ∀ n,
          f ∉ {f : C(Icc s t, ℝ) |
            ∃ u v : Icc s t, dist u v ≤ δ n ∧ ε n < dist (f u) (f v)}} := by
  intro s t h M δ ε hδ hε
  let K : Set C(Icc s t, ℝ) := {f | |f ⟨s, le_rfl, h⟩| ≤ M ∧ ∀ n,
    f ∉ {f | ∃ u v : Icc s t, dist u v ≤ δ n ∧ ε n < dist (f u) (f v)}}
  have hmod (f : C(Icc s t, ℝ)) (hf : f ∈ K) (n : ℕ)
      (u v : Icc s t) (huv : dist u v ≤ δ n) : dist (f u) (f v) ≤ ε n :=
    le_of_not_gt (fun hgt => hf.2 n ⟨u, v, huv, hgt⟩)
  -- Each defining inequality is closed in the uniform topology.
  have hKclosed : IsClosed K := by
    have hKeq : K = {f : C(Icc s t, ℝ) | |f ⟨s, le_rfl, h⟩| ≤ M} ∩
        ⋂ (n : ℕ) (u : Icc s t) (v : Icc s t) (_ : dist u v ≤ δ n),
          {f : C(Icc s t, ℝ) | dist (f u) (f v) ≤ ε n} := by
      ext f
      simp only [K, mem_ofPred_eq, mem_inter_iff, mem_iInter, not_exists,
        not_and, not_lt]
    rw [hKeq]
    refine (isClosed_le (Continuous.abs (continuous_eval_const _)) continuous_const).inter ?_
    exact isClosed_iInter fun n => isClosed_iInter fun u => isClosed_iInter fun v =>
      isClosed_iInter fun _ =>
        isClosed_le ((continuous_eval_const u).dist (continuous_eval_const v)) continuous_const
  -- One fixed positive scale yields a uniform bound by subdivision.
  obtain ⟨B, hB⟩ := interval_bound_of_modulus s t h M (δ 0) (ε 0) (hδ 0)
  have hbound (f : C(Icc s t, ℝ)) (hf : f ∈ K) (u : Icc s t) : |f u| ≤ B :=
    hB f hf.1 (fun u v huv => hmod f hf 0 u v huv) u
  -- The vanishing bounds at all scales give uniform equicontinuity.
  have hequi : UniformEquicontinuous (fun f : K => (f.val : Icc s t → ℝ)) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro η hη
    obtain ⟨n, hn⟩ := (hε.eventually (gt_mem_nhds hη)).exists
    exact ⟨δ n, hδ n, fun u v huv f => (hmod f.val f.property n u v huv.le).trans_lt hn⟩
  -- Transfer to bounded continuous functions and apply Arzelà–Ascoli.
  let A : Set (Icc s t →ᵇ ℝ) := BoundedContinuousFunction.toContinuousMap ⁻¹' K
  have hto : Continuous (BoundedContinuousFunction.toContinuousMap :
      (Icc s t →ᵇ ℝ) → C(Icc s t, ℝ)) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Icc s t) ℝ).symm.continuous
  have hAclosed : IsClosed A := hKclosed.preimage hto
  have hAequi : Equicontinuous ((↑) : A → Icc s t → ℝ) :=
    hequi.equicontinuous.comp (fun f : A => (⟨f.val.toContinuousMap, f.property⟩ : K))
  have hAcompact : IsCompact A :=
    BoundedContinuousFunction.arzela_ascoli₂ (Icc (-B) B) isCompact_Icc A hAclosed
      (fun f u hf => abs_le.mp (hbound f.toContinuousMap hf u)) hAequi
  have himage : BoundedContinuousFunction.toContinuousMap '' A = K := by
    apply Subset.antisymm (image_preimage_subset _ _)
    intro f hf
    exact ⟨BoundedContinuousFunction.mkOfCompact f, hf, rfl⟩
  change IsCompact K
  rw [← himage]
  exact hAcompact.image hto

end PathLaws
