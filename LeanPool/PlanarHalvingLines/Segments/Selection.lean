/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Segments.Path
public import LeanPool.PlanarHalvingLines.Segments.Descendants
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Selecting subsequences and segments of flag paths -/

@[expose] public section

namespace Halving.Segments

open Finset Real Filter Topology

noncomputable section

namespace FlagTree

variable {Ω : Type*} [Fintype Ω] (T : FlagTree Ω)

open scoped Classical in
/--
The path of given by `τ ω J := fun i => T.J i ω maj := fun i => lam0 ≤ T.sb i ω good := fun i
=> good i ω`.
-/
def pathOf (τ : Ω → ℕ) (lam0 : ℝ) (good : ℕ → Ω → Prop) (ω : Ω) : PathData where
  n := τ ω
  J := fun i => T.J i ω
  maj := fun i => lam0 ≤ T.sb i ω
  good := fun i => good i ω

open scoped Classical in
theorem segments_main (τ : Ω → ℕ) (hτ : T.IsStop τ) (Θ : ℝ) (hΘ : 0 ≤ Θ)
    (hthr : ∀ ω i, i < τ ω → (2 : ℝ) ^ (-Θ) < T.cm i ω)
    (lam0 : ℝ) (hlam0 : 0 < lam0) (hlam01 : lam0 < 1)
    (good : ℕ → Ω → Prop) (hgood : ∀ i ω, good i ω → lam0 ≤ T.sb i ω)
    (K B Q : ℕ) (g ν Λ ε1 H G0 : ℝ) (hK : 0 < K) (hB : 1 ≤ B) (hg : 0 ≤ g) (hν : 0 < ν)
    (hΛ : 0 < Λ) (hQB : (Q : ℝ) ≤ 2 * logb 2 B) (hQν : (Q : ℝ) ≤ ν * K / 2) (hQΛ : (Q : ℝ) ≤ Λ)
    (hT : T.E (fun ω => ∑ i ∈ range (τ ω),
      if (T.pathOf τ lam0 good ω).HasNext i ∧ (Q : ℝ) < (T.pathOf τ lam0 good ω).Tn i ∧
        (T.pathOf τ lam0 good ω).Tn i ≤ Λ * K then T.J i ω else 0) ≤ ε1)
    (hH : T.E (fun ω => ∑ i ∈ range (τ ω), T.J i ω) ≤ H)
    (hG : G0 ≤ T.E (fun ω => ∑ i ∈ range (τ ω), if good i ω then 1 else 0)) :
    G0 - (K + 1) - (g * K + 1) * ((Θ / (-logb 2 (1 - lam0)) + 1) / K + 1) - H / Λ
        - 2 * (ε1 + 2 / (B : ℝ) ^ 2 * (Θ / (-logb 2 (1 - lam0)) + 1)) / ν ≤
      ∑ o ∈ range K, T.E (fun ω => ((T.pathOf τ lam0 good ω).nsel K B g ν Λ o : ℝ)) := by
  set M0 := Θ / (-logb 2 (1 - lam0)) + 1 with hM0
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  set X : Ω → ℝ := fun ω => ∑ i ∈ range (τ ω),
      if (T.pathOf τ lam0 good ω).HasNext i ∧ (Q : ℝ) < (T.pathOf τ lam0 good ω).Tn i ∧
        (T.pathOf τ lam0 good ω).Tn i ≤ Λ * K then T.J i ω else 0 with hXdef
  set Y : Ω → ℝ := fun ω => ∑ i ∈ range (τ ω), if lam0 ≤ T.sb i ω then T.Dlt B i ω else 0 with hYdef
  set W : Ω → ℝ := fun ω => ∑ i ∈ range (τ ω), T.J i ω with hWdef
  have hpt : ∀ ω, (∑ i ∈ range (τ ω), if good i ω then (1 : ℝ) else 0) ≤
      (∑ o ∈ range K, ((T.pathOf τ lam0 good ω).nsel K B g ν Λ o : ℝ)) +
        ((K + 1) + (g * K + 1) * (M0 / K + 1)) + (1 / Λ * W ω + 2 / ν * (X ω + Y ω)) := by
    intro ω
    have hc := (T.pathOf τ lam0 good ω).card_good_le (K := K) (B := B) (Q := Q) (g := g) (ν := ν)
      (Λ := Λ) (fun i => T.infoP_nonneg triv i ω) (fun i h => hgood i ω h) (fun i => T.Dlt B i ω)
      (fun i => T.Dlt_nonneg B i ω) (fun i j _ hij hj => T.sum_J_le_Dlt B ω hij hj)
      hK hB hg hν hΛ hQB hQν hQΛ
    rw [← PathData.sum_nsel _ hK] at hc
    have hn : ((T.pathOf τ lam0 good ω).nM : ℝ) ≤ M0 := by
      have h := T.count_balanced_le τ Θ hΘ hthr lam0 hlam0 hlam01 ω
      rw [sum_boole] at h
      exact h
    have h1 : (g * K + 1) * (((T.pathOf τ lam0 good ω).nM : ℝ) / K + 1) ≤
        (g * K + 1) * (M0 / K + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := div_le_div_of_nonneg_right hn hKR.le
      linarith
    have h2 : (∑ i ∈ range (τ ω), if good i ω then (1 : ℝ) else 0) =
        (((range (T.pathOf τ lam0 good ω).n).filter (T.pathOf τ lam0 good ω).good).card : ℝ) := by
      rw [sum_boole]; rfl
    have h3 : ∑ i ∈ range (T.pathOf τ lam0 good ω).n,
        ((if (T.pathOf τ lam0 good ω).HasNext i ∧ (Q : ℝ) < (T.pathOf τ lam0 good ω).Tn i ∧
            (T.pathOf τ lam0 good ω).Tn i ≤ Λ * K then (T.pathOf τ lam0 good ω).J i else 0) +
          (if (T.pathOf τ lam0 good ω).maj i then T.Dlt B i ω else 0)) = X ω + Y ω := by
      rw [sum_add_distrib]; rfl
    have h4 : ∑ i ∈ range (T.pathOf τ lam0 good ω).n, (T.pathOf τ lam0 good ω).J i = W ω := rfl
    rw [h3, h4] at hc
    rw [h2]
    have h5 : W ω / Λ = 1 / Λ * W ω := by ring
    have h6 : 2 * (X ω + Y ω) / ν = 2 / ν * (X ω + Y ω) := by ring
    rw [h5, h6] at hc
    linarith
  have hY : T.E Y ≤ 2 / (B : ℝ) ^ 2 * M0 := by
    refine (T.E_sum_Dlt_le τ hτ (fun i ω => lam0 ≤ T.sb i ω)
      (fun i ω ω' h => by rw [T.sb_congr h]) B hB).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc _ ≤ T.E (fun _ => M0) :=
          T.E_mono fun ω => T.count_balanced_le τ Θ hΘ hthr lam0 hlam0 hlam01 ω
      _ = M0 := T.E_const _
  have hE := hG.trans (T.E_mono hpt)
  rw [T.E_add, T.E_add, T.E_const, T.E_add, T.E_const_mul, T.E_const_mul, T.E_add, T.E_sum] at hE
  have h1 : 1 / Λ * T.E W ≤ H / Λ := by
    rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hH hΛ.le
  have h2 : 2 / ν * (T.E X + T.E Y) ≤ 2 * (ε1 + 2 / (B : ℝ) ^ 2 * M0) / ν := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hν.le
    linarith
  linarith

end FlagTree

open scoped Classical in
theorem exists_subseq_tail (a : ℕ → ℕ → ℝ) (C : ℝ) (ha0 : ∀ m t, 0 ≤ a m t)
    (hsum : ∀ m T, ∑ t ∈ range T, a m t ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ δ : ℝ, 0 < δ → ∃ Q : ℕ, ∀ K : ℕ,
      ∃ m0 : ℕ, ∀ m, m0 ≤ m → ∑ t ∈ Ioc Q K, a (φ m) t ≤ δ := by
  have haC : ∀ m t, a m t ≤ C := fun m t => by
    have h := hsum m (t + 1)
    rw [sum_range_succ] at h
    have : 0 ≤ ∑ s ∈ range t, a m s := sum_nonneg fun s _ => ha0 m s
    linarith
  let x : ℕ → (ℕ → Set.Icc (0 : ℝ) C) := fun m t => ⟨a m t, ha0 m t, haC m t⟩
  obtain ⟨c', -, φ, hφ, hlim⟩ := (isCompact_univ (X := ℕ → Set.Icc (0 : ℝ) C)).tendsto_subseq
    (x := x) (fun _ => Set.mem_univ _)
  have hlimt : ∀ t, Tendsto (fun m => a (φ m) t) atTop (𝓝 (c' t : ℝ)) := by
    intro t
    have h1 := (continuous_apply t).continuousAt.tendsto.comp hlim
    exact (continuous_subtypeVal.tendsto _).comp h1
  set c : ℕ → ℝ := fun t => (c' t : ℝ) with hc
  have hc0 : ∀ t, 0 ≤ c t := fun t => (c' t).property.1
  set S : ℕ → ℝ := fun T => ∑ t ∈ range T, c t with hS
  have hcsum : ∀ T, S T ≤ C := fun T =>
    le_of_tendsto' (tendsto_finsetSum _ fun t _ => hlimt t) fun m => hsum (φ m) T
  have hbdd : BddAbove (Set.range S) := ⟨C, by rintro _ ⟨T, rfl⟩; exact hcsum T⟩
  refine ⟨φ, hφ, fun δ hδ => ?_⟩
  obtain ⟨Q, hQ0⟩ : ∃ Q, (⨆ T, S T) - δ / 2 < S Q :=
    exists_lt_of_lt_ciSup (by linarith)
  have hQ : (⨆ T, S T) - δ / 2 < S (Q + 1) := by
    have : S Q ≤ S (Q + 1) := by
      change ∑ t ∈ range Q, c t ≤ ∑ t ∈ range (Q + 1), c t
      rw [sum_range_succ]; linarith [hc0 Q]
    linarith
  refine ⟨Q, fun K => ?_⟩
  by_cases hQK : Q ≤ K
  · have hsplit : ∀ f : ℕ → ℝ, ∑ t ∈ range (K + 1), f t =
        ∑ t ∈ range (Q + 1), f t + ∑ t ∈ Ioc Q K, f t := by
      intro f
      have hu : range (K + 1) = range (Q + 1) ∪ Ioc Q K := by
        ext t; simp only [mem_union, mem_range, mem_Ioc]; omega
      have hd : Disjoint (range (Q + 1)) (Ioc Q K) := disjoint_left.2 fun t h1 h2 => by
        rw [mem_range] at h1; rw [mem_Ioc] at h2; omega
      rw [hu, sum_union hd]
    have htail : ∑ t ∈ Ioc Q K, c t < δ / 2 := by
      have h1 := hsplit c
      have h2 : S (K + 1) ≤ ⨆ T, S T := le_ciSup hbdd (K + 1)
      have h3 : S (K + 1) = ∑ t ∈ range (K + 1), c t := rfl
      have h4 : S (Q + 1) = ∑ t ∈ range (Q + 1), c t := rfl
      linarith
    have hconv : Tendsto (fun m => ∑ t ∈ Ioc Q K, a (φ m) t) atTop (𝓝 (∑ t ∈ Ioc Q K, c t)) :=
      tendsto_finsetSum _ fun t _ => hlimt t
    obtain ⟨m0, hm0⟩ := eventually_atTop.1
      (hconv.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < δ / 2)))
    refine ⟨m0, fun m hm => ?_⟩
    have h := hm0 m hm
    rw [Real.dist_eq] at h
    have := abs_lt.1 h
    linarith
  · refine ⟨0, fun m _ => ?_⟩
    rw [Finset.Ioc_eq_empty_of_le (show K ≤ Q by omega), sum_empty]
    exact hδ.le

end

end Halving.Segments
