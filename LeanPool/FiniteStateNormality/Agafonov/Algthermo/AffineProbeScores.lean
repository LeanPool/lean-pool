/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

-- Agafonov/Algthermo/AffineProbeScores.lean
-- Agafonov/Algthermo/AffineProbeScores.lean
module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.AffineProbeWagers
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.PairProfileObservations
public import LeanPool.FiniteStateNormality.Agafonov.MultiheadGamblerReindex

/-!
# Empirical scores of conditional probe wagers

A finite empirical law determines the mean of any fixed score table.
A positive limiting score yields a cofinal positive lower bound on
the completed-cycle log capital. Reindexing the finite controls and
adding ignored heads preserve normalized capital exactly.
-/

@[expose] public section



namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators

noncomputable section

/-- The mean score of a finite sample equals the scalar product of
its empirical frequencies with the score table. -/
theorem affineEmpiricalScore_eq {D : Type*} [Fintype D]
    (y : ℕ → D) (score : D → ℝ) (N : ℕ) :
    (∑ t ∈ Finset.range N, score (y t)) / (N : ℝ) =
      ∑ a : D, frequency (fun t => y t = a) N * score a := by
  classical
  have hpoint (t : ℕ) :
      score (y t) = ∑ a : D, if y t = a then score a else 0 := by
    symm
    rw [Finset.sum_eq_single (y t)]
    · rw [ite_eq_left rfl]
    · intro a _ ha
      exact ite_eq_right (Ne.symm ha)
    · intro h
      exact (h (Finset.mem_univ _)).elim
  calc
    _ = (∑ t ∈ Finset.range N,
          ∑ a : D, if y t = a then score a else 0) / (N : ℝ) := by
        congr 1
        apply Finset.sum_congr rfl
        intro t _
        exact hpoint t
    _ = (∑ a : D, ∑ t ∈ Finset.range N,
          if y t = a then score a else 0) / (N : ℝ) := by
        rw [Finset.sum_comm]
    _ = ∑ a : D, (∑ t ∈ Finset.range N,
          if y t = a then score a else 0) / (N : ℝ) := by
        rw [Finset.sum_div]
    _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        have hs :
            (∑ t ∈ Finset.range N, if y t = a then score a else 0) =
              (∑ t ∈ Finset.range N, if y t = a then (1 : ℝ) else 0) * score a := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro t _
          by_cases h : y t = a
          · simp only [ite_eq_left h, one_mul]
          · simp only [ite_eq_right h, zero_mul]
        rw [hs, event_frequency_eq_sum]
        ring

/-- Coordinatewise empirical convergence gives convergence of the
mean of every real score table on the same finite alphabet. -/
theorem affineEmpiricalScore_tendsto {D : Type*} [Fintype D]
    (y : ℕ → D) (score p : D → ℝ) (f : ℕ → ℕ)
    (hp : ∀ a, Tendsto (fun n => frequency (fun t => y t = a) (f n))
      atTop (𝓝 (p a))) :
    Tendsto (fun n => (∑ t ∈ Finset.range (f n), score (y t)) / (f n : ℝ))
      atTop (𝓝 (∑ a, p a * score a)) := by
  have h := tendsto_finsetSum (Finset.univ : Finset D)
    (fun a _ => (hp a).mul (tendsto_const_nhds (x := score a)))
  refine h.congr ?_
  intro n
  exact (affineEmpiricalScore_eq y score (f n)).symm

/-- A strictly positive limiting empirical score gives a positive
linear score bound on cofinally many sample sizes. -/
theorem affineEmpiricalScore_cofinal {D : Type*} [Fintype D]
    (y : ℕ → D) (score p : D → ℝ) (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop)
    (hp : ∀ a, Tendsto (fun n => frequency (fun t => y t = a) (f n))
      atTop (𝓝 (p a)))
    (hpos : 0 < ∑ a, p a * score a) :
    ∃ g : ℝ, 0 < g ∧ ∀ M : ℕ, ∃ v ≥ M,
      g * (v : ℝ) ≤ ∑ t ∈ Finset.range v, score (y t) := by
  let g : ℝ := (∑ a, p a * score a) / 2
  have hg : 0 < g := div_pos hpos (by norm_num)
  have hlt : g < ∑ a, p a * score a := by
    dsimp only [g]
    exact (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by
      rw [mul_two]
      exact lt_add_of_pos_right _ hpos)
  have ht := affineEmpiricalScore_tendsto y score p f hp
  have htail : ∀ᶠ n in atTop,
      g < (∑ t ∈ Finset.range (f n), score (y t)) / (f n : ℝ) :=
    ht.eventually (Ioi_mem_nhds hlt)
  refine ⟨g, hg, ?_⟩
  intro M
  have hsize : ∀ᶠ n in atTop, max M 1 ≤ f n :=
    hf.eventually (eventually_ge_atTop (max M 1))
  obtain ⟨n, hn, hscore⟩ := (hsize.and htail).exists
  have hnpos : 0 < f n := by omega
  have hnr : (0 : ℝ) < f n := Nat.cast_pos.mpr hnpos
  refine ⟨f n, (le_max_left M 1).trans hn, ?_⟩
  exact ((lt_div_iff₀ hnr).mp hscore).le

/-- Reindexing both finite controls preserves the actual stream
capital, not just the finite-word gales. -/
theorem affineGain_finControls {b k : ℕ} {T R : Type*} [Fintype T] [Fintype R]
    (G : MultiheadGambler (Fin b) T R k) (x : ℕ → Fin b) :
    ∃ t q : ℕ, ∃ H : MultiheadGambler (Fin b) (Fin t) (Fin q) k,
      ∀ n, H.normalizedCapital x n = G.normalizedCapital x n := by
  classical
  let eT := Fintype.equivFin T
  let eR := Fintype.equivFin R
  let H := G.reindexControls eT eR
  refine ⟨Fintype.card T, Fintype.card R, H, ?_⟩
  intro n
  rw [← H.finiteNormalizedCapital_prefix x n,
    ← G.finiteNormalizedCapital_prefix x n]
  exact G.reindexControls_finiteNormalizedCapital eT eR (prefixList x n)

/-- Ignored stationary heads can be added without changing any
normalized capital value. -/
theorem affineGain_padHeads {b t q k l : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (hkl : k ≤ l) (x : ℕ → Fin b) :
    ∃ H : MultiheadGambler (Fin b) (Fin t) (Fin q) l,
      ∀ n, H.normalizedCapital x n = G.normalizedCapital x n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  induction d with
  | zero => exact ⟨G, fun _ => rfl⟩
  | succ d ih =>
      obtain ⟨H, hH⟩ := ih (Nat.le_add_right k d)
      exact ⟨H.addHead, fun n => (H.addHead_normalizedCapital x n).trans (hH n)⟩

namespace AffineProbeSchedule

/-- An empirical law of the actual scheduled context and target
with positive expected logarithmic score yields an exact cofinal
exponential gain, with any allowed larger head count. -/
theorem probeWager_gain_of_profile {b k d l : ℕ}
    (S : AffineProbeSchedule k) (hb : 2 ≤ b) (hkl : k ≤ l)
    (hd : 0 < d) (hperiod : d + d ≤ S.period)
    (hstride : ∀ i, d ≤ S.stride i)
    (x : ℕ → Fin b)
    (Q : ProbeBuffer b k d → (Fin d → Fin b) → ℚ)
    (hQ : ∀ c w, 0 < Q c w) (hs : ∀ c, ∑ w, Q c w = 1)
    (p : ProbeBuffer b k d × (Fin d → Fin b) → ℝ)
    (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (hp : ∀ a, Tendsto (fun n => frequency (fun v =>
      (S.probeWagerContext x v, S.probeWagerTarget x v) = a) (f n))
      atTop (𝓝 (p a)))
    (hscore : 0 < ∑ a, p a * Real.log ((b : ℝ) ^ d * (Q a.1 a.2 : ℝ))) :
    ∃ t q, ∃ G : MultiheadGambler (Fin b) (Fin t) (Fin q) l,
      ExponentialGain (G.normalizedCapital x) := by
  let y : ℕ → ProbeBuffer b k d × (Fin d → Fin b) :=
    fun v => (S.probeWagerContext x v, S.probeWagerTarget x v)
  let score := fun a : ProbeBuffer b k d × (Fin d → Fin b) =>
    Real.log ((b : ℝ) ^ d * (Q a.1 a.2 : ℝ))
  obtain ⟨g, hg, hgain⟩ := affineEmpiricalScore_cofinal y score p f hf hp hscore
  let G := S.probeWagerMachine hb (x 0) Q hQ
  have hG : ExponentialGain (G.normalizedCapital x) :=
    S.probeWager_exponentialGain hb (x 0) Q hQ hd hperiod hstride hs x g hg hgain
  obtain ⟨t, q, H, hH⟩ := affineGain_finControls G x
  obtain ⟨K, hK⟩ := affineGain_padHeads H hkl x
  have heq : K.normalizedCapital x = G.normalizedCapital x :=
    funext (fun n => (hK n).trans (hH n))
  refine ⟨t, q, K, ?_⟩
  rw [heq]
  exact hG

end AffineProbeSchedule
end
end Agafonov.Algthermo
