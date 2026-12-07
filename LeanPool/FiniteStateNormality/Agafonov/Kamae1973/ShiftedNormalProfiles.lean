/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.LimitProfiles
public import LeanPool.FiniteStateNormality.Agafonov.WeightedNormality
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EmpiricalLaw

/-!
# Shifted normal streams and Bernoulli limit profiles

Finite shifts preserve weighted normality, and the empirical block laws of a
weighted-normal stream converge to the Bernoulli block law.  Consequently every
stationary limit profile of that stream has the same Bernoulli finite-dimensional
laws.  These are the marginal facts used in Kamae (1973), statement (4.9),
pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

private theorem shifted_blockCount_decomposition {b : ℕ}
    (y : ℕ → Fin b) (w : List (Fin b)) (r N : ℕ) :
    blockCount y w (r + N) =
      blockCount y w r + blockCount (fun n => y (n + r)) w N := by
  simp only [blockCount, List.range_add, List.countP_append, List.countP_map]
  congr 1
  apply congrArg (fun p : ℕ → Bool => (List.range N).countP p)
  funext i
  rw [Bool.eq_iff_iff]
  simp [prefixList, Nat.add_comm, Nat.add_left_comm]

/-- A finite shift of a weighted-normal stream is weighted normal for the same
letter law.  This is the shifted selected-letter coordinate used in Kamae
(1973), statement (4.9), pp. 142–147. -/
theorem weightedNormal_shift {b : ℕ} {P : LetterDistribution b}
    {y : ℕ → Fin b} (hy : IsWeightedNormal P y) (r : ℕ) :
    IsWeightedNormal P (fun n => y (n + r)) := by
  intro w
  let p : ℝ := P.wordMass w
  have hfreq :
      Tendsto
        (fun N : ℕ =>
          (blockCount y w (N + r) : ℝ) / ((N + r : ℕ) : ℝ))
        atTop (𝓝 p) := by
    exact (tendsto_add_atTop_iff_nat r).2 (hy w)
  have hrecip :
      Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsmall :
      Tendsto (fun N : ℕ => (r : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hrecip.const_mul (r : ℝ)
  have hscaleAux :
      Tendsto
        (fun N : ℕ => (1 : ℝ) + (r : ℝ) / (N : ℝ))
        atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hsmall
  have hscale :
      Tendsto
        (fun N : ℕ => ((N + r : ℕ) : ℝ) / (N : ℝ))
        atTop (𝓝 1) := by
    apply hscaleAux.congr'
    filter_upwards [eventually_atTop.2 ⟨1, fun N hN => hN⟩] with N hN
    have hN0 : (N : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))
    rw [Nat.cast_add]
    calc
      (1 : ℝ) + (r : ℝ) / (N : ℝ) =
          (N : ℝ) / (N : ℝ) + (r : ℝ) / (N : ℝ) := by
        rw [div_self hN0]
      _ = ((N : ℝ) + (r : ℝ)) / (N : ℝ) := by
        rw [add_div]
  have hcorr :
      Tendsto
        (fun N : ℕ => (blockCount y w r : ℝ) / (N : ℝ))
        atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      hrecip.const_mul (blockCount y w r : ℝ)
  have hlim :
      Tendsto
        (fun N : ℕ =>
          (blockCount y w (N + r) : ℝ) / ((N + r : ℕ) : ℝ) *
              (((N + r : ℕ) : ℝ) / (N : ℝ)) -
            (blockCount y w r : ℝ) / (N : ℝ))
        atTop (𝓝 p) := by
    simpa [p] using (hfreq.mul hscale).sub hcorr
  apply hlim.congr'
  filter_upwards [eventually_atTop.2 ⟨1, fun N hN => hN⟩] with N hN
  have hNpos : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hNrpos : 0 < N + r := Nat.add_pos_left hNpos r
  have hNr0 : ((N + r : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNrpos)
  have hcount := shifted_blockCount_decomposition y w r N
  have hcountReal :
      (blockCount y w (N + r) : ℝ) =
        (blockCount y w r : ℝ) +
          (blockCount (fun n => y (n + r)) w N : ℝ) := by
    simpa [Nat.add_comm] using
      congrArg (fun t : ℕ => (t : ℝ)) hcount
  rw [div_mul_div_cancel₀ hNr0, ← sub_div, hcountReal]
  ring

/-- The empirical law of every fixed word in a weighted-normal stream converges
to its Bernoulli product mass, as used for the first marginal in Kamae (1973),
statement (4.9), pp. 142–147. -/
theorem weightedNormal_empiricalLaw_tendsto
    {b : ℕ} {P : LetterDistribution b} {y : ℕ → Fin b}
    (hy : IsWeightedNormal P y) (n : ℕ) (w : Fin n → Fin b) :
    Filter.Tendsto (fun N => empiricalLaw y N n w) Filter.atTop
      (𝓝 (∏ i : Fin n, P.prob (w i))) := by
  simpa [empiricalLaw, wordCount_fin_eq_blockCount] using
    hy (List.ofFn w)

/-- Every stationary limit profile of a weighted-normal stream is the Bernoulli
block family.  This identifies the normal-coordinate marginal in Kamae (1973),
statement (4.9), pp. 142–147. -/
theorem limitProfile_of_weightedNormal
    {b : ℕ} {P : LetterDistribution b} {y : ℕ → Fin b}
    (hy : IsWeightedNormal P y)
    {S : Set ℕ} {μ : BlockFamily (Fin b)}
    (hμ : IsLimitProfile y S μ) :
    ∀ n : ℕ, μ.law n = fun w : Fin n → Fin b =>
      ∏ i : Fin n, P.prob (w i) := by
  intro n
  funext w
  let : NeBot (atTop ⊓ Filter.principal S) := by
    rw [← Nat.cofinite_eq_atTop]
    exact hμ.1.cofinite_inf_principal_neBot
  have hglobal :
      Tendsto (fun N => empiricalLaw y N n w)
        (atTop ⊓ Filter.principal S)
        (𝓝 (∏ i : Fin n, P.prob (w i))) :=
    (weightedNormal_empiricalLaw_tendsto hy n w).mono_left inf_le_left
  exact tendsto_nhds_unique (hμ.2 n w) hglobal

end Agafonov.Kamae1973
