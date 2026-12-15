/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.ChunkRun

/-! # Pooled block code gain
This construction supports the Lutz–Nandakumar–Pulari entropy formulas
in Theorem 5.1, as used in §3 of *Partition functions of finite-state
energies and loss of normality*.
-/

@[expose] public section



namespace Agafonov.Algthermo
open scoped BigOperators Topology
noncomputable section

/-- Uniform code overhead paid at each complete chunk. -/
def phaseCodeCost (b m k : ℕ) : ℝ :=
  (Fintype.card (Fin m→Fin b):ℝ)*(1+Real.log (k+1:ℕ)) +
    ((m-1:ℕ):ℝ)*Real.log (b:ℝ) + Real.log (m:ℝ)

/-- The signed empirical block entropy of one phase of one complete chunk. -/
def phaseLocalScore {b m k : ℕ} (x : ℕ → Fin b) (j : ℕ) (r : Fin m) : ℝ :=
  let P := observedProb (commonPhaseBlocks r
    (fun i : Fin (phaseHorizon m k)=>x (j*phaseHorizon m k+i.val)))
  ∑ a,P a * Real.log (P a)

/-- Average phase log scores, minus code cost, bound a chunk's universal log likelihood from
  below. -/
theorem phase_chunk_average {b m k : ℕ} (hb : 0 < b) (hm : 0 < m) (hk : 0 < k)
    (x : ℕ → Fin b) (j : ℕ) :
    (k:ℝ)/(m:ℝ) * (∑ r : Fin m,phaseLocalScore (k:=k) x j r) - phaseCodeCost b m k ≤
      Real.log (universalPhaseMass b m k (codeChunk x (phaseHorizon m k) j)) := by
  let W := Real.log (universalPhaseMass b m k (codeChunk x (phaseHorizon m k) j))
  have H : ∀ r : Fin m,(k:ℝ)*phaseLocalScore (k:=k) x j r ≤ W+phaseCodeCost b m k := by
    intro r
    have T := universalPhaseMass_log_ge hb hm hk r
      (fun i => x (j*phaseHorizon m k+i.val))
    change (k:ℝ)*phaseLocalScore (k:=k) x j r -
      (Fintype.card (Fin m→Fin b):ℝ)*(1+Real.log (k+1:ℕ)) -
      ((m-1:ℕ):ℝ)*Real.log (b:ℝ) - Real.log (m:ℝ) ≤ W at T
    apply (sub_le_iff_le_add).mp
    simpa only [phaseCodeCost, ← sub_sub] using T
  have A := Finset.sum_le_sum fun r (_ : r ∈ (Finset.univ : Finset (Fin m))) => H r
  rw [← Finset.mul_sum] at A
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at A
  apply (sub_le_iff_le_add).mpr
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr (A.trans_eq (mul_comm _ _))

/-- Summed average phase scores bound the log likelihood of complete chunks, paying one code cost
  each. -/
theorem phase_chunk_average_sum {b m k : ℕ} (hb : 0 < b) (hm : 0 < m) (hk : 0 < k)
    (x : ℕ → Fin b) (q : ℕ) :
    (k:ℝ)/(m:ℝ) * (∑ j : Fin q,∑ r : Fin m,phaseLocalScore (k:=k) x j r) -
      (q:ℝ)*phaseCodeCost b m k ≤
      ∑ j : Fin q,Real.log (universalPhaseMass b m k (codeChunk x (phaseHorizon m k) j.val)) := by
  have A := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin q))) =>
    phase_chunk_average hb hm hk x j.val
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using A

/-- The universal phase code overhead is nonnegative for positive alphabet and block sizes. -/
theorem phaseCodeCost_nonneg {b m k : ℕ} (hb : 0 < b) (hm : 0 < m) :
    0≤phaseCodeCost b m k := by
  unfold phaseCodeCost
  have B : (1:ℝ) ≤ b := by exact_mod_cast hb
  have M : (1:ℝ) ≤ m := by exact_mod_cast hm
  have K : (1:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_pos k)
  exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg zero_le_one (Real.log_nonneg K)))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg B))) (Real.log_nonneg M)

/-- Finite-prefix reliability of the fixed rational phase-mixture reset code.
The only observation-specific input is the signed pooled entropy comparison. -/
theorem phaseGaleLog_lower_pooled {b m k : ℕ} (hb : 0 < b) (hm : 0 < m) (hk : 0 < k)
    (x : ℕ → Fin b) (s : ℝ) (H : ℕ → ℝ)
    (pool : ∀ N : ℕ, 0<N →
      -(N:ℝ)*H N/(m:ℝ) ≤ (k:ℝ)/(m:ℝ) *
        (∑ j : Fin (N/phaseHorizon m k),∑ r : Fin m,phaseLocalScore (k:=k) x j r)) :
    ∃ C : ℝ, 0≤C ∧ ∀ N : ℕ, 0<N →
      let G := universalPhaseGambler hb hm hk
      s*Real.log (b:ℝ) - H N/(m:ℝ) - phaseCodeCost b m k/(phaseHorizon m k:ℝ) - C/(N:ℝ) ≤
        Real.log (G.galeValue s G.start (prefixList x N))/(N:ℝ) := by
  obtain ⟨C,hC,bound⟩ := phaseGaleLog_lower_chunks hb hm hk x s
  refine ⟨C,hC,?_⟩
  intro N hN
  let K := phaseHorizon m k
  let D := phaseCodeCost b m k
  let G := universalPhaseGambler hb hm hk
  have Kpos : 0<K := Nat.lt_of_lt_of_le (Nat.mul_pos hk hm) (Nat.le_add_right _ _)
  have Kreal : (0:ℝ)<K := Nat.cast_pos.mpr Kpos
  have Nreal : (0:ℝ)<N := Nat.cast_pos.mpr hN
  have qbound : ((N/K:ℕ):ℝ) ≤ (N:ℝ)/(K:ℝ) := by
    apply (le_div_iff₀ Kreal).mpr
    exact_mod_cast Nat.div_mul_le_self N K
  have refund := mul_le_mul_of_nonneg_right qbound (phaseCodeCost_nonneg hb hm : 0≤D)
  have chunkAverage := phase_chunk_average_sum hb hm hk x (N/K)
  have gross := (sub_le_sub_right (pool N hN) (((N/K:ℕ):ℝ)*D)).trans chunkAverage
  have A := (sub_le_sub_right (add_le_add_right gross (s*(N:ℝ)*Real.log (b:ℝ))) C).trans (bound N)
  have B := (sub_le_sub_right
      (add_le_add_right (sub_le_sub_left refund (-(N:ℝ)*H N/(m:ℝ)))
        (s*(N:ℝ)*Real.log (b:ℝ))) C).trans A
  change _ ≤ Real.log (G.galeValue s G.start (prefixList x N))/(N:ℝ)
  apply (le_div_iff₀ Nreal).mpr
  convert B using 1
  change (s*Real.log (b:ℝ) - H N/(m:ℝ) - D/(K:ℝ) - C/(N:ℝ))*(N:ℝ) = _
  have hn : (N:ℝ) ≠ 0 := ne_of_gt Nreal
  field_simp [hn]
  ring

/-- Taking a longer full chunk makes the amortized regret vanish. -/
theorem phaseCodeCost_div_horizon_tendsto {b m : ℕ} (hb : 0 < b) (hm : 0 < m) :
    Filter.Tendsto (fun k : ℕ=>phaseCodeCost b m k/(phaseHorizon m k:ℝ))
      Filter.atTop (𝓝 0) := by
  have natReal : Filter.Tendsto (fun k : ℕ=>(k:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have succReal : Filter.Tendsto (fun k : ℕ=>((k+1:ℕ):ℝ)) Filter.atTop Filter.atTop :=
    natReal.comp (Filter.tendsto_add_atTop_nat 1)
  have logRate : Filter.Tendsto (fun k : ℕ=>Real.log ((k+1:ℕ):ℝ)/(k:ℝ))
      Filter.atTop (𝓝 0) := by
    convert (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp succReal using 1
    funext k
    push_cast
    simp
  have baseRate : ∀ C : ℝ, Filter.Tendsto (fun k : ℕ=>C/(k:ℝ)) Filter.atTop (𝓝 0) :=
    fun C => Filter.Tendsto.div_atTop (a:=C) tendsto_const_nhds natReal
  have divK : Filter.Tendsto (fun k : ℕ=>phaseCodeCost b m k/(k:ℝ)) Filter.atTop (𝓝 0) := by
    let A : ℝ := Fintype.card (Fin m→Fin b)
    let B : ℝ := ((m-1:ℕ):ℝ)*Real.log (b:ℝ) + Real.log (m:ℝ)
    have T := (baseRate (A+B)).add (logRate.const_mul A)
    simp only [mul_zero,add_zero] at T
    convert T using 1
    funext k
    change (A*(1+Real.log ((k+1:ℕ):ℝ)) + ((m-1:ℕ):ℝ)*Real.log (b:ℝ) +
      Real.log (m:ℝ))/(k:ℝ) = (A+B)/(k:ℝ) + A*(Real.log ((k+1:ℕ):ℝ)/(k:ℝ))
    unfold B
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds divK
  · exact Filter.Eventually.of_forall fun k =>
      div_nonneg (phaseCodeCost_nonneg (k:=k) hb hm) (Nat.cast_nonneg _)
  · filter_upwards [Filter.eventually_gt_atTop (0:ℕ)] with k hk
    have K : k≤phaseHorizon m k := by
      calc
        k = k*1 := (Nat.mul_one k).symm
        _ ≤ k*m := Nat.mul_le_mul_left k hm
        _ ≤ phaseHorizon m k := Nat.le_add_right _ _
    exact div_le_div_of_nonneg_left (phaseCodeCost_nonneg hb hm)
      (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr K)


end
end Agafonov.Algthermo
