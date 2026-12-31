/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanBlocksAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanBlocksAuxWorld

/-!
# The period excess of the concatenated road, pathwise

Source: Part V, Section 9.5. For a realization `Γ` of the road that concatenates the block walks of
the world `x`
(`Concat`), the excess of the period between the first cuts of the nominal levels `0` and `1`
(scaled by `D = M b`) is
`β ∑_{m<M} V_m + (P_0 - ψ_0) - (P_M - ψ_M)`, where `P_m` is the excess from the first cut at the
level `m b` to the start
of the block `m` (`pathwise_decomp`): the blocks between are excess-additive
(`forwardExcess_chain`), the excess of a block
is `β V_m + ψ_{m+1} - ψ_m` (`ae_excess_eq`) and the gauges telescope.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.PeriodMeanBlocksAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The realization `Γ` of the road concatenates the block walks of the world `x`: the block `m` is
traversed from the
occurrence `idx m + k`, with the nominal clock of the block walk divided by `D`. -/
def Concat (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (D : ℕ+) (Γ : ParametrizedWalk)
    (x : World π.U BlockLabel) : Prop :=
  ∃ (k : ℤ) (idx : ℤ → ℤ), idx 0 = 0 ∧
    ∀ m : ℤ, ∃ w : AnyWalk, blockWalk π L φ m x = some w ∧
      idx (m + 1) = idx m + (w.length : ℤ) ∧
      (∀ i : ℕ, i ≤ w.length → Γ.val.1 (idx m + (i : ℤ) + k) = w.2.2.getVert i) ∧
      ∀ y : ℝ, 0 ≤ y → y ≤ (w.length : ℝ) →
        Γ.val.2 (((idx m + k : ℤ) : ℝ) + y) =
          walkClock g n (selectedEnd π L φ m x : ℝ) (selectedEnd π L φ (m + 1) x : ℝ) w y / (D : ℝ)

/-- The selected ends are nominally separated by at least `s`. -/
theorem selectedEnd_gap (π : RoadPair P g n) (L : ℕ) (hL : 1 ≤ L) (φ : ℝ) (x : World π.U BlockLabel)
(m : ℤ) :
    (selectedEnd π L φ m x : ℝ) + g.s ≤ selectedEnd π L φ (m + 1) x := by
  have hs : (g.s : ℝ) < 1 / 4 := BlockWalkCovarianceAux.s_lt' g
  have hLz : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
  have h1 : selectedEnd π L φ m x ≤ m * blockLength L + blockShift L := by
    rcases selectedEnd_mem π L φ m x with h | h <;> rw [h]; simp only [blockShift, blockLength];
    omega
  have h2 : (m + 1) * blockLength L ≤ selectedEnd π L φ (m + 1) x := by
    rcases selectedEnd_mem π L φ (m + 1) x with h | h <;> rw [h]; simp only [blockShift,
    blockLength]; omega
  have h3 : (selectedEnd π L φ m x : ℝ) + 12 ≤ selectedEnd π L φ (m + 1) x := by
    have : selectedEnd π L φ m x + 12 ≤ selectedEnd π L φ (m + 1) x := by
      simp only [blockShift, blockLength] at h1 h2
      linarith only [h1, h2, hLz]
    exact_mod_cast this
  linarith only [h3, hs]

/-- The pathwise decomposition of the period excess of the concatenated road. -/
theorem pathwise_decomp (π : RoadPair P g n) (L : ℕ) (hL : 1 ≤ L) (φ : ℝ) (D : ℕ+) (M : ℕ)
    (hDM : (D : ℤ) = (M : ℤ) * blockLength L) (ω : Config) (Γ : ParametrizedWalk)
    (x : World π.U BlockLabel) (hx1 : x.1 = ω) (hC : Concat π L φ D Γ x)
    (hexc : ∀ (m : ℤ) (w : AnyWalk), blockWalk π L φ m x = some w →
      AnyWalk.excess f.h n x.1 w =
        π.value * blockPrice π L φ m x + psi π L φ (m + 1) x - psi π L φ m x) :
    forwardExcess f.h n ω Γ (cutParameter Γ 0) (cutParameter Γ 1) =
      π.value * ∑ m ∈ Finset.range M, blockPrice π L φ (m : ℤ) x +
        (forwardExcess f.h n ω Γ (cutParameter Γ 0) (cutParameter Γ ((selectedEnd π L φ 0 x : ℝ) /
        D)) -
          psi π L φ 0 x) -
        (forwardExcess f.h n ω Γ (cutParameter Γ 1) (cutParameter Γ ((selectedEnd π L φ (M : ℤ) x :
        ℝ) / D)) -
          psi π L φ (M : ℤ) x) := by
  obtain ⟨k, idx, hidx0, hblocks⟩ := hC
  choose W hW hlen hvert hclk using hblocks
  have hD0 : (0 : ℝ) < D := by exact_mod_cast D.pos
  set e : ℤ → ℤ := fun m => idx m + k with he_def
  have he : ∀ m, e (m + 1) = e m + (W m).length := fun m => by
    simp only [he_def]
    rw [hlen m]
    ring
  have hcut : ∀ m, cutParameter Γ ((selectedEnd π L φ m x : ℝ) / D) = e m :=
    cutParameter_blocks g n D hD0 Γ (fun m => selectedEnd π L φ m x) W e he
      (selectedEnd_gap π L hL φ x) (fun m y h0 h1 => hclk m y h0 h1)
  have hstart : ∀ m, Γ.val.2 (e m : ℝ) = (selectedEnd π L φ m x : ℝ) / D := fun m => by
    rw [← hcut m, Roads.clock_cutParameter]
  have hDMR : (D : ℝ) = (M : ℝ) * (blockLength L : ℝ) := by exact_mod_cast hDM
  have h0le : cutParameter Γ 0 ≤ (e 0 : ℝ) := by
    refine (Roads.cutParameter_le_iff Γ 0 _).2 ?_
    rw [hstart]
    have : (0 : ℤ) ≤ selectedEnd π L φ 0 x := by
      rcases selectedEnd_mem π L φ 0 x with h | h <;> rw [h] <;> simp only [blockShift, blockLength]
      <;> omega
    exact div_nonneg (by exact_mod_cast this) hD0.le
  have hMle : cutParameter Γ 1 ≤ (e M : ℝ) := by
    refine (Roads.cutParameter_le_iff Γ 1 _).2 ?_
    rw [hstart, le_div_iff₀ hD0, one_mul]
    have : (D : ℤ) ≤ selectedEnd π L φ (M : ℤ) x := by
      rcases selectedEnd_mem π L φ (M : ℤ) x with h | h <;> rw [h] <;>
        simp only [blockShift, blockLength] at hDM ⊢ <;> omega
    exact_mod_cast this
  have hc01 : cutParameter Γ 0 ≤ cutParameter Γ 1 := Roads.monotone_cutParameter Γ zero_le_one
  set E : ℕ → ℝ := fun m => (e (m : ℤ) : ℝ) with hE_def
  have hchain : ∀ m : ℕ, E m ≤ E (m + 1) := fun m => by
    simp only [hE_def]
    have := he (m : ℤ)
    rw [← Nat.cast_succ] at this
    rw [this]
    push_cast
    linarith only [(Nat.cast_nonneg (W m).length : (0 : ℝ) ≤ ((W m).length : ℝ))]
  have hE0 : E 0 = (e 0 : ℝ) := by simp [hE_def]
  have hEM : E M = (e M : ℝ) := rfl
  have hmono : Monotone E := monotone_nat_of_le_succ hchain
  have he0M : (e 0 : ℝ) ≤ (e M : ℝ) := by
    have := hmono (Nat.zero_le M)
    rwa [hE0, hEM] at this
  have hsum := forwardExcess_chain f.h n ω Γ E hchain M
  have hadd1 := GaugeInterpolationAux.forwardExcess_add f.h n ω Γ hc01 hMle
  have hadd2 := GaugeInterpolationAux.forwardExcess_add f.h n ω Γ h0le he0M
  -- the excess of each block
  have hblk : ∀ m ∈ Finset.range M, forwardExcess f.h n ω Γ (E m) (E (m + 1)) =
      π.value * blockPrice π L φ (m : ℤ) x + (psi π L φ ((m : ℤ) + 1) x - psi π L φ (m : ℤ) x) := by
    intro m _
    have hx := hexc (m : ℤ) (W m) (hW (m : ℤ))
    have hv : ∀ i : ℕ, i ≤ (W (m : ℤ)).length → Γ.val.1 (e (m : ℤ) + (i : ℤ)) = (W (m :
    ℤ)).2.2.getVert i := by
      intro i hi
      have := hvert (m : ℤ) i hi
      simp only [he_def]
      rw [show idx (m : ℤ) + k + (i : ℤ) = idx (m : ℤ) + (i : ℤ) + k by ring]
      exact this
    have h1 := forwardExcess_of_walk f.h n ω Γ (W (m : ℤ)) (e (m : ℤ)) hv
    have h2 : ((e (m : ℤ) + ((W (m : ℤ)).length : ℤ) : ℤ) : ℝ) = E (m + 1) := by
      simp only [hE_def]
      rw [Nat.cast_succ, ← he]
    rw [h2] at h1
    rw [show E m = ((e (m : ℤ) : ℤ) : ℝ) from rfl, h1, ← hx1, hx]
    ring
  have hsum2 : ∑ m ∈ Finset.range M, forwardExcess f.h n ω Γ (E m) (E (m + 1)) =
      π.value * ∑ m ∈ Finset.range M, blockPrice π L φ (m : ℤ) x + (psi π L φ (M : ℤ) x - psi π L φ
      0 x) := by
    rw [Finset.sum_congr rfl hblk, Finset.sum_add_distrib, ← Finset.mul_sum]
    have ht := Finset.sum_range_sub (fun m : ℕ => psi π L φ (m : ℤ) x) M
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at ht
    rw [ht]
  rw [hcut 0, hcut (M : ℤ)]
  rw [hsum2] at hsum
  simp only [hE0, hEM] at hsum
  linarith only [hsum, hadd1, hadd2]

end AhlbergHoffman.Strict.Improvement.PeriodMeanBlocksAux
