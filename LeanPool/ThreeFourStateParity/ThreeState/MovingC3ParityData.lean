/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.MovingC3Freeze

public import LeanPool.ThreeFourStateParity.ThreeState.FastPairC6Limit

public import Mathlib.Topology.Sequences

/-! # One physical parity subsequence, independently of divergence of h -/

@[expose] public section

noncomputable section
open Matrix Filter Finset Set
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.MovingC3
open C153.FastPairC6 C153.BoundedLostMass C153.ThreeStateC1 C153.FiniteSampleCH
open C153.RegularFastSlow C153.RegularTwoState

theorem tilted_parity_ofReal_re (m : PhysicalThree) (i j : Fin 3) :
    ((m.tilted (-1) i j).re : ℂ) = m.tilted (-1) i j := by
  change ((parityGenerator m i j).re : ℂ) = parityGenerator m i j
  by_cases h : i = j
  · subst i
    rw [parityGenerator_diag_rates]
    simp
  · rw [parityGenerator_offdiag_rates m h]
    simp

theorem normalizedTilt_parity_ofReal_re (m : PhysicalThree) (i j : Fin 3) :
    ((normalizedTilt m (-1) i j).re : ℂ) = normalizedTilt m (-1) i j := by
  simp only [normalizedTilt, Complex.div_ofReal_re, Complex.ofReal_div, tilted_parity_ofReal_re]

theorem physicalC_parity_ofReal_re (m : PhysicalThree) (i j : Fin 2) :
    ((physicalChartC m (-1) i j).re : ℂ) = physicalChartC m (-1) i j := by
  let e := (m.tilted (-1) i.succ j.succ).re
  let u := (m.tilted (-1) i.succ 0).re
  let v := (m.tilted (-1) 0 j.succ).re
  have hE : actualE m (-1) i j = (e : ℂ) := (tilted_parity_ofReal_re m _ _).symm
  have hU : actualU m (-1) i = (u : ℂ) := (tilted_parity_ofReal_re m _ _).symm
  have hV : actualV m (-1) j = (v : ℂ) := (tilted_parity_ofReal_re m _ _).symm
  have hC : physicalChartC m (-1) i j = ((e+(d₁ m)⁻¹*(u*v) : ℝ) : ℂ) := by
    simp only [physicalChartC, correctedCenter, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, vecMulVec_apply, hE,hU,hV,actualD_at_parity, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_inv]
  simp only [hC, Complex.ofReal_re]

/-- Coordinates for the physical matrix, Schur center, preparation and return rate at parity. -/
abbrev ParityIndex := (Fin 3 × Fin 3) ⊕ ((Fin 2 × Fin 2) ⊕ (Fin 3 ⊕ Unit))
/-- The compact vector of real parity data. -/
abbrev ParityInput := ParityIndex → ℝ

/-- Extract the real matrix and readout data at parity from a physical model. -/
def parityInput (m : PhysicalThree) : ParityInput
  | .inl (i,j) => (normalizedTilt m (-1) i j).re
  | .inr (.inl (i,j)) => (physicalChartC m (-1) i j).re
  | .inr (.inr (.inl i)) => m.preparation i
  | .inr (.inr (.inr ())) => unsignedRate m 0 1/d₁ m

/-- Read an entry of the limiting normalized parity matrix. -/
def parityNormalized (x : ParityInput) (i j : Fin 3) : ℂ := x (.inl (i,j))
/-- Read the limiting two-state parity Schur center. -/
def parityCenter (x : ParityInput) : Mat := fun i j => x (.inr (.inl (i,j)))
/-- Read the limiting initial probability of a physical phase. -/
def parityPrep (x : ParityInput) (i : Fin 3) : ℝ := x (.inr (.inr (.inl i)))
/-- The limiting return rate divided by the largest parity diagonal magnitude. -/
def parityEta (x : ParityInput) : ℝ := x (.inr (.inr (.inr ())))

theorem positive_metric_pivot (x : ParityInput) (h : 0 ≤ parityEta x) :
    (1+(parityEta x : ℂ)) ≠ 0 := by
  intro hh
  have he := congrArg Complex.re hh
  simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.zero_re] at he
  linarith

/-- Simultaneous limits of the actual parity matrix, Schur center, preparation and return rate. -/
structure ParityLimits (m : ℕ → PhysicalThree) (x : ParityInput) : Prop where
  matrix : ∀ i j, Tendsto (fun k => normalizedTilt (m k) (-1) i j) atTop
    (𝓝 (parityNormalized x i j))
  center : ∀ i j, Tendsto (fun k => physicalChartC (m k) (-1) i j) atTop (𝓝 (parityCenter x i j))
  prep : ∀ i, Tendsto (fun k => (m k).preparation i) atTop (𝓝 (parityPrep x i))
  η : Tendsto (fun k => unsignedRate (m k) 0 1/d₁ (m k)) atTop (𝓝 (parityEta x))

theorem normalized_escape12_nonneg_le (m : PhysicalThree) (K : ℝ) (h : PairHypotheses m K) :
    0 ≤ unsignedRate m 0 1/d₁ m ∧ unsignedRate m 0 1/d₁ m ≤ 1 := by
  have hD : 0 < d₁ m := h.positive₂.trans_le h.order12
  refine ⟨div_nonneg (unsignedRate_nonneg _ _ _) hD.le, ?_⟩
  apply (div_le_iff₀ hD).2
  simpa only [one_mul] using
    (unsignedRate_le_diagonal m (by decide : (0 : Fin 3) ≠ 1)).trans h.order12

theorem parityInput_bound (m : PhysicalThree) (K : ℝ) (h : PairHypotheses m K)
    (hlarge : 2 * (1 + (2 : ℝ)) * K ≤ d₂ m) (p : ParityIndex) :
    |parityInput m p| ≤ 4+Cbound K 2 0 := by
  have hC : 0 ≤ Cbound K 2 0 := by unfold Cbound; norm_num; linarith [h.nonneg]
  have hz : (-1:ℂ) ∈ band 2 := by norm_num [band,Set.mem_ofPred_eq]
  rcases p with ⟨i,j⟩ | ⟨i,j⟩ | i | ⟨⟩
  · change |(normalizedTilt m (-1) i j).re| ≤ _
    exact (Complex.abs_re_le_norm _).trans
      ((normalizedTilt_bound m K h (-1) hz i j).trans (by linarith))
  · have hb := C6_all_remainders_bound m K 2 h (by norm_num) hlarge (-1) hz i j
    simp only [C6Remainder, highModes_at_parity, ite_self, sub_zero] at hb
    change |(physicalChartC m (-1) i j).re| ≤ _
    exact (Complex.abs_re_le_norm _).trans (hb.trans (by linarith))
  · change |m.preparation i| ≤ _
    rw [abs_of_nonneg (m.preparation_nonneg i)]
    have h₁ : m.preparation i ≤ 1 := by
      rw [← m.preparation_sum]
      exact Finset.single_le_sum (fun j _ => m.preparation_nonneg j) (Finset.mem_univ i)
    linarith
  · obtain ⟨h₀,h₁⟩ := normalized_escape12_nonneg_le m K h
    change |unsignedRate m 0 1/d₁ m| ≤ _
    rw [abs_of_nonneg h₀]
    linarith

/-- No assumption of bounded h enters compactness at parity: both even
harmonics are exactly zero at -1, and the remaining coordinates are
uniformly bounded by the actual C.1 data. -/
theorem parity_subsequence (m : ℕ → PhysicalThree) (K : ℝ)
    (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ x : ParityInput, ParityLimits (m ∘ f) x := by
  let B := 4+Cbound K 2 0
  let S := Set.pi (Set.univ : Set ParityIndex) (fun _ => Set.Icc (-B) B)
  have hc : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hb : ∀ᶠ k in atTop, parityInput (m k) ∈ S := by
    filter_upwards [h,tendsto_atTop.1 hd₂ (2*(1+(2:ℝ))*K)] with k hk hlarge p _
    exact abs_le.mp (parityInput_bound (m k) K hk hlarge p)
  obtain ⟨x,_,f,hf,hlim⟩ := hc.tendsto_subseq' hb.frequently
  have hcomp (p : ParityIndex) : Tendsto (fun k => parityInput (m (f k)) p) atTop (𝓝 (x p)) :=
    ((continuous_apply p).tendsto x).comp hlim
  refine ⟨f,hf,x,⟨?_,?_,?_,?_⟩⟩
  · intro i j
    have hp := (Complex.continuous_ofReal.tendsto (x (.inl (i,j)))).comp (hcomp (.inl (i,j)))
    simpa only [Function.comp_def, parityInput,
      normalizedTilt_parity_ofReal_re, parityNormalized] using hp
  · intro i j
    have hp := (Complex.continuous_ofReal.tendsto (x (.inr (.inl (i,j))))).comp
      (hcomp (.inr (.inl (i,j))))
    simpa only [Function.comp_def, parityInput, physicalC_parity_ofReal_re, parityCenter] using hp
  · exact fun i => hcomp (.inr (.inr (.inl i)))
  · exact hcomp (.inr (.inr (.inr ())))

end C153.MovingC3
