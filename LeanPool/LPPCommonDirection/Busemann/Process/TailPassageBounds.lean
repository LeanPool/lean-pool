/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.NativeUniformPassageBounds
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.PassageDifferenceOnTail
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ApproachesFaceInterval
import LeanPool.LPPCommonDirection.Busemann.Geometry.EndpointReach
import LeanPool.LPPCommonDirection.Busemann.Geometry.EndpointTranslation
import LeanPool.LPPCommonDirection.Busemann.Finite.PassageDifferenceOnTail
import Mathlib.Tactic

/-!
# Tail passage comparisons beyond support faces

Uniform passage bounds extend to every endpoint tail approaching a direction interval strictly
to one side of a support face. This is the finite comparison step in Theorem 6.1 of
arXiv:1510.00859v2.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability
open scoped ENNReal NNReal Topology

namespace LPP.Busemann

private theorem endpoint_ratio_bounds (v : ℕ → ℕ × ℕ) (n : ℕ) :
    0 ≤ ((v n).1 : ℝ) / (((v n).1 + (v n).2 : ℕ) : ℝ) ∧
      ((v n).1 : ℝ) / (((v n).1 + (v n).2 : ℕ) : ℝ) ≤ 1 := by
  by_cases hz : (v n).1 + (v n).2 = 0
  · have hfirst : (v n).1 = 0 := by omega
    simp [hfirst]
  · have hpos : (0 : ℝ) < (((v n).1 + (v n).2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hz
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hpos.le
    · apply (div_le_iff₀ hpos).2
      simpa only [one_mul] using
        (show ((v n).1 : ℝ) ≤ (((v n).1 + (v n).2 : ℕ) : ℝ) by
          exact_mod_cast Nat.le_add_right (v n).1 (v n).2)

private theorem eventually_translated_ratio_le
    (ρ σ : ℕ → ℝ) (right θ : ℝ)
    (hbounded : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) ρ)
    (hlimsup : limsup ρ atTop ≤ right) (hstrict : right < θ)
    (herror : Tendsto (fun n => σ n - ρ n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, σ n ≤ θ := by
  let τ := (right + θ) / 2
  have hrightτ : right < τ := by dsimp [τ]; linarith
  have hτθ : τ < θ := by dsimp [τ]; linarith
  have hρ : ∀ᶠ n : ℕ in atTop, ρ n < τ :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hlimsup hrightτ) hbounded
  have herr : ∀ᶠ n : ℕ in atTop, |σ n - ρ n| < θ - τ :=
    ((tendsto_zero_iff_abs_tendsto_zero _).1 herror).eventually
      (gt_mem_nhds (by linarith : (0 : ℝ) < θ - τ))
  filter_upwards [hρ, herr] with n hρn hen
  have := (abs_lt.mp hen).2
  linarith

private theorem eventually_translated_ratio_ge
    (ρ σ : ℕ → ℝ) (left θ : ℝ)
    (hbounded : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) ρ)
    (hliminf : left ≤ liminf ρ atTop) (hstrict : θ < left)
    (herror : Tendsto (fun n => σ n - ρ n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, θ ≤ σ n := by
  let τ := (θ + left) / 2
  have hθτ : θ < τ := by dsimp [τ]; linarith
  have hτleft : τ < left := by dsimp [τ]; linarith
  have hρ : ∀ᶠ n : ℕ in atTop, τ < ρ n :=
    eventually_lt_of_lt_liminf (lt_of_lt_of_le hτleft hliminf) hbounded
  have herr : ∀ᶠ n : ℕ in atTop, |σ n - ρ n| < τ - θ :=
    ((tendsto_zero_iff_abs_tendsto_zero _).1 herror).eventually
      (gt_mem_nhds (by linarith : (0 : ℝ) < τ - θ))
  filter_upwards [hρ, herr] with n hρn hen
  have := (abs_lt.mp hen).1
  linarith

/-- Uniform left passage bounds extend to every tail approaching a strict face interval;
see arXiv:1510.00859v2, Theorem 6.1, Step 1. -/
theorem ae_tail_passage_bounds_left_of_support_face
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmoment : ∃ p : ℝ, 2 < p ∧
      (∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂μ) < ∞)
    (hnonconstant : ¬ ∃ c : ℝ, ∀ᵐ t ∂μ, t = c)
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (hMarginal : P.map processEnvironment = environmentLaw μ)
    (hShift : ∀ z : Lattice, MeasurePreserving (processShift z) P P)
    (B : Lattice → Lattice → ProcessSample → ℝ)
    (hB : isShiftCovariantCocycle P processShift B)
    (hInt : ∀ x y, Integrable (B x y) P)
    (hRec : recoversWeightMapAE P processEnvironment B)
    (g : Quadrant → ℝ) (hg : IsExpectedRateShape μ g)
    (η : InteriorDirection) (h : SupportTilt g)
    (hh : SupportsAt g η h.val)
    (hext : (∀ k : SupportTilt g,
      SupportsAt g η k.val → h.val.1 ≤ k.val.1) ∨
      (∀ k : SupportTilt g,
        SupportsAt g η k.val → k.val.1 ≤ h.val.1))
    (hMean : ∀ i : Fin 2,
      (∫ s, B 0 (finiteEdgeStep i) s ∂P) =
        -finiteTiltCoordinate h.val i)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hθface : ∀ ζ ∈ supportFace g h, θ < (ζ.val.1 : ℝ))
    (left right : InteriorDirection)
    (hrightθ : (right.val.1 : ℝ) < θ) :
    ∀ᵐ s ∂P, ∀ x : Lattice, ∀ v : ℕ → ℕ × ℕ,
      approachesFaceInterval v left right → ∀ i : Fin 2,
      ∃ (N : ℕ)
        (hreach : ∀ n : ℕ, N ≤ n →
          x ≤ latticeEndpoint (v n) ∧
            x + finiteEdgeStep i ≤ latticeEndpoint (v n)),
        ∀ n : {k : ℕ // N ≤ k},
          if i = 0 then
            B x (x + finiteEdgeStep i) s ≤
              passageDifferenceOnTail (processEnvironment s) x i v N hreach n
          else
            passageDifferenceOnTail (processEnvironment s) x i v N hreach n ≤
              B x (x + finiteEdgeStep i) s := by
  classical
  have hNative := ae_native_uniform_passage_difference_bounds_left_of_support_face
    μ hmoment hnonconstant P hMarginal hShift B hB hInt hRec
    g hg η h hh hext hMean θ hθ0 hθ1 hθface
  filter_upwards [hNative] with s hs
  intro x v hv i
  let d : ℕ → ℕ × ℕ := fun n =>
    ((((v n).1 : ℤ) - x.1).toNat, (((v n).2 : ℤ) - x.2).toNat)
  let ρ : ℕ → ℝ := fun n =>
    ((v n).1 : ℝ) / (((v n).1 + (v n).2 : ℕ) : ℝ)
  let σ : ℕ → ℝ := fun n =>
    ((d n).1 : ℝ) / (((d n).1 + (d n).2 : ℕ) : ℝ)
  have hTranslation :
      Tendsto (fun n => (d n).1 + (d n).2) atTop atTop ∧
        Tendsto (fun n => σ n - ρ n) atTop (𝓝 0) := by
    simpa only [d, σ, ρ] using
      approachesFaceInterval_translated_displacement_asymptotics v left right hv x
  have hBoundAbove : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) ρ :=
    isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun n => (endpoint_ratio_bounds v n).2)
  have hRatio : ∀ᶠ n : ℕ in atTop, σ n ≤ θ :=
    eventually_translated_ratio_le ρ σ (right.val.1 : ℝ) θ
      hBoundAbove hv.2.2 hrightθ hTranslation.2
  obtain ⟨M, hM⟩ := hs x
  obtain ⟨Nreach, hNreach⟩ :=
    eventually_reaches_of_approachesFaceInterval v left right hv x i
  have hLarge : ∀ᶠ n : ℕ in atTop, M ≤ (d n).1 + (d n).2 :=
    tendsto_atTop.1 hTranslation.1 M
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hLarge.and (hRatio.and (eventually_ge_atTop Nreach)))
  have hreach : ∀ n : ℕ, N ≤ n →
      x ≤ latticeEndpoint (v n) ∧
        x + finiteEdgeStep i ≤ latticeEndpoint (v n) := by
    intro n hn
    exact hNreach n (hN n hn).2.2
  refine ⟨N, hreach, ?_⟩
  intro n
  have hdata := hN n.val n.property
  have hresult := hM (d n.val) hdata.1 hdata.2.1
  fin_cases i
  · have hpos : 0 < (d n.val).1 := by
      have hneighbor := (hreach n.val n.property).2
      simp [finiteEdgeStep, latticeEndpoint, Prod.le_def, d] at hneighbor ⊢
      omega
    have hTail := passageDifferenceOnTail_eq_horizontal
      (processEnvironment s) x v N hreach n
    change passageDifferenceOnTail (processEnvironment s) x 0 v N hreach n =
      lastPassage (processEnvironment s) x (d n.val) -
        lastPassage (processEnvironment s) (x + (1, 0))
          ((d n.val).1 - 1, (d n.val).2) at hTail
    have hbound := hresult.2.1 hpos
    rw [← hTail] at hbound
    simpa [finiteEdgeStep] using hbound
  · have hpos : 0 < (d n.val).2 := by
      have hneighbor := (hreach n.val n.property).2
      simp [finiteEdgeStep, latticeEndpoint, Prod.le_def, d] at hneighbor ⊢
      omega
    have hTail := passageDifferenceOnTail_eq_vertical
      (processEnvironment s) x v N hreach n
    change passageDifferenceOnTail (processEnvironment s) x 1 v N hreach n =
      lastPassage (processEnvironment s) x (d n.val) -
        lastPassage (processEnvironment s) (x + (0, 1))
          ((d n.val).1, (d n.val).2 - 1) at hTail
    have hbound := hresult.2.2 hpos
    rw [← hTail] at hbound
    simpa [finiteEdgeStep] using hbound

/-- Uniform right passage bounds extend to every tail approaching a strict face interval;
see arXiv:1510.00859v2, Theorem 6.1, Step 1. -/
theorem ae_tail_passage_bounds_right_of_support_face
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmoment : ∃ p : ℝ, 2 < p ∧
      (∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂μ) < ∞)
    (hnonconstant : ¬ ∃ c : ℝ, ∀ᵐ t ∂μ, t = c)
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (hMarginal : P.map processEnvironment = environmentLaw μ)
    (hShift : ∀ z : Lattice, MeasurePreserving (processShift z) P P)
    (B : Lattice → Lattice → ProcessSample → ℝ)
    (hB : isShiftCovariantCocycle P processShift B)
    (hInt : ∀ x y, Integrable (B x y) P)
    (hRec : recoversWeightMapAE P processEnvironment B)
    (g : Quadrant → ℝ) (hg : IsExpectedRateShape μ g)
    (η : InteriorDirection) (h : SupportTilt g)
    (hh : SupportsAt g η h.val)
    (hext : (∀ k : SupportTilt g,
      SupportsAt g η k.val → h.val.1 ≤ k.val.1) ∨
      (∀ k : SupportTilt g,
        SupportsAt g η k.val → k.val.1 ≤ h.val.1))
    (hMean : ∀ i : Fin 2,
      (∫ s, B 0 (finiteEdgeStep i) s ∂P) =
        -finiteTiltCoordinate h.val i)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hθface : ∀ ζ ∈ supportFace g h, (ζ.val.1 : ℝ) < θ)
    (left right : InteriorDirection)
    (hθleft : θ < (left.val.1 : ℝ)) :
    ∀ᵐ s ∂P, ∀ x : Lattice, ∀ v : ℕ → ℕ × ℕ,
      approachesFaceInterval v left right → ∀ i : Fin 2,
      ∃ (N : ℕ)
        (hreach : ∀ n : ℕ, N ≤ n →
          x ≤ latticeEndpoint (v n) ∧
            x + finiteEdgeStep i ≤ latticeEndpoint (v n)),
        ∀ n : {k : ℕ // N ≤ k},
          if i = 0 then
            passageDifferenceOnTail (processEnvironment s) x i v N hreach n ≤
              B x (x + finiteEdgeStep i) s
          else
            B x (x + finiteEdgeStep i) s ≤
              passageDifferenceOnTail (processEnvironment s) x i v N hreach n := by
  classical
  have hNative := ae_native_uniform_passage_difference_bounds_right_of_support_face
    μ hmoment hnonconstant P hMarginal hShift B hB hInt hRec
    g hg η h hh hext hMean θ hθ0 hθ1 hθface
  filter_upwards [hNative] with s hs
  intro x v hv i
  let d : ℕ → ℕ × ℕ := fun n =>
    ((((v n).1 : ℤ) - x.1).toNat, (((v n).2 : ℤ) - x.2).toNat)
  let ρ : ℕ → ℝ := fun n =>
    ((v n).1 : ℝ) / (((v n).1 + (v n).2 : ℕ) : ℝ)
  let σ : ℕ → ℝ := fun n =>
    ((d n).1 : ℝ) / (((d n).1 + (d n).2 : ℕ) : ℝ)
  have hTranslation :
      Tendsto (fun n => (d n).1 + (d n).2) atTop atTop ∧
        Tendsto (fun n => σ n - ρ n) atTop (𝓝 0) := by
    simpa only [d, σ, ρ] using
      approachesFaceInterval_translated_displacement_asymptotics v left right hv x
  have hBoundBelow : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) ρ :=
    isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun n => (endpoint_ratio_bounds v n).1)
  have hRatio : ∀ᶠ n : ℕ in atTop, θ ≤ σ n :=
    eventually_translated_ratio_ge ρ σ (left.val.1 : ℝ) θ
      hBoundBelow hv.2.1 hθleft hTranslation.2
  obtain ⟨M, hM⟩ := hs x
  obtain ⟨Nreach, hNreach⟩ :=
    eventually_reaches_of_approachesFaceInterval v left right hv x i
  have hLarge : ∀ᶠ n : ℕ in atTop, M ≤ (d n).1 + (d n).2 :=
    tendsto_atTop.1 hTranslation.1 M
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hLarge.and (hRatio.and (eventually_ge_atTop Nreach)))
  have hreach : ∀ n : ℕ, N ≤ n →
      x ≤ latticeEndpoint (v n) ∧
        x + finiteEdgeStep i ≤ latticeEndpoint (v n) := by
    intro n hn
    exact hNreach n (hN n hn).2.2
  refine ⟨N, hreach, ?_⟩
  intro n
  have hdata := hN n.val n.property
  have hresult := hM (d n.val) hdata.1 hdata.2.1
  fin_cases i
  · have hpos : 0 < (d n.val).1 := by
      have hneighbor := (hreach n.val n.property).2
      simp [finiteEdgeStep, latticeEndpoint, Prod.le_def, d] at hneighbor ⊢
      omega
    have hTail := passageDifferenceOnTail_eq_horizontal
      (processEnvironment s) x v N hreach n
    change passageDifferenceOnTail (processEnvironment s) x 0 v N hreach n =
      lastPassage (processEnvironment s) x (d n.val) -
        lastPassage (processEnvironment s) (x + (1, 0))
          ((d n.val).1 - 1, (d n.val).2) at hTail
    have hbound := hresult.2.1 hpos
    rw [← hTail] at hbound
    simpa [finiteEdgeStep] using hbound
  · have hpos : 0 < (d n.val).2 := by
      have hneighbor := (hreach n.val n.property).2
      simp [finiteEdgeStep, latticeEndpoint, Prod.le_def, d] at hneighbor ⊢
      omega
    have hTail := passageDifferenceOnTail_eq_vertical
      (processEnvironment s) x v N hreach n
    change passageDifferenceOnTail (processEnvironment s) x 1 v N hreach n =
      lastPassage (processEnvironment s) x (d n.val) -
        lastPassage (processEnvironment s) (x + (0, 1))
          ((d n.val).1, (d n.val).2 - 1) at hTail
    have hbound := hresult.2.2 hpos
    rw [← hTail] at hbound
    simpa [finiteEdgeStep] using hbound

end LPP.Busemann

end
