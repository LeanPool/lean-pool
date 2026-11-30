/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import LeanPool.Hilbert16.Proof.Analysis.CompactPathFrechetRemainder
public import LeanPool.Hilbert16.Proof.Analysis.BoundedCoefficientOperator

/-!
# Finite-order smoothness of compact-coefficient superposition

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–267;
`G09A2B1B_CompactCoefficientSuperposition`, steps 3–6. This supplies the finite-order
induction in the Banach sup norm on the selected invariant-manifold route.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff

namespace Hilbert16

universe u v w

/-- Finite-order superposition regularity for an arbitrary lift with the prescribed values.

Source: compact-coefficient superposition, steps 3–5, expanding §2.4, lines 265–267.
Induct on the order, generalizing the Banach codomain. At order zero use the continuous
lift and pointwise uniqueness. For the successor, lift the partial derivative coefficient
DG composed with the injection (h,w)↦((h,w),0). Apply the induction hypothesis to that
operator-valued coefficient and compose with the bounded coefficient operator. The uniform
Fréchet remainder criterion identifies this smooth candidate with the derivative. The open-set
successor criterion finishes. All codomains in this induction lie in a universe containing Q
and E, so replacing F by (Q×E)→L[R]F does not change that universe. This is a universe bookkeeping
restriction only; the smooth theorem below applies to arbitrary codomain universes.
-/
theorem compactSuperposition_contDiffOn_nat
    {T : Type*} {Q : Type u} {E : Type v} {F : Type (max u v w)}
    [TopologicalSpace T]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (V : Set Q) (hV : IsOpen V) (theta : T → ℝ) (htheta : Continuous theta)
    (hrange : ∀ t, 0 ≤ theta t ∧ theta t ≤ 1) (n : ℕ)
    (G : (Q × E) × ℝ → F)
    (hG : ContDiffOn ℝ n G ((V ×ˢ univ) ×ˢ univ))
    (N : Q × BoundedContinuousFunction T E → BoundedContinuousFunction T F)
    (hN : ∀ p ∈ V, ∀ y t, N (p, y) t = G ((p, y t), theta t)) :
    ContDiffOn ℝ n N (V ×ˢ univ) := by
  induction n generalizing F with
  | zero =>
      obtain ⟨N0, h0, hc, _⟩ :=
        continuousCompactSuperposition V hV theta htheta hrange G hG.continuousOn
      apply contDiffOn_zero.mpr
      apply hc.congr
      intro z hz
      apply BoundedContinuousFunction.ext
      intro t
      exact (hN z.1 hz.1 z.2 t).trans (h0 z.1 hz.1 z.2 t).symm
  | succ n ih =>
      let I : (Q × E) →L[ℝ] ((Q × E) × ℝ) := ContinuousLinearMap.inl ℝ _ _
      let A : (Q × E) × ℝ → (Q × E) →L[ℝ] F :=
        fun z ↦ (fderiv ℝ G z).comp I
      have hU : IsOpen ((V ×ˢ (univ : Set E)) ×ˢ (univ : Set ℝ)) :=
        (hV.prod isOpen_univ).prod isOpen_univ
      have hA : ContDiffOn ℝ n A ((V ×ˢ univ) ×ˢ univ) :=
        (hG.fderiv_of_isOpen hU (by simp)).clm_comp contDiffOn_const
      obtain ⟨NA, hNA, _, _⟩ :=
        continuousCompactSuperposition V hV theta htheta hrange A hA.continuousOn
      obtain ⟨L, hL, _⟩ := boundedCoefficientOperator (T := T) (Q := Q) (E := E) (F := F)
      have hd (z : Q × BoundedContinuousFunction T E) (hz : z.1 ∈ V) :
          HasFDerivAt N (L (NA z)) z := by
        apply compactPath_hasFDerivAt V hV theta hrange G (hG.of_le (by simp)) N hN z hz
        intro a t
        rw [hL, hNA z.1 hz z.2 t]
        rfl
      have hs : ContDiffOn ℝ n (fun z ↦ L (NA z)) (V ×ˢ univ) :=
        L.contDiff.comp_contDiffOn (ih A hA NA hNA)
      rw [show (↑(n + 1) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp]
      apply (contDiffOn_succ_iff_fderiv_of_isOpen (hV.prod isOpen_univ)).2
      refine ⟨fun z hz ↦ (hd z hz.1).differentiableAt.differentiableWithinAt, ?_, ?_⟩
      · simp
      · exact hs.congr (fun z hz ↦ (hd z hz.1).fderiv)

end Hilbert16
