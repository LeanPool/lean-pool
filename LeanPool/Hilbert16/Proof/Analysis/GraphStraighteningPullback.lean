/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The explicit field calculation for graph straightening

Source: the coordinate calculation expanding §2.4, proof of `lem:dulac`, lines 265–267
of `literature/source/Hilbert16_PowerLowerBound_Proof.tex` and `coord/PROOF_ROUTE.md` §2.4.
The chart existence is separate; this lemma verifies every assertion about the pulled-back field.
-/

@[expose] public section

noncomputable section
open Set
open scoped Topology ContDiff

namespace Hilbert16

/-- On a common chart domain, the explicit inverse-matrix pullback is smooth, tangent to
both axes, conjugate to the original field, and has the same linearization at the equilibrium.

Proof: compose the field with the chart and divide the two inverse-matrix numerators by
the nonzero determinant. Multiplying back gives conjugacy. The graph tangency identities
make the transverse numerators vanish. At zero the graph slopes and the field vanish, so
the product rule cancels every derivative of a coordinate factor; the chain rule leaves
exactly the original field derivative. Source: §2.4 of the source, graph-straightening
expansion G09A3, steps 6–8.
-/
theorem graphStraighteningPullback {m : ℕ}
    (V : Set (Fin m → ℝ)) (hV : IsOpen V) (r R : ℝ) (hr : 0 < r) (hrR : r < R)
    (Ω : Set ((Fin m → ℝ) × (ℝ × ℝ))) (hΩ : IsOpen Ω)
    (Y : (Fin m → ℝ) → (ℝ × ℝ) → (ℝ × ℝ))
    (hY : ContDiffOn ℝ ∞ (fun q ↦ Y q.1 q.2) Ω)
    (hYzero : ∀ p ∈ V, Y p 0 = 0)
    (mu lam : (Fin m → ℝ) → ℝ)
    (hlinear : ∀ p ∈ V, ∀ z : ℝ × ℝ,
      fderiv ℝ (Y p) 0 z = (-mu p * z.1, lam p * z.2))
    (hs hu : (Fin m → ℝ) → ℝ → ℝ)
    (hjets : ∀ p ∈ V,
      hs p 0 = 0 ∧ hu p 0 = 0 ∧ deriv (hs p) 0 = 0 ∧ deriv (hu p) 0 = 0)
    (htangent : ∀ p ∈ V, ∀ t ∈ Ioo (-R) R,
      (Y p (t, hs p t)).2 = deriv (hs p) t * (Y p (t, hs p t)).1 ∧
      (Y p (hu p t, t)).1 = deriv (hu p) t * (Y p (hu p t, t)).2) :
    let K : (Fin m → ℝ) → (ℝ × ℝ) → (ℝ × ℝ) :=
      fun p z ↦ (z.1 + hu p z.2, z.2 + hs p z.1)
    let a : (Fin m → ℝ) → (ℝ × ℝ) → ℝ := fun p z ↦ deriv (hu p) z.2
    let b : (Fin m → ℝ) → (ℝ × ℝ) → ℝ := fun p z ↦ deriv (hs p) z.1
    let d : (Fin m → ℝ) → (ℝ × ℝ) → ℝ := fun p z ↦ 1 - a p z * b p z
    let Z : (Fin m → ℝ) → (ℝ × ℝ) → (ℝ × ℝ) := fun p z ↦
      (((Y p (K p z)).1 - a p z * (Y p (K p z)).2) / d p z,
        ((Y p (K p z)).2 - b p z * (Y p (K p z)).1) / d p z)
    let I := Ioo (-r) r
    let B := I ×ˢ I
    (∀ p ∈ V, ∀ z ∈ B, (p, K p z) ∈ Ω ∧ (1 : ℝ) / 2 < d p z) →
    ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ K q.1 q.2) (V ×ˢ B) →
    ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ a q.1 q.2) (V ×ˢ B) →
    ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ b q.1 q.2) (V ×ˢ B) →
    (∀ p ∈ V, ∀ z ∈ B, ∃ A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      HasFDerivAt (K p) (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z ∧
        ∀ w, A w = (w.1 + a p z * w.2, b p z * w.1 + w.2)) →
    ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ Z q.1 q.2) (V ×ˢ B) ∧
      (∀ p ∈ V, K p 0 = 0 ∧ Z p 0 = 0 ∧
        fderiv ℝ (K p) 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ)) ∧
      (∀ p ∈ V, ∀ t ∈ I,
        K p (t, 0) = (t, hs p t) ∧ K p (0, t) = (hu p t, t) ∧
        (Z p (0, t)).1 = 0 ∧ (Z p (t, 0)).2 = 0) ∧
      (∀ p ∈ V, ∀ z ∈ B, ∃ A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
        HasFDerivAt (K p) (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z ∧
        Z p z = A.symm (Y p (K p z))) ∧
      (∀ p ∈ V, ∀ z ∈ B, fderiv ℝ (K p) z (Z p z) = Y p (K p z)) ∧
      (∀ p ∈ V, ∀ z : ℝ × ℝ,
        fderiv ℝ (Z p) 0 z = (-mu p * z.1, lam p * z.2)) := by
  intro K a b d Z I B hdomain hK ha hb hA
  have hB : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hVB : IsOpen (V ×ˢ B) := hV.prod hB
  have h0B : (0 : ℝ × ℝ) ∈ B := ⟨⟨neg_lt_zero.mpr hr, hr⟩, ⟨neg_lt_zero.mpr hr, hr⟩⟩
  have hd : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ d q.1 q.2)
      (V ×ˢ B) := contDiffOn_const.sub (ha.mul hb)
  have hdne : ∀ q ∈ V ×ˢ B, d q.1 q.2 ≠ 0 := by
    intro q hq
    have := (hdomain q.1 hq.1 q.2 hq.2).2
    linarith
  have hW : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ Y q.1 (K q.1 q.2))
      (V ×ˢ B) := hY.comp (contDiffOn_fst.prodMk hK)
        (fun q hq ↦ (hdomain q.1 hq.1 q.2 hq.2).1)
  have hZ : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ Z q.1 q.2)
      (V ×ˢ B) := ((hW.fst.sub (ha.mul hW.snd)).div hd hdne).prodMk
        ((hW.snd.sub (hb.mul hW.fst)).div hd hdne)
  have hzeros : ∀ p ∈ V, K p 0 = 0 ∧ Z p 0 = 0 ∧
      fderiv ℝ (K p) 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    intro p hp
    obtain ⟨hs0, hu0, hs'0, hu'0⟩ := hjets p hp
    have hK0 : K p 0 = 0 := by simp [K, hs0, hu0]
    refine ⟨hK0, ?_, ?_⟩
    · simp [Z, hK0, hYzero p hp]
    · obtain ⟨A, hAd, hAw⟩ := hA p hp 0 h0B
      rw [hAd.fderiv]
      ext <;> simp [hAw, a, b, hs'0, hu'0]
  have hconj : ∀ p ∈ V, ∀ z ∈ B, ∀ A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      (∀ w, A w = (w.1 + a p z * w.2, b p z * w.1 + w.2)) →
      A (Z p z) = Y p (K p z) := by
    intro p hp z hz A hAw
    have hn := hdne (p, z) ⟨hp, hz⟩
    rw [hAw]
    dsimp only [Z]
    apply Prod.ext <;> dsimp only
    · field_simp
      dsimp only [d]
      ring
    · field_simp
      dsimp only [d]
      ring
  refine ⟨hZ, hzeros, ?_, ?_, ?_, ?_⟩
  · intro p hp t ht
    have htR : t ∈ Ioo (-R) R := ⟨lt_trans (neg_lt_neg hrR) ht.1, lt_trans ht.2 hrR⟩
    obtain ⟨hst, hut⟩ := htangent p hp t htR
    obtain ⟨hs0, hu0, _, _⟩ := hjets p hp
    have hKs : K p (t, 0) = (t, hs p t) := by simp [K, hu0]
    have hKu : K p (0, t) = (hu p t, t) := by simp [K, hs0]
    exact ⟨hKs, hKu, by simp [Z, hKu, a, hut], by simp [Z, hKs, b, hst]⟩
  · intro p hp z hz
    obtain ⟨A, hAd, hAw⟩ := hA p hp z hz
    refine ⟨A, hAd, A.injective ?_⟩
    simpa using hconj p hp z hz A hAw
  · intro p hp z hz
    obtain ⟨A, hAd, hAw⟩ := hA p hp z hz
    rw [hAd.fderiv]
    exact hconj p hp z hz A hAw
  · intro p hp z
    obtain ⟨hK0, hZ0, hKd0⟩ := hzeros p hp
    obtain ⟨hs0, hu0, hs'0, hu'0⟩ := hjets p hp
    have ha0 : a p 0 = 0 := hu'0
    have hb0 : b p 0 = 0 := hs'0
    have hd0 : d p 0 = 1 := by simp [d, ha0, hb0]
    have hKp := (hK.contDiffAt (hVB.mem_nhds ⟨hp, h0B⟩)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)
    have hYp : DifferentiableAt ℝ (Y p) 0 := by
      have hmem : (p, (0 : ℝ × ℝ)) ∈ Ω := by
        simpa [hK0] using (hdomain p hp 0 h0B).1
      exact ((hY.contDiffAt (hΩ.mem_nhds hmem)).comp 0
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hKder : HasFDerivAt (K p) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
      rw [← hKd0]
      exact (hKp.differentiableAt (by simp)).hasFDerivAt
    have hWder : HasFDerivAt (fun w ↦ Y p (K p w)) (fderiv ℝ (Y p) 0) 0 := by
      have hYder : HasFDerivAt (Y p) (fderiv ℝ (Y p) 0) (K p 0) := by
        rw [hK0]
        exact hYp.hasFDerivAt
      simpa [Function.comp_def] using (hYder.comp 0 hKder)
    have hader := (((ha.contDiffAt (hVB.mem_nhds ⟨hp, h0B⟩)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
    have hbder := (((hb.contDiffAt (hVB.mem_nhds ⟨hp, h0B⟩)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
    have hider := ((((hd.inv hdne).contDiffAt (hVB.mem_nhds ⟨hp, h0B⟩)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
    have hfirst := (hWder.fst.sub (hader.mul hWder.snd)).mul hider
    have hsecond := (hWder.snd.sub (hbder.mul hWder.fst)).mul hider
    have hZder := hfirst.prodMk hsecond
    have hZder' : HasFDerivAt (Z p) (fderiv ℝ (Y p) 0) 0 := by
      have heq : ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ (Y p) 0)).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ (Y p) 0)) =
          fderiv ℝ (Y p) 0 := by ext <;> rfl
      simpa [Z, div_eq_mul_inv, Function.comp_def, hK0, hYzero p hp, ha0, hb0, hd0,
        heq] using hZder
    rw [hZder'.fderiv]
    exact hlinear p hp z

end Hilbert16
