/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Algebra.Matrix.PlanarSaddleSpectralAlgebra
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Smooth frames for planar saddle operator families

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
proof of `lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2 item 4.
This isolates the parameter-dependent linear algebra used before affine pullback.
DAG node: `G09A1B_SmoothPlanarSaddleFrame`.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- A smooth planar operator family which is a saddle at one parameter has a smooth
local diagonalizing frame with smooth inverse and uniquely sign-labeled rates.

Source: §2.4, proof of `lem:dulac`, lines 265–267 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`; DAG
`G09A1B_SmoothPlanarSaddleFrame`. This is an expansion of the source's omitted
parameter preparation, using the same explicit spectral-projector route.

Proof: express `A(p)` as a two-by-two real matrix in fixed standard coordinates.
The columns of the base equivalence are independent nonzero eigenvectors of
opposite signs. The converse in `Matrix.planar_saddle_spectral_algebra` gives
negative determinant at the base point. Matrix entries are continuous linear
functions of the operator, so they are smooth; the determinant is a polynomial
in those entries. Restrict to its open negative locus containing the base point.
With `T=tr A` and `d=T²-4 det A`, set `mu=(sqrt d-T)/2`, `lam=(sqrt d+T)/2`.
The algebra theorem gives `d>0`, both rates positive, and the two projector
identities for `Ps=(lam I-A)/(mu+lam)` and `Pu=(A+mu I)/(mu+lam)`.
Smoothness of square root off zero and of reciprocal off zero makes the rates
and projectors smooth. Apply `Ps,Pu` to the two fixed base eigenvectors to form
the columns of a matrix `L`. The projectors fix those vectors at the base
point and map into their signed eigenspaces everywhere. Hence `L` is invertible
at the base point and satisfies `A L=L diag(-mu,lam)`. Restrict to the open set
where `det L≠0`. The explicit inverse is `(ad-bc)⁻¹ [[d,-b],[-c,a]]`; its entries
are smooth and multiplication verifies both inverse identities. In finite
dimension the fixed matrix-to-operator identification is a continuous linear
equivalence, so both operator families are smooth. Bundle the two inverse
operators as continuous linear equivalences on this open set and extend by the
identity outside it. Local smoothness is unaffected. Finally, the algebra
theorem's uniqueness clauses applied to any nonzero negative and positive
eigenvectors give equality with the constructed rates.

All assertions are local. No orthogonal frame, global eigenbundle triviality,
nonresonance, completeness of the parameter space or prechosen smooth family
of eigenvectors is assumed. Equal positive magnitudes are allowed because their
signed eigenvalues are distinct. -/
theorem smoothPlanarSaddleFrame
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (U : Set Q) (hU : IsOpen U) (p₀ : Q) (hp₀ : p₀ ∈ U)
    (A : Q → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (hA : ContDiffOn ℝ ∞ A U)
    (hsaddle : ∃ mu₀ lam₀ : ℝ, 0 < mu₀ ∧ 0 < lam₀ ∧
      ∃ L₀ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ∀ w : ℝ × ℝ,
        A p₀ (L₀ w) = L₀ (-mu₀ * w.1, lam₀ * w.2)) :
    ∃ (V : Set Q) (mu lam : Q → ℝ) (L : Q → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)),
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧
      ContDiffOn ℝ ∞ mu V ∧ ContDiffOn ℝ ∞ lam V ∧
      (∀ p ∈ V, 0 < mu p ∧ 0 < lam p) ∧
      ContDiffOn ℝ ∞ (fun p ↦ (L p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) V ∧
      ContDiffOn ℝ ∞ (fun p ↦ ((L p).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) V ∧
      (∀ p ∈ V, ∀ w, A p (L p w) = L p (-mu p * w.1, lam p * w.2)) ∧
      (∀ p ∈ V, ∀ mu' lam' : ℝ, 0 < mu' → 0 < lam' →
        ∀ s u : ℝ × ℝ, s ≠ 0 → u ≠ 0 →
          A p s = (-mu') • s → A p u = lam' • u → mu' = mu p ∧ lam' = lam p) := by
  classical
  obtain ⟨mu₀, lam₀, hmu₀, hlam₀, L₀, hL₀⟩ := hsaddle
  let e := (LinearEquiv.finTwoArrow ℝ ℝ).symm
  let M (p : Q) : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(A p (1, 0)).1, (A p (0, 1)).1;
       (A p (1, 0)).2, (A p (0, 1)).2]
  have hM (p : Q) (x : ℝ × ℝ) : (M p).mulVec (e x) = e (A p x) := by
    have hx : A p x = x.1 • A p (1, 0) + x.2 • A p (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    rw [hx]
    ext i
    fin_cases i <;> simp [M, e, LinearEquiv.finTwoArrow, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, mul_comm]
  let s₀ := L₀ (1, 0)
  let u₀ := L₀ (0, 1)
  have hs₀ : s₀ ≠ 0 := by simp [s₀]
  have hu₀ : u₀ ≠ 0 := by simp [u₀]
  have hes₀ : A p₀ s₀ = (-mu₀) • s₀ := by
    simpa [s₀, ← map_smul] using hL₀ (1, 0)
  have heu₀ : A p₀ u₀ = lam₀ • u₀ := by
    simpa [u₀, ← map_smul] using hL₀ (0, 1)
  have hdet₀ : (M p₀).det < 0 := by
    exact ((Matrix.planar_saddle_spectral_algebra (M p₀)).2 mu₀ lam₀ (e s₀) (e u₀)
      hmu₀ hlam₀ (by simpa using hs₀) (by simpa using hu₀)
      (by rw [hM, hes₀, map_smul]) (by rw [hM, heu₀, map_smul])).2.2.2
  let T (p : Q) := (M p).trace
  let delta (p : Q) := (M p).det
  let d (p : Q) := T p ^ 2 - 4 * delta p
  let mu (p : Q) := (Real.sqrt (d p) - T p) / 2
  let lam (p : Q) := (Real.sqrt (d p) + T p) / 2
  have ha := (hA.clm_apply (contDiffOn_const (c := (1, 0)))).fst
  have hb := (hA.clm_apply (contDiffOn_const (c := (0, 1)))).fst
  have hc := (hA.clm_apply (contDiffOn_const (c := (1, 0)))).snd
  have hd' := (hA.clm_apply (contDiffOn_const (c := (0, 1)))).snd
  have hT : ContDiffOn ℝ ∞ T U := by
    simpa [T, M, Matrix.trace, Fin.sum_univ_two] using ha.add hd'
  have hdelta : ContDiffOn ℝ ∞ delta U := by
    simpa [delta, M, Matrix.det_fin_two] using (ha.mul hd').sub (hb.mul hc)
  let W := U ∩ {p | delta p < 0}
  have hW : IsOpen W := hdelta.continuousOn.isOpen_inter_preimage hU isOpen_Iio
  have hpW : p₀ ∈ W := ⟨hp₀, hdet₀⟩
  have hWU : W ⊆ U := inter_subset_left
  have halg (p : Q) (hp : p ∈ W) :=
    (Matrix.planar_saddle_spectral_algebra (M p)).1 hp.2
  have hd : ContDiffOn ℝ ∞ d U := (hT.pow 2).sub (contDiffOn_const.mul hdelta)
  have hsqrt : ContDiffOn ℝ ∞ (fun p ↦ Real.sqrt (d p)) W :=
    (hd.mono hWU).sqrt (fun p hp ↦ ne_of_gt (halg p hp).1)
  have hmu : ContDiffOn ℝ ∞ mu W := (hsqrt.sub (hT.mono hWU)).div_const 2
  have hlam : ContDiffOn ℝ ∞ lam W := (hsqrt.add (hT.mono hWU)).div_const 2
  have hpos (p : Q) (hp : p ∈ W) : 0 < mu p ∧ 0 < lam p :=
    ⟨(halg p hp).2.1, (halg p hp).2.2.1⟩
  have hsum (p : Q) (hp : p ∈ W) : mu p + lam p ≠ 0 :=
    ne_of_gt (add_pos (hpos p hp).1 (hpos p hp).2)
  let Ps (p : Q) := (mu p + lam p)⁻¹ •
    (lam p • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M p)
  let Pu (p : Q) := (mu p + lam p)⁻¹ •
    (M p + mu p • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let S (p : Q) := (mu p + lam p)⁻¹ •
    (lam p • ContinuousLinearMap.id ℝ (ℝ × ℝ) - A p)
  let R (p : Q) := (mu p + lam p)⁻¹ •
    (A p + mu p • ContinuousLinearMap.id ℝ (ℝ × ℝ))
  have hS (p : Q) (x : ℝ × ℝ) : (Ps p).mulVec (e x) = e (S p x) := by
    simp [Ps, S, Matrix.smul_mulVec, Matrix.sub_mulVec, hM]
  have hR (p : Q) (x : ℝ × ℝ) : (Pu p).mulVec (e x) = e (R p x) := by
    simp [Pu, R, Matrix.smul_mulVec, Matrix.add_mulVec, hM]
  have hsmoothS : ContDiffOn ℝ ∞ S W :=
    ((hmu.add hlam).inv hsum).smul ((hlam.smul contDiffOn_const).sub (hA.mono hWU))
  have hsmoothR : ContDiffOn ℝ ∞ R W :=
    ((hmu.add hlam).inv hsum).smul ((hA.mono hWU).add (hmu.smul contDiffOn_const))
  have hspec (p : Q) (hp : p ∈ W) :
      (∀ x, A p (S p x) = (-mu p) • S p x) ∧
      (∀ x, A p (R p x) = lam p • R p x) ∧
      (∀ x, A p x = (-mu p) • x → S p x = x) ∧
      (∀ x, A p x = lam p • x → R p x = x) ∧
      (∀ (a : ℝ) (x : ℝ × ℝ), 0 < a → x ≠ 0 → A p x = (-a) • x → a = mu p) ∧
      (∀ (a : ℝ) (x : ℝ × ℝ), 0 < a → x ≠ 0 → A p x = a • x → a = lam p) := by
    rcases halg p hp with ⟨_, _, _, _, _, _, _, _, _, _, _, hAS, hAR,
      hfixS, hfixR, huniqS, huniqR⟩
    change M p * Ps p = (-mu p) • Ps p at hAS
    change M p * Pu p = lam p • Pu p at hAR
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      apply e.injective
      rw [← hM, ← hS, Matrix.mulVec_mulVec, hAS, Matrix.smul_mulVec, hS, map_smul]
    · intro x
      apply e.injective
      rw [← hM, ← hR, Matrix.mulVec_mulVec, hAR, Matrix.smul_mulVec, hR, map_smul]
    · intro x hx
      apply e.injective
      exact (hS p x).symm.trans (hfixS (e x) (by rw [hM, hx, map_smul]))
    · intro x hx
      apply e.injective
      exact (hR p x).symm.trans (hfixR (e x) (by rw [hM, hx, map_smul]))
    · intro a x ha hx he
      exact huniqS a (e x) ha (by simpa using hx) (by rw [hM, he, map_smul])
    · intro a x ha hx he
      exact huniqR a (e x) ha (by simpa using hx) (by rw [hM, he, map_smul])
  have hmu₀eq : mu₀ = mu p₀ := (hspec p₀ hpW).2.2.2.2.1 mu₀ s₀ hmu₀ hs₀ hes₀
  have hlam₀eq : lam₀ = lam p₀ := (hspec p₀ hpW).2.2.2.2.2 lam₀ u₀ hlam₀ hu₀ heu₀
  have hS₀ : S p₀ s₀ = s₀ := (hspec p₀ hpW).2.2.1 s₀ (hmu₀eq ▸ hes₀)
  have hR₀ : R p₀ u₀ = u₀ := (hspec p₀ hpW).2.2.2.1 u₀ (hlam₀eq ▸ heu₀)
  let B (p : Q) := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (S p s₀) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (R p u₀)
  have hB (p : Q) (x : ℝ × ℝ) : B p x = x.1 • S p s₀ + x.2 • R p u₀ := rfl
  have hsmoothB : ContDiffOn ℝ ∞ B W :=
    (contDiffOn_const.smulRight (hsmoothS.clm_apply contDiffOn_const)).add
      (contDiffOn_const.smulRight (hsmoothR.clm_apply contDiffOn_const))
  have hB₀ : B p₀ = (L₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [hB, hS₀, hR₀]
    change x.1 • L₀ (1, 0) + x.2 • L₀ (0, 1) = L₀ x
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  -- Mathlib supplies openness and smooth inversion of the operator frame directly;
  -- this implements the adjugate step without a second coordinate calculation.
  -- Completeness is needed only for the state space ℝ × ℝ, not the parameter space Q.
  let V := W ∩ {p | (B p).IsInvertible}
  have hV : IsOpen V := hsmoothB.continuousOn.isOpen_inter_preimage hW
    ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hpV : p₀ ∈ V := ⟨hpW, by
    change (B p₀).IsInvertible
    rw [hB₀]
    exact ContinuousLinearMap.isInvertible_equiv⟩
  have hVW : V ⊆ W := inter_subset_left
  let L (p : Q) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    if h : p ∈ V then h.2.choose else ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)
  have hLB (p : Q) (hp : p ∈ V) :
      (L p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = B p := by
    simpa only [L, dite_eq_left hp] using hp.2.choose_spec
  have hLB' (p : Q) (hp : p ∈ V) :
      ((L p).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = (B p).inverse := by
    rw [← hLB p hp, ContinuousLinearMap.inverse_equiv]
  refine ⟨V, mu, lam, L, hV, hpV, hVW.trans hWU, hmu.mono hVW, hlam.mono hVW,
    fun p hp ↦ hpos p hp.1, ?_, ?_, ?_, ?_⟩
  · exact (hsmoothB.mono hVW).congr hLB
  · have hinv : ContDiffOn ℝ ∞ (fun p ↦ (B p).inverse) V := by
      intro p hp
      exact hp.2.contDiffAt_map_inverse.comp_contDiffWithinAt p ((hsmoothB.mono hVW) p hp)
    exact hinv.congr hLB'
  · intro p hp w
    change A p ((L p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) w) =
      (L p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (-mu p * w.1, lam p * w.2)
    rw [hLB p hp, hB, hB, map_add, map_smul, map_smul,
      (hspec p hp.1).1, (hspec p hp.1).2.1]
    simp only [smul_smul]
    congr 1 <;> congr 1 <;> ring
  · intro p hp mu' lam' hmu' hlam' s u hs hu hes heu
    exact ⟨(hspec p hp.1).2.2.2.2.1 mu' s hmu' hs hes,
      (hspec p hp.1).2.2.2.2.2 lam' u hlam' hu heu⟩

end Hilbert16
