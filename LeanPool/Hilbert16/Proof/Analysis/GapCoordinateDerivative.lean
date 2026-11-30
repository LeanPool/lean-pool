/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The derivative of a gap under a common coordinate change

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 239–250,
and §2.4, lines 269–280; `coord/PROOF_ROUTE.md`, Section 2, items 3–5.
DAG node: `G11E_GapCoordinateDerivative`.

This is the calculus identification between two coordinates of the same geometric
gap. The construction of the branch hits and their common section transition is
separate. At a coincident reference hit the explicit parameter derivatives cancel.
The remaining scalar factor can have either sign. The calculation applies to any
real normed parameter space; finite-dimensionality is unnecessary.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Hilbert16

universe u v

/-- A common jointly C¹ coordinate change multiplies each gap-derivative row by
its scalar coordinate derivative at a coincident reference hit.

Source: §2.3, lines 239–250, and §2.4, lines 269–280, of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`; DAG
`G11E_GapCoordinateDerivative`. This expands the source's omitted coordinate
identification; it assumes neither a Melnikov formula nor a full-rank Jacobian.

The conclusions include genuine Fréchet derivative certificates for the old and
new vector gaps. The local-inverse clause only needs a differentiable local left
inverse, written as an eventual identity on an ambient neighborhood. A common
center can depend on both the edge and all parameters and need not be smooth,
since its cancellation is an identity of functions.

The final clause restricts parameters by `q ↦ p₀ + A q` and relabels both edges
and their parameter coordinates by `π`. Here `q` is the displacement from the
reference parameter. For `Q = (E → ℝ) × ℝ`, take `A` to be the first-factor
inclusion: `p₀ + A q = (q₀ + q, τ₀)`. This gives the fixed-τ Jacobian at `q₀`;
in the host application `p₀ = (0,0)`. The identity permutation gives the
unpermuted formula. No injectivity of `A`, nonempty index type, or positivity of
the scalar factor is required. No equality of nonlinear gap maps is asserted.

Proof (to be formalized in stage 3):

1. Fix an edge `e`. C¹ germs supply derivatives `U = Du(p₀)`, `V = Dv(p₀)`
   and `L = DH(p₀,r)`. The product rule with the identity gives derivatives
   `h ↦ (h,U h)` and `h ↦ (h,V h)` of the two graph maps. Their values at `p₀`
   are both `(p₀,r)`, by `hu₀` and `hv₀`.
2. Apply the Fréchet chain rule to both graphs and subtract. The derivative of
   the new scalar gap applied to `h` is
   `L(h,U h) - L(h,V h) = L(0,(U-V)h)`. The parameter contribution cancels
   because the same linear map `L` occurs in both terms. The old scalar gap
   has derivative `U-V` by the subtraction rule.
3. The curve `t ↦ (p₀,t)` has derivative `t ↦ (0,t)`, by the constant and
   identity product rules. Composing with `H` shows that the ordinary scalar
   derivative in the statement is `a = L(0,1)`. Linearity gives
   `L(0,d) = d * L(0,1) = a*d`. Extensionality therefore identifies the new
   scalar gap derivative with `a • (U-V)`. Use uniqueness to identify these
   certificates with `fderiv`. Assemble the component certificates with the
   finite-product derivative theorem to get both vector certificates.
4. If `K(H(p₀,t)) = t` near `r` and `K` is differentiable at `H(p₀,r)`, the
   chain rule differentiates this composition. Neighborhood congruence and the
   identity-map derivative show that its derivative is the identity. Evaluating
   at `1` gives `DK(H(p₀,r))(a) = 1`. Thus `a=0` would imply `0=1`.
5. At every parameter, `(u-c)-(v-c)=u-v`, and also
   `(H(p,u)-c)-(H(p,v)-c)=H(p,u)-H(p,v)`. This uses only additive algebra;
   no derivative of `c` is taken.
6. The affine restriction `q ↦ p₀ + A q` has derivative `A`, by the constant,
   linear-map and addition rules. It sends zero to `p₀`. Compose each scalar
   derivative with `A`, then assemble the vector derivatives. This justifies
   the actual derivatives of `oldGap` and the restricted new gap at zero.
7. The map `Rπ(q)(e)=q(π.symm e)` is continuous linear, obtained by assembling
   the coordinate projections. Its derivative is itself, and it sends the
   new basis vector `Pi.single l 1` to `Pi.single (π l) 1`, by bijectivity of
   `π`. Compose step 6 with `Rπ`, and relabel output row `k` as `π k`. The
   finite-product rule gives the `newGap` certificate. Evaluating its derivative
   on that basis vector gives exactly the displayed simultaneous row/column
   formula, with the factor attached to the row alone.
-/
theorem gapCoordinateDerivative
    {Q : Type u} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {E : Type v} [Finite E] [DecidableEq E]
    (p₀ : Q) (u v : E → Q → ℝ) (r : E → ℝ) (H : E → Q × ℝ → ℝ)
    (hu : ∀ e, ContDiffAt ℝ 1 (u e) p₀)
    (hv : ∀ e, ContDiffAt ℝ 1 (v e) p₀)
    (hu₀ : ∀ e, u e p₀ = r e) (hv₀ : ∀ e, v e p₀ = r e)
    (hH : ∀ e, ContDiffAt ℝ 1 (H e) (p₀, r e)) :
    let δ : Q → E → ℝ := fun p e ↦ u e p - v e p
    let Δ : Q → E → ℝ := fun p e ↦ H e (p, u e p) - H e (p, v e p)
    let a : E → ℝ := fun e ↦ deriv (fun t : ℝ ↦ H e (p₀, t)) (r e)
    HasFDerivAt δ (fderiv ℝ δ p₀) p₀ ∧
    HasFDerivAt Δ
      (ContinuousLinearMap.pi (fun e ↦ a e • fderiv ℝ (fun p ↦ δ p e) p₀)) p₀ ∧
    (∀ e, fderiv ℝ (fun p ↦ Δ p e) p₀ = a e • fderiv ℝ (fun p ↦ δ p e) p₀) ∧
    (∀ e (K : ℝ → ℝ), DifferentiableAt ℝ K (H e (p₀, r e)) →
      (∀ᶠ t in 𝓝 (r e), K (H e (p₀, t)) = t) → a e ≠ 0) ∧
    (∀ (c : E → Q → ℝ) (p : Q) (e : E),
      (u e p - c e p) - (v e p - c e p) = δ p e ∧
      (H e (p, u e p) - c e p) - (H e (p, v e p) - c e p) = Δ p e) ∧
    (∀ {F : Type v} [Fintype F] [DecidableEq F] (π : F ≃ E)
        (A : (E → ℝ) →L[ℝ] Q),
      let oldGap : (E → ℝ) → E → ℝ := fun q ↦ δ (p₀ + A q)
      let newGap : (F → ℝ) → F → ℝ :=
        fun q k ↦ Δ (p₀ + A (fun e ↦ q (π.symm e))) (π k)
      HasFDerivAt oldGap (fderiv ℝ oldGap 0) 0 ∧
      HasFDerivAt newGap (fderiv ℝ newGap 0) 0 ∧
      ∀ k l, fderiv ℝ newGap 0 (Pi.single l 1) k =
        a (π k) * fderiv ℝ oldGap 0 (Pi.single (π l) 1) (π k)) := by
  dsimp only
  let := Fintype.ofFinite E
  let U : E → Q →L[ℝ] ℝ := fun e ↦ fderiv ℝ (u e) p₀
  let V : E → Q →L[ℝ] ℝ := fun e ↦ fderiv ℝ (v e) p₀
  let L : E → (Q × ℝ) →L[ℝ] ℝ := fun e ↦ fderiv ℝ (H e) (p₀, r e)
  let a : E → ℝ := fun e ↦ deriv (fun t : ℝ ↦ H e (p₀, t)) (r e)
  have hU (e : E) : HasFDerivAt (u e) (U e) p₀ :=
    (hu e).differentiableAt_one.hasFDerivAt
  have hV (e : E) : HasFDerivAt (v e) (V e) p₀ :=
    (hv e).differentiableAt_one.hasFDerivAt
  have hL (e : E) : HasFDerivAt (H e) (L e) (p₀, r e) :=
    (hH e).differentiableAt_one.hasFDerivAt
  have hδ (e : E) : HasFDerivAt (fun p ↦ u e p - v e p) (U e - V e) p₀ :=
    (hU e).sub (hV e)
  have hvertical (e : E) : HasFDerivAt (fun t : ℝ ↦ H e (p₀, t))
      ((L e).comp (ContinuousLinearMap.inr ℝ Q ℝ)) (r e) :=
    (hL e).comp (r e) (hasFDerivAt_prodMk_right p₀ (r e))
  have ha (e : E) : a e = L e (0, 1) := by
    change fderiv ℝ (fun t : ℝ ↦ H e (p₀, t)) (r e) 1 = _
    rw [(hvertical e).fderiv]
    rfl
  have hgraphU (e : E) : HasFDerivAt (fun p ↦ H e (p, u e p))
      ((L e).comp ((ContinuousLinearMap.id ℝ Q).prod (U e))) p₀ := by
    have h := hL e
    rw [← hu₀ e] at h
    exact h.comp p₀ ((hasFDerivAt_id p₀).prodMk (hU e))
  have hgraphV (e : E) : HasFDerivAt (fun p ↦ H e (p, v e p))
      ((L e).comp ((ContinuousLinearMap.id ℝ Q).prod (V e))) p₀ := by
    have h := hL e
    rw [← hv₀ e] at h
    exact h.comp p₀ ((hasFDerivAt_id p₀).prodMk (hV e))
  have hcancel (e : E) :
      (L e).comp ((ContinuousLinearMap.id ℝ Q).prod (U e)) -
        (L e).comp ((ContinuousLinearMap.id ℝ Q).prod (V e)) =
      a e • (U e - V e) := by
    ext h
    change L e (h, U e h) - L e (h, V e h) = a e * (U e h - V e h)
    have hvec : ((h, U e h) - (h, V e h) : Q × ℝ) =
        (U e h - V e h) • (0, 1) := by
      ext <;> simp
    rw [← map_sub, hvec, map_smul, ha e]
    simp only [smul_eq_mul, mul_comm]
  have hΔ (e : E) : HasFDerivAt (fun p ↦ H e (p, u e p) - H e (p, v e p))
      (a e • (U e - V e)) p₀ := by
    rw [← hcancel e]
    exact (hgraphU e).sub (hgraphV e)
  have hrow (e : E) : HasFDerivAt (fun p ↦ H e (p, u e p) - H e (p, v e p))
      (a e • fderiv ℝ (fun p ↦ u e p - v e p) p₀) p₀ := by
    rw [(hδ e).fderiv]
    exact hΔ e
  refine ⟨(hasFDerivAt_pi.mpr hδ).differentiableAt.hasFDerivAt,
    hasFDerivAt_pi.mpr hrow, fun e ↦ (hrow e).fderiv, ?_, ?_, ?_⟩
  · intro e K hK hinv
    have hc := hK.hasFDerivAt.comp (r e) (hvertical e)
    have hi : HasFDerivAt (fun t : ℝ ↦ K (H e (p₀, t)))
        (ContinuousLinearMap.id ℝ ℝ) (r e) :=
      (hasFDerivAt_id (r e)).congr_of_eventuallyEq hinv
    have hone := congrArg (fun B : ℝ →L[ℝ] ℝ ↦ B 1) (hc.unique hi)
    change fderiv ℝ K (H e (p₀, r e)) (L e (0, 1)) = 1 at hone
    intro hz
    change a e = 0 at hz
    rw [← ha e, hz, map_zero] at hone
    exact zero_ne_one hone
  · intro c p e
    exact ⟨sub_sub_sub_cancel_right _ _ _, sub_sub_sub_cancel_right _ _ _⟩
  · intro F _ _ π A
    let R : (F → ℝ) →L[ℝ] (E → ℝ) :=
      ContinuousLinearMap.pi (fun e ↦ ContinuousLinearMap.proj (π.symm e))
    have hA : HasFDerivAt (fun q : E → ℝ ↦ p₀ + A q) A 0 := by
      have hlinear : HasFDerivAt (⇑A) A (0 : E → ℝ) := A.hasFDerivAt
      exact HasFDerivAt.const_add p₀ hlinear
    have hAR : HasFDerivAt (fun q : F → ℝ ↦ p₀ + A (R q)) (A.comp R) 0 := by
      have hlinear : HasFDerivAt (⇑(A.comp R)) (A.comp R) (0 : F → ℝ) :=
        (A.comp R).hasFDerivAt
      exact HasFDerivAt.const_add p₀ hlinear
    have hOld (e : E) : HasFDerivAt (fun q : E → ℝ ↦
        u e (p₀ + A q) - v e (p₀ + A q)) ((U e - V e).comp A) 0 := by
      have hb : HasFDerivAt (fun p ↦ u e p - v e p) (U e - V e) (p₀ + A 0) := by
        simpa only [map_zero, add_zero] using hδ e
      exact hb.comp (0 : E → ℝ) hA
    have hNew (k : F) : HasFDerivAt (fun q : F → ℝ ↦
        H (π k) (p₀ + A (R q), u (π k) (p₀ + A (R q))) -
          H (π k) (p₀ + A (R q), v (π k) (p₀ + A (R q))))
        ((a (π k) • (U (π k) - V (π k))).comp (A.comp R)) 0 := by
      have hb : HasFDerivAt (fun p ↦ H (π k) (p, u (π k) p) - H (π k) (p, v (π k) p))
          (a (π k) • (U (π k) - V (π k))) (p₀ + A (R 0)) := by
        simpa only [map_zero, add_zero] using hΔ (π k)
      exact hb.comp (0 : F → ℝ) hAR
    have hOldVec := hasFDerivAt_pi.mpr hOld
    have hNewVec := hasFDerivAt_pi.mpr hNew
    refine ⟨hOldVec.differentiableAt.hasFDerivAt,
      hNewVec.differentiableAt.hasFDerivAt, ?_⟩
    intro k l
    have hsingle : R (Pi.single l (1 : ℝ)) = Pi.single (π l) 1 := by
      ext e
      by_cases he : e = π l
      · subst e
        simp [R]
      · have hne : π.symm e ≠ l := by
          intro hh
          exact he ((π.apply_symm_apply e).symm.trans (congrArg π hh))
        simp [R, he, hne]
    rw [hOldVec.fderiv]
    calc
      _ = ((a (π k) • (U (π k) - V (π k))).comp (A.comp R)) (Pi.single l 1) :=
        congrArg (fun B : (F → ℝ) →L[ℝ] (F → ℝ) ↦ B (Pi.single l 1) k) hNewVec.fderiv
      _ = _ := by
        change a (π k) * ((U (π k) - V (π k)) (A (R (Pi.single l 1)))) =
          a (π k) * ((U (π k) - V (π k)) (A (Pi.single (π l) 1)))
        rw [hsingle]

end Hilbert16
