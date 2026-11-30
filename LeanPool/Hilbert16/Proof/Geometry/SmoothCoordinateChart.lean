/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import LeanPool.Hilbert16.Proof.Analysis.PlanarCovectorEquiv
public import Mathlib.Tactic.Linarith

/-!
# Smooth coordinates at a transverse intersection

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1,
Lemma `lem:geom` (4), line 193, with transversality from (3), lines 187–189.
DAG node: `G01Q_SmoothCoordinateChart`.

The coordinate map is the pair of the two vanishing functions on the ordinary
real pair space. The third function is only assumed continuous. A common open
square is used for the inverse chart and both coordinate curves. All inverses
of derivatives are inverses of actual continuous linear equivalences, whose
forward maps are explicitly identified with the coordinate Fréchet derivatives.

The local `let` bindings are concrete functions and curves, not new global
definitions. This module imports the Mathlib proof dependencies and introduces
one stage-2 theorem obligation. It does not import its geometric consumers.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

open Set
open scoped ContDiff

/-- Two smooth transverse factors define a smooth coordinate chart with a square
target, preserving a strictly negative third factor on its source.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1,
Lemma `lem:geom` (4), line 193; transverse intersections in (3), lines 187–189.
DAG node: `G01Q_SmoothCoordinateChart`.

Here `L z` is the actual derivative of the pair map, formed from the actual
derivatives of `F` and `G`. The existential `L₀` is its continuous linear
equivalence at `p`. At every source point an equivalence `A` with forward map
`L z` exists. At every target point the inverse derivative is exhibited as
`A.symm`, with `A` identified with `L` at the inverse point. The `HasFDerivAt`
conclusion in particular gives the equality for `fderiv` in the DAG statement.
No invertibility is asserted outside the source. All curve properties use the
open interval, including zero and excluding its two endpoints.

Proof (agent-written expansion of the source's omitted coordinate argument;
to be formalized in stage 3):

1. Put `Φ(z)=(F(z),G(z))`. The nodes `M_G01Q_PairContDiffOn` and
   `M_G01Q_PairFDeriv` give smoothness on `W` and derivative `L z` at every
   `z∈W`; openness converts the within-set regularity to ordinary regularity.
   Write `a=DF(z)[(1,0)]`, `b=DF(z)[(0,1)]`, `c=DG(z)[(1,0)]`,
   `d=DG(z)[(0,1)]`. Decomposing a vector in the coordinate basis gives
   `L z (x,y)=(a*x+b*y,c*x+d*y)` and `Δ z=a*d-b*c`.

2. Whenever `δ=Δ z≠0`, the map
   `J(u,v)=((d*u-b*v)/δ,(-c*u+a*v)/δ)` is linear. Multiplying out gives
   `L z (J(u,v))=(δ*u/δ,δ*v/δ)=(u,v)` and
   `J(L z (x,y))=(δ*x/δ,δ*y/δ)=(x,y)`. Thus these maps form a linear
   equivalence. Use `M_G11A_LinearEquivContinuous` on the finite-dimensional
   real pair space to obtain a continuous linear equivalence `A` with exactly
   these forward and inverse maps. In particular choose `L₀` this way at `p`.

3. `M_G01Q_ContinuousFDerivOn` gives continuity of `DF` and `DG` on `W`.
   Evaluation at fixed coordinate vectors is continuous, so products and
   subtraction give continuity of `Δ`. At `p` this is ordinary continuity
   because `W` is open. Together with continuity of `K`, choose an open
   neighborhood `W₁⊆W` of `p` on which
   `|K(z)-K(p)|<-K(p)/2` and `|Δ(z)-Δ(p)|<|Δ(p)|/2`.
   Then `K(z)<K(p)/2<0` and `|Δ(z)|>|Δ(p)|/2>0` throughout `W₁`.

4. Smoothness on `W` gives `ContDiffAt ℝ 1 Φ p`; step 1 identifies `L₀`
   as its derivative. The real pair space is complete. Apply
   `M_G11_C1InverseChartSource` to get an open partial homeomorphism `e₀`
   whose total forward function is `Φ` and whose source contains `p`.
   Its target contains `Φ(p)=0` by the two zero-value hypotheses.

5. Use `M_C09_OpenChartRestriction` to set `e₁=e₀.restrOpen W₁`.
   Its source contains `p` and its open target contains zero. Choose `ρ>0`
   with the ball of radius `ρ` about zero contained in that target. The real
   pair norm is `max(|u|,|v|)`, so this ball is `V=(-ρ,ρ)×(-ρ,ρ)`.
   Set `e=(e₁.symm.restrOpen V).symm`. Its target is exactly `V` and its
   source is `e₁.source∩e₁⁻¹(V)`, an open neighborhood of `p` in `W₁`.
   Restrictions preserve the total forward and inverse functions. Thus `e`
   agrees with `Φ`, sends `p` to zero, and retains both `K<0` and `Δ≠0`.

6. For `y∈e.target`, let `z=e.symm y∈e.source`. Step 2 gives an equivalence
   `A` with forward map `L z`. The forward chart is smooth at `z` with
   derivative `A`. Apply `M_G11A_SmoothInverseChart` at each such `y`, obtaining
   smoothness of `e.symm` on the entire target. Apply `M_G01Q_InverseFDeriv`
   there to get `HasFDerivAt e.symm A.symm y`. This gives the asserted inverse
   derivative and, by step 2 at each source point, all source equivalences.
   The common smooth neighborhood is not inferred from a center-only germ.

7. The maps `j₁(t)=(-t,0)` and `j₂(t)=(0,-t)` are linear and smooth, and map
   `I=(-ρ,ρ)` into `V`. Apply `M_C11_ContDiffComposition` to obtain smoothness
   of `α=e.symm∘j₁` and `β=e.symm∘j₂` on `I`. The inverse identities at
   `e(p)=0` give `α(0)=β(0)=p`.

8. The derivatives of `j₁,j₂` are `q₁=(-1,0),q₂=(0,-1)`. For each `t∈I`,
   use step 6 and `M_C11_CurveChainRule` to get
   `α′(t)=A_(α(t)).symm(q₁)` and `β′(t)=A_(β(t)).symm(q₂)`.
   Applying the corresponding forward equivalence shows that these vectors
   cannot vanish. At zero their values are `L₀.symm(q₁)` and `L₀.symm(q₂)`:
   any equivalence in step 6 at zero has the same forward map as `L₀`, hence
   is equal to it by extensionality.

9. If `α(t)=α(s)` for `t,s∈I`, apply `e` and the right-inverse identities
   to get `(-t,0)=(-s,0)`, hence `t=s`. The same argument proves injectivity
   of `β`. Applying `L₀` to a relation `r • α′(0)+s • β′(0)=0` gives
   `(-r,-s)=0`, so both coefficients vanish. This proves linear independence.
   Combine these conclusions to obtain every clause of the statement.
-/
theorem smoothCoordinateChart
    (F G K : (ℝ × ℝ) → ℝ) (W : Set (ℝ × ℝ)) (p : ℝ × ℝ)
    (hW : IsOpen W) (hp : p ∈ W)
    (hF : ContDiffOn ℝ ∞ F W) (hG : ContDiffOn ℝ ∞ G W)
    (hK : ContinuousOn K W) (hFp : F p = 0) (hGp : G p = 0) (hKp : K p < 0)
    (htrans : fderiv ℝ F p (1, 0) * fderiv ℝ G p (0, 1) -
      fderiv ℝ F p (0, 1) * fderiv ℝ G p (1, 0) ≠ 0) :
    let L : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
      fun z ↦ (fderiv ℝ F z).prod (fderiv ℝ G z)
    let Δ : (ℝ × ℝ) → ℝ := fun z ↦
      fderiv ℝ F z (1, 0) * fderiv ℝ G z (0, 1) -
        fderiv ℝ F z (0, 1) * fderiv ℝ G z (1, 0)
    ∃ (ρ : ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
      (L₀ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)),
      let α : ℝ → ℝ × ℝ := fun t ↦ e.symm (-t, 0)
      let β : ℝ → ℝ × ℝ := fun t ↦ e.symm (0, -t)
      0 < ρ ∧
      p ∈ e.source ∧ e.source ⊆ W ∧
      e.target = Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ ∧
      (∀ z ∈ e.source, e z = (F z, G z)) ∧ e p = (0, 0) ∧
      (∀ z ∈ e.source, K z < 0) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (L₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L p ∧
      HasFDerivAt (fun z ↦ (F z, G z)) (L₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p ∧
      (∀ z ∈ e.source, Δ z ≠ 0 ∧
        ∃ A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L z) ∧
      (∀ y ∈ e.target, ∃ A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
        (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L (e.symm y) ∧
        HasFDerivAt e.symm (A.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) y) ∧
      α 0 = p ∧ β 0 = p ∧
      ContDiffOn ℝ ∞ α (Ioo (-ρ) ρ) ∧ ContDiffOn ℝ ∞ β (Ioo (-ρ) ρ) ∧
      InjOn α (Ioo (-ρ) ρ) ∧ InjOn β (Ioo (-ρ) ρ) ∧
      (∀ t ∈ Ioo (-ρ) ρ, deriv α t ≠ 0 ∧ deriv β t ≠ 0) ∧
      deriv α 0 = L₀.symm (-1, 0) ∧ deriv β 0 = L₀.symm (0, -1) ∧
      LinearIndependent ℝ ![deriv α 0, deriv β 0] := by
  classical
  dsimp only
  let L := fun z ↦ (fderiv ℝ F z).prod (fderiv ℝ G z)
  let Δ := fun z ↦ fderiv ℝ F z (1, 0) * fderiv ℝ G z (0, 1) -
    fderiv ℝ F z (0, 1) * fderiv ℝ G z (1, 0)
  have hequiv (z : ℝ × ℝ) (hz : Δ z ≠ 0) :
      ∃ A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
        (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L z :=
    planarCovectorEquiv (fderiv ℝ F z) (fderiv ℝ G z) hz
  have hder (z : ℝ × ℝ) (hz : z ∈ W) :
      HasFDerivAt (fun z ↦ (F z, G z)) (L z) z :=
    ((hF.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.prodMk
      ((hG.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hFc := hF.continuousOn_fderiv_of_isOpen hW (by simp)
  have hGc := hG.continuousOn_fderiv_of_isOpen hW (by simp)
  have hΔ : ContinuousOn Δ W :=
    ((hFc.clm_apply continuousOn_const).mul (hGc.clm_apply continuousOn_const)).sub
      ((hFc.clm_apply continuousOn_const).mul (hGc.clm_apply continuousOn_const))
  let W₁ := (W ∩ K ⁻¹' Iio 0) ∩ (W ∩ Δ ⁻¹' {x | x ≠ 0})
  have hW₁ : IsOpen W₁ :=
    (hK.isOpen_inter_preimage hW isOpen_Iio).inter
      (hΔ.isOpen_inter_preimage hW isOpen_ne)
  have hp₁ : p ∈ W₁ := ⟨⟨hp, hKp⟩, hp, htrans⟩
  obtain ⟨L₀, hL₀⟩ := hequiv p htrans
  have hd₀ : HasFDerivAt (fun z ↦ (F z, G z))
      (L₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := by rw [hL₀]; exact hder p hp
  have hf : ContDiffAt ℝ 1 (fun z ↦ (F z, G z)) p :=
    ((hF.prodMk hG).contDiffAt (hW.mem_nhds hp)).of_le (by simp)
  let e₀ := hf.toOpenPartialHomeomorph (fun z ↦ (F z, G z)) hd₀ (by simp)
  have hp₀ : p ∈ e₀.source := hf.mem_toOpenPartialHomeomorph_source hd₀ (by simp)
  let e₁ := e₀.restrOpen W₁ hW₁
  have hp₁' : p ∈ e₁.source := ⟨hp₀, hp₁⟩
  have he₁p : e₁ p = (0, 0) := by change (F p, G p) = (0, 0); simp [hFp, hGp]
  have hzero : (0, 0) ∈ e₁.target := he₁p ▸ e₁.map_source hp₁'
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp e₁.open_target (0, 0) hzero
  let V := Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  have hVsub : V ⊆ e₁.target := by
    apply subset_trans _ hball
    rw [← ball_prod_same, Real.ball_eq_Ioo]
    simpa only [zero_sub, zero_add] using (Subset.rfl : V ⊆ V)
  have h0V : (0, 0) ∈ V := ⟨⟨by linarith, hρ⟩, ⟨by linarith, hρ⟩⟩
  let e := (e₁.symm.restrOpen V hV).symm
  have htarget : e.target = V := inter_eq_right.mpr hVsub
  have heq : (e : (ℝ × ℝ) → (ℝ × ℝ)) = fun z ↦ (F z, G z) := rfl
  have hep : e p = (0, 0) := he₁p
  have hpe : p ∈ e.source := ⟨hp₁', by change e₁ p ∈ V; rw [he₁p]; exact h0V⟩
  have hsource : e.source ⊆ W₁ := fun _ hz ↦ hz.1.2
  have hsourceW : e.source ⊆ W := fun _ hz ↦ (hsource hz).1.1
  have hsign : ∀ z ∈ e.source, K z < 0 := fun _ hz ↦ (hsource hz).1.2
  have hnonzero : ∀ z ∈ e.source, Δ z ≠ 0 := fun _ hz ↦ (hsource hz).2.2
  have hesmooth : ContDiffOn ℝ ∞ e e.source := by
    rw [heq]; exact (hF.prodMk hG).mono hsourceW
  have hinv (y : ℝ × ℝ) (hy : y ∈ e.target) :
      ∃ A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
        (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L (e.symm y) ∧
        HasFDerivAt e.symm (A.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) y ∧
        ContDiffAt ℝ ∞ e.symm y := by
    have hz := e.map_target hy
    obtain ⟨A, hA⟩ := hequiv _ (hnonzero _ hz)
    have hd : HasFDerivAt e (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (e.symm y) := by
      rw [heq, hA]; exact hder _ (hsourceW hz)
    exact ⟨A, hA, e.hasFDerivAt_symm hy hd,
      e.contDiffAt_symm hy hd (hesmooth.contDiffAt (e.open_source.mem_nhds hz))⟩
  have hismooth : ContDiffOn ℝ ∞ e.symm e.target :=
    fun y hy ↦ (hinv y hy).choose_spec.2.2.contDiffWithinAt
  let α := fun t : ℝ ↦ e.symm (-t, 0)
  let β := fun t : ℝ ↦ e.symm (0, -t)
  have hm₁ (t : ℝ) (ht : t ∈ Ioo (-ρ) ρ) : (-t, 0) ∈ e.target := by
    rw [htarget]
    exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, ⟨by linarith, hρ⟩⟩
  have hm₂ (t : ℝ) (ht : t ∈ Ioo (-ρ) ρ) : (0, -t) ∈ e.target := by
    rw [htarget]
    exact ⟨⟨by linarith, hρ⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  have hαsmooth : ContDiffOn ℝ ∞ α (Ioo (-ρ) ρ) :=
    hismooth.comp (contDiff_neg.prodMk contDiff_const).contDiffOn hm₁
  have hβsmooth : ContDiffOn ℝ ∞ β (Ioo (-ρ) ρ) :=
    hismooth.comp (contDiff_const.prodMk contDiff_neg).contDiffOn hm₂
  have hzeroInv : e.symm (0, 0) = p := by simpa only [hep] using e.left_inv hpe
  have hα₀ : α 0 = p := by simpa only [α, neg_zero] using hzeroInv
  have hβ₀ : β 0 = p := by simpa only [β, neg_zero] using hzeroInv
  have hj₁ (t : ℝ) : HasDerivAt (fun t : ℝ ↦ (-t, (0 : ℝ))) (-1, 0) t :=
    (hasDerivAt_id t).neg.prodMk (hasDerivAt_const t 0)
  have hj₂ (t : ℝ) : HasDerivAt (fun t : ℝ ↦ ((0 : ℝ), -t)) (0, -1) t :=
    (hasDerivAt_const t 0).prodMk (hasDerivAt_id t).neg
  have hregular (t : ℝ) (ht : t ∈ Ioo (-ρ) ρ) :
      deriv α t ≠ 0 ∧ deriv β t ≠ 0 := by
    obtain ⟨A, _, hdA, _⟩ := hinv _ (hm₁ t ht)
    obtain ⟨B, _, hdB, _⟩ := hinv _ (hm₂ t ht)
    have ha : HasDerivAt α (A.symm (-1, 0)) t :=
      hdA.comp_hasDerivAt (f := fun t : ℝ ↦ (-t, 0)) t (hj₁ t)
    have hb : HasDerivAt β (B.symm (0, -1)) t :=
      hdB.comp_hasDerivAt (f := fun t : ℝ ↦ (0, -t)) t (hj₂ t)
    rw [ha.deriv, hb.deriv]
    constructor <;> simp
  have hαinj : InjOn α (Ioo (-ρ) ρ) := by
    intro t ht s hs h
    have hh := congrArg e h
    rw [show α t = e.symm (-t, 0) from rfl,
      show α s = e.symm (-s, 0) from rfl, e.right_inv (hm₁ t ht),
      e.right_inv (hm₁ s hs)] at hh
    exact neg_injective (congrArg Prod.fst hh)
  have hβinj : InjOn β (Ioo (-ρ) ρ) := by
    intro t ht s hs h
    have hh := congrArg e h
    rw [show β t = e.symm (0, -t) from rfl,
      show β s = e.symm (0, -s) from rfl, e.right_inv (hm₂ t ht),
      e.right_inv (hm₂ s hs)] at hh
    exact neg_injective (congrArg Prod.snd hh)
  have hdInv₀ : HasFDerivAt e.symm
      (L₀.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
    apply e.hasFDerivAt_symm (htarget ▸ h0V)
    rw [hzeroInv, heq]
    exact hd₀
  have hαder₀ : deriv α 0 = L₀.symm (-1, 0) :=
    (hdInv₀.comp_hasDerivAt_of_eq 0 (hj₁ 0) (by simp)).deriv
  have hβder₀ : deriv β 0 = L₀.symm (0, -1) :=
    (hdInv₀.comp_hasDerivAt_of_eq 0 (hj₂ 0) (by simp)).deriv
  have hind : LinearIndependent ℝ ![deriv α 0, deriv β 0] := by
    rw [hαder₀, hβder₀, linearIndependent_fin2]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    refine ⟨by simp, ?_⟩
    intro a ha
    have hh := congrArg (fun v : ℝ × ℝ ↦ (L₀ v).1) ha
    simp at hh
  exact ⟨ρ, e, L₀, hρ, hpe, hsourceW, htarget, (fun _ _ ↦ rfl), hep,
    hsign, hesmooth, hismooth, hL₀, hd₀,
    (fun z hz ↦ ⟨hnonzero z hz, hequiv z (hnonzero z hz)⟩),
    (fun y hy ↦ by obtain ⟨A, hA, hdA, _⟩ := hinv y hy; exact ⟨A, hA, hdA⟩),
    hα₀, hβ₀, hαsmooth, hβsmooth, hαinj, hβinj, hregular, hαder₀, hβder₀, hind⟩

end Hilbert16
