/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Finset.Lattice.Fold
public import LeanPool.Hilbert16.Proof.Analysis.FixedJetParameterBound
public import LeanPool.Hilbert16.Proof.Analysis.SignedRayDerivativeZero
public import LeanPool.Hilbert16.Proof.Analysis.NormalReparametrization

/-!
# Quadratic parameter variation of fixed-jet branch graphs

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3,
lines 232 and 244–250; `coord/PROOF_ROUTE.md`, Section 2, item 3.
DAG node: `G06A_FixedJetBranchBound`.

This is the endpoint estimate used by the Melnikov first-variation argument.
The smooth graphs are inputs here; the parent obtains them from
`G09A2_ParametricInvariantGraphs` in a constant eigenvector frame.
No invariant-manifold existence or endpoint variation bound is assumed implicitly.

The statement uses a finite family to provide simultaneous constants. A singleton
family gives the individual-graph statement. The ambient space `E` can be the
frozen target's `Plane = Fin 2 → ℝ`; its constant equivalence `L i` with `ℝ × ℝ`
also permits any other normed presentation of the plane.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Hilbert16

/-- Fixed value and radial first derivative give a quadratic parameter variation,
and a baseline level set cancels every moving-coordinate tangential term.

Source: §2.3, lines 232 and 244–250, of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`; DAG node
`G06A_FixedJetBranchBound`. This is an expansion of the endpoint estimate omitted
from the manuscript's Melnikov calculation.

The graphs are the explicit functions `κ i q r = p i + L i (r, g i q r)`.
Coordinate exchange is included by composing `L i` with the constant linear
isometry `(u,v) ↦ (v,u)`. Smoothness of `F i` is required at the graph points;
there is no global smoothness assumption outside a neighborhood of the graphs.
The sign `σ i` is either `1` or `-1`, selecting the positive or negative ray.
The baseline vanishing hypothesis is only on that punctured ray. In particular
it does not assume a continuation of the source edge through the saddle.
If both rays are required, duplicate each graph with the two signs in the finite
index type. The same radius and constants then work for both.

All estimates use ordinary `fderiv`, with differentiability explicitly supplied in
the conclusions. The constants precede both the graph index and vector direction.
The moving function `ρ` need only be differentiable at zero: its continuity puts
`(q, ρ q)` inside the open graph domain for all sufficiently small `q`, because
`|ρ 0| ≤ δ < a i`. Its nearby values may cross the selected ray, including when
`ρ 0 = 0`. No derivative bound on `ρ` and no uniform parameter neighborhood over
all choices of `ρ` are asserted. The full moving graph point need not have a
quadratic parameter variation; the cancellation concerns the normal scalar `F i`.

Proof, following the nine-step calculus argument expanded below:

1. For each index work on the open product `W i × (-a i,a i)`. Let
   `ιQ(v)=(v,0)` and `e=(0,1)` in `Q × ℝ`. Choose a positive radius strictly
   smaller than `a i` and than the supplied one-sided zero radius `b i`.
   Thus the whole closed radial interval is interior to the graph domain and
   its endpoint on the selected ray is interior to the baseline zero interval.

2. Write `G(q,r)=g i q r` and `A(r)=DG(0,r) ∘ ιQ`. The chain rule identifies
   this continuous linear functional with the actual parameter derivative.
   `M_C11_ContDiffFrechetDerivative` gives `DG` of class C² from C³ regularity
   supplied by smoothness. Restriction to `(0,r)` and the fixed bounded linear
   operation of composition with `ιQ` give `A` of class C² by
   `M_C11_ContDiffComposition`. The curve chain rule and
   `M_C11_CLMEvaluationDerivative` give
   `A'(r)[v]=D(DG)(0,r)[e][ιQ(v)]`. The second radial derivative `A''` is
   continuous in operator norm. Joint C² regularity of `G` alone is not used
   in place of the available joint C³ regularity.

3. Differentiating the identity `G(q,0)=0` on the open parameter set gives
   `A(0)=0`. Differentiating `DG(q,0)[e]=deriv (g i q) 0=0` gives
   `D(DG)(0,0)[ιQ(v)][e]=0`. Local derivative congruence justifies both zero
   derivatives. `M_C11_SecondDerivativeSymmetry` exchanges the two directions,
   hence `A'(0)[v]=0` for every `v`, so `A'(0)=0` as a linear map.

4. The real function `r ↦ ‖A''(r)‖` is continuous on the smaller symmetric
   closed interval. `M_G10_CompactContinuousBound` supplies a bound `M ≥ 0`.
   This is a bound in the operator norm, chosen before any direction `v`.

5. For a fixed `r` in the interval apply
   `M_G11B_ConvexWithinDerivativeBound` to `A'` on
   `[min(0,r),max(0,r)]`, with bound `M`. This gives
   `‖A'(t)‖ ≤ M|t| ≤ M|r|` throughout that segment. Apply the same result to
   `A` with bound `M|r|`. It yields `‖A(r)‖ ≤ M|r|² = M r²`.
   Ordinary derivatives restrict to within derivatives even at the endpoints.
   Negative `r` and the singleton `r=0` require no separate Taylor convention.
   Therefore `|A(r)[v]| ≤ M‖v‖r²` for every vector `v`.

6. At fixed `r`, differentiating the explicit graph gives
   `D_q κ(0,r)[v]=L i (0,A(r)[v])`. The norm of `(0,t)` is `|t|`, so its
   norm is at most `‖L i‖ M‖v‖r²`. Smoothness of `F i` near each baseline
   graph point makes its derivative continuous there by
   `M_G06A_ContinuousFDerivAt`. Composing
   with the baseline graph makes `r ↦ ‖DF_i(κ(0,r))‖` continuous on the
   compact radial interval. Bound it by `B ≥ 0` using the same compact-bound
   leaf. The Frechet chain rule then bounds the normal derivative by
   `B‖L i‖M‖v‖r²`. Smoothness on the open domains also proves both explicit
   differentiability conclusions.

7. The baseline scalar `f(r)=F i (κ i 0 r)` is smooth near zero. Its
   one-sided zero identity and continuity imply `f(0)=0`. At a selected
   nonzero `r` in the smaller closed interval, local congruence with the
   constant zero function gives `f'(r)=0`. Continuity of `f'` at zero and
   uniqueness of the limit along the selected one-sided neighborhood filter
   give `f'(0)=0`. No zero identity on the other ray is needed.

8. Let `H(q,r)=F i (κ i q r)` and put `r=ρ 0`. The derivative of
   `q ↦ (q,ρ q)` is `v ↦ (v,Dρ(0)[v])`. Openness and continuity ensure that
   the composition is defined by the smooth graph germ near zero. The chain
   rule and linearity give
   `D_q(H(q,ρ q))|₀[v]=D_q H(0,r)[v]+partial_r H(0,r)*Dρ(0)[v]`.
   The last coefficient is `f'(r)=0` by step 7. Extensionality gives the
   equality of continuous linear maps in the conclusion. The normal bound
   follows from step 6 with exactly the same coefficient.

9. For a nonempty finite index type take the minimum of its positive radii
   and the sums of its nonnegative graph and normal constants. Restriction
   preserves all bounds and cancellation statements. For an empty type choose
   radius one and constants zero. All indexed assertions are vacuous.
   In the parent's application a regular coordinate change `r=ψ(s)` has
   `ψ(0)=0`, `ψ'(0)≠0`, and hence `|r|` comparable to `|s|` near zero by
   the definition of derivative. This transfers the quadratic estimate.
   In the fixed graph coordinates, projection through `L⁻¹` gives the lower
   comparison with distance, and `g i 0 r=o(r)` gives the upper comparison.

Zero parameter dimension, zero vector direction, zero radial coordinate, and
empty graph families are allowed. Linear normal perturbations violate the fixed
radial-jet hypothesis and are not covered. No saddle ratio restriction is added.
-/
theorem fixedJetBranchBound
    {ι Q E : Type*} [Finite ι]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ι → Set Q) (a : ι → ℝ) (g : ι → Q → ℝ → ℝ)
    (p : ι → E) (L : ι → (ℝ × ℝ) ≃L[ℝ] E) (F : ι → E → ℝ)
    (σ : ι → ℝ)
    (hW : ∀ i, IsOpen (W i)) (h0 : ∀ i, (0 : Q) ∈ W i)
    (ha : ∀ i, 0 < a i) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hg : ∀ i, ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ g i z.1 z.2)
      (W i ×ˢ Ioo (-a i) (a i)))
    (hg0 : ∀ i, ∀ q ∈ W i, g i q 0 = 0)
    (hgr0 : ∀ i, ∀ q ∈ W i, deriv (g i q) 0 = 0) :
    let κ : ι → Q → ℝ → E := fun i q r ↦ p i + L i (r, g i q r)
    (∀ i, ∀ q ∈ W i, ∀ r ∈ Ioo (-a i) (a i),
      ContDiffAt ℝ ∞ (F i) (κ i q r)) →
    (∀ i, ∃ b : ℝ, 0 < b ∧ ∀ r : ℝ,
      0 < σ i * r → |r| < b → F i (κ i 0 r) = 0) →
    ∃ δ Cκ CF : ℝ, 0 < δ ∧ (∀ i, δ < a i) ∧ 0 ≤ Cκ ∧ 0 ≤ CF ∧
      (∀ i, ∀ r : ℝ, |r| ≤ δ →
        DifferentiableAt ℝ (fun q ↦ κ i q r) 0 ∧
        DifferentiableAt ℝ (fun q ↦ F i (κ i q r)) 0 ∧
        ∀ v : Q,
          ‖fderiv ℝ (fun q ↦ κ i q r) 0 v‖ ≤ Cκ * ‖v‖ * r ^ 2 ∧
          |fderiv ℝ (fun q ↦ F i (κ i q r)) 0 v| ≤ CF * ‖v‖ * r ^ 2) ∧
      (∀ i, ∀ ρ : Q → ℝ, DifferentiableAt ℝ ρ 0 →
        |ρ 0| ≤ δ → 0 ≤ σ i * ρ 0 →
        DifferentiableAt ℝ (fun q ↦ F i (κ i q (ρ q))) 0 ∧
        fderiv ℝ (fun q ↦ F i (κ i q (ρ q))) 0 =
          fderiv ℝ (fun q ↦ F i (κ i q (ρ 0))) 0 ∧
        ∀ v : Q,
          |fderiv ℝ (fun q ↦ F i (κ i q (ρ q))) 0 v| ≤
            CF * ‖v‖ * (ρ 0) ^ 2) := by
  classical
  dsimp only
  intro hF hzero
  let κ : ι → Q → ℝ → E := fun i q r ↦ p i + L i (r, g i q r)
  have hk (i) (q : Q) (r : ℝ) (hq : q ∈ W i) (hr : r ∈ Ioo (-a i) (a i)) :
      ContDiffAt ℝ ∞ (fun z : Q × ℝ ↦ κ i z.1 z.2) (q,r) := by
    exact contDiffAt_const.add ((L i).contDiff.contDiffAt.comp (q,r)
      (contDiffAt_snd.prodMk ((hg i).contDiffAt
        (((hW i).prod isOpen_Ioo).mem_nhds ⟨hq,hr⟩))))
  have hn (i) (q : Q) (r : ℝ) (hq : q ∈ W i) (hr : r ∈ Ioo (-a i) (a i)) :
      ContDiffAt ℝ ∞ (fun z : Q × ℝ ↦ F i (κ i z.1 z.2)) (q,r) :=
    (hF i q hq r hr).comp (q,r) (hk i q r hq hr)
  have hone (i : ι) : ∃ d K C : ℝ, 0 < d ∧ d < a i ∧ 0 ≤ K ∧ 0 ≤ C ∧
      (∀ r : ℝ, |r| ≤ d →
        DifferentiableAt ℝ (fun q ↦ κ i q r) 0 ∧
        DifferentiableAt ℝ (fun q ↦ F i (κ i q r)) 0 ∧
        ∀ v : Q, ‖fderiv ℝ (fun q ↦ κ i q r) 0 v‖ ≤ K * ‖v‖ * r^2 ∧
          |fderiv ℝ (fun q ↦ F i (κ i q r)) 0 v| ≤ C * ‖v‖ * r^2) ∧
      (∀ ρ : Q → ℝ, DifferentiableAt ℝ ρ 0 → |ρ 0| ≤ d → 0 ≤ σ i * ρ 0 →
        DifferentiableAt ℝ (fun q ↦ F i (κ i q (ρ q))) 0 ∧
        fderiv ℝ (fun q ↦ F i (κ i q (ρ q))) 0 =
          fderiv ℝ (fun q ↦ F i (κ i q (ρ 0))) 0 ∧
        ∀ v : Q, |fderiv ℝ (fun q ↦ F i (κ i q (ρ q))) 0 v| ≤ C * ‖v‖ * (ρ 0)^2) := by
    obtain ⟨d₀,M,hd₀,hd₀a,hM,hgB⟩ := fixedJetParameterBound
      (W i) (a i) (g i) (hW i) (h0 i) (ha i) (hg i) (hg0 i) (hgr0 i)
    obtain ⟨b,hb,hbz⟩ := hzero i
    let d := min d₀ (b/2)
    have hd : 0 < d := lt_min hd₀ (half_pos hb)
    have hdd : d ≤ d₀ := min_le_left _ _
    have hda : d < a i := hdd.trans_lt hd₀a
    have hdb : d < b := (min_le_right _ _).trans_lt (half_lt_self hb)
    have hrad (r : ℝ) (hr : |r| ≤ d) : r ∈ Ioo (-a i) (a i) := by
      have hh := abs_le.mp hr
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have hc : ContinuousOn (fun r ↦ fderiv ℝ (F i) (κ i 0 r)) (Icc (-d) d) := by
      intro r hr
      have hrr := hrad r (abs_le.mpr hr)
      have hcurve := (hk i 0 r (h0 i) hrr).comp r
        (contDiffAt_const.prodMk contDiffAt_id)
      have ho : ContinuousAt (fderiv ℝ (F i)) (κ i 0 r) :=
        (hF i 0 (h0 i) r hrr).continuousAt_fderiv (by simp)
      have hi : ContinuousAt (fun t ↦ κ i 0 t) r := hcurve.continuousAt
      exact (ho.comp hi).continuousWithinAt
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨by linarith,hd.le⟩)
    let K := ‖(L i).toContinuousLinearMap‖ * M
    let C := B*K
    have hK : 0 ≤ K := mul_nonneg (norm_nonneg _) hM
    have hC : 0 ≤ C := mul_nonneg hB0 hK
    have hfixed (r : ℝ) (hr : |r| ≤ d) :
        DifferentiableAt ℝ (fun q ↦ κ i q r) 0 ∧
        DifferentiableAt ℝ (fun q ↦ F i (κ i q r)) 0 ∧
        ∀ v : Q, ‖fderiv ℝ (fun q ↦ κ i q r) 0 v‖ ≤ K*‖v‖*r^2 ∧
          |fderiv ℝ (fun q ↦ F i (κ i q r)) 0 v| ≤ C*‖v‖*r^2 := by
      obtain ⟨hgd,hgb⟩ := hgB r (hr.trans hdd)
      have hkd := (((L i).toContinuousLinearMap.hasFDerivAt).comp (0 : Q)
        ((hasFDerivAt_const r (0 : Q)).prodMk hgd.hasFDerivAt)).const_add (p i)
      have hnd := ((hF i 0 (h0 i) r (hrad r hr)).differentiableAt
        (by simp)).hasFDerivAt.comp (0 : Q) hkd
      simp only [Function.comp_def] at hkd hnd
      change HasFDerivAt (fun q ↦ κ i q r) _ 0 at hkd
      change HasFDerivAt (fun q ↦ F i (κ i q r)) _ 0 at hnd
      refine ⟨hkd.differentiableAt,hnd.differentiableAt,?_⟩
      intro v
      have hkb : ‖fderiv ℝ (fun q ↦ κ i q r) 0 v‖ ≤ K*‖v‖*r^2 := by
        rw [hkd.fderiv]
        change ‖L i (0,fderiv ℝ (fun q ↦ g i q r) 0 v)‖ ≤ _
        calc
          _ ≤ ‖(L i).toContinuousLinearMap‖ * ‖(0,fderiv ℝ (fun q ↦ g i q r) 0 v)‖ :=
            (L i).toContinuousLinearMap.le_opNorm _
          _ = ‖(L i).toContinuousLinearMap‖ * |fderiv ℝ (fun q ↦ g i q r) 0 v| := by simp
          _ ≤ ‖(L i).toContinuousLinearMap‖ * (M*‖v‖*r^2) :=
            mul_le_mul_of_nonneg_left (hgb v) (norm_nonneg _)
          _ = K*‖v‖*r^2 := by dsimp [K]; ring
      refine ⟨hkb,?_⟩
      have he : fderiv ℝ (fun q ↦ F i (κ i q r)) 0 v =
          fderiv ℝ (F i) (κ i 0 r) (fderiv ℝ (fun q ↦ κ i q r) 0 v) := by
        rw [hnd.fderiv, hkd.fderiv]; rfl
      rw [he, ← Real.norm_eq_abs]
      calc
        _ ≤ ‖fderiv ℝ (F i) (κ i 0 r)‖ * ‖fderiv ℝ (fun q ↦ κ i q r) 0 v‖ :=
          (fderiv ℝ (F i) (κ i 0 r)).le_opNorm _
        _ ≤ B * (K*‖v‖*r^2) := mul_le_mul (hB r (abs_le.mp hr)) hkb (norm_nonneg _) hB0
        _ = C*‖v‖*r^2 := by dsimp [C]; ring
    have hbase : ContDiffOn ℝ 1 (fun r ↦ F i (κ i 0 r)) (Ioo (-a i) (a i)) := by
      intro r hr
      exact ((hn i 0 r (h0 i) hr).comp r
        (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt.of_le (by simp)
    have hzmem : (0 : ℝ) ∈ Ioo (-a i) (a i) := ⟨by linarith [ha i],ha i⟩
    have hdr := signedRayDerivativeZero (fun r ↦ F i (κ i 0 r)) b (σ i) hb (hσ i)
      ((hbase.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt
        (isOpen_Ioo.mem_nhds hzmem)) hbz
    refine ⟨d,K,C,hd,hda,hK,hC,hfixed,?_⟩
    intro ρ hρ hr hs
    have hm := normalReparametrization (fun z : Q × ℝ ↦ F i (κ i z.1 z.2)) ρ
      ((hn i 0 (ρ 0) (h0 i) (hrad (ρ 0) hr)).differentiableAt (by simp)) hρ
      (hdr (ρ 0) hs (hr.trans_lt hdb))
    refine ⟨hm.1,hm.2,?_⟩
    intro v
    rw [hm.2]
    exact ((hfixed (ρ 0) hr).2.2 v).2
  choose d K C hd hda hK hC hfixed hmoving using hone
  let : Fintype ι := Fintype.ofFinite ι
  cases isEmpty_or_nonempty ι with
  | inl he =>
    exact ⟨1,0,0,by norm_num,fun i ↦ isEmptyElim i,le_rfl,le_rfl,
      fun i ↦ isEmptyElim i,fun i ↦ isEmptyElim i⟩
  | inr he =>
    let δ := Finset.univ.inf' Finset.univ_nonempty d
    have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr (fun i _ ↦ hd i)
    have hδd (i : ι) : δ ≤ d i := Finset.inf'_le d (Finset.mem_univ i)
    let K₀ := ∑ i, K i
    let C₀ := ∑ i, C i
    have hKK (i : ι) : K i ≤ K₀ := Finset.single_le_sum (fun j _ ↦ hK j) (Finset.mem_univ i)
    have hCC (i : ι) : C i ≤ C₀ := Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_univ i)
    have hbound (X Y r : ℝ) (v : Q) (h : X ≤ Y) : X*‖v‖*r^2 ≤ Y*‖v‖*r^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg v)) (sq_nonneg r)
    refine ⟨δ,K₀,C₀,hδ,fun i ↦ (hδd i).trans_lt (hda i),
      Finset.sum_nonneg (fun i _ ↦ hK i),Finset.sum_nonneg (fun i _ ↦ hC i),?_,?_⟩
    · intro i r hr
      obtain ⟨hkd,hnd,hb⟩ := hfixed i r (hr.trans (hδd i))
      exact ⟨hkd,hnd,fun v ↦ ⟨(hb v).1.trans (hbound _ _ _ _ (hKK i)),
        (hb v).2.trans (hbound _ _ _ _ (hCC i))⟩⟩
    · intro i ρ hρ hr hs
      obtain ⟨hmd,heq,hb⟩ := hmoving i ρ hρ (hr.trans (hδd i)) hs
      exact ⟨hmd,heq,fun v ↦ (hb v).trans (hbound _ _ _ _ (hCC i))⟩

end Hilbert16
