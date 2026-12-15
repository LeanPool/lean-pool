/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth inverses on closed polynomial intervals

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1,
Lemma `lem:geom` (1)–(3), lines 181–192. DAG node: `G01H_SmoothIntervalInverse`.

This supplies the inverse-height parametrization used by `G01H_HeightControl` and
`G01_ChebyshevGeometry`. Smoothness of an inverse on a closed interval means actual
smooth extensions to open real intervals about every height, including both endpoints.
The extensions may leave the original domain interval outside the target interval.

All statement and proof dependencies are Mathlib leaves. This stage-2 module records
one named proof obligation with its complete natural-language proof below.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Hilbert16

/-- A polynomial with positive derivative on a closed interval has an increasing
homeomorphic inverse with smooth local extensions, including at the endpoint heights.

Source: §2.1, Lemma `lem:geom` (1)–(3), lines 181–192, of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`. The following agent-written
expansion of the inverse-height argument is recorded in `G01H_SmoothIntervalInverse`.

Proof: Write `f(x)=P.eval x`, `d(x)=P.derivative.eval x`, `I=[a,b]` and
`J=[f(a),f(b)]`. Apply `M_G01H_PolynomialSmooth` to `P` and `P.derivative`:
both evaluation functions are smooth on all of the real line and hence continuous.
Apply `M_G01H_PolynomialEvalDeriv` to identify `deriv f x=d(x)` at every point.
Smoothness gives differentiability, so `DifferentiableAt.hasDerivAt` gives
`HasDerivAt f (d(x)) x`; equivalently use `Polynomial.hasDerivAt` directly.
These are ambient statements, also at `a` and `b`.

Apply `M_C04_StrictMonoOfDerivPos` to the convex set `I`, using continuity and
the assumed positive derivative on its interior, which is contained in `I`.
Thus `f` is strictly increasing and injective on `I`. Since `a<b`, one has
`f(a)<f(b)`. For `x∈I`, monotonicity, including equality at the endpoints, gives
`f(a)≤f(x)≤f(b)`, so evaluation defines a continuous map `F:I→J` of subtypes.

Apply `M_G01H_ContinuousIntervalSurj` to `f` on `I`: every `y∈J` has a preimage
in `I`. Hence `F` is bijective; form the equivalence `E` from this bijection.
The interval subtype `I` is compact and `J` is Hausdorff. Apply
`M_G01H_CompactEquivInverseContinuous` to obtain continuity of `E.symm`, and
equip `E` with the two continuity proofs to obtain a homeomorphism `e`.
Let `k=e.symm`. Its two inverse identities give `f(k(u))=u` and `k(F(x))=x`.
If `u<v` in `J` but `k(v)≤k(u)`, monotonicity of `f` on `I` would give
`v=f(k(v))≤f(k(u))=u`, a contradiction. Thus both `e` and `e.symm` are strictly
increasing. The identity `k(P(x))=x` is also intrinsic to the homeomorphism:
use `e.symm_apply_apply x` together with the displayed forward agreement.

Fix any `u∈J` and put `x=k(u)`. Then `f(x)=u` and `d(x)>0`. Multiplication by
`d(x)` is a continuous linear equivalence with inverse multiplication by `d(x)⁻¹`.
Use `HasDerivAt.hasFDerivAt_equiv` to express the derivative by this equivalence.
The function `f` is C¹ at `x`, and the real domain is complete. Apply
`M_G11_C1InverseChartSource` to obtain an open partial homeomorphism `q` whose
forward map is exactly `f`, with `x∈q.source`, `u∈q.target` and `q.symm(u)=x`.
No interior membership of `x` in the original closed interval is used here.

The set `O=q.source∩{z | 0<d(z)}` is open by continuity of `d` and contains `x`.
The set `T=q.target∩q.symm⁻¹(O)` is open by continuity of the inverse on its open
target, and contains `u`. Choose an open real interval `V₀` containing `u` and
contained in `T`. Put `g=q.symm`, viewed as a total real function. For all `v∈V₀`,
one has `g(v)∈O`, `d(g(v))>0`, and `f(g(v))=v` by the chart inverse identity.

At each `v∈V₀`, the polynomial map is smooth at `g(v)` and its derivative is
an invertible scalar. Apply `M_G11A_SmoothInverseChart` to `q` at this `v` to get
`ContDiffAt ℝ ∞ g v`. Pointwise restriction to `V₀` gives `ContDiffOn ℝ ∞ g V₀`.
This uses positivity at every inverse point of the fixed interval; it does not
infer a common smooth neighborhood from smoothness at just one point.

Finally `k:J→ℝ` is continuous, so its preimage of `O` is relatively open in `J`
and contains `u`. By the subtype topology there is an ambient open neighborhood
`W` of `u` such that `k(v)∈O` for every `v∈W∩J`. Choose an open interval `V=(l,r)`
containing `u` and contained in `W∩V₀`. For `v∈V∩J`, both `k(v)` and `g(v)` lie
in `q.source` and have image `v`; injectivity on the chart source forces equality.
Restricting the previous conclusions gives smoothness on `V` and `P(g(v))=v`
throughout `V`. This also covers both endpoint heights. Outside `J`, no claim
that `g(v)` remains in `I` is needed. -/
theorem smoothIntervalInverse (P : Polynomial ℝ) (a b : ℝ) (hab : a < b)
    (hderiv : ∀ x ∈ Set.Icc a b, 0 < P.derivative.eval x) :
    ∃ e : Set.Icc a b ≃ₜ Set.Icc (P.eval a) (P.eval b),
      (∀ x : Set.Icc a b, (e x : ℝ) = P.eval (x : ℝ)) ∧
      StrictMono e ∧ StrictMono e.symm ∧
      (∀ u : Set.Icc (P.eval a) (P.eval b), P.eval (e.symm u : ℝ) = (u : ℝ)) ∧
      (∀ u : Set.Icc (P.eval a) (P.eval b),
        ∃ l r : ℝ, (u : ℝ) ∈ Set.Ioo l r ∧
          ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Set.Ioo l r) ∧
            (∀ v : Set.Icc (P.eval a) (P.eval b),
              (v : ℝ) ∈ Set.Ioo l r → g v = (e.symm v : ℝ)) ∧
            (∀ v ∈ Set.Ioo l r, P.eval (g v) = v)) := by
  classical
  let f : ℝ → ℝ := fun x ↦ P.eval x
  have hsmooth : ContDiff ℝ ∞ f := by
    simpa only [Polynomial.coe_aeval_eq_eval] using P.contDiff_aeval (𝕜 := ℝ) ∞
  have hdsmooth : ContDiff ℝ ∞ (fun x : ℝ ↦ P.derivative.eval x) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using P.derivative.contDiff_aeval (𝕜 := ℝ) ∞
  have hmono : StrictMonoOn f (Set.Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hsmooth.continuous.continuousOn
    intro x hx
    simpa only [f, Polynomial.deriv] using hderiv x (interior_subset hx)
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
  have hmap : Set.MapsTo f (Set.Icc a b) (Set.Icc (f a) (f b)) := by
    intro x hx
    exact ⟨hmono.monotoneOn ha hx hx.1, hmono.monotoneOn hx hb hx.2⟩
  let F : Set.Icc a b → Set.Icc (P.eval a) (P.eval b) := fun x ↦ ⟨f x, hmap x.property⟩
  have hF : Continuous F := (hsmooth.continuous.comp continuous_subtype_val).subtype_mk _
  have hbij : Function.Bijective F := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      exact hmono.injOn x.property y.property (congrArg Subtype.val hxy)
    · intro y
      obtain ⟨x, hx, hxy⟩ := hsmooth.continuous.continuousOn.surjOn_Icc ha hb y.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let E := Equiv.ofBijective F hbij
  have hE : Continuous E := hF
  let e : Set.Icc a b ≃ₜ Set.Icc (P.eval a) (P.eval b) := hE.homeoOfEquivCompactToT2
  have he : ∀ x : Set.Icc a b, (e x : ℝ) = P.eval (x : ℝ) := fun _ ↦ rfl
  have hme : StrictMono e := by
    intro x y hxy
    exact hmono x.property y.property hxy
  have hmi : StrictMono e.symm := by
    intro u v huv
    by_contra h
    have hh := hme.monotone (not_lt.mp h)
    have hvu : v ≤ u := by simpa only [e.apply_symm_apply] using hh
    exact (not_le_of_gt huv) hvu
  have hright (u : Set.Icc (P.eval a) (P.eval b)) :
      P.eval (e.symm u : ℝ) = (u : ℝ) := by
    rw [← he, e.apply_symm_apply]
  refine ⟨e, he, hme, hmi, hright, ?_⟩
  intro u
  let x : ℝ := e.symm u
  have hxu : f x = (u : ℝ) := hright u
  have hd : P.derivative.eval x ≠ 0 := (hderiv x (e.symm u).property).ne'
  have hf1 : ContDiffAt ℝ 1 f x := hsmooth.contDiffAt.of_le (by simp)
  have hfd := (P.hasDerivAt x).hasFDerivAt_equiv hd
  let q : OpenPartialHomeomorph ℝ ℝ := hf1.toOpenPartialHomeomorph f hfd one_ne_zero
  have hxs : x ∈ q.source := hf1.mem_toOpenPartialHomeomorph_source hfd one_ne_zero
  have hut : (u : ℝ) ∈ q.target := by
    rw [← hxu]
    exact q.map_source hxs
  have hqu : q.symm (u : ℝ) = x := by
    rw [← hxu]
    exact q.left_inv hxs
  let O : Set ℝ := q.source ∩ {z | 0 < P.derivative.eval z}
  have hO : IsOpen O := q.open_source.inter (isOpen_lt continuous_const hdsmooth.continuous)
  have hxO : x ∈ O := ⟨hxs, hderiv x (e.symm u).property⟩
  let T : Set ℝ := q.target ∩ q.symm ⁻¹' O
  have hT : IsOpen T := q.isOpen_inter_preimage_symm hO
  have huT : (u : ℝ) ∈ T := by
    refine ⟨hut, ?_⟩
    change q.symm (u : ℝ) ∈ O
    rw [hqu]
    exact hxO
  have hk : Continuous (fun v : Set.Icc (P.eval a) (P.eval b) ↦ (e.symm v : ℝ)) :=
    continuous_subtype_val.comp e.symm.continuous
  have hpre : IsOpen {v : Set.Icc (P.eval a) (P.eval b) | (e.symm v : ℝ) ∈ O} :=
    hO.preimage hk
  obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.mp hpre
  have huW : (u : ℝ) ∈ W := by
    change u ∈ Subtype.val ⁻¹' W
    rw [hWeq]
    exact hxO
  obtain ⟨l, r, hulr, hV⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp ((hT.inter hW).mem_nhds ⟨huT, huW⟩)
  refine ⟨l, r, hulr, q.symm, ?_, ?_, ?_⟩
  · intro v hv
    have hvT : v ∈ T := (hV hv).1
    have hdv : P.derivative.eval (q.symm v) ≠ 0 := hvT.2.2.ne'
    have hdf := (P.hasDerivAt (q.symm v)).hasFDerivAt_equiv hdv
    have hs : ContDiffAt ℝ ∞ q.symm v :=
      q.contDiffAt_symm hvT.1 hdf hsmooth.contDiffAt
    exact hs.contDiffWithinAt
  · intro v hv
    have hkv : (e.symm v : ℝ) ∈ O := by
      change v ∈ {w : Set.Icc (P.eval a) (P.eval b) | (e.symm w : ℝ) ∈ O}
      rw [← hWeq]
      exact (hV hv).2
    apply q.injOn ((hV hv).1.2.1) hkv.1
    exact (q.right_inv (hV hv).1.1).trans (hright v).symm
  · intro v hv
    exact q.right_inv (hV hv).1.1

end Hilbert16
