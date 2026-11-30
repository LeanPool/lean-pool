/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import LeanPool.Hilbert16.Proof.Analysis.NormalizedTaylor

/-! # Normalized Smooth Inverse -/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff Topology

namespace Hilbert16

private theorem normalized_quadratic_estimates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Set E) (hP : IsCompact P) (f : E → ℝ → ℝ) (D : Set E) (hD : IsOpen D) (hPD : P ⊆ D)
      (b : ℝ) (hb : 0 < b)
      (hs : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ f z.1 z.2) (D ×ˢ Ioo (-b) b))
      (hj : ∀ p ∈ D, f p 0 = 0 ∧ deriv (f p) 0 = 1) :
      ∃ A δ : ℝ, 0 ≤ A ∧ 0 < δ ∧ δ < b ∧
        ∀ p ∈ P, ∀ z : ℝ, |z| < δ →
          |f p z - z| ≤ A * z ^ 2 ∧ |deriv (f p) z - 1| ≤ A * |z| := by
  have hreg (g : E → ℝ → ℝ)
      (hg : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ g z.1 z.2) (D ×ˢ Ioo (-b) b)) :
      ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ deriv (g z.1) z.2) (D ×ˢ Ioo (-b) b) := by
    apply ((hg.fderiv_of_isOpen (hD.prod isOpen_Ioo)
      (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply (contDiffOn_const (c := (0, 1)))).congr
    intro z hz
    exact (((hg.differentiableOn (by simp)).differentiableAt
      ((hD.prod isOpen_Ioo).mem_nhds hz)).hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv
  have hs₁ := hreg f hs
  have hs₂ := hreg (fun p ↦ deriv (f p)) hs₁
  have hslice (g : E → ℝ → ℝ)
      (hg : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ g z.1 z.2) (D ×ˢ Ioo (-b) b))
      (p : E) (hp : p ∈ P) : DifferentiableOn ℝ (g p) (Ioo (-b) b) :=
    (hg.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ ht ↦ ⟨hPD hp, ht⟩)).differentiableOn (by simp)
  have hsubset : P ×ˢ Ioo (-b) b ⊆ D ×ˢ Ioo (-b) b :=
    prod_mono hPD Subset.rfl
  have H := normalized_taylor P hP b hb f (hslice f hs) (hslice _ hs₁)
    (hs.continuousOn.mono hsubset) (hs₁.continuousOn.mono hsubset)
    (hs₂.continuousOn.mono hsubset) (fun p hp ↦ by rw [(hj p (hPD hp)).2]; norm_num)
  obtain ⟨A, δ, hA, hδ, hδb, hbound, _⟩ := H.2.2.2.2 (b / 2) (by positivity) (by linarith)
  refine ⟨A, δ, hA, hδ, by linarith, ?_⟩
  intro p hp z hz
  by_cases hzero : z = 0
  · subst z
    simp [(hj p (hPD hp)).1, (hj p (hPD hp)).2]
  have habs : 0 < |z| := abs_pos.mpr hzero
  have hzdom : z ∈ Ioo (-b) b := by
    rw [mem_Ioo, ← abs_lt]
    linarith
  let u : ℝ → ℝ := fun t ↦ (f p t - f p 0) / (deriv (f p) 0 * t) - 1
  have hsum : |u z| + |z * deriv u z| ≤ A * |z| := (hbound p hp z habs hz).1
  have hformula := H.2.2.2.1 p hp z hzdom hzero
  change HasDerivAt u (((deriv (f p) z - deriv (f p) 0) / deriv (f p) 0 - u z) / z) z ∧
    f p z = f p 0 + deriv (f p) 0 * z * (1 + u z) at hformula
  have hvalue : f p z - z = z * u z := by
    have hv := hformula.2
    rw [(hj p (hPD hp)).1, (hj p (hPD hp)).2] at hv
    nlinarith
  have hderiv : deriv (f p) z - 1 = u z + z * deriv u z := by
    have heq := hformula.1.deriv
    rw [(hj p (hPD hp)).2] at heq
    simp only [div_one] at heq
    rw [heq]
    field_simp
    ring
  constructor
  · rw [hvalue, abs_mul]
    calc
      |z| * |u z| ≤ |z| * (A * |z|) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (z * deriv u z)]) (abs_nonneg z)
      _ = A * z ^ 2 := by nlinarith [sq_abs z]
  · rw [hderiv]
    exact (abs_add_le _ _).trans hsum

private theorem smooth_monotone_local_inverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (W W₁ : Set E) (hW : IsOpen W) (hW₁ : IsOpen W₁) (hsubW : W₁ ⊆ W)
    (R r d : ℝ) (F G : E → ℝ → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ F z.1 z.2) (W ×ˢ Ioo (-R) R))
    (hFd : ∀ p ∈ W, ∀ x ∈ Ioo (-R) R, HasDerivAt (F p) (deriv (F p) x) x)
    (hsub : Icc (-r) r ⊆ Ioo (-R) R)
    (hbound : ∀ p ∈ W₁, ∀ x ∈ Icc (-r) r,
      (1 / 2 : ℝ) < deriv (F p) x ∧ deriv (F p) x < 2)
    (hmono : ∀ p ∈ W₁, StrictMonoOn (F p) (Icc (-r) r))
    (hGspec : ∀ p ∈ W₁, ∀ y ∈ Ioo (-d) d, G p y ∈ Ioo (-r) r ∧ F p (G p y) = y) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ G z.1 z.2) (W₁ ×ˢ Ioo (-d) d) := by
  let S := W ×ˢ Ioo (-R) R
  have hS : IsOpen S := hW.prod isOpen_Ioo
  apply (hW₁.prod isOpen_Ioo).contDiffOn_iff.mpr
  intro z hz
  let x := G z.1 z.2
  have hx := hGspec z.1 hz.1 z.2 hz.2
  let K : (E × ℝ) × ℝ → ℝ := fun v ↦ F v.1.1 v.2 - v.1.2
  have hK : ContDiffAt ℝ ∞ K (z, x) := by
    have hs := hF.contDiffAt (hS.mem_nhds
      (show (z.1, x) ∈ S from ⟨(hsubW hz.1), hsub (Ioo_subset_Icc_self hx.1)⟩))
    exact (hs.comp (z, x)
      (show ContDiffAt ℝ ∞ (fun v : (E × ℝ) × ℝ ↦ (v.1.1, v.2)) (z, x)
        from contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  have hKd : fderiv ℝ K (z, x) (0, 1) = deriv (F z.1) x := by
    have hc : HasDerivAt (fun t : ℝ ↦ (z, t)) (0, 1) x := by
      exact (hasDerivAt_const x z).prodMk (hasDerivAt_id x)
    have h₁ := (hK.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x hc
    have h₂ := (hFd z.1 (hsubW hz.1) x (hsub (Ioo_subset_Icc_self hx.1))).sub_const z.2
    exact h₁.unique h₂
  have hpos : 0 < deriv (F z.1) x := by
    have := (hbound z.1 hz.1 x (Ioo_subset_Icc_self hx.1)).1
    linarith
  have hi : (fderiv ℝ K (z, x) ∘L ContinuousLinearMap.inr ℝ (E × ℝ) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv (F z.1) x) hpos.ne'), ?_⟩
    apply ContinuousLinearMap.ext
    intro t
    change t * deriv (F z.1) x = fderiv ℝ K (z, x) (0, t)
    have ht : ((0 : E × ℝ), t) = t • ((0 : E × ℝ), (1 : ℝ)) := by simp
    rw [ht, map_smul, hKd]
    rfl
  let φ := hK.implicitFunction (by simp) hi
  have hφ0 : φ z = x := hK.implicitFunction_apply_self (by simp) hi
  have hφ : ContDiffAt ℝ ∞ φ z := hK.contDiffAt_implicitFunction (by simp) hi
  have hφmem : ∀ᶠ v in 𝓝 z, φ v ∈ Ioo (-r) r :=
    hφ.continuousAt.preimage_mem_nhds (by simpa only [hφ0] using isOpen_Ioo.mem_nhds hx.1)
  have hφeq := hK.eventually_apply_implicitFunction (by simp) hi
  apply hφ.congr_of_eventuallyEq
  filter_upwards [(hW₁.prod isOpen_Ioo).mem_nhds hz, hφmem, hφeq] with v hv hm he
  apply (hmono v.1 hv.1).injOn (Ioo_subset_Icc_self (hGspec v.1 hv.1 v.2 hv.2).1)
    (Ioo_subset_Icc_self hm)
  rw [(hGspec v.1 hv.1 v.2 hv.2).2]
  change F v.1 (φ v) - v.2 = F z.1 x - z.2 at he
  dsimp [x] at he
  rw [hx.2] at he
  linarith

/-- Uniform inverse intervals and quadratic estimates for a smooth family tangent to identity.

Source: `coord/PROOF_ROUTE.md`, Section 2 item 4, expanding the axis-coordinate
construction in the proof of Lemma 2.3, original TeX §2.4 lines 265–267.
DAG node: `G09B_NormalizedSmoothInverse`.

Proof: The scalar partial derivative is jointly smooth, by evaluating the joint
Fréchet derivative on (0,1). Its value along the zero section is one. Apply the
compact tube lemma to the open locus 1/2 < partial_x F < 2 inside the given domain.
Choose an open W1 containing P and 0 < r < R with W1 times [-r,r] in that locus.
Both F and F-x/2 are strictly increasing on this closed interval, by the derivative
criterion. Their values at zero show F(-r)<-r/2 and r/2<F(r). The intermediate
value theorem gives the exact image of (-r,r), containing (-r/4,r/4).
Choose its unique preimage to define G, with arbitrary value outside this image.
At each (p,y), apply the smooth implicit function theorem to F(p,x)-y. The scalar
partial derivative is nonzero. The implicit solution equals G near (p,y), since
continuity keeps it in (-r,r) and strict monotonicity gives uniqueness. This proves
joint smoothness on the full common output domain. Differentiate F(p,G(p,y))=y
to obtain G'=1/F'(p,G)>0. Uniqueness and the normalized jet give G(p,0)=0 and
G'(p,0)=1. Finally apply normalized_taylor to F and G on the compact parameter
set. Their offset is zero and slope one. Its punctured remainder u satisfies
|u|+|z*u'| <= A|z|; multiplying by |z| gives the quadratic value estimate and
using F'-1=u+z*u' gives the derivative estimate. Choose epsilon strictly below
both radii and both Taylor thresholds and C the maximum of the two constants.
At zero the jets imply both estimates directly. Empty P is permitted by the tube
lemma and all subsequent statements on W1; no parameter nonemptiness is used.
-/
theorem normalized_smooth_inverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P W : Set E) (hP : IsCompact P) (hW : IsOpen W) (hPW : P ⊆ W)
    (R : ℝ) (hR : 0 < R) (F : E → ℝ → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ F z.1 z.2) (W ×ˢ Ioo (-R) R))
    (hjet : ∀ p ∈ W, F p 0 = 0 ∧ deriv (F p) 0 = 1) :
    ∃ (W₁ : Set E) (r d : ℝ) (G : E → ℝ → ℝ) (C ε : ℝ),
      IsOpen W₁ ∧ P ⊆ W₁ ∧ W₁ ⊆ W ∧ 0 < r ∧ r < R ∧ 0 < d ∧
      (∀ p ∈ W₁, ∀ x ∈ Icc (-r) r,
        (1 / 2 : ℝ) ≤ deriv (F p) x ∧ deriv (F p) x ≤ 2) ∧
      (∀ p ∈ W₁, StrictMonoOn (F p) (Ioo (-r) r)) ∧
      (∀ p ∈ W₁, F p '' Ioo (-r) r =
        Ioo (F p (-r)) (F p r)) ∧
      (∀ p ∈ W₁, Ioo (-d) d ⊆ F p '' Ioo (-r) r) ∧
      ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ G z.1 z.2) (W₁ ×ˢ Ioo (-d) d) ∧
      (∀ p ∈ W₁, ∀ y ∈ Ioo (-d) d,
        G p y ∈ Ioo (-r) r ∧ F p (G p y) = y) ∧
      (∀ p ∈ W₁, ∀ x ∈ Ioo (-r) r,
        F p x ∈ Ioo (-d) d → G p (F p x) = x) ∧
      (∀ p ∈ W₁, G p 0 = 0 ∧ deriv (G p) 0 = 1) ∧
      (∀ p ∈ W₁, ∀ y ∈ Ioo (-d) d,
        HasDerivAt (G p) (deriv (F p) (G p y))⁻¹ y ∧ 0 < deriv (G p) y) ∧
      (∀ p ∈ W₁, StrictMonoOn (G p) (Ioo (-d) d)) ∧
      0 ≤ C ∧ 0 < ε ∧ ε < r ∧ ε < d ∧
      (∀ f : E → ℝ → ℝ, (f = F ∨ f = G) →
        ∀ p ∈ P, ∀ z ∈ Icc (-ε) ε,
          |f p z - z| ≤ C * z ^ 2 ∧ |deriv (f p) z - 1| ≤ C * |z|) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let S := W ×ˢ Ioo (-R) R
  have hS : IsOpen S := hW.prod isOpen_Ioo
  have hzero : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  have hpartial : ∀ p ∈ W, ∀ x ∈ Ioo (-R) R,
      HasDerivAt (F p) ((fderiv ℝ (fun z : E × ℝ ↦ F z.1 z.2) (p, x)) (0, 1)) x := by
    intro p hp x hx
    have hd := (hF.differentiableOn (by simp)).differentiableAt
      (hS.mem_nhds (show (p, x) ∈ S from ⟨hp, hx⟩))
    exact hd.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x p).prodMk (hasDerivAt_id x))
  have hFd : ∀ p ∈ W, ∀ x ∈ Ioo (-R) R, HasDerivAt (F p) (deriv (F p) x) x :=
    fun p hp x hx ↦ (hpartial p hp x hx).differentiableAt.hasDerivAt
  have hA : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ deriv (F z.1) z.2) S := by
    apply ((hF.fderiv_of_isOpen hS (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
      (contDiffOn_const (c := (0, 1)))).congr
    intro z hz
    exact (hpartial z.1 hz.1 z.2 hz.2).deriv
  let N := S ∩ (fun z : E × ℝ ↦ deriv (F z.1) z.2) ⁻¹' Ioo (1/2 : ℝ) 2
  have hN : IsOpen N := hA.continuousOn.isOpen_inter_preimage hS isOpen_Ioo
  have hPN : P ×ˢ ({0} : Set ℝ) ⊆ N := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    have : x = 0 := hx
    subst x
    exact ⟨⟨hPW hp, hzero⟩, by simp [(hjet p (hPW hp)).2]; norm_num⟩
  obtain ⟨U, V, hU, hV, hPU, h0V, hUV⟩ :=
    generalized_tube_lemma hP isCompact_singleton hN hPN
  have hzV : (0 : ℝ) ∈ V := h0V (mem_singleton 0)
  obtain ⟨a, ha, haV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hzV)
  let r := min R a / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R := by dsimp [r]; have := min_le_left R a; linarith
  have hra : r < a := by dsimp [r]; have := min_le_right R a; linarith
  let W₁ := U ∩ W
  have hW₁ : IsOpen W₁ := hU.inter hW
  have hPW₁ : P ⊆ W₁ := fun p hp ↦ ⟨hPU hp, hPW hp⟩
  have hsub : Icc (-r) r ⊆ Ioo (-R) R := by intro x hx; constructor <;> linarith [hx.1, hx.2]
  have hbound : ∀ p ∈ W₁, ∀ x ∈ Icc (-r) r,
      (1 / 2 : ℝ) < deriv (F p) x ∧ deriv (F p) x < 2 := by
    intro p hp x hx
    have hxV : x ∈ V := haV (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hx.1, hx.2])
    exact (hUV (show (p, x) ∈ U ×ˢ V from ⟨hp.1, hxV⟩)).2
  have hFc : ∀ p ∈ W₁, ContinuousOn (F p) (Icc (-r) r) := by
    intro p hp
    exact hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx ↦ ⟨hp.2, hsub hx⟩)
  have hmono : ∀ p ∈ W₁, StrictMonoOn (F p) (Icc (-r) r) := by
    intro p hp
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hFc p hp)
    intro x hx
    have := (hbound p hp x (interior_subset hx)).1
    linarith
  have hmono₂ : ∀ p ∈ W₁, StrictMonoOn (fun x ↦ F p x - x / 2) (Icc (-r) r) := by
    intro p hp
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ((hFc p hp).sub (by fun_prop))
    intro x hx
    have hdx := ((hFd p hp.2 x (hsub (interior_subset hx))).sub
      ((hasDerivAt_id x).div_const 2)).deriv
    simp only [id_eq] at hdx
    rw [hdx]
    have := (hbound p hp x (interior_subset hx)).1
    linarith
  have himage : ∀ p ∈ W₁, F p '' Ioo (-r) r = Ioo (F p (-r)) (F p r) :=
    fun p hp ↦ (hFc p hp).image_Ioo_of_strictMonoOn (by linarith) (hmono p hp)
  let d := r / 4
  have hd : 0 < d := by dsimp [d]; positivity
  have hcover : ∀ p ∈ W₁, Ioo (-d) d ⊆ F p '' Ioo (-r) r := by
    intro p hp y hy
    rw [himage p hp]
    have hlo := hmono₂ p hp (show -r ∈ Icc (-r) r from ⟨le_rfl, by linarith⟩)
      (show 0 ∈ Icc (-r) r from ⟨by linarith, hr.le⟩) (by linarith : -r < 0)
    have hhi := hmono₂ p hp (show 0 ∈ Icc (-r) r from ⟨by linarith, hr.le⟩)
      (show r ∈ Icc (-r) r from ⟨by linarith, le_rfl⟩) hr
    dsimp only at hlo hhi
    rw [(hjet p hp.2).1] at hlo hhi
    dsimp [d] at hy
    constructor <;> linarith [hy.1, hy.2]
  let G : E → ℝ → ℝ := fun p y ↦
    if H : ∃ x ∈ Ioo (-r) r, F p x = y then H.choose else 0
  have hGspec : ∀ p ∈ W₁, ∀ y ∈ Ioo (-d) d,
      G p y ∈ Ioo (-r) r ∧ F p (G p y) = y := by
    intro p hp y hy
    have H : ∃ x ∈ Ioo (-r) r, F p x = y := hcover p hp hy
    simpa only [G, dite_eq_left H] using H.choose_spec
  have hleft : ∀ p ∈ W₁, ∀ x ∈ Ioo (-r) r,
      F p x ∈ Ioo (-d) d → G p (F p x) = x := by
    intro p hp x hx hy
    exact (hmono p hp).injOn (Ioo_subset_Icc_self (hGspec p hp _ hy).1)
      (Ioo_subset_Icc_self hx) (hGspec p hp _ hy).2
  have hGzero : ∀ p ∈ W₁, G p 0 = 0 := by
    intro p hp
    have := hleft p hp 0 ⟨by linarith, hr⟩
    simpa [(hjet p hp.2).1] using this (by simpa [(hjet p hp.2).1] using
      (show (0 : ℝ) ∈ Ioo (-d) d from ⟨by linarith, hd⟩))
  have hGs := smooth_monotone_local_inverse W W₁ hW hW₁ inter_subset_right R r d F G
    hF hFd hsub hbound hmono hGspec
  have hGd : ∀ p ∈ W₁, ∀ y ∈ Ioo (-d) d,
      HasDerivAt (G p) (deriv (F p) (G p y))⁻¹ y ∧ 0 < deriv (G p) y := by
    intro p hp y hy
    have hx := hGspec p hp y hy
    have hpos : 0 < deriv (F p) (G p y) := by
      have := (hbound p hp _ (Ioo_subset_Icc_self hx.1)).1
      linarith
    have hc : ContinuousAt (G p) y :=
      (hGs.continuousOn.continuousAt ((hW₁.prod isOpen_Ioo).mem_nhds
        (show (p, y) ∈ W₁ ×ˢ Ioo (-d) d from ⟨hp, hy⟩))).comp
        (continuousAt_const.prodMk continuousAt_id)
    have hdG := (hFd p hp.2 _ (hsub (Ioo_subset_Icc_self hx.1))).of_local_left_inverse
      hc hpos.ne' (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hy)
        (fun t ht ↦ (hGspec p hp t ht).2))
    exact ⟨hdG, by rw [hdG.deriv]; positivity⟩
  have hGjet : ∀ p ∈ W₁, G p 0 = 0 ∧ deriv (G p) 0 = 1 := by
    intro p hp
    refine ⟨hGzero p hp, ?_⟩
    rw [(hGd p hp 0 ⟨by linarith, hd⟩).1.deriv, hGzero p hp, (hjet p hp.2).2, inv_one]
  have hGmono : ∀ p ∈ W₁, StrictMonoOn (G p) (Ioo (-d) d) := by
    intro p hp y hy z hz hyz
    apply lt_of_not_ge
    intro hge
    have := (hmono p hp).monotoneOn
      (Ioo_subset_Icc_self (hGspec p hp z hz).1)
      (Ioo_subset_Icc_self (hGspec p hp y hy).1) hge
    rw [(hGspec p hp z hz).2, (hGspec p hp y hy).2] at this
    exact (not_le_of_gt hyz) this
  suffices H : ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ε < r ∧ ε < d ∧
      (∀ f : E → ℝ → ℝ, (f = F ∨ f = G) →
        ∀ p ∈ P, ∀ z ∈ Icc (-ε) ε,
          |f p z - z| ≤ C * z ^ 2 ∧ |deriv (f p) z - 1| ≤ C * |z|) by
    obtain ⟨C, ε, hC⟩ := H
    exact ⟨W₁, r, d, G, C, ε, hW₁, hPW₁, inter_subset_right, hr, hrR, hd,
      fun p hp x hx ↦ ⟨(hbound p hp x hx).1.le, (hbound p hp x hx).2.le⟩,
      fun p hp ↦ (hmono p hp).mono Ioo_subset_Icc_self, himage, hcover, hGs, hGspec,
      hleft, hGjet, hGd, hGmono, hC⟩
  obtain ⟨AF, δF, hAF, hδF, _, hEF⟩ :=
    normalized_quadratic_estimates P hP F W hW hPW R hR hF hjet
  obtain ⟨AG, δG, hAG, hδG, _, hEG⟩ :=
    normalized_quadratic_estimates P hP G W₁ hW₁ hPW₁ d hd hGs hGjet
  let ε := min (min r d) (min δF δG) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεr : ε < r := by
    have := min_le_left (min r d) (min δF δG)
    have := min_le_left r d
    dsimp [ε] at hε ⊢
    linarith
  have hεd : ε < d := by
    have := min_le_left (min r d) (min δF δG)
    have := min_le_right r d
    dsimp [ε] at hε ⊢
    linarith
  have hεF : ε < δF := by
    have := min_le_right (min r d) (min δF δG)
    have := min_le_left δF δG
    dsimp [ε] at hε ⊢
    linarith
  have hεG : ε < δG := by
    have := min_le_right (min r d) (min δF δG)
    have := min_le_right δF δG
    dsimp [ε] at hε ⊢
    linarith
  refine ⟨max AF AG, ε, le_trans hAF (le_max_left _ _), hε, hεr, hεd, ?_⟩
  intro f hf p hp z hz
  have hzε : |z| ≤ ε := abs_le.mpr hz
  rcases hf with rfl | rfl
  · have he := hEF p hp z (hzε.trans_lt hεF)
    exact ⟨he.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg z)),
      he.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg z))⟩
  · have he := hEG p hp z (hzε.trans_lt hεG)
    exact ⟨he.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg z)),
      he.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg z))⟩

end Hilbert16
