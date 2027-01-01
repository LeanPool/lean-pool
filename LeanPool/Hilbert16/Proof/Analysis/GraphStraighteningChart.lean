/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.GraphStraighteningFiberChart
public import LeanPool.Hilbert16.Proof.Analysis.SmoothInjectiveChart
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Common charts for smooth families of graphs

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
This supplies the domain and inverse-chart construction in G09A3, steps 1–5.
-/

@[expose] public section

noncomputable section
open Set
open scoped Topology ContDiff
namespace Hilbert16

private theorem derivative_of_product_chart
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (K : P → Q → Q) (q : P × Q) (A : Q ≃L[ℝ] Q)
    (hf : DifferentiableAt ℝ (fun w : P × Q ↦ (w.1, K w.1 w.2)) q)
    (hA : HasFDerivAt (K q.1) (A : Q →L[ℝ] Q) q.2) :
    ∃ E : (P × Q) ≃L[ℝ] (P × Q),
      HasFDerivAt (fun w : P × Q ↦ (w.1, K w.1 w.2))
        (E : (P × Q) →L[ℝ] (P × Q)) q := by
  let F : P × Q → P × Q := fun w ↦ (w.1, K w.1 w.2)
  let L := fderiv ℝ F q
  have hFd : HasFDerivAt F L q := hf.hasFDerivAt
  have hfst : (ContinuousLinearMap.fst ℝ P Q).comp L =
      ContinuousLinearMap.fst ℝ P Q := by
    exact hf.hasFDerivAt.fst.unique hasFDerivAt_fst
  have hsnd : (ContinuousLinearMap.snd ℝ P Q).comp
      (L.comp (ContinuousLinearMap.inr ℝ P Q)) = A := by
    have hslice : HasFDerivAt (fun w : Q ↦ F (q.1, w))
        (L.comp (ContinuousLinearMap.inr ℝ P Q)) q.2 :=
      hFd.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
    have hs := hslice.snd
    change HasFDerivAt (K q.1) _ q.2 at hs
    exact hs.unique hA
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro w hw
    have hp : w.1 = 0 := by
      have hh := congrArg (fun L : _ →L[ℝ] P ↦ L w) hfst
      simpa [ContinuousLinearMap.comp_apply, hw] using hh.symm
    have hz : w.2 = 0 := by
      apply A.injective
      have hh := congrArg (fun L : Q →L[ℝ] Q ↦ L w.2) hsnd
      have hw0 : (0, w.2) = w := by ext <;> simp [hp]
      simpa [ContinuousLinearMap.comp_apply, hw0, hw] using hh.symm
    exact Prod.ext hp hz
  let E : (P × Q) ≃L[ℝ] (P × Q) :=
    (LinearEquiv.ofBijective L.toLinearMap
      ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  exact ⟨E, hf.hasFDerivAt⟩

private theorem differentiableAt_parameter_slice {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {S : Set (P × ℝ)} (hS : IsOpen S) {g : P → ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ g q.1 q.2) S) {p : P} {t : ℝ} (hpt : (p, t) ∈ S) :
    DifferentiableAt ℝ (g p) t :=
  ((hg.contDiffAt (hS.mem_nhds hpt)).comp t
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)

private theorem contDiffOn_deriv_parameter_slice {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {S : Set (P × ℝ)} (hS : IsOpen S) {g : P → ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ g q.1 q.2) S) :
    ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ deriv (g q.1) q.2) S := by
  have hdg := (hg.fderiv_of_isOpen hS (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)).clm_apply
    (contDiffOn_const (c := ((0 : P), (1 : ℝ))))
  apply hdg.congr
  intro q hq
  have hc : DifferentiableAt ℝ (fun q : P × ℝ ↦ g q.1 q.2) q :=
    (hg.contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)
  have he := (hc.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).fderiv
  exact congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) he

private theorem shear_equiv_of_ne_zero (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (a b : ℝ)
    (he : ∀ w : ℝ × ℝ, L w = (w.1 + a * w.2, b * w.1 + w.2)) (hd : 1 - a * b ≠ 0) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = L := by
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro w hw
    have hw' : w.1 + a * w.2 = 0 ∧ b * w.1 + w.2 = 0 := by
      simpa only [he, Prod.mk_eq_zero] using hw
    have h2 : (1 - a * b) * w.2 = 0 := by nlinarith [congrArg (fun x ↦ b * x) hw'.1]
    have hz2 := (mul_eq_zero.mp h2).resolve_left hd
    apply Prod.ext
    · dsimp
      rw [hz2, mul_zero, add_zero] at hw'
      exact hw'.1
    · exact hz2
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv, rfl⟩

/-- The explicit graph coordinate map has one common source square, a common output
square, and jointly smooth fiber inverses on its full image near the base parameter.

Source: source §2.4, proof of `lem:dulac`, lines 265–267; expansion G09A3, steps 1–5.
The derivatives of both scalar graphs are jointly smooth, obtained by evaluating their
joint Fréchet derivatives on the fixed scalar direction. Composition gives joint smoothness
of `K`, `a`, and `b`. The state derivative is `(x,y) ↦ (x+a*y,b*x+y)`; its kernel is zero
when `d = 1-a*b` is nonzero, so finite dimensionality makes it a continuous linear equivalence.
The full augmented derivative of `F(p,z)=(p,K p z)` is also injective: its first component
forces a kernel vector's parameter part to vanish, and its state part then vanishes by the
state derivative's injectivity. This avoids needing an explicit parameter-derivative formula.

At the base point `d=1`. The inverse function theorem gives an injective joint neighborhood.
Continuity then provides a common product ball inside that neighborhood, the graph domain,
the preimage of `Ω`, and the locus `d>1/2`. Restricting to a smaller product yields one square
of radius `r<R`; the smooth injective chart theorem gives the actual smooth inverse on its
entire image. An output ball at the base point supplies a common output square after a second
parameter restriction. Its inverse stays in the original source square because the inverse
preserves parameters. A smaller closed parameter ball is compact and lies in that parameter
domain. Finally `graphStraighteningFiberChart` slices this joint chart into the asserted fiber
charts and proves their joint inverse smoothness on the exact image. The state derivative
formula and joint smoothness restrict to the resulting product domain.
-/
theorem graphStraighteningChart {m : ℕ}
    (U : Set (Fin m → ℝ)) (hU : IsOpen U) (p₀ : Fin m → ℝ) (hp₀ : p₀ ∈ U)
    (Ω : Set ((Fin m → ℝ) × (ℝ × ℝ))) (hΩ : IsOpen Ω)
    (hzero_mem : ∀ p ∈ U, (p, (0 : ℝ × ℝ)) ∈ Ω)
    (R : ℝ) (hR : 0 < R) (hs hu : (Fin m → ℝ) → ℝ → ℝ)
    (hhs : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × ℝ ↦ hs q.1 q.2)
      (U ×ˢ Ioo (-R) R))
    (hhu : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × ℝ ↦ hu q.1 q.2)
      (U ×ˢ Ioo (-R) R))
    (hjets : ∀ p ∈ U,
      hs p 0 = 0 ∧ hu p 0 = 0 ∧ deriv (hs p) 0 = 0 ∧ deriv (hu p) 0 = 0) :
    let K : (Fin m → ℝ) → (ℝ × ℝ) → (ℝ × ℝ) :=
      fun p z ↦ (z.1 + hu p z.2, z.2 + hs p z.1)
    let a : (Fin m → ℝ) → (ℝ × ℝ) → ℝ := fun p z ↦ deriv (hu p) z.2
    let b : (Fin m → ℝ) → (ℝ × ℝ) → ℝ := fun p z ↦ deriv (hs p) z.1
    let d : (Fin m → ℝ) → (ℝ × ℝ) → ℝ := fun p z ↦ 1 - a p z * b p z
    ∃ (V : Set (Fin m → ℝ)) (r ε δ : ℝ)
      (H : (Fin m → ℝ) → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      let P := Metric.closedBall p₀ ε
      let I := Ioo (-r) r
      let B := I ×ˢ I
      let C := Ioo (-δ) δ ×ˢ Ioo (-δ) δ
      let T := {q : (Fin m → ℝ) × (ℝ × ℝ) | q.1 ∈ V ∧ q.2 ∈ K q.1 '' B}
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧
      0 < r ∧ r < R ∧ 0 < ε ∧ P ⊆ V ∧ IsCompact P ∧ 0 < δ ∧
      IsOpen T ∧ V ×ˢ C ⊆ T ∧
      (∀ p ∈ V, (H p).source = B ∧ (H p).target = K p '' B ∧
        ∀ z : ℝ × ℝ, H p z = K p z) ∧
      (∀ p ∈ V, ∀ z ∈ B, (p, K p z) ∈ Ω ∧ (1 : ℝ) / 2 < d p z) ∧
      ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ K q.1 q.2) (V ×ˢ B) ∧
      ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ (H q.1).symm q.2) T ∧
      ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ a q.1 q.2) (V ×ˢ B) ∧
      ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ b q.1 q.2) (V ×ˢ B) ∧
      (∀ p ∈ V, ∀ z ∈ B, ∃ A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
        HasFDerivAt (K p) (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z ∧
        ∀ w : ℝ × ℝ, A w = (w.1 + a p z * w.2, b p z * w.1 + w.2)) := by
  classical
  intro K a b d
  let S := U ×ˢ Ioo (-R) R
  let B₀ := Ioo (-R) R ×ˢ Ioo (-R) R
  let D := U ×ˢ B₀
  have hS : IsOpen S := hU.prod isOpen_Ioo
  have hD : IsOpen D := hU.prod (isOpen_Ioo.prod isOpen_Ioo)
  have h0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_neg_of_pos hR, hR⟩
  have hD0 : (p₀, (0 : ℝ × ℝ)) ∈ D := ⟨hp₀, h0, h0⟩
  have ha : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ a q.1 q.2) D :=
    (contDiffOn_deriv_parameter_slice hS hhu).comp (contDiffOn_fst.prodMk contDiffOn_snd.snd)
      (fun (q : (Fin m → ℝ) × (ℝ × ℝ)) (hq : q ∈ D) ↦ ⟨hq.1, hq.2.2⟩)
  have hb : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ b q.1 q.2) D :=
    (contDiffOn_deriv_parameter_slice hS hhs).comp (contDiffOn_fst.prodMk contDiffOn_snd.fst)
      (fun (q : (Fin m → ℝ) × (ℝ × ℝ)) (hq : q ∈ D) ↦ ⟨hq.1, hq.2.1⟩)
  have hK : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ K q.1 q.2) D :=
    (contDiffOn_snd.fst.add (hhu.comp (contDiffOn_fst.prodMk contDiffOn_snd.snd)
      (fun (q : (Fin m → ℝ) × (ℝ × ℝ)) (hq : q ∈ D) ↦ ⟨hq.1, hq.2.2⟩))).prodMk
      (contDiffOn_snd.snd.add (hhs.comp (contDiffOn_fst.prodMk contDiffOn_snd.fst)
        (fun (q : (Fin m → ℝ) × (ℝ × ℝ)) (hq : q ∈ D) ↦ ⟨hq.1, hq.2.1⟩)))
  have hKd (p : Fin m → ℝ) (hp : p ∈ U) (z : ℝ × ℝ) (hz : z ∈ B₀) :
      DifferentiableAt ℝ (K p) z ∧ ∀ w : ℝ × ℝ,
        fderiv ℝ (K p) z w = (w.1 + a p z * w.2, b p z * w.1 + w.2) := by
    have hs' := (differentiableAt_parameter_slice hS hhs ⟨hp, hz.1⟩).hasDerivAt
    have hu' := (differentiableAt_parameter_slice hS hhu ⟨hp, hz.2⟩).hasDerivAt
    have hfirst := (hasFDerivAt_fst (p := z)).add
      (hu'.hasFDerivAt.comp z (hasFDerivAt_snd (p := z)))
    have hk := hfirst.prodMk
      ((hasFDerivAt_snd (p := z)).add (hs'.hasFDerivAt.comp z (hasFDerivAt_fst (p := z))))
    have hk' : HasFDerivAt (K p) _ z := hk
    refine ⟨hk'.differentiableAt, fun w ↦ ?_⟩
    rw [hk'.fderiv]
    simp [a, b, ContinuousLinearMap.comp_apply, mul_comm, add_comm]
  have hA (p : Fin m → ℝ) (hp : p ∈ U) (z : ℝ × ℝ) (hz : z ∈ B₀)
      (hd : d p z ≠ 0) : ∃ A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
        HasFDerivAt (K p) (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z ∧
          ∀ w : ℝ × ℝ, A w = (w.1 + a p z * w.2, b p z * w.1 + w.2) := by
    obtain ⟨hk, he⟩ := hKd p hp z hz
    obtain ⟨A, hA⟩ := shear_equiv_of_ne_zero (fderiv ℝ (K p) z) (a p z) (b p z) he hd
    exact ⟨A, hA ▸ hk.hasFDerivAt, fun w ↦ (congrArg (fun L ↦ L w) hA).trans (he w)⟩
  let F : ((Fin m → ℝ) × (ℝ × ℝ)) → ((Fin m → ℝ) × (ℝ × ℝ)) :=
    fun q ↦ (q.1, K q.1 q.2)
  have hF : ContDiffOn ℝ ∞ F D := contDiffOn_fst.prodMk hK
  have hfull (q : (Fin m → ℝ) × (ℝ × ℝ)) (hq : q ∈ D) (hd : d q.1 q.2 ≠ 0) :
      ∃ A : ((Fin m → ℝ) × (ℝ × ℝ)) ≃L[ℝ] ((Fin m → ℝ) × (ℝ × ℝ)),
        HasFDerivAt F (A : ((Fin m → ℝ) × (ℝ × ℝ)) →L[ℝ]
          ((Fin m → ℝ) × (ℝ × ℝ))) q := by
    obtain ⟨A, hA, _⟩ := hA q.1 hq.1 q.2 hq.2 hd
    have hf : DifferentiableAt ℝ F q :=
      (hF.contDiffAt (hD.mem_nhds hq)).differentiableAt (by simp)
    exact derivative_of_product_chart K q A hf hA
  have hKzero (p : Fin m → ℝ) (hp : p ∈ U) : K p 0 = 0 := by
    simp [K, (hjets p hp).1, (hjets p hp).2.1]
  have hd0 : d p₀ 0 = 1 := by
    simp [d, a, b, (hjets p₀ hp₀).2.2.1, (hjets p₀ hp₀).2.2.2]
  have hF0 : F (p₀, 0) = (p₀, 0) := by simp [F, hKzero p₀ hp₀]
  obtain ⟨A₀, hA₀⟩ := hfull (p₀, 0) hD0 (by rw [hd0]; norm_num)
  have hFc := hF.contDiffAt (hD.mem_nhds hD0)
  let e₀ := hFc.toOpenPartialHomeomorph F hA₀ (by simp)
  have he₀ : (p₀, (0 : ℝ × ℝ)) ∈ e₀.source :=
    hFc.mem_toOpenPartialHomeomorph_source hA₀ (by simp)
  have hdc : ContinuousAt (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ d q.1 q.2) (p₀, 0) :=
    ((contDiffOn_const.sub (ha.mul hb)).contDiffAt (hD.mem_nhds hD0)).continuousAt
  let O : Set ((Fin m → ℝ) × (ℝ × ℝ)) :=
    e₀.source ∩ D ∩ F ⁻¹' Ω ∩ {q | (1 : ℝ) / 2 < d q.1 q.2}
  have hO : O ∈ 𝓝 (p₀, (0 : ℝ × ℝ)) := by
    apply Filter.inter_mem
    · apply Filter.inter_mem
      · exact Filter.inter_mem (e₀.open_source.mem_nhds he₀) (hD.mem_nhds hD0)
      · exact hFc.continuousAt.preimage_mem_nhds
          (hΩ.mem_nhds (by rw [hF0]; exact hzero_mem p₀ hp₀))
    · exact hdc.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by rw [hd0]; norm_num))
  obtain ⟨ρ, hρ, hρO⟩ := Metric.mem_nhds_iff.mp hO
  let r := min ρ R / 2
  have hr : 0 < r := half_pos (lt_min hρ hR)
  have hrρ : r < ρ := (half_lt_self (lt_min hρ hR)).trans_le (min_le_left _ _)
  have hrR : r < R := (half_lt_self (lt_min hρ hR)).trans_le (min_le_right _ _)
  let V₁ := Metric.ball p₀ r
  let B := Ioo (-r) r ×ˢ Ioo (-r) r
  let D₁ := V₁ ×ˢ B
  have hB : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hV₁ : IsOpen V₁ := Metric.isOpen_ball
  have hD₁ : IsOpen D₁ := hV₁.prod hB
  have hB0 : (0 : ℝ × ℝ) ∈ B := ⟨⟨neg_neg_of_pos hr, hr⟩, ⟨neg_neg_of_pos hr, hr⟩⟩
  have hpV₁ : p₀ ∈ V₁ := Metric.mem_ball_self hr
  have hD₁O : D₁ ⊆ O := by
    intro q hq
    apply hρO
    have hstate : dist q.2 (0 : ℝ × ℝ) < r := by
      simpa only [Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero,
        sub_zero, max_lt_iff, abs_lt, B, Set.mem_prod, Set.mem_Ioo] using hq.2
    exact max_lt_iff.mpr ⟨(show dist q.1 p₀ < r from hq.1).trans hrρ, hstate.trans hrρ⟩
  have hD₁D : D₁ ⊆ D := fun _ hq ↦ (hD₁O hq).1.1.2
  have hD₁e : D₁ ⊆ e₀.source := fun _ hq ↦ (hD₁O hq).1.1.1
  have hD₁d : ∀ q ∈ D₁, d q.1 q.2 ≠ 0 := by
    intro q hq
    have hd : (1 : ℝ) / 2 < d q.1 q.2 := (hD₁O hq).2
    linarith
  have hinj₁ : InjOn F D₁ := e₀.injOn.mono hD₁e
  obtain ⟨e₁, he₁, he₁F, he₁smooth, he₁inv⟩ :=
    smoothInjectiveChart F D₁ hD₁ hinj₁ (hF.mono hD₁D)
      (fun q hq ↦ hfull q (hD₁D hq) (hD₁d q hq))
  have ht0 : (p₀, (0 : ℝ × ℝ)) ∈ e₁.target := by
    have hm := e₁.map_source (x := (p₀, (0 : ℝ × ℝ))) (by rw [he₁]; exact ⟨hpV₁, hB0⟩)
    simpa only [he₁F, hF0] using hm
  obtain ⟨τ, hτ, hτT⟩ := Metric.mem_nhds_iff.mp (e₁.open_target.mem_nhds ht0)
  let δ := τ / 2
  have hδ : 0 < δ := half_pos hτ
  have hδτ : δ < τ := half_lt_self hτ
  let V := V₁ ∩ Metric.ball p₀ δ
  have hV : IsOpen V := hV₁.inter Metric.isOpen_ball
  have hpV : p₀ ∈ V := ⟨hpV₁, Metric.mem_ball_self hδ⟩
  have hVU : V ⊆ U := fun p hp ↦ (hD₁D (a := (p, (0 : ℝ × ℝ))) ⟨hp.1, hB0⟩).1
  let D₂ := V ×ˢ B
  have hD₂ : IsOpen D₂ := hV.prod hB
  have hD₂D₁ : D₂ ⊆ D₁ := fun _ hq ↦ ⟨hq.1.1, hq.2⟩
  have hD₂D : D₂ ⊆ D := hD₂D₁.trans hD₁D
  obtain ⟨e₂, he₂, he₂F, he₂smooth, he₂inv⟩ :=
    smoothInjectiveChart F D₂ hD₂ (hinj₁.mono hD₂D₁) (hF.mono hD₂D)
      (fun q hq ↦ hfull q (hD₂D hq) (hD₁d q (hD₂D₁ hq)))
  have hcommon : V ×ˢ (Ioo (-δ) δ ×ˢ Ioo (-δ) δ) ⊆ e₂.target := by
    intro q hq
    have hqt : q ∈ e₁.target := by
      apply hτT
      have hstate : dist q.2 (0 : ℝ × ℝ) < δ := by
        simpa only [Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero,
          sub_zero, max_lt_iff, abs_lt, Set.mem_prod, Set.mem_Ioo] using hq.2
      exact max_lt_iff.mpr
        ⟨(show dist q.1 p₀ < δ from hq.1.2).trans hδτ, hstate.trans hδτ⟩
    have hx : e₁.symm q ∈ D₁ := by simpa only [he₁] using e₁.map_target hqt
    have hxy : F (e₁.symm q) = q := by simpa only [he₁F] using e₁.right_inv hqt
    have hp : (e₁.symm q).1 = q.1 := by
      simpa only [F] using congrArg Prod.fst hxy
    have hx₂ : e₁.symm q ∈ e₂.source := by
      rw [he₂]
      exact ⟨hp.symm ▸ hq.1, hx.2⟩
    have hm := e₂.map_source hx₂
    simpa only [he₂F, hxy] using hm
  obtain ⟨σ, hσ, hσV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hpV)
  let ε := σ / 2
  have hε : 0 < ε := half_pos hσ
  have hP : Metric.closedBall p₀ ε ⊆ V :=
    (Metric.closedBall_subset_ball (half_lt_self hσ)).trans hσV
  obtain ⟨H, hT, hH, hInv⟩ := graphStraighteningFiberChart V B hB K e₂ he₂
    (fun q ↦ congrFun he₂F q) he₂smooth he₂inv
  refine ⟨V, r, ε, δ, H, hV, hpV, hVU, hr, hrR, hε, hP,
    isCompact_closedBall p₀ ε, hδ, hT, ?_, hH, ?_, hK.mono hD₂D,
    hInv, ha.mono hD₂D, hb.mono hD₂D, ?_⟩
  · intro q hq
    have hqt := hcommon hq
    have hx : e₂.symm q ∈ D₂ := by simpa only [he₂] using e₂.map_target hqt
    have hxy : F (e₂.symm q) = q := by simpa only [he₂F] using e₂.right_inv hqt
    have hp : (e₂.symm q).1 = q.1 := by simpa only [F] using congrArg Prod.fst hxy
    refine ⟨hq.1, (e₂.symm q).2, hx.2, ?_⟩
    simpa only [F, hp] using congrArg Prod.snd hxy
  · intro p hp z hz
    have hq := hD₁O (hD₂D₁ (show (p, z) ∈ D₂ from ⟨hp, hz⟩))
    exact ⟨hq.1.2, hq.2⟩
  · intro p hp z hz
    exact hA p (hVU hp) z (hD₂D (show (p, z) ∈ D₂ from ⟨hp, hz⟩)).2
      (hD₁d (p, z) (hD₂D₁ ⟨hp, hz⟩))

end Hilbert16
