/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.LocalPassage
public import LeanPool.Hilbert16.Target

/-! # Finite passage germs in the physical plane
Source: manuscript §2.4, lines 269–274. -/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16

/-- A finite regular reference orbit gives a smooth scalar passage on the original
plane sections. This is `localPassage` transported through `finTwoArrow` and restricted
to its forward conclusions. Source: manuscript §2.4, lines 269–274.
DAG: G11_PlaneRegularPassageGerm. -/
theorem planeRegularPassageGerm
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (p₀ : Q) (X : Q → Hilbert16Target.Plane → Hilbert16Target.Plane)
    (hU : IsOpen U) (hp₀ : p₀ ∈ U)
    (hX : ContDiff ℝ ∞ (fun z : Q × Hilbert16Target.Plane ↦ X z.1 z.2))
    (r₀ : ℝ) (hr₀ : 0 < r₀) (i o : Q → ℝ → Hilbert16Target.Plane)
    (hi : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ i z.1 z.2) (U ×ˢ Ioo (-r₀) r₀))
    (ho : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ o z.1 z.2) (U ×ˢ Ioo (-r₀) r₀))
    (hi_inj : ∀ p ∈ U, InjOn (i p) (Ioo (-r₀) r₀))
    (ho_inj : ∀ p ∈ U, InjOn (o p) (Ioo (-r₀) r₀))
    (hi_trans : (deriv (i p₀) 0) 0 * X p₀ (i p₀ 0) 1 -
      (deriv (i p₀) 0) 1 * X p₀ (i p₀ 0) 0 ≠ 0)
    (ho_trans : (deriv (o p₀) 0) 0 * X p₀ (o p₀ 0) 1 -
      (deriv (o p₀) 0) 1 * X p₀ (o p₀ 0) 0 ≠ 0)
    (hpath : ∃ (L : ℝ) (α : ℝ → Hilbert16Target.Plane), 0 < L ∧
      α 0 = i p₀ 0 ∧ α L = o p₀ 0 ∧ Function.Injective α ∧
      (∀ t, HasDerivAt α (X p₀ (α t)) t) ∧ (∀ t, X p₀ (α t) ≠ 0)) :
    ∃ (A : Set (Q × ℝ)) (f τ : Q → ℝ → ℝ),
      IsOpen A ∧ (p₀, 0) ∈ A ∧ A ⊆ U ×ˢ Ioo (-r₀) r₀ ∧
      ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ f z.1 z.2) A ∧
      ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ τ z.1 z.2) A ∧
      f p₀ 0 = 0 ∧ deriv (f p₀) 0 ≠ 0 ∧
      ∀ p x, (p, x) ∈ A → f p x ∈ Ioo (-r₀) r₀ ∧ 0 < τ p x ∧
        ∃ α : ℝ → Hilbert16Target.Plane,
          IsIntegralCurveOn α (fun _ ↦ X p) (Icc 0 (τ p x)) ∧
          α 0 = i p x ∧ α (τ p x) = o p (f p x) := by
  let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let Y : Q → (ℝ × ℝ) → (ℝ × ℝ) := fun p z ↦ E (X p (E.symm z))
  have hY : ContDiff ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ Y z.1 z.2) :=
    E.contDiff.comp (hX.comp (contDiff_fst.prodMk (E.symm.contDiff.comp contDiff_snd)))
  have hzero : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨neg_neg_of_pos hr₀, hr₀⟩
  have hdi : HasDerivAt (i p₀) (deriv (i p₀) 0) 0 := by
    exact (((hi.contDiffAt ((hU.prod isOpen_Ioo).mem_nhds ⟨hp₀, hzero⟩)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
  have hdo : HasDerivAt (o p₀) (deriv (o p₀) 0) 0 := by
    exact (((ho.contDiffAt ((hU.prod isOpen_Ioo).mem_nhds ⟨hp₀, hzero⟩)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
  have hEi : deriv (fun x ↦ E (i p₀ x)) 0 = E (deriv (i p₀) 0) := by
    convert! (E.hasFDerivAt.comp_hasDerivAt 0 hdi).deriv using 1
  have hEo : deriv (fun x ↦ E (o p₀ x)) 0 = E (deriv (o p₀) 0) := by
    convert! (E.hasFDerivAt.comp_hasDerivAt 0 hdo).deriv using 1
  obtain ⟨L, α, hL, hstart, hend, _, hode, hreg⟩ := hpath
  obtain ⟨V, r, R, w, ε, K, P, θ, c, sign, hV, hpV, hVU, hr, hrr₀, hR, hRr₀,
    hw, hwL, hε, hK, hαK, hregular, hsource, htarget, hPf, hPi, hPs, hPis, hPbase,
    hθs, hθbase, hθmem, hcs, hcstart, hcend, hcode, hcmem, hcref, hhit, hderiv,
    hsign, hpos, hinv, hback, hfirst⟩ := localPassage U p₀ univ Y hU hp₀ isOpen_univ
      hY.contDiffOn L (fun t ↦ E (α t)) hL
      (fun t _ ↦ by
        convert! E.hasFDerivAt.comp_hasDerivAt t (hode t) using 1; simp [Y])
      (fun _ _ ↦ mem_univ _) (fun t _ ↦ by simpa [Y] using hreg t)
      r₀ hr₀ (fun p x ↦ E (i p x)) (fun p x ↦ E (o p x))
      (E.contDiff.comp_contDiffOn hi) (E.contDiff.comp_contDiffOn ho)
      (fun p hp x hx y hy heq ↦ hi_inj p hp hx hy (E.injective heq))
      (fun p hp x hx y hy heq ↦ ho_inj p hp hx hy (E.injective heq))
      (fun _ _ _ _ ↦ mem_univ _) (fun _ _ _ _ ↦ mem_univ _)
      (by rw [hstart]) (by rw [hend])
      (by rw [hEi, hstart]; simp only [Y, E.symm_apply_apply]; convert! hi_trans using 1)
      (by rw [hEo, hend]; simp only [Y, E.symm_apply_apply]; convert! ho_trans using 1)
  have hb : (p₀, (0 : ℝ)) ∈ P.source := by
    rw [hsource]; exact ⟨hpV, neg_neg_of_pos hr, hr⟩
  refine ⟨P.source, (fun p x ↦ (P (p, x)).2), θ, P.open_source, hb, ?_,
    hPs.snd, hθs, congrArg Prod.snd hPbase, hderiv _ hb, ?_⟩
  · intro z hz
    have hz' := hsource ▸ hz
    exact ⟨hVU hz'.1, lt_trans (neg_lt_neg hrr₀) hz'.2.1, hz'.2.2.trans hrr₀⟩
  · intro p x hx
    have ht := hθmem (p, x) hx
    have hm := (htarget (P.map_source hx)).2
    refine ⟨⟨lt_trans (neg_lt_neg hRr₀) hm.1, hm.2.trans hRr₀⟩,
      by linarith [ht.1], fun t ↦ E.symm (c p x t), ?_, ?_, ?_⟩
    · intro t ht'
      have htJ : t ∈ Ioo (-ε) (L + w + ε) := by
        constructor <;> linarith [ht'.1, ht'.2, ht.2]
      have hd := E.symm.hasFDerivAt.comp_hasDerivAt t (hcode (p, x) hx t htJ)
      convert! hd.hasDerivWithinAt using 1; simp [Y]
    · simpa only [E.symm_apply_apply] using congrArg E.symm (hcstart (p, x) hx)
    · simpa only [E.symm_apply_apply] using congrArg E.symm (hcend (p, x) hx)

end Hilbert16
