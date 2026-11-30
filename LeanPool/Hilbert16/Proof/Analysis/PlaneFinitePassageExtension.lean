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

/-! # Smooth extension of a finite flight between physical plane sections
Source: manuscript §2.4, lines 265–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16
open Hilbert16Target (Plane)

/-- A closed reference solution between transverse smooth moving sections has a jointly
smooth local extension, including a smooth positive duration and outgoing coordinate.
Source: manuscript §2.4, lines 265–280, expanding finite-time ODE dependence and transverse
hitting. First extend the closed reference solution with smoothNonautonomousFlow. Uniqueness
against a constant equilibrium solution proves regularity throughout the reference interval.
Apply localPassage after the continuous linear plane equivalence, then pull back its solution.
Only within derivatives of the supplied path are required at the two original endpoints;
its arbitrary extension outside the closed flight is never differentiated. -/
theorem planeFinitePassageExtension
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (p₀ : Q) (X : Q → Plane → Plane)
    (hU : IsOpen U) (hp₀ : p₀ ∈ U)
    (hX : ContDiff ℝ ∞ (fun z : Q × Plane ↦ X z.1 z.2))
    (r₀ : ℝ) (hr₀ : 0 < r₀) (i o : Q → ℝ → Plane)
    (hi : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ i z.1 z.2) (U ×ˢ Ioo (-r₀) r₀))
    (ho : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ o z.1 z.2) (U ×ˢ Ioo (-r₀) r₀))
    (hi_inj : ∀ p ∈ U, InjOn (i p) (Ioo (-r₀) r₀))
    (ho_inj : ∀ p ∈ U, InjOn (o p) (Ioo (-r₀) r₀))
    (hi_trans : (deriv (i p₀) 0) 0 * X p₀ (i p₀ 0) 1 -
      (deriv (i p₀) 0) 1 * X p₀ (i p₀ 0) 0 ≠ 0)
    (ho_trans : (deriv (o p₀) 0) 0 * X p₀ (o p₀ 0) 1 -
      (deriv (o p₀) 0) 1 * X p₀ (o p₀ 0) 0 ≠ 0)
    (L : ℝ) (γ : ℝ → Plane) (hL : 0 < L)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ X p₀) (Icc 0 L))
    (hstart : γ 0 = i p₀ 0) (hend : γ L = o p₀ 0) :
    ∃ (A : Set (Q × ℝ)) (f g : Q × ℝ → ℝ) (c : (Q × ℝ) → ℝ → Plane)
      (J : Set ℝ),
      IsOpen A ∧ (p₀, 0) ∈ A ∧ A ⊆ U ×ˢ Ioo (-r₀) r₀ ∧
      ContDiffOn ℝ ∞ f A ∧ ContDiffOn ℝ ∞ g A ∧ IsOpen J ∧
      ContDiffOn ℝ ∞ (fun z : (Q × ℝ) × ℝ ↦ c z.1 z.2) (A ×ˢ J) ∧
      g (p₀, 0) = L ∧ (∀ t ∈ Icc 0 L, c (p₀, 0) t = γ t) ∧
      ∀ z ∈ A, Icc 0 (g z) ⊆ J ∧ f z ∈ Ioo (-r₀) r₀ ∧ 0 < g z ∧
        IsIntegralCurveOn (c z) (fun _ ↦ X z.1) (Icc 0 (g z)) ∧
        c z 0 = i z.1 z.2 ∧ c z (g z) = o z.1 (f z) := by
  obtain ⟨δ, W, Φ, hδ, hW, hbase, _, hΦ, _, _, hΦode, href, _⟩ :=
    smoothNonautonomousFlow univ (fun p _ x ↦ X p x) isOpen_univ
      (hX.comp (contDiff_fst.prodMk contDiff_snd.snd)).contDiffOn
      0 L 0 p₀ γ hL.le ⟨le_rfl, hL.le⟩ hγ.continuousOn
      (fun t ht ↦ (hγ t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun _ _ ↦ mem_univ _)
  let α := Φ (p₀, 0, γ 0)
  have hα (t : ℝ) (ht : t ∈ Icc 0 L) : HasDerivAt α (X p₀ (α t)) t :=
    hΦode _ hbase t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hαref : ∀ t ∈ Icc 0 L, α t = γ t := href
  have hreg : ∀ t ∈ Icc 0 L, X p₀ (α t) ≠ 0 := by
    intro t ht heq
    have hX₀ : ContDiff ℝ ∞ (X p₀) :=
      hX.comp (contDiff_const.prodMk contDiff_id)
    have hconst : EqOn α (fun _ ↦ α t) (Icc 0 L) :=
      continuousEndpointUniqueness univ (X p₀) isOpen_univ
        (hX₀.of_le (by simp)).contDiffOn (Icc 0 L) inferInstance t ht
        α (fun _ ↦ α t) (fun t ht ↦ (hα t ht).continuousAt.continuousWithinAt)
        continuousOn_const (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
        (fun t ht ↦ hα t (interior_subset ht))
        (fun t _ ↦ by simpa only [heq] using hasDerivAt_const t (α _)) rfl
    have hz : X p₀ (i p₀ 0) = 0 := by
      rw [← hstart, ← hαref 0 ⟨le_rfl, hL.le⟩, hconst ⟨le_rfl, hL.le⟩]
      exact heq
    apply hi_trans
    simp [hz]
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
  have hαstart : α 0 = i p₀ 0 := (href 0 ⟨le_rfl, hL.le⟩).trans hstart
  have hαend : α L = o p₀ 0 := (href L ⟨hL.le, le_rfl⟩).trans hend
  obtain ⟨V, r, R, w, ε, K, P, θ, c, sign, hV, hpV, hVU, hr, hrr₀, hR, hRr₀,
    hw, hwL, hε, hK, hαK, hregular, hsource, htarget, hPf, hPi, hPs, hPis, hPbase,
    hθs, hθbase, hθmem, hcs, hcstart, hcend, hcode, hcmem, hcref, _⟩ :=
    localPassage U p₀ univ Y hU hp₀ isOpen_univ hY.contDiffOn L
      (fun t ↦ E (α t)) hL
      (fun t ht ↦ by
        convert! E.hasFDerivAt.comp_hasDerivAt t (hα t ht) using 1; simp [Y])
      (fun _ _ ↦ mem_univ _) (fun t ht ↦ by simpa [Y] using hreg t ht)
      r₀ hr₀ (fun p x ↦ E (i p x)) (fun p x ↦ E (o p x))
      (E.contDiff.comp_contDiffOn hi) (E.contDiff.comp_contDiffOn ho)
      (fun p hp x hx y hy heq ↦ hi_inj p hp hx hy (E.injective heq))
      (fun p hp x hx y hy heq ↦ ho_inj p hp hx hy (E.injective heq))
      (fun _ _ _ _ ↦ mem_univ _) (fun _ _ _ _ ↦ mem_univ _)
      (by rw [hαstart]) (by rw [hαend])
      (by rw [hEi, hαstart]; simp only [Y, E.symm_apply_apply]; convert! hi_trans using 1)
      (by rw [hEo, hαend]; simp only [Y, E.symm_apply_apply]; convert! ho_trans using 1)
  refine ⟨P.source, (fun z ↦ (P z).2), (fun z ↦ θ z.1 z.2),
    (fun z t ↦ E.symm (c z.1 z.2 t)), Ioo (-ε) (L + w + ε), P.open_source,
    ?_, ?_, hPs.snd, hθs, isOpen_Ioo, E.symm.contDiff.comp_contDiffOn hcs,
    hθbase, ?_, ?_⟩
  · rw [hsource]; exact ⟨hpV, neg_neg_of_pos hr, hr⟩
  · intro z hz
    have hz' := hsource ▸ hz
    exact ⟨hVU hz'.1, lt_trans (neg_lt_neg hrr₀) hz'.2.1, hz'.2.2.trans hrr₀⟩
  · intro t ht
    change E.symm (c p₀ 0 t) = γ t
    rw [hcref t ht, E.symm_apply_apply, hαref t ht]
  · intro z hz
    have ht := hθmem z hz
    have htime : Icc 0 (θ z.1 z.2) ⊆ Ioo (-ε) (L + w + ε) := by
      intro t ht'
      constructor <;> linarith [ht'.1, ht'.2, ht.2]
    have hm := (htarget (P.map_source hz)).2
    refine ⟨htime, ⟨lt_trans (neg_lt_neg hRr₀) hm.1, hm.2.trans hRr₀⟩,
      by linarith [ht.1], ?_, ?_, ?_⟩
    · intro t ht'
      have hd := E.symm.hasFDerivAt.comp_hasDerivAt t (hcode z hz t (htime ht'))
      convert! hd.hasDerivWithinAt using 1; simp [Y]
    · simpa only [E.symm_apply_apply] using congrArg E.symm (hcstart z hz)
    · simpa only [E.symm_apply_apply] using congrArg E.symm (hcend z hz)

end Hilbert16
