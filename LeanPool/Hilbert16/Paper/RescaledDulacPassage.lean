/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Paper.AxisNormalization
public import LeanPool.Hilbert16.Proof.Analysis.LogPassageEstimate
public import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Rescaling normalized axes to the unit passage square

Source: PROOF_ROUTE.md §2 item 4; manuscript §2.4, corrected draft Lemma 2.3 (published as Lemma
7.1).
The packet retains the actual orbit, its endpoint derivatives, and the continuous
weighted exit error needed when returning to the physical sections.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16

/-- Data retained from the logarithmic passage theorem after scaling the two axes.
Source: PROOF_ROUTE.md §2 item 4. All functions are data, with no postponed definitions. -/
structure RescaledDulacPassage {m : ℕ}
    (A : (Fin m → ℝ) → (ℝ × ℝ) → ℝ) (P : Set (Fin m → ℝ))
    (Ω : Set ((Fin m → ℝ) × (ℝ × ℝ))) (nuMin : ℝ)
    (N : AxisNormalization.Data A P Ω nuMin) (r eta : ℝ) where
  /-- Vector field of the specified local flow. -/
  X : (Fin m → ℝ) → ℝ → ℝ → ℝ
  /-- Remainder function in the normalized coordinates. -/
  error : (Fin m → ℝ) → ℝ → ℝ
  /-- Quantitative bound used by the accompanying estimates. -/
  K : ℝ
  K_pos : 0 < K
  initial : ∀ p ∈ P, ∀ s ∈ Ioo 0 1, X p s s = 1
  bounds : ∀ p ∈ P, ∀ s ∈ Ioo 0 1, ∀ y ∈ Icc s 1,
    0 < X p s y ∧ X p s y ≤ 1
  orbit_deriv : ∀ p ∈ P, ∀ s ∈ Ioo 0 1, ∀ y ∈ Icc s 1,
    HasDerivAt (X p s)
      (X p s y * (-A p (0, 0) + AxisNormalization.normalizedError A
        N.uChart.inverse N.vChart.inverse p
          (N.uChart.forward p r * X p s y, N.vChart.forward p r * y)) / y) y
  exit : ∀ p ∈ P, ∀ s ∈ Ioo 0 1,
    X p s 1 = s ^ A p (0, 0) * (1 + error p s)
  error_differentiable : ∀ p ∈ P, DifferentiableOn ℝ (error p) (Ioo 0 1)
  error_continuous : ContinuousOn (fun z ↦ error z.1 z.2) (P ×ˢ Ioo 0 1)
  error_deriv_continuous :
    ContinuousOn (fun z ↦ deriv (error z.1) z.2) (P ×ˢ Ioo 0 1)
  error_bound : ∀ p ∈ P, ∀ s ∈ Ioo 0 1,
    |error p s| + s * |deriv (error p) s| ≤ K * s ^ eta

/-- Fixed positive axis sections reduce the normalized equation to the unit square.
Source: PROOF_ROUTE.md §2 item 4; corrected manuscript draft Lemma 2.3 (published as Lemma 7.1).
Proof: the smooth rescaling `(p,x,y) ↦ (p,Phi(p,r)*x,Psi(p,r)*y)` pulls the
open normalized rectangle back to an open neighborhood of the closed unit square.
Both section values lie between zero and delta, so the mixed error bound scales by
at most delta squared. The scalar chain rule identifies the derivative in that bound.
Apply logPassageEstimate and retain its positive orbit, ordinary endpoint derivatives,
exit formula and weighted error. The supplied continuity of A(p,0) gives joint
continuity of the error and its scalar derivative. Empty P needs no special case. -/
theorem rescaled_dulac_passage {m : ℕ}
    (A : (Fin m → ℝ) → (ℝ × ℝ) → ℝ) (P : Set (Fin m → ℝ))
    (hP : IsCompact P) (Ω : Set ((Fin m → ℝ) × (ℝ × ℝ)))
    (nuMin nuMax : ℝ) (N : AxisNormalization.Data A P Ω nuMin)
    (hmin : 0 < nuMin)
    (hnu : ∀ p ∈ P, nuMin ≤ A p (0, 0) ∧ A p (0, 0) ≤ nuMax)
    (hcont : ContinuousOn (fun p ↦ A p (0, 0)) P)
    (decay eta delta r : ℝ) (hdecay : 0 < decay)
    (heta : 0 < eta) (heta_one : eta < 1) (heta_decay : eta < decay)
    (hdelta : 0 < delta) (hdeltab : delta ≤ N.boundRadius)
    (hdec : ∀ p ∈ P, ∀ z ∈ Icc 0 delta ×ˢ Icc 0 delta,
      decay ≤ A p (0, 0) - AxisNormalization.normalizedError A
        N.uChart.inverse N.vChart.inverse p z)
    (hr : 0 < r) (hrin : r < N.inputRadius)
    (hsections : ∀ p ∈ P, N.uChart.forward p r ∈ Ioo 0 delta ∧
      N.vChart.forward p r ∈ Ioo 0 delta) :
    Nonempty (RescaledDulacPassage A P Ω nuMin N r eta) := by
  let U₀ := fun p ↦ N.uChart.forward p r
  let V₀ := fun p ↦ N.vChart.forward p r
  let S := N.parameters ×ˢ (Set.univ : Set (ℝ × ℝ))
  let T := N.parameters ×ˢ
    (Ioo (-N.outputRadius) N.outputRadius ×ˢ Ioo (-N.outputRadius) N.outputRadius)
  let F := fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦
    (q.1, U₀ q.1 * q.2.1, V₀ q.1 * q.2.2)
  have hrmem : r ∈ Ioo (-N.inputRadius) N.inputRadius :=
    ⟨(neg_neg_of_pos N.inputRadius_pos).trans hr, hrin⟩
  have hUs : ContDiffOn ℝ ∞ U₀ N.parameters :=
    N.uChart.forward_smooth.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun p hp ↦ ⟨hp, hrmem⟩)
  have hVs : ContDiffOn ℝ ∞ V₀ N.parameters :=
    N.vChart.forward_smooth.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun p hp ↦ ⟨hp, hrmem⟩)
  have hF : ContDiffOn ℝ ∞ F S :=
    contDiffOn_fst.prodMk
      (((hUs.comp (s := S) contDiffOn_fst (fun _ hq ↦ hq.1)).mul contDiffOn_snd.fst).prodMk
        ((hVs.comp (s := S) contDiffOn_fst (fun _ hq ↦ hq.1)).mul contDiffOn_snd.snd))
  let O := S ∩ F ⁻¹' T
  have hO : IsOpen O := hF.continuousOn.isOpen_inter_preimage
    (N.parameters_open.prod isOpen_univ)
    (N.parameters_open.prod (isOpen_Ioo.prod isOpen_Ioo))
  let E := fun p x y ↦ AxisNormalization.normalizedError A
    N.uChart.inverse N.vChart.inverse p (U₀ p * x, V₀ p * y)
  have hE : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦
      E q.1 q.2.1 q.2.2) O :=
    N.error_smooth.comp (hF.mono inter_subset_left) (fun q hq ↦ hq.2)
  have hscaled (p) (hp : p ∈ P) (x y : ℝ) (hx : x ∈ Icc 0 1)
      (hy : y ∈ Icc 0 1) :
      (U₀ p * x, V₀ p * y) ∈ Icc 0 delta ×ˢ Icc 0 delta := by
    obtain ⟨hu, hv⟩ := hsections p hp
    exact ⟨⟨mul_nonneg hu.1.le hx.1,
      (mul_le_of_le_one_right hu.1.le hx.2).trans hu.2.le⟩,
      ⟨mul_nonneg hv.1.le hy.1,
      (mul_le_of_le_one_right hv.1.le hy.2).trans hv.2.le⟩⟩
  have houtput (z : ℝ × ℝ) (hz : z ∈ Icc 0 delta ×ˢ Icc 0 delta) :
      z ∈ Ioo (-N.outputRadius) N.outputRadius ×ˢ
        Ioo (-N.outputRadius) N.outputRadius :=
    ⟨⟨(neg_neg_of_pos N.outputRadius_pos).trans_le hz.1.1,
        hz.1.2.trans_lt (hdeltab.trans_lt N.boundRadius_lt)⟩,
      ⟨(neg_neg_of_pos N.outputRadius_pos).trans_le hz.2.1,
        hz.2.2.trans_lt (hdeltab.trans_lt N.boundRadius_lt)⟩⟩
  have hbox : P ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ O := by
    rintro ⟨p, x, y⟩ ⟨hp, hx, hy⟩
    exact ⟨⟨N.parameters_contains hp, mem_univ _⟩,
      N.parameters_contains hp, houtput _ (hscaled p hp x y hx hy)⟩
  have hmixed (p) (hp : p ∈ P) (x y : ℝ) (hx : x ∈ Icc 0 1)
      (hy : y ∈ Icc 0 1) :
      |E p x y| + |x * deriv (fun u ↦ E p u y) x| ≤ N.bound * delta ^ 2 * x * y := by
    have hz := hscaled p hp x y hx hy
    have hzb : (U₀ p * x, V₀ p * y) ∈
        Icc 0 N.boundRadius ×ˢ Icc 0 N.boundRadius :=
      ⟨⟨hz.1.1, hz.1.2.trans hdeltab⟩, ⟨hz.2.1, hz.2.2.trans hdeltab⟩⟩
    let B := fun u ↦ AxisNormalization.normalizedError A
      N.uChart.inverse N.vChart.inverse p (u, V₀ p * y)
    have hd : deriv (fun u ↦ E p u y) x = deriv B (U₀ p * x) * U₀ p := by
      change deriv (fun u ↦ B (U₀ p * u)) x = _
      rw [deriv_comp_mul_left]
      exact mul_comm _ _
    rw [hd]
    have hb := N.mixed_bound p hp _ hzb
    change |E p x y| + |U₀ p * x * deriv B (U₀ p * x)| ≤
      N.bound * (U₀ p * x) * (V₀ p * y) at hb
    calc
      _ = |E p x y| + |U₀ p * x * deriv B (U₀ p * x)| := by congr 2; ring
      _ ≤ N.bound * (U₀ p * x) * (V₀ p * y) := hb
      _ = N.bound * (U₀ p * V₀ p) * x * y := by ring
      _ ≤ N.bound * delta ^ 2 * x * y := by
        apply mul_le_mul_of_nonneg_right _ hy.1
        apply mul_le_mul_of_nonneg_right _ hx.1
        apply mul_le_mul_of_nonneg_left _ N.bound_nonneg
        simpa [pow_two] using mul_le_mul (hsections p hp).1.2.le
          (hsections p hp).2.2.le (hsections p hp).2.1.le hdelta.le
  obtain ⟨X, K, K', hK, hK', horbit, hbounds, _, hsmooth, hexit, hjoint, _⟩ :=
    logPassageEstimate P hP O hO hbox E hE (fun p ↦ A p (0, 0))
      nuMin nuMax (N.bound * delta ^ 2) decay eta hmin hnu hdecay heta heta_one
      heta_decay (fun p hp x hx y hy ↦ hdec p hp _ (hscaled p hp x y hx hy))
      (fun p hp x hx y hy ↦ hmixed p hp x y hx hy)
  refine ⟨{
    X := X, error := _, K := K', K_pos := hK',
    initial := fun p hp s hs ↦ (hbounds p hp s hs).1,
    bounds := ?_, orbit_deriv := ?_,
    exit := fun p hp s hs ↦ (hexit p hp s hs).2.2.2.2.1,
    error_differentiable := fun p hp ↦ (hsmooth p hp).2.2.differentiableOn (by simp),
    error_continuous := (hjoint hcont).2.2.2.2.1,
    error_deriv_continuous := (hjoint hcont).2.2.2.2.2,
    error_bound := fun p hp s hs ↦ (hexit p hp s hs).2.2.2.2.2.2 }⟩
  · intro p hp s hs y hy
    obtain ⟨W, _, hW, _, hode⟩ := horbit p hp
    exact ⟨(hode (s, y) (hW ⟨hs, hy⟩)).2.1, (hbounds p hp s hs).2 y hy |>.2.2⟩
  · intro p hp s hs y hy
    obtain ⟨W, _, hW, _, hode⟩ := horbit p hp
    exact (hode (s, y) (hW ⟨hs, hy⟩)).2.2.2

end Hilbert16
