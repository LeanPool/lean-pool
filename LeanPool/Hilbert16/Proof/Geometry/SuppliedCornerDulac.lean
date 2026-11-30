/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSourceFamily
public import LeanPool.Hilbert16.Proof.Analysis.WeightedExpansionRestriction

/-! # Forward Dulac data in supplied rectangular coordinates

Source: manuscript §2.4, lines 257–274, with the corrected direction in
PROOF_ROUTE Section 2 item 4. No new saddle chart is chosen here.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily ForwardDulac

/-- Analytic data for the actual coordinate field `(-x*A,y*B)` in a supplied rectangle.
The internal cuts lie strictly below the supplied faces. The physical regular legs,
branch centering, and comparison with a supplied transition remain separate obligations.
Source: corrected draft Lemma 2.3 (published as Lemma 7.1). DAG: D_SuppliedCornerDulacData. -/
structure SuppliedCornerDulacData {s : ℕ} (P : Set (Parameters s))
    (A B : Parameters s → (ℝ × ℝ) → ℝ) (u v : ℝ) where
  /-- Parameter neighborhood on which the local data hold. -/
  W : Set (Parameters s)
  W_open : IsOpen W
  zero_mem : (0 : Parameters s) ∈ W
  W_sub : W ⊆ P
  /-- Dimension of the parameter space. -/
  m : ℕ
  /-- Linear equivalence from host parameters to scalar coordinate vectors. -/
  E : Parameters s ≃L[ℝ] (Fin m → ℝ)
  /-- Ratio of the two saddle rates, as a function of the parameter. -/
  nu : (Fin m → ℝ) → ℝ
  /-- Coefficient in the normalized passage estimate. -/
  coeff : (Fin m → ℝ) → ℝ
  /-- Compact support assigned to each saddle corner. -/
  corner : (Fin m → ℝ) → ℝ → ℝ
  /-- Stable-coordinate cut on the incoming face. -/
  u₀ : ℝ
  /-- Unstable-coordinate cut on the outgoing face. -/
  v₀ : ℝ
  /-- Initial time or threshold for the estimates below. -/
  t₀ : ℝ
  /-- Uniform lower bound for the saddle-rate ratio. -/
  nuMin : ℝ
  /-- Exponent controlling the size of the remainder term. -/
  eta : ℝ
  /-- Quantitative bound used by the accompanying estimates. -/
  K : ℝ
  u₀_pos : 0 < u₀
  u₀_lt : u₀ < u
  v₀_pos : 0 < v₀
  v₀_lt : v₀ < v
  t₀_lt : t₀ < v₀
  nu_continuous : ContinuousOn nu (E '' W)
  nu_min_pos : 0 < nuMin
  nu_bound : ∀ p ∈ E '' W, nuMin ≤ nu p
  eta_lt_one : eta < 1
  eta_lt_ratio : eta < nuMin
  expansion : HasWeightedExpansion (E '' W) nu (fun _ ↦ 0) coeff corner t₀ eta K
  ratio : ∀ p ∈ W, nu (E p) = A p 0 / B p 0
  actual_passage : ∀ p ∈ W, ∀ t ∈ Ioo 0 t₀, ∃ (L : ℝ) (path : ℝ → ℝ × ℝ),
    0 < L ∧ path 0 = (u₀, t) ∧ path L = (corner (E p) t, v₀) ∧
    0 < corner (E p) t ∧ corner (E p) t < u₀ ∧
    (∀ r ∈ Ico 0 L, 0 < (path r).1 ∧ (path r).1 ≤ u₀ ∧
      0 < (path r).2 ∧ (path r).2 < v₀) ∧
    (∀ r ∈ Icc 0 L, HasDerivAt path
      (-(path r).1 * A p (path r), (path r).2 * B p (path r)) r)

/-- Construct a forward expansion without changing the given coordinate factors.
Source: corrected draft Lemma 2.3 (published as Lemma 7.1), lines 257–274. DAG:
G11_SuppliedCornerDulac.
Proof: restrict the rectangular smooth domain to the square of radius min(u,v),
choose finite linear parameter coordinates and a compact ball inside the open parameter
set, and apply factorized_dulac_existence with mu=A(p,0), lam=B(p,0), f=mu-A,
g=B-lam. Restrict the result to the ball interior. The returned paths solve exactly
the original factorized equation, and the exponent is exactly A(p,0)/B(p,0).
Both input faces remain strictly inside the supplied faces. No ratio restriction,
nonresonance assumption, derivative at zero, or physical flight bound is used. -/
theorem suppliedCornerDulac {s : ℕ} (P : Set (Parameters s))
    (hP : IsOpen P) (hzero : (0 : Parameters s) ∈ P)
    (A B : Parameters s → (ℝ × ℝ) → ℝ) (u v speed : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hspeed : 0 < speed)
    (hA : ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ A z.1 z.2)
      (P ×ˢ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v))))
    (hB : ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ B z.1 z.2)
      (P ×ˢ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v))))
    (hb : ∀ p ∈ P, ∀ z ∈ Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v),
      speed ≤ A p z ∧ speed ≤ B p z) :
    Nonempty (SuppliedCornerDulacData P A B u v) := by
  let radius := min u v
  have hr : 0 < radius := lt_min hu hv
  let box := Ioo (-radius) radius ×ˢ Ioo (-radius) radius
  have hbox : box ⊆ Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v) := by
    intro z hz
    have hru : radius ≤ u := min_le_left _ _
    have hrv : radius ≤ v := min_le_right _ _
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hAs := hA.mono (prod_mono Subset.rfl hbox)
  have hBs := hB.mono (prod_mono Subset.rfl hbox)
  let E := (Module.finBasis ℝ (Parameters s)).equivFun.toContinuousLinearEquiv
  let V := E.symm ⁻¹' P
  have hV : IsOpen V := hP.preimage E.symm.continuous
  have h0V : (0 : Fin (Module.finrank ℝ (Parameters s)) → ℝ) ∈ V := by
    simpa [V] using hzero
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV 0 h0V
  let Q := Metric.closedBall (0 : Fin (Module.finrank ℝ (Parameters s)) → ℝ) (ε / 2)
  have hQV : Q ⊆ V := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεV
  have h0box : (0 : ℝ × ℝ) ∈ box :=
    ⟨⟨neg_lt_zero.mpr hr, hr⟩, ⟨neg_lt_zero.mpr hr, hr⟩⟩
  let mu := fun p ↦ A (E.symm p) 0
  let lam := fun p ↦ B (E.symm p) 0
  let f := fun p z ↦ mu p - A (E.symm p) z
  let g := fun p z ↦ B (E.symm p) z - lam p
  have hmu : ContDiffOn ℝ ∞ mu V := hAs.comp
    (E.symm.contDiff.contDiffOn.prodMk contDiffOn_const) (fun p hp ↦ ⟨hp, h0box⟩)
  have hlam : ContDiffOn ℝ ∞ lam V := hBs.comp
    (E.symm.contDiff.contDiffOn.prodMk contDiffOn_const) (fun p hp ↦ ⟨hp, h0box⟩)
  have hpos (p) (hp : p ∈ V) : 0 < mu p ∧ 0 < lam p :=
    ⟨hspeed.trans_le (hb _ hp 0 (hbox h0box)).1,
      hspeed.trans_le (hb _ hp 0 (hbox h0box)).2⟩
  have hf : ContDiffOn ℝ ∞ (fun z ↦ f z.1 z.2) (V ×ˢ box) :=
    (hmu.comp (s := V ×ˢ box) contDiffOn_fst (fun _ hz ↦ hz.1)).sub (hAs.comp
      ((E.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun _ hz ↦ hz))
  have hg : ContDiffOn ℝ ∞ (fun z ↦ g z.1 z.2) (V ×ˢ box) :=
    (hBs.comp ((E.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun _ hz ↦ hz)).sub (hlam.comp (s := V ×ˢ box) contDiffOn_fst (fun _ hz ↦ hz.1))
  obtain ⟨u₀, v₀, t₀, nu_min, eta, K, coeff, corner, hu₀, hv₀, hur, hvr, htv,
    hmin, hbound, heta1, hetamin, hexp, hpass⟩ :=
    factorized_dulac_existence V Q hV (isCompact_closedBall _ _) hQV
      radius speed hr hspeed mu lam hmu hlam hpos f g hf hg
      (by intro p hp; exact ⟨sub_self _, sub_self _⟩)
      (by intro p hp z hz; simpa [f, g] using hb _ hp z (hbox hz))
  let W := E ⁻¹' Metric.ball (0 : Fin (Module.finrank ℝ (Parameters s)) → ℝ) (ε / 2)
  have hWQ (p : Parameters s) (hp : p ∈ W) : E p ∈ Q := Metric.ball_subset_closedBall hp
  have hWP : W ⊆ P := fun p hp ↦ by simpa [V] using hQV (hWQ p hp)
  have hEQ : E '' W ⊆ Q := by rintro _ ⟨p, hp, rfl⟩; exact hWQ p hp
  have H : HasWeightedExpansion Q (fun p ↦ mu p / lam p) (fun _ ↦ 0)
      coeff corner t₀ eta K := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ := hexp
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩
  refine ⟨{
    W := W
    W_open := Metric.isOpen_ball.preimage E.continuous
    zero_mem := ?_
    W_sub := hWP
    m := _
    E := E
    nu := fun p ↦ mu p / lam p
    coeff := coeff
    corner := corner
    u₀ := u₀
    v₀ := v₀
    t₀ := t₀
    nuMin := nu_min
    eta := eta
    K := K
    u₀_pos := hu₀
    u₀_lt := hur.trans_le (min_le_left _ _)
    v₀_pos := hv₀
    v₀_lt := hvr.trans_le (min_le_right _ _)
    t₀_lt := htv
    nu_continuous := ((hmu.continuousOn.div hlam.continuousOn
      (fun p hp ↦ (hpos p hp).2.ne')).mono hQV).mono hEQ
    nu_min_pos := hmin
    nu_bound := fun p hp ↦ hbound p (hEQ hp)
    eta_lt_one := heta1
    eta_lt_ratio := hetamin
    expansion := H.mono hEQ
    ratio := ?_
    actual_passage := ?_ }⟩
  · simpa [W] using Metric.mem_ball_self
      (x := (0 : Fin (Module.finrank ℝ (Parameters s)) → ℝ)) (half_pos hε)
  · intro p hp
    simp [mu, lam]
  · intro p hp t ht
    obtain ⟨L, path, hL, hs, he, hd, hdu, hb, hode⟩ := hpass (E p) (hWQ p hp) t ht
    refine ⟨L, path, hL, hs, he, hd, hdu, hb, ?_⟩
    intro r hrL
    convert hode r hrL using 1
    simp [f, g]
    ring

end Hilbert16.HostCyclicPassage
