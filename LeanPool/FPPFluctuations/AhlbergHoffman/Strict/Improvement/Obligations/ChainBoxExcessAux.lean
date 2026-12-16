/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ChainBoxExcessAuxBasic

/-!
# The abstract assembly of the chain comparison

The proof of `chainBoxExcess_lower` is a finite assembly that uses only the following abstract data
on a probability
space `(Ω, μ)`: a selection `Γ : Ω → List (ℤ × ℤ)` with finitely many values and measurable fibres,
box excesses
`B z`, corner potentials `φ u`, journey excesses `Q u v`, and nominal journey weights `wt u v`.

Pathwise, `B z ≥ φ (ne z) - φ (sw z)` and `Q u v ≥ φ v - φ u` for the valid journeys, and the
journeys joining the
boxes of a list `l` are the consecutive pairs of `(s₀ :: l.map ne).zip (l.map sw ++ [e])`, whose
potential
differences telescope. Hence `∑_{z ∈ Γ x} B z x ≥ φ e x - φ s₀ x - ∑_{J} Q_J x`. The corner
potentials at `e` and `s₀`
have the same mean, and on each fibre `{Γ = l}` the mean of `Q_J` is at most `wt J * β * μ {Γ = l}`.
Summing
over the finitely many fibres gives `E ∑_{z ∈ Γ} B z ≥ -β ∑_J wt J`.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Strict.Improvement.ChainBoxExcessAux

/-- The abstract chain comparison: if the potentials and journeys have the stated pathwise and mean
bounds, then
the summed box excess along the selection `Γ` is integrable with mean at least `-(β * Cb)`,
  where `Cb` bounds the
total weight of the journeys of every selectable list. -/
theorem chain_lower_abstract {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure
μ]
    (ne sw : ℤ × ℤ → ℤ × ℤ) (s₀ e : ℤ × ℤ) (Chain : List (ℤ × ℤ) → Prop)
    (hfin : {l | Chain l}.Finite) (Valid : ℤ × ℤ → ℤ × ℤ → Prop) (wt : ℤ × ℤ → ℤ × ℤ → ℝ)
    (Cb β : ℝ) (hβ : 0 ≤ β)
    (Γ : Ω → List (ℤ × ℤ)) (hΓm : ∀ l, MeasurableSet {x | Γ x = l}) (hΓ : ∀ x, Chain (Γ x))
    (B φ : ℤ × ℤ → Ω → ℝ) (Q : ℤ × ℤ → ℤ × ℤ → Ω → ℝ)
    (hvalid : ∀ l, Chain l → ∀ pr ∈ (s₀ :: l.map ne).zip (l.map sw ++ [e]), Valid pr.1 pr.2)
    (hbud : ∀ l, Chain l →
      (((s₀ :: l.map ne).zip (l.map sw ++ [e])).map fun pr => wt pr.1 pr.2).sum ≤ Cb)
    (htel : ∀ l, Chain l → ∀ ψ : ℤ × ℤ → ℝ,
      (((s₀ :: l.map ne).zip (l.map sw ++ [e])).map fun pr => ψ pr.2 - ψ pr.1).sum =
        ψ e - ψ s₀ - (l.map fun z => ψ (ne z) - ψ (sw z)).sum)
    (hBint : ∀ z, Integrable (B z) μ)
    (hQint : ∀ u v, Valid u v → Integrable (Q u v) μ)
    (hφe : Integrable (φ e) μ) (hφs : Integrable (φ s₀) μ)
    (hmean : ∫ x, φ e x ∂μ = ∫ x, φ s₀ x ∂μ)
    (hBφ : ∀ᵐ x ∂μ, ∀ z, φ (ne z) x - φ (sw z) x ≤ B z x)
    (hQφ : ∀ᵐ x ∂μ, ∀ u v, Valid u v → φ v x - φ u x ≤ Q u v x)
    (hQb : ∀ l, Chain l → ∀ pr ∈ (s₀ :: l.map ne).zip (l.map sw ++ [e]),
      ∫ x, {y | Γ y = l}.indicator (Q pr.1 pr.2) x ∂μ ≤ wt pr.1 pr.2 * β * μ.real {y | Γ y = l}) :
    Integrable (fun x => ((Γ x).map fun z => B z x).sum) μ ∧
      -(β * Cb) ≤ ∫ x, ((Γ x).map fun z => B z x).sum ∂μ := by
  classical
  let Ls : Finset (List (ℤ × ℤ)) := hfin.toFinset
  have hmemLs : ∀ l, l ∈ Ls ↔ Chain l := fun l => hfin.mem_toFinset
  have hΓL : ∀ x, Γ x ∈ Ls := fun x => (hmemLs _).2 (hΓ x)
  let zl : List (ℤ × ℤ) → List ((ℤ × ℤ) × (ℤ × ℤ)) := fun l => (s₀ :: l.map ne).zip (l.map sw ++
  [e])
  let TF : List (ℤ × ℤ) → Ω → ℝ := fun l x => ((zl l).map fun pr => Q pr.1 pr.2 x).sum
  -- integrability of the two selected sums
  have hSint : Integrable (fun x => ((Γ x).map fun z => B z x).sum) μ :=
    fibre_integrable Γ Ls hΓL hΓm (fun l x => (l.map fun z => B z x).sum) fun l _ =>
      integrable_list_sum_map B l fun z _ => hBint z
  have hTl : ∀ l ∈ Ls, Integrable (TF l) μ := fun l hl =>
    integrable_list_sum_map (fun (pr : (ℤ × ℤ) × (ℤ × ℤ)) x => Q pr.1 pr.2 x) (zl l) fun pr hpr =>
      hQint _ _ (hvalid l ((hmemLs l).1 hl) pr hpr)
  have hTint : Integrable (fun x => TF (Γ x) x) μ := fibre_integrable Γ Ls hΓL hΓm TF hTl
  -- the pathwise inequality
  have hpath : ∀ᵐ x ∂μ, φ e x - φ s₀ x - TF (Γ x) x ≤ ((Γ x).map fun z => B z x).sum := by
    filter_upwards [hBφ, hQφ] with x hx1 hx2
    have hch := hΓ x
    have h1 : ((Γ x).map fun z => φ (ne z) x - φ (sw z) x).sum ≤ ((Γ x).map fun z => B z x).sum :=
      List.sum_le_sum fun z _ => hx1 z
    have h2 : ((zl (Γ x)).map fun pr => φ pr.2 x - φ pr.1 x).sum ≤ TF (Γ x) x :=
      List.sum_le_sum fun pr hpr => hx2 pr.1 pr.2 (hvalid _ hch pr hpr)
    have h3 := htel _ hch (fun u => φ u x)
    simp only [zl] at h2 h3
    simp only [TF, zl]
    linarith
  -- the mean of the journeys
  have hTb : ∫ x, TF (Γ x) x ∂μ ≤ β * Cb := by
    rw [fibre_integral Γ Ls hΓL hΓm TF hTl]
    have hone : ∑ l ∈ Ls, μ.real {y | Γ y = l} = 1 := by
      have h := fibre_integral (μ := μ) Γ Ls hΓL hΓm (fun _ _ => (1 : ℝ)) fun _ _ =>
      integrable_const _
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
      rw [h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_indicator_const _ (hΓm l)]
      simp
    calc ∑ l ∈ Ls, ∫ x, {y | Γ y = l}.indicator (TF l) x ∂μ
        ≤ ∑ l ∈ Ls, β * Cb * μ.real {y | Γ y = l} := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hch := (hmemLs l).1 hl
          have hind : ∀ x, {y | Γ y = l}.indicator (TF l) x =
              ((zl l).map fun pr => {y | Γ y = l}.indicator (Q pr.1 pr.2) x).sum := by
            intro x
            by_cases hx : x ∈ {y | Γ y = l}
            · simp only [Set.indicator_of_mem hx, TF]
            · simp only [Set.indicator_of_notMem hx, TF]
              rw [List.sum_eq_zero]
              intro a ha
              obtain ⟨pr, _, rfl⟩ := List.mem_map.1 ha
              simp
          have hQi : ∀ pr ∈ zl l, Integrable ({y | Γ y = l}.indicator (Q pr.1 pr.2)) μ := fun pr hpr
          =>
            (hQint _ _ (hvalid l hch pr hpr)).indicator (hΓm l)
          have hmr : 0 ≤ μ.real {y | Γ y = l} := measureReal_nonneg
          rw [show (∫ x, {y | Γ y = l}.indicator (TF l) x ∂μ) =
              ∫ x, ((zl l).map fun pr => {y | Γ y = l}.indicator (Q pr.1 pr.2) x).sum ∂μ from
            integral_congr_ae (Filter.Eventually.of_forall hind)]
          rw [integral_list_sum_map (fun (pr : (ℤ × ℤ) × (ℤ × ℤ)) x => {y | Γ y = l}.indicator (Q
          pr.1 pr.2) x)
            (zl l) hQi]
          calc ((zl l).map fun pr => ∫ x, {y | Γ y = l}.indicator (Q pr.1 pr.2) x ∂μ).sum
              ≤ ((zl l).map fun pr => wt pr.1 pr.2 * β * μ.real {y | Γ y = l}).sum :=
                List.sum_le_sum fun pr hpr => hQb l hch pr hpr
            _ = ((zl l).map fun pr => wt pr.1 pr.2).sum * (β * μ.real {y | Γ y = l}) := by
                rw [← List.sum_map_mul_right]
                exact congrArg List.sum (List.map_congr_left fun pr _ => by ring)
            _ ≤ Cb * (β * μ.real {y | Γ y = l}) :=
                mul_le_mul_of_nonneg_right (hbud l hch) (mul_nonneg hβ hmr)
            _ = β * Cb * μ.real {y | Γ y = l} := by ring
      _ = β * Cb := by rw [← Finset.mul_sum, hone, mul_one]
  refine ⟨hSint, ?_⟩
  have hmono : ∫ x, (φ e x - φ s₀ x - TF (Γ x) x) ∂μ ≤ ∫ x, ((Γ x).map fun z => B z x).sum ∂μ :=
    integral_mono_ae ((hφe.sub hφs).sub hTint) hSint hpath
  have hsub : ∫ x, (φ e x - φ s₀ x - TF (Γ x) x) ∂μ =
      ∫ x, φ e x ∂μ - ∫ x, φ s₀ x ∂μ - ∫ x, TF (Γ x) x ∂μ := by
    have h1 := integral_sub (μ := μ) (f := fun x => φ e x - φ s₀ x) (g := fun x => TF (Γ x) x)
      (hφe.sub hφs) hTint
    have h2 := integral_sub (μ := μ) (f := φ e) (g := φ s₀) hφe hφs
    rw [h1, h2]
  linarith

end AhlbergHoffman.Strict.Improvement.ChainBoxExcessAux
