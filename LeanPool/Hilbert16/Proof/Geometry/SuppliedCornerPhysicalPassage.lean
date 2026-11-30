/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.SuppliedCornerDulac
public import Mathlib.Analysis.ODE.Basic

/-! # Lifting the supplied corner trajectory without changing physical time

Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- The actual coordinate passage gives an original-field trajectory on the same closed
flight interval. Its endpoints use the supplied internal cuts, and every point lies in
the positive chart quadrant, including the final endpoint.

Source: corrected forward draft Lemma 2.3 (published as Lemma 7.1) and the composition in §2.4,
lines 253–280.
DAG: G11_SuppliedCornerPhysicalPassage.
Proof: use C.actual_passage and compose its path with the given H. The confinement
inequalities put the path in the open chart rectangle before the final time; at that
time use the explicit endpoint and the positive output bound. Slice the jointly smooth
chart at the fixed parameter. The chain rule and the exact field conjugacy give the
original ODE with no time change, including both endpoints. The internal cuts are
strictly smaller than u,v, so the full path lies in the positive quadrant. -/
theorem SuppliedCornerDulacData.physical_passage {s : ℕ}
    {d : HostSourceFamily.Data s} {T : ℝ} {P : Set (Parameters s)}
    {A B : Parameters s → (ℝ × ℝ) → ℝ} {u v : ℝ}
    (C : SuppliedCornerDulacData P A B u v)
    (H : Parameters s → OpenPartialHomeomorph (ℝ × ℝ) Plane)
    (hH : ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ H z.1 z.2)
      (P ×ˢ (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v))))
    (hfield : ∀ p ∈ P, ∀ z ∈ Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v),
      fderiv ℝ (H p) z (-z.1 * A p z, z.2 * B p z) =
        parameterField d T p (H p z)) :
    ∀ p ∈ C.W, ∀ t ∈ Ioo 0 C.t₀, ∃ (L : ℝ) (path : ℝ → Plane),
      0 < L ∧ IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) ∧
      path 0 = H p (C.u₀, t) ∧ path L = H p (C.corner (C.E p) t, C.v₀) ∧
      ∀ r ∈ Icc 0 L,
        path r ∈ H p '' (Ioo (0 : ℝ) (2 * u) ×ˢ Ioo (0 : ℝ) (2 * v)) := by
  intro p hp t ht
  obtain ⟨L, path, hL, hstart, hend, hout, houtlt, hinside, hode⟩ :=
    C.actual_passage p hp t ht
  have hu : 0 < u := C.u₀_pos.trans C.u₀_lt
  have hv : 0 < v := C.v₀_pos.trans C.v₀_lt
  have hbounds (r : ℝ) (hr : r ∈ Icc 0 L) :
      0 < (path r).1 ∧ (path r).1 ≤ C.u₀ ∧
      0 < (path r).2 ∧ (path r).2 ≤ C.v₀ := by
    rcases hr.2.eq_or_lt with h | h
    · rw [h, hend]
      exact ⟨hout, houtlt.le, C.v₀_pos, le_rfl⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hinside r ⟨hr.1, h⟩
      exact ⟨h₁, h₂, h₃, h₄.le⟩
  have hbox (r : ℝ) (hr : r ∈ Icc 0 L) :
      path r ∈ Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hbounds r hr
    constructor <;> constructor <;> linarith [C.u₀_lt, C.v₀_lt]
  have hsmooth : ContDiffOn ℝ ∞ (H p)
      (Ioo (-3 * u) (3 * u) ×ˢ Ioo (-3 * v) (3 * v)) :=
    hH.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz ↦ ⟨C.W_sub hp, hz⟩)
  refine ⟨L, (fun r ↦ H p (path r)), hL, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have hd := ((hsmooth.contDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hbox r hr))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt r (hode r hr)
    rw [hfield p (C.W_sub hp) (path r) (hbox r hr)] at hd
    exact hd.hasDerivWithinAt
  · simp only [hstart]
  · simp only [hend]
  · intro r hr
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hbounds r hr
    exact ⟨path r, ⟨⟨h₁, by linarith [C.u₀_lt]⟩,
      ⟨h₃, by linarith [C.v₀_lt]⟩⟩, rfl⟩

end Hilbert16.HostCyclicPassage
