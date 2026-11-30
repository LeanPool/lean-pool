/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Endpoint comparison for intersecting autonomous half-orbits

Source: the orbit-identification argument implicit in §2.3, lines 232–250,
expanded in G05_SaddleHalfOrbitComparison. This is the finite-time uniqueness
part of that argument and does not use any saddle or asymptotic hypothesis.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Hilbert16.SeparatrixGap

/-- Intersecting half-orbits of a smooth autonomous field are ordered by their
endpoints. Only derivatives within the half-line are required at the endpoints.

Source: §2.3 lines 232–250; agent expansion of the uniqueness step in
G05_SaddleHalfOrbitComparison. Starting at a common interior point, translate
both time variables and multiply time by `ε`. Follow both curves up to the
earlier of their endpoint times. Their images on this compact interval form
a compact subset of the open field domain. A C¹ field is locally Lipschitz
there and hence Lipschitz on this compact subset. Finite-interval ODE uniqueness
identifies both shifted curves, including the endpoint by continuity. At that
endpoint one of the original time variables is zero, as required.
-/
theorem halfOrbitEndpointComparison_of_intersection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {V : E → E} (hD : IsOpen D) (hV : ContDiffOn ℝ 1 V D)
    (ε : ℝ) (hε : ε * ε = 1) (γ η : ℝ → E)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ V) {t | ε * t ≤ 0})
    (hη : IsIntegralCurveOn η (fun _ ↦ V) {t | ε * t ≤ 0})
    (hγD : ∀ t, ε * t ≤ 0 → γ t ∈ D)
    (hηD : ∀ t, ε * t ≤ 0 → η t ∈ D)
    (a b : ℝ) (ha : ε * a < 0) (hb : ε * b < 0) (hab : γ a = η b) :
    (∃ t, ε * t ≤ 0 ∧ γ t = η 0) ∨ (∃ t, ε * t ≤ 0 ∧ η t = γ 0) := by
  let T := min (-(ε * a)) (-(ε * b))
  have hT : 0 < T := lt_min (neg_pos.mpr ha) (neg_pos.mpr hb)
  have shift (c t : ℝ) : ε * (c + ε * t) = ε * c + t := by
    calc
      ε * (c + ε * t) = ε * c + (ε * ε) * t := by ring
      _ = ε * c + t := by rw [hε, one_mul]
  have hshift (c : ℝ) (hc : T ≤ -(ε * c)) (t : ℝ) (ht : t ≤ T) :
      ε * (c + ε * t) ≤ 0 := by rw [shift]; linarith
  have hshift' (c : ℝ) (hc : T ≤ -(ε * c)) (t : ℝ) (ht : t < T) :
      ε * (c + ε * t) < 0 := by rw [shift]; linarith
  have haT : T ≤ -(ε * a) := min_le_left _ _
  have hbT : T ≤ -(ε * b) := min_le_right _ _
  let f := fun t ↦ γ (a + ε * t)
  let g := fun t ↦ η (b + ε * t)
  have hf : ContinuousOn f (Icc 0 T) :=
    hγ.continuousOn.comp (by fun_prop) (fun t ht ↦ hshift a haT t ht.2)
  have hg : ContinuousOn g (Icc 0 T) :=
    hη.continuousOn.comp (by fun_prop) (fun t ht ↦ hshift b hbT t ht.2)
  have hderiv (δ : ℝ → E)
      (hδ : IsIntegralCurveOn δ (fun _ ↦ V) {t | ε * t ≤ 0})
      (c : ℝ) (hc : T ≤ -(ε * c)) (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivAt (fun s ↦ δ (c + ε * s)) (ε • V (δ (c + ε * t))) t := by
    have hn : {s : ℝ | ε * s ≤ 0} ∈ 𝓝 (c + ε * t) := by
      apply mem_of_superset
        (isOpen_lt (by fun_prop : Continuous (fun s : ℝ ↦ ε * s))
          continuous_const |>.mem_nhds (hshift' c hc t ht.2))
      exact fun s hs ↦ show ε * s ≤ 0 from le_of_lt hs
    exact (hδ _ (hshift c hc t ht.2.le) |>.hasDerivAt hn).scomp t
      (by convert (hasDerivAt_id t).const_mul ε |>.const_add c using 1 <;> simp)
  let Kset := f '' Icc 0 T ∪ g '' Icc 0 T
  have hKcompact : IsCompact Kset :=
    (isCompact_Icc.image_of_continuousOn hf).union (isCompact_Icc.image_of_continuousOn hg)
  have hKD : Kset ⊆ D := by
    rintro x (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hγD _ (hshift a haT t ht.2)
    · exact hηD _ (hshift b hbT t ht.2)
  have hloc : LocallyLipschitzOn Kset (fun x ↦ ε • V x) := by
    intro x hx
    obtain ⟨L, N, hN, hL⟩ :=
      ((hV.contDiffAt (hD.mem_nhds (hKD hx))).const_smul ε).exists_lipschitzOnWith
    exact ⟨L, N, mem_nhdsWithin_of_mem_nhds hN, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hKcompact
  have heq : EqOn f g (Icc 0 T) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ x ↦ ε • V x)
      (s := fun _ ↦ Kset) (fun _ _ ↦ hL) hf
      (fun t ht ↦ (hderiv γ hγ a haT t ht).hasDerivWithinAt)
      (fun t ht ↦ Or.inl ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩) hg
      (fun t ht ↦ (hderiv η hη b hbT t ht).hasDerivWithinAt)
      (fun t ht ↦ Or.inr ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩)
      (by simpa [f, g] using hab)
  have he := heq ⟨hT.le, le_rfl⟩
  have cancel (c : ℝ) : c + ε * (-(ε * c)) = 0 := by
    calc
      c + ε * (-(ε * c)) = c - (ε * ε) * c := by ring
      _ = 0 := by rw [hε]; ring
  rcases le_total (-(ε * a)) (-(ε * b)) with h | h
  · have hTa : T = -(ε * a) := min_eq_left h
    refine Or.inr ⟨b + ε * T, hshift b hbT T le_rfl, ?_⟩
    simpa only [f, g, hTa, cancel] using he.symm
  · have hTb : T = -(ε * b) := min_eq_right h
    refine Or.inl ⟨a + ε * T, hshift a haT T le_rfl, ?_⟩
    simpa only [f, g, hTb, cancel] using he

end Hilbert16.SeparatrixGap
