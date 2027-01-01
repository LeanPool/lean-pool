/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Compact.Envelope
public import LeanPool.LiYau.Form.Envelope

/-! # Energy bounds for maxima using only the active branches -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable {f g χ : X → ℝ} {M Δ : ℝ} {U : Set X}
variable {v : ℕ → X → ℝ} {w : X → ℝ} {B : ℝ}

open LiYau.Envelope

theorem admissible_active {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    {φ : X → Y → ℝ} {a : X → Y} {P : X → Y → Prop}
    (k : IsCompact K) (c : Continuous (Function.uncurry φ))
    (m : ∀ z, a z ∈ K) (r : ∀ z, IsMaxOn (φ z) K (a z))
    (j : ∀ x ∈ U, ∀ y ∈ K, φ x (a x) = φ x y →
      ∀ᶠ p : X × Y in 𝓝 (x, y), P p.1 p.2)
    (b : ∀ y ∈ K, ∀ V, IsOpen V → (∀ z ∈ V, P z y) →
      h.AdmissibleOn d V (fun z => φ z y)) :
    h.AdmissibleOn d U (fun x => φ x (a x)) := by
  apply h.admissible_cover d
  intro x hx
  obtain ⟨V,o,t⟩ := active k c m r (j x hx)
  obtain ⟨T,l,n,s⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr o)
  have s : T ⊆ V := s.trans interior_subset
  refine ⟨interior T,isOpen_interior,n,
    h.admissible_envelope d l isOpen_interior interior_subset
      (continuous_max k c m r).continuousOn ?_⟩
  intro w hw
  have C : Continuous (fun z => φ z (a w)) := c.comp (continuous_id.prodMk continuous_const)
  exact ⟨_,C.continuousOn,b _ (m w) _ isOpen_interior
    (fun z hz => t _ (s (interior_subset hz)) _ (s hw)),fun y _ => r y (m w),rfl⟩


theorem admissible_relaxed {K : Set X} (k : IsCompact K) (o : IsOpen U) (s : U ⊆ K)
    (c : ContinuousOn f K) (m : ∀ ε > (0 : ℝ), ∃ g : X → ℝ,
      h.AdmissibleOn d U (fun x => g x / (1 + ε)) ∧ ∀ x ∈ U, |g x - f x| ≤ ε) :
    h.AdmissibleOn d U f := by
  obtain ⟨ε,L,p,l⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  choose g a b using fun n => m (ε n) (p n)
  obtain ⟨M,B⟩ := k.exists_bound_of_continuousOn c
  have t := tendsto_nhds_of_tendsto_nhdsWithin l
  refine h.admissible_limit d o ((measure_mono s).trans_lt k.measure_lt_top).ne
    a (M:=|M| + ε 0) (by have := p 0; positivity) ?_ ?_ (c.mono s)
  · intro n x hx
    rw [abs_div,abs_of_pos (show 0 < 1 + ε n by linarith [p n])]
    refine (div_le_self (abs_nonneg _) (by linarith [p n])).trans ?_
    have y : |f x| ≤ M := B x (s hx)
    have z := abs_le.mp (b n x hx)
    have q := L.antitone (Nat.zero_le n)
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp y,le_abs_self M])
  intro x hx
  have q : Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [t.eventually (gt_mem_nhds hδ)] with n hn
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (b n x hx) hn
  simpa [Pi.div_def] using q.div (t.const_add 1) (by norm_num)

end
end LiYau.FormData.IsDirichlet
