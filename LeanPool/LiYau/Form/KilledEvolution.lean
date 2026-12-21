/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KilledRows

/-! # Pointwise compatible killed rows at every positive time -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

variable (o : IsOpen U) {s t : ℝ} {u v : Lp ℝ 2 μ}
variable {p : ℝ → X → X → ℝ} (K : h.Kernel p)
namespace Kernel
variable [SigmaFinite μ]
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩

/-- A measurable family of square-integrable rows representing killed heat evolution. -/
structure KilledRows (K : h.Kernel p) (o : IsOpen U) where
  /-- The square-integrable row at the given time and starting point. -/
  row : ℝ → X → Lp ℝ 2 μ
  measurable : ∀ t > 0, StronglyMeasurable (row t)
  represents : ∀ t > 0, ∀ v, ⇑(h.killed o t v) =ᵐ[μ] fun x => inner ℝ v (row t x)
  bounds : ∀ t > 0, ∀ x, 0 ≤ row t x ∧ row t x ≤ K.row t x
  outside : ∀ t > 0, ∀ x ∉ U, row t x = 0
  evolves : ∀ s > 0, ∀ t > 0, ∀ x, h.killed o t (row s x) = row (s+t) x

theorem killedRows_exists : Nonempty (KilledRows h K o) := by
  let q := fun n : ℕ => 1/((n:ℝ)+1)
  have i (n : ℕ) : 0 < q n := by unfold q; positivity
  have l : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨W,a,b,c,d,e⟩ := K.consistent_rows h o q i
  have r : ∀ t : ℝ, 0 < t → ∃ n, q n < t := fun t ht => (l.eventually (gt_mem_nhds ht)).exists
  choose n j using (show ∀ t : ℝ, 0 < t → ∃ n, q n < t from r)
  let R (t : ℝ) (x : X) := if ht : 0 < t then
    h.killed o (t-q (n t ht)) (W (n t ht) x) else 0
  have f (t : ℝ) (ht : 0 < t) (x : X) (m : ℕ) (u : q m < t) (k : ℕ) (v : q k < q m) :
      h.killed o (t-q m) (W m x) = h.killed o (t-q k) (W k x) := by
    rw [← e x k m v,← h.killed_add o (sub_pos.mpr u) (sub_pos.mpr v)]
    ring_nf
  have g (t : ℝ) (ht : 0 < t) (x : X) (m : ℕ) (u : q m < t) :
      R t x = h.killed o (t-q m) (W m x) := by
    obtain ⟨k,hk⟩ := r _ (lt_min (i m) (i (n t ht)))
    simp only [R,dite_eq_left ht]
    exact (f t ht x _ (j t ht) _ (lt_min_iff.mp hk).2).trans
      (f t ht x _ u _ (lt_min_iff.mp hk).1).symm
  refine ⟨⟨R,?_,?_,?_,?_,?_⟩⟩
  · intro t ht
    simp only [R,dite_eq_left ht]
    exact (h.killed o _).continuous.comp_stronglyMeasurable (a _)
  · intro t ht v
    simp only [R,dite_eq_left ht]
    exact killed_row_propagate h o (i _) (j t ht) (b _) v
  · intro t ht x
    rw [g t ht x _ (j t ht)]
    have u := sub_pos.mpr (j t ht)
    obtain ⟨z,k⟩ := c x (n t ht)
    refine ⟨(h.killed_order o u z).1,(h.killed_mono o u k).trans ?_⟩
    have y := (h.killed_order o u (z.trans k)).2
    rw [K.heat_row (i _) u,add_sub_cancel] at y
    exact y
  · intro t ht x hx
    rw [g t ht x _ (j t ht),d x hx,map_zero]
  intro s hs t ht x
  rw [g s hs x _ (j s hs),g _ (add_pos hs ht) x _ ((j s hs).trans (lt_add_of_pos_right _ ht)),
    ← h.killed_add o ht (sub_pos.mpr (j s hs))]
  ring_nf

end Kernel
end IsDirichlet
end
end LiYau.FormData
