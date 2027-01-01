/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.CutInner
public import LeanPool.LiYau.Form.PatchCompare

/-! # Passing localized backward estimates to the original weak solution -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {a b c d t ε : ℝ} {U : Set X} {u : Lp ℝ 2 μ} {f : ℝ → F}

open IsDirichlet
variable {S : Set ℝ} {v : ℝ → X → ℝ} {h : D.IsDirichlet}
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

theorem PatchWindow.backward (q : D.PatchWindow v S)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a < b) (bc : b < c)
    {K : Set X} (k : IsCompact K) {P : ℝ → Lp ℝ 2 μ}
    (j : ∀ s ∈ Icc a b, ∀ᵐ x ∂μ, x ∉ K → P s x = 0)
    (n : ∀ᵐ x ∂μ, 0 ≤ u x) (l : ∀ᵐ x ∂μ, x ∉ K → u x = 0)
    (p : 0 ≤ ε) (e : ∀ t ∈ Ioc 0 (c - a), ∀ᵐ x ∂μ, x ∉ K → h.heat t u x ≤ ε)
    {C : ℝ} (hC : 0 ≤ C)
    (g : ∀ U, IsOpen U → K ⊆ U → ∀ f, D.SmoothPatch (Icc a c) U f →
      ∀ s ∈ Icc a b, ∃ w : Lp ℝ 2 μ, (∀ᵐ x ∂μ, |w x| ≤ C * excess p (h.heat (c - s) u) x) ∧
        HasDerivAt (fun t => inner ℝ (D.j (f t)) (P t)) (inner ℝ (D.j (f s)) w) s) :
    (∫ x, P b x * v b x ∂μ) - (∫ x, P a x * v a x ∂μ) ≤
      C * (∫ x, u x * v c x ∂μ) * (b-a) := by
  obtain ⟨U,f,F,o,m,Z,H⟩ := q.2 a ha c hc (ab.trans bc) K k
  have E (w : Lp ℝ 2 μ) (r : ∀ᵐ x ∂μ, x ∉ K → w x = 0) (t : ℝ) (i : t ∈ S) :
      Tendsto (fun n => inner ℝ (D.j (F n t)) w) atTop (𝓝 (∫ x, w x * v t x ∂μ)) := by
    rw [← (patch_pair (H t i).1 (u := w) (r.mono fun _ hx hy => hx (mt (@m _) hy))).2]
    exact ((D.j.continuous.tendsto _).comp (H t i).2).inner tendsto_const_nhds
  apply le_of_tendsto_of_tendsto
    ((E _ (j b (right_mem_Icc.mpr ab.le)) b hb).sub (E _ (j a (left_mem_Icc.mpr ab.le)) a ha))
    (((E u l c hc).const_mul C).mul_const (b-a))
  filter_upwards [Z] with i hi
  refine one_sided_mvt (g := fun t => inner ℝ (D.j (F i t)) (P t)) ab _ ?_
  intro s hs
  obtain ⟨w,hw,dw⟩ := g U o m (F i) hi s hs
  refine ⟨_,dw,hi.signed_compare h o (hs.2.trans_lt bc) (Icc_subset_Icc_left hs.1)
    p ?_ n (l.mono fun _ hx hy => hx (mt (@m _) hy)) hC hw⟩
  intro t ht
  exact h.heat_excess_test p u ht.1 k m (e t ⟨ht.1,ht.2.trans (sub_le_sub_left hs.1 c)⟩)
end
end LiYau.FormData
