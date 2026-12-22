/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PatchWindows

/-! # Local endpoint comparison for positive weak solutions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {a b c d t ε : ℝ} {U : Set X} {u : Lp ℝ 2 μ} {f : ℝ → F}

omit [MetricSpace X] [CompleteSpace F] in
theorem patch_pair {w : F} {v : X → ℝ} (e : ∀ᵐ x ∂μ, x ∈ U → D.j w x = v x)
    (k : ∀ᵐ x ∂μ, x ∉ U → u x = 0) :
    Integrable (fun x => u x * v x) μ ∧ inner ℝ (D.j w) u = ∫ x, u x * v x ∂μ := by
  have a : (fun x => inner ℝ (D.j w x) (u x)) =ᵐ[μ] fun x => u x * v x := by
    filter_upwards [e,k] with x hx hy
    by_cases i : x ∈ U
    · simp [hx i,RCLike.inner_apply]
    · simp [hy i]
  exact ⟨(L2.integrable_inner (D.j w) u).congr a, (L2.inner_def _ _).trans (integral_congr_ae a)⟩

open IsDirichlet
variable {S : Set ℝ} {v : ℝ → X → ℝ} {h : D.IsDirichlet}
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

theorem PatchWindow.compare (q : D.PatchWindow v S) (ha : a ∈ S) (hb : b ∈ S)
    (ab : a < b) (n : ∀ᵐ x ∂μ, 0 ≤ u x) (p : 0 ≤ ε) {K : Set X} (k : IsCompact K)
    (i : ∀ᵐ x ∂μ, x ∉ K → u x = 0)
    (l : ∀ s ∈ Ioc 0 (b - a), ∀ᵐ x ∂μ, x ∉ K → h.heat s u x ≤ ε) :
    Integrable (fun x => u x * v b x) μ ∧
    Integrable (fun x => excess p (h.heat (b-a) u) x * v a x) μ ∧
    (∫ x, excess p (h.heat (b-a) u) x * v a x ∂μ) ≤ ∫ x, u x * v b x ∂μ := by
  obtain ⟨U,f,g,o,j,s,r⟩ := q.2 a ha b hb ab K k
  have E := fun t (ht : t ∈ Ioc 0 (b-a)) => h.heat_excess_test p u ht.1 k j (l t ht)
  obtain ⟨w,ew,_,_,m,z⟩ := E (b-a) ⟨sub_pos.mpr ab,le_rfl⟩
  have z' : ∀ᵐ x ∂μ, x ∉ U → excess p (h.heat (b-a) u) x = 0 := by
    rw [← ew]
    exact z.mono fun _ hx hx' => hx (mt (@m _) hx')
  have i' : ∀ᵐ x ∂μ, x ∉ U → u x = 0 := i.mono fun _ hx hx' => hx (mt (@j _) hx')
  have i'' : ∀ᵐ x ∂μ, x ∉ U → excess p u x = 0 := by
    filter_upwards [i',excess_ae p u] with x hx hy hx'
    rw [hy,Function.comp_apply,hx hx',above_zero p]
  obtain ⟨l₁,e₁⟩ := patch_pair (r a ha).1 z'
  obtain ⟨l₂,e₂⟩ := patch_pair (r b hb).1 i''
  obtain ⟨l₃,_⟩ := patch_pair (r b hb).1 i'
  refine ⟨l₃,l₁,le_trans ?_ (integral_mono_ae l₂ l₃ ?_)⟩
  · rw [← e₁,← e₂]
    exact le_of_tendsto_of_tendsto
      (((D.j.continuous.tendsto _).comp (r a ha).2).inner tendsto_const_nhds)
      (((D.j.continuous.tendsto _).comp (r b hb).2).inner tendsto_const_nhds)
      (s.mono fun n hn => hn.compare h o ab (Subset.refl _) p E)
  · filter_upwards [excess_ae p u,(q.1 b hb).2,n] with x hx hy hz
    rw [hx,Function.comp_apply,above]
    exact mul_le_mul_of_nonneg_right (max_le (sub_le_self _ p) hz) hy.le

/-- Tightness of the heat evolution at positive levels suffices for comparison.
There is no global integrability assumption on either slice of the solution. -/
theorem PatchWindow.heat_compare (q : D.PatchWindow v S) (ha : a ∈ S) (hb : b ∈ S)
    (ab : a < b) (n : ∀ᵐ x ∂μ, 0 ≤ u x)
    (l : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ (∀ᵐ x ∂μ, x ∉ K → u x = 0) ∧
      ∀ s ∈ Ioc 0 (b-a), ∀ᵐ x ∂μ, x ∉ K → h.heat s u x ≤ ε) :
    Integrable (fun x => u x * v b x) μ ∧
    Integrable (fun x => h.heat (b-a) u x * v a x) μ ∧
    (∫ x, h.heat (b-a) u x * v a x ∂μ) ≤ ∫ x, u x * v b x ∂μ := by
  let w := h.heat (b-a) u
  let e (i : ℕ) := 1 / ((i : ℝ) + 1)
  have pe (i : ℕ) : 0 < e i := by unfold e; positivity
  let g (i : ℕ) (x : X) := excess (pe i).le w x * v a x
  let B := ∫ x, u x * v b x ∂μ
  have E (i : ℕ) : Integrable (fun x => u x * v b x) μ ∧ Integrable (g i) μ ∧
      (∫ x, g i x ∂μ) ≤ B := by
    obtain ⟨K,k,j,z⟩ := l _ (pe i)
    exact q.compare ha hb ab n (pe i).le k j z
  have M (i : ℕ) : Measurable (g i) :=
    (Lp.stronglyMeasurable _).measurable.mul (q.1 a ha).1
  have p := h.heat_nonneg (sub_nonneg.mpr ab.le) _ n
  have P : ∀ᵐ x ∂μ, 0 ≤ w x * v a x :=
    (p.and (q.1 a ha).2).mono fun _ hx => mul_nonneg hx.1 hx.2.le
  have L : (∫⁻ x, ENNReal.ofReal (w x * v a x) ∂μ) ≤ ENNReal.ofReal B := by
    refine le_trans (le_trans ?_ (lintegral_liminf_le (μ := μ) (u := atTop)
      (fun i => (M i).ennreal_ofReal))) ?_
    · apply lintegral_mono_ae
      filter_upwards [ae_all_iff.mpr (fun i => excess_ae (pe i).le w),p] with x hx hy
      have j : Tendsto (fun i => g i x) atTop (𝓝 (w x * v a x)) := by
        have A : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have H := ((tendsto_const_nhds (x := w x) |>.sub A).max
          (tendsto_const_nhds (x := (0:ℝ)))).mul_const (v a x)
        rw [sub_zero,max_eq_left (show 0 ≤ w x from hy)] at H
        exact H.congr fun i => by simp [g,hx i,above]
      exact (ENNReal.tendsto_ofReal j).liminf_eq.symm.le
    · refine liminf_le_of_le (h := ?_)
      intro y hy
      obtain ⟨i,hi⟩ := hy.exists
      apply hi.trans
      have z : ∀ᵐ x ∂μ, 0 ≤ g i x := by
        filter_upwards [(q.1 a ha).2,excess_ae (pe i).le w] with x hx he
        unfold g
        rw [he,Function.comp_apply,above]
        exact mul_nonneg (le_max_right _ _) hx.le
      rw [← ofReal_integral_eq_lintegral_ofReal (E i).2.1 z]
      exact ENNReal.ofReal_le_ofReal (E i).2.2
  have f : Integrable (fun x => w x * v a x) μ :=
    ⟨((Lp.stronglyMeasurable w).measurable.mul (q.1 a ha).1).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal P).mpr (L.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal f P] at L
  have j : 0 ≤ B := integral_nonneg_of_ae
    ((n.and (q.1 b hb).2).mono fun _ hx => mul_nonneg hx.1 hx.2.le)
  exact ⟨(E 0).1,f,(ENNReal.ofReal_le_ofReal_iff j).mp L⟩
end
end LiYau.FormData
