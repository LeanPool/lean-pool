/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KilledEstimate
public import LeanPool.LiYau.HilbertRowOrder

/-! # Choosing the killed heat rows on a countable family of times -/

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

variable {R Q : X → Lp ℝ 2 μ}

theorem killed_row_order (ht : 0 < t)
    (e : ∀ v, ⇑(h.killed o t v) =ᵐ[μ] fun x => inner ℝ v (R x)) :
    ∀ᵐ x ∂μ, 0 ≤ R x ∧ R x ≤ K.row t x := by
  have a : ∀ᵐ x ∂μ, (0 : Lp ℝ 2 μ) ≤ R x := by
    apply rows_le_ae (R := fun _ => 0)
    intro v hv
    filter_upwards [e v,(Lp.coeFn_nonneg _).mpr (h.killed_order o ht hv).1] with x hx hy
    rw [inner_zero_right,← hx]
    exact hy
  have b : ∀ᵐ x ∂μ, R x ≤ K.row t x := by
    apply rows_le_ae
    intro v hv
    filter_upwards [e v,K.heat_version ht v,(Lp.coeFn_le _ _).mpr (h.killed_order o ht hv).2]
      with x hx hy hz
    rw [← hx,← hy]
    exact hz
  exact a.and b

omit [SigmaFinite μ] in
theorem killed_row_propagate (hs : 0 < s) (ht : s < t)
    (e : ∀ v, ⇑(h.killed o s v) =ᵐ[μ] fun x => inner ℝ v (R x)) (v : Lp ℝ 2 μ) :
    ⇑(h.killed o t v) =ᵐ[μ] fun x => inner ℝ v (h.killed o (t-s) (R x)) := by
  have i := sub_pos.mpr ht
  have j := h.killed_add o hs i v
  rw [add_sub_cancel] at j
  rw [j]
  exact (e _).trans (Eventually.of_forall fun x => h.killed_symm o i _ _)

theorem killed_row_link (hs : 0 < s) (ht : s < t)
    (e : ∀ v, ⇑(h.killed o s v) =ᵐ[μ] fun x => inner ℝ v (R x))
    (j : ∀ v, ⇑(h.killed o t v) =ᵐ[μ] fun x => inner ℝ v (Q x)) :
    ∀ᵐ x ∂μ, h.killed o (t-s) (R x) = Q x := by
  apply rows_eq_ae
  intro v
  exact (killed_row_propagate h o hs ht e v).symm.trans (j v)

theorem consistent_rows (q : ℕ → ℝ) (i : ∀ n, 0 < q n) :
    ∃ R : ℕ → X → Lp ℝ 2 μ, (∀ n, StronglyMeasurable (R n)) ∧
      (∀ n v, ⇑(h.killed o (q n) v) =ᵐ[μ] fun x => inner ℝ v (R n x)) ∧
      (∀ x n, 0 ≤ R n x ∧ R n x ≤ K.row (q n) x) ∧
      (∀ x ∉ U, ∀ n, R n x = 0) ∧
      (∀ x n m, q n < q m → h.killed o (q m-q n) (R n x) = R m x) := by
  choose W a b using fun n => K.killed_rows h o (i n)
  have j : ∀ᵐ x ∂μ, (∀ n, 0 ≤ W n x ∧ W n x ≤ K.row (q n) x) ∧
      (∀ n m, q n < q m → h.killed o (q m-q n) (W n x) = W m x) := by
    refine (ae_all_iff.mpr fun n => K.killed_row_order h o (i n) (b n)).and ?_
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro m
    by_cases l : q n < q m
    · exact (killed_row_link h o (i n) l (b n) (b m)).mono fun _ e _ => e
    exact Eventually.of_forall fun _ h' => (l h').elim
  obtain ⟨N,k,c,z⟩ := exists_measurable_superset_of_null (ae_iff.mp j)
  let A := U ∩ Nᶜ
  refine ⟨fun n => A.indicator (W n),fun n => (a n).indicator (o.measurableSet.inter c.compl),
    ?_,?_,?_,?_⟩
  · intro n v
    filter_upwards [b n v,h.killed_zero o (i n) v,ae_iff.mpr (show μ {x | ¬ x ∉ N} = 0 by simpa)]
      with x hx hy he
    by_cases t : x ∈ U
    · rwa [indicator_of_mem (show x ∈ A from ⟨t,he⟩)]
    rw [hy t,indicator_of_notMem (show x ∉ A from fun r => t r.1),inner_zero_right]
  · intro x n
    dsimp only
    by_cases t : x ∈ A
    · rw [indicator_of_mem t]
      exact (not_not.mp (mt (@k x) t.2)).1 n
    rw [indicator_of_notMem t]
    refine ⟨le_rfl,(Lp.coeFn_nonneg _).mp ?_⟩
    filter_upwards [K.row_ae (i n) x] with y hy
    rw [hy]
    exact (K.pos _ (i n) x y).le
  · exact fun x hx _ => indicator_of_notMem (show x ∉ A from fun r => hx r.1) _
  intro x n m l
  dsimp only
  by_cases t : x ∈ A
  · rw [indicator_of_mem t,indicator_of_mem t]
    exact (not_not.mp (mt (@k x) t.2)).2 n m l
  rw [indicator_of_notMem t,indicator_of_notMem t,map_zero]

end Kernel
end IsDirichlet
end
end LiYau.FormData
