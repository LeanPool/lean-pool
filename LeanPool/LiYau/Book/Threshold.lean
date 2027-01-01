/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Core
public import LeanPool.LiYau.Book.Limit

/-! # Approximating a positive graph element by compact truncations -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff

/-- The positive part of a function above the level r. -/
def cut (r : ℝ) (f : Point N d → ℝ) (x : Point N d) := max 0 (f x-r)

theorem cut_grad (c : Continuous f) (x : Point N d) (r : ℝ) :
    grad (cut r f) x = if r < f x then grad f x else 0 := by
  let F := f ∘ fold x.idx
  have a : F x.flat = f x := by simp [F,fold]
  have b : Continuous F := c.comp (fold_cont x.idx)
  split
  · rename_i h
    have e : cut r f ∘ fold x.idx =ᶠ[𝓝 x.flat] fun y => F y - r := by
      filter_upwards [b.continuousAt.eventually (lt_mem_nhds (a.symm ▸ h : r < F x.flat))]
        with y hy
      exact max_eq_right (sub_nonneg.mpr hy.le)
    rw [grad,e.gradient_eq]
    unfold gradient
    rw [fderiv_sub_const]
    rfl
  rename_i h
  have m : IsLocalMin (cut r f ∘ fold x.idx) x.flat := by
    filter_upwards with y
    change max 0 (F x.flat-r) ≤ max 0 (F y-r)
    rw [a,max_eq_left (sub_nonpos.mpr (not_lt.mp h))]
    exact le_max_left _ _
  rw [grad,gradient,m.fderiv_eq_zero,map_zero]

theorem cut_mem (l : LipschitzWith K f) (p : ∀ x, 0 < f x)
    (k : ∀ r > 0, HasCompactSupport (cut r f))
    (a : MemLp f 2 (μ N d)) (b : MemLp (grad f) 2 (μ N d)) :
    ∃ w : Space N d, ⇑((form N d).j w) =ᵐ[μ N d] f ∧ ⇑(slopeL N d w) =ᵐ[μ N d] grad f := by
  obtain ⟨r,_,h,t⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  have z : Tendsto r atTop (𝓝 0) := t.mono_right nhdsWithin_le_nhds
  have m (n : ℕ) : LipschitzWith (K+0) (cut (r n) f) :=
    (l.sub (LipschitzWith.const (r n))).const_max 0
  choose u i j using fun n => lip_mem (m n) (k _ (h n))
  have A : Tendsto (fun n => (form N d).j (u n)) atTop (𝓝 (a.toLp _)) := by
    apply dominated a (Eventually.of_forall i) a.coeFn_toLp
    · filter_upwards with n
      filter_upwards with x
      rw [cut,Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
      exact max_le (p x).le (sub_le_self _ (h n).le)
    filter_upwards with x
    simpa [cut,max_eq_right (p x).le] using
      (tendsto_const_nhds (x := (0:ℝ))).max ((tendsto_const_nhds (x := f x)).sub z)
  have B : Tendsto (fun n => slopeL N d (u n)) atTop (𝓝 (b.toLp _)) := by
    apply dominated b.norm (Eventually.of_forall j) b.coeFn_toLp
    · filter_upwards with n
      filter_upwards with x
      rw [cut_grad l.continuous];split <;> simp
    filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [z.eventually (gt_mem_nhds (p x))] with n hn
    rw [cut_grad l.continuous,ite_eq_left hn]
  let w : Ambient N d := toLp 2 (a.toLp _,b.toLp _)
  have C : Tendsto (fun n => (u n).val) atTop (𝓝 w) :=
    ((prod_continuous_toLp 2 (H N d) (V N d)).tendsto _).comp (A.prodMk_nhds B)
  exact ⟨⟨w,(core N d).isClosed_topologicalClosure.mem_of_tendsto C
    (Eventually.of_forall fun n => (u n).property)⟩,a.coeFn_toLp,b.coeFn_toLp⟩

end
end LiYau.Book
