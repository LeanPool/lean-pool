/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Threshold
public import LeanPool.LiYau.Book.BellGradient

/-! # Membership of heat rows in the closed form domain -/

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

private theorem grad_linear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {F G : E → ℝ} (l : Differentiable ℝ F) (m : Differentiable ℝ G)
    (a b : ℝ) (x : E) :
    gradient (fun y => a * F y + b * G y) x = a • gradient F x + b • gradient G x := by
  change gradient (a • F + b • G) x = _
  unfold gradient
  simp only [fderiv_add ((l x).const_smul a) ((m x).const_smul b),
    fderiv_const_smul (l x),fderiv_const_smul (m x),map_add,map_smulₛₗ,
    starRingEnd_apply,star_trivial]

/-- The real-valued indicator that two page indices coincide. -/
def eye (i j : Fin N) : ℝ := if i = j then 1 else 0

theorem image_grad (t : ℝ) (i j : Fin N) (u v : Flat d) :
    gradient (imageSum i j t u) v =
      eye i j • gradient (bell t u) v + R i j • gradient (bell t (mirror u)) v := by
  have e : imageSum i j t u = fun w =>
      eye i j * bell t u w + R i j * bell t (mirror u) w := by
    funext w
    by_cases b : i = j <;> simp [eye,imageSum,b]
  rw [e]
  exact grad_linear ((bell_smooth t u).differentiable (by simp))
    ((bell_smooth t (mirror u)).differentiable (by simp)) _ _ _

theorem row_grad (t : ℝ) (x : Point N d) (j : Fin N) (a : v ∈ upper d) :
    grad (heat t x) (fold j v) =
      eye x.idx j • gradient (bell t x.flat) v +
        R x.idx j • gradient (bell t (mirror x.flat)) v := by
  have e : heat t x ∘ fold j =ᶠ[𝓝 v] imageSum x.idx j t x.flat := by
    filter_upwards [(upper_open d).mem_nhds a] with w hw
    exact row_image t x j (show 0 < w.snd from hw).le
  rw [grad_fold _ j a,e.gradient_eq,image_grad]

theorem row_grad_mem (h : 0 < t) (x : Point N d) :
    MemLp (grad (heat t x)) 2 (μ N d) := by
  apply pages_mem (grad_measurable _).aestronglyMeasurable
  intro j
  have b := ((bell_gradient_mem h x.flat).const_smul (eye x.idx j)).add
    ((bell_gradient_mem h (mirror x.flat)).const_smul (R x.idx j))
  apply (b.restrict _).ae_eq
  filter_upwards [ae_restrict_mem (upper_open d).measurableSet] with v hv
  exact (row_grad t x j hv).symm

theorem row_domain (p : 2 ≤ N) (h : 0 < t) (x : Point N d) :
    ∃ w : Space N d, (form N d).j w = row t x ∧
      ⇑(slopeL N d w) =ᵐ[μ N d] grad (heat t x) := by
  obtain ⟨K,l⟩ := row_lip h x
  obtain ⟨w,e,j⟩ := cut_mem l (heat_pos p h x) (fun _ => row_compact p h x)
    (row_mem h x) (row_grad_mem h x)
  exact ⟨w,Lp.ext (e.trans (row_ae h x).symm),j⟩

end
end LiYau.Book
