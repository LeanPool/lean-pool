/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Smooth
public import LeanPool.LiYau.Book.Patch
public import LeanPool.LiYau.Form.IntrinsicMetric

/-! # Unit energy controls the weak gradient on every open page -/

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
open FormData.IsDirichlet
variable [NeZero N]

theorem compact_unit (h : (dirichlet N d).Admissible (dominant N d) f)
    {S : Set (Point N d)} (k : IsCompact S) :
    ∃ a : Space N d, ∀ᵐ y ∂μ N d, y ∈ S →
      (form N d).j a y = f y ∧ ‖slopeL N d a y‖ ≤ 1 := by
  let D := dirichlet N d
  let m := dominant N d
  let z : Point N d := fold 0 0
  obtain ⟨r,i⟩ := k.isBounded.subset_ball z
  have t := isCompact_closedBall z r
  obtain ⟨M,b⟩ := t.exists_bound_of_continuousOn h.1.continuousOn
  let g (x : Point N d) := min |M| (max (-|M|) (f x))
  have p : D.Admissible m g := D.admissible_minimum m (D.admissible_constant m _)
    (D.admissible_maximum m (D.admissible_constant m _) h)
  have w (x) : |g x| ≤ |M| := abs_le.mpr
    ⟨le_min (neg_le_self (abs_nonneg _)) (le_max_left _ _),min_le_left _ _⟩
  obtain ⟨a,e⟩ := D.lift_compact p.2.1 w t (subset_univ _)
  have u : ∀ᵐ y ∂μ N d, y ∈ ball z r → (form N d).j a y = f y := by
    filter_upwards [e] with y hy l
    have j := ball_subset_closedBall l
    obtain ⟨a1,a2⟩ := abs_le.mp ((b y j).trans (le_abs_self M))
    rw [hy j]
    simp only [g,max_eq_right a1,min_eq_right a2]
  have q := D.localGamma_rep m (f := f) (u := a) isOpen_ball u
  rw [EventuallyEq,ae_restrict_iff' measurableSet_ball] at q
  refine ⟨a,?_⟩
  filter_upwards [q,u,h.2.2,gamma a] with y hy v w l j
  refine ⟨v (i j),?_⟩
  rw [hy (i j),l] at w
  nlinarith

theorem page_unit (h : (dirichlet N d).Admissible (dominant N d) f) (i : Fin N) :
    Smooth.Unit (upper d) (f ∘ fold i) := by
  intro φ c k s n m v
  obtain ⟨a,e⟩ := compact_unit h (k.isCompact.image (fold_cont i))
  have b := pages_ae.mp e i
  have t : (∫ u, fderiv ℝ φ u (-v) * (f ∘ fold i) u) =
      ∫ u, φ u * inner ℝ (slopeL N d a (fold i u)) v ∂half d := by
    rw [weak_parts a i c k s v,← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := upper d) (fun u hu => by simp [fderiv_of_notMem_tsupport ℝ (mt (@s u) hu)])]
    apply integral_congr_ae
    filter_upwards [b] with u hu
    by_cases j : u ∈ tsupport φ
    · rw [(hu (mem_image_of_mem _ j)).1];rfl
    simp [fderiv_of_notMem_tsupport ℝ j]
  rw [t]
  have l : Integrable φ (half d) := c.continuous.integrable_of_hasCompactSupport k
  apply (norm_integral_le_of_norm_le (l.mul_const ‖v‖) ?_).trans
  · rw [integral_mul_const,half,setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun u hu => image_eq_zero_of_notMem_tsupport (mt (@s u) hu)),m,one_mul]
  filter_upwards [b] with u hu
  by_cases j : u ∈ tsupport φ
  · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (n u),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hu (mem_image_of_mem _ j)).2)) (n u)
  simp [image_eq_zero_of_notMem_tsupport j]

end
end LiYau.Book
