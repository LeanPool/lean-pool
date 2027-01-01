/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Gamma

/-! # Local Lipschitz representatives and their energy -/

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

omit [NeZero N] in
theorem lip_patch (l : LocallyLipschitz f) (x : Point N d) :
    ∃ (U : Set (Point N d)) (g : Point N d → ℝ) (K : ℝ≥0),
      IsOpen U ∧ x ∈ U ∧ LipschitzWith K g ∧ HasCompactSupport g ∧ EqOn f g U := by
  obtain ⟨K,s,h,m⟩ := l x
  obtain ⟨g,b,e⟩ := m.extend_real
  let R := |g x| + 1
  let c (y : Point N d) := max 0 (R - dist y x)
  have p : LipschitzWith 1 c := by
    simpa [c] using ((LipschitzWith.const R).sub (LipschitzWith.dist_left x)).const_max 0
  let U := interior s ∩ {y | |g y| < c y}
  have o : IsOpen U := isOpen_interior.inter (isOpen_lt b.continuous.abs p.continuous)
  refine ⟨U,_,_,o,⟨mem_interior_iff_mem_nhds.mpr h,?_⟩,(b.max p.neg).min p,?_,?_⟩
  · change |g x| < c x
    exact lt_of_lt_of_le (by simp [R]) (le_max_right _ (R - dist x x))
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x R)
    intro y hy
    by_contra a
    have j : c y = 0 := max_eq_left (sub_nonpos.mpr (not_le.mp (mt mem_closedBall.mpr a)).le)
    exact hy (by simp [j])
  intro y hy
  obtain ⟨a,b⟩ := abs_lt.mp (show |g y| < c y from hy.2)
  exact (e (interior_subset hy.1)).trans
    (by simp only [Pi.neg_apply,max_eq_left a.le,min_eq_left b.le])

omit [NeZero N] in
theorem lip_domain (l : LocallyLipschitz f) : (form N d).LocalDomain univ f := by
  intro x _
  obtain ⟨U,g,K,o,h,c,k,e⟩ := lip_patch l x
  obtain ⟨a,j,_⟩ := lip_mem c k
  exact ⟨U,o,h,a,j.mono fun _ hy i => hy.trans (e i).symm⟩

theorem lip_gamma (l : LocallyLipschitz f) :
    ∀ᵐ x ∂μ N d, (dirichlet N d).localGamma (dominant N d) f x = ‖grad f x‖ ^ 2 := by
  suffices H : ∀ᵐ x ∂(μ N d).restrict univ,
      (dirichlet N d).localGamma (dominant N d) f x = ‖grad f x‖ ^ 2 by
    simpa using H
  apply patch_ae
  intro x _
  obtain ⟨U,g,K,o,h,c,k,e⟩ := lip_patch l x
  obtain ⟨a,j,w⟩ := lip_mem c k
  have b := (dirichlet N d).localGamma_rep (dominant N d) (u := a) (f := f) o
    (j.mono fun _ hy i => hy.trans (e i).symm)
  refine ⟨U,o,h,?_⟩
  filter_upwards [b,ae_restrict_of_ae (gamma a),ae_restrict_of_ae w,
    ae_restrict_mem o.measurableSet] with y hy i q r
  have t : Tendsto (fold y.idx) (𝓝 y.flat) (𝓝 y) := by
    simpa [fold] using (fold_cont y.idx).tendsto y.flat
  have z : f ∘ fold y.idx =ᶠ[𝓝 y.flat] g ∘ fold y.idx :=
    (t.eventually (o.mem_nhds r)).mono fun _ m => e m
  rw [hy,i,q,grad,grad,z.gradient_eq]

end
end LiYau.Book
