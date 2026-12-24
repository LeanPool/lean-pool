/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Patch
public import LeanPool.LiYau.Book.GluedLY
public import LeanPool.LiYau.Form.IntrinsicLY

/-! # Optimal coefficient with the local energy of the closed form -/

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

private theorem compose_log {X : Type*} [MetricSpace X] {G : X → ℝ × ℝ}
    {F : ℝ × ℝ → ℝ} (a : LipschitzWith K G) (b : ContDiff ℝ 1 F)
    (q : ∀ y, F (G y) ≠ 0) : LocallyLipschitz (fun y => log (F (G y))) := by
  intro y
  obtain ⟨L,U,o,l⟩ := (b.contDiffAt.log (q y)).exists_lipschitzOnWith
  exact ⟨_,G ⁻¹' U,a.continuous.continuousAt o,l.comp a.lipschitzOnWith (fun _ i => i)⟩

omit [NeZero N] in
private theorem log_pair {X : Type*} [MetricSpace X] {u v : X → ℝ}
    (a : LipschitzWith K u) (b : LipschitzWith L v) (d N : ℕ) (t : ℝ)
    (q : ∀ x, 0 < gaussian d t (u x ^ 2) - reflect N * gaussian d t (v x ^ 2)) :
    LocallyLipschitz (fun x => log (gaussian d t (u x ^ 2) - reflect N
      * gaussian d t (v x ^ 2))) := by
  let F (z : ℝ × ℝ) := gaussian d t (z.1^2) - reflect N * gaussian d t (z.2^2)
  have c : ContDiff ℝ 1 F := by
    unfold F gaussian
    exact (contDiff_const.mul ((contDiff_fst.pow 2).neg.div_const _).exp).sub (contDiff_const.mul
      (contDiff_const.mul ((contDiff_snd.pow 2).neg.div_const _).exp))
  exact compose_log (a.prodMk b) c (fun y => (q y).ne')

omit [NeZero N] in
theorem log_lip (p : 2 ≤ N) (h : 0 < t) (x : Point N d) :
    LocallyLipschitz (fun y => log (heat t x y)) :=
  log_pair (LipschitzWith.dist_left x)
    ((LipschitzWith.dist_left (mirror x.flat)).comp (flat_lip (N := N))) d N t (heat_pos p h x)

theorem form_iff (d : ℕ) (p : 2 ≤ N) :
    (dirichlet N d).HasLY (dominant N d) heat A 0 δ ↔ GluedLY d N A δ := by
  unfold FormData.IsDirichlet.HasLY GluedLY Inequality
  simp only [add_zero]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro h
  apply forall_congr'
  intro x
  apply eventually_congr
  filter_upwards [lip_gamma (log_lip p h x)] with y hy
  rw [hy]

theorem form_optimal (d : ℕ) (p : 2 ≤ N) :
    IsLeast {δ : ℝ | ∃ A : ℝ, (dirichlet N d).HasLY (dominant N d) heat A 0 δ}
      (((N:ℝ)-1)^2) := by
  simp_rw [form_iff d p]
  exact glued_optimal d p

end
end LiYau.Book
