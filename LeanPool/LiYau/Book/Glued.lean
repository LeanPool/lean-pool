/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Volume

/-! # A continuous reflection formula on the glued metric space -/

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

/-- The book heat kernel written in terms of the book distance and a reflected Gaussian. -/
def heat (t : ℝ) (x y : Point N d) :=
  gaussian d t (dist y x ^ 2) - reflect N * gaussian d t (dist y.flat (mirror x.flat) ^ 2)

theorem heat_symm (t : ℝ) (x y : Point N d) : heat t x y = heat t y x := by
  rw [heat,heat,dist_comm x y,← mirror_swap x.flat,dist_comm (mirror x.flat)]

theorem heat_cont (t : ℝ) : Continuous (fun z : Point N d × Point N d => heat t z.1 z.2) := by
  have b : Continuous (gaussian d t) := by
    unfold gaussian
    exact continuous_const.mul (continuous_id.neg.div_const _).rexp
  exact (b.comp ((continuous_snd.dist continuous_fst).pow 2)).sub
    (continuous_const.mul (b.comp (((flat_lip.continuous.comp continuous_snd).dist
      (mirror_isometry.continuous.comp (flat_lip.continuous.comp continuous_fst))).pow 2)))

theorem reflected (d : ℕ) (D r s t : ℝ) :
    gaussian d t (D+(s+r)^2) =
      gaussian d t (D+(s-r)^2) * exp (-(r*s/t)) := by
  rw [gaussian,gaussian,mul_assoc _ (exp _) (exp _),← Real.exp_add]
  congr 2
  ring

theorem heat_put (i j : Fin N) (t : ℝ) (a : 0 ≤ u.snd) (b : 0 ≤ v.snd) :
    heat t (put i u a) (put j v b) = kernel t i u.ofLp j v.ofLp := by
  rw [heat,put_dist,put_flat,put_flat,flat_sq,mirror_fst,mirror_snd,sub_neg_eq_add]
  by_cases e : i = j
  · rw [ite_eq_left_iff.mpr (fun n => (n e.symm).elim),flat_sq,reflected]
    simp only [kernel,e,decide_true,page,gap,factor,ite_true]
    change _ = gaussian d t (‖v.fst-u.fst‖^2+(v.snd-u.snd)^2) *
      (1-reflect N*exp (-(u.snd*v.snd/t)))
    ring
  rw [ite_eq_right_iff.mpr (fun k => (e k.symm).elim),flat_sq,mirror_fst,mirror_snd,
    sub_neg_eq_add]
  simp only [kernel,decide_eq_false e,page,gap,factor,Bool.false_eq_true,ite_false,reflect]
  change _ = gaussian d t (‖v.fst-u.fst‖^2+(v.snd+u.snd)^2) * (2/(N:ℝ))
  ring

theorem heat_eq (t : ℝ) (x y : Point N d) :
    heat t x y = kernel t x.idx x.flat.ofLp y.idx y.flat.ofLp := by
  simpa only [put_self] using heat_put x.idx y.idx t x.nonneg y.nonneg

theorem heat_pos (p : 2 ≤ N) (h : 0 < t) (x y : Point N d) : 0 < heat t x y := by
  rw [heat_eq]
  exact page_pos p h _ x.nonneg y.nonneg

end
end LiYau.Book
