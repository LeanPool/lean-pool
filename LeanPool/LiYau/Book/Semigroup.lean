/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Initial
public import LeanPool.LiYau.Book.Operator

/-! # Recovery at time zero and pointwise Chapman–Kolmogorov -/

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

theorem row_pair (h : 0 < t) (f : H N d) (x : Point N d) :
    applyRow t f x = inner ℝ (row t x) f :=
  (applyRow_eq h (EventuallyEq.refl _ _) x).1

theorem row_limit [NeZero N] (p : 2 ≤ N) (h : 0 < t) (a : H N d) (x : Point N d) :
    Tendsto (fun r => applyRow r ((dirichlet N d).heat t a) x) (𝓝[>] 0)
      (𝓝 (applyRow t a x)) := by
  have b : Tendsto (fun r : ℝ => r+t) (𝓝[>] 0) (𝓝 t) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      (tendsto_id (x := 𝓝 (0:ℝ)))).add_const t
  rw [row_pair h]
  apply (((row_derivative p h x).continuousAt.tendsto.comp b).inner
    (tendsto_const_nhds (x := a))).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change inner ℝ (row (r+t) x) a = _
  rw [← evolve p hr h x,(dirichlet N d).heat_symm h.le,row_pair hr]

theorem ck [NeZero N] (p : 2 ≤ N) (a : 0 < s) (b : 0 < t) (x y : Point N d) :
    heat (s+t) x y = ∫ z, heat s x z * heat t z y ∂μ N d := by
  have r := row_limit p a (row t y) x
  rw [evolve p b a y] at r
  obtain ⟨K,l⟩ := row_lip (add_pos b a) y
  have e := tendsto_nhds_unique (initial p (row_ae (add_pos b a) y) l x) r
  rw [add_comm,heat_symm,e,(applyRow_eq a (row_ae b y) x).2]
  apply integral_congr_ae
  filter_upwards with z
  rw [heat_symm (x := y)]

theorem applyRow_mem (p : 2 ≤ N) (h : 0 < t) (a : H N d) :
    MemLp (applyRow t a) 2 (μ N d) :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
    ((applyRow_bound p h a).trans_lt (by finiteness))

end
end LiYau.Book
