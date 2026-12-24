/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Downstream LeanPool port of gpartin/C19Core at commit
08d4e14fc0b26857a08f631224cb58794a5abeae. The upstream C19Core source is
MIT-licensed; its attribution is retained in the repository notices.
-/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.Closure

/-! LeanPool C19Core coarse-graining module. -/

@[expose] public section

namespace C19Core.CoarseGraining
open BigOperators LeanDirac
noncomputable section

variable {Site : Type}

/-- Exported C19Core declaration: Amplitudes. -/
abbrev Amplitudes (Site : Type) := Site → ℝ × ℝ

/-- A fixed director shared by both fields, with independent real amplitudes at every site. -/
def collinear (q : Amplitudes Site) : State Site :=
  ⟨fun i => c3ScaleReal (q i).1 (basis 0), fun i => c3ScaleReal (q i).2 (basis 0)⟩

/-- Exported C19Core declaration: matterForce. -/
def matterForce (p c : ℝ) : ℝ := -(p^2 + c^2) * p

/-- Exported C19Core declaration: substrateForce. -/
def substrateForce (p c : ℝ) : ℝ := -(p^2 + 3 * (c^2 - 19^2)^5 / 19^8) * c

/-- Exported C19Core declaration: spring. -/
def spring (g : C19Lattice Site) (c : Site → ℝ) (i : Site) : ℝ :=
  2 * ∑ n, c19Weight n * (c (g.neighbor i n) - c i)

/-- Exported C19Core declaration: collinearForce. -/
def collinearForce (g : C19Lattice Site) (q : Amplitudes Site) : Amplitudes Site :=
  fun i => (matterForce (q i).1 (q i).2,
    substrateForce (q i).1 (q i).2 + spring g (fun j => (q j).2) i)

/-- Exported C19Core declaration: collinearStep. -/
def collinearStep (g : C19Lattice Site) (h : ℝ) (old now : Amplitudes Site) :
    Amplitudes Site :=
  fun i => 2 • now i - old i + h^2 • collinearForce g now i

/-- Exported C19Core declaration: collinear_area_zero. -/
theorem collinear_area_zero (q : Amplitudes Site) (e : Bond Site) :
    bondAreaDifference (collinear q) e = 0 := by
  simp [collinear, bondAreaDifference, axial_wedge, difference_eq_sub]

/-- Exported C19Core declaration: endpoint_collinear. -/
private theorem endpoint_collinear (q : Amplitudes Site) (e : Bond Site) (i : Site) :
    endpointGradient (collinear q) e i = (0,
      c3ScaleReal (e.weight * ((q e.source).2 - (q e.target).2)) (basis 0)) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · simp [endpointGradient, areaGradient, springGradient, collinear_area_zero, adjoint_zero,
      c3ScaleReal]
  · simp only [endpointGradient, areaGradient, collinear_area_zero, neg_zero, adjoint_zero]
    simp [springGradient, collinear, chiBondDifference, difference_eq_sub, c3ScaleReal]
    ring

/-- Exported C19Core declaration: directed_spring_sum. -/
private theorem directed_spring_sum [Fintype Site] [DecidableEq Site] (g : C19Lattice Site)
    (c : Site → ℝ) (i : Site) :
    (∑ e : C19Edge Site,
      ((if (c19Bond g e).source = i then
        (c19Bond g e).weight * (c (c19Bond g e).source - c (c19Bond g e).target) else 0) -
       (if (c19Bond g e).target = i then
        (c19Bond g e).weight * (c (c19Bond g e).source - c (c19Bond g e).target) else 0))) =
      -spring g c i := by
  classical
  let edge := fun e : C19Edge Site => c19Bond g e
  let amount := fun e => (edge e).weight * (c (edge e).source - c (edge e).target)
  let out := fun e => if (edge e).source = i then amount e else 0
  let incoming := fun e => if (edge e).target = i then amount e else 0
  let rev : C19Edge Site ≃ C19Edge Site :=
    { toFun := reverseC19Edge g
      invFun := reverseC19Edge g
      left_inv := fun e => reverse_edge_involutive g e
      right_inv := fun e => reverse_edge_involutive g e }
  have hrev (e : C19Edge Site) : incoming (rev e) = -out e := by
    have hre : rev e = reverseC19Edge g e := rfl
    rw [hre]
    dsimp only [incoming, out, amount, edge]
    rw [c19_reverse_bond_source, c19_reverse_bond_target, c19_reverse_bond_weight]
    split <;> ring
  have hin : (∑ e, incoming e) = -(∑ e, out e) := by
    rw [← rev.sum_comp incoming]
    simp_rw [hrev, Finset.sum_neg_distrib]
  have hout : (∑ e, out e) = -(∑ n, c19Weight n * (c (g.neighbor i n) - c i)) := by
    classical
    change (∑ e : Site × C19Neighbor,
      if e.1 = i then c19Weight e.2 * (c e.1 - c (g.neighbor e.1 e.2)) else 0) = _
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  change (∑ e, (out e - incoming e)) = _
  rw [Finset.sum_sub_distrib, hin, hout, spring]
  ring

/-- Exported C19Core declaration: springVector. -/
private def springVector : ℝ →+ SiteVector where
  toFun x := (0, c3ScaleReal x (basis 0))
  map_zero' := Prod.ext rfl (by funext j; simp [c3ScaleReal])
  map_add' x y := Prod.ext (by simp) (by funext j; simp [c3ScaleReal, add_mul])

/-- Exported C19Core declaration: siteGradient_collinear. -/
private theorem siteGradient_collinear [Fintype Site] (g : C19Lattice Site) (q : Amplitudes Site)
    (i : Site) : siteGradient (collinear q) (c19Bond g) i =
      onsiteGradient (collinear q) i + springVector (-spring g (fun j => (q j).2) i) := by
  classical
  let amount := fun e : C19Edge Site => (c19Bond g e).weight *
    ((q (c19Bond g e).source).2 - (q (c19Bond g e).target).2)
  have he (e : C19Edge Site) :
      endpointGradient (collinear q) (c19Bond g e) i = springVector (amount e) :=
    endpoint_collinear q (c19Bond g e) i
  have ho (e : C19Edge Site) (b : Prop) [Decidable b] :
      (if b then endpointGradient (collinear q) (c19Bond g e) i else 0) =
        springVector (if b then amount e else 0) := by
    split <;> simp [he]
  simp only [siteGradient, ho, ← map_sub, ← map_sum]
  dsimp only [amount]
  rw [directed_spring_sum g (fun j => (q j).2) i]

/-- Exported C19Core declaration: collinear_acceleration. -/
theorem collinear_acceleration [Fintype Site] (g : C19Lattice Site) (q : Amplitudes Site) :
    LeanGauge.acceleration (collinear q) (c19Bond g) = collinear (collinearForce g q) := by
  apply state_ext
  · funext i j
    have hg := congrArg (fun v => v.1 j) (acceleration_eq_neg_gradient (collinear q) (c19Bond g) i)
    change (LeanGauge.acceleration (collinear q) (c19Bond g)).psi i j = _ at hg
    rw [hg, siteGradient_collinear]
    simp [onsiteGradient, collinear, axial_density, springVector, collinearForce, matterForce,
      c3ScaleReal]
    ring
  · funext i j
    have hg := congrArg (fun v => v.2 j) (acceleration_eq_neg_gradient (collinear q) (c19Bond g) i)
    change (LeanGauge.acceleration (collinear q) (c19Bond g)).chi i j = _ at hg
    rw [hg, siteGradient_collinear]
    simp [onsiteGradient, collinear, axial_density, springVector, collinearForce, substrateForce,
      c3ScaleReal]
    ring

/-- No projections or clamps occur in either time layer or in the resulting layer. -/
theorem nativeStep_collinear [Fintype Site] (g : C19Lattice Site) (h : ℝ)
    (old now : Amplitudes Site) :
    LeanGauge.advance h (c19Bond g) (collinear old) (collinear now) =
      collinear (collinearStep g h old now) := by
  apply state_ext <;> funext i j <;>
    simp only [LeanGauge.advance, collinear_acceleration] <;>
    simp [collinear, collinearStep, c3ScaleReal,
      smul_eq_mul] <;> ring

/-- A nonzero change in the positive χ amplitude changes the matter force on occupied data. -/
theorem matterForce_changes_on_occupied (p c d : ℝ) (hp : 0 < p) (hc : 0 < c) (hcd : c < d) :
    matterForce p d < matterForce p c := by
  unfold matterForce
  have hs : c^2 < d^2 := by nlinarith
  exact mul_lt_mul_of_pos_right (by linarith) hp

end
end C19Core.CoarseGraining
