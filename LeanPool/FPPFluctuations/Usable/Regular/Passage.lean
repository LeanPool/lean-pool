/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
import LeanPool.FPPFluctuations.Usable.Regular.AnnularPaths
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.FiniteInfluence
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.LocalExtension
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Modulus.ModulusPairs
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SlabComparison.SlabGeometry
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SmallMean.ChainGeometry
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! Free passage-time estimates from annular tests and their transfer to an interior strip window.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Metric Set
open FPPFluctuations.BoundJ FPPFluctuations.Strip
open scoped ENNReal BigOperators

namespace FPPFluctuations.Usable

universe u

private theorem annular_dist_le {E : Type*} [PseudoMetricSpace E] {z x y : E} {r : ℝ}
    (hx : x ∈ closedBall z r) (hy : y ∈ closedBall z r) : dist x y ≤ 2 * r := by
  linarith only [dist_triangle_right x y z, mem_closedBall.mp hx, mem_closedBall.mp hy]

private noncomputable def freeArcCost (X : Setting.{u} 1) (ω : X.Ω)
    (γ : RectifiableCurve (Pt 1)) (t : ℝ) : ℝ :=
  let v := projIcc (0 : ℝ) 1 zero_le_one t
  ((γ.subcurve 0 v le_rfl v.property.1 v.property.2).cost fun x => ENNReal.ofReal (X.ρ ω x)).toReal

private theorem freeArcCost_of_mem (X : Setting.{u} 1) (ω : X.Ω) (γ : RectifiableCurve (Pt 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    freeArcCost X ω γ t =
      ((γ.subcurve 0 t le_rfl ht.1 ht.2).cost fun x => ENNReal.ofReal (X.ρ ω x)).toReal := by
  let cost (v : Icc (0 : ℝ) 1) :=
    ((γ.subcurve 0 v le_rfl v.property.1 v.property.2).cost fun x =>
      ENNReal.ofReal (X.ρ ω x)).toReal
  change cost (projIcc 0 1 zero_le_one t) = cost ⟨t, ht⟩
  rw [projIcc_of_mem zero_le_one ht]

private theorem freeArcCost_sub (X : Setting.{u} 1) (ω : X.Ω) (γ : RectifiableCurve (Pt 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    freeArcCost X ω γ b - freeArcCost X ω γ a =
      ((γ.subcurve a b ha hab hb).cost fun x => ENNReal.ofReal (X.ρ ω x)).toReal := by
  have hρ : Measurable (fun x => ENNReal.ofReal (X.ρ ω x)) :=
    (X.measurable_ρ.comp measurable_prodMk_left).ennreal_ofReal
  rw [freeArcCost_of_mem X ω γ ⟨ha.trans hab, hb⟩,
    freeArcCost_of_mem X ω γ ⟨ha, hab.trans hb⟩,
    ← γ.cost_subcurve_add hρ le_rfl ha hab hb,
    ENNReal.toReal_add (Proofs.Classical.setting_curve_cost_ne_top X ω _)
      (Proofs.Classical.setting_curve_cost_ne_top X ω _), add_sub_cancel_left]

private theorem freeArcCost_sub_bounds (X : Setting.{u} 1) (ω : X.Ω) (γ : RectifiableCurve (Pt 1))
    {ε : ℝ}
    (hNear : (γ.cost (fun x => ENNReal.ofReal (X.ρ ω x))).toReal ≤
      X.passTime ω (γ.toFun 0) (γ.toFun 1) + ε)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    X.passTime ω (γ.toFun a) (γ.toFun b) ≤ freeArcCost X ω γ b - freeArcCost X ω γ a ∧
    freeArcCost X ω γ b - freeArcCost X ω γ a ≤ X.passTime ω (γ.toFun a) (γ.toFun b) + ε := by
  rw [freeArcCost_sub X ω γ ha hab hb]
  exact ⟨by simpa only [RectifiableCurve.subcurve_start, RectifiableCurve.subcurve_end] using
    Proofs.Classical.passTime_le_curve_cost X ω (γ.subcurve a b ha hab hb),
    Proofs.Classical.nearoptimal_subarc X ω γ hNear ha hab hb⟩

private theorem annular_free_bounds (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (ω : X.Ω) (x y : Pt 1) :
    m * dist x y ≤ X.passTime ω x y ∧ X.passTime ω x y ≤ M * dist x y :=
  Infra.TimeConstant.passage_bounds hm.le (hX ω) x y

private theorem annular_path_le_of_bounds {z : Pt 1} {γ : ℝ → Pt 1} {f : ℝ → ℝ}
    {D : Pt 1 → Pt 1 → ℝ} {μ c U h : ℝ} (hγ : Continuous γ)
    (htri : ∀ x y w, D x w ≤ D x y + D y w) (hdiag : ∀ x, D x x = 0)
    (hD : ∀ x y, D x y ≤ U * dist x y)
    (hμ : 0 < μ) (hc : 0 < c) (hU : 0 ≤ U) (hh : 1 ≤ h)
    (hlower : ∀ {a b}, 0 ≤ a → a ≤ b → b ≤ 1 →
      μ * dist (γ a) (γ b) ≤ f b - f a)
    (hupper : ∀ {a b}, 0 ≤ a → a ≤ b → b ≤ 1 →
      f b - f a ≤ U * dist (γ a) (γ b) + 1)
    (N J L : ℕ) (e : ℕ → ℝ) (he : ∀ j ∈ Finset.Icc J L, 0 ≤ e j)
    (hN : 4 * U + 1 ≤ (N : ℝ) * (μ * c)) (hJ : (2 : ℝ) ^ J ≤ 2 * h)
    (hlocal : ∀ j ∈ Finset.Icc J L, ∀ {a b}, 0 ≤ a → a ≤ b → b ≤ 1 →
      γ a ∈ closedBall z (2 * 2 ^ j) → (2 : ℝ) ^ j ≤ dist (γ a) z →
      dist (γ a) (γ b) ≤ c * 2 ^ j → D (γ a) (γ b) ≤ f b - f a + e j)
    (hball : MapsTo γ (Icc 0 1) (ball z (2 ^ (L + 1)))) :
    D (γ 0) (γ 1) ≤ f 1 - f 0 + (4 * U * h + 2 * ((N + 1 : ℕ) : ℝ) *
      ∑ j ∈ Finset.Icc J L, e j) := by
  apply annular_path_le hγ htri hdiag hμ hc hlower N J L e he _ hlocal _ (by positivity) _ hball
  · intro j a b ha hab hb hja hjb
    have hr : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hdist := mul_le_mul_of_nonneg_left (annular_dist_le hja hjb) hU
    have hbound := mul_le_mul_of_nonneg_right hN (zero_le_one.trans hr)
    linarith only [hupper ha hab hb, hdist, hbound, hr]
  · intro a b ha hab hb hja hjb
    have hdist := mul_le_mul_of_nonneg_left (annular_dist_le hja hjb) hU
    have hbound := mul_le_mul_of_nonneg_left hJ hU
    have hnonneg : 0 ≤ μ * dist (γ a) (γ b) := by positivity
    linarith only [hD (γ a) (γ b), hlower ha hab hb, hdist, hbound, hnonneg]

/-- Short annular tests give a free passage-time estimate between points in a smaller ball. -/
theorem abs_passTime_sub_dist_le_of_annTests (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (ω : X.Ω)
    {c h R P : ℝ} (hc : 0 < c) (hh : 1 ≤ h) (z : Pt 1) {N J L : ℕ}
    (hN : 4 * max M 1 + 1 ≤ (N : ℝ) * (min m 1 * c)) (hJ : (2 : ℝ) ^ J ≤ 2 * h)
    (hR : R < (2 : ℝ) ^ (L + 1)) (hP : P + (M * (2 * P) + 1) / m ≤ R)
    (e : ℕ → ℝ) (he : ∀ j ∈ Finset.Icc J L, 0 ≤ e j)
    (htest : ∀ j ∈ Finset.Icc J L, AnnTest X z (2 ^ j) c (e j) ω)
    {x y : Pt 1} (hx : x ∈ closedBall z P) (hy : y ∈ closedBall z P) :
    |X.passTime ω x y - dist x y| ≤ (4 * max M 1 + 1) * h +
      2 * ((N + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc J L, e j := by
  let U := max M 1
  let μ := min m 1
  have hU₀ : 0 ≤ U := zero_le_one.trans (le_max_right _ _)
  have hμ₀ : 0 < μ := lt_min hm one_pos
  have hM : 0 ≤ M := hm.le.trans ((hX ω x).1.trans (hX ω x).2)
  have hP₀ : 0 ≤ P := dist_nonneg.trans (mem_closedBall.mp hx)
  have hPR : P ≤ R := (le_add_of_nonneg_right (by positivity)).trans hP
  have hxy := annular_dist_le hx hy
  have hpass := annular_free_bounds X hm hX ω
  have htri := Infra.TimeConstant.setting_passTime_triangle X ω
  have hdiag (v : Pt 1) : X.passTime ω v v = 0 := by
    exact le_antisymm (by simpa only [dist_self, mul_zero] using (hpass v v).2)
      (by simpa only [dist_self, mul_zero] using (hpass v v).1)
  apply abs_le.mpr
  constructor
  · obtain ⟨γ, h0, h1, hnear₀⟩ := Proofs.Classical.exists_nearoptimal_curve X ω x y
      (div_pos one_pos (zero_lt_one.trans_le hh))
    have hnear : (γ.cost fun v => ENNReal.ofReal (X.ρ ω v)).toReal ≤
        X.passTime ω (γ.toFun 0) (γ.toFun 1) + 1 / h := by simpa only [h0, h1] using hnear₀
    have hinv : 1 / h ≤ 1 := (div_le_one (zero_lt_one.trans_le hh)).mpr hh
    let f := freeArcCost X ω γ
    have hsub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
        X.passTime ω (γ.clamped a) (γ.clamped b) ≤ f b - f a ∧
        f b - f a ≤ X.passTime ω (γ.clamped a) (γ.clamped b) + 1 / h := by
      rw [γ.clamped_eq ⟨ha, hab.trans hb⟩, γ.clamped_eq ⟨ha.trans hab, hb⟩]
      exact freeArcCost_sub_bounds X ω γ hnear ha hab hb
    have hball : MapsTo γ.clamped (Icc 0 1) (ball z (2 ^ (L + 1))) := by
      intro t ht
      rw [γ.clamped_eq ht]
      have hlocal := Proofs.Classical.nearoptimal_mem_closedBall X hm hX ω γ hinv hnear ht
      rw [h0, h1] at hlocal
      have hrad := mem_closedBall.mp hlocal
      have hrad' : (M * dist x y + 1) / m ≤ (M * (2 * P) + 1) / m :=
        div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hxy hM) le_rfl) hm.le
      exact mem_ball.mpr ((dist_triangle _ x z).trans_lt (by
        linarith only [hrad, hrad', mem_closedBall.mp hx, hP, hR]))
    have hpath := annular_path_le_of_bounds (f := f) (D := dist) (μ := μ) (c := c) (U := U)
      γ.continuous_clamped dist_triangle dist_self (fun v w => le_mul_of_one_le_left dist_nonneg
        (le_max_right _ _))
      hμ₀ hc hU₀ hh
      (fun a b d => (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg).trans
        ((hpass _ _).1.trans (hsub a b d).1))
      (fun a b d => (hsub a b d).2.trans (add_le_add
        ((hpass _ _).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)) hinv))
      N J L e he hN hJ
      (fun j hj {a b} ha hab hb hz₁ hz₂ hstep => by
        have htest' := (abs_le.mp (htest j hj (γ.clamped a) ⟨hz₂, mem_closedBall.mp hz₁⟩ (γ.clamped
          b) hstep)).1
        have hsub' := (hsub ha hab hb).1
        linarith only [htest', hsub'])
      hball
    have htot : f 1 - f 0 ≤ X.passTime ω x y + 1 / h := by
      change freeArcCost X ω γ 1 - freeArcCost X ω γ 0 ≤ _
      rw [freeArcCost_sub X ω γ le_rfl zero_le_one le_rfl, Proofs.Classical.cost_full_subcurve]
      exact hnear₀
    rw [γ.clamped_eq ⟨le_rfl, zero_le_one⟩, γ.clamped_eq ⟨zero_le_one, le_rfl⟩, h0, h1] at hpath
    linarith only [hpath, htot, hinv, hh]
  · let γ : ℝ → Pt 1 := AffineMap.lineMap x y
    let f (t : ℝ) := t * dist x y
    have hchord {a b : ℝ} (hab : a ≤ b) : dist (γ a) (γ b) = f b - f a := by
      change dist (AffineMap.lineMap x y a) (AffineMap.lineMap x y b) = _
      rw [dist_lineMap_lineMap, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab)]
      dsimp [f]
      ring
    have hball : MapsTo γ (Icc 0 1) (ball z (2 ^ (L + 1))) :=
      fun _ ht => closedBall_subset_ball (hPR.trans_lt hR) ((convex_closedBall z P).lineMap_mem hx
        hy ht)
    have hpath := annular_path_le_of_bounds (f := f) (D := X.passTime ω) (μ := μ) (c := c) (U := U)
      AffineMap.lineMap_continuous htri hdiag
      (fun v w => (hpass v w).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
      hμ₀ hc hU₀ hh
      (fun _ hab _ => (mul_le_of_le_one_left dist_nonneg (min_le_right _ _)).trans (hchord hab).le)
      (fun _ hab _ => (hchord hab).ge.trans ((le_mul_of_one_le_left dist_nonneg
        (le_max_right M 1)).trans (le_add_of_nonneg_right zero_le_one)))
      N J L e he hN hJ
      (fun j hj {a b} _ hab _ hz₁ hz₂ hstep => by
        have htest' := (abs_le.mp (htest j hj (γ a) ⟨hz₂, mem_closedBall.mp hz₁⟩ (γ b) hstep)).2
        rw [← hchord hab]
        linarith only [htest'])
      hball
    dsimp only [γ, f] at hpath
    rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, zero_mul, one_mul, sub_zero]
      at hpath
    linarith only [hpath, show 0 ≤ h from zero_le_one.trans hh]

/-- When the full deterministic influence ball lies between the face layers,
the free passage time computes the strip distance. -/
theorem annular_stripDist_eq_passTime (X : Setting.{u} 1) {m M n : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (ω : X.Ω)
    {x y : Pt 1} (hx : x ∈ strip n) (hy : y ∈ strip n)
    (hdeep : ∀ v ∈ closedBall x ((M * dist x y + 1) / m), 2 ≤ Pt.lon v ∧ Pt.lon v ≤ n - 2) :
    stripDist M (X.ρ ω) n x y = X.passTime ω x y := by
  rw [strip_eq_set] at hx hy
  rw [show stripDist M (X.ρ ω) n x y =
      IsotropicVariance.passageTime (Infra.Slab.extDensity (e1Slab 0 n) M (X.ρ ω)) x y from
    Infra.Slab.passTime_eq_passageTime_extDensity _ _ _ hx hy]
  apply Proofs.Classical.passage_eq_of_local_upper_extension X hm hX ω x y
  · intro v
    by_cases hv : v ∈ (e1Slab (m := 1) 0 n).set
    · rw [Infra.Slab.extDensity_of_mem _ _ _ hv, Paper.Slab.density]
      split_ifs
      · exact (hX ω v).2
      · exact le_rfl
    · rw [Infra.Slab.extDensity_of_notMem _ _ _ hv]
      exact (hX ω v).2
  · exact Infra.Slab.extDensity_le _ (fun v => (hX ω v).2)
  · intro v hv
    obtain ⟨hleft, hright⟩ := hdeep v hv
    have hmem : v ∈ strip n := ⟨by linarith only [hleft], by linarith only [hright]⟩
    rw [strip_eq_set] at hmem
    have hcoord : Infra.Slab.slabCoord (e1Slab 0 n) v = Pt.lon v := by
      rw [e1Slab, Proofs.SmallMean.slabCoord_constVAdd, zero_smul, Pt.lon_zero, sub_zero]
    have hface : 2 ≤ infDist v (e1Slab 0 n).faces :=
      Proofs.SlabComparison.le_infDist_faces _ (hcoord.symm ▸ hleft)
        (by change 2 ≤ n - Infra.Slab.slabCoord (e1Slab 0 n) v
            rw [hcoord]
            linarith only [hright])
    rw [Infra.Slab.extDensity_of_mem _ _ _ hmem, Paper.Slab.density,
      ite_eq_right (by linarith only [hface])]

end FPPFluctuations.Usable
