/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Defs.Model
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.LocalExtension
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Modulus.ModulusPairs
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SlabComparison.SlabGeometry
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SmallMean.ChainGeometry

/-! Deterministic transfer of a uniform free passage-time estimate to the strip. -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set Metric
open FPPFluctuations.Strip

namespace FPPFluctuations.Shape

universe u

private theorem density_le_extension (X : Setting.{u} 1) {M : ℝ} (hM : X.IsUpperBound M)
    (n : ℝ) (ω : X.Ω) (p : Pt 1) :
    X.ρ ω p ≤ Infra.Slab.extDensity (e1Slab 0 n) M (X.ρ ω) p := by
  by_cases hp : p ∈ (e1Slab 0 n).set
  · rw [Infra.Slab.extDensity_of_mem _ _ _ hp, Paper.Slab.density]
    split_ifs
    · exact hM ω p
    · exact le_rfl
  · rw [Infra.Slab.extDensity_of_notMem _ _ _ hp]
    exact hM ω p

private theorem stripDist_eq_extension (X : Setting.{u} 1) (M n : ℝ) (ω : X.Ω)
    {x y : Pt 1} (hx : x ∈ strip n) (hy : y ∈ strip n) :
    stripDist M (X.ρ ω) n x y =
      IsotropicVariance.passageTime (Infra.Slab.extDensity (e1Slab 0 n) M (X.ρ ω)) x y := by
  rw [strip_eq_set] at hx hy
  exact Infra.Slab.passTime_eq_passageTime_extDensity _ _ _ hx hy

private theorem passTime_le_stripDist (X : Setting.{u} 1) {M n : ℝ} (hM : X.IsUpperBound M)
    (ω : X.Ω) {x y : Pt 1} (hx : x ∈ strip n) (hy : y ∈ strip n) :
    X.passTime ω x y ≤ stripDist M (X.ρ ω) n x y := by
  rw [stripDist_eq_extension X M n ω hx hy]
  exact Proofs.Modulus.passageTime_mono (density_le_extension X hM n ω)
    (Infra.Slab.extDensity_le _ (hM ω)) x y

private theorem stripDist_eq_passTime_of_short_step (X : Setting.{u} 1)
    {m M n : ℝ} (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (ω : X.Ω) {x y : Pt 1} (hx : x ∈ strip n) (hy : y ∈ strip n)
    {a : ℝ} (ha : 4 ≤ a) (hx₀ : a ≤ Pt.lon x) (hx₁ : Pt.lon x ≤ n - a)
    (hstep : M * dist x y + 1 ≤ m * (a / 2)) :
    stripDist M (X.ρ ω) n x y = X.passTime ω x y := by
  rw [stripDist_eq_extension X M n ω hx hy]
  have hM : X.IsUpperBound M := fun ω p => (hX ω p).2
  apply Proofs.Classical.passage_eq_of_local_upper_extension X hm hX ω x y _
    (density_le_extension X hM n ω) (Infra.Slab.extDensity_le _ (hM ω))
  intro p hp
  have hd : dist p x ≤ a / 2 :=
    (mem_closedBall.mp hp).trans ((div_le_iff₀ hm).mpr (by linarith only [hstep]))
  obtain ⟨hl, hu⟩ := abs_le.mp ((Infra.Slab.abs_lon_sub_le p x).trans hd)
  have hp₀ : 2 ≤ Pt.lon p := by linarith only [hl, hx₀, ha]
  have hp₁ : Pt.lon p ≤ n - 2 := by linarith only [hu, hx₁, ha]
  have hmem : p ∈ strip n := ⟨by linarith only [hp₀], by linarith only [hp₁]⟩
  rw [strip_eq_set] at hmem
  have hcoord : Infra.Slab.slabCoord (e1Slab 0 n) p = Pt.lon p := by
    rw [e1Slab, Proofs.SmallMean.slabCoord_constVAdd, zero_smul, Pt.lon_zero, sub_zero]
  have hface : 2 ≤ infDist p (e1Slab 0 n).faces :=
    Proofs.SlabComparison.le_infDist_faces _ (hcoord.symm ▸ hp₀)
      (by change 2 ≤ n - Infra.Slab.slabCoord (e1Slab 0 n) p
          rw [hcoord]
          linarith only [hp₁])
  rw [Infra.Slab.extDensity_of_mem _ _ _ hmem, Paper.Slab.density,
    ite_eq_right (by linarith only [hface])]

private theorem exists_inward_point {n a : ℝ} (ha : 0 ≤ a) (hn : 2 * a ≤ n)
    {x : Pt 1} (hx : x ∈ strip n) :
    ∃ x' : Pt 1, a ≤ Pt.lon x' ∧ Pt.lon x' ≤ n - a ∧ dist x x' ≤ a := by
  let t := max a (min (n - a) (Pt.lon x))
  have ht₀ : a ≤ t := le_max_left _ _
  have ht₁ : t ≤ n - a := max_le (by linarith only [hn]) (min_le_left _ _)
  have hs₀ : Pt.lon x - a ≤ t :=
    (le_min (by linarith only [hx.2]) (by linarith only [ha])).trans (le_max_right _ _)
  have hs₁ : t ≤ Pt.lon x + a :=
    max_le (by linarith only [hx.1]) ((min_le_right _ _).trans (by linarith only [ha]))
  refine ⟨Pt.mk t (Pt.tr x), ht₀, ht₁, ?_⟩
  rw [Infra.Slab.dist_eq_abs_lon_sub (show Pt.tr x = Pt.tr (Pt.mk t (Pt.tr x)) from rfl),
    Pt.lon_mk]
  exact abs_le.mpr ⟨by linarith only [hs₁], by linarith only [hs₀]⟩

private theorem strip_chord_cost_le (X : Setting.{u} 1) {m M n a R E : ℝ}
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (ω : X.Ω)
    (ha : 4 ≤ a) (z : Pt 1) {N : ℕ} (hN : 0 < N)
    (hstep : M * (2 * R / N) + 1 ≤ m * (a / 2))
    (hgood : ∀ u ∈ closedBall z R, ∀ v ∈ closedBall z R,
      |X.passTime ω u v - dist u v| ≤ E)
    {u v : Pt 1} (hu : u ∈ closedBall z R) (hv : v ∈ closedBall z R)
    (hu₀ : a ≤ Pt.lon u) (hu₁ : Pt.lon u ≤ n - a)
    (hv₀ : a ≤ Pt.lon v) (hv₁ : Pt.lon v ≤ n - a) :
    stripDist M (X.ρ ω) n u v ≤ dist u v + N * E := by
  let p (k : ℕ) := AffineMap.lineMap u v ((k : ℝ) / N)
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp₀ : p 0 = u := by simp [p]
  have hpN : p N = v := by simp [p, hN₀.ne']
  have hp_arg (k : ℕ) (hk : k ≤ N) : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN₀).mpr (Nat.cast_le.mpr hk)⟩
  have hp_ball (k : ℕ) (hk : k ≤ N) : p k ∈ closedBall z R :=
    (convex_closedBall z R).lineMap_mem hu hv (hp_arg k hk)
  have hp_margin (k : ℕ) (hk : k ≤ N) :
      a ≤ Pt.lon (p k) ∧ Pt.lon (p k) ≤ n - a := by
    obtain ⟨ht₀, ht₁⟩ := hp_arg k hk
    simp only [p, AffineMap.lineMap_apply_module, Pt.lon_add, Pt.lon_smul]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left hu₀ (sub_nonneg.mpr ht₁),
        mul_le_mul_of_nonneg_left hv₀ ht₀]
    · nlinarith only [mul_le_mul_of_nonneg_left hu₁ (sub_nonneg.mpr ht₁),
        mul_le_mul_of_nonneg_left hv₁ ht₀]
  have hp_strip (k : ℕ) (hk : k ≤ N) : p k ∈ strip n := by
    obtain ⟨hl, hh⟩ := hp_margin k hk
    exact ⟨by linarith only [hl, ha], by linarith only [hh, ha]⟩
  have hdist (k : ℕ) : dist (p k) (p (k + 1)) = dist u v / N := by
    dsimp only [p]
    rw [dist_lineMap_lineMap, Real.dist_eq, Nat.cast_add, Nat.cast_one, ← sub_div,
      show (k : ℝ) - (k + 1) = -1 by ring, neg_div, abs_neg, abs_of_nonneg (by positivity)]
    ring
  have hσ : DensityBounds m M (X.ρ ω) :=
    ⟨hm, X.measurable_ρ.comp measurable_prodMk_left, fun x => (hX ω x).1, fun x => (hX ω x).2⟩
  have huv : dist u v ≤ 2 * R := by
    linarith only [dist_triangle_right u v z, mem_closedBall.mp hu, mem_closedBall.mp hv]
  have hshort (k : ℕ) (hk : k + 1 ≤ N) :
      stripDist M (X.ρ ω) n (p k) (p (k + 1)) ≤ dist u v / N + E := by
    have hk' : k ≤ N := Nat.le_trans (Nat.le_succ k) hk
    have hlen : M * dist (p k) (p (k + 1)) + 1 ≤ m * (a / 2) := by
      rw [hdist]
      exact (add_le_add
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right huv hN₀.le) hσ.upper_pos.le)
          le_rfl).trans hstep
    obtain ⟨hl, hh⟩ := hp_margin k hk'
    rw [stripDist_eq_passTime_of_short_step X hm hX ω (hp_strip k hk')
      (hp_strip (k + 1) hk) ha hl hh hlen]
    have h := (abs_le.mp (hgood _ (hp_ball k hk') _ (hp_ball (k + 1) hk))).2
    rw [hdist] at h
    linarith only [h]
  have hchain (k : ℕ) (hk : k ≤ N) :
      stripDist M (X.ρ ω) n (p 0) (p k) ≤ k * (dist u v / N + E) := by
    induction k with
    | zero =>
      simpa only [dist_self, mul_zero, Nat.cast_zero, zero_mul] using
        stripDist_le_mul_dist hσ (hp_strip 0 (Nat.zero_le _)) (hp_strip 0 hk)
    | succ k ih =>
      have hk' : k ≤ N := Nat.le_trans (Nat.le_succ k) hk
      have ht := stripDist_triangle hσ (hp_strip 0 (Nat.zero_le _))
        (hp_strip k hk') (hp_strip (k + 1) hk)
      rw [Nat.cast_succ, add_mul, one_mul]
      exact ht.trans (add_le_add (ih hk') (hshort k hk))
  have h := hchain N le_rfl
  rw [hp₀, hpN, mul_add, mul_div_cancel₀ _ hN₀.ne'] at h
  exact h

/-- On a free good event, inward connections and an interior chord control the strip error. -/
theorem abs_stripDist_sub_dist_le_of_free_window (X : Setting.{u} 1)
    {m M n a R E : ℝ} (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (ω : X.Ω)
    (ha : 4 ≤ a) (hn : 2 * a ≤ n) (hE : 0 ≤ E) (z : Pt 1) {N : ℕ} (hN : 0 < N)
    (hstep : M * (2 * R / N) + 1 ≤ m * (a / 2))
    (hgood : ∀ u ∈ closedBall z R, ∀ v ∈ closedBall z R,
      |X.passTime ω u v - dist u v| ≤ E)
    {x y : Pt 1} (hx : x ∈ closedBall z (R - a) ∩ strip n)
    (hy : y ∈ closedBall z (R - a) ∩ strip n) :
    |stripDist M (X.ρ ω) n x y - dist x y| ≤ 2 * (M + 1) * a + N * E := by
  have ha₀ : 0 ≤ a := by linarith only [ha]
  have hσ : DensityBounds m M (X.ρ ω) :=
    ⟨hm, X.measurable_ρ.comp measurable_prodMk_left, fun x => (hX ω x).1, fun x => (hX ω x).2⟩
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNE : E ≤ N * E := le_mul_of_one_le_left hE hN₁
  apply abs_le.mpr
  constructor
  · have hfree := (abs_le.mp (hgood x (closedBall_subset_closedBall (by linarith only [ha₀]) hx.1)
        y (closedBall_subset_closedBall (by linarith only [ha₀]) hy.1))).1
    have hle := passTime_le_stripDist X (fun ω x => (hX ω x).2) ω hx.2 hy.2
    have hpos : 0 ≤ 2 * (M + 1) * a := by have := hσ.upper_pos; positivity
    linarith only [hfree, hle, hpos, hNE]
  · obtain ⟨u, hu₀, hu₁, hxu⟩ := exists_inward_point ha₀ hn hx.2
    obtain ⟨v, hv₀, hv₁, hyv⟩ := exists_inward_point ha₀ hn hy.2
    have huS : u ∈ strip n := ⟨by linarith only [hu₀, ha₀], by linarith only [hu₁, ha₀]⟩
    have hvS : v ∈ strip n := ⟨by linarith only [hv₀, ha₀], by linarith only [hv₁, ha₀]⟩
    have hu : u ∈ closedBall z R := mem_closedBall.mpr <|
      (dist_triangle_left u z x).trans (by linarith only [hxu, mem_closedBall.mp hx.1])
    have hv : v ∈ closedBall z R := mem_closedBall.mpr <|
      (dist_triangle_left v z y).trans (by linarith only [hyv, mem_closedBall.mp hy.1])
    have hchord := strip_chord_cost_le X hm hX ω ha z hN hstep hgood hu hv hu₀ hu₁ hv₀ hv₁
    have huCost := stripDist_le_mul_dist hσ hx.2 huS
    have hvCost := stripDist_le_mul_dist hσ hvS hy.2
    rw [dist_comm v y] at hvCost
    have h₁ := stripDist_triangle hσ hx.2 huS hy.2
    have h₂ := stripDist_triangle hσ huS hvS hy.2
    have h₃ := dist_triangle4 u x y v
    rw [dist_comm u x] at h₃
    have hends := mul_le_mul_of_nonneg_left (add_le_add hxu hyv) hσ.upper_pos.le
    linarith only [h₁, h₂, h₃, huCost, hvCost, hchord, hxu, hyv, hends]

end FPPFluctuations.Shape
