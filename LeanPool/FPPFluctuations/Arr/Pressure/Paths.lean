/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Pressure.Geometry
import LeanPool.FPPFluctuations.Arr.Line
import LeanPool.FPPFluctuations.Tube.Cover
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.Basic

/-! # Cutting an axial passage into pressure steps -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper Set
open FPPFluctuations.Strip FPPFluctuations.Tube

namespace FPPFluctuations.Arr

universe u

/-- A scaled step cost computed from an endpoint function. The spatial coordinates
of both endpoints are relative to the center of the initial cell. -/
def pressureStep (f : Pt 1 × Pt 1 → ℝ) (W A a h B c t : ℝ) (j j' : ℤ) : ℝ :=
  if |((j' - j : ℤ) : ℝ)| * h * W ≤ B * a then
    ⨅ (x : Icc (-h / 2) (h / 2))
      (y : pressureCell h (j' - j)),
      (f (pt t ((x.val + h * j) * W), pt (t + a) ((y.val + h * j) * W)) - a) / A
  else c * |((j' - j : ℤ) : ℝ)| * h * W / A

theorem continuous_pressure_endpoints (W h t a : ℝ) (j : ℤ) :
    Continuous (fun z : ℝ × ℝ =>
      (pt t ((z.1 + h * j) * W), pt (t + a) ((z.2 + h * j) * W))) := by
  have hs : Continuous (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1)) :=
    (show Isometry (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1)) from
      Isometry.of_dist_eq fun a b => PiLp.dist_single_same 2 (fun _ : Fin 1 => ℝ) 0 a b).continuous
  have hp (s : ℝ) : Continuous (pt s) :=
    (WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin 1))).comp
      (continuous_const.prodMk hs)
  exact ((hp t).comp ((continuous_fst.add_const (h * j)).mul_const W)).prodMk
    ((hp (t + a)).comp ((continuous_snd.add_const (h * j)).mul_const W))

theorem pressure_step_le (X : Setting.{u} 1) {m M W A a h B : ℝ}
    (hm : 0 < m) (hρ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hW : 0 ≤ W) (hA : 0 < A) (ha : 0 < a) (hh : 0 < h) (hw : h * W ≤ a)
    (hB : 2 * (m + 1) / m ≤ B)
    (ω : X.Ω) (t : ℝ) {j j' : ℤ} {x y : ℝ}
    (hx : x ∈ pressureCell h j) (hy : y ∈ pressureCell h j') :
    pressureStep (fun p => X.passTime ω p.1 p.2) W A a h B (m / 2) t j j' ≤
      (X.passTime ω (pt t (x * W)) (pt (t + a) (y * W)) - a) / A := by
  unfold pressureStep
  split_ifs with hcut
  · have hx' : x - h * j ∈ Icc (-h / 2) (h / 2) := by
      simpa only [mem_Icc, neg_div] using abs_le.mp (pressureCell_abs_sub hx)
    have hy' : y - h * j ∈ pressureCell h (j' - j) := by
      have hy₀ := hy.1
      have hy₁ := hy.2
      change h * (j' : ℝ) - h / 2 ≤ y at hy₀
      change y ≤ h * (j' : ℝ) + h / 2 at hy₁
      change h * ((j' - j : ℤ) : ℝ) - h / 2 ≤ y - h * j ∧
        y - h * j ≤ h * ((j' - j : ℤ) : ℝ) + h / 2
      push_cast
      constructor <;> linarith only [hy₀, hy₁]
    let F (z : ℝ × ℝ) :=
      (X.passTime ω (pt t ((z.1 + h * j) * W)) (pt (t + a) ((z.2 + h * j) * W)) - a) / A
    have hc : Continuous F :=
      (((Proofs.Profiles.continuous_passTime (fun ω x => (hρ ω x).2) ω).comp
        (continuous_pressure_endpoints W h t a j)).sub continuous_const).div_const A
    let u : Icc (-h / 2) (h / 2) := ⟨x - h * j, hx'⟩
    let v : pressureCell h (j' - j) := ⟨y - h * j, hy'⟩
    have H := pressure_cellInf_le hc u v
    change (⨅ (p : Icc (-h / 2) (h / 2)) (q : pressureCell h (j' - j)), F (p, q)) ≤ _
    refine H.trans_eq ?_
    simp only [F, u, v, sub_add_cancel]
  · let Δ := |((j' - j : ℤ) : ℝ)| * h * W
    have hd := pressureCell_dist_ge (t := t) (a := a) hh.le hW hx hy
    have hb := (Infra.TimeConstant.passage_bounds hm.le (hρ ω)
      (pt t (x * W)) (pt (t + a) (y * W))).1
    rw [Infra.TimeConstant.passage_eq_surface] at hb
    change _ ≤ X.passTime ω (pt t (x * W)) (pt (t + a) (y * W)) at hb
    have hcut' : B * a < Δ := lt_of_not_ge hcut
    have hma : (2 * (m + 1) / m) * a ≤ Δ := (mul_le_mul_of_nonneg_right hB ha.le).trans hcut'.le
    have hcoef : m * (2 * (m + 1) / m) = 2 * (m + 1) := by field_simp
    have hΔ : 2 * (m + 1) * a ≤ m * Δ := by
      simpa only [← mul_assoc, hcoef] using mul_le_mul_of_nonneg_left hma hm.le
    have hraw := mul_le_mul_of_nonneg_left (show Δ - h * W ≤ _ from hd) hm.le
    apply div_le_div_of_nonneg_right _ hA.le
    change m / 2 * |((j' - j : ℤ) : ℝ)| * h * W ≤ _
    rw [show m / 2 * |((j' - j : ℤ) : ℝ)| * h * W = m * Δ / 2 by dsimp [Δ]; ring]
    have hw' := mul_le_mul_of_nonneg_left hw hm.le
    linarith only [hΔ, hraw, hw', hb]

private theorem pressure_exists_cuts (X : Setting.{u} 1) (ω : X.Ω) {a W : ℝ}
    (ha : 0 < a) (hW : 0 < W) :
    ∀ (k : ℕ) (y ε : ℝ), 0 < ε →
      ∃ xs : Fin (k + 2) → ℝ, xs 0 = 0 ∧ xs (Fin.last (k + 1)) = y ∧
        (∑ i : Fin (k + 1),
          X.passTime ω (pt ((i : ℝ) * a) (xs i.castSucc * W))
            (pt ((i : ℝ) * a + a) (xs i.succ * W))) ≤
          X.passTime ω (pt 0 0) (pt ((k + 1 : ℕ) * a) (y * W)) + ε := by
  intro k
  induction k with
  | zero =>
    intro y ε hε
    refine ⟨Fin.snoc (fun _ : Fin 1 => 0) y, rfl, Fin.snoc_last _ _, ?_⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, Fin.snoc_last, Fin.snoc_castSucc]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
    exact le_add_of_nonneg_right hε.le
  | succ k ih =>
    intro y ε hε
    let t := (k + 1 : ℕ) * a
    let u := (k + 2 : ℕ) * a
    let p : Pt 1 := pt 0 0
    let q := pt u (y * W)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hu : u = t + a := by dsimp [u, t]; push_cast; ring
    have hsplit := passTime_eq_iInf_line X ω (a := p) (b := q) (t := t)
      (by simpa only [p, tube_lon_pt] using ht)
      (by simpa only [q, tube_lon_pt, hu] using le_add_of_nonneg_right (a := t) ha.le)
    obtain ⟨z, hz⟩ := exists_lt_of_ciInf_lt
      (hsplit ▸ (lt_add_of_pos_right (X.passTime ω p q) (half_pos hε)))
    obtain ⟨xs, hx₀, hxlast, hxs⟩ := ih (z / W) (ε / 2) (half_pos hε)
    let ys : Fin (k + 3) → ℝ := Fin.snoc xs y
    refine ⟨ys, ?_, Fin.snoc_last _ _, ?_⟩
    · change Fin.snoc (α := fun _ => ℝ) xs y (Fin.castSucc 0) = 0
      rw [Fin.snoc_castSucc, hx₀]
    dsimp only [ys]
    rw [Fin.sum_univ_castSucc]
    have hlast : (∑ i : Fin (k + 1),
        X.passTime ω (pt ((i.castSucc.val : ℝ) * a) (ys i.castSucc.castSucc * W))
          (pt ((i.castSucc.val : ℝ) * a + a) (ys i.castSucc.succ * W))) =
        ∑ i : Fin (k + 1), X.passTime ω (pt ((i : ℝ) * a) (xs i.castSucc * W))
          (pt ((i : ℝ) * a + a) (xs i.succ * W)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [ys, Fin.val_castSucc, Fin.snoc_castSucc, ← Fin.castSucc_succ]
    rw [hlast]
    simp only [Fin.val_last, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hxlast,
      div_mul_cancel₀ _ hW.ne'] at *
    change _ + X.passTime ω (pt t z) (pt (t + a) (y * W)) ≤ X.passTime ω p q + ε
    change _ ≤ X.passTime ω p (pt t z) + ε / 2 at hxs
    rw [← hu]
    rw [← hsplit] at hz
    change _ + X.passTime ω (pt t z) q ≤ _
    linarith only [hxs, hz]

/-- At each positive number of steps there is a cell chain whose scaled sum
is bounded by the scaled axial passage time with one unit of tolerance. -/
theorem exists_pressure_chain (X : Setting.{u} 1) {m M W A a h B : ℝ}
    (hm : 0 < m) (hρ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hW : 0 < W) (hA : 0 < A) (ha : 0 < a) (hh : 0 < h) (hw : h * W ≤ a)
    (hB : 2 * (m + 1) / m ≤ B) (k : ℕ) (hk : 0 < k) (ω : X.Ω) :
    ∃ js : Fin (k + 1) → ℤ, js 0 = 0 ∧
      (∑ i : Fin k, pressureStep (fun p => X.passTime ω p.1 p.2) W A a h B (m / 2)
        ((i : ℝ) * a) (js i.castSucc) (js i.succ)) ≤
      (X.passTime ω (pt 0 0) (pt ((k : ℝ) * a) 0) + 1 - k * a) / A := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨xs, hx₀, hxlast, hxs⟩ := pressure_exists_cuts X ω ha hW n 0 1 one_pos
  have hcover (i : Fin (n + 2)) : ∃ j : ℤ, (i = 0 → j = 0) ∧ xs i ∈ pressureCell h j := by
    by_cases hi : i = 0
    · refine ⟨0, fun _ => rfl, ?_⟩
      rw [hi, hx₀, pressureCell_zero]
      exact ⟨by linarith only [hh], by linarith only [hh]⟩
    · obtain ⟨j, hj⟩ := tube_floor_cell (xs i) hh
      obtain ⟨hl, hu⟩ := abs_le.mp hj
      exact ⟨j, fun he => (hi he).elim, by constructor <;> linarith only [hl, hu]⟩
  choose js hjs hcs using hcover
  refine ⟨js, hjs 0 rfl, ?_⟩
  refine (Finset.sum_le_sum (fun (i : Fin (n + 1)) _ =>
    pressure_step_le X hm hρ hW.le hA ha hh hw hB ω ((i : ℝ) * a)
      (hcs i.castSucc) (hcs i.succ))).trans ?_
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (by simpa only [zero_mul] using hxs) _) hA.le

end FPPFluctuations.Arr
