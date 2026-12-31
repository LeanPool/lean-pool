/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.Order.ExtendFrom
public import LeanPool.MandelbrotLocalConnectivity.ArcSysD

/-! # Arcs and rays, part E

Part of the proof in `MLC/ArcSys.lean` (see the table there): arcs with straight ends in the
corners (`Rays.mk_arc`), and `hom_of_lifts`.
-/

public section

open Set Filter Topology Metric Complex

namespace MLC.ArcSys
open MLC.AlignM MLC.Cusp
open AmpFinal (Proper)
open MLC.ArmLoop (lift_eq mem_ball1)
open MLC.KahnTreeB (Un pt pt_cont pt_shift shift_ex VO)

/-! ## 8. Arcs with straight ends -/

/-- two arcs of the plane whose lifts have the same ends are homotopic -/
theorem hom_of_lifts {D : Set ℂ} {C : Type*} [TopologicalSpace C] {N : Set ℂ}
    {e : C × ℝ → ℂ} {θ : ℂ → C} {r : ℂ → ℝ} (X : Collar D N e θ r) {P : ℂ → ℂ}
    (hP : Univ Dᶜ P) {b b' : C(unitInterval, ℂ)} (hb : Proper D b) (hb' : Proper D b')
    {B B' : ℝ → ℂ} (hB : Continuous B) (hB' : Continuous B')
    (mB : ∀ y, B y ∈ ball (0 : ℂ) 1) (mB' : ∀ y, B' y ∈ ball (0 : ℂ) 1)
    (l : ∀ y, P (B y) = op b (sg y)) (l' : ∀ y, P (B' y) = op b' (sg y)) {m : ℝ}
    (j₀ : ∀ y ≤ -m, JoinedIn (ball 0 1 ∩ P ⁻¹' (N \ D)) (B y) (B' y))
    (j₁ : ∀ y ≥ m, JoinedIn (ball 0 1 ∩ P ⁻¹' (N \ D)) (B y) (B' y)) :
    OHom D (op b) (op b') :=
  by
  obtain ⟨u₀, u₁, n⟩ := X.near (opath_op hb).const
  obtain ⟨u₀', u₁', n'⟩ := X.near (opath_op hb').const
  have n := n 0 i0; have n' := n' 0 i0
  dsimp only at n n'
  have s0 := sg_mem (-m); have s1 := sg_mem m
  set t₀ := min (min u₀ u₀') (sg (-m)) with ht₀
  set t₁ := min (min u₁ u₁') (1 - sg m) with ht₁
  have a1 : t₀ ≤ u₀ := (min_le_left _ _).trans (min_le_left _ _)
  have a2 : t₀ ≤ u₀' := (min_le_left _ _).trans (min_le_right _ _)
  have a3 : t₁ ≤ u₁ := (min_le_left _ _).trans (min_le_left _ _)
  have a4 : t₁ ≤ u₁' := (min_le_left _ _).trans (min_le_right _ _)
  have p0 : 0 < t₀ := lt_min (lt_min n.h0 n'.h0) s0.1
  have p1 : 0 < t₁ := lt_min (lt_min n.h1 n'.h1) (by linarith [s1.2])
  have h0 := n.h0'; have h1 := n.h1'
  have N₁ : Near D N (op b) t₀ t₁ :=
    ⟨p0, by linarith, p1, by linarith, fun t ht => n.left t ⟨ht.1, ht.2.trans a1⟩,
      fun t ht => n.right t ⟨ht.1, ht.2.trans a3⟩⟩
  have N₂ : Near D N (op b') t₀ t₁ :=
    ⟨p0, by linarith, p1, by linarith, fun t ht => n'.left t ⟨ht.1, ht.2.trans a2⟩,
      fun t ht => n'.right t ⟨ht.1, ht.2.trans a4⟩⟩
  have hsub : Icc t₀ (1 - t₁) ⊆ Ioo 0 1 := fun t ht =>
    ⟨p0.trans_le ht.1, by linarith [ht.2]⟩
  have lmono : ∀ {t y}, t ∈ Ioo (0 : ℝ) 1 → t ≤ sg y → lt t ≤ y := fun {t y} ht h => by
    by_contra! h'; have := sg_mono h'; rw [sg_lt ht] at this; linarith
  have lmono' : ∀ {t y}, t ∈ Ioo (0 : ℝ) 1 → sg y ≤ t → y ≤ lt t := fun {t y} ht h => by
    by_contra! h'; have := sg_mono h'; rw [sg_lt ht] at this; linarith
  have m0 : t₀ ∈ Icc t₀ (1 - t₁) := ⟨le_rfl, by linarith⟩
  have m1 : 1 - t₁ ∈ Icc t₀ (1 - t₁) := ⟨by linarith, le_rfl⟩
  have lc := lt_cont.mono hsub
  exact
    same_ends X hP.diff.continuousOn (fun z hz => hP.maps hz) (opath_op hb) (opath_op hb')
      N₁ N₂ (β := fun t => B (lt t)) (β' := fun t => B' (lt t)) (hB.comp_continuousOn lc)
      (hB'.comp_continuousOn lc) (fun t _ => mB _) (fun t _ => mB' _)
      (fun t ht => by rw [l, sg_lt (hsub ht)]) (fun t ht => by rw [l', sg_lt (hsub ht)])
      (j₀ _ (lmono (hsub m0) (min_le_right _ _)))
      (j₁ _ (lmono' (hsub m1) (by linarith [min_le_right (min u₁ u₁') (1 - sg m)])))

section
variable {T D N : Set ℂ} {Ψ P : ℂ → ℂ} {Θ : Set ℝ} {κ : ℝ} (Y : Rays T D N Ψ P Θ κ)
include Y

lemma Rays.tail_mem {θ σ s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    pt (κ * s) (θ + σ * (κ * s)) ∈ Bx θ κ ∩ Hs θ σ κ :=
  by
  have h1 : 0 < κ * s := mul_pos Y.pos hs.1
  have h2 : κ * s ≤ κ := mul_le_of_le_one_right Y.pos.le hs.2
  have h3 : σ * (θ + σ * (κ * s) - θ) = κ * s := by rcases hσ with rfl | rfl <;> ring
  refine
    ⟨⟨h1, h2, ?_⟩, h1, by change 0 < σ * (θ + σ * (κ * s) - θ); rwa [h3], by
      change σ * (θ + σ * (κ * s) - θ) ≤ κ; rwa [h3]⟩
  change |θ + σ * (κ * s) - θ| ≤ κ
  rw [add_sub_cancel_left, abs_mul, abs_of_pos h1]
  rcases hσ with rfl | rfl <;> simpa using h2

lemma Rays.tail_lim {θ σ : ℝ} {l : Filter ℝ} {s : ℝ → ℝ} (hs : Tendsto s l (𝓝 0))
    (hp : ∀ᶠ t in l, 0 < s t) :
    Tendsto (fun t => Ψ (pt (κ * s t) (θ + σ * (κ * s t)))) l (𝓝 (Ψ (pt 0 θ))) :=
  by
  have h1 : ContinuousWithinAt Ψ {ζ | 0 ≤ ζ.re} (pt 0 θ) := Y.X.cont _ (le_refl (0 : ℝ))
  refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h2 : Continuous fun s : ℝ => pt (κ * s) (θ + σ * (κ * s)) :=
      pt_cont.comp (by fun_prop : Continuous fun s : ℝ => (κ * s, θ + σ * (κ * s)))
    have h3 := (h2.tendsto 0).comp hs
    simp only [mul_zero, add_zero] at h3; exact h3
  · filter_upwards [hp] with t ht using (mul_pos Y.pos ht).le

/-- An arc with a given middle part and straight ends. -/
theorem Rays.mk_arc {χ₀ χ₁ : ℂ → ℂ} {θ₀ θ₁ σ₀ σ₁ : ℝ} (c₀ : St P Ψ χ₀) (c₁ : St P Ψ χ₁)
    (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) (hσ₀ : σ₀ = 1 ∨ σ₀ = -1) (hσ₁ : σ₁ = 1 ∨ σ₁ = -1)
    {m : ℝ → ℂ} (hm : ContinuousOn m (Icc (-2) 2))
    (mm : ∀ y ∈ Icc (-2 : ℝ) 2, m y ∈ ball (0 : ℂ) 1)
    (m₀ : m (-2) = χ₀ (pt κ (θ₀ + σ₀ * κ))) (m₁ : m 2 = χ₁ (pt κ (θ₁ + σ₁ * κ))) :
    ∃ B : ℝ → ℂ,
      Continuous B ∧
        (∀ y, B y ∈ ball (0 : ℂ) 1) ∧
          (∀ y ∈ Icc (-2 : ℝ) 2, B y = m y) ∧
            (∀ y ≤ -2, ∃ ζ ∈ Bx θ₀ κ ∩ Hs θ₀ σ₀ κ, B y = χ₀ ζ) ∧
              (∀ y ≥ 2, ∃ ζ ∈ Bx θ₁ κ ∩ Hs θ₁ σ₁ κ, B y = χ₁ ζ) ∧
                ∃ b : C(unitInterval, ℂ), Proper D b ∧ ∀ y, P (B y) = op b (sg y) :=
  by
  let v₀ : ℝ → ℂ := fun y =>
    χ₀ (pt (κ * Real.exp (y + 2)) (θ₀ + σ₀ * (κ * Real.exp (y + 2))))
  let v₁ : ℝ → ℂ := fun y =>
    χ₁ (pt (κ * Real.exp (2 - y)) (θ₁ + σ₁ * (κ * Real.exp (2 - y))))
  let B : ℝ → ℂ := fun y => if y ≤ -2 then v₀ y else if y ≤ 2 then m y else v₁ y
  have e0 : ∀ y ≤ -2, B y = v₀ y := fun y h => ite_eq_left h
  have e1 : ∀ y ∈ Icc (-2 : ℝ) 2, B y = m y := fun y h =>
    by
    rcases h.1.eq_or_lt with h' | h'
    · rw [← h', e0 _ le_rfl, m₀]; simp [v₀]
    · simp only [B]; rw [ite_eq_right (not_le.2 h'), ite_eq_left h.2]
  have e2 : ∀ y ≥ 2, B y = v₁ y := fun y h =>
    by
    rcases h.eq_or_lt with h' | h'
    · rw [← h', e1 _ ⟨by norm_num, le_rfl⟩, m₁]; simp [v₁]
    · simp only [B]; rw [ite_eq_right (by linarith), ite_eq_right (not_le.2 h')]
  have c0 : Continuous v₀ :=
    c₀.cont.comp_continuous
      (pt_cont.comp
        (by fun_prop :
          Continuous fun y : ℝ => (κ * Real.exp (y + 2), θ₀ + σ₀ * (κ * Real.exp (y + 2)))))
      fun y => mul_pos Y.pos (Real.exp_pos _)
  have c1 : Continuous v₁ :=
    c₁.cont.comp_continuous
      (pt_cont.comp
        (by fun_prop :
          Continuous fun y : ℝ => (κ * Real.exp (2 - y), θ₁ + σ₁ * (κ * Real.exp (2 - y)))))
      fun y => mul_pos Y.pos (Real.exp_pos _)
  have hB : Continuous B := by
    rw [← continuousOn_univ]
    refine
      glue_on (k := id) continuous_id c0.continuousOn
        (glue_on (k := id) continuous_id (hm.mono fun y hy => ⟨hy.1.2, hy.2⟩)
          c1.continuousOn fun y _ h => ?_)
        fun y _ h => ?_
    · have h : y = 2 := h
      rw [h, m₁]; simp [v₁]
    · have h : y = -2 := h
      have h2 := (e0 (-2) le_rfl).symm.trans (e1 (-2) ⟨le_rfl, by norm_num⟩)
      rw [h, h2]; exact (ite_eq_left (by norm_num)).symm
  have t0 : ∀ y ≤ -2, ∃ ζ ∈ Bx θ₀ κ ∩ Hs θ₀ σ₀ κ, B y = χ₀ ζ := fun y h =>
    ⟨_, Y.tail_mem hσ₀ ⟨Real.exp_pos (y + 2), Real.exp_le_one_iff.2 (by linarith)⟩, e0 y h⟩
  have t1 : ∀ y ≥ 2, ∃ ζ ∈ Bx θ₁ κ ∩ Hs θ₁ σ₁ κ, B y = χ₁ ζ := fun y h =>
    ⟨_, Y.tail_mem hσ₁ ⟨Real.exp_pos (2 - y), Real.exp_le_one_iff.2 (by linarith)⟩, e2 y h⟩
  have mB : ∀ y, B y ∈ ball (0 : ℂ) 1 := fun y =>
    by
    rcases le_total y (-2) with h | h
    · obtain ⟨ζ, h1, h2⟩ := t0 y h; rw [h2]; exact c₀.maps h1.1.1
    rcases le_total y 2 with h' | h'
    · rw [e1 y ⟨h, h'⟩]; exact mm y ⟨h, h'⟩
    · obtain ⟨ζ, h1, h2⟩ := t1 y h'; rw [h2]; exact c₁.maps h1.1.1
  refine
    ⟨B, hB, mB, e1, t0, t1, ?_⟩
      -- the arc in the plane
  let f : ℝ → ℂ := fun t => P (B (lt t))
  have fc : ContinuousOn f (Ioo 0 1) :=
    Y.univ.diff.continuousOn.comp (hB.comp_continuousOn lt_cont) fun t _ => mB _
  have ex :
    ∀ (c : ℝ) {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → Real.exp (lt t + c) = t / (1 - t) * Real.exp c :=
    fun c t ht => by rw [Real.exp_add, exp_lt ht]
  have ex' :
    ∀ (c : ℝ) {t : ℝ},
      t ∈ Ioo (0 : ℝ) 1 → Real.exp (c - lt t) = Real.exp c * ((1 - t) / t) :=
    fun c t ht => by rw [Real.exp_sub, exp_lt ht, div_eq_mul_inv, inv_div]
  have L0 : Tendsto f (𝓝[>] 0) (𝓝 (Ψ (pt 0 θ₀))) :=
    by
    have h1 : Tendsto (fun t : ℝ => t / (1 - t) * Real.exp 2) (𝓝[>] 0) (𝓝 0) :=
      by
      have h2 : ContinuousAt (fun t : ℝ => t / (1 - t) * Real.exp 2) 0 :=
        by
        have h4 : ContinuousAt (fun t : ℝ => 1 - t) 0 := by fun_prop
        have h5 : ContinuousAt (fun t : ℝ => t) 0 := by fun_prop
        exact (h5.div h4 (by norm_num)).mul continuousAt_const
      have h3 := h2.tendsto; simp only [zero_div, zero_mul] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h6 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) (sg (-2)) := Ioo_mem_nhdsGT (sg_mem _).1
    refine (Y.tail_lim (θ := θ₀) (σ := σ₀) h1 ?_).congr' ?_
    · filter_upwards [h6] with t ht
      have := ht.2.trans (sg_mem (-2)).2
      exact mul_pos (div_pos ht.1 (by linarith)) (Real.exp_pos _)
    · filter_upwards [h6] with t ht
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (sg_mem (-2)).2⟩
      have h7 : lt t ≤ -2 := by by_contra! h'; have := sg_mono h'; rw [sg_lt ht'] at this; linarith
        [ht.2]
      simp only [f]; rw [e0 _ h7]; simp only [v₀]
      rw [c₀.lift _ (mul_pos Y.pos (Real.exp_pos _)), ex 2 ht']
  have L1 : Tendsto f (𝓝[<] 1) (𝓝 (Ψ (pt 0 θ₁))) :=
    by
    have h1 : Tendsto (fun t : ℝ => Real.exp 2 * ((1 - t) / t)) (𝓝[<] 1) (𝓝 0) :=
      by
      have h2 : ContinuousAt (fun t : ℝ => Real.exp 2 * ((1 - t) / t)) 1 :=
        by
        have h4 : ContinuousAt (fun t : ℝ => 1 - t) 1 := by fun_prop
        have h5 : ContinuousAt (fun t : ℝ => t) 1 := by fun_prop
        exact continuousAt_const.mul (h4.div h5 (by norm_num))
      have h3 := h2.tendsto; simp only [sub_self, zero_div, mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h6 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (sg 2) (1 : ℝ) := Ioo_mem_nhdsLT (sg_mem _).2
    refine (Y.tail_lim (θ := θ₁) (σ := σ₁) h1 ?_).congr' ?_
    · filter_upwards [h6] with t ht
      have := (sg_mem 2).1.trans ht.1
      exact mul_pos (Real.exp_pos _) (div_pos (by linarith [ht.2]) this)
    · filter_upwards [h6] with t ht
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨(sg_mem 2).1.trans ht.1, ht.2⟩
      have h7 : 2 ≤ lt t := by
        by_contra! h'
        have hbound := sg_mono h'
        rw [sg_lt ht'] at hbound
        linarith only [hbound, ht.1]
      simp only [f]; rw [e2 _ h7]; simp only [v₁]
      rw [c₁.lift _ (mul_pos Y.pos (Real.exp_pos _)), ex' 2 ht']
  have gc := continuousOn_Icc_extendFrom_Ioo fc L0 L1
  have g0 := eq_lim_at_left_extendFrom_Ioo zero_lt_one L0
  have g1 := eq_lim_at_right_extendFrom_Ioo zero_lt_one L1
  have gi : ∀ t ∈ Ioo (0 : ℝ) 1, extendFrom (Ioo 0 1) f t = f t := fun t ht =>
    extendFrom_extends fc t ht
  refine
    ⟨pathOf _ gc,
      proper_pathOf gc (by rw [g0]; exact Y.foot _ hθ₀) (by rw [g1]; exact Y.foot _ hθ₁)
        fun t ht => by rw [gi t ht]; exact Y.univ.maps (mB _),
      fun y => ?_⟩
  rw [op_pathOf gc ⟨(sg_mem y).1.le, (sg_mem y).2.le⟩, gi _ (sg_mem y)]; simp only [f];
  rw [lt_sg]

end
end MLC.ArcSys
