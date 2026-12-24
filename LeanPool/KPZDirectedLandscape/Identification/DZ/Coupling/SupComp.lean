/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Interp

import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Limit.SupConv

/-!
# Deterministic facts on metric compositions

* `iSup_eq_of_forall_le_iff`: two real suprema with the same upper bounds agree;
* `isLUB_leftComp`, `continuous_leftComp`: for `f` of linear growth and a sheet with the parabolic
  shape, `f ◇ S` is a genuine supremum and continuous;
* `interpValue_eq_midSup_start`, `interpValue_eq_midSup_end`: by metric composition, the
  interpolations (23) of Dauvergne–Zhang (arXiv:2412.13032) at times `s < t` are the same functional
  `sup_{x,z} H(x) + S(x, z) + V(z)` of `H = R ◇ L_{0,s}`, `V = M_{t,1}(·, y)` and the middle slab
  `S = M_{s,t}`, respectively `S = L_{s,t}` (end of the proof of Proposition 3.9).
-/

public section

open Set Filter
open scoped Topology

namespace KPZIdentification.DZ.Coupling

open KPZDirectedLandscape KPZIdentification.Transport

/-- Two real families with the same upper bounds have the same real supremum. -/
theorem iSup_eq_of_forall_le_iff {ι κ : Type*} [Nonempty ι] [Nonempty κ] {f : ι → ℝ} {g : κ → ℝ}
    (h : ∀ c, (∀ i, f i ≤ c) ↔ ∀ j, g j ≤ c) : ⨆ i, f i = ⨆ j, g j := by
  by_cases hf : BddAbove (range f)
  · have hf' : ∀ i, f i ≤ ⨆ i, f i := fun i => le_ciSup hf i
    have hg' := (h _).mp hf'
    have hg : BddAbove (range g) := ⟨_, by rintro _ ⟨j, rfl⟩; exact hg' j⟩
    exact le_antisymm (ciSup_le ((h _).mpr fun j => le_ciSup hg j)) (ciSup_le hg')
  · have hg : ¬BddAbove (range g) := by
      rintro ⟨c, hc⟩
      exact hf ⟨c, by rintro _ ⟨i, rfl⟩; exact (h c).mpr (fun j => hc ⟨j, rfl⟩) i⟩
    rw [Real.iSup_of_not_bddAbove hf, Real.iSup_of_not_bddAbove hg]

/-- Far starts are beaten by the start `0`, locally uniformly in the endpoint. -/
private theorem far_le {f : C(ℝ, ℝ)} {S : C(ℝ × ℝ, ℝ)} {α Λ C d b : ℝ} (hα : 0 ≤ α)
    (hC : 0 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1) (hf : ∀ x, f x ≤ α * |x| + Λ)
    (hS : ∀ x z, |S (x, z) + (x - z) ^ 2 / d| ≤ C * (1 + |x| + |z|)) (hb : 0 ≤ b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |z| ≤ b → ∀ x, M < |x| → f x + S (x, z) ≤ f 0 + S (0, z) := by
  set P := α + C
  set Q := |Λ| + 2 * C * (1 + b) + b ^ 2 + |f 0| + b ^ 2 / d
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  refine ⟨2 * P + 2 * Q + 1, by positivity, fun z hz x hx => ?_⟩
  have h1 := (abs_le.mp (hS x z)).2
  have h2 := (abs_le.mp (hS 0 z)).1
  have h3 := hf x
  have h4 : (x - z) ^ 2 ≤ (x - z) ^ 2 / d := le_div_self (sq_nonneg _) hd hd1
  have hz2 : z ^ 2 ≤ b ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg z) hz 2
  have h5 : (0 - z) ^ 2 / d ≤ b ^ 2 / d := by
    rw [zero_sub, neg_sq]; exact div_le_div_of_nonneg_right hz2 hd.le
  have h6 : |x| ^ 2 / 2 - b ^ 2 ≤ (x - z) ^ 2 := by
    rw [sq_abs]; nlinarith [sq_nonneg (x - 2 * z)]
  have hCz : C * |z| ≤ C * b := mul_le_mul_of_nonneg_left hz hC
  have hx1 : 1 ≤ |x| := by linarith
  have h7 : P * |x| + Q ≤ |x| ^ 2 / 2 := by nlinarith
  rw [abs_zero, add_zero] at h2
  have e1 : P * |x| = α * |x| + C * |x| := by ring
  have e2 : Q = |Λ| + 2 * C * (1 + b) + b ^ 2 + |f 0| + b ^ 2 / d := rfl
  have := le_abs_self Λ
  have := neg_abs_le (f 0)
  nlinarith

/-- `f ◇ S` is a genuine supremum. -/
theorem isLUB_leftComp {f : C(ℝ, ℝ)} {S : C(ℝ × ℝ, ℝ)} {α Λ C d : ℝ} (hα : 0 ≤ α)
    (hC : 0 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1) (hf : ∀ x, f x ≤ α * |x| + Λ)
    (hS : ∀ x z, |S (x, z) + (x - z) ^ 2 / d| ≤ C * (1 + |x| + |z|)) (z : ℝ) :
    IsLUB (range fun x => f x + S (x, z)) (leftComp f S z) := by
  obtain ⟨M, hM, hfar⟩ := far_le hα hC hd hd1 hf hS (abs_nonneg z)
  have hc : Continuous fun x => f x + S (x, z) := by fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).bddAbove_image hc.continuousOn
  refine isLUB_ciSup ⟨max B (f 0 + S (0, z)), ?_⟩
  rintro _ ⟨x, rfl⟩
  rcases le_or_gt |x| M with h | h
  · exact (hB ⟨x, abs_le.mp h, rfl⟩).trans (le_max_left _ _)
  · exact (hfar z le_rfl x h).trans (le_max_right _ _)

/-- `f ◇ S` is continuous. -/
theorem continuous_leftComp {f : C(ℝ, ℝ)} {S : C(ℝ × ℝ, ℝ)} {α Λ C d : ℝ} (hα : 0 ≤ α)
    (hC : 0 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1) (hf : ∀ x, f x ≤ α * |x| + Λ)
    (hS : ∀ x z, |S (x, z) + (x - z) ^ 2 / d| ≤ C * (1 + |x| + |z|)) :
    Continuous (leftComp f S) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  obtain ⟨M, hM, hfar⟩ := far_le hα hC hd hd1 hf hS (by positivity : 0 ≤ |y| + 1)
  have hcont : Continuous fun y' =>
      sSup (StationaryHorizon.convIntegrand f S y' '' Icc (-M) M) :=
    isCompact_Icc.continuous_sSup (f := fun y' x => StationaryHorizon.convIntegrand f S y' x)
      (StationaryHorizon.continuous_convIntegrand f S)
  have hnhds : Metric.ball y 1 ∈ 𝓝 y := Metric.ball_mem_nhds y one_pos
  refine hcont.continuousAt.congr (Filter.eventually_of_mem hnhds fun y' hy' => ?_)
  have hy'b : |y'| ≤ |y| + 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at hy'
    have := abs_sub_abs_le_abs_sub y' y
    linarith
  refine (StationaryHorizon.supConv_eq_sSup_Icc hM fun x hx => ?_).symm
  refine (hfar y' hy'b x hx).trans (le_csSup
    ((isCompact_Icc.image_of_continuousOn (by
      unfold StationaryHorizon.convIntegrand; fun_prop)).bddAbove) ⟨0, ⟨by linarith, hM⟩, rfl⟩)

/-- The functional `sup_{x,z} H(x) + S(x, z) + V(z)` of the middle slab `S`. -/
@[expose] noncomputable def midSup (H V : ℝ → ℝ) (S : C(ℝ × ℝ, ℝ)) : ℝ :=
  ⨆ p : ℝ × ℝ, H p.1 + S p + V p.2

/-- `M_s = H ◇ M_{s,t} ◇ M_{t,1}` with `H = R ◇ L_{0,s}`. -/
theorem interpValue_eq_midSup_start {R : C(ℝ, ℝ)} {L M : Field} {s t y : ℝ} (hs : 0 < s)
    (hst : s < t) (ht : t < 1)
    (hR : ∀ x, IsLUB (range fun x' => R x' + fieldSlab 0 s hs L (x', x)) (compFromZero R L hs x))
    (hM : ∀ x, IsLUB (range fun z => fieldAt M s t hst x z + fieldAt M t 1 ht z y)
      (fieldAt M s 1 (hst.trans ht) x y)) :
    interpValue R L M s y =
      midSup (compFromZero R L hs) (fun z => fieldAt M t 1 ht z y) (fieldSlab s t hst M) := by
  rw [interpValue, dite_eq_left hs, dite_eq_left (hst.trans ht), midSup]
  refine iSup_eq_of_forall_le_iff fun c => ⟨fun h => ?_, fun h => ?_⟩
  · rintro ⟨x, z⟩
    have h1 : compFromZero R L hs x ≤ c - fieldAt M s t hst x z - fieldAt M t 1 ht z y := by
      refine (isLUB_le_iff (hR x)).mpr ?_
      rintro _ ⟨x', rfl⟩
      have h2 := (hM x).1 ⟨z, rfl⟩
      have h3 := h (x', x)
      simp only [fieldSlab_apply] at h2 h3 ⊢
      linarith
    simp only [fieldSlab_apply]
    linarith
  · rintro ⟨x', x⟩
    have h1 : fieldAt M s 1 (hst.trans ht) x y ≤ c - compFromZero R L hs x := by
      refine (isLUB_le_iff (hM x)).mpr ?_
      rintro _ ⟨z, rfl⟩
      have h3 := h (x, z)
      simp only [fieldSlab_apply] at h3 ⊢
      linarith
    have h2 := (hR x).1 ⟨x', rfl⟩
    simp only [fieldSlab_apply] at h2 ⊢
    linarith

/-- `M_t = H ◇ L_{s,t} ◇ M_{t,1}` with `H = R ◇ L_{0,s}`. -/
theorem interpValue_eq_midSup_end {R : C(ℝ, ℝ)} {L M : Field} {s t y : ℝ} (hs : 0 < s)
    (hst : s < t) (ht : t < 1)
    (hR : ∀ x, IsLUB (range fun x' => R x' + fieldSlab 0 s hs L (x', x)) (compFromZero R L hs x))
    (hL : ∀ x' z, IsLUB (range fun x => fieldAt L 0 s hs x' x + fieldAt L s t hst x z)
      (fieldAt L 0 t (hs.trans hst) x' z)) :
    interpValue R L M t y =
      midSup (compFromZero R L hs) (fun z => fieldAt M t 1 ht z y) (fieldSlab s t hst L) := by
  rw [interpValue, dite_eq_left (hs.trans hst), dite_eq_left ht, midSup]
  refine iSup_eq_of_forall_le_iff fun c => ⟨fun h => ?_, fun h => ?_⟩
  · rintro ⟨x, z⟩
    have h1 : compFromZero R L hs x ≤ c - fieldAt L s t hst x z - fieldAt M t 1 ht z y := by
      refine (isLUB_le_iff (hR x)).mpr ?_
      rintro _ ⟨x', rfl⟩
      have h2 := (hL x' z).1 ⟨x, rfl⟩
      have h3 := h (x', z)
      simp only [fieldSlab_apply] at h2 h3 ⊢
      linarith
    simp only [fieldSlab_apply]
    linarith
  · rintro ⟨x', z⟩
    have h1 : fieldAt L 0 t (hs.trans hst) x' z ≤ c - R x' - fieldAt M t 1 ht z y := by
      refine (isLUB_le_iff (hL x' z)).mpr ?_
      rintro _ ⟨x, rfl⟩
      have h2 := (hR x).1 ⟨x', rfl⟩
      have h3 := h (x, z)
      simp only [fieldSlab_apply] at h2 h3 ⊢
      linarith
    simp only
    linarith

end KPZIdentification.DZ.Coupling

end
