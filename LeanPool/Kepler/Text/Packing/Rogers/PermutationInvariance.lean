/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: ProjectionAngles, CircumcenterProjection, PermutationInvariance
module

public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import LeanPool.Kepler.Text.Packing.PackDefs.DuunhorOapvion
public import LeanPool.Kepler.Text.Packing.Rogers.VoronoiAffDim
public import LeanPool.Kepler.Text.Packing.Voronoi.OmegaList
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Set.Image

/-!
# Rogers Simplices: Projection Angles and Nearest-Neighbor Gap (`Rogers.hl`, Part 1)
-/

@[expose] public section

/-! ### Section: `ProjectionAngles` -/
section
namespace Kepler.Text

open Kepler.Geom Set

private theorem pi2_lt_iff_cos_neg {a : ℝ} (h0 : 0 ≤ a) (hp : a ≤ Real.pi) :
    Real.pi / 2 < a ↔ Real.cos a < 0 := by
  constructor
  · intro h
    simpa [Real.cos_pi_div_two] using
      Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hp h
  · intro h; by_contra hc
    have h2 := Real.strictAntiOn_cos.antitoneOn ⟨h0, hp⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith : a ≤ Real.pi / 2)
    rw [Real.cos_pi_div_two] at h2; linarith

private theorem dot_self_ne_zero {n : V3} (hn : n ≠ 0) : n ⬝ᵥ n ≠ 0 := fun h0 =>
  hn (norm_eq_zero.mp (sq_eq_zero_iff.mp ((norm_sq_eq_dot n).trans h0)))

private theorem vec_pi2_iff_inner_neg (x y : V3) :
    Real.pi / 2 < InnerProductGeometry.angle x y ↔ inner ℝ x y < 0 := by
  rw [pi2_lt_iff_cos_neg (InnerProductGeometry.angle_nonneg x y) (InnerProductGeometry.angle_le_pi x
    y),
    InnerProductGeometry.cos_angle]
  by_cases hnorm : ‖x‖ * ‖y‖ = 0
  · rw [hnorm, div_zero]
    rcases mul_eq_zero.mp hnorm with hx | hy
    · simp [norm_eq_zero.mp hx]
    · simp [norm_eq_zero.mp hy]
  · have hpos : 0 < ‖x‖ * ‖y‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hnorm)
    exact div_neg_iff.trans (by simp [hpos, not_lt_of_gt hpos])

private theorem arcV_eq_angle (u v w : V3) : arcV u v w = EuclideanGeometry.angle v u w := by
  rw [arcV, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle,
    inner_eq_dot, ← dist_eq_norm, ← dist_eq_norm]
  simp only [WithLp.ofLp_sub]

theorem DIHV_GT_PI2 (v w x y : V3) :
    Real.pi / 2 < dihV v w x y ↔ Real.cos (dihV v w x y) < 0 :=
  pi2_lt_iff_cos_neg (Real.arccos_nonneg _) (Real.arccos_le_pi _)

private theorem ncol_of_azim_pos {p z w : V3} (h : 0 < azim 0 p z w) :
    ¬ Collinear3 0 p z ∧ ¬ Collinear3 0 p w :=
  ⟨fun hc => by simp [azim, hc] at h, fun hc => by simp [azim, hc] at h⟩

private theorem azim_exp_comp {p a b c : V3} (hp : p ≠ 0)
    (ha : ¬ Collinear3 0 p a) (hb : ¬ Collinear3 0 p b) (hc : ¬ Collinear3 0 p c) :
    Complex.exp (((azim 0 p a b + azim 0 p b c : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((azim 0 p a c : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (p - 0) (sub_ne_zero.mpr hp)
  have hax : (p - 0 : V3) = dist p 0 • f3 := dist_eq_norm p 0 ▸ halign
  obtain ⟨ψ₁, r₁, s₁, hr₁, hs₁, hz₁, hzz₁⟩ := azim_frame_spec ha hb hon hax hp
  obtain ⟨ψ₂, r₂, s₂, hr₂, hs₂, hz₂, hzz₂⟩ := azim_frame_spec hb hc hon hax hp
  obtain ⟨ψ₃, r₃, s₃, hr₃, hs₃, hz₃, hzz₃⟩ := azim_frame_spec ha hc hon hax hp
  have hA := exp_pos_mul_eq hr₁ hr₃ (hz₁.symm.trans hz₃)
  have hB := exp_pos_mul_eq hs₁ hr₂ (hzz₁.symm.trans hz₂)
  have hC := exp_pos_mul_eq hs₂ hs₃ (hzz₂.symm.trans hzz₃)
  rw [exp_add_I] at hB; rw [exp_add_I, exp_add_I] at hC
  refine mul_left_cancel₀ (Complex.exp_ne_zero (((ψ₃ : ℝ) : ℂ) * Complex.I)) ?_
  rw [exp_add_I, ← mul_assoc, ← hA, hB, hC, hA]

private theorem theta_comp {p e₀ a c : V3} (hp : p ≠ 0)
    (he : ¬ Collinear3 0 p e₀) (ha : ¬ Collinear3 0 p a) (hc : ¬ Collinear3 0 p c) :
    azim 0 p a c = azim 0 p e₀ c - azim 0 p e₀ a ∨
      azim 0 p a c = azim 0 p e₀ c - azim 0 p e₀ a + 2 * Real.pi := by
  have hcomp := azim_exp_comp hp he ha hc
  have h3 : Complex.exp (((azim 0 p a c : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((azim 0 p e₀ c - azim 0 p e₀ a : ℝ) : ℂ)) * Complex.I) := by
    refine mul_left_cancel₀ (Complex.exp_ne_zero (((azim 0 p e₀ a : ℝ) : ℂ) * Complex.I)) ?_
    rw [← exp_add_I, ← exp_add_I, hcomp]; congr 2; push_cast; ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h3
  have hkR : azim 0 p a c = azim 0 p e₀ c - azim 0 p e₀ a + (k : ℝ) * (2 * Real.pi) := by
    have h2 : ((azim 0 p a c : ℝ) : ℂ) * Complex.I =
        (((azim 0 p e₀ c - azim 0 p e₀ a + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I := by
      rw [hk]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have := azim_nonneg 0 p a c; have := azim_lt_two_pi 0 p a c
  have := azim_nonneg 0 p e₀ c; have := azim_lt_two_pi 0 p e₀ c
  have := azim_nonneg 0 p e₀ a; have := azim_lt_two_pi 0 p e₀ a
  rcases Int.lt_trichotomy k 0 with hk0 | rfl | hkpos
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    nlinarith
  · left; simpa using hkR
  · rcases eq_or_lt_of_le (by omega : (1 : ℤ) ≤ k) with rfl | hk2
    · right; simpa using hkR
    · have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : (2 : ℤ) ≤ k)
      nlinarith

theorem ANGLE_SUM_lemma (V : Set V3) (p : V3) (hfin : V.Finite)
    (hcard : 2 ≤ Nat.card V)
    (hazim : ∀ v w, v ∈ V → w ∈ V → v ≠ w → 0 < azim 0 p v w) :
    ∃ f : V3 → V3, (∀ x, x ∈ V → f x ∈ V ∧ x ≠ f x) ∧
      setSum V (fun x => azim 0 p x (f x)) = 2 * Real.pi := by
  classical
  set S := hfin.toFinset
  have : Fintype ↥V := hfin.fintype
  have h2le : 2 ≤ S.card := by
    have hcardF : Nat.card ↥V = S.card := by rw [Nat.card_eq_fintype_card]; exact
      hfin.card_toFinset.symm
    omega
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := Finset.one_lt_card.mp h2le
  have hmem : ∀ x ∈ S, x ∈ V := fun _ hx => hfin.mem_toFinset.mp hx
  have hmem' : ∀ x ∈ V, x ∈ S := fun _ hx => hfin.mem_toFinset.mpr hx
  have hncol : ∀ z ∈ S, ¬ Collinear3 0 p z := fun z hz => by
    obtain ⟨w, hwS, hwz⟩ : ∃ w ∈ S, w ≠ z :=
      if haz : a₀ = z then ⟨b₀, hb₀, fun h => hab₀ (haz.trans h.symm)⟩ else ⟨a₀, ha₀, haz⟩
    exact (ncol_of_azim_pos (hazim z w (hmem z hz) (hmem w hwS) hwz.symm)).1
  have he₀ := hncol a₀ ha₀
  have hp : p ≠ 0 := fun h0 => he₀ (by
    change Collinear ℝ ({(0 : V3), p, a₀} : Set V3)
    rw [h0, show ({(0 : V3), 0, a₀} : Set V3) = {0, a₀} by ext q; simp]
    exact collinear_pair ℝ 0 a₀)
  set theta : V3 → ℝ := fun z => azim 0 p a₀ z
  have hinj : ∀ x ∈ S, ∀ y ∈ S, theta x = theta y → x = y := fun x hx y hy hθ => by_contra fun hne
    => by
    have := hazim x y (hmem x hx) (hmem y hy) hne; have := azim_lt_two_pi 0 p x y
    rcases theta_comp hp he₀ (hncol x hx) (hncol y hy) with h | h <;> linarith
  have himgne : (S.image theta).Nonempty := ⟨theta a₀, Finset.mem_image_of_mem _ ha₀⟩
  obtain ⟨xM, hxMS, hxMθ⟩ := Finset.mem_image.mp ((S.image theta).max'_mem himgne)
  obtain ⟨yM, hyMS, hyMθ⟩ := Finset.mem_image.mp ((S.image theta).min'_mem himgne)
  set tMax := (S.image theta).max' himgne
  set tMin := (S.image theta).min' himgne
  have hxMax : ∀ w ∈ S, theta w ≤ tMax := fun _ hw => Finset.le_max' _ _ (Finset.mem_image_of_mem _
    hw)
  have hyMin : ∀ w ∈ S, tMin ≤ theta w := fun _ hw => Finset.min'_le _ _ (Finset.mem_image_of_mem _
    hw)
  have hstrict : tMin < tMax := by
    have hθne : theta a₀ ≠ theta b₀ := fun h => hab₀ (hinj _ ha₀ _ hb₀ h)
    rcases lt_or_gt_of_ne hθne with h | h <;> linarith [hyMin a₀ ha₀, hxMax b₀ hb₀, hyMin b₀ hb₀,
      hxMax a₀ ha₀]
  set f : V3 → V3 := fun x =>
    if theta x = tMax then yM else
      Classical.epsilon (fun w => w ∈ S ∧ theta x < theta w ∧
        ∀ w₁ ∈ S, theta x < theta w₁ → theta w ≤ theta w₁)
  have hfmax : f xM = yM := by simp [f, hxMθ]
  have hfA : ∀ x ∈ S, theta x ≠ tMax →
      f x ∈ S ∧ theta x < theta (f x) ∧ ∀ w₁ ∈ S, theta x < theta w₁ → theta (f x) ≤ theta w₁ := by
    intro x hx hne
    simp only [f, hne, ↓reduceIte]
    have hUne : ((S.filter (theta x < theta ·)).image theta).Nonempty :=
      ⟨theta xM, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hxMS,
        hxMθ.symm ▸ lt_of_le_of_ne (hxMax x hx) hne⟩)⟩
    obtain ⟨u, huU, huθ⟩ := Finset.mem_image.mp (((S.filter (theta x < theta ·)).image
      theta).min'_mem hUne)
    obtain ⟨huS, hxu⟩ := Finset.mem_filter.mp huU
    exact Classical.epsilon_spec (p := fun w => w ∈ S ∧ theta x < theta w ∧
      ∀ w₁ ∈ S, theta x < theta w₁ → theta w ≤ theta w₁) ⟨u, huS, hxu, fun w₁ hw₁ hlt =>
      huθ ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw₁, hlt⟩))⟩
  have hfmem : ∀ x ∈ S, f x ∈ S := fun x hx =>
    if h : theta x = tMax then by simp [f, h, hyMS] else (hfA x hx h).1
  have hfne : ∀ x ∈ S, x ≠ f x := fun x hx hcon => by
    by_cases hxm : x = xM
    · subst hxm; rw [hfmax] at hcon; exact hstrict.ne (by rw [← hyMθ, ← hcon, hxMθ])
    · have hlt := (hfA x hx fun hh => hxm (hinj _ hx _ hxMS (hh.trans hxMθ.symm))).2.1
      rw [← hcon] at hlt; exact lt_irrefl _ hlt
  refine ⟨f, fun x hx => ⟨hmem _ (hfmem x (hmem' x hx)), hfne x (hmem' x hx)⟩, ?_⟩
  simp only [setSum, hfin, ↓reduceDIte]
  rw [← Finset.sum_erase_add S (fun x => azim 0 p x (f x)) hxMS, hfmax]
  have hxne : ∀ x ∈ S.erase xM, theta x ≠ tMax := fun x hx hh =>
    (Finset.mem_erase.mp hx).1 (hinj _ (Finset.mem_erase.mp hx).2 _ hxMS (hh.trans hxMθ.symm))
  have hxAB : ∀ x ∈ S.erase xM, theta x < theta (f x) := fun x hx =>
    (hfA x (Finset.mem_erase.mp hx).2 (hxne x hx)).2.1
  have hinner : ∀ x ∈ S.erase xM, azim 0 p x (f x) = theta (f x) - theta x := fun x hx => by
    have hxS := (Finset.mem_erase.mp hx).2
    rcases theta_comp hp he₀ (hncol x hxS) (hncol (f x) (hfmem x hxS)) with h | h
    · exact h
    · linarith [azim_lt_two_pi 0 p x (f x), hxAB x hx]
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib]
  have hbij : (S.erase xM).sum (fun x => theta (f x)) = (S.erase yM).sum theta := by
    refine Finset.sum_bij (fun x _ => f x)
      (fun x hx => Finset.mem_erase.mpr ⟨fun heq => by
        have hxS := (Finset.mem_erase.mp hx).2
        have hlt := hxAB x hx; rw [heq, hyMθ] at hlt; linarith [hyMin x hxS],
        hfmem x (Finset.mem_erase.mp hx).2⟩)
      (fun x₁ h₁ x₂ h₂ heq => by_contra fun hne => by
        have hx₁ := (Finset.mem_erase.mp h₁).2; have hx₂ := (Finset.mem_erase.mp h₂).2
        rcases lt_trichotomy (theta x₁) (theta x₂) with h | h | h
        · have := (hfA x₁ hx₁ (hxne x₁ h₁)).2.2 x₂ hx₂ h; rw [heq] at this; linarith [hxAB x₂ h₂]
        · exact hne (hinj _ hx₁ _ hx₂ h)
        · have := (hfA x₂ hx₂ (hxne x₂ h₂)).2.2 x₁ hx₁ h; rw [← heq] at this; linarith [hxAB x₁ h₁])
      (fun y hy => by
        obtain ⟨hyNe, hyS⟩ := Finset.mem_erase.mp hy
        have hyθ : theta y ≠ tMin := fun hh => hyNe (hinj _ hyS _ hyMS (hh.trans hyMθ.symm))
        have hTne : ((S.filter (theta · < theta y)).image theta).Nonempty :=
          ⟨theta yM, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hyMS,
            hyMθ.symm ▸ lt_of_le_of_ne (hyMin y hyS) hyθ.symm⟩)⟩
        obtain ⟨x, hxT, hxθu⟩ := Finset.mem_image.mp (((S.filter (theta · < theta y)).image
          theta).max'_mem hTne)
        obtain ⟨hxS, hxy⟩ := Finset.mem_filter.mp hxT
        have hxMne : x ≠ xM := fun heq => by rw [heq, hxMθ] at hxy; linarith [hxMax y hyS]
        have hxtMax : theta x ≠ tMax := fun hh => hxMne (hinj _ hxS _ hxMS (hh.trans hxMθ.symm))
        have hle := (hfA x hxS hxtMax).2.2 y hyS hxy
        have heqθ : theta (f x) = theta y := le_antisymm hle (le_of_not_gt fun hlt => by
          have hmemF : f x ∈ S.filter (theta · < theta y) := Finset.mem_filter.mpr ⟨hfmem x hxS,
            hlt⟩
          have hmax := Finset.le_max' ((S.filter (theta · < theta y)).image theta) (theta (f x))
            (Finset.mem_image_of_mem _ hmemF)
          rw [← hxθu] at hmax; linarith [(hfA x hxS hxtMax).2.1])
        exact ⟨x, Finset.mem_erase.mpr ⟨hxMne, hxS⟩, hinj _ (hfmem x hxS) _ hyS heqθ⟩)
      (fun _ _ => rfl)
  have hwrap : azim 0 p xM yM = theta yM - theta xM + 2 * Real.pi := by
    rcases theta_comp hp he₀ (hncol xM hxMS) (hncol yM hyMS) with h | h
    · exfalso; have := azim_nonneg 0 p xM yM; change azim 0 p xM yM = theta yM - theta xM at h
      rw [hyMθ, hxMθ] at h; linarith
    · exact h
  have hA := Finset.sum_erase_add S theta hxMS
  have hB := Finset.sum_erase_add S theta hyMS
  rw [hbij, hwrap]; linarith

theorem ANGLE_SUM_BOUND (V : Set V3) (p : V3) (a : ℝ) (ha : 0 ≤ a)
    (hfin : V.Finite) (hcard : 2 ≤ Nat.card V)
    (hazim : ∀ v w, v ∈ V → w ∈ V → v ≠ w → a < azim 0 p v w) :
    a * (Nat.card V) < 2 * Real.pi := by
  obtain ⟨f, hf, hsum⟩ := ANGLE_SUM_lemma V p hfin hcard fun v w hv hw hne =>
    lt_of_le_of_lt ha (hazim v w hv hw hne)
  have : Fintype ↥V := hfin.fintype
  have hcardF : Nat.card V = hfin.toFinset.card := by rw [Nat.card_eq_fintype_card,
    hfin.card_toFinset]
  simp only [setSum, hfin, ↓reduceDIte] at hsum
  rw [← hsum, hcardF]
  calc a * (hfin.toFinset.card : ℝ) = ∑ _w ∈ hfin.toFinset, a := by simp [mul_comm]
    _ < ∑ w ∈ hfin.toFinset, azim 0 p w (f w) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun w hw => by
        have hwV : w ∈ V := hfin.mem_toFinset.mp hw
        exact hazim w (f w) hwV (hf w hwV).1 (hf w hwV).2

theorem DIHV_LE_AZIM (v w x y : V3) (h1 : ¬ Collinear3 v w x)
    (h2 : ¬ Collinear3 v w y) : dihV v w x y ≤ azim v w x y := by
  by_cases hge : Real.pi ≤ azim v w x y
  · rw [azim_dihv_compl h1 h2 hge]
    linarith [Real.arccos_le_pi (dihV v w x y), Real.pi_pos,
      show dihV v w x y ≤ Real.pi from Real.arccos_le_pi _]
  · exact (azim_dihv_same h1 h2 (lt_of_not_ge hge)).symm.le

theorem IN_PLANE_NOT_COLLINEAR (v n : V3) (hv : v ≠ 0) (hn : n ≠ 0)
    (horth : n ⬝ᵥ v = 0) : ¬ Collinear3 0 n v := fun hcol => by
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := 0) (w := n) (w1 := v) hn).mp hcol
  have hv' : v = c • n := by simpa using hc
  have h1 : c * (n ⬝ᵥ n) = 0 := by
    rw [← horth, hv', ← inner_eq_dot n (c • n), real_inner_smul_right, ← inner_eq_dot]
  have hc0 : c = 0 := (mul_eq_zero.mp h1).resolve_right (dot_self_ne_zero hn)
  exact hv (by simpa [hc0] using hv')

theorem ANGLE_EQ_DIHV (v w n : V3) (hv : v ≠ 0) (hw : w ≠ 0) (hn : n ≠ 0)
    (h1 : n ⬝ᵥ v = 0) (h2 : n ⬝ᵥ w = 0) :
    EuclideanGeometry.angle v 0 w = dihV 0 n v w := by
  have hnn : (0 : ℝ) < n ⬝ᵥ n := by rw [← norm_sq_eq_dot n]; positivity
  have hvap : ((n ⬝ᵥ n : ℝ) • v - (v ⬝ᵥ n) • n : V3) = (n ⬝ᵥ n) • v := by
    rw [dotProduct_comm v.ofLp n.ofLp, h1, zero_smul, sub_zero]
  have hvbp : ((n ⬝ᵥ n : ℝ) • w - (w ⬝ᵥ n) • n : V3) = (n ⬝ᵥ n) • w := by
    rw [dotProduct_comm w.ofLp n.ofLp, h2, zero_smul, sub_zero]
  rw [dihV]; simp only [sub_zero]
  rw [hvap, hvbp, arcV_eq_angle, EuclideanGeometry.angle, EuclideanGeometry.angle]
  simp only [vsub_eq_sub, sub_zero, InnerProductGeometry.angle,
    real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hnn]
  congr 1; field_simp [hnn.ne', (norm_pos_iff.mpr hv).ne', (norm_pos_iff.mpr hw).ne']

theorem PYTHAGORAS_PROJECTION (x y n : V3) (h : x ⬝ᵥ n = 0) :
    dist x y ^ 2 = dist x (projection y n) ^ 2 + dist (projection y n) y ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [projection]
  set c := (y ⬝ᵥ n) / (n ⬝ᵥ n)
  have hcn : c * inner ℝ n n = inner ℝ y n := by
    rw [inner_eq_dot, inner_eq_dot]; exact div_mul_cancel₀ _ (dot_self_ne_zero hn)
  have hinn : inner ℝ x n = 0 := inner_eq_dot x n ▸ h
  have hinn' : inner ℝ n x = 0 := real_inner_comm x n ▸ hinn
  have hny : inner ℝ n y = inner ℝ y n := real_inner_comm y n
  change dist x y ^ 2 = dist x (y - c • n) ^ 2 + dist (y - c • n) y ^ 2
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    show x - (y - c • n) = (x - y) + c • n by abel, show (y - c • n) - y = -(c • n) by abel]
  simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, neg_neg,
    real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    hinn, hinn', hny]
  linear_combination (-2 * c) * hcn

theorem OBTUSE_ANGLE_PROJECTION (a w n : V3)
    (h : Real.pi / 2 < EuclideanGeometry.angle a 0 w) (ha : a ⬝ᵥ n = 0) :
    Real.pi / 2 < EuclideanGeometry.angle a 0 (projection w n) := by
  change Real.pi / 2 < InnerProductGeometry.angle (a - 0) (w - 0) at h
  change Real.pi / 2 < InnerProductGeometry.angle (a - 0) (projection w n - 0)
  rw [vec_pi2_iff_inner_neg] at h ⊢
  simp only [sub_zero, projection, inner_sub_right, real_inner_smul_right] at h ⊢
  rw [inner_eq_dot a n, ha, mul_zero, sub_zero]; exact h

private theorem cos_arcV_eq (u x y : V3) (hxu : x ≠ u) (hyu : y ≠ u) :
    Real.cos (arcV u x y) = ((x - u) ⬝ᵥ (y - u)) / (dist x u * dist y u) := by
  have hpos : 0 < dist x u * dist y u := mul_pos (dist_pos.mpr hxu) (dist_pos.mpr hyu)
  have hcs : |((x - u : V3) : Fin 3 → ℝ) ⬝ᵥ (y - u)| ≤ dist x u * dist y u := by
    simpa [Real.norm_eq_abs, inner_eq_dot, dist_eq_norm] using norm_inner_le_norm (𝕜 := ℝ) (x - u)
      (y - u)
  rw [arcV, Real.cos_arccos ((le_div_iff₀ hpos).mpr (by linarith [(abs_le.mp hcs).1]))
    ((div_le_iff₀ hpos).mpr (by linarith [(abs_le.mp hcs).2]))]

private theorem sq_lt_two {r : ℝ} (hr0 : 0 ≤ r) (hrlt : r < Real.sqrt 2) : r ^ 2 < 2 := by
  have h := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hrlt
  rwa [Real.sq_sqrt (by norm_num)] at h

private theorem exists_normal3 {a b c : V3}
    (h0 : (0 : V3) ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3)) :
    ∃ n : V3, n ≠ 0 ∧ a ⬝ᵥ n = 0 ∧ b ⬝ᵥ n = 0 ∧ c ⬝ᵥ n = 0 := by
  classical
  set K : Submodule ℝ V3 := Submodule.span ℝ ({b - a, c - a} : Set V3)
  have hmemBA : b - a ∈ K := Submodule.subset_span (by simp)
  have hmemCA : c - a ∈ K := Submodule.subset_span (by simp)
  have hKle : Module.finrank ℝ K ≤ 2 := by
    have h := finrank_span_le_card (R := ℝ) (M := V3) ({b - a, c - a} : Set V3)
    exact h.trans (by simpa using Finset.card_le_two (a := b - a) (b := c - a))
  have hvsle : vectorSpan ℝ ({a, b, c} : Set V3) ≤ K := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    dsimp only; rw [vsub_eq_sub]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · simp
    · rw [show p - q = -(q - p) by abel]; exact K.neg_mem hmemBA
    · rw [show p - q = -(q - p) by abel]; exact K.neg_mem hmemCA
    · exact hmemBA
    · simp
    · rw [show p - q = (p - a) - (q - a) by abel]; exact K.sub_mem hmemBA hmemCA
    · exact hmemCA
    · rw [show p - q = (p - a) - (q - a) by abel]; exact K.sub_mem hmemCA hmemBA
    · simp
  have hna : (-a : V3) ∈ K := by
    have h := hvsle (direction_affineSpan ℝ ({a, b, c} : Set V3) ▸
      AffineSubspace.vsub_mem_direction h0 (mem_affineSpan ℝ (Set.mem_insert a ({b, c} : Set V3))))
    simpa using h
  have hpos : 0 < Module.finrank ℝ Kᗮ := by
    have := K.finrank_add_finrank_orthogonal
    have : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
    omega
  obtain ⟨n, hnK, hn0⟩ : ∃ n ∈ Kᗮ, n ≠ 0 := by
    by_contra hcon; push Not at hcon
    have hbot : Kᗮ = ⊥ := by ext x; simp only [Submodule.mem_bot]; exact ⟨hcon x, fun h => h ▸
      Kᗮ.zero_mem⟩
    rw [hbot, finrank_bot] at hpos; omega
  have horth : ∀ z ∈ K, inner ℝ n z = 0 := by rw [Submodule.mem_orthogonal'] at hnK; exact hnK
  have hinna : inner ℝ n a = 0 := by have := horth _ hna; rw [inner_neg_right] at this; linarith
  refine ⟨n, hn0, ?_, ?_, ?_⟩
  · rw [← inner_eq_dot, real_inner_comm]; exact hinna
  · have := horth _ hmemBA; rw [inner_sub_right] at this; rw [← inner_eq_dot, real_inner_comm];
    linarith
  · have := horth _ hmemCA; rw [inner_sub_right] at this; rw [← inner_eq_dot, real_inner_comm];
    linarith

theorem XYOFCGX_3_0 (V S : Set V3) (hV : Packing V) (hSV : S ⊆ V)
    (hind : ¬ affineDependent S) (hc : circumcenter S = 0)
    (hr : radV S < Real.sqrt 2) (hcard : Nat.card S = 3) :
    ∀ u v, u ∈ S → v ∈ V \ S → dist v 0 > dist u 0 := by
  intro u v hu hv
  have hfinite : Finite ↥S := (finite_vectorSpan_iff_finite ℝ (not_not.mp hind)).mp inferInstance
  have hfin : S.Finite := Set.toFinite S
  have hrad : ∀ z ∈ S, dist z 0 = radV S := fun z hz => by
    have h := OAPVION2 S hind z hz; rw [hc, dist_comm] at h; exact h.symm
  by_contra hcomp; push Not at hcomp
  have hdv : dist v 0 ≤ radV S := hcomp.trans (hrad u hu).le
  have : Fintype ↥S := hfin.fintype
  have h3 : hfin.toFinset.card = 3 := by rwa [hfin.card_toFinset, ← Nat.card_eq_fintype_card]
  obtain ⟨a, b, c, _, _, _, hfinEq⟩ := Finset.card_eq_three.mp h3
  have hSab : S = {a, b, c} := by rw [← hfin.coe_toFinset, hfinEq]; simp
  have hSne : S ≠ ∅ := fun h0 => by rw [h0] at hu; exact hu
  have h0aff : (0 : V3) ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) := by
    rw [← hc, ← hSab]; exact OAPVION1 S hSne hind
  obtain ⟨n, hn0, han, hbn, hcn⟩ := exists_normal3 h0aff
  have dotS : ∀ z ∈ S, z ⬝ᵥ n = 0 := fun z hz => by
    rw [hSab] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  set w := projection v n with hwdef
  have hwn : w ⬝ᵥ n = 0 := by
    have hnn : inner ℝ n n ≠ 0 := inner_eq_dot n n ▸ dot_self_ne_zero hn0
    rw [hwdef, projection, ← inner_eq_dot, inner_sub_left, real_inner_smul_left, ← inner_eq_dot,
      ← inner_eq_dot, div_mul_cancel₀ _ hnn, sub_self]
  have hwne : w ≠ 0 := fun h0 => by
    have h2le : (2 : ℝ) ≤ dist u v := hV.dist_ge_two (hSV hu) hv.1 (fun hh => hv.2 (hh ▸ hu))
    have hpy := PYTHAGORAS_PROJECTION u v n (dotS u hu)
    rw [← hwdef, h0, hrad u hu, dist_comm 0 v] at hpy
    have hb1 := sq_lt_two (hrad u hu ▸ dist_nonneg) hr
    have hb2 := sq_lt_two dist_nonneg (lt_of_le_of_lt hdv hr)
    nlinarith [dist_nonneg (x := u) (y := v)]
  have hz0 : ∀ z ∈ S, z ≠ 0 := fun z hz hzz =>
    CIRCUMCENTER_NOT_EQ S hind (by omega) z hz (hzz ▸ hc)
  have hL := XYOFCGX_lemma0 V S 0 v hV hSV hind hc.symm hr hv (by rwa [dist_comm]) (by omega)
  have hobtuse : ∀ z ∈ S, Real.pi / 2 < EuclideanGeometry.angle z 0 w := fun z hz => by
    have hang : Real.pi / 2 < EuclideanGeometry.angle v 0 z := arcV_eq_angle 0 v z ▸ hL.1 z hz
    rw [EuclideanGeometry.angle_comm] at hang
    exact OBTUSE_ANGLE_PROJECTION z v n hang (dotS z hz)
  have hwnS : w ∉ S := fun hws => by
    have h0w := hobtuse w hws
    rw [EuclideanGeometry.angle, vsub_eq_sub, sub_zero, InnerProductGeometry.angle_self hwne] at h0w
    linarith [Real.pi_pos]
  have hcardW : Nat.card ↥(insert w S) = 4 := by
    rw [Nat.card_eq_fintype_card, card_insert S hwnS, ← Nat.card_eq_fintype_card, hcard]
  have hazim : ∀ x y : V3, x ∈ insert w S → y ∈ insert w S → x ≠ y → Real.pi / 2 < azim 0 n x y :=
    by
    intro x y hx hy hxy
    have hx0 : x ≠ 0 := hx.elim (· ▸ hwne) (hz0 x)
    have hy0 : y ≠ 0 := hy.elim (· ▸ hwne) (hz0 y)
    have hxn : n ⬝ᵥ x = 0 := dotProduct_comm x.ofLp n.ofLp ▸ hx.elim (· ▸ hwn) (dotS x)
    have hyn : n ⬝ᵥ y = 0 := dotProduct_comm y.ofLp n.ofLp ▸ hy.elim (· ▸ hwn) (dotS y)
    have hang : Real.pi / 2 < EuclideanGeometry.angle x 0 y := by
      rcases hx with rfl | hxS
      · rw [EuclideanGeometry.angle_comm]; exact hobtuse y (hy.resolve_left hxy.symm)
      · rcases hy with rfl | hyS
        · exact hobtuse x hxS
        · exact arcV_eq_angle 0 x y ▸ hL.2 x hxS y hyS hxy
    rw [ANGLE_EQ_DIHV x y n hx0 hy0 hn0 hxn hyn] at hang
    exact lt_of_lt_of_le hang (DIHV_LE_AZIM 0 n x y
      (IN_PLANE_NOT_COLLINEAR x n hx0 hn0 hxn) (IN_PLANE_NOT_COLLINEAR y n hy0 hn0 hyn))
  have hbound := ANGLE_SUM_BOUND (insert w S) n (Real.pi / 2) (by positivity) (hfin.insert w)
    (by rw [hcardW]; norm_num) hazim
  rw [hcardW] at hbound; linarith [Real.pi_pos]

private theorem cos_dihV_lt_zero {x y v : V3} (hv : v ≠ 0) (hvv : 0 < v ⬝ᵥ v)
    (hxy : x ⬝ᵥ y < 0) (hβ : x ⬝ᵥ v < 0) (hγ : y ⬝ᵥ v < 0)
    (hncx : ¬ Collinear3 0 v x) (hncy : ¬ Collinear3 0 v y) :
    Real.cos (dihV 0 v x y) < 0 := by
  have proj_ne : ∀ {z : V3}, ¬ Collinear3 0 v z → ((v ⬝ᵥ v : ℝ) • z - (z ⬝ᵥ v) • v : V3) ≠ 0 :=
    fun {z} hnc h0 => hnc ((collinear3_iff_smul (v := 0) (w := v) (w1 := z) hv).mpr
      ⟨(z ⬝ᵥ v) / (v ⬝ᵥ v), by
        have h2 : (v ⬝ᵥ v : ℝ) • z = (z ⬝ᵥ v) • v := eq_of_sub_eq_zero h0
        have h3 : z = ((z ⬝ᵥ v) / (v ⬝ᵥ v)) • v :=
          calc z = (v ⬝ᵥ v : ℝ)⁻¹ • ((v ⬝ᵥ v : ℝ) • z) := (inv_smul_smul₀ hvv.ne' z).symm
            _ = (v ⬝ᵥ v : ℝ)⁻¹ • ((z ⬝ᵥ v) • v) := by rw [h2]
            _ = ((z ⬝ᵥ v) / (v ⬝ᵥ v)) • v := by rw [smul_smul, inv_mul_eq_div]
        rw [sub_zero, sub_zero]
        exact h3⟩)
  have hvapne := proj_ne hncx
  have hvbpne := proj_ne hncy
  rw [dihV]; simp only [sub_zero]
  rw [cos_arcV_eq 0 _ _ hvapne hvbpne]; simp only [sub_zero]
  have hden : 0 < dist ((v ⬝ᵥ v) • x - (x ⬝ᵥ v) • v) 0 * dist ((v ⬝ᵥ v) • y - (y ⬝ᵥ v) • v) 0 :=
    mul_pos (dist_pos.mpr hvapne) (dist_pos.mpr hvbpne)
  have hnum : ((v ⬝ᵥ v : ℝ) • x - (x ⬝ᵥ v) • v) ⬝ᵥ ((v ⬝ᵥ v) • y - (y ⬝ᵥ v) • v) < 0 := by
    have heq : ∀ x' y' v' : Fin 3 → ℝ,
        ((v' ⬝ᵥ v') • x' - (x' ⬝ᵥ v') • v') ⬝ᵥ ((v' ⬝ᵥ v') • y' - (y' ⬝ᵥ v') • v') =
        (v' ⬝ᵥ v') * ((v' ⬝ᵥ v') * (x' ⬝ᵥ y') - (x' ⬝ᵥ v') * (y' ⬝ᵥ v')) := fun x' y' v' => by
      simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        dotProduct_comm v' y']
      ring
    change ((v.ofLp ⬝ᵥ v.ofLp) • x.ofLp - (x.ofLp ⬝ᵥ v.ofLp) • v.ofLp) ⬝ᵥ
        ((v.ofLp ⬝ᵥ v.ofLp) • y.ofLp - (y.ofLp ⬝ᵥ v.ofLp) • v.ofLp) < 0
    rw [heq]
    nlinarith [mul_pos (neg_pos.mpr hβ) (neg_pos.mpr hγ), mul_neg_of_pos_of_neg hvv hxy]
  exact (div_lt_iff₀ hden).mpr (by simpa using hnum)

theorem XYOFCGX_4_0 (V S : Set V3) (hV : Packing V) (hSV : S ⊆ V)
    (hind : ¬ affineDependent S) (hc : circumcenter S = 0)
    (hr : radV S < Real.sqrt 2) (hcard : Nat.card S = 4) :
    ∀ u v, u ∈ S → v ∈ V \ S → dist v 0 > dist u 0 := by
  intro u v hu hv
  have hfinite : Finite ↥S := (finite_vectorSpan_iff_finite ℝ (not_not.mp hind)).mp inferInstance
  have hfin : S.Finite := Set.toFinite S
  have hrad : ∀ z ∈ S, dist z 0 = radV S := fun z hz => by
    have h := OAPVION2 S hind z hz; rw [hc, dist_comm] at h; exact h.symm
  by_contra hcomp; push Not at hcomp
  have hdv : dist v 0 ≤ radV S := hcomp.trans (hrad u hu).le
  have hv0 : v ≠ 0 := fun h0 => by
    have h2le : (2 : ℝ) ≤ dist u v := hV.dist_ge_two (hSV hu) hv.1 (fun hh => hv.2 (hh ▸ hu))
    rw [h0, hrad u hu] at h2le
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hz0 : ∀ z ∈ S, z ≠ 0 := fun z hz hzz =>
    CIRCUMCENTER_NOT_EQ S hind (by omega) z hz (hzz ▸ hc)
  obtain ⟨hLi, hLii⟩ := XYOFCGX_lemma0 V S 0 v hV hSV hind hc.symm hr hv (by rwa [dist_comm]) (by
    omega)
  have dot_neg_of_arc : ∀ {a b : V3}, a ≠ 0 → b ≠ 0 → Real.pi / 2 < arcV 0 a b → a ⬝ᵥ b < 0 :=
    fun {a b} ha hb hobs => by
      have hcos := (ARCV_GT_PI2 0 a b).mp hobs
      rw [cos_arcV_eq 0 a b ha hb] at hcos
      simpa using (div_lt_iff₀ (mul_pos (dist_pos.mpr ha) (dist_pos.mpr hb))).mp hcos
  have hdoti : ∀ z ∈ S, v ⬝ᵥ z < 0 := fun z hz => dot_neg_of_arc hv0 (hz0 z hz) (hLi z hz)
  have hdotii : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x ⬝ᵥ y < 0 :=
    fun x hx y hy hxy => dot_neg_of_arc (hz0 x hx) (hz0 y hy) (hLii x hx y hy hxy)
  have hvv : (0 : ℝ) < v ⬝ᵥ v := by rw [← norm_sq_eq_dot v]; positivity
  have hncol : ∀ x ∈ S, ¬ Collinear3 0 v x := fun x hx hcol => by
    obtain ⟨t, htx⟩ := (collinear3_iff_smul (v := 0) (w := v) (w1 := x) hv0).mp hcol
    have htx' : x = t • v := by simpa using htx
    have hxiv : t * (v ⬝ᵥ v) < 0 := by
      have := hdoti x hx; rwa [htx', ← inner_eq_dot, real_inner_smul_right, inner_eq_dot] at this
    have htneg : t < 0 := by nlinarith
    obtain ⟨w, hwS, hwx⟩ : ∃ z ∈ S, z ≠ x := by
      by_contra hcon; push Not at hcon
      have hSx : S = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx, hcon⟩
      rw [hSx] at hcard; simp at hcard
    have h3 : t * (v ⬝ᵥ w) < 0 := by
      have := hdotii x hx w hwS hwx.symm
      rwa [htx', ← inner_eq_dot, real_inner_smul_left, inner_eq_dot] at this
    nlinarith [hdoti w hwS]
  have hazim : ∀ x y : V3, x ∈ S → y ∈ S → x ≠ y → Real.pi / 2 < azim 0 v x y := fun x y hx hy hxy
    =>
    lt_of_lt_of_le ((DIHV_GT_PI2 0 v x y).mpr (cos_dihV_lt_zero hv0 hvv (hdotii x hx y hy hxy)
      (dotProduct_comm x.ofLp v.ofLp ▸ hdoti x hx) (dotProduct_comm y.ofLp v.ofLp ▸ hdoti y hy)
      (hncol x hx) (hncol y hy))) (DIHV_LE_AZIM 0 v x y (hncol x hx) (hncol y hy))
  have hbound := ANGLE_SUM_BOUND S v (Real.pi / 2) (by positivity) hfin (by rw [hcard]; norm_num)
    hazim
  rw [hcard] at hbound; linarith [Real.pi_pos]

private theorem not_affdep_translate (s : Set V3) (a : V3) (h2 : ¬ affineDependent s) :
    ¬ affineDependent ((fun x : V3 => a + x) '' s) := by
  let hidx : ↥s ≃ ↥((fun x : V3 => a + x) '' s) :=
    { toFun := fun x => ⟨a + x, ⟨x, x.property, rfl⟩⟩
      invFun := fun y => ⟨(y : V3) - a, by obtain ⟨z, hz,
                                             heq⟩ := y.property; simpa [← heq] using hz⟩
      left_inv := fun _ => Subtype.ext (by simp)
      right_inv := fun _ => Subtype.ext (by simp) }
  rw [affineDependent, not_not] at h2 ⊢
  exact (affineIndependent_equiv hidx).mp ((AffineEquiv.constVAdd ℝ V3 a).affineIndependent_iff.mpr
    h2)

theorem XYOFCGX (V S : Set V3) (p : V3) (hV : Packing V) (hSV : S ⊆ V)
    (hind : ¬ affineDependent S) (hp : p = circumcenter S)
    (hr : radV S < Real.sqrt 2) :
    ∀ u v, u ∈ S → v ∈ V \ S → dist v p > dist u p := by
  intro u v hu hv
  have hfinite : Finite ↥S := (finite_vectorSpan_iff_finite ℝ (not_not.mp hind)).mp inferInstance
  have hfin : S.Finite := Set.toFinite S
  have : Fintype ↥S := hfin.fintype
  have hcardle : Nat.card S ≤ 4 := by
    have h2 := (not_not.mp hind).card_le_finrank_succ (k := ℝ) (V := V3) (P := V3)
    have h3 : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range fun x : ↥S => (x : V3))) ≤ 3 :=
      (Submodule.finrank_le _).trans finrank_euclideanSpace_fin.le
    rw [Nat.card_eq_fintype_card]; omega
  have hcardpos : 0 < Nat.card S := Nat.card_pos_iff.mpr ⟨⟨u, hu⟩, hfin⟩
  by_cases h1 : Nat.card S = 1
  · exact XYOFCGX_1 V S p hV hSV hind hp hr (by omega) u hu v hv
  by_cases h2 : Nat.card S = 2
  · exact XYOFCGX_2 V S p hV hSV hind hp hr h2 u hu v hv
  have hSne : S ≠ ∅ := fun h0 => by rw [h0] at hu; exact hu
  set K : Set V3 := (fun x : V3 => -p + x) '' S
  set W : Set V3 := (fun x : V3 => -p + x) '' V
  have hwV : Packing W := fun _ ⟨w', hw', hwe⟩ _ ⟨z', hz', hze⟩ hlt => by
    subst hwe; subst hze
    exact congrArg (-p + ·) (hV w' hw' z' hz' (by rwa [← dist_add_left]))
  have hcK : circumcenter K = 0 := by
    rw [CIRCUMCENTER_TRANSLATION S (-p) hSne hind, hp, neg_add_cancel]
  have hrK : radV K < Real.sqrt 2 := (RADV_TRANSLATION S (-p) hind).symm ▸ hr
  have hcardK : Nat.card K = Nat.card S := Nat.card_image_of_injective (fun _ _ => add_left_cancel)
    S
  have hvW : -p + v ∈ W \ K := ⟨⟨v, hv.1, rfl⟩, fun ⟨z, hzS, hzeq⟩ => hv.2 (add_left_cancel hzeq ▸
    hzS)⟩
  have hzp : ∀ z : V3, dist (-p + z) 0 = dist z p := fun z => by
    rw [show (0 : V3) = -p + p from (neg_add_cancel p).symm, dist_add_left]
  by_cases h3 : Nat.card S = 3
  · have key := XYOFCGX_3_0 W K hwV (Set.image_mono hSV) (not_affdep_translate S (-p) hind) hcK hrK
      (hcardK.trans h3) (-p + u) (-p + v) ⟨u, hu, rfl⟩ hvW
    rwa [hzp, hzp] at key
  · have key := XYOFCGX_4_0 W K hwV (Set.image_mono hSV) (not_affdep_translate S (-p) hind) hcK hrK
      (by omega) (-p + u) (-p + v) ⟨u, hu, rfl⟩ hvW
    rwa [hzp, hzp] at key

end Kepler.Text
end

/-! ### Section: `CircumcenterProjection` -/
section
/-!
# Rogers Simplices: Circumcenter Projections and `XNHPWAB` (`Rogers.hl`, Part 2)

Port of Flyspeck `packing/Rogers.hl` (`BARV_AFFINE_INDEPENDENT` through
`AFFINE_HULL_VORONOI_LIST_SUBSET_INTERS_BIS`).
-/

namespace Kepler.Text

open Kepler.Geom Set

private theorem p7_truncate_initial {ul : List V3} {i : ℕ} (hlen : i + 1 ≤ ul.length) :
    initialSublist (truncateSimplex i ul) ul :=
  (Classical.epsilon_spec (p := fun vl : List V3 => vl.length = i + 1 ∧ initialSublist vl ul)
    ⟨ul.take (i + 1), by rw [List.length_take]; omega,
      ⟨ul.drop (i + 1), (List.take_append_drop (i + 1) ul).symm⟩⟩).2

theorem BARV_AFFINE_INDEPENDENT (V : Set V3) (ul : List V3) (k : ℕ)
    (hV : Packing V) (hb : barV V k ul) : ¬ affineDependent ((ul.toFinset : Set V3)) := by
  have hlen : ul.length = k + 1 := hb.1
  have hle : Nat.card (ul.toFinset : Set V3) ≤ ul.length := by
    rw [Nat.card_eq_card_toFinset]; simpa using List.toFinset_card_le ul
  have hdim := MHFTTZN1 V ul k hV hb
  exact p6_affdep_of_dim _ ul.toFinset.finite_toSet (by omega)

theorem BARV_IMP_LENGTH_EQ_CARD (V : Set V3) (ul : List V3) (k : ℕ)
    (hV : Packing V) (hb : barV V k ul) :
    ul.length = k + 1 ∧ Nat.card ((ul.toFinset : Set V3)) = k + 1 := by
  refine ⟨hb.1, ?_⟩
  have hlen : ul.length = k + 1 := hb.1
  have hfin := ul.toFinset.finite_toSet
  have := hfin.fintype
  have hne : (ul.toFinset : Set V3) ≠ ∅ :=
    Set.ne_empty_iff_nonempty.mpr ⟨hdV ul, HD_IN_SET_OF_LIST ul (by omega)⟩
  have hpos : 0 < Nat.card ((ul.toFinset : Set V3)) :=
    Nat.card_pos_iff.mpr ⟨⟨hdV ul, HD_IN_SET_OF_LIST ul (by omega)⟩, hfin⟩
  have hle : Nat.card (ul.toFinset : Set V3) ≤ ul.length := by
    rw [Nat.card_eq_card_toFinset]; simpa using List.toFinset_card_le ul
  have h4 := (affineIndependent_iff_finrank_vectorSpan_eq ℝ (Subtype.val : ↥((ul.toFinset : Set V3))
    → V3)
    (show Fintype.card ↥((ul.toFinset : Set V3)) = Nat.card ((ul.toFinset : Set V3)) - 1 + 1 by
      rw [← Nat.card_eq_fintype_card]; omega)).mp
    (not_not.mp (BARV_AFFINE_INDEPENDENT V ul k hV hb))
  rw [Subtype.range_val] at h4
  have haffdim := affDim_ne_empty hne
  have hdimk := MHFTTZN1 V ul k hV hb
  omega

theorem AFFINE_HULL_PROJECTION_EXISTS (S : Set V3) (p : V3) (hne : S ≠ ∅) :
    ∃ x n : V3, p = x + n ∧ x ∈ (affineSpan ℝ S : Set V3) ∧
      ∀ v ∈ S, ∀ w ∈ S, (v - w) ⬝ᵥ n = 0 := by
  obtain ⟨z, hz⟩ := Set.ne_empty_iff_nonempty.mp hne
  have hzK : z ∈ (affineSpan ℝ S : Set V3) := mem_affineSpan ℝ hz
  obtain ⟨d, hdD, n, hnD, hdec⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := (affineSpan ℝ S).direction) (p - z)
  refine ⟨z + d, n, by rw [add_assoc, ← hdec]; abel,
    add_comm z d ▸ AffineSubspace.vadd_mem_of_mem_direction hdD hzK, fun v hv w hw => ?_⟩
  rw [← inner_eq_dot, real_inner_comm]
  exact (Submodule.mem_orthogonal' _ _).mp hnD _
    (AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hv) (mem_affineSpan ℝ hw))

theorem AFFINE_HULL_PROJECTION_DIST_EQ (S : Set V3) (p v w x n : V3)
    (hv : v ∈ S) (hw : w ∈ S) (hdist : dist p v = dist p w) (hpxn : p = x + n)
    (hn : ∀ u ∈ S, ∀ z ∈ S, (u - z) ⬝ᵥ n = 0) : dist x v = dist x w := by
  have hinn : inner ℝ (p - v) n = inner ℝ (p - w) n := by
    have h0 : inner ℝ (v - w) n = 0 := by rw [inner_eq_dot]; exact hn v hv w hw
    have : inner ℝ ((p - v) - (p - w)) n = -inner ℝ (v - w) n := by
      rw [show (p - v) - (p - w) = -(v - w) by abel, inner_neg_left]
    rw [inner_sub_left] at this; linarith
  have s2 : ‖x - v‖ ^ 2 = ‖x - w‖ ^ 2 := by
    rw [show x - v = (p - v) - n by rw [hpxn]; abel,
      show x - w = (p - w) - n by rw [hpxn]; abel,
      norm_sub_sq_real (p - v) n, norm_sub_sq_real (p - w) n, hinn,
      ← dist_eq_norm, ← dist_eq_norm, hdist]
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (x - v), norm_nonneg (x - w)]

theorem ORTHOGONAL_TO_AFFINE_HULL_EQ (S : Set V3) (n : V3) :
    (∀ v ∈ S, ∀ w ∈ S, (v - w) ⬝ᵥ n = 0) ↔
      ∀ v ∈ (affineSpan ℝ S : Set V3), ∀ w ∈ (affineSpan ℝ S : Set V3),
        (v - w) ⬝ᵥ n = 0 := by
  refine ⟨fun h v hv w hw => ?_, fun h v hv w hw => h v (mem_affineSpan ℝ hv) w (mem_affineSpan ℝ
    hw)⟩
  set U := (Submodule.span ℝ ({n} : Set V3)).orthogonal
  have hsp : vectorSpan ℝ S ≤ U := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    dsimp only; rw [vsub_eq_sub]
    change a - b ∈ (Submodule.span ℝ ({n} : Set V3)).orthogonal
    rw [Submodule.mem_orthogonal']
    rintro _ hy
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [inner_smul_right, real_inner_comm, inner_eq_dot, dotProduct_comm, h a ha b hb, mul_zero]
  have h2 : (v - w : V3) ∈ vectorSpan ℝ S := by
    rw [← direction_affineSpan]; exact AffineSubspace.vsub_mem_direction hv hw
  rw [← inner_eq_dot]
  exact (Submodule.mem_orthogonal' _ _).mp (hsp h2) n (Submodule.subset_span rfl)

theorem AFFINE_HULL_PROJECTION_DIST_LE (S : Set V3) (p v x n : V3)
    (hv : v ∈ S) (hpxn : p = x + n) (hx : x ∈ (affineSpan ℝ S : Set V3))
    (hn : ∀ u ∈ S, ∀ z ∈ S, (u - z) ⬝ᵥ n = 0) : dist x v ≤ dist p v := by
  have horth := (ORTHOGONAL_TO_AFFINE_HULL_EQ S n).mp hn x hx v (mem_affineSpan ℝ hv)
  rw [dist_eq_norm, dist_eq_norm, show p - v = (x - v) + n by rw [hpxn]; abel]
  have hsq : ‖x - v‖ ^ 2 ≤ ‖(x - v) + n‖ ^ 2 := by
    rw [norm_add_sq_real, inner_eq_dot, horth]; nlinarith [sq_nonneg ‖n‖]
  nlinarith [norm_nonneg (x - v), norm_nonneg ((x - v) + n)]

private theorem p7_hind_subset (s t : Set V3) (hind : ¬ affineDependent s)
    (hts : t ⊆ s) : ¬ affineDependent t := by
  rw [affineDependent, not_not]
  rcases Set.eq_empty_or_nonempty t with rfl | ⟨w₀, hw₀t⟩
  · have : Subsingleton ↥(∅ : Set V3) := ⟨fun a _ => absurd a.property (Set.notMem_empty _)⟩
    exact affineIndependent_of_subsingleton ℝ _
  · have hlsi := (affineIndependent_iff_linearIndependent_vsub ℝ (Subtype.val : ↥s → V3)
      ⟨w₀, hts hw₀t⟩).mp (not_not.mp hind)
    refine (affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨w₀, hw₀t⟩).mpr ?_
    exact hlsi.comp (f := fun i : {x : ↥t // x ≠ ⟨w₀, hw₀t⟩} =>
      (⟨⟨(i : V3), hts i.val.property⟩, fun h => i.property (Subtype.ext (Subtype.mk.inj h))⟩ :
        {y : ↥s // y ≠ ⟨w₀, hts hw₀t⟩}))
      fun _ _ hab => Subtype.ext (Subtype.ext (by simpa using hab))

theorem AFFINE_HULL_CIRCUMCENTER_PROJECTION (s t : Set V3)
    (hind : ¬ affineDependent s) (hts : t ⊆ s) (hne : t ≠ ∅) :
    ∃ n : V3, circumcenter s = circumcenter t + n ∧
      ∀ v ∈ t, ∀ w ∈ t, (v - w) ⬝ᵥ n = 0 := by
  obtain ⟨x, n, hdec, hx, hn⟩ := AFFINE_HULL_PROJECTION_EXISTS t (circumcenter s) hne
  have horth := (ORTHOGONAL_TO_AFFINE_HULL_EQ t n).mp hn
  have hsq : ∀ w ∈ t, dist x w ^ 2 = radV s ^ 2 - ‖n‖ ^ 2 := fun w hw => by
    rw [OAPVION2 s hind w (hts hw), dist_eq_norm, dist_eq_norm,
      show circumcenter s - w = (x - w) + n by rw [hdec]; abel,
      norm_add_sq_real, inner_eq_dot, horth x hx w (mem_affineSpan ℝ hw)]
    ring
  obtain ⟨w₀, hw₀⟩ := Set.ne_empty_iff_nonempty.mp hne
  have hxct : x = circumcenter t := OAPVION3 t (p7_hind_subset s t hind hts) x hx
    ⟨dist x w₀, fun w hw => by
      have := (hsq w hw).trans (hsq w₀ hw₀).symm
      nlinarith [dist_nonneg (x := x) (y := w), dist_nonneg (x := x) (y := w₀)]⟩
  exact ⟨n, hxct ▸ hdec, hn⟩

theorem AFFINE_HULL_RADV (s t : Set V3) (hind : ¬ affineDependent s)
    (hts : t ⊆ s) (hne : t ≠ ∅) :
    radV s ^ 2 = radV t ^ 2 + dist (circumcenter t) (circumcenter s) ^ 2 ∧
      0 ≤ radV s ∧ 0 ≤ radV t := by
  obtain ⟨n, hdec, hn⟩ := AFFINE_HULL_CIRCUMCENTER_PROJECTION s t hind hts hne
  have hind_t := p7_hind_subset s t hind hts
  have hct : circumcenter t ∈ (affineSpan ℝ t : Set V3) := OAPVION1 t hne hind_t
  obtain ⟨w₀, hw₀⟩ := Set.ne_empty_iff_nonempty.mp hne
  have h1 : radV s = dist (circumcenter s) w₀ := OAPVION2 s hind w₀ (hts hw₀)
  have h2 : radV t = dist (circumcenter t) w₀ := OAPVION2 t hind_t w₀ hw₀
  have h3 : dist (circumcenter s) w₀ ^ 2 = dist (circumcenter t) w₀ ^ 2 + ‖n‖ ^ 2 := by
    have hs_eq : circumcenter s - w₀ = (circumcenter t - w₀) + n := by
      rw [hdec]
      abel
    rw [dist_eq_norm, dist_eq_norm, hs_eq,
      norm_add_sq_real, inner_eq_dot,
      (ORTHOGONAL_TO_AFFINE_HULL_EQ t n).mp hn _ hct w₀ (mem_affineSpan ℝ hw₀)]
    ring
  have h4 : ‖n‖ = dist (circumcenter t) (circumcenter s) := by
    rw [dist_eq_norm, show circumcenter t - circumcenter s = -n by rw [hdec]; abel, norm_neg]
  exact ⟨by rw [h1, h2, h3, h4], h1 ▸ dist_nonneg, h2 ▸ dist_nonneg⟩

theorem RADV_MONO (s t : Set V3) (hind : ¬ affineDependent s) (hts : t ⊆ s)
    (hne : t ≠ ∅) : radV t ≤ radV s := by
  obtain ⟨hsq, hs0, ht0⟩ := AFFINE_HULL_RADV s t hind hts hne
  nlinarith [sq_nonneg (dist (circumcenter t) (circumcenter s))]

theorem HL_PROPERTIES (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hb : barV V k ul) :
    ∀ w ∈ (ul.toFinset : Set V3), dist (circumcenter ((ul.toFinset : Set V3))) w = hl ul :=
  fun w hw => (OAPVION2_concl ((ul.toFinset : Set V3)) (BARV_AFFINE_INDEPENDENT V ul k hV hb) w
    hw).symm

theorem BARV_CIRCUMCENTER_EXISTS (V : Set V3) (ul : List V3) (k : ℕ)
    (hV : Packing V) (hb : barV V k ul) :
    circumcenter ((ul.toFinset : Set V3)) ∈ (affineSpan ℝ ((ul.toFinset : Set V3)) : Set V3) :=
  OAPVION1_concl ((ul.toFinset : Set V3))
    (Set.ne_empty_iff_nonempty.mpr ⟨hdV ul, HD_IN_SET_OF_LIST ul (by rw [hb.1]; omega)⟩)
    (BARV_AFFINE_INDEPENDENT V ul k hV hb)

theorem HL_EQ_DIST0 (V : Set V3) (k : ℕ) (ul : List V3) (hV : Packing V)
    (hb : barV V k ul) : hl ul = dist (circumcenter ((ul.toFinset : Set V3))) (hdV ul) :=
  (HL_PROPERTIES V ul k hV hb (hdV ul) (HD_IN_SET_OF_LIST ul (by rw [hb.1]; omega))).symm

theorem BARV_CIRCUMCENTER_PROJECTION (V : Set V3) (ul : List V3) (k i : ℕ)
    (hV : Packing V) (hb : barV V k ul) (hik : i ≤ k) :
    ∃ n : V3, circumcenter ((ul.toFinset : Set V3))
        = circumcenter (((truncateSimplex i ul).toFinset : Set V3)) + n ∧
      ∀ v ∈ ((truncateSimplex i ul).toFinset : Set V3), ∀ w ∈ ((truncateSimplex i ul).toFinset : Set
        V3),
        (v - w) ⬝ᵥ n = 0 := by
  have hlen : i + 1 ≤ ul.length := by rw [hb.1]; omega
  exact AFFINE_HULL_CIRCUMCENTER_PROJECTION ((ul.toFinset : Set V3)) (((truncateSimplex i
    ul).toFinset : Set V3))
    (BARV_AFFINE_INDEPENDENT V ul k hV hb)
    (SET_OF_LIST_INITIAL_SUBLIST_SUBSET (p7_truncate_initial hlen))
    (Set.ne_empty_iff_nonempty.mpr ⟨hdV (truncateSimplex i ul),
      HD_IN_SET_OF_LIST _ (by rw [LENGTH_TRUNCATE_SIMPLEX i ul hlen]; omega)⟩)

theorem HL_DECREASE (V : Set V3) (ul : List V3) (k i : ℕ) (hV : Packing V)
    (hb : barV V k ul) (hik : i ≤ k) : hl (truncateSimplex i ul) ≤ hl ul := by
  have hlen : i + 1 ≤ ul.length := by rw [hb.1]; omega
  exact RADV_MONO ((ul.toFinset : Set V3)) (((truncateSimplex i ul).toFinset : Set V3))
    (BARV_AFFINE_INDEPENDENT V ul k hV hb)
    (SET_OF_LIST_INITIAL_SUBLIST_SUBSET (p7_truncate_initial hlen))
    (Set.ne_empty_iff_nonempty.mpr ⟨hdV (truncateSimplex i ul),
      HD_IN_SET_OF_LIST _ (by rw [LENGTH_TRUNCATE_SIMPLEX i ul hlen]; omega)⟩)

private theorem p7_closest_point_exists (K : Set V3) (x : V3)
    (hne : K.Nonempty) (hc : IsClosed K) (hcv : Convex ℝ K) :
    closestPoint K x ∈ K ∧ ∀ z ∈ K, dist x (closestPoint K x) ≤ dist x z := by
  obtain ⟨v, hvK, hnorm⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hcv x
  have hstep : ∀ w : {y // y ∈ K}, ‖x - v‖ ≤ ‖x - (w : V3)‖ := fun w =>
    hnorm ▸ ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ w
  exact Classical.epsilon_spec (p := fun y : V3 => y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z)
    ⟨v, hvK, fun z hz => by rw [dist_eq_norm, dist_eq_norm]; exact hstep ⟨z, hz⟩⟩

private theorem p7_closest_point_unique (K : Set V3) (x p : V3)
    (hcv : Convex ℝ K) (hpK : p ∈ K) (hp : ∀ z ∈ K, dist x p ≤ dist x z) :
    closestPoint K x = p := by
  have hbd : BddBelow (Set.range fun w : {z // z ∈ K} => ‖x - (w : V3)‖) :=
    ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩
  have : Nonempty {z // z ∈ K} := ⟨⟨p, hpK⟩⟩
  have hspec : ∀ y : V3, y ∈ K → (∀ z ∈ K, dist x y ≤ dist x z) → y = p := fun y hyK hy => by
    have hch1 := (norm_eq_iInf_iff_real_inner_le_zero hcv hyK).mp
      (le_antisymm (le_ciInf fun w => by simpa [dist_eq_norm] using hy w w.property) (ciInf_le hbd
          ⟨y,
        hyK⟩))
    have hch2 := (norm_eq_iInf_iff_real_inner_le_zero hcv hpK).mp
      (le_antisymm (le_ciInf fun w => by simpa [dist_eq_norm] using hp w w.property) (ciInf_le hbd
          ⟨p,
        hpK⟩))
    have h1 : inner ℝ (x - y) (p - y) ≤ 0 := hch1 p hpK
    have h2 : inner ℝ (x - p) (y - p) ≤ 0 := hch2 y hyK
    have h3 : inner ℝ (p - y) (p - y) = inner ℝ (x - y) (p - y) + inner ℝ (x - p) (y - p) := by
      rw [show (y - p : V3) = -(p - y) by abel, inner_neg_right, ← sub_eq_add_neg,
        ← inner_sub_left, show (x - y) - (x - p) = p - y by abel]
    have h0 : inner ℝ (p - y) (p - y) = 0 := le_antisymm (by linarith) real_inner_self_nonneg
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp h0)).symm
  change (Classical.epsilon fun y : V3 => y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z) = p
  rw [show (fun y : V3 => y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z) = (fun y => y = p) from
    funext fun y => propext ⟨fun h => hspec y h.1 h.2, fun h => h ▸ ⟨hpK, hp⟩⟩]
  exact Classical.epsilon_singleton p

private theorem p7_proj_dist_lt_affine (S : Set V3) (p v x n : V3)
    (hv : v ∈ (affineSpan ℝ S : Set V3)) (hp : ¬ p ∈ (affineSpan ℝ S : Set V3))
    (hpxn : p = x + n) (hx : x ∈ (affineSpan ℝ S : Set V3))
    (hn : ∀ u ∈ S, ∀ z ∈ S, (u - z) ⬝ᵥ n = 0) : dist x v < dist p v := by
  have horth := (ORTHOGONAL_TO_AFFINE_HULL_EQ S n).mp hn x hx v hv
  have hn0 : n ≠ 0 := fun h0 => hp (by rwa [hpxn, h0, add_zero])
  have hsq : ‖x - v‖ ^ 2 < ‖(x - v) + n‖ ^ 2 := by
    rw [norm_add_sq_real, inner_eq_dot, horth]
    nlinarith [norm_pos_iff.mpr hn0]
  rw [dist_eq_norm, dist_eq_norm, show p - v = (x - v) + n by rw [hpxn]; abel]
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem XNHPWAB1 (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hb : barV V k ul) (hl2 : hl ul < Real.sqrt 2) :
    omegaList V ul = circumcenter ((ul.toFinset : Set V3)) := by
  induction k generalizing ul with
  | zero =>
    have h1 : ul = [hdV ul] := LENGTH_1_LEMMA ul hb.1
    have hset : (ul.toFinset : Set V3) = {hdV ul} := by
      rw [h1]; simp [hdV]
    have hw : omegaList V ul = hdV ul := by
      change omegaListN V ul (ul.length - 1) = hdV ul
      rw [hb.1]; rfl
    rw [hw, hset, CIRCUMCENTER_1]
  | succ k ih =>
    have hlenU : ul.length = k + 1 + 1 := hb.1
    have hvb := TRUNCATE_SIMPLEX_BARV V k (k + 1) ul hb (by omega)
    have hihr := ih (truncateSimplex k ul) hvb
      (lt_of_le_of_lt (HL_DECREASE V ul (k + 1) k hV hb (by omega)) hl2)
    have hp0 : circumcenter (((truncateSimplex k ul).toFinset : Set V3)) ∈ (affineSpan ℝ
      ((ul.toFinset : Set V3)) : Set V3) :=
      affineSpan_mono ℝ (SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET ul k (by omega))
        (BARV_CIRCUMCENTER_EXISTS V (truncateSimplex k ul) k hV hvb)
    have hvne := Set.ne_empty_iff_nonempty.mp (BARV_IMP_VORONOI_LIST_NOT_EMPTY V ul (k + 1) hb)
    set A : Set V3 := (affineSpan ℝ (voronoiList V ul) : Set V3)
    obtain ⟨p, hpA, hpclose⟩ : ∃ q ∈ A, ∀ z ∈ A,
        dist (circumcenter (((truncateSimplex k ul).toFinset : Set V3))) q ≤
          dist (circumcenter (((truncateSimplex k ul).toFinset : Set V3))) z :=
      ⟨closestPoint A _, p7_closest_point_exists A _ ⟨hvne.some, mem_affineSpan ℝ hvne.some_mem⟩
        (AffineSubspace.isClosed_of_finiteDimensional _) (AffineSubspace.convex _)⟩
    have hhdmem : hdV ul ∈ (ul.toFinset : Set V3) := HD_IN_SET_OF_LIST ul (by omega)
    have hpspan : p ∈ (affineSpan ℝ ((ul.toFinset : Set V3)) : Set V3) := by
      by_contra hcontra
      obtain ⟨x, n, hpxn, hx, horth⟩ := AFFINE_HULL_PROJECTION_EXISTS ((ul.toFinset : Set V3)) p
        (Set.ne_empty_iff_nonempty.mpr ⟨hdV ul, hhdmem⟩)
      have hlt2 := p7_proj_dist_lt_affine ((ul.toFinset : Set V3)) p
        (circumcenter (((truncateSimplex k ul).toFinset : Set V3))) x n hp0 hcontra hpxn hx horth
      have hxA : x ∈ A := (MHFTTZN2 V ul (k + 1) hV hb x).mpr fun u hu =>
        (AFFINE_HULL_PROJECTION_DIST_EQ ((ul.toFinset : Set V3)) p u (hdV ul) x n hu hhdmem
          ((MHFTTZN2 V ul (k + 1) hV hb p).mp hpA u hu).symm hpxn horth).symm
      rw [dist_comm x, dist_comm p] at hlt2
      exact absurd hlt2 (not_lt.mpr (hpclose x hxA))
    have hc : p = circumcenter ((ul.toFinset : Set V3)) :=
      Set.mem_singleton_iff.mp (MHFTTZN3 V ul (k + 1) hV hb ▸ ⟨hpA, hpspan⟩)
    have hpvl : p ∈ voronoiList V ul := by
      rw [hc]
      refine Set.mem_sInter.mpr ?_
      rintro _ ⟨v, hv, rfl⟩ w hw
      by_cases hwS : w ∈ (ul.toFinset : Set V3)
      · rw [HL_PROPERTIES V ul (k + 1) hV hb v hv, HL_PROPERTIES V ul (k + 1) hV hb w hwS]
      · rw [dist_comm _ v, dist_comm _ w]
        exact le_of_lt (XYOFCGX V ((ul.toFinset : Set V3)) (circumcenter ((ul.toFinset : Set V3)))
          hV
          (BARV_SUBSET V (k + 1) ul hb) (BARV_AFFINE_INDEPENDENT V ul (k + 1) hV hb) rfl hl2
          v w hv ⟨hw, hwS⟩)
    have htrunc : truncateSimplex (k + 1) ul = ul :=
      ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST (k + 1) ul ul).mpr ⟨⟨[], by simp⟩, hb.1⟩).1
    have hfinal : omegaList V ul = p := by
      change omegaListN V ul (ul.length - 1) = p
      rw [show ul.length - 1 = k + 1 by omega, omegaListN, htrunc,
        ← OMEGA_LIST_LEMMA V ul k (by omega), hihr]
      exact p7_closest_point_unique (voronoiList V ul) _ p (CONVEX_VORONOI_LIST V ul) hpvl
        fun z hz => hpclose z (subset_affineSpan ℝ _ hz)
    rw [hfinal, hc]

private theorem p7_sum_dot_left {ι : Type*} (s : Finset ι) (f : ι → V3) (c : V3) :
    ((∑ j ∈ s, f j : V3)) ⬝ᵥ c = ∑ j ∈ s, (f j ⬝ᵥ c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, WithLp.ofLp_add, add_dotProduct, ih]

theorem AFFINE_HULL_PROJECTION_SEPARATES (S : Set V3) (p : V3) (hfin : S.Finite)
    (hp : p ∈ (affineSpan ℝ S : Set V3)) (hnc : ¬ p ∈ convexHull ℝ S) :
    ∃ u ∈ S, ∀ x n : V3, p = x + n → x ∈ (affineSpan ℝ (S \ {u}) : Set V3) →
      (∀ v ∈ S \ {u}, ∀ w ∈ S \ {u}, (v - w) ⬝ᵥ n = 0) →
        (p - x) ⬝ᵥ (u - x) ≤ 0 := by
  have _ := hfin
  rw [← Subtype.range_val (s := S)] at hp
  obtain ⟨s, w, hwsum, hpw⟩ :=
    (mem_affineSpan_iff_eq_affineCombination (k := ℝ) (V := V3) (P := V3)
      (p := (Subtype.val : S → V3))).mp hp
  have hpc : ∑ j ∈ s, w j • (j : V3) = p :=
    (s.affineCombination_eq_linear_combination (Subtype.val : S → V3) w hwsum).symm.trans hpw.symm
  have hall : ∃ j ∈ s, w j < 0 := by
    by_contra hcon; push Not at hcon
    have hcm := s.centerMass_mem_convexHull hcon (by rw [hwsum]; positivity) fun j _ => j.property
    rw [s.centerMass_eq_of_sum_1 _ hwsum, hpc] at hcm
    exact hnc hcm
  obtain ⟨i, his, hwi⟩ := hall
  refine ⟨(i : V3), i.property, fun x n hpxn hxspan horth => ?_⟩
  have hsubn : n = p - x := by rw [hpxn]; abel
  have hsum : ∑ j ∈ s, w j • ((j : V3) - x) = n := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hpc, hwsum, one_smul, hsubn]
  have hdot : n ⬝ᵥ n = ∑ j ∈ s, w j * (((j : V3) - x) ⬝ᵥ n) := by
    rw [← hsum, p7_sum_dot_left]
    exact Finset.sum_congr rfl fun j _ => smul_dotProduct (w j) _ _
  have hsingle : ∑ j ∈ s, w j * (((j : V3) - x) ⬝ᵥ n) = w i * (((i : V3) - x) ⬝ᵥ n) :=
    Finset.sum_eq_single_of_mem i his fun j _ hjne => by
      have hjS : (j : V3) ∈ S \ {(i : V3)} := ⟨j.property, fun h => hjne (Subtype.ext h)⟩
      rw [(ORTHOGONAL_TO_AFFINE_HULL_EQ (S \ {(i : V3)}) n).mp horth (j : V3)
        (mem_affineSpan ℝ hjS) x hxspan, mul_zero]
  rw [hsingle] at hdot
  have hnn : 0 ≤ n ⬝ᵥ n := by rw [← norm_sq_eq_dot n]; exact sq_nonneg _
  rw [← hsubn, dotProduct_comm]
  by_contra hpos; push Not at hpos
  have hpos' : 0 < ((i : V3) - x) ⬝ᵥ n := by simpa using hpos
  linarith [mul_neg_of_neg_of_pos hwi hpos']

theorem XNHPWAB2 (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hb : barV V k ul) (hl2 : hl ul < Real.sqrt 2) :
    omegaList V ul ∈ convexHull ℝ ((ul.toFinset : Set V3)) := by
  by_cases hmem : omegaList V ul ∈ convexHull ℝ ((ul.toFinset : Set V3))
  · exact hmem
  · have hc := XNHPWAB1 V ul k hV hb hl2
    have hind := BARV_AFFINE_INDEPENDENT V ul k hV hb
    have hSV := BARV_SUBSET V k ul hb
    obtain ⟨u, huS, husep⟩ := AFFINE_HULL_PROJECTION_SEPARATES ((ul.toFinset : Set V3))
      (omegaList V ul) ul.toFinset.finite_toSet
      (hc ▸ BARV_CIRCUMCENTER_EXISTS V ul k hV hb) hmem
    by_cases hdel : (ul.toFinset : Set V3) \ {u} = ∅
    · have hSu : (ul.toFinset : Set V3) = {u} := Set.Subset.antisymm
        (fun x hx => by
          by_contra hne
          have hxx : x ∈ (ul.toFinset : Set V3) \ {u} := ⟨hx, hne⟩
          rw [hdel] at hxx; exact hxx)
        (Set.singleton_subset_iff.mpr huS)
      exact absurd (by rw [hc, hSu, CIRCUMCENTER_1, convexHull_singleton]; exact rfl) hmem
    · have hind_t :=
        p7_hind_subset ((ul.toFinset : Set V3)) ((ul.toFinset : Set V3) \ {u}) hind Set.sdiff_subset
      obtain ⟨n0, hdec, hn0⟩ := AFFINE_HULL_CIRCUMCENTER_PROJECTION ((ul.toFinset : Set V3))
        ((ul.toFinset : Set V3) \ {u}) hind Set.sdiff_subset hdel
      obtain ⟨v, hvdel⟩ := Set.ne_empty_iff_nonempty.mp hdel
      set p0 := circumcenter ((ul.toFinset : Set V3) \ {u})
      have hp0mem : p0 ∈ (affineSpan ℝ ((ul.toFinset : Set V3) \ {u}) : Set V3) :=
        OAPVION1 ((ul.toFinset : Set V3) \ {u}) hdel hind_t
      have hpe : omegaList V ul = p0 + n0 := hc.trans hdec
      have hA : dist (omegaList V ul) v ^ 2 = dist p0 v ^ 2 + ‖n0‖ ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm, show omegaList V ul - v = (p0 - v) + n0 by rw [hpe]; abel,
          norm_add_sq_real, inner_eq_dot,
          (ORTHOGONAL_TO_AFFINE_HULL_EQ _ n0).mp hn0 p0 hp0mem v (mem_affineSpan ℝ hvdel)]
        ring
      have hB : dist (omegaList V ul) u ^ 2 = dist p0 u ^ 2 + ‖n0‖ ^ 2 + 2 * ((p0 - u) ⬝ᵥ n0) := by
        rw [dist_eq_norm, dist_eq_norm, show omegaList V ul - u = (p0 - u) + n0 by rw [hpe]; abel,
          norm_add_sq_real, inner_eq_dot]
        ring
      have hpu2 : dist (omegaList V ul) u ^ 2 = dist (omegaList V ul) v ^ 2 :=
        congrArg (· ^ 2) (by rw [hc, ← OAPVION2_concl _ hind u huS, ← OAPVION2_concl _ hind v
          hvdel.1])
      have hcross : 0 ≤ (p0 - u) ⬝ᵥ n0 := by
        have hsep := husep p0 n0 hpe hp0mem hn0
        rw [show omegaList V ul - p0 = n0 by rw [hpe]; abel, ← WithLp.ofLp_sub,
          ← inner_eq_dot, real_inner_comm] at hsep
        rw [← inner_eq_dot, show (p0 - u : V3) = -(u - p0) by abel, inner_neg_left]
        linarith
      have hxy := XYOFCGX V ((ul.toFinset : Set V3) \ {u}) p0 hV (Set.sdiff_subset.trans hSV) hind_t
        rfl
        (lt_of_le_of_lt (RADV_MONO _ _ hind Set.sdiff_subset hdel) hl2)
        v u hvdel ⟨hSV huS, fun h => h.2 rfl⟩
      rw [dist_comm u p0, dist_comm v p0] at hxy
      nlinarith [dist_nonneg (x := p0) (y := u), dist_nonneg (x := p0) (y := v)]

theorem XNHPWAB4 (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hb : barV V k ul) (hl2 : hl ul < Real.sqrt 2) :
    ∀ i j : ℕ, i < j → j ≤ k →
      hl (truncateSimplex i ul) < hl (truncateSimplex j ul) := by
  intro i j hij hjk
  have hblen : ul.length = k + 1 := hb.1
  have hbj := TRUNCATE_SIMPLEX_BARV V j k ul hb hjk
  have hbi := TRUNCATE_SIMPLEX_BARV V i k ul hb (by omega)
  have hsub : ((truncateSimplex i ul).toFinset : Set V3) ⊆ ((truncateSimplex j ul).toFinset : Set
    V3) := by
    rw [← TRUNCATE_TRUNCATE_SIMPLEX ul i j hij.le (by omega)]
    exact SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET (truncateSimplex j ul) i (by rw [hbj.1]; omega)
  have hyne : ((truncateSimplex i ul).toFinset : Set V3) ≠ ∅ :=
    Set.ne_empty_iff_nonempty.mpr ⟨hdV _, HD_IN_SET_OF_LIST _ (by rw [hbi.1]; omega)⟩
  have hinx := BARV_AFFINE_INDEPENDENT V (truncateSimplex j ul) j hV hbj
  have hiny := BARV_AFFINE_INDEPENDENT V (truncateSimplex i ul) i hV hbi
  obtain ⟨v, hvx, hvy⟩ : ∃ v ∈ ((truncateSimplex j ul).toFinset : Set V3),
      v ∉ ((truncateSimplex i ul).toFinset : Set V3) := by
    by_contra hcon; push Not at hcon
    have h1 := MHFTTZN1 V (truncateSimplex j ul) j hV hbj
    have h2 := MHFTTZN1 V (truncateSimplex i ul) i hV hbi
    rw [Set.Subset.antisymm hcon hsub] at h1; omega
  by_cases hd0 : dist (circumcenter (((truncateSimplex i ul).toFinset : Set V3)))
      (circumcenter (((truncateSimplex j ul).toFinset : Set V3))) = 0
  · have hcxy := dist_eq_zero.mp hd0
    have hxy := XYOFCGX V (((truncateSimplex i ul).toFinset : Set V3))
      (circumcenter (((truncateSimplex i ul).toFinset : Set V3))) hV
      (BARV_SUBSET V i _ hbi) hiny rfl
      (lt_of_le_of_lt (HL_DECREASE V ul k i hV hb (by omega)) hl2)
      (hdV (truncateSimplex i ul)) v (HD_IN_SET_OF_LIST _ (by rw [hbi.1]; omega))
      ⟨BARV_SUBSET V j _ hbj hvx, hvy⟩
    change radV ((truncateSimplex i ul).toFinset : Set V3) <
      radV ((truncateSimplex j ul).toFinset : Set V3)
    rw [OAPVION2_concl _ hiny _ (HD_IN_SET_OF_LIST _ (by rw [hbi.1]; omega)),
      OAPVION2_concl _ hinx _ hvx, ← hcxy, dist_comm _ (hdV _), dist_comm _ v]
    exact hxy
  · obtain ⟨hsq, hs0, ht0⟩ := AFFINE_HULL_RADV (((truncateSimplex j ul).toFinset : Set V3))
      (((truncateSimplex i ul).toFinset : Set V3)) hinx hsub hyne
    have hpos : 0 < dist (circumcenter (((truncateSimplex i ul).toFinset : Set V3)))
        (circumcenter (((truncateSimplex j ul).toFinset : Set V3))) :=
      lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    change radV ((truncateSimplex i ul).toFinset : Set V3) <
      radV ((truncateSimplex j ul).toFinset : Set V3)
    nlinarith

theorem OMEGA_LIST_N_IN_CONVEX_HULL (V : Set V3) (ul : List V3) (k i : ℕ)
    (hV : Packing V) (hb : barV V k ul) (hik : i ≤ k)
    (hl2 : hl ul < Real.sqrt 2) :
    omegaListN V ul i ∈ convexHull ℝ ((ul.toFinset : Set V3)) := by
  have hblen : ul.length = k + 1 := hb.1
  rw [← OMEGA_LIST_LEMMA V ul i (by omega)]
  exact convexHull_mono (SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET ul i (by omega))
    (XNHPWAB2 V (truncateSimplex i ul) i hV (TRUNCATE_SIMPLEX_BARV V i k ul hb hik)
      (lt_of_le_of_lt (HL_DECREASE V ul k i hV hb hik) hl2))

theorem WAUFCHE1 (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hb : barV V k ul) : hl ul ≤ dist (omegaList V ul) (hdV ul) := by
  have hdVmem := HD_IN_SET_OF_LIST ul (by rw [hb.1]; omega)
  have hind := BARV_AFFINE_INDEPENDENT V ul k hV hb
  obtain ⟨x, n, hp, hx, hn⟩ := AFFINE_HULL_PROJECTION_EXISTS ((ul.toFinset : Set V3))
    (omegaList V ul) (Set.ne_empty_iff_nonempty.mpr ⟨hdV ul, hdVmem⟩)
  have homem := OMEGA_LIST_IN_VORONOI_LIST V ul k hb
  have hxc : x = circumcenter ((ul.toFinset : Set V3)) :=
    OAPVION3_concl ((ul.toFinset : Set V3)) hind x hx ⟨dist x (hdV ul), fun v hv =>
      AFFINE_HULL_PROJECTION_DIST_EQ ((ul.toFinset : Set V3)) (omegaList V ul) v (hdV ul) x n hv
        hdVmem
        (le_antisymm
          ((homem _ ⟨v, hv, rfl⟩) _ (BARV_SUBSET V k ul hb hdVmem))
          ((homem _ ⟨hdV ul, hdVmem, rfl⟩) _ (BARV_SUBSET V k ul hb hv))) hp hn⟩
  change radV ((ul.toFinset : Set V3)) ≤ dist (omegaList V ul) (hdV ul)
  rw [OAPVION2_concl ((ul.toFinset : Set V3)) hind (hdV ul) hdVmem, ← hxc]
  exact AFFINE_HULL_PROJECTION_DIST_LE ((ul.toFinset : Set V3)) (omegaList V ul) (hdV ul) x n hdVmem
    hp hx hn

theorem WAUFCHE2 (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hb : barV V k ul) (hl2 : hl ul < Real.sqrt 2) :
    hl ul = dist (omegaList V ul) (hdV ul) := by
  rw [HL_EQ_DIST0 V k ul hV hb, XNHPWAB1 V ul k hV hb hl2]

theorem CIRCUMCENTER_IN_VORONOI_SET (V S : Set V3) (hV : Packing V)
    (hSV : S ⊆ V) (hind : ¬ affineDependent S) (hr : radV S < Real.sqrt 2) :
    circumcenter S ∈ voronoiSet V S := by
  refine Set.mem_sInter.mpr ?_
  rintro _ ⟨w, hwS, rfl⟩ w' hw'
  by_cases hmem : w' ∈ S
  · rw [← OAPVION2_concl S hind w hwS, ← OAPVION2_concl S hind w' hmem]
  · rw [dist_comm _ w, dist_comm _ w']
    exact le_of_lt (XYOFCGX V S (circumcenter S) hV hSV hind rfl hr w w' hwS ⟨hw', hmem⟩)

theorem NEIGHBORHOOD_lemma (V S : Set V3) (p : V3) (hV : Packing V)
    (hSV : S ⊆ V)
    (hgap : ∀ u ∈ S, ∀ v ∈ V \ S, dist v p > dist u p) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball p r, ∀ u ∈ S, ∀ v ∈ V \ S,
      dist v x > dist u x := by
  by_cases hSE : S = ∅
  · exact ⟨1, one_pos, fun _ _ _ hu => absurd hu (hSE ▸ Set.notMem_empty _)⟩
  by_cases hVE : V \ S = ∅
  · exact ⟨1, one_pos, fun _ _ _ _ _ hv => absurd hv (hVE ▸ Set.notMem_empty _)⟩
  obtain ⟨u0, hu0⟩ := Set.ne_empty_iff_nonempty.mp hSE
  obtain ⟨v0, hv0⟩ := Set.ne_empty_iff_nonempty.mp hVE
  have hR : ∀ u ∈ S, dist u p < dist v0 p := fun u hu => hgap u hu v0 hv0
  set W : Set V3 := (V \ S) ∩ Metric.ball p (dist v0 p + 2)
  have hSfin : S.Finite := (KIUMVTC p (dist v0 p) V hV).subset fun u hu =>
    ⟨hSV hu, Metric.mem_ball.mpr (hR u hu)⟩
  have hWfin : W.Finite := (KIUMVTC p (dist v0 p + 2) V hV).subset fun _ hz => ⟨hz.1.1, hz.2⟩
  have hPW : (S ×ˢ W).Finite := hSfin.prod hWfin
  have hmem0 : (u0, v0) ∈ S ×ˢ W := ⟨hu0, hv0, Metric.mem_ball.mpr (by linarith)⟩
  set f : V3 × V3 → ℝ := fun z => dist z.2 p - dist z.1 p
  set gaps : Finset ℝ := hPW.toFinset.image f
  have hgne : gaps.Nonempty := ⟨f (u0, v0), Finset.mem_image_of_mem f (hPW.mem_toFinset.mpr hmem0)⟩
  set d : ℝ := gaps.min' hgne
  obtain ⟨w, hwU, hdw⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hgne)
  have hwP := hPW.mem_toFinset.mp hwU
  have hdpos : 0 < d := by linarith [hgap w.1 hwP.1 w.2 hwP.2.1]
  refine ⟨min (d / 2) (1 / 2), lt_min (by linarith) (by norm_num), fun x hx u hu v hv => ?_⟩
  have hxp : dist x p < min (d / 2) (1 / 2) := Metric.mem_ball.mp hx
  have hxd : dist x p < d / 2 := lt_of_lt_of_le hxp (min_le_left _ _)
  have hxh : dist x p < 1 / 2 := lt_of_lt_of_le hxp (min_le_right _ _)
  have h1 := dist_triangle v x p
  have h2 := dist_triangle u p x
  rw [dist_comm p x] at h2
  by_cases hvin : v ∈ W
  · have hd' : d ≤ dist v p - dist u p :=
      Finset.min'_le gaps (f (u, v)) (Finset.mem_image_of_mem f (hPW.mem_toFinset.mpr ⟨hu, hvin⟩))
    linarith
  · have hfar : dist v0 p + 2 ≤ dist v p :=
      le_of_not_gt fun h => hvin ⟨hv, Metric.mem_ball.mpr h⟩
    linarith [hR u hu]

theorem SUBSPACES_INTER_BALL_EQ_IMP_EQ (s t : Set V3) (r : ℝ)
    (hs : ∃ K : Submodule ℝ V3, (K : Set V3) = s)
    (ht : ∃ K : Submodule ℝ V3, (K : Set V3) = t)
    (hr : 0 < r) (heq : s ∩ Metric.ball 0 r = t ∩ Metric.ball 0 r) :
    s = t := by
  obtain ⟨Ks, rfl⟩ := hs
  obtain ⟨Kt, rfl⟩ := ht
  have key : ∀ K₁ K₂ : Submodule ℝ V3,
      (K₁ : Set V3) ∩ Metric.ball 0 r = (K₂ : Set V3) ∩ Metric.ball 0 r →
      (K₁ : Set V3) ⊆ K₂ := fun K₁ K₂ h' v hv => by
    rcases eq_or_ne v 0 with rfl | h0
    · exact K₂.zero_mem
    · set c := r / (‖v‖ + 1)
      have hcpos : 0 < c := div_pos hr (by positivity)
      have hmem : c • v ∈ (K₁ : Set V3) ∩ Metric.ball 0 r := ⟨K₁.smul_mem c hv, by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos,
          div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith⟩
      have h3 : c • v ∈ K₂ := (h' ▸ hmem).1
      simpa [inv_smul_smul₀ hcpos.ne'] using K₂.smul_mem c⁻¹ h3
  exact Set.Subset.antisymm (key Ks Kt heq) (key Kt Ks heq.symm)

theorem AFFINES_INTER_BALL_EQ_IMP_EQ (s t : Set V3) (x : V3) (r : ℝ)
    (hs : ∃ K : AffineSubspace ℝ V3, (K : Set V3) = s)
    (ht : ∃ K : AffineSubspace ℝ V3, (K : Set V3) = t)
    (hr : 0 < r) (heq : s ∩ Metric.ball x r = t ∩ Metric.ball x r)
    (hx : x ∈ s) : s = t := by
  have hxt : x ∈ t := ((Set.ext_iff.mp heq x).mp ⟨hx, Metric.mem_ball_self hr⟩).1
  obtain ⟨Ks, rfl⟩ := hs
  obtain ⟨Kt, rfl⟩ := ht
  have shift : ∀ K : AffineSubspace ℝ V3, x ∈ K →
      ∃ L : Submodule ℝ V3, (L : Set V3) = (· - x) '' (K : Set V3) := fun K hxK =>
    ⟨K.direction, Set.ext fun q =>
      ⟨fun hq => ⟨q + x, AffineSubspace.vadd_mem_of_mem_direction hq hxK, by simp⟩,
       fun ⟨p, hp, hq⟩ => hq ▸ AffineSubspace.vsub_mem_direction hp hxK⟩⟩
  have hsubspace := SUBSPACES_INTER_BALL_EQ_IMP_EQ
    ((· - x) '' (Ks : Set V3)) ((· - x) '' (Kt : Set V3)) r
    (shift Ks hx) (shift Kt hxt) hr (Set.ext fun q => by
      simp only [Set.mem_inter_iff, Set.mem_image, Metric.mem_ball, dist_zero_right]
      constructor <;> rintro ⟨⟨p, hp, rfl⟩, hqb⟩
      · exact ⟨⟨p, ((Set.ext_iff.mp heq p).mp ⟨hp, by simpa [dist_eq_norm] using hqb⟩).1, rfl⟩, hqb⟩
      · exact ⟨⟨p, ((Set.ext_iff.mp heq p).mpr ⟨hp, by simpa [dist_eq_norm] using hqb⟩).1, rfl⟩,
        hqb⟩)
  exact Set.image_injective.mpr (fun _ _ h => sub_left_inj.mp h) hsubspace

theorem VORONOI_LIST_EQ_INTERS_BIS (V : Set V3) (ul : List V3)
    (hsub : (ul.toFinset : Set V3) ⊆ V) (h1 : 1 ≤ ul.length) :
    voronoiList V ul =
      voronoiClosed V (hdV ul) ∩ ⋂₀ {bis (hdV ul) u | u ∈ (ul.toFinset : Set V3)} := by
  have hhd_mem := HD_IN_SET_OF_LIST ul h1
  ext x
  refine ⟨fun hx => ?_, fun ⟨hx1, hxI⟩ => ?_⟩
  · have hA : x ∈ voronoiClosed V (hdV ul) := Set.mem_sInter.mp hx _ ⟨hdV ul, hhd_mem, rfl⟩
    refine ⟨hA, Set.mem_sInter.mpr ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact le_antisymm (hA u (hsub hu)) ((Set.mem_sInter.mp hx _ ⟨u, hu, rfl⟩) (hdV ul) (hsub
      hhd_mem))
  · refine Set.mem_sInter.mpr ?_
    rintro _ ⟨u, hu, rfl⟩ w hw
    have hC : dist x (hdV ul) = dist x u := Set.mem_sInter.mp hxI _ ⟨u, hu, rfl⟩
    exact hC ▸ hx1 w hw

theorem AFFINE_HULL_VORONOI_LIST_SUBSET_INTERS_BIS (V : Set V3) (ul : List V3)
    (hsub : (ul.toFinset : Set V3) ⊆ V) :
    (affineSpan ℝ (voronoiList V ul) : Set V3) ⊆
      ⋂₀ {bis (hdV ul) u | u ∈ (ul.toFinset : Set V3)} := by
  cases ul with
  | nil => intro z _ T hT; exact absurd hT (by simp)
  | cons a t =>
    rw [VORONOI_LIST_EQ_INTERS_BIS V (a :: t) hsub (Nat.succ_pos _)]
    intro z hz
    refine Set.mem_sInter.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨K, hK⟩ := AFFINE_BIS (hdV (a :: t)) u
    exact hK ▸ (affineSpan_le.mpr fun _ hw => hK.symm ▸ Set.mem_sInter.mp hw.2 _ ⟨u, hu, rfl⟩) hz

end Kepler.Text
end

/-! ### Section: `PermutationInvariance` -/
section
/-!
# Rogers Simplices: Bisector Affine Dimension and Permutation Invariance (`Rogers.hl`, Part 3)

Port of Flyspeck `packing/Rogers.hl` (`YIFVQDV_lemma_aff_dim` and `YIFVQDV_1`).
-/

namespace Kepler.Text

open Kepler.Geom Set

/-- HL `YIFVQDV_lemma_aff_dim` (Rogers.hl:8656). -/
theorem YIFVQDV_lemma_aff_dim (V : Set V3) (vl : List V3) (hV : Packing V)
    (hsub : (vl.toFinset : Set V3) ⊆ V) (hind : ¬ affineDependent (vl.toFinset : Set V3))
    (hl2 : hl vl < Real.sqrt 2) :
    affDim (voronoiList V vl) =
      affDim (⋂₀ {bis (hdV vl) v | v ∈ (vl.toFinset : Set V3)}) := by
  classical
  cases vl with
  | nil =>
    have h1 : voronoiList V ([] : List V3) = univ := by ext; simp [voronoiList, voronoiSet]
    have h2 : (⋂₀ {bis (hdV ([] : List V3)) v | v ∈ (([] : List V3).toFinset : Set V3)}) = univ :=
      by
      ext; simp
    rw [h1, h2]
  | cons a t =>
    set vl := a :: t
    have hgap : ∀ u ∈ (vl.toFinset : Set V3), ∀ v ∈ V \ (vl.toFinset : Set V3),
        dist v (circumcenter (vl.toFinset : Set V3)) > dist u (circumcenter (vl.toFinset : Set V3))
          :=
      fun u hu v hv => XYOFCGX V (vl.toFinset : Set V3) (circumcenter (vl.toFinset : Set V3)) hV
        hsub hind rfl hl2 u v hu hv
    obtain ⟨r, hrpos, hrgap⟩ := NEIGHBORHOOD_lemma V (vl.toFinset : Set V3) (circumcenter
      (vl.toFinset : Set V3)) hV hsub hgap
    have hdm : hdV vl ∈ (vl.toFinset : Set V3) := by simp [vl, hdV]
    have hpH : circumcenter (vl.toFinset : Set V3) ∈ (affineSpan ℝ (voronoiList V vl) : Set V3) :=
      subset_affineSpan ℝ _ (CIRCUMCENTER_IN_VORONOI_SET V (vl.toFinset : Set V3) hV hsub hind hl2)
    have heq : (affineSpan ℝ (voronoiList V vl) : Set V3) ∩ Metric.ball (circumcenter (vl.toFinset :
      Set V3)) r =
        (⋂₀ {bis (hdV vl) v | v ∈ (vl.toFinset : Set V3)}) ∩ Metric.ball (circumcenter (vl.toFinset
          : Set V3)) r := by
      ext q
      refine ⟨fun ⟨hqa, hqb⟩ => ⟨AFFINE_HULL_VORONOI_LIST_SUBSET_INTERS_BIS V vl hsub hqa, hqb⟩,
        fun ⟨hqt, hqb⟩ => ⟨subset_affineSpan ℝ _ ?_, hqb⟩⟩
      rw [VORONOI_LIST_EQ_INTERS_BIS V vl hsub (by simp [vl])]
      refine ⟨fun w hw => ?_, hqt⟩
      by_cases hwS : w ∈ (vl.toFinset : Set V3)
      · exact (Set.mem_sInter.mp hqt _ ⟨w, hwS, rfl⟩).le
      · have hg := hrgap q hqb (hdV vl) hdm w ⟨hw, hwS⟩
        rw [dist_comm w q, dist_comm (hdV vl) q] at hg; exact hg.le
    have hspaneq := AFFINES_INTER_BALL_EQ_IMP_EQ _ _ _ r
      ⟨affineSpan ℝ (voronoiList V vl), rfl⟩
      ⟨affineSpan ℝ (⋂₀ {bis (hdV vl) v | v ∈ (vl.toFinset : Set V3)}), AFFINE_HULL_INTERS_BIS (hdV
        vl) (vl.toFinset : Set V3)⟩
      hrpos heq hpH
    rw [← affDim_affineSpan (voronoiList V vl), hspaneq]

private theorem p7_voronoiNondg_congr {V : Set V3} {a b : List V3}
    (hset : (a.toFinset : Set V3) = (b.toFinset : Set V3)) (hlen : a.length = b.length) :
    voronoiNondg V a ↔ voronoiNondg V b := by
  simp only [voronoiNondg, voronoiList, hset, hlen]

private noncomputable def p7_dotR (a : V3) : V3 →ₗ[ℝ] ℝ where
  toFun x := inner ℝ a x
  map_add' := inner_add_right a
  map_smul' r x := real_inner_smul_right a x r

private theorem p7_range_coe {S : Set V3} : Set.range (fun x : ↥S => (x : V3)) = S :=
  Subtype.range_coe

private theorem p7_finrank_ker_dot {a : V3} (ha : a ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (p7_dotR a)) = 2 := by
  have hrange_ne : LinearMap.range (p7_dotR a) ≠ ⊥ := fun hbot => by
    have hx : p7_dotR a a ∈ (⊥ : Submodule ℝ ℝ) := hbot ▸ ⟨a, rfl⟩
    have hpos : (0 : ℝ) < inner ℝ a a := by rw [real_inner_self_eq_norm_sq]; positivity
    have h0 : p7_dotR a a = 0 := (Submodule.mem_bot (R := ℝ)).mp hx
    exact hpos.ne' h0
  have hnk := LinearMap.finrank_range_add_finrank_ker (p7_dotR a)
  rw [finrank_euclideanSpace_fin] at hnk
  have hle : Module.finrank ℝ (LinearMap.range (p7_dotR a)) ≤ 1 :=
    (Submodule.finrank_mono le_top).trans (by simp)
  have hne : Module.finrank ℝ (LinearMap.range (p7_dotR a)) ≠ 0 :=
    fun h => hrange_ne (Submodule.finrank_eq_zero.mp h)
  omega

private theorem p7_bis_mk' (a b : V3) :
    (AffineSubspace.mk' ((2⁻¹ : ℝ) • (a + b)) (LinearMap.ker (p7_dotR (b - a))) : Set V3) = bis a b
      := by
  ext x
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker]
  change inner ℝ (b - a) (x - (2⁻¹ : ℝ) • (a + b)) = 0 ↔ dist x a = dist x b
  have hsq : ‖x - a‖ = ‖x - b‖ ↔ ‖x - a‖ ^ 2 = ‖x - b‖ ^ 2 :=
    ⟨fun h => by rw [h], fun h => by nlinarith [norm_nonneg (x - a), norm_nonneg (x - b)]⟩
  rw [inner_sub_right, real_inner_smul_right, dist_eq_norm, dist_eq_norm, hsq,
    norm_sub_sq_real x a, norm_sub_sq_real x b, inner_sub_left b a x, inner_add_right,
    inner_sub_left, inner_sub_left, real_inner_comm b a,
    real_inner_self_eq_norm_sq a, real_inner_self_eq_norm_sq b]
  have ha := real_inner_comm x a
  have hb := real_inner_comm x b
  constructor <;> intro h <;> linarith

private theorem p7_vectorSpan_triple (x y z : V3) :
    vectorSpan ℝ ({x, y, z} : Set V3) = Submodule.span ℝ ({y - x, z - x} : Set V3) := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (show x ∈ ({x, y, z} : Set V3) by simp)]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro q ⟨p, hp, rfl⟩
    rcases hp with rfl | rfl | rfl
    · simp
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  · rintro q (rfl | rfl)
    · exact Submodule.subset_span ⟨y, by simp, rfl⟩
    · exact Submodule.subset_span ⟨z, by simp, rfl⟩

private theorem p7_affDim_bis_pair {u0 u1 : V3} (hne : u0 ≠ u1) :
    affDim (bis u0 u1) = 2 := by
  rw [BIS_EQ_HYPERPLANE, show {x : V3 | 2 * ((u1 - u0) ⬝ᵥ x) = u1 ⬝ᵥ u1 - u0 ⬝ᵥ u0} =
    {x : V3 | (u1 - u0) ⬝ᵥ x = (u1 ⬝ᵥ u1 - u0 ⬝ᵥ u0) / 2} by
      ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith]
  exact affDim_hyperplane (sub_ne_zero.mpr hne.symm) _

private theorem p7_affDim_bis2 {u v w : V3} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hind3 : ¬ affineDependent ({u, v, w} : Set V3)) :
    affDim (bis u v ∩ bis u w) = 1 := by
  classical
  have hfin : ({u, v, w} : Set V3).Finite := by simp
  let : Fintype ↥({u, v, w} : Set V3) := hfin.fintype
  have hcf : Fintype.card ↥({u, v, w} : Set V3) = 1 + 2 := by
    rw [← Nat.card_eq_fintype_card]; change ({u, v, w} : Set V3).ncard = 3
    rw [Set.ncard_insert_of_notMem (by simp [huv, huw]), Set.ncard_pair hvw]
  have hnc : Module.finrank ℝ (vectorSpan ℝ ({u, v, w} : Set V3)) = 2 := by
    have hfr := (affineIndependent_iff_finrank_vectorSpan_eq ℝ
      (fun x : ↥({u, v, w} : Set V3) => (x : V3)) hcf).mp (not_not.mp hind3)
    rwa [p7_range_coe] at hfr
  have d0 := OAPVION2_concl ({u, v, w} : Set V3) hind3 u (by simp)
  have d1 := OAPVION2_concl ({u, v, w} : Set V3) hind3 v (by simp)
  have d2 := OAPVION2_concl ({u, v, w} : Set V3) hind3 w (by simp)
  have hc0 : circumcenter ({u, v, w} : Set V3) ∈ bis u v ∩ bis u w :=
    ⟨by change dist _ u = dist _ v; linarith, by change dist _ u = dist _ w; linarith⟩
  set K1 := AffineSubspace.mk' ((2⁻¹ : ℝ) • (u + v)) (LinearMap.ker (p7_dotR (v - u)))
  set K2 := AffineSubspace.mk' ((2⁻¹ : ℝ) • (u + w)) (LinearMap.ker (p7_dotR (w - u)))
  have hK1 : (K1 : Set V3) = bis u v := p7_bis_mk' u v
  have hK2 : (K2 : Set V3) = bis u w := p7_bis_mk' u w
  have hc0mem : circumcenter ({u, v, w} : Set V3) ∈ ↑(K1 ⊓ K2) :=
    ⟨hK1.symm ▸ hc0.1, hK2.symm ▸ hc0.2⟩
  have hcarrier : (bis u v ∩ bis u w : Set V3) = ↑(K1 ⊓ K2) := by
    rw [← hK1, ← hK2, ← AffineSubspace.coe_inf]
  have hne2 : (bis u v ∩ bis u w : Set V3) ≠ ∅ := Set.Nonempty.ne_empty ⟨_, hc0⟩
  rw [affDim_ne_empty hne2]
  rw [hcarrier, ← AffineSubspace.direction_eq_vectorSpan,
    AffineSubspace.direction_inf_of_mem_inf hc0mem,
    AffineSubspace.direction_mk', AffineSubspace.direction_mk']
  have hle : LinearMap.ker (p7_dotR (v - u)) ⊓ LinearMap.ker (p7_dotR (w - u)) ≤
      (Submodule.span ℝ ({v - u, w - u} : Set V3))ᗮ := fun q hq =>
    (Submodule.mem_orthogonal _ _).mpr fun y hy => by
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
      have hq1 : inner ℝ (v - u) q = 0 := LinearMap.mem_ker.mp hq.1
      have hq2 : inner ℝ (w - u) q = 0 := LinearMap.mem_ker.mp hq.2
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hq1, hq2]; ring
  have horth : Module.finrank ℝ ((Submodule.span ℝ ({v - u, w - u} : Set V3))ᗮ) = 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({v - u, w - u} : Set V3))
    have h3 : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
    rw [← p7_vectorSpan_triple] at h ⊢
    rw [hnc, h3] at h; omega
  have hleFr := (Submodule.finrank_mono hle).trans_eq horth
  have hsubmod := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (p7_dotR (v - u))) (LinearMap.ker (p7_dotR (w - u)))
  have htop : Module.finrank ℝ ↥(LinearMap.ker (p7_dotR (v - u)) ⊔ LinearMap.ker (p7_dotR (w - u)))
    ≤ 3 :=
    (Submodule.finrank_mono le_top).trans (by rw [finrank_top, finrank_euclideanSpace_fin])
  rw [p7_finrank_ker_dot (sub_ne_zero.mpr huv.symm),
    p7_finrank_ker_dot (sub_ne_zero.mpr huw.symm)] at hsubmod
  omega

/-- HL `YIFVQDV_1` (Rogers.hl:8777). -/
theorem YIFVQDV_1 (V : Set V3) (ul : List V3) (k : ℕ) (p : Equiv.Perm ℕ)
    (hV : Packing V) (hb : barV V k ul) (hl2 : hl ul < Real.sqrt 2)
    (hperm : permutes p (Set.Icc 0 k)) :
    barV V k (leftActionList p ul) := by
  classical
  have hlenu : ul.length = k + 1 := hb.1
  have hk3 : k ≤ 3 := BARV_IMP_K_LE_3 V ul k hb
  have hcardu : Nat.card (ul.toFinset : Set V3) = k + 1 := (BARV_IMP_LENGTH_EQ_CARD V ul k hV hb).2
  set wl := leftActionList p ul
  have hlenw : wl.length = k + 1 := by rw [LENGTH_LEFT_ACTION_LIST, hlenu]
  have hpermL : permutes p {i : ℕ | i < ul.length} := fun x => by
    have hx := hperm x; simp only [Set.mem_Icc, Set.mem_ofPred_eq] at hx ⊢; omega
  have hset : (wl.toFinset : Set V3) = (ul.toFinset : Set V3) := SET_OF_LIST_LEFT_ACTION_LIST ul p
    hpermL
  have hsubu : (ul.toFinset : Set V3) ⊆ V := BARV_SUBSET V k ul hb
  have hindu : ¬ affineDependent (ul.toFinset : Set V3) := BARV_AFFINE_INDEPENDENT V ul k hV hb
  have hfullu : voronoiNondg V ul := hb.2 ul ⟨INITIAL_SUBLIST_REFL ul, by omega⟩
  have hdistw := CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT wl (by rw [hset, hcardu, hlenw])
  refine ⟨hlenw, fun vl' ⟨hinit, hpos⟩ => ?_⟩
  have hle : vl'.length ≤ wl.length := INITIAL_SUBLIST_LENGTH_LE hinit
  by_cases heqlen : vl'.length = wl.length
  · have hvl' : vl' = wl := INITIAL_SUBLIST_UNIQUE hinit (INITIAL_SUBLIST_REFL wl) heqlen rfl
    exact hvl' ▸ (p7_voronoiNondg_congr hset (hlenw.trans hlenu.symm)).2 hfullu
  · have hsub_ul : (vl'.toFinset : Set V3) ⊆ (ul.toFinset : Set V3) :=
      (SET_OF_LIST_INITIAL_SUBLIST_SUBSET hinit).trans hset.subset
    have hsubV : (vl'.toFinset : Set V3) ⊆ V := hsub_ul.trans hsubu
    have hind' : ¬ affineDependent (vl'.toFinset : Set V3) :=
      fun h => hindu fun hti => h (AffineIndependent.mono hti hsub_ul)
    have hhl' : ∀ x ∈ (vl'.toFinset : Set V3), hl vl' < Real.sqrt 2 := fun x hx => by
      have hleR := RADV_MONO (ul.toFinset : Set V3) (vl'.toFinset : Set V3) hindu hsub_ul
        (Set.Nonempty.ne_empty ⟨x, hx⟩)
      rw [hl] at hl2 ⊢; linarith
    obtain ⟨tail, htail⟩ := hinit
    have hel : ∀ i < vl'.length, elV vl' i = elV wl i := fun i hi => by
      simp only [elV, htail, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    rcases vl' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
    · simp at hpos
    · refine ⟨by norm_num, hsubV, ?_⟩
      change affDim (voronoiList V [a]) + ((1 : ℕ) : ℤ) = 4
      rw [VORONOI_LIST_SING V a, AFF_DIM_VORONOI_CLOSED V a hV]; norm_num
    · have hab : a ≠ b := by
        have h0 := hel 0 (by simp); have h1 := hel 1 (by simp)
        simp only [elV, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
        rw [h0, h1]; exact hdistw 0 1 (by simp at hle; omega) (by simp at hle; omega) (by omega)
      refine ⟨by norm_num, hsubV, ?_⟩
      have hpair : ([a, b].toFinset : Set V3) = {a, b} := by simp
      have hdim := YIFVQDV_lemma_aff_dim V [a, b] hV hsubV hind' (hhl' a (by simp))
      have hinter : (⋂₀ {bis a v | v ∈ ({a, b} : Set V3)}) = bis a b := by
        ext q; simp only [Set.mem_sInter, Set.mem_ofPred_eq, forall_exists_index, and_imp]
        refine ⟨fun h => h _ b (by simp) rfl, fun h _ w hw hEq => ?_⟩
        subst hEq
        rcases hw with rfl | rfl
        · rfl
        · exact h
      change affDim (voronoiList V [a, b]) + ((2 : ℕ) : ℤ) = 4
      rw [hdim, show hdV [a, b] = a from rfl, hpair, hinter, p7_affDim_bis_pair hab]; norm_num
    · have hlt3 : 3 ≤ wl.length := by simpa only [List.length_cons, List.length_nil] using hle
      have h0 := hel 0 (by simp); have h1 := hel 1 (by simp); have h2 := hel 2 (by simp)
      simp only [elV, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
      have hab : a ≠ b := by rw [h0, h1]; exact hdistw 0 1 (by omega) (by omega) (by omega)
      have hac : a ≠ c := by rw [h0, h2]; exact hdistw 0 2 (by omega) (by omega) (by omega)
      have hbc : b ≠ c := by rw [h1, h2]; exact hdistw 1 2 (by omega) (by omega) (by omega)
      refine ⟨by norm_num, hsubV, ?_⟩
      have htri : ([a, b, c].toFinset : Set V3) = {a, b, c} := by simp
      have hdim := YIFVQDV_lemma_aff_dim V [a, b, c] hV hsubV hind' (hhl' a (by simp))
      have hinter : (⋂₀ {bis a v | v ∈ ({a, b, c} : Set V3)}) = bis a b ∩ bis a c := by
        ext q; simp only [Set.mem_sInter, Set.mem_inter_iff, Set.mem_ofPred_eq, forall_exists_index,
          and_imp]
        refine ⟨fun h => ⟨h _ b (by simp) rfl, h _ c (by simp) rfl⟩, fun ⟨h1, h2⟩ _ w hw hEq => ?_⟩
        subst hEq
        rcases hw with rfl | rfl | rfl
        · rfl
        · exact h1
        · exact h2
      change affDim (voronoiList V [a, b, c]) + ((3 : ℕ) : ℤ) = 4
      rw [hdim, show hdV [a, b, c] = a from rfl, htri, hinter,
        p7_affDim_bis2 hab hac hbc (htri ▸ hind')]; norm_num
    · simp at hle heqlen; omega

end Kepler.Text
end
