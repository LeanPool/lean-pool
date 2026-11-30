/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitDerivatives

/-! The genuine derivatives of literal general H on its last curved branch. -/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
open Filter
open scoped Topology
variable (P : C149.GeneralQubitScalar.Params)

/-- The local inverse of `Cap` near `Cap z` at an angle `z` strictly above `d`. -/
def localInv (z : ℝ) (hz : P.d < z) : ℝ → ℝ :=
  (P.hasStrictDerivAt_Cap z hz).localInverse P.Cap (P.cp z) z (ne_of_gt (P.cp_pos z hz))
lemma localInv_at (z : ℝ) (hz : P.d < z) : P.localInv z hz (P.Cap z)=z :=
  (P.hasStrictDerivAt_Cap z hz).eventually_left_inverse (ne_of_gt (P.cp_pos z hz)) |>.self_of_nhds
lemma localInv_right (z : ℝ) (hz : P.d < z) :
    ∀ᶠ x in 𝓝 (P.Cap z), P.Cap (P.localInv z hz x)=x :=
  (P.hasStrictDerivAt_Cap z hz).eventually_right_inverse (ne_of_gt (P.cp_pos z hz))
lemma hasDerivAt_localInv (z : ℝ) (hz : P.d < z) :
    HasDerivAt (P.localInv z hz) (P.cp z)⁻¹ (P.Cap z) :=
  ((P.hasStrictDerivAt_Cap z hz).to_localInverse (ne_of_gt (P.cp_pos z hz))).hasDerivAt
lemma localInv_tendsto (z : ℝ) (hz : P.d < z) :
    Tendsto (P.localInv z hz) (𝓝 (P.Cap z)) (𝓝 z) := by
  have h := (P.hasDerivAt_localInv z hz).continuousAt
  rwa [ContinuousAt,P.localInv_at z hz] at h
lemma localInv_interior (z : ℝ) (hz : P.zs < z) (hz1 : z < 1) :
    ∀ᶠ x in 𝓝 (P.Cap z), P.localInv z (lt_of_le_of_lt P.zs_mem.1 hz) x∈Set.Ioo P.zs 1 :=
  P.localInv_tendsto z (lt_of_le_of_lt P.zs_mem.1 hz) (Ioo_mem_nhds hz hz1)
lemma H_eventuallyEq_inverse (z : ℝ) (hz : P.zs < z) (hz1 : z < 1) :
    P.H =ᶠ[𝓝 (P.Cap z)] fun x => P.Y (P.localInv z (lt_of_le_of_lt P.zs_mem.1 hz) x) := by
  filter_upwards [P.localInv_right z (lt_of_le_of_lt P.zs_mem.1 hz),P.localInv_interior z hz hz1]
    with x hx hxi
  calc
    P.H x=P.H (P.Cap (P.localInv z (lt_of_le_of_lt P.zs_mem.1 hz) x)) := congrArg P.H hx.symm
    _=P.Y (P.localInv z (lt_of_le_of_lt P.zs_mem.1 hz) x) := by
      rw [P.H_curved_at_capacity _ ⟨hxi.1.le,hxi.2.le⟩,P.Y_eq]
lemma hasDerivAt_H_capacity (z : ℝ) (hz : P.zs < z) (hz1 : z < 1) :
    HasDerivAt P.H (P.slope z) (P.Cap z) := by
  have hzd := lt_of_le_of_lt P.zs_mem.1 hz
  have hY : HasDerivAt P.Y (P.yp z) (P.localInv z hzd (P.Cap z)) := by
    rw [P.localInv_at z hzd]; exact P.hasDerivAt_Y z hzd
  have h := hY.comp (P.Cap z) (P.hasDerivAt_localInv z hzd)
  have he : P.yp z*(P.cp z)⁻¹=P.slope z := by rw [slope,div_eq_mul_inv]
  rw [he] at h
  exact h.congr_of_eventuallyEq (P.H_eventuallyEq_inverse z hz hz1)
lemma deriv_H_capacity (z : ℝ) (hz : P.zs < z) (hz1 : z < 1) :
    deriv P.H (P.Cap z)=P.slope z := (P.hasDerivAt_H_capacity z hz hz1).deriv
lemma deriv_H_eventuallyEq_inverse (z : ℝ) (hz : P.zs < z) (hz1 : z < 1) :
    deriv P.H =ᶠ[𝓝 (P.Cap z)] fun x => P.slope (P.localInv z (lt_of_le_of_lt P.zs_mem.1 hz) x) := by
  filter_upwards [P.localInv_right z (lt_of_le_of_lt P.zs_mem.1 hz),P.localInv_interior z hz hz1]
    with x hx hxi
  calc
    deriv P.H x=deriv P.H (P.Cap (P.localInv z (lt_of_le_of_lt P.zs_mem.1 hz) x)) := congrArg
      (deriv P.H) hx.symm
    _=P.slope (P.localInv z (lt_of_le_of_lt P.zs_mem.1 hz) x) :=
      P.deriv_H_capacity _ hxi.1 hxi.2
lemma hasDerivAt_deriv_H_capacity (z : ℝ) (hz : P.zs < z) (hz1 : z < 1) :
    HasDerivAt (deriv P.H) (P.slopep z/P.cp z) (P.Cap z) := by
  have hzd := lt_of_le_of_lt P.zs_mem.1 hz
  have hs : HasDerivAt P.slope (P.slopep z) (P.localInv z hzd (P.Cap z)) := by
    rw [P.localInv_at z hzd]; exact P.hasDerivAt_slope z hzd
  have h := hs.comp (P.Cap z) (P.hasDerivAt_localInv z hzd)
  rw [←div_eq_mul_inv] at h
  exact h.congr_of_eventuallyEq (P.deriv_H_eventuallyEq_inverse z hz hz1)
lemma deriv2_H_capacity (z : ℝ) (hz : P.zs < z) (hz1 : z < 1) :
    deriv (deriv P.H) (P.Cap z)=P.slopep z/P.cp z :=
  (P.hasDerivAt_deriv_H_capacity z hz hz1).deriv
lemma deriv2_H_capacity_neg (hc : 0 < P.c) (z : ℝ) (hz : P.zs < z) (hz1 : z < 1) :
    deriv (deriv P.H) (P.Cap z)<0 := by
  rw [P.deriv2_H_capacity z hz hz1]
  exact div_neg_of_neg_of_pos (P.slopep_neg hc z hz) (P.cp_pos z (lt_of_le_of_lt P.zs_mem.1 hz))
lemma exists_late_angle (x : ℝ) (hx : x ∈ Set.Ioo (P.Cap P.zs) (P.Cap 1)) :
    ∃ z∈Set.Ioo P.zs 1, P.Cap z=x := by
  have hcd := P.Cap_strictMono.monotoneOn (by change P.d≤P.d; rfl) P.zs_mem.1 P.zs_mem.1
  obtain ⟨z,hz,he⟩ := P.exists_capacity x ⟨le_trans hcd hx.1.le,hx.2.le⟩
  have hl : P.zs<z := by
    by_contra hn
    have h := P.Cap_strictMono.monotoneOn hz.1 P.zs_mem.1 (le_of_not_gt hn)
    rw [he] at h
    linarith [hx.1]
  have hr : z<1 := by
    by_contra hn
    have hez : z=1 := le_antisymm hz.2 (le_of_not_gt hn)
    rw [hez] at he
    linarith [hx.2]
  exact ⟨z,⟨hl,hr⟩,he⟩
lemma differentiableAt_H_late (x : ℝ) (hx : x ∈ Set.Ioo (P.Cap P.zs) (P.Cap 1)) :
    DifferentiableAt ℝ P.H x := by
  obtain ⟨z,hz,he⟩ := P.exists_late_angle x hx
  simpa only [he] using (P.hasDerivAt_H_capacity z hz.1 hz.2).differentiableAt
lemma hasDerivAt_deriv_H_late (x : ℝ) (hx : x ∈ Set.Ioo (P.Cap P.zs) (P.Cap 1)) :
    HasDerivAt (deriv P.H) (deriv (deriv P.H) x) x := by
  obtain ⟨z,hz,he⟩ := P.exists_late_angle x hx
  have h := (P.hasDerivAt_deriv_H_capacity z hz.1 hz.2).differentiableAt.hasDerivAt
  simpa only [he] using h
lemma deriv2_H_late_neg (hc : 0 < P.c) (x : ℝ) (hx : x ∈ Set.Ioo (P.Cap P.zs) (P.Cap 1)) :
    deriv (deriv P.H) x<0 := by
  obtain ⟨z,hz,he⟩ := P.exists_late_angle x hx
  simpa only [he] using P.deriv2_H_capacity_neg hc z hz.1 hz.2
lemma strictConcaveOn_H_late (hc : 0 < P.c) :
    StrictConcaveOn ℝ (Set.Ioo (P.Cap P.zs) (P.Cap 1)) P.H := by
  apply strictConcaveOn_of_deriv2_neg (convex_Ioo _ _)
  · intro x hx; exact (P.differentiableAt_H_late x hx).continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Ioo] at hx; exact P.deriv2_H_late_neg hc x hx
lemma deriv_H_strictAnti (hc : 0 < P.c) :
    StrictAntiOn (deriv P.H) (Set.Ioo (P.Cap P.zs) (P.Cap 1)) :=
  (P.strictConcaveOn_H_late hc).strictAntiOn_deriv (fun x hx => P.differentiableAt_H_late x hx)

end C149.GeneralQubitScalar.Params
