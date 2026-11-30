/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitStrictGain

/-! Literal nonconcavity follows from a positive pre-corner gain and the
subsequent product segment. No derivative convention at a corner is assumed. -/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)

lemma Cap_one_pos : 0<P.Cap 1 := by
  have h := P.Cap_ge 1 P.d_le_one
  linarith [P.ha]

lemma Cap_one_lt_beta_of_strict (hab : P.alpha < P.beta) : P.Cap 1<P.beta := by
  rw [P.Cap_one]
  have h := mul_pos (sub_pos.mpr hab) P.hq
  nlinarith [congrArg (fun x : ℝ => P.beta*x) P.hpq]

/-- The manuscript's unrestricted qubit curve is genuinely nonconcave,
already on its finite unsaturated interval. -/
theorem H_not_concaveOn (hqp : P.q < P.p) (hc : 0 < P.c)
    (hab : P.alpha < P.beta) : ¬ConcaveOn ℝ (Set.Icc 0 P.beta) P.H := by
  intro hconc
  let s := P.Cap 1
  let x := s/2
  have hs : 0<s := P.Cap_one_pos
  have hsb : s<P.beta := P.Cap_one_lt_beta_of_strict hab
  have hx : 0<x := by dsimp [x]; positivity
  have hxs : x<s := by dsimp [x]; linarith
  have hxb : x<P.beta := hxs.trans hsb
  let t := (P.beta-s)/(P.beta-x)
  let u := (s-x)/(P.beta-x)
  have ht : 0<t := div_pos (sub_pos.mpr hsb) (sub_pos.mpr hxb)
  have hu : 0<u := div_pos (sub_pos.mpr hxs) (sub_pos.mpr hxb)
  have hsum : t+u=1 := by
    dsimp [t,u]
    field_simp [ne_of_gt (sub_pos.mpr hxb)]
    ring
  have hmean : t*x+u*P.beta=s := by
    dsimp [t,u]
    field_simp [ne_of_gt (sub_pos.mpr hxb)]
    ring
  have h := hconc.2 (show x∈Set.Icc 0 P.beta from ⟨hx.le,hxb.le⟩)
    (show P.beta∈Set.Icc 0 P.beta from ⟨P.beta_pos.le,le_rfl⟩)
    ht.le hu.le hsum
  simp only [smul_eq_mul,hmean] at h
  have hg := P.H_strict_gain hqp hc x hx hxs
  rw [min_eq_left hxb.le] at hg
  have hHs : P.H s=P.a*s := P.H_product s ⟨le_rfl,hsb.le⟩
  have hHb : P.H P.beta=P.a*P.beta := P.H_plateau P.beta le_rfl
  rw [hHs,hHb] at h
  have hstrict := mul_pos ht (sub_pos.mpr hg)
  nlinarith [congrArg (fun x : ℝ => P.a*x) hmean]

end C149.GeneralQubitScalar.Params
