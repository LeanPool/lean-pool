/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.GuestAxis

/-! Strict winding direction from a native compact projective quotient. -/

@[expose] public section

namespace A62U5.Deck
open A62U5.Verify Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
noncomputable section
local instance : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩

private theorem scales (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (w : ℍ) :
    scalePt s hs (scalePt t ht w)=scalePt (s*t) (mul_pos hs ht) w := by
  apply ext_re_im <;> change _*(_*_) = _*_ <;> ring

private theorem transfer_powers (g P : RGL) (r : ℝ) (hr : 0 < r)
    (H : ∀ z : ℍ, g • (P • z)=P • (scalePt r hr z)) (u v : ℍ) (n : ℕ) :
    dist u (g^n • v)=wind r hr (P⁻¹ • u) (P⁻¹ • v) n := by
  have E (x : ℍ) (k : ℕ) : g^k • (P • x)=P • scalePt (r^k) (pow_pos hr k) x := by
    induction k with
    | zero =>
      simp only [pow_zero, one_smul, smul_left_cancel_iff, scalePt, one_mul]
      exact ext_re_im rfl rfl
    | succ k ih => rw [pow_succ',mul_smul,ih,H,scales]; simp only [pow_succ']
  have D := (isometry_GL P).dist_eq (P⁻¹ • u) (scalePt (r^n) (pow_pos hr n) (P⁻¹ • v))
  rw [←E] at D
  simpa [wind] using D

/-- Both actual ports arbitrary; select the generator or its inverse *after*
the ports and winding seed are fixed. Strict monotonicity starts at mark zero. -/
theorem guest_direction (Γ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Γ]
    [ProperlyDiscontinuousSMul Γ ℍ] [CompactSpace (HostSurface Γ)]
    (g : Γ) (hne : g ≠ 1) (hs : ProjGenLinGroup.signDet g.val = 1) (u v : ℍ) :
    StrictMono (fun n : ℕ => dist u (g^n • v)) ∨
    StrictMono (fun n : ℕ => dist u (g⁻¹^n • v)) := by
  have : IsIsometricSMul Γ ℍ := ⟨fun k => Isometry.of_dist_eq (subgroup_dist Γ k)⟩
  obtain ⟨ε,hε,H⟩ := uniform_gap (Γ := Γ) (X := ℍ)
  obtain ⟨G,hn,hG⟩ := exists_normalized g.val
  have hm := congrArg Units.val hs
  rw [←hG,ProjGenLinGroup.val_signDet_mk] at hm
  have hd : G.det.val=1 := by
    rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp hn with h|h
    · exact h
    · rw [h] at hm; norm_num at hm
  have hit (z : ℍ) : G • z=g • z := by change _=g.val • z; rw [←hG,pglMk_smul]
  obtain ⟨P,r,hr,hr1,axis⟩ := axis_of_gap G hd hε (fun z => (hit z).symm ▸ H g hne z)
  have rev (z : ℍ) : G⁻¹ • (P • z)=P • (scalePt r⁻¹ (inv_pos.mpr hr) z) := by
    apply (MulAction.injective G)
    change G • (G⁻¹ • (P • z))=G • (P • scalePt r⁻¹ _ z)
    rw [smul_inv_smul,axis,scales]
    simp only [mul_inv_cancel₀ hr.ne', smul_left_cancel_iff, scalePt, one_mul]
    exact ext_re_im rfl rfl
  rcases wind_monotone_direction hr1 (P⁻¹ • u) (P⁻¹ • v) with h|h
  · left
    have eqn (n : ℕ) : dist u (g^n • v)=wind r hr (P⁻¹ • u) (P⁻¹ • v) n := by
      change dist u (g.val^n • v)=_
      rw [←hG,←map_pow,pglMk_smul]; exact transfer_powers G P r hr axis u v n
    simpa only [eqn] using h
  · right
    have eqn (n : ℕ) : dist u (g⁻¹^n • v)=wind r⁻¹ (inv_pos.mpr hr) (P⁻¹ • u) (P⁻¹ • v) n := by
      change dist u (g.val⁻¹^n • v)=_
      rw [←hG,←map_inv,←map_pow,pglMk_smul]; exact transfer_powers G⁻¹ P _ _ rev u v n
    simpa only [eqn] using h

end
end A62U5.Deck
