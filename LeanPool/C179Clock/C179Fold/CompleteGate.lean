/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.Model
public import LeanPool.C179Clock.C179Fold.OrbitDiam
public import LeanPool.C179Clock.C179Fold.SurfacePortLaw

/-! Closed H²/PGL host and guest: exact finite *fold-only* gate, with
orientation-specific 10/18/14/26 diameter budgets. No clock reduction or
cover theorem is inferred. -/

@[expose] public section

namespace A62U5.Deck
open A62U5.Verify Matrix UpperHalfPlane Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane
noncomputable section
local instance : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩

private theorem sign_sq (s : SignTypeˣ) : s^2=1 := by
  apply Units.ext
  change (s:SignType)^2=1
  cases he : (s:SignType) <;> first | rfl | exact False.elim (s.ne_zero he)

private theorem short_positive (Γ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Γ]
    [ProperlyDiscontinuousSMul Γ ℍ] {D : ℝ} (hD : DiamLe Γ D) (h0 : 0 ≤ D)
    (o : Bool) (orient : o = true → PositiveHost Γ) (u : ℍ) :
    ∃ g : Γ, g≠1 ∧ ProjGenLinGroup.signDet g.val=1 ∧ dist u (g • u)≤stepCost o D := by
  obtain ⟨s,hs,H⟩ := short_element Γ hD h0 u
  cases o with
  | true => exact ⟨s,hs,orient rfl s,H⟩
  | false =>
    refine ⟨s^2,fun he => hs ((isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,he⟩).eq_one'),?_,?_⟩
    · change ProjGenLinGroup.signDet (s.val^2)=1
      rw [map_pow,sign_sq]
    · rw [pow_two,mul_smul]
      have h := dist_triangle u (s • u) (s • (s • u))
      rw [subgroup_dist] at h; change _ ≤ 4*D; linarith

private theorem step_bound (Γ : Subgroup PGL(2, ℝ)) (g : Γ) (u v : ℍ) (k : ℕ) :
    dist u (g^k • v)≤dist u v+(k:ℝ)*dist u (g • u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := dist_triangle u (g • u) (g • (g^k • v))
    rw [subgroup_dist] at h
    rw [pow_succ',mul_smul]; push_cast; linarith

/-- From the actual quotient diameter bound, construct a single seed and
a single positive generator producing all L+3 consecutive, strictly increasing
guest distances within the prescribed gate (arbitrary starting t≥0). -/
theorem acquire_gate (Δ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Δ]
    [ProperlyDiscontinuousSMul Δ ℍ] [CompactSpace (HostSurface Δ)]
    {D t : ℝ} (hD : DiamLe Δ D) (h0 : 0 ≤ D) (ht : 0 ≤ t)
    (o : Bool) (orient : o = true → PositiveHost Δ) (a b : ℍ) (L : ℕ) :
    ∃ g w : Δ, ProjGenLinGroup.signDet g.val=1 ∧
      StrictMono (fun k : ℕ => dist a (g^k • (w • b))) ∧
      ∀ i, i<L+3 → dist a (g^i • (w • b)) ∈ Icc t (t+gateWidth o L D) := by
  obtain ⟨s,hs,hsign,hstep⟩ := short_positive Δ hD h0 o orient a
  obtain ⟨w,hw⟩ := gate_seed Δ hD h0 ht a b
  obtain ⟨g,sg,bd,mono⟩ : ∃ g : Δ, ProjGenLinGroup.signDet g.val=1 ∧
      dist a (g • a)≤stepCost o D ∧ StrictMono (fun k : ℕ => dist a (g^k • (w • b))) := by
    rcases guest_direction Δ s hs hsign a (w • b) with H|H
    · exact ⟨s,hsign,hstep,H⟩
    · refine ⟨s⁻¹,by change ProjGenLinGroup.signDet (s.val⁻¹)=1; rw [map_inv,hsign,inv_one],?_,H⟩
      rw [←subgroup_dist Δ s a (s⁻¹ • a),smul_inv_smul,dist_comm]; exact hstep
  refine ⟨g,w,sg,mono,?_⟩
  intro i hi
  have low := mono.monotone (Nat.zero_le i)
  simp only [pow_zero,one_smul] at low
  refine ⟨hw.1.trans low,?_⟩
  have hpos : 0≤stepCost o D := dist_nonneg.trans bd
  have hiR : (i:ℝ)≤(L:ℝ)+2 := by exact_mod_cast (show i≤L+2 by omega)
  have h := step_bound Δ g a (w • b) i
  dsimp [gateWidth]
  linarith [hw.2,mul_le_mul_of_nonneg_left bd (Nat.cast_nonneg (α := ℝ)
    i),mul_le_mul_of_nonneg_right hiR hpos]

/-- No complete guest interval can be contained in j times the host train.
The guest quotient, its ports, gate location, fold and labels can all be
chosen after the good host pair. No distinguished matching is supplied. -/
theorem no_complete_gate_fold (Γ : Subgroup PGL(2, ℝ)) {u v : ℍ} (good : FoldFree Γ u v)
    (Δ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Δ] [ProperlyDiscontinuousSMul Δ ℍ]
    [CompactSpace (HostSurface Δ)] {D t : ℝ} (hD : DiamLe Δ D) (h0 : 0 ≤ D) (ht : 0 ≤ t)
    (o : Bool) (orient : o = true → PositiveHost Δ) (a b : ℍ) (j L : ℕ)
    (hj : 2 ≤ j) (hm : L = 4 ∨ (L = 2 ∧ PositiveHost Γ)) :
    ¬ ∀ h : Δ, dist a (h • b) ∈ Icc t (t+gateWidth o L D) →
      ∃ k : Γ, dist a (h • b)=(j:ℝ)*dist u (k • v) := by
  intro H
  classical
  obtain ⟨g,w,sg,mono,marks⟩ := acquire_gate Δ hD h0 ht o orient a b L
  have e (i : ℕ) : ∃ k : Γ, i<L+3 → dist a (g.val^i • (w • b))=(j:ℝ)*dist u (k • v) := by
    by_cases hi : i<L+3
    · obtain ⟨k,hk⟩ := H (g^i*w) (by rw [mul_smul]; exact marks i hi)
      exact ⟨k,fun _ => by rw [mul_smul] at hk; exact hk⟩
    · exact ⟨1,fun h => False.elim (hi h)⟩
  choose k hk using e
  apply no_guest_powers Γ good g.val sg a (w • b) k j L hj hm _ hk
  exact mono.injective.comp Fin.val_injective

attribute [local instance] surfaceMS surfaceBS

/-- End-to-end DRE8 fold-only gate for native compact quotient families:
choose the conull set before *every* guest quotient, both guest ports, the
gate, integer, and index map. Every host lift pair of the observed quotient
points is covered. The source law can in particular be a finite absolutely
continuous sample in any physical fundamental patch. -/
theorem ae_no_complete_gate (Γ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Γ]
    [ProperlyDiscontinuousSMul Γ ℍ] [CompactSpace (HostSurface Γ)]
    (μ : Measure Chart) [SFinite μ] (hac : μ ≪ chartLeb) :
    ∀ᵐ y ∂μ.map (quotientPorts Γ), ∀ u v : ℍ, Quotient.mk _ u=y.1 → Quotient.mk _ v=y.2 →
    ∀ (Δ : Subgroup PGL(2,ℝ)) [IsMulTorsionFree Δ] [ProperlyDiscontinuousSMul Δ ℍ]
      [CompactSpace (HostSurface Δ)] (D t : ℝ), DiamLe Δ D → 0≤D → 0≤t →
    ∀ (o : Bool), (o=true → PositiveHost Δ) → ∀ (a b : ℍ) (j L : ℕ),
      2≤j → (L=4 ∨ (L=2 ∧ PositiveHost Γ)) →
      ¬ ∀ h : Δ, dist a (h • b) ∈ Icc t (t+gateWidth o L D) →
        ∃ k : Γ, dist a (h • b)=(j:ℝ)*dist u (k • v) := by
  filter_upwards [ae_surface_ports Γ μ hac] with y hy
  intro u v hu hv Δ _ _ _ D t hD h0 ht o ho a b j L hj hm
  exact no_complete_gate_fold Γ (hy u v hu hv) Δ hD h0 ht o ho a b j L hj hm

/-- The four sufficient widths for the fold-only test. -/
theorem budget_table (D : ℝ) :
    gateWidth true 2 D=10*D ∧ gateWidth false 2 D=18*D ∧
    gateWidth true 4 D=14*D ∧ gateWidth false 4 D=26*D := by
  repeat' apply And.intro
  all_goals (norm_num [gateWidth,stepCost]; ring)

end
end A62U5.Deck
