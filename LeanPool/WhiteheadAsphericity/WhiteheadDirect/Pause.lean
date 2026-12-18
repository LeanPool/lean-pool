/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqCorrection

/-!
# Removing pauses from the bottom of a characteristic square

Interpolate from the nondecreasing change of parameter on the bottom
to the identity on the top. On every positive horizontal level the
interpolation is strictly increasing. The only possible multiple fibres
therefore lie on the bottom and are exactly the fibres of the given
change of parameter.
-/

@[expose] public section

open Set Metric Topology OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Pause
open Rose

variable (g : C(I, I))

/-- The horizontal coordinate at height (t). -/
def mix (s t : I) : I :=
  ⟨(1 - (t : ℝ)) * (g s : ℝ) + (t : ℝ) * (s : ℝ),by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (g s).property.1)
        (mul_nonneg t.property.1 s.property.1)
    · calc
        _ ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (g s).property.2 (sub_nonneg.mpr t.property.2))
          (mul_le_mul_of_nonneg_left s.property.2 t.property.1)
        _ = 1 := by rw [mul_one,mul_one,sub_add_cancel]⟩

theorem continuous_mix {Y : Type*} [TopologicalSpace Y] {s t : Y → I}
    (hs : Continuous s) (ht : Continuous t) : Continuous (fun x => mix g (s x) (t x)) := by
  have ht' := continuous_subtype_val.comp ht
  exact (((continuous_const.sub ht').mul (continuous_subtype_val.comp (g.continuous.comp hs))).add
    (ht'.mul (continuous_subtype_val.comp hs))).subtype_mk _

theorem mix_zero (h0 : g 0 = 0) (t : I) : mix g 0 t = 0 := by
  apply Subtype.ext
  simp [mix,h0]

theorem mix_one (h1 : g 1 = 1) (t : I) : mix g 1 t = 1 := by
  apply Subtype.ext
  simp [mix,h1]

theorem mix_bottom (s : I) : mix g s 0 = g s := by
  apply Subtype.ext
  simp [mix]

theorem mix_top (s : I) : mix g s 1 = s := by
  apply Subtype.ext
  simp [mix]

theorem mix_surjective (h0 : g 0 = 0) (h1 : g 1 = 1) (t : I) :
    Function.Surjective (fun s => mix g s t) := by
  intro u
  have hc : Continuous (fun s => mix g s t) := continuous_mix g continuous_id continuous_const
  apply intermediate_value_univ 0 1 hc
  change u ∈ Icc (mix g 0 t) (mix g 1 t)
  rw [mix_zero g h0,mix_one g h1]
  exact ⟨u.property.1,u.property.2⟩

theorem mix_strict (hm : Monotone g) {t : I} (ht : t ≠ 0) :
    StrictMono (fun s => mix g s t) := by
  intro a b hab
  have pos : 0 < (t : ℝ) := unitInterval.pos_iff_ne_zero.mpr ht
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (show (g a : ℝ) ≤ g b from hm hab.le)
      (sub_nonneg.mpr t.property.2))
    (mul_lt_mul_of_pos_left (show (a : ℝ) < b from hab) pos)

/-- Reparametrize the disk horizontally, keeping its vertical coordinate. -/
def phi : C(Disk 2,Disk 2) :=
  TwoSphere.pack.comp ⟨fun z i => if i = 0 then mix g (U z) (Vt z) else Vt z,by
    apply continuous_pi
    intro i
    by_cases h : i = 0
    · simp only [h,ite_true]
      exact continuous_mix g continuous_U continuous_Vt
    · simp only [h,ite_false]
      exact continuous_Vt⟩

theorem phi_eq (z : Disk 2) : phi g z = square (mix g (U z) (Vt z)) (Vt z) := rfl

theorem horizontal (s t : I) : U (square s t) = s := by
  rw [U,square,TwoSphere.unpack_pack]
  rfl

theorem vertical (s t : I) : Vt (square s t) = t := by
  rw [Vt,square,TwoSphere.unpack_pack]
  rfl

theorem apply_square (s t : I) : phi g (square s t) = square (mix g s t) t := by
  rw [phi_eq,horizontal,vertical]

theorem bottom (s : I) : phi g (square s 0) = square (g s) 0 := by
  rw [apply_square,mix_bottom]

theorem sides (h0 : g 0 = 0) (h1 : g 1 = 1) (s t : I)
    (h : s = 0 ∨ s = 1 ∨ t = 1) : phi g (square s t) = square s t := by
  rw [apply_square]
  rcases h with rfl|rfl|rfl
  · rw [mix_zero g h0]
  · rw [mix_one g h1]
  · rw [mix_top]

theorem surjective (h0 : g 0 = 0) (h1 : g 1 = 1) : Function.Surjective (phi g) := by
  intro z
  obtain ⟨s,hs⟩ := mix_surjective g h0 h1 (Vt z) (U z)
  exact ⟨square s (Vt z),(apply_square g _ _).trans
    ((congrArg (fun u => square u (Vt z)) hs).trans (square_uv z))⟩

theorem same_height (z : Disk 2) : Vt (phi g z) = Vt z := vertical _ _

theorem inj_off_bottom (hm : Monotone g) {z w : Disk 2} (hz : Vt z ≠ 0)
    (he : phi g z = phi g w) : z = w := by
  have ht : Vt z = Vt w := (same_height g z).symm.trans
    ((congrArg Vt he).trans (same_height g w))
  have hs := congrArg U he
  rw [phi_eq,phi_eq,horizontal,horizontal,← ht] at hs
  have hs' : U z = U w := (mix_strict g hm hz).injective hs
  exact (square_uv z).symm.trans ((congrArg₂ square hs' ht).trans (square_uv w))

/-- The nontrivial fibres are precisely the identifications on the bottom. -/
theorem fibre_iff (hm : Monotone g) (z w : Disk 2) :
    phi g z = phi g w ↔ z = w ∨ Vt z = 0 ∧ Vt w = 0 ∧ g (U z) = g (U w) := by
  constructor
  · intro he
    by_cases hz : Vt z = 0
    · have hw : Vt w = 0 := by rw [← same_height g w,← he,same_height,hz]
      refine .inr ⟨hz,hw,?_⟩
      have hh := congrArg U he
      rwa [phi_eq,phi_eq,horizontal,horizontal,hz,hw,mix_bottom,mix_bottom] at hh
    · exact .inl (inj_off_bottom g hm hz he)
  · rintro (rfl|⟨hz,hw,he⟩)
    · rfl
    · rw [phi_eq,phi_eq,hz,hw,mix_bottom,mix_bottom,he]

private theorem on_boundary {z : Disk 2} (hz : Vt z = 0) : ‖z.val‖ = 1 := by
  have h : (square (U z) (Vt z)).val ∈ sphere 0 1 :=
    TwoSphere.pack_rim ⟨1,.inl hz⟩
  rwa [square_uv,mem_sphere,dist_zero_right] at h

private theorem fixed_off_bottom (h0 : g 0 = 0) (h1 : g 1 = 1)
    {z : Disk 2} (hz : ‖z.val‖ = 1) (ht : Vt z ≠ 0) : phi g z = z := by
  have h := sides g h0 h1 (U z) (Vt z) ((boundary_square z hz).resolve_left ht)
  rwa [square_uv] at h

theorem boundary_iff (hm : Monotone g) (h0 : g 0 = 0) (h1 : g 1 = 1) (z : Disk 2) :
    ‖(phi g z).val‖ = 1 ↔ ‖z.val‖ = 1 := by
  by_cases ht : Vt z = 0
  · exact iff_of_true (on_boundary ((same_height g z).trans ht)) (on_boundary ht)
  constructor
  · intro he
    have fixed := fixed_off_bottom g h0 h1 he ((same_height g z).trans_ne ht)
    have h := inj_off_bottom g hm ht fixed.symm
    rwa [← h] at he
  · intro he
    rwa [fixed_off_bottom g h0 h1 he ht]

theorem interior_iff (hm : Monotone g) (h0 : g 0 = 0) (h1 : g 1 = 1) (z : Disk 2) :
    ‖(phi g z).val‖ < 1 ↔ ‖z.val‖ < 1 := by
  have bound (w : Disk 2) : ‖w.val‖ ≤ 1 := by
    simpa only [mem_closedBall,dist_zero_right] using w.property
  rw [lt_iff_le_and_ne,lt_iff_le_and_ne,ne_eq,ne_eq,boundary_iff g hm h0 h1]
  exact and_congr_left_iff.mpr fun _ => iff_of_true (bound _) (bound _)

theorem quotient (h0 : g 0 = 0) (h1 : g 1 = 1) : IsQuotientMap (phi g) :=
  IsQuotientMap.of_surjective_continuous (surjective g h0 h1) (phi g).continuous

/-- A disk chart descends uniquely whenever it is constant along each
pause in its bottom path. The codomain need not be Hausdorff. -/
theorem descend (hm : Monotone g) (h0 : g 0 = 0) (h1 : g 1 = 1)
    {Y : Type*} [TopologicalSpace Y] (f : C(Disk 2, Y))
    (hf : ∀ s t : I, g s = g t → f (square s 0) = f (square t 0)) :
    ∃! k : C(Disk 2,Y), k.comp (phi g) = f := by
  have factor : Function.FactorsThrough f (phi g) := by
    intro z w he
    rcases (fibre_iff g hm z w).mp he with rfl|⟨hz,hw,eq⟩
    · rfl
    · have h := hf (U z) (U w) eq
      have z0 : square (U z) 0 = z := by rw [← hz,square_uv]
      have w0 : square (U w) 0 = w := by rw [← hw,square_uv]
      rwa [z0,w0] at h
  have q := quotient g h0 h1
  refine ⟨q.lift f factor,q.lift_comp f factor,?_⟩
  intro k hk
  apply ContinuousMap.ext
  intro z
  obtain ⟨w,rfl⟩ := q.surjective z
  exact DFunLike.congr_fun (hk.trans (q.lift_comp f factor).symm) w

end WhiteheadDirect.Pause
