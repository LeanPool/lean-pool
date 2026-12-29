/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverP
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverQ
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimI

/-! ## 31. The lifted leaves of an actual map -/

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped ENNReal

noncomputable section
namespace MLC.SCov
open Funnel (S isOpen_S S_mono)
open Surf

lemma Fol.flow_speed {m : ℕ} {X : Fin m → ℝ} {q : Fin m → ℂ → ℂ} {L : Set (Fin m × ℝ)}
    {e : ℕ} {g : ℂ → ℂ} {κ : ℝ} {U : Set ℂ} {Sg : Type} [TopologicalSpace Sg]
    [PolishSpace Sg] [MeasurableSpace Sg] [BorelSpace Sg] {AS : Measure Sg}
    (Y : Fol X q L e g κ U Sg AS) (hκ : 0 ≤ κ) {z : (L × Fin e) × ℝ} (hz : z ∈ Y.Dm) :
    (Y.flow hκ).speed z =
      ENNReal.ofReal
        ‖fderiv ℝ g (Y.vp (Y.pos z)) (deriv (q z.1.1.val.1) (pt z) * Complex.I)‖ :=
  by
    rw [← Y.qq_pos hz]
    exact indicator_of_mem hz fun z => ENNReal.ofReal (Fol.sp X q g z.1.1.val.1 (pt z))

lemma det_iter {F : ℂ → ℂ} {x₀ : ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hloc : ∀ z ≠ x₀, (fderiv ℝ F z).det ≠ 0) (n : ℕ) (v : ℂ) (h : F^[n] v ∉ CV F x₀ n) :
    (fderiv ℝ F^[n] v).det ≠ 0 :=
  by
  have hd : Differentiable ℝ F := hF.differentiable (by simp)
  have h1 : ∀ j < n, F^[j] v ≠ x₀ := fun j hj e =>
    h
      ⟨n - j - 1, by simp; omega, by
        change F^[n - j - 1 + 1] x₀ = _
        rw [← e, ← iterate_add_apply]; congr 2; omega⟩
  clear h
  induction n with
  | zero => rw [iterate_zero, fderiv_id, ContinuousLinearMap.det]; simp
  | succ n
    ih =>
    rw [iterate_succ', fderiv_comp v hd.differentiableAt (hd.iterate n).differentiableAt]
    have :
      ((fderiv ℝ F (F^[n] v)).comp (fderiv ℝ F^[n] v)).det =
        (fderiv ℝ F (F^[n] v)).det * (fderiv ℝ F^[n] v).det :=
      LinearMap.det_comp _ _
    rw [this]
    exact mul_ne_zero (hloc _ (h1 n (by omega))) (ih fun j hj => h1 j (by omega))

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ} [NeZero p]
  {R : Frame F x₀ K n} (o : R.Sheet) {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr} {hn : (n : ZMod p) = 0}
  {E : D.Quads h P} {t₀ η t : ℝ}

variable (T : Strips R U h P) (H : Fine R hn U h P t₀ η t) (hRU : ∀ i, R.W i ⊆ U)
  (Z : SegData R hn E t₀ η t) {pos : Fin (R.deg o) × (Z.L × ℝ) → R.Sg o}
  (hmp : Measurable pos) (hpos : ∀ ℓ, IsLifts o Z ℓ fun i y => pos (i, ℓ, y)) {κ : ℝ}
  (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hloc : ∀ z ≠ x₀, (fderiv ℝ F z).det ≠ 0)
  (hdet : ∀ w ∈ F^[n] ⁻¹' U, 0 ≤ (fderiv ℝ F^[n] w).det)
  (hdil : ∀ z, F^[n] z ∈ U → ‖fderiv ℝ F^[n] z‖ ^ 2 ≤ κ * (fderiv ℝ F^[n] z).det)

/-- **The lifted leaves and the surface, for the measure theory** -/
def fol : Fol D.XH D.qh Z.L (R.deg o) F^[n] κ U (R.Sg o) (R.AS o (volume.restrict U))
    where
  V := _
  rect := D.rh
  meas_L := Z.meas_L
  L_sub := Z.L_sub
  vp := R.vp o
  vp_cont := R.cont_vp o
  smooth := contDiff_iter hF n
  loc := loc_GS R o
  det z
    hz := ⟨lt_of_le_of_ne (hdet _ hz) (det_iter hF hloc n _ (GS_off R o z)).symm, hdil _ hz⟩
  AS_eq := R.AS_eq o _
  Dm := {z | z.2 ∈ Icc (Z.a z.1.1) (Z.b z.1.1) ∧ F^[n] (lp D.qh (z.1.1, z.2)) ∈ U}
  meas_Dm :=
    by
    have h1 :
      MeasurableSet {z : (Z.L × Fin (R.deg o)) × ℝ | z.2 ∈ Icc (Z.a z.1.1) (Z.b z.1.1)} :=
      (measurableSet_le (Z.meas_a.comp (by fun_prop)) measurable_snd).inter
        (measurableSet_le measurable_snd (Z.meas_b.comp (by fun_prop)))
    have h2 :
      Measurable fun z : (Z.L × Fin (R.deg o)) × ℝ =>
        (((z.1.1 : Fin D.m × ℝ), z.2) : (Fin D.m × ℝ) × ℝ) :=
      by fun_prop
    convert h1.inter (h2 (Surf.meas_dom_U T.hU R D)) using 1
    ext z; constructor
    · rintro ⟨h3, h4⟩; exact ⟨h3, Z.L_sub z.1.1.property, hsub Z z.1.1 h3, h4⟩
    · rintro ⟨h3, -, -, h4⟩; exact ⟨h3, h4⟩
  pos z := gm o Z pos z.1 z.2
  meas_pos := hmp.comp (by fun_prop)
  Dm_sub z hz := hsub Z z.1.1 hz.1
  Dm_U z
    hz := by
    show F^[n] (R.vp o (gm o Z pos z.1 z.2)) ∈ U
    rw [gm_vp hpos z.1 hz.1]; exact hz.2
  vp_pos z hz := gm_vp hpos z.1 hz.1
  inj := by
    rintro ⟨ℓ, y⟩ h1 ⟨ℓ', y'⟩ h2 e
    obtain ⟨rfl, rfl⟩ := gm_inj hpos h1.1 h2.1 e; rfl

/-- the piece of a leaf -/
lemma piece_dom {ℓ : Z.L} {i : ℕ} (hi : i < Z.N ℓ) :
    Ioo (Z.c ℓ i) (Z.d ℓ i) ⊆ {y | y ∈ Icc (Z.a ℓ) (Z.b ℓ) ∧ F^[n] (lp D.qh (ℓ, y)) ∈ U} :=
  fun y hy => by
  have h1 := Z.le_c ℓ ℓ.property i hi
  have h2 := Z.d_le ℓ ℓ.property i hi
  have h3 := Z.trim ℓ ℓ.property
  exact
    ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩,
      h3.dom y ⟨by linarith [h3.a_pos, hy.1], by linarith [hy.2]⟩⟩

include T H in
/-- **2.3(a) on the base** -/
theorem utest (Tu : Tuned E t₀ η) (hκ : 0 ≤ κ) (α : Fin D.m × Bool) :
    ∃ ρ : ℂ → ℝ≥0∞,
      Measurable ρ ∧
        ∫⁻ y in U, ρ y ^ 2 ≤ ENNReal.ofReal (D.XH α.1 + 3) ∧
          ∀ (ℓ : Z.L × Fin (R.deg o)) (i : ℕ),
            i < Z.N ℓ.1 →
              Z.proj (Z.cls ℓ.1 i) = some α →
                1 ≤
                  ((fol o T Z hmp hpos hF hloc hdet hdil).flow hκ).len (ρ ∘ R.GS o) ℓ
                    (Ioo (Z.c ℓ.1 i) (Z.d ℓ.1 i)) :=
  by
  obtain ⟨σ, hσ, hσ', h1⟩ := Tu.test α
  obtain ⟨ρ, r1, r2, r3⟩ :=
    push (isOpen_S (h (D.src α))) (T.cov (D.src α)).holo (fun z hz => T.P_deriv _ hz)
      (T.cov (D.src α)).holo.continuousOn (g := id) (fun z _ => rfl)
      (fun _ _ => differentiableAt_id) (W := U)
      (fun w _ => by rw [fderiv_id, ContinuousLinearMap.det]; simp)
      (isOpen_S (h (D.src α))).measurableSet subset_rfl T.hU.measurableSet
      (fun z hz => (T.maps _ hz).1) hσ
  have hAN : AN id U = volume.restrict U :=
    by
    have : ∀ w : ℂ, ENNReal.ofReal (fderiv ℝ (id : ℂ → ℂ) w).det = 1 := fun w => by
      rw [fderiv_id, ContinuousLinearMap.det]; simp
    simp only [AN, this]; exact withDensity_one
  rw [hAN] at r2
  refine ⟨ρ, r1, r2.trans hσ', fun ℓ i hi hα => ?_⟩
  obtain ⟨hsrc, m, hm⟩ := Z.proj_spec hα
  have hcls :
    Z.cls ℓ.1 i =
      ((Z.cls ℓ.1 i).1,
        some (orb (Z.k (Z.cls ℓ.1 i).1) ((fun z : ℂ => z + m) '' CC E t α))) :=
    Prod.ext rfl hm
  obtain ⟨h4, h5, l, hl⟩ := Z.lift_CC H ℓ.1.property hi hcls
  rw [← h4] at hsrc hl
  rw [hsrc] at h1 r3
  have h6 :=
    Z.test_len T H ℓ.1.property hi hF h5 h1 hl (ρ := fun w => ρ (F^[n] w)) fun z hz =>
      by
      have h7 : z - m ∈ S (h (Z.src ℓ.1 i).val.1) := by
        simpa [sub_eq_add_neg] using add_S hz (-m)
      have h8 := r3 _ h7
      have h9 := T.P_int _ hz (-m); have h10 := deriv_int T _ hz (-m)
      rw [Int.cast_neg, ← sub_eq_add_neg] at h9 h10
      rw [h9, h10] at h8
      rw [Z.g_Q _ _ hz]; exact h8
  refine h6.trans (setLIntegral_mono' measurableSet_Ioo fun y hy => le_of_eq ?_)
  have h7 := piece_dom Z hi hy
  have h8 :
    ((ℓ, y) : (Z.L × Fin (R.deg o)) × ℝ) ∈ (fol o T Z hmp hpos hF hloc hdet hdil).Dm := h7
  rw [Fol.flow_speed _ hκ h8]
  change
    _ =
      ρ (F^[n] (R.vp o (gm o Z pos ℓ y))) *
        ENNReal.ofReal ‖fderiv ℝ F^[n] (R.vp o (gm o Z pos ℓ y)) _‖
  rw [gm_vp hpos ℓ h7.1]; rfl

end MLC.SCov
