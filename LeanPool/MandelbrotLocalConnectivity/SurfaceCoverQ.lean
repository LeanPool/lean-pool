/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Koebe
public import LeanPool.MandelbrotLocalConnectivity.Surface

/-! ## 28. The flow, the potential and the area formula for a foliated surface -/

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped ENNReal

noncomputable section
namespace MLC.SCov
open Surf (Bx isOpen_Bx Lv lm lint_lm box_int Rects)

/--
Disjoint lifts to a surface `Sg` of the leaves of finitely many rectangles `q a`. The surface is a
covering `G = g ∘ vp` of a part of the plane. `Dm` is the set of
the points `(ℓ, y)`, `ℓ ∈ L × Fin e`, over which the lifts run. -/
structure Fol {m : ℕ} (X : Fin m → ℝ) (q : Fin m → ℂ → ℂ) (L : Set (Fin m × ℝ)) (e : ℕ)
    (g : ℂ → ℂ) (κ : ℝ) (U : Set ℂ) (Sg : Type) [TopologicalSpace Sg] [MeasurableSpace Sg]
    (AS : Measure Sg) where
  /-- The domain in which the rectangles of the foliation lie. -/
  V : Set ℂ
  rect : Rects V X q
  meas_L : MeasurableSet L
  L_sub : L ⊆ Lv X
  /-- The projection from the surface of the lifted leaves to the intermediate plane. -/
  vp : Sg → ℂ
  vp_cont : Continuous vp
  smooth : ContDiff ℝ (⊤ : ℕ∞) g
  loc : IsLocalHomeomorph fun z => g (vp z)
  det :
    ∀ z,
      g (vp z) ∈ U →
        0 < (fderiv ℝ g (vp z)).det ∧ ‖fderiv ℝ g (vp z)‖ ^ 2 ≤ κ * (fderiv ℝ g (vp z)).det
  AS_eq :
    ∀ S,
      MeasurableSet S →
        AS S = ∫⁻ y in U, ((S ∩ (fun z => g (vp z)) ⁻¹' { y }).encard : ℝ≥0∞)
  /-- The set of leaf and height pairs over which the lifts run. -/
  Dm : Set ((L × Fin e) × ℝ)
  meas_Dm : MeasurableSet Dm
  /-- The lifted position at each leaf and height pair. -/
  pos : (L × Fin e) × ℝ → Sg
  meas_pos : Measurable pos
  Dm_sub : ∀ z ∈ Dm, z.2 ∈ Ioo (0 : ℝ) 1
  Dm_U : ∀ z ∈ Dm, g (vp (pos z)) ∈ U
  vp_pos : ∀ z ∈ Dm, vp (pos z) = q z.1.1.val.1 (z.1.1.val.2 + z.2 * Complex.I)
  inj : InjOn pos Dm

/-- `|A v|² ≤ ...` for the composition with a multiplication -/
lemma comp_mul (A : ℂ →L[ℝ] ℂ) (c : ℂ) :
    (A.comp ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ)).det =
      A.det * ‖c‖ ^ 2 :=
  by
  have h2 : ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 :=
    by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.sq_norm,
      Complex.normSq_apply]
  rw [← h2]
  exact LinearMap.det_comp _ _

namespace Fol
variable {m : ℕ} {X : Fin m → ℝ} {q : Fin m → ℂ → ℂ} {L : Set (Fin m × ℝ)} {e : ℕ}
  {g : ℂ → ℂ} {κ : ℝ} {U : Set ℂ} {Sg : Type} [TopologicalSpace Sg] [PolishSpace Sg]
  [MeasurableSpace Sg] [BorelSpace Sg] {AS : Measure Sg} (Y : Fol X q L e g κ U Sg AS)

/-- the measure on the leaves -/
def ν (X : Fin m → ℝ) (L : Set (Fin m × ℝ)) (e : ℕ) : Measure (L × Fin e) :=
  ((lm X).comap (↑)).prod Measure.count
/-- the point of the rectangle -/
def pt (z : (L × Fin e) × ℝ) : ℂ := z.1.1.val.2 + z.2 * Complex.I

variable (L e) in
lemma sbl (hL : MeasurableSet L) : StandardBorelSpace (L × Fin e) := by
  have := hL.standardBorel; infer_instance

instance fin_ν : SFinite (ν X L e) := by
  unfold ν
  have : SFinite ((lm X).comap ((↑) : L → Fin m × ℝ)) := inferInstance
  infer_instance

/-- integrals over the leaves -/
lemma int_ν (hL : MeasurableSet L) {F : Fin m × Fin e → ℝ → ℝ≥0∞}
    (hF : ∀ u, Measurable (F u)) (h0 : ∀ a i x, (a, x) ∉ L → F (a, i) x = 0) :
    ∫⁻ ℓ, F (ℓ.1.val.1, ℓ.2) ℓ.1.val.2 ∂(ν X L e) = ∑ a, ∑ i, ∫⁻ x in Ioo 0 (X a), F (a, i) x :=
  by
  classical
  have m1 : Measurable fun u : (Fin m × Fin e) × ℝ => F u.1 u.2 :=
    measurable_from_prod_countable_right hF
  have m2 : Measurable fun ℓ : L × Fin e => F (ℓ.1.val.1, ℓ.2) ℓ.1.val.2 :=
    m1.comp (f := fun ℓ : L × Fin e => (((ℓ.1.val.1, ℓ.2), ℓ.1.val.2) : (Fin m × Fin e) × ℝ))
      (by fun_prop)
  let G : Fin m × ℝ → ℝ≥0∞ := fun ℓ => ∑ i, F (ℓ.1, i) ℓ.2
  have hG : Measurable G :=
    Finset.measurable_fun_sum _ fun i _ =>
      m1.comp (f := fun ℓ : Fin m × ℝ => (((ℓ.1, i), ℓ.2) : (Fin m × Fin e) × ℝ))
        (by fun_prop)
  have e1 : ∫⁻ ℓ, F (ℓ.1.val.1, ℓ.2) ℓ.1.val.2 ∂(ν X L e) = ∫⁻ ℓ : L, G ℓ ∂((lm X).comap (↑)) :=
    by
    rw [ν, lintegral_prod _ m2.aemeasurable]
    refine lintegral_congr fun ℓ => ?_
    rw [lintegral_count, tsum_fintype]
  have h1 := (MeasurableEmbedding.subtypeVal hL).lintegral_map (μ := (lm X).comap (↑)) G
  rw [(MeasurableEmbedding.subtypeVal hL).map_comap, Subtype.range_coe] at h1
  have h2 : L.indicator G = G :=
    by
    refine indicator_eq_self.2 fun ℓ hℓ => ?_
    by_contra h3
    exact hℓ (Finset.sum_eq_zero fun i _ => h0 ℓ.1 i ℓ.2 h3)
  rw [e1, ← h1, ← lintegral_indicator hL, h2, lint_lm hG]
  exact Finset.sum_congr rfl fun a _ => lintegral_finsetSum _ fun i _ => hF (a, i)

/-- integrals over the leaves as integrals over the rectangles -/
lemma int_eq (hL : MeasurableSet L) {f : (Fin m × Fin e) × ℂ → ℝ≥0∞} (hf : Measurable f)
    (h0 : ∀ a i ζ, (a, ζ.re) ∉ L → f ((a, i), ζ) = 0) :
    ∫⁻ z, f ((z.1.1.val.1, z.1.2), pt z) ∂((ν X L e).prod (volume.restrict (Ioo 0 1))) =
      ∑ a, ∑ i, ∫⁻ ζ in Bx (X a), f ((a, i), ζ) :=
  by
  have hm : Measurable fun z : (L × Fin e) × ℝ => f ((z.1.1.val.1, z.1.2), pt z) :=
    hf.comp (by unfold pt; fun_prop)
  let F : Fin m × Fin e → ℝ → ℝ≥0∞ := fun u x =>
    ∫⁻ y in Ioo (0 : ℝ) 1, f (u, (x : ℂ) + y * Complex.I)
  have hF : ∀ u, Measurable (F u) := fun u =>
    by
    have h3 :
      Measurable fun z : ℝ × ℝ =>
        ((u, (z.1 : ℂ) + z.2 * Complex.I) : (Fin m × Fin e) × ℂ) :=
      by fun_prop
    exact (hf.comp h3).lintegral_prod_right' (ν := volume.restrict (Ioo (0 : ℝ) 1))
  have h1 :
    ∫⁻ z, f ((z.1.1.val.1, z.1.2), pt z) ∂((ν X L e).prod (volume.restrict (Ioo 0 1))) =
      ∫⁻ ℓ, F (ℓ.1.val.1, ℓ.2) ℓ.1.val.2 ∂(ν X L e) :=
    lintegral_prod _ hm.aemeasurable
  rw [h1, int_ν hL hF fun a i x hx => ?_]
  · exact
      Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun i _ =>
          box_int (h := fun ζ => f ((a, i), ζ))
            (hf.comp (f := fun ζ : ℂ => (((a, i), ζ) : (Fin m × Fin e) × ℂ)) (by fun_prop))
  · have h4 : ∀ y : ℝ, f ((a, i), (x : ℂ) + y * Complex.I) = 0 := fun y =>
      h0 a i _ (by simpa using hx)
    simp only [F, h4, lintegral_zero]

open scoped Classical in
/-- `q a` on the rectangle, `0` elsewhere -/
def qq (X : Fin m → ℝ) (q : Fin m → ℂ → ℂ) (a : Fin m) (ζ : ℂ) : ℂ :=
  if ζ ∈ Bx (X a) then q a ζ else 0
/-- the derivative of `g ∘ q a` -/
def Df (X : Fin m → ℝ) (q : Fin m → ℂ → ℂ) (g : ℂ → ℂ) (a : Fin m) (ζ : ℂ) : ℂ →L[ℝ] ℂ :=
  (fderiv ℝ g (qq X q a ζ)).comp
    ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (q a) ζ)).restrictScalars ℝ)
/-- its determinant -/
def dt (X : Fin m → ℝ) (q : Fin m → ℂ → ℂ) (g : ℂ → ℂ) (a : Fin m) (ζ : ℂ) : ℝ :=
  (fderiv ℝ g (qq X q a ζ)).det * ‖deriv (q a) ζ‖ ^ 2
/-- the speed -/
def sp (X : Fin m → ℝ) (q : Fin m → ℂ → ℂ) (g : ℂ → ℂ) (a : Fin m) (ζ : ℂ) : ℝ :=
  ‖fderiv ℝ g (qq X q a ζ) (deriv (q a) ζ * Complex.I)‖

lemma Df_det (a : Fin m) (ζ : ℂ) : (Df X q g a ζ).det = dt X q g a ζ := comp_mul _ _

include Y

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma pt_mem {z : (L × Fin e) × ℝ} (hz : z ∈ Y.Dm) : pt z ∈ Bx (X z.1.1.val.1) :=
  ⟨by have h1 : z.1.1.val.2 ∈ Ioo 0 (X z.1.1.val.1) := Y.L_sub z.1.1.property
      simpa [pt] using h1, by simpa [pt] using Y.Dm_sub z hz⟩

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma Gcont : Continuous fun z => g (Y.vp z) := Y.smooth.continuous.comp Y.vp_cont

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma deriv_at {a : Fin m} {ζ : ℂ} (hζ : ζ ∈ Bx (X a)) :
    HasFDerivAt (fun ζ => g (q a ζ)) (Df X q g a ζ) ζ :=
  by
  classical
  have h1 :=
    ((Y.rect.hol a).differentiableAt
          ((isOpen_Bx _).mem_nhds hζ)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ
  rw [Df, show qq X q a ζ = q a ζ from ite_eq_left hζ]
  exact
    ((Y.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt (x := q a ζ)).comp ζ
      h1

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma deriv_ne {a : Fin m} {ζ : ℂ} (hζ : ζ ∈ Bx (X a)) : deriv (q a) ζ ≠ 0 :=
  Koebe.deriv_ne_zero_of_injOn (isOpen_Bx _) (Y.rect.hol a) (Y.rect.inj a) hζ

open scoped Classical in
omit [PolishSpace Sg] [BorelSpace Sg] in
lemma qq_meas (a : Fin m) : Measurable (qq X q a) :=
  (Y.rect.hol a).continuousOn.measurable_piecewise continuousOn_const
    (isOpen_Bx _).measurableSet

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma dg_cont : Continuous (fderiv ℝ g) := Y.smooth.continuous_fderiv (by simp)

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma dt_meas (a : Fin m) : Measurable (dt X q g a) :=
  by
  have h1 : Continuous fun v => (fderiv ℝ g v).det :=
    ContinuousLinearMap.continuous_det.comp Y.dg_cont
  exact (h1.measurable.comp (Y.qq_meas a)).mul ((measurable_deriv (q a)).norm.pow_const 2)

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma sp_meas (a : Fin m) : Measurable (sp X q g a) :=
  by
  have h1 : Continuous fun v : ℂ × ℂ => fderiv ℝ g v.1 v.2 :=
    (Y.dg_cont.comp continuous_fst).clm_apply continuous_snd
  exact
    (h1.measurable.comp
        ((Y.qq_meas a).prodMk ((measurable_deriv (q a)).mul_const Complex.I))).norm

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma qq_pos {z : (L × Fin e) × ℝ} (hz : z ∈ Y.Dm) : qq X q z.1.1.val.1 (pt z) =
    Y.vp (Y.pos z) := by
  classical
  rw [Y.vp_pos z hz]; exact ite_eq_left (Y.pt_mem hz)

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma dt_pos {z : (L × Fin e) × ℝ} (hz : z ∈ Y.Dm) : 0 < dt X q g z.1.1.val.1 (pt z) := by
  rw [dt, Y.qq_pos hz]
  have := (Y.det _ (Y.Dm_U z hz)).1
  have h2 := norm_pos_iff.2 (Y.deriv_ne (Y.pt_mem hz))
  positivity

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma sp_le {z : (L × Fin e) × ℝ} (hz : z ∈ Y.Dm) :
    sp X q g z.1.1.val.1 (pt z) ^ 2 ≤ κ * dt X q g z.1.1.val.1 (pt z) :=
  by
  rw [dt, sp, Y.qq_pos hz]
  have h2 := (Y.det _ (Y.Dm_U z hz)).2
  have h3 :=
    (fderiv ℝ g (Y.vp (Y.pos z))).le_opNorm (deriv (q z.1.1.val.1) (pt z) * Complex.I)
  rw [norm_mul, Complex.norm_I, mul_one] at h3
  calc
    _ ≤ (‖fderiv ℝ g (Y.vp (Y.pos z))‖ * ‖deriv (q z.1.1.val.1) (pt z)‖) ^ 2 := by gcongr
    _ = ‖fderiv ℝ g (Y.vp (Y.pos z))‖ ^ 2 * ‖deriv (q z.1.1.val.1) (pt z)‖ ^ 2 := by ring
    _ ≤ (κ * (fderiv ℝ g (Y.vp (Y.pos z))).det) * ‖deriv (q z.1.1.val.1) (pt z)‖ ^ 2 := by
      gcongr
    _ = _ := by ring

omit Y in
/-- the chart of the leaves -/
def θ (z : (L × Fin e) × ℝ) : (Fin m × Fin e) × ℂ := ((z.1.1.val.1, z.1.2), pt z)

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma θ_emb : MeasurableEmbedding (θ : (L × Fin e) × ℝ → (Fin m × Fin e) × ℂ) := by
  have := sbl L e Y.meas_L
  refine Measurable.measurableEmbedding (by unfold θ pt; fun_prop) ?_
  rintro ⟨⟨⟨⟨a, x⟩, hx⟩, i⟩, y⟩ ⟨⟨⟨⟨a', x'⟩, hx'⟩, i'⟩, y'⟩ h
  simp only [θ, pt, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  have h1 : x = x' := by simpa using congrArg Complex.re h
  have h2 : y = y' := by simpa using congrArg Complex.im h
  subst h1 h2; rfl

omit [PolishSpace Sg] [BorelSpace Sg] in
/-- the area form -/
lemma dtz_meas :
    Measurable fun z : (L × Fin e) × ℝ => ENNReal.ofReal (dt X q g z.1.1.val.1 (pt z)) :=
  by
  have h1 : Measurable fun u : (Fin m × Fin e) × ℂ => dt X q g u.1.1 u.2 :=
    measurable_from_prod_countable_right fun a => Y.dt_meas a.1
  exact (h1.comp Y.θ_emb.measurable).ennreal_ofReal

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma spz_meas :
    Measurable fun z : (L × Fin e) × ℝ => ENNReal.ofReal (sp X q g z.1.1.val.1 (pt z)) :=
  by
  have h1 : Measurable fun u : (Fin m × Fin e) × ℂ => sp X q g u.1.1 u.2 :=
    measurable_from_prod_countable_right fun a => Y.sp_meas a.1
  exact (h1.comp Y.θ_emb.measurable).ennreal_ofReal

lemma img_meas {Dom : Set ((L × Fin e) × ℝ)} (hD : MeasurableSet Dom) (hDm : Dom ⊆ Y.Dm) :
    MeasurableSet (Y.pos '' Dom) :=
  by
  have := sbl L e Y.meas_L
  exact hD.image_of_measurable_injOn Y.meas_pos (Y.inj.mono hDm)

/-- change of variables on a set where `G` is injective -/
lemma area₀ {Dom : Set ((L × Fin e) × ℝ)} (hD : MeasurableSet Dom) (hDm : Dom ⊆ Y.Dm)
    {A : Set Sg} (hA : MeasurableSet A) (hi : InjOn (fun z => g (Y.vp z)) A) :
    AS (A ∩ Y.pos '' Dom) =
      ∫⁻ z in Dom ∩ Y.pos ⁻¹' A,
        ENNReal.ofReal
          (dt X q g z.1.1.val.1 (pt z)) ∂((ν X L e).prod (volume.restrict (Ioo 0 1))) :=
  by
  classical
  set G : Sg → ℂ := fun z => g (Y.vp z) with hG
  have hM := Y.img_meas hD hDm
  set B := Dom ∩ Y.pos ⁻¹' A
  have hB : MeasurableSet B := hD.inter (Y.meas_pos hA)
  have hBD : B ⊆ Y.Dm := inter_subset_left.trans hDm
  have eB : A ∩ Y.pos '' Dom = Y.pos '' B :=
    by
    ext x; constructor
    · rintro ⟨h1, z, h2, rfl⟩; exact ⟨z, ⟨h2, h1⟩, rfl⟩
    · rintro ⟨z, ⟨h2, h1⟩, rfl⟩; exact ⟨h1, z, h2, rfl⟩
  have hiB : InjOn G (Y.pos '' B) := hi.mono (by rw [← eB]; exact inter_subset_left)
  have hPB := Y.img_meas hB hBD
  have hGB : MeasurableSet (G '' (Y.pos '' B)) :=
    hPB.image_of_continuousOn_injOn Y.Gcont.continuousOn hiB
  have hGU : G '' (Y.pos '' B) ⊆ U := by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact Y.Dm_U z (hBD hz)
  have h1 : AS (Y.pos '' B) = volume (G '' (Y.pos '' B)) :=
    by
    rw [Y.AS_eq _ hPB]
    have :
      ∀ y,
        (((Y.pos '' B) ∩ G ⁻¹' { y }).encard : ℝ≥0∞) = (G '' (Y.pos '' B)).indicator 1 y :=
      fun y => by
      by_cases hy : y ∈ G '' (Y.pos '' B)
      · obtain ⟨x, hx, rfl⟩ := id hy
        have h2 : (Y.pos '' B) ∩ G ⁻¹' {G x} = { x } :=
          by
          ext z; constructor
          · rintro ⟨h3, h4⟩; exact hiB h3 hx h4
          · rintro rfl; exact ⟨hx, rfl⟩
        rw [h2, indicator_of_mem hy]; simp
      · have h2 : (Y.pos '' B) ∩ G ⁻¹' { y } = ∅ :=
          eq_empty_of_forall_notMem fun z hz => hy ⟨z, hz.1, hz.2⟩
        rw [h2, indicator_of_notMem hy]; simp
    rw [lintegral_congr this, lintegral_indicator_one hGB, Measure.restrict_apply hGB,
      inter_eq_left.2 hGU]
  rw [eB, h1]
  let C : Set ((Fin m × Fin e) × ℂ) := θ '' B
  have hC : MeasurableSet C := Y.θ_emb.measurableSet_image.2 hB
  let T : Fin m → Fin e → Set ℂ := fun a i => {ζ | ((a, i), ζ) ∈ C}
  have hT : ∀ a i, MeasurableSet (T a i) := fun a i => hC.preimage measurable_prodMk_left
  have hTs : ∀ a i, ∀ ζ ∈ T a i, ∃ z ∈ B, z.1.1.val.1 = a ∧ z.1.2 = i ∧ pt z = ζ :=
    by
    rintro a i ζ ⟨z, hz, e⟩
    simp only [θ, Prod.mk.injEq] at e
    exact ⟨z, hz, e.1.1, e.1.2, e.2⟩
  have hTB : ∀ a i, T a i ⊆ Bx (X a) := fun a i ζ hζ => by
    obtain ⟨z, hz, rfl, rfl, rfl⟩ := hTs a i ζ hζ; exact Y.pt_mem (hBD hz)
  have hgq : ∀ z ∈ B, g (q z.1.1.val.1 (pt z)) = G (Y.pos z) := fun z hz => by
    rw [hG]
    simp only; rw [Y.vp_pos z (hBD hz)]; rfl
  have hinj :
    ∀ z ∈ B, ∀ z' ∈ B, g (q z.1.1.val.1 (pt z)) = g (q z'.1.1.val.1 (pt z')) → z = z' :=
    fun z hz z' hz' h2 => by
    rw [hgq z hz, hgq z' hz'] at h2
    exact Y.inj (hBD hz) (hBD hz') (hiB ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩ h2)
  have e2 : G '' (Y.pos '' B) = ⋃ u : Fin m × Fin e, (fun ζ => g (q u.1 ζ)) '' T u.1 u.2 :=
    by
    ext y; simp only [mem_iUnion]; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨(z.1.1.val.1, z.1.2), pt z, ⟨z, hz, rfl⟩, hgq z hz⟩
    · rintro ⟨u, ζ, hζ, rfl⟩
      obtain ⟨z, hz, h2, -, rfl⟩ := hTs _ _ ζ hζ
      exact ⟨_, ⟨z, hz, rfl⟩, by rw [← h2]; exact (hgq z hz).symm⟩
  have hTi : ∀ a i, InjOn (fun ζ => g (q a ζ)) (T a i) := fun a i ζ hζ ζ' hζ' h2 =>
    by
    obtain ⟨z, hz, h3, h4, rfl⟩ := hTs _ _ ζ hζ;
    obtain ⟨z', hz', h3', h4', rfl⟩ := hTs _ _ ζ' hζ'
    simp only at h2
    rw [hinj z hz z' hz' (by rw [h3, h3']; exact h2)]
  have hTd :
    ∀ a i, ∀ ζ ∈ T a i, HasFDerivWithinAt (fun ζ => g (q a ζ)) (Df X q g a ζ) (T a i) ζ :=
    fun a i ζ hζ => (Y.deriv_at (hTB a i hζ)).hasFDerivWithinAt
  have hdj :
    Pairwise (Disjoint on fun u : Fin m × Fin e => (fun ζ => g (q u.1 ζ)) '' T u.1 u.2) :=
    fun u u' huu => by
    refine disjoint_left.2 ?_
    rintro _ ⟨ζ, hζ, rfl⟩ ⟨ζ', hζ', h2⟩
    obtain ⟨z, hz, h3, h4, rfl⟩ := hTs _ _ ζ hζ;
    obtain ⟨z', hz', h3', h4', rfl⟩ := hTs _ _ ζ' hζ'
    have := hinj z hz z' hz' (by rw [h3, h3']; exact h2.symm)
    subst this
    exact huu (Prod.ext (h3.symm.trans h3') (h4.symm.trans h4'))
  rw [e2,
    measure_iUnion hdj fun u =>
      measurable_image_of_fderivWithin (hT u.1 u.2) (hTd u.1 u.2) (hTi u.1 u.2),
    tsum_fintype, Fintype.sum_prod_type]
  have hf : Measurable (C.indicator fun u => ENNReal.ofReal (dt X q g u.1.1 u.2)) :=
    Measurable.indicator
      (Measurable.ennreal_ofReal
        (measurable_from_prod_countable_right fun a => Y.dt_meas a.1))
      hC
  have h3 :=
    int_eq (X := X) Y.meas_L hf fun a i ζ h4 =>
      indicator_of_notMem
        (fun h5 => by
          obtain ⟨z, hz, rfl, rfl, rfl⟩ := hTs a i ζ h5
          exact h4 (by simp [pt]))
        _
  rw [← lintegral_indicator hB]
  refine Eq.trans ?_ (h3.symm.trans (lintegral_congr fun z => ?_))
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume (hT a i) (hTd a i) (hTi a i), ←
      lintegral_indicator (hT a i), ← lintegral_indicator (isOpen_Bx _).measurableSet]
    refine lintegral_congr fun ζ => ?_
    by_cases hζ : ζ ∈ T a i
    · rw [indicator_of_mem hζ, indicator_of_mem (hTB a i hζ),
        indicator_of_mem (show ((a, i), ζ) ∈ C from hζ), Df_det]
      obtain ⟨z, hz, rfl, rfl, rfl⟩ := hTs a i ζ hζ
      rw [abs_of_pos (Y.dt_pos (hBD hz))]
    · rw [indicator_of_notMem hζ]
      by_cases h4 : ζ ∈ Bx (X a)
      · rw [indicator_of_mem h4, indicator_of_notMem (show ((a, i), ζ) ∉ C from hζ)]
      · rw [indicator_of_notMem h4]
  · change C.indicator _ (θ z) = _
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz, indicator_of_mem (show θ z ∈ C from ⟨z, hz, rfl⟩)]; rfl
    · rw [indicator_of_notMem hz,
        indicator_of_notMem fun h => hz (Y.θ_emb.injective.mem_set_image.1 h)]

/-- **The area formula for the lifted leaves** -/
theorem area {Dom : Set ((L × Fin e) × ℝ)} (hD : MeasurableSet Dom) (hDm : Dom ⊆ Y.Dm)
    {A : Set Sg} (hA : MeasurableSet A) :
    AS (A ∩ Y.pos '' Dom) =
      ∫⁻ z in Dom ∩ Y.pos ⁻¹' A,
        ENNReal.ofReal
          (dt X q g z.1.1.val.1 (pt z)) ∂((ν X L e).prod (volume.restrict (Ioo 0 1))) :=
  by
  obtain ⟨C, c1, c2, c3, c4⟩ :=
    Surf.exists_pieces (G := fun z => g (Y.vp z))
      (fun x => by
        obtain ⟨ε, h1, h2⟩ := Y.loc x
        exact ⟨ε.source, ε.open_source.mem_nhds h1, by rw [h2]; exact ε.injOn⟩)
  have h1 : A ∩ Y.pos '' Dom = ⋃ j, (A ∩ C j) ∩ Y.pos '' Dom := by
    rw [← iUnion_inter, ← inter_iUnion, c3, inter_univ]
  have h2 : Dom ∩ Y.pos ⁻¹' A = ⋃ j, Dom ∩ Y.pos ⁻¹' (A ∩ C j) := by
    rw [← inter_iUnion, ← preimage_iUnion, ← inter_iUnion, c3, inter_univ]
  have hd : Pairwise (Disjoint on fun j => A ∩ C j) := fun i j hij =>
    (c2 hij).mono inter_subset_right inter_subset_right
  rw [h1, h2,
    measure_iUnion (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left)
      fun j => (hA.inter (c1 j)).inter (Y.img_meas hD hDm),
    lintegral_iUnion (fun j => hD.inter (Y.meas_pos (hA.inter (c1 j)))) fun i j hij =>
      ((hd hij).preimage _).mono inter_subset_right inter_subset_right]
  exact
    tsum_congr fun j => Y.area₀ hD hDm (hA.inter (c1 j)) ((c4 j).mono inter_subset_right)

/-- integrals over the union of leaves -/
theorem int_img {Dom : Set ((L × Fin e) × ℝ)} (hD : MeasurableSet Dom) (hDm : Dom ⊆ Y.Dm)
    {f : Sg → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in Y.pos '' Dom, f x ∂AS =
      ∫⁻ z in Dom,
        f (Y.pos z) *
          ENNReal.ofReal
            (dt X q g z.1.1.val.1 (pt z)) ∂((ν X L e).prod (volume.restrict (Ioo 0 1))) :=
  by
  have h1 :
    AS.restrict (Y.pos '' Dom) =
      ((((ν X L e).prod (volume.restrict (Ioo 0 1))).restrict Dom).withDensity fun z =>
            ENNReal.ofReal (dt X q g z.1.1.val.1 (pt z))).map
        Y.pos :=
    by
    refine Measure.ext fun A hA => ?_
    rw [Measure.restrict_apply hA, Y.area hD hDm hA, Measure.map_apply Y.meas_pos hA,
      withDensity_apply _ (Y.meas_pos hA), Measure.restrict_restrict (Y.meas_pos hA),
      inter_comm]
  rw [h1, lintegral_map hf Y.meas_pos,
    lintegral_withDensity_eq_lintegral_mul _ Y.dtz_meas (g := fun z => f (Y.pos z))
      (hf.comp Y.meas_pos)]
  exact lintegral_congr fun z => mul_comm _ _

open scoped Classical in
/-- **The flow of the lifted leaves** -/
def flow (hκ : 0 ≤ κ) : Walks.Flow (ν X L e) AS (ENNReal.ofReal κ)
    where
  pos := Y.pos
  speed := Y.Dm.indicator fun z => ENNReal.ofReal (sp X q g z.1.1.val.1 (pt z))
  pos_meas := Y.meas_pos
  speed_meas := Y.spz_meas.indicator Y.meas_Dm
  area_le A
    hA :=
    by
    have h1 :
      ∀ z,
        (Y.pos ⁻¹' A).indicator
            (fun z =>
              (Y.Dm.indicator (fun z => ENNReal.ofReal (sp X q g z.1.1.val.1 (pt z))) z) ^ 2)
            z ≤
          (Y.Dm ∩ Y.pos ⁻¹' A).indicator
            (fun z => ENNReal.ofReal κ * ENNReal.ofReal (dt X q g z.1.1.val.1 (pt z))) z :=
      fun z => by
      by_cases hz : z ∈ Y.Dm
      · by_cases hz' : z ∈ Y.pos ⁻¹' A
        · rw [indicator_of_mem hz', indicator_of_mem hz,
            indicator_of_mem (show z ∈ Y.Dm ∩ Y.pos ⁻¹' A from ⟨hz, hz'⟩), ←
            ENNReal.ofReal_mul hκ, ← ENNReal.ofReal_pow (by unfold sp; positivity)]
          exact ENNReal.ofReal_le_ofReal (Y.sp_le hz)
        · rw [indicator_of_notMem hz']; exact zero_le
      · by_cases hz' : z ∈ Y.pos ⁻¹' A
        · rw [indicator_of_mem hz', indicator_of_notMem hz]; simp
        · rw [indicator_of_notMem hz']; exact zero_le
    rw [← lintegral_indicator (Y.meas_pos hA)]
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_indicator (Y.meas_Dm.inter (Y.meas_pos hA)),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← Y.area Y.meas_Dm subset_rfl hA]
    gcongr; exact inter_subset_left

end Fol
end MLC.SCov
