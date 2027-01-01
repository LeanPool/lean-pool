/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverQ

/-!
# Foliations by parts of rectangles

GENERATED from `SurfaceCoverQ.lean` by `notes-review/tests/count/gen_fol.py`; the script lists the
changes. `FolO` generalizes `SCov.Fol`: the maps `q a` are given on open sets `O a ⊆ Bx (X a)`
only
(for the lifted leaves: the part below the height where the lift ends), and `g` is continuous on
the plane but differentiable only on an open set `V` that contains the leaves. `FolO.of` is the
old case, `O a = Bx (X a)`, `V = ℂ`.
-/

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped ENNReal

noncomputable section
namespace MLC.Ct
open Surf (meas_app Bx isOpen_Bx Lv lm lint_lm box_int Rects)
open SCov (comp_mul)
open SCov.Fol (ν pt sbl fin_ν int_ν int_eq θ)

/--
Disjoint lifts to a surface `Sg` of parts of the leaves of finitely many rectangles; see `SCov.Fol`.
-/
structure FolO {m : ℕ} (X : Fin m → ℝ) (O : Fin m → Set ℂ) (q : Fin m → ℂ → ℂ)
    (L : Set (Fin m × ℝ)) (e : ℕ) (g : ℂ → ℂ) (κ : ℝ) (U : Set ℂ) (Sg : Type)
    [TopologicalSpace Sg] [MeasurableSpace Sg] (AS : Measure Sg) where
  O_open : ∀ a, IsOpen (O a)
  O_sub : ∀ a, O a ⊆ Bx (X a)
  hol : ∀ a, DifferentiableOn ℂ (q a) (O a)
  injq : ∀ a, InjOn (q a) (O a)
  disj : ∀ a b, a ≠ b → Disjoint (q a '' O a) (q b '' O b)
  /-- `g` is differentiable here -/
  V : Set ℂ
  V_open : IsOpen V
  maps : ∀ a, MapsTo (q a) (O a) V
  cont : Continuous g
  smooth : DifferentiableOn ℝ g V
  meas_L : MeasurableSet L
  /-- The projection to the intermediate plane in the surface factorization. -/
  vp : Sg → ℂ
  vp_cont : Continuous vp
  loc : IsLocalHomeomorph fun z => g (vp z)
  det :
    ∀ z,
      g (vp z) ∈ U →
        0 < (fderiv ℝ g (vp z)).det ∧ ‖fderiv ℝ g (vp z)‖ ^ 2 ≤ κ * (fderiv ℝ g (vp z)).det
  AS_eq :
    ∀ S,
      MeasurableSet S →
        AS S = ∫⁻ y in U, ((S ∩ (fun z => g (vp z)) ⁻¹' { y }).encard : ℝ≥0∞)
  /-- The parameter pairs at which the disjoint leaf lifts are defined. -/
  Dm : Set ((L × Fin e) × ℝ)
  meas_Dm : MeasurableSet Dm
  /-- The position on the surface of a lifted leaf at a parameter pair. -/
  pos : (L × Fin e) × ℝ → Sg
  meas_pos : Measurable pos
  Dm_sub : ∀ z ∈ Dm, pt z ∈ O z.1.1.val.1
  Dm_U : ∀ z ∈ Dm, g (vp (pos z)) ∈ U
  vp_pos : ∀ z ∈ Dm, vp (pos z) = q z.1.1.val.1 (z.1.1.val.2 + z.2 * Complex.I)
  inj : InjOn pos Dm

namespace FolO
variable {m : ℕ} {X : Fin m → ℝ} {O : Fin m → Set ℂ} {q : Fin m → ℂ → ℂ}
  {L : Set (Fin m × ℝ)} {e : ℕ} {g : ℂ → ℂ} {κ : ℝ} {U : Set ℂ} {Sg : Type}
  [TopologicalSpace Sg] [PolishSpace Sg] [MeasurableSpace Sg] [BorelSpace Sg]
  {AS : Measure Sg} (Y : FolO X O q L e g κ U Sg AS)

open scoped Classical in
/-- `q a` on the rectangle, `0` elsewhere -/
def qq (O : Fin m → Set ℂ) (q : Fin m → ℂ → ℂ) (a : Fin m) (ζ : ℂ) : ℂ :=
  if ζ ∈ O a then q a ζ else 0
/-- the derivative of `g ∘ q a` -/
def Df (O : Fin m → Set ℂ) (q : Fin m → ℂ → ℂ) (g : ℂ → ℂ) (a : Fin m) (ζ : ℂ) :
    ℂ →L[ℝ] ℂ :=
  (fderiv ℝ g (qq O q a ζ)).comp
    ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (q a) ζ)).restrictScalars ℝ)
/-- its determinant -/
def dt (O : Fin m → Set ℂ) (q : Fin m → ℂ → ℂ) (g : ℂ → ℂ) (a : Fin m) (ζ : ℂ) : ℝ :=
  (fderiv ℝ g (qq O q a ζ)).det * ‖deriv (q a) ζ‖ ^ 2
/-- the speed -/
def sp (O : Fin m → Set ℂ) (q : Fin m → ℂ → ℂ) (g : ℂ → ℂ) (a : Fin m) (ζ : ℂ) : ℝ :=
  ‖fderiv ℝ g (qq O q a ζ) (deriv (q a) ζ * Complex.I)‖

lemma Df_det (a : Fin m) (ζ : ℂ) : (Df O q g a ζ).det = dt O q g a ζ := comp_mul _ _

include Y

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma pt_mem {z : (L × Fin e) × ℝ} (hz : z ∈ Y.Dm) : pt z ∈ O z.1.1.val.1 := Y.Dm_sub z hz

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma Gcont : Continuous fun z => g (Y.vp z) := Y.cont.comp Y.vp_cont

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma deriv_at {a : Fin m} {ζ : ℂ} (hζ : ζ ∈ O a) :
    HasFDerivAt (fun ζ => g (q a ζ)) (Df O q g a ζ) ζ :=
  by
  classical
  have h1 :=
    ((Y.hol a).differentiableAt
          ((Y.O_open a).mem_nhds hζ)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ
  rw [Df, show qq O q a ζ = q a ζ from ite_eq_left hζ]
  exact
    ((Y.smooth.differentiableAt (Y.V_open.mem_nhds (Y.maps a hζ))).hasFDerivAt (x :=
          q a ζ)).comp
      ζ h1

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma deriv_ne {a : Fin m} {ζ : ℂ} (hζ : ζ ∈ O a) : deriv (q a) ζ ≠ 0 :=
  Koebe.deriv_ne_zero_of_injOn (Y.O_open a) (Y.hol a) (Y.injq a) hζ

open scoped Classical in
omit [PolishSpace Sg] [BorelSpace Sg] in
lemma qq_meas (a : Fin m) : Measurable (qq O q a) :=
  (Y.hol a).continuousOn.measurable_piecewise continuousOn_const (Y.O_open a).measurableSet

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma dt_meas (a : Fin m) : Measurable (dt O q g a) :=
  by
  have h1 : Measurable fun v => (fderiv ℝ g v).det :=
    ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ g)
  exact (h1.comp (Y.qq_meas a)).mul ((measurable_deriv (q a)).norm.pow_const 2)

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma sp_meas (a : Fin m) : Measurable (sp O q g a) := by
  have h1 : Measurable fun v : ℂ × ℂ => fderiv ℝ g v.1 v.2 := meas_app g
  exact (h1.comp ((Y.qq_meas a).prodMk ((measurable_deriv (q a)).mul_const Complex.I))).norm

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma qq_pos {z : (L × Fin e) × ℝ} (hz : z ∈ Y.Dm) : qq O q z.1.1.val.1 (pt z) =
    Y.vp (Y.pos z) := by
  classical
  rw [Y.vp_pos z hz]; exact ite_eq_left (Y.pt_mem hz)

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma dt_pos {z : (L × Fin e) × ℝ} (hz : z ∈ Y.Dm) : 0 < dt O q g z.1.1.val.1 (pt z) := by
  rw [dt, Y.qq_pos hz]
  have := (Y.det _ (Y.Dm_U z hz)).1
  have h2 := norm_pos_iff.2 (Y.deriv_ne (Y.pt_mem hz))
  positivity

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma sp_le {z : (L × Fin e) × ℝ} (hz : z ∈ Y.Dm) :
    sp O q g z.1.1.val.1 (pt z) ^ 2 ≤ κ * dt O q g z.1.1.val.1 (pt z) :=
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
    Measurable fun z : (L × Fin e) × ℝ => ENNReal.ofReal (dt O q g z.1.1.val.1 (pt z)) :=
  by
  have h1 : Measurable fun u : (Fin m × Fin e) × ℂ => dt O q g u.1.1 u.2 :=
    measurable_from_prod_countable_right fun a => Y.dt_meas a.1
  exact (h1.comp Y.θ_emb.measurable).ennreal_ofReal

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma spz_meas :
    Measurable fun z : (L × Fin e) × ℝ => ENNReal.ofReal (sp O q g z.1.1.val.1 (pt z)) :=
  by
  have h1 : Measurable fun u : (Fin m × Fin e) × ℂ => sp O q g u.1.1 u.2 :=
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
          (dt O q g z.1.1.val.1 (pt z)) ∂((ν X L e).prod (volume.restrict (Ioo 0 1))) :=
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
  have hTB : ∀ a i, T a i ⊆ O a := fun a i ζ hζ => by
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
    ∀ a i, ∀ ζ ∈ T a i, HasFDerivWithinAt (fun ζ => g (q a ζ)) (Df O q g a ζ) (T a i) ζ :=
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
  have hf : Measurable (C.indicator fun u => ENNReal.ofReal (dt O q g u.1.1 u.2)) :=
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
    · rw [indicator_of_mem hζ, indicator_of_mem (Y.O_sub a (hTB a i hζ)),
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
          (dt O q g z.1.1.val.1 (pt z)) ∂((ν X L e).prod (volume.restrict (Ioo 0 1))) :=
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
            (dt O q g z.1.1.val.1 (pt z)) ∂((ν X L e).prod (volume.restrict (Ioo 0 1))) :=
  by
  have h1 :
    AS.restrict (Y.pos '' Dom) =
      ((((ν X L e).prod (volume.restrict (Ioo 0 1))).restrict Dom).withDensity fun z =>
            ENNReal.ofReal (dt O q g z.1.1.val.1 (pt z))).map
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
  speed := Y.Dm.indicator fun z => ENNReal.ofReal (sp O q g z.1.1.val.1 (pt z))
  pos_meas := Y.meas_pos
  speed_meas := Y.spz_meas.indicator Y.meas_Dm
  area_le A
    hA :=
    by
    have h1 :
      ∀ z,
        (Y.pos ⁻¹' A).indicator
            (fun z =>
              (Y.Dm.indicator (fun z => ENNReal.ofReal (sp O q g z.1.1.val.1 (pt z))) z) ^ 2)
            z ≤
          (Y.Dm ∩ Y.pos ⁻¹' A).indicator
            (fun z => ENNReal.ofReal κ * ENNReal.ofReal (dt O q g z.1.1.val.1 (pt z))) z :=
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

end FolO
end MLC.Ct
