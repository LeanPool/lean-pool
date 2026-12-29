/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtN
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverR

/-!
# Potential and area formula for foliations by parts of rectangles

GENERATED from `SurfaceCoverR.lean` by `notes-review/tests/count/gen_fol.py`. At the end:
`FolO.of`, the old `SCov.Fol` as a special case.
-/

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped ENNReal

noncomputable section
namespace MLC.Ct
open Surf (Bx isOpen_Bx Lv lm lint_lm box_int Rects)
open SCov (det2 inv_re det_grad)
open SCov.Fol (ν pt sbl fin_ν int_ν int_eq θ ν_le pairs_le)

namespace FolO
variable {m : ℕ} {X : Fin m → ℝ} {O : Fin m → Set ℂ} {q : Fin m → ℂ → ℂ}
  {L : Set (Fin m × ℝ)} {e : ℕ} {g : ℂ → ℂ} {κ : ℝ} {U : Set ℂ} {Sg : Type}
  [TopologicalSpace Sg] [PolishSpace Sg] [MeasurableSpace Sg] [BorelSpace Sg]
  {AS : Measure Sg} (Y : FolO X O q L e g κ U Sg AS)

/-- `|∇x|` as a function of the point of the plane, in the rectangle `a` -/
def rr (O : Fin m → Set ℂ) (q : Fin m → ℂ → ℂ) (g : ℂ → ℂ) (a : Fin m) : ℂ → ℝ≥0∞ :=
  extend (fun ζ : O a => q a ζ) (fun ζ => ENNReal.ofReal (sp O q g a ζ / dt O q g a ζ)) 0

/-- `|∇x|` on all leaves -/
def WW (z : Sg) : ℝ≥0∞ := ∑ a, rr O q g a (Y.vp z)

include Y
omit [PolishSpace Sg] [BorelSpace Sg] in
lemma emb_q (a : Fin m) : MeasurableEmbedding fun ζ : O a => q a ζ :=
  by
  have := (Y.O_open a).measurableSet.standardBorel
  exact
    (continuousOn_iff_continuous_domRestrict.1
          (Y.hol a).continuousOn).measurable.measurableEmbedding
      (injOn_iff_injective.1 (Y.injq a))

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma rr_meas (a : Fin m) : Measurable (rr O q g a) :=
  (Y.emb_q a).measurable_extend
    ((((Y.sp_meas a).div (Y.dt_meas a)).ennreal_ofReal).comp measurable_subtypeVal)
    measurable_zero

omit [PolishSpace Sg] in
lemma WW_meas : Measurable Y.WW :=
  Finset.measurable_fun_sum _ fun a _ => (Y.rr_meas a).comp Y.vp_cont.measurable

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma WW_pos {z : (L × Fin e) × ℝ} (hz : z ∈ Y.Dm) :
    Y.WW (Y.pos z) =
      ENNReal.ofReal (sp O q g z.1.1.val.1 (pt z) / dt O q g z.1.1.val.1 (pt z)) :=
  by
  have hB := Y.pt_mem hz
  rw [WW, Finset.sum_eq_single z.1.1.val.1]
  · rw [Y.vp_pos z hz]
    exact
      (Y.emb_q _).injective.extend_apply
        (fun ζ : O z.1.1.val.1 =>
          ENNReal.ofReal (sp O q g z.1.1.val.1 ζ / dt O q g z.1.1.val.1 ζ))
        0 ⟨pt z, hB⟩
  · intro b _ hb
    refine extend_apply' _ _ _ ?_
    rintro ⟨ζ, hζ⟩
    refine disjoint_left.1 (Y.disj _ _ hb) ⟨ζ, ζ.property, rfl⟩ ⟨pt z, hB, ?_⟩
    rw [show q b ζ = _ from hζ, Y.vp_pos z hz]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- the part of the domain over a set of leaves -/
def DL (L₁ : Set (L × Fin e)) : Set ((L × Fin e) × ℝ) := {z | z ∈ Y.Dm ∧ z.1 ∈ L₁}

/-- the potential -/
def grad (L₁ : Set (L × Fin e)) : Sg → ℝ≥0∞ := (Y.pos '' Y.DL L₁).indicator Y.WW

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma DL_meas {L₁ : Set (L × Fin e)} (h : MeasurableSet L₁) : MeasurableSet (Y.DL L₁) :=
  Y.meas_Dm.inter (h.preimage measurable_fst)
omit [PolishSpace Sg] [BorelSpace Sg] in
lemma DL_sub {L₁ : Set (L × Fin e)} : Y.DL L₁ ⊆ Y.Dm := fun _ h => h.1

lemma grad_meas {L₁ : Set (L × Fin e)} (h : MeasurableSet L₁) : Measurable (Y.grad L₁) :=
  Y.WW_meas.indicator (Y.img_meas (Y.DL_meas h) Y.DL_sub)

/-- **The energy of the potential** -/
theorem grad_energy {L₁ : Set (L × Fin e)} (h : MeasurableSet L₁) :
    ∫⁻ z, Y.grad L₁ z ^ 2 ∂AS ≤ ENNReal.ofReal κ * ν X L e L₁ :=
  by
  classical
  have h1 : ∀ z, Y.grad L₁ z ^ 2 = (Y.pos '' Y.DL L₁).indicator (fun z => Y.WW z ^ 2) z :=
    fun z => by
    by_cases hz : z ∈ Y.pos '' Y.DL L₁
    · rw [grad, indicator_of_mem hz, indicator_of_mem hz]
    · rw [grad, indicator_of_notMem hz, indicator_of_notMem hz]; simp
  rw [lintegral_congr h1, lintegral_indicator (Y.img_meas (Y.DL_meas h) Y.DL_sub),
    Y.int_img (Y.DL_meas h) Y.DL_sub (Y.WW_meas.pow_const 2)]
  have h2 :
    ∀ z ∈ Y.DL L₁,
      Y.WW (Y.pos z) ^ 2 * ENNReal.ofReal (dt O q g z.1.1.val.1 (pt z)) ≤ ENNReal.ofReal κ :=
    fun z hz => by
    have h3 := Y.dt_pos hz.1
    have h4 : 0 ≤ sp O q g z.1.1.val.1 (pt z) := norm_nonneg _
    rw [Y.WW_pos hz.1, ← ENNReal.ofReal_pow (by positivity), ←
      ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [Y.sp_le hz.1]
  refine (setLIntegral_mono' (Y.DL_meas h) h2).trans ?_
  rw [setLIntegral_const]
  gcongr
  calc
    _ ≤ ((ν X L e).prod (volume.restrict (Ioo (0 : ℝ) 1))) (L₁ ×ˢ univ) :=
      measure_mono fun z (hz : z ∈ Y.DL L₁) => ⟨hz.2, mem_univ _⟩
    _ = _ := by rw [Measure.prod_prod]; simp

/-! ## 30. The area formula for two families -/

omit Y in
/-- the inverse of `q a` -/
def iq (O : Fin m → Set ℂ) (q : Fin m → ℂ → ℂ) (a : Fin m) : ℂ → ℂ := invFunOn (q a) (O a)

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma iq_q {a : Fin m} {ζ : ℂ} (hζ : ζ ∈ O a) : iq O q a (q a ζ) = ζ :=
  (Y.injq a).leftInvOn_invFunOn hζ

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma q_nhds {a : Fin m} {ζ : ℂ} (hζ : ζ ∈ O a) : map (q a) (𝓝 ζ) = 𝓝 (q a ζ) := by
  have h1 := ((Y.hol a).analyticAt ((Y.O_open a).mem_nhds hζ)).hasStrictDerivAt
  exact h1.map_nhds_eq (Y.deriv_ne hζ)

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma iq_cont {a : Fin m} {ζ : ℂ} (hζ : ζ ∈ O a) : ContinuousAt (iq O q a) (q a ζ) :=
  by
  intro N hN
  rw [Y.iq_q hζ] at hN
  have h1 : q a '' (N ∩ O a) ∈ 𝓝 (q a ζ) := by rw [← Y.q_nhds hζ]; exact image_mem_map (inter_mem
      hN ((Y.O_open a).mem_nhds hζ))
  refine mem_map.2 (mem_of_superset h1 ?_)
  rintro _ ⟨w, ⟨h2, h3⟩, rfl⟩
  change iq O q a (q a w) ∈ N
  rw [Y.iq_q h3]; exact h2

omit [PolishSpace Sg] [BorelSpace Sg] in
/-- the derivative of a coordinate along a local inverse of `G` -/
lemma coord_deriv {s : ℂ → Sg} {u : ℂ} (hs : ContinuousAt s u)
    (hG : ∀ᶠ v in 𝓝 u, g (Y.vp (s v)) = v) {z : (L × Fin e) × ℝ} (hz : z ∈ Y.Dm)
    (he : s u = Y.pos z) :
    ∃ B : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun v => iq O q z.1.1.val.1 (Y.vp (s v))) B u ∧
        ∀ v, Df O q g z.1.1.val.1 (pt z) (B v) = v :=
  by
  have hB := Y.pt_mem hz
  have e1 : Y.vp (s u) = q z.1.1.val.1 (pt z) := by rw [he, Y.vp_pos z hz]; rfl
  have hc : ContinuousAt (fun v => Y.vp (s v)) u := Y.vp_cont.continuousAt.comp hs
  obtain ⟨E, hE⟩ :=
    PlanarPairs.det_ne_equiv (A := Df O q g z.1.1.val.1 (pt z))
      (by rw [Df_det]; exact (Y.dt_pos hz).ne')
  refine ⟨E.symm, ?_, fun v => by rw [← hE]; exact E.apply_symm_apply v⟩
  refine HasFDerivAt.of_local_left_inverse (f := fun ζ => g (q z.1.1.val.1 ζ)) ?_ ?_ ?_
  · refine ContinuousAt.comp (g := iq O q z.1.1.val.1) ?_ hc
    rw [e1]; exact Y.iq_cont hB
  · rw [hE]
    change HasFDerivAt _ _ (iq O q z.1.1.val.1 (Y.vp (s u)))
    rw [e1, Y.iq_q hB]; exact Y.deriv_at hB
  · have h1 : q z.1.1.val.1 '' O z.1.1.val.1 ∈ 𝓝 (Y.vp (s u)) := by
      rw [e1, ← Y.q_nhds hB]; exact image_mem_map ((Y.O_open _).mem_nhds hB)
    filter_upwards [hc.eventually_mem h1, hG] with v h2 h3
    obtain ⟨ζ, h4, h5⟩ := h2
    show g (q _ (iq O q _ (Y.vp (s v)))) = v
    rw [← h5, Y.iq_q h4, h5, h3]

/-- the integral over an image under `G` -/
lemma push_int {S : Set Sg} (hS : MeasurableSet S) (hi : InjOn (fun z => g (Y.vp z)) S)
    (hU : ∀ z ∈ S, g (Y.vp z) ∈ U) {φ : Sg → ℝ≥0∞} (hφ : Measurable φ) {k : ℂ → ℝ≥0∞}
    (hk : ∀ z ∈ S, k (g (Y.vp z)) ≤ φ z) :
    ∫⁻ u in (fun z => g (Y.vp z)) '' S, k u ≤ ∫⁻ z in S, φ z ∂AS :=
  by
  classical
  set G : Sg → ℂ := fun z => g (Y.vp z)
  have hGm : Measurable G := Y.Gcont.measurable
  have hGS : MeasurableSet (G '' S) :=
    hS.image_of_continuousOn_injOn Y.Gcont.continuousOn hi
  have := hS.standardBorel
  have hE : MeasurableEmbedding fun z : S => G z :=
    (hGm.comp measurable_subtypeVal).measurableEmbedding (injOn_iff_injective.1 hi)
  let ψ : ℂ → ℝ≥0∞ := extend (fun z : S => G z) (fun z => φ z) 0
  have hψ : Measurable ψ :=
    hE.measurable_extend (hφ.comp measurable_subtypeVal) measurable_zero
  have hψ' : ∀ z ∈ S, ψ (G z) = φ z := fun z hz =>
    hE.injective.extend_apply (fun z : S => φ z) 0 ⟨z, hz⟩
  have h1 : (AS.restrict S).map G = volume.restrict (G '' S) :=
    by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hGm hA, Measure.restrict_apply (hGm hA),
      Measure.restrict_apply hA, Y.AS_eq _ ((hGm hA).inter hS)]
    have h2 :
      ∀ y, (((G ⁻¹' A ∩ S) ∩ G ⁻¹' { y }).encard : ℝ≥0∞) = (A ∩ G '' S).indicator 1 y :=
      fun y => by
      by_cases hy : y ∈ A ∩ G '' S
      · obtain ⟨hyA, x, hx, rfl⟩ := id hy
        have h2 : (G ⁻¹' A ∩ S) ∩ G ⁻¹' {G x} = { x } :=
          by
          ext z; constructor
          · rintro ⟨h3, h4⟩; exact hi h3.2 hx h4
          · rintro rfl; exact ⟨⟨hyA, hx⟩, rfl⟩
        rw [h2, indicator_of_mem hy]; simp
      · have h2 : (G ⁻¹' A ∩ S) ∩ G ⁻¹' { y } = ∅ :=
          eq_empty_of_forall_notMem fun z hz =>
            hy ⟨by rw [← show G z = y from hz.2]; exact hz.1.1, z, hz.1.2, hz.2⟩
        rw [h2, indicator_of_notMem hy]; simp
    rw [lintegral_congr h2, lintegral_indicator_one (hA.inter hGS),
      Measure.restrict_apply (hA.inter hGS), inter_eq_left.2]
    rintro _ ⟨-, z, hz, rfl⟩; exact hU z hz
  calc
    _ ≤ ∫⁻ u in G '' S, ψ u :=
      setLIntegral_mono' hGS (by rintro _ ⟨z, hz, rfl⟩; rw [hψ' z hz]; exact hk z hz)
    _ = ∫⁻ z in S, ψ (G z) ∂AS := by rw [← h1, lintegral_map hψ hGm]
    _ = _ := setLIntegral_congr_fun hS hψ'

/-- the leaves of one sheet and one rectangle -/
def DI (L₁ : Set (L × Fin e)) (u : Fin m × Fin e) : Set ((L × Fin e) × ℝ) :=
  {z | z ∈ Y.DL L₁ ∧ (z.1.1.val.1, z.1.2) = u}

omit [PolishSpace Sg] [BorelSpace Sg] in
lemma DI_meas {L₁ : Set (L × Fin e)} (h : MeasurableSet L₁) (u : Fin m × Fin e) :
    MeasurableSet (Y.DI L₁ u) :=
  (Y.DL_meas h).inter
    (measurableSet_eq_fun (f := fun z : (L × Fin e) × ℝ => (z.1.1.val.1, z.1.2)) (by fun_prop)
      (by fun_prop))
omit [PolishSpace Sg] [BorelSpace Sg] in
lemma DI_sub {L₁ : Set (L × Fin e)} {u : Fin m × Fin e} : Y.DI L₁ u ⊆ Y.Dm := fun _ h => h.1.1

/-- **Area formula for the pairs of leaves that intersect** ([Jas26a, proof of Lemma 3.9]), after
a homeomorphism `τ` over `G`. -/
theorem coarea {τ : Sg → Sg} (hτ : Continuous τ) (hG : ∀ x, g (Y.vp (τ x)) = g (Y.vp x))
    {L₁ L₂ : Set (L × Fin e)} (h1 : MeasurableSet L₁) (h2 : MeasurableSet L₂) :
    ((ν X L e).prod (ν X L e)) {z | z.1 ∈ L₁ ∧ z.2 ∈ L₂ ∧ ∃ y y', (z.1, y) ∈ Y.Dm ∧ (z.2, y')
        ∈ Y.Dm ∧ τ (Y.pos (z.1, y)) = Y.pos (z.2, y')} ≤
      ∫⁻ x, Y.grad L₁ x * Y.grad L₂ (τ x) ∂AS := by
  -- local inverses of `G`
  choose ε hε1 hε2 using Y.loc
  obtain ⟨s, hs, hsU⟩ := TopologicalSpace.countable_cover_nhds (f := fun x => (ε x).source)
      fun x => (ε x).open_source.mem_nhds (hε1 x)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have h0 : (univ : Set Sg) = ∅ := by rw [← hsU]; simp
    have : {z : (L × Fin e) × (L × Fin e) | z.1 ∈ L₁ ∧ z.2 ∈ L₂ ∧ ∃ y y', (z.1, y) ∈ Y.Dm ∧ (z.2,
        y') ∈ Y.Dm ∧ τ (Y.pos (z.1, y)) = Y.pos (z.2, y')} = ∅ :=
      eq_empty_of_forall_notMem fun z ⟨_, _, y, _⟩
        => by have : Y.pos (z.1, y) ∈ (univ : Set Sg) := mem_univ _; rw [h0] at this; exact this
    rw [this]; simp
  obtain ⟨x, rfl⟩ := hs.exists_eq_range hne
  let C : ℕ → Set Sg := disjointed fun j => (ε (x j)).source
  have hC : ∀ j, MeasurableSet (C j) := fun j => MeasurableSet.disjointed (fun j => (ε (x
      j)).open_source.measurableSet) j
  have hCs : ∀ j, C j ⊆ (ε (x j)).source := fun j => disjointed_subset _ _
  have hCU : ⋃ j, C j = univ := by rw [iUnion_disjointed, ← hsU]; ext z; simp
  let Ix := ℕ × (Fin m × Fin e) × (Fin m × Fin e)
  let S : Ix → Set Sg := fun k => C k.1 ∩ (Y.pos '' Y.DI L₁ k.2.1 ∩ τ ⁻¹' (Y.pos '' Y.DI L₂ k.2.2))
  have hS : ∀ k, MeasurableSet (S k) := fun k => (hC _).inter ((Y.img_meas (Y.DI_meas h1 _)
      Y.DI_sub).inter ((Y.img_meas (Y.DI_meas h2 _) Y.DI_sub).preimage hτ.measurable))
  have hSd : Pairwise (Disjoint on S) := by
    rintro ⟨j, u, u'⟩ ⟨k, w, w'⟩ hne
    refine disjoint_left.2 ?_
    rintro z ⟨a1, ⟨z1, b1, rfl⟩, z2, c1, d1⟩ ⟨a1', ⟨z1', b1', e1⟩, z2', c1', d1'⟩
    obtain rfl := Y.inj b1'.1.1 b1.1.1 e1
    obtain rfl := Y.inj c1.1.1 c1'.1.1 (d1.trans d1'.symm)
    obtain rfl : u = w := b1.2.symm.trans b1'.2
    obtain rfl : u' = w' := c1.2.symm.trans c1'.2
    refine hne ?_
    by_contra h
    have hjk : j ≠ k := fun h' => h (by rw [h'])
    exact disjoint_left.1 (disjoint_disjointed _ hjk) a1 a1'
  let Ψ : Ix → ℂ → ℂ := fun k v => ((iq O q k.2.1.1 (Y.vp ((ε (x k.1)).symm v))).re : ℂ)
      + (iq O q k.2.2.1 (Y.vp (τ ((ε (x k.1)).symm v)))).re * Complex.I
  set G : Sg → ℂ := fun z => g (Y.vp z) with hGd
  have hφm : Measurable fun z => Y.WW z * Y.WW (τ z) := Y.WW_meas.mul (Y.WW_meas.comp hτ.measurable)
  have hiS : ∀ k, InjOn G (S k) := fun k => by
    have := (ε (x k.1)).injOn; rw [← hε2] at this; exact this.mono (inter_subset_left.trans (hCs _))
  -- one piece
  have piece : ∀ k, volume (Ψ k '' (G '' S k)) ≤ ∫⁻ z in S k, Y.WW z * Y.WW (τ z) ∂AS := by
    intro k
    have hB : MeasurableSet (G '' S k) := (hS k).image_of_continuousOn_injOn Y.Gcont.continuousOn
        (hiS k)
    have hd : ∀ u ∈ G '' S k, ∃ D : ℂ →L[ℝ] ℂ, HasFDerivWithinAt (Ψ k) D (G '' S k) u ∧ ∀ z ∈ S k,
        G z = u → ENNReal.ofReal |D.det| ≤ Y.WW z * Y.WW (τ z) := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨hzC, ⟨z1, b1, rfl⟩, z2, c1, d1⟩ := id hz
      have hzs := hCs _ hzC
      have eG : ∀ w, G w = ε (x k.1) w := fun w => congrFun (hε2 (x k.1)) w
      have hut : G (Y.pos z1) ∈ (ε (x k.1)).target := by rw [eG]; exact (ε (x k.1)).map_source hzs
      have hsu : (ε (x k.1)).symm (G (Y.pos z1)) = Y.pos z1 :=
          by rw [eG]; exact (ε (x k.1)).left_inv hzs
      have hsc : ContinuousAt (ε (x k.1)).symm (G (Y.pos z1)) := (ε (x k.1)).continuousAt_symm hut
      have hsG : ∀ᶠ v in 𝓝 (G (Y.pos z1)), G ((ε (x k.1)).symm v) = v := by
        filter_upwards [(ε (x k.1)).open_target.mem_nhds hut] with v hv; rw [eG]; exact (ε (x
            k.1)).right_inv hv
      obtain ⟨B1, k1, k2⟩ := Y.coord_deriv hsc hsG b1.1.1 hsu
      obtain ⟨B2, l1, l2⟩ := Y.coord_deriv (s := fun v => τ ((ε (x k.1)).symm v))
          (hτ.continuousAt.comp hsc) (by filter_upwards [hsG] with v hv; rw [hG]; exact hv)
          c1.1.1 (by rw [hsu]; exact d1.symm)
      have i1 : z1.1.1.val.1 = k.2.1.1 := congrArg Prod.fst b1.2
      have i2 : z2.1.1.val.1 = k.2.2.1 := congrArg Prod.fst c1.2
      let D : ℂ →L[ℝ] ℂ := (Complex.ofRealCLM.comp (Complex.reCLM.comp B1)) +
          ((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).comp (Complex.ofRealCLM.comp
          (Complex.reCLM.comp B2))
      have hDu : ∀ u, D u = (B1 u).re + (B2 u).re * Complex.I := fun u => rfl
      refine ⟨D, ?_, fun z hz' e => ?_⟩
      · have m1 := (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp _ k1
        have m2 := (((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).comp (Complex.ofRealCLM.comp
            Complex.reCLM)).hasFDerivAt.comp _ l1
        have m3 := (m1.add m2).hasFDerivWithinAt (s := G '' S k)
        rw [i1, i2] at m3
        exact m3
      · obtain rfl := hiS k hz' hz e
        have p1 := Y.dt_pos b1.1.1; have p2 := Y.dt_pos c1.1.1
        have p3 : 0 ≤ sp O q g z1.1.1.val.1 (pt z1) / dt O q g z1.1.1.val.1 (pt z1) :=
            div_nonneg (norm_nonneg _) p1.le
        rw [← d1, Y.WW_pos b1.1.1, Y.WW_pos c1.1.1, ← ENNReal.ofReal_mul p3]
        refine ENNReal.ofReal_le_ofReal ?_
        have := det_grad k2 (by rw [Df_det]; exact p1) l2 (by rw [Df_det]; exact p2) hDu
        have e3 : ∀ a ζ, ‖Df O q g a ζ Complex.I‖ = sp O q g a ζ := fun a ζ => by
          change ‖fderiv ℝ g (qq O q a ζ) (Complex.I • deriv (q a) ζ)‖ = _
          rw [smul_eq_mul, mul_comm]; rfl
        rwa [Df_det, Df_det, e3, e3] at this
    choose! D hD1 hD2 using hd
    refine (addHaar_image_le_lintegral_abs_det_fderiv volume hB hD1).trans ?_
    refine Y.push_int (hS k) (hiS k) (fun z hz => ?_) hφm fun z hz => hD2 _ ⟨z, hz, rfl⟩ z hz rfl
    obtain ⟨-, ⟨z1, b1, rfl⟩, -⟩ := hz; exact Y.Dm_U _ b1.1.1
  -- all pairs
  let E : Ix → Set ((L × Fin e) × (L × Fin e)) := fun k => {z | (z.1.1.val.1, z.1.2) =
      k.2.1 ∧ (z.2.1.val.1, z.2.2) = k.2.2 ∧ (z.1.1.val.2 : ℂ) + z.2.1.val.2 *
          Complex.I ∈ Ψ k '' (G ''
      S k)}
  have hsub : {z : (L × Fin e) × (L × Fin e) | z.1 ∈ L₁ ∧ z.2 ∈ L₂ ∧ ∃ y y', (z.1, y)
      ∈ Y.Dm ∧ (z.2, y') ∈ Y.Dm ∧ τ (Y.pos (z.1, y)) = Y.pos (z.2, y')} ⊆ ⋃ k, E k := by
    rintro ⟨ℓ, ℓ'⟩ ⟨m1, m2, y, y', n1, n2, e1⟩
    simp only at m1 m2 n1 n2 e1
    obtain ⟨j, hj⟩ := mem_iUnion.1 (show Y.pos (ℓ, y) ∈ ⋃ j, C j by rw [hCU]; exact mem_univ _)
    refine mem_iUnion.2 ⟨(j, (ℓ.1.val.1, ℓ.2), (ℓ'.1.val.1, ℓ'.2)), rfl, rfl, _, ⟨_, ⟨hj, ⟨(ℓ, y),
        ⟨⟨n1, m1⟩, rfl⟩, rfl⟩, (ℓ', y'), ⟨⟨n2, m2⟩, rfl⟩, e1.symm⟩, rfl⟩, ?_⟩
    have hsu : (ε (x j)).symm (G (Y.pos (ℓ, y))) = Y.pos (ℓ, y) :=
        by rw [show G _ = ε (x j) _ from congrFun (hε2 (x j)) _]; exact (ε (x
        j)).left_inv (hCs _ hj)
    change ((iq O q ℓ.1.val.1 (Y.vp ((ε (x j)).symm (G (Y.pos (ℓ, y)))))).re : ℂ) +
        (iq O q ℓ'.1.val.1
        (Y.vp (τ ((ε (x j)).symm (G (Y.pos (ℓ, y))))))).re * Complex.I = _
    have r1 : iq O q ℓ.1.val.1 (Y.vp (Y.pos (ℓ, y))) = pt (ℓ, y) :=
        by rw [Y.vp_pos _ n1]; exact Y.iq_q (Y.pt_mem n1)
    have r2 : iq O q ℓ'.1.val.1 (Y.vp (Y.pos (ℓ', y'))) = pt (ℓ', y') :=
        by rw [Y.vp_pos _ n2]; exact Y.iq_q (Y.pt_mem n2)
    rw [hsu, e1, r1, r2]; simp [pt]
  calc _ ≤ ∑' k, ((ν X L e).prod (ν X L e)) (E k) := (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' k, ∫⁻ z in S k, Y.WW z * Y.WW (τ z) ∂AS := tsum_le_tsum fun k => (pairs_le Y.meas_L _ _
        _).trans (piece k)
    _ = ∑' k, ∫⁻ z in S k, Y.grad L₁ z * Y.grad L₂ (τ z) ∂AS := tsum_congr fun k =>
        setLIntegral_congr_fun (hS k) fun z hz => by
        obtain ⟨-, ⟨z1, b1, rfl⟩, z2, c1, d1⟩ := hz
        rw [← d1, grad, grad, indicator_of_mem (show Y.pos z1 ∈ Y.pos '' Y.DL L₁ from ⟨z1, b1.1,
            rfl⟩), indicator_of_mem (show Y.pos z2 ∈ Y.pos '' Y.DL L₂ from ⟨z2, c1.1, rfl⟩)]
    _ = ∫⁻ z in ⋃ k, S k, Y.grad L₁ z * Y.grad L₂ (τ z) ∂AS := (lintegral_iUnion hS hSd _).symm
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

end FolO
end MLC.Ct
