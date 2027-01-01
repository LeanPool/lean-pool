/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnEE

/-! # Boundary parameters, II: mating with nearby parameters, one parameter

Paper proof: `notes-review/Lyubich99-plan.md`, section 3, P6.
* `Bc`: the conformal conjugacy of `f_y` and `f_y'` outside the filled Julia sets
  (`MLC/StrE.lean`), its rules;
* `Dt`, `exists_dt`: for a quasiconformal homeomorphism `H` there is a quasiconformal
  homeomorphism `D`, conformal almost everywhere on `FJ y'`, such that `D ∘ Bc ∘ H` is conformal
  outside `H⁻¹ (FJ y)`. The dilatation of `D` has a bound that does not depend on `y'`;
* `Gm`, `Dt.gm_diff`: the map `D ∘ f_y' ∘ D⁻¹` is holomorphic near `D (FJ y')`. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ly
open MLC.HC MLC.TnE MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Lit NoWanderingDomains
open MLC.FinOrb (Gr)

variable {y y' : ℂ} {K : ℝ}

/-! ## 1. The conformal conjugacy -/

lemma fj0 {z : ℂ} : z ∈ FJ y ↔ Gr y z = 0 := by rw [FJ_eq]; rfl
lemma fjp {z : ℂ} : z ∉ FJ y ↔ 0 < Gr y z := by
  rw [fj0]; exact ⟨fun h => (FinOrb.Gr_nonneg y z).lt_of_ne' h, fun h => h.ne'⟩

lemma fjc (y : ℂ) : IsOpen (FJ y)ᶜ := (RootActual.Kf_compact y).isClosed.isOpen_compl

lemma bc_gr (hy : y ∈ M) (hy' : y' ∈ M) {z : ℂ} (hz : z ∉ FJ y) : Gr y' (Bc y y' z) = Gr y z := by
  obtain ⟨h1, h2⟩ := Bo_spec hy (fjp.1 hz)
  rw [Bc, Yb_gr' hy' h1, ← Yb_gr' hy h1, h2]

lemma bc_mem (hy : y ∈ M) (hy' : y' ∈ M) {z : ℂ} (hz : z ∉ FJ y) : Bc y y' z ∉ FJ y' := by
  rw [fjp, bc_gr hy hy' hz]; exact fjp.1 hz

lemma bc_inv (hy : y ∈ M) (hy' : y' ∈ M) {z : ℂ} (hz : z ∉ FJ y) : Bc y' y (Bc y y' z) = z := by
  obtain ⟨h1, h2⟩ := Bo_spec hy (fjp.1 hz)
  rw [Bc, Bc, Bo_Yb hy' h1, h2]

lemma bc_hol (hy : y ∈ M) (hy' : y' ∈ M) : DifferentiableOn ℂ (Bc y y') (FJ y)ᶜ :=
  (Btt.boett hy').diff.comp ((Bo_hol hy).mono fun _ hz => fjp.1 hz) fun _ hz =>
    (Bo_spec hy (fjp.1 hz)).1

lemma bc_inj (hy : y ∈ M) (hy' : y' ∈ M) : InjOn (Bc y y') (FJ y)ᶜ := fun a ha b hb e => by
  rw [← bc_inv hy hy' ha, e, bc_inv hy hy' hb]

lemma bc_img (hy : y ∈ M) (hy' : y' ∈ M) : Bc y y' '' (FJ y)ᶜ = (FJ y')ᶜ := by
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩; exact bc_mem hy hy' hw
  · intro hz; exact ⟨Bc y' y z, bc_mem hy' hy hz, bc_inv hy' hy hz⟩

lemma bc_dyn (hy : y ∈ M) (hy' : y' ∈ M) {z : ℂ} (hz : z ∉ FJ y) :
    Bc y y' (f y z) = f y' (Bc y y' z) :=
  by
  have h1 := (Bo_spec hy (fjp.1 hz)).1
  rw [Bc, Bo_dyn hy (fjp.1 hz), Bc]
  exact ((Btt.boett hy').step _ h1).symm

/-- joint continuity of the conjugacy at the parameter `y` -/
lemma bc_lim {ι : Type*} {l : Filter ι} {p w : ι → ℂ} {a : ℂ} (hy : y ∈ M)
    (hp : Tendsto p l (𝓝 y)) (hw : Tendsto w l (𝓝 a)) (ha : a ∉ FJ y) :
    Tendsto (fun i => Bc y (p i) (w i)) l (𝓝 a) :=
  by
  obtain ⟨h1, h2⟩ := Bo_spec hy (fjp.1 ha)
  have h3 : ContinuousAt (Bo y) a :=
    ((Bo_hol hy).differentiableAt
        ((fjc y).mem_nhds ha |> fun h =>
          mem_of_superset h fun _ hz => fjp.1 hz)).continuousAt
  have h4 :=
    (Btt.boe.an (Bo y a) y h1 (by rw [Btt.Gr_M hy]; exact Real.log_pos h1)).continuousAt
  have h5 := h4.tendsto.comp ((h3.tendsto.comp hw).prodMk_nhds hp)
  dsimp only at h5
  rwa [h2] at h5

/-! ## 2. The homeomorphism for one parameter -/

/-- `D` is conformal on `FJ y'`, and `D ∘ Bc ∘ H` is conformal outside `H⁻¹ (FJ y)` -/
structure Dt (y y' : ℂ) (H D : ℂ ≃ₜ ℂ) (K : ℝ) : Prop where
  qc : IsQCGeometric D K
  zero : D 0 = 0
  hol : ∀ᵐ z, z ∈ FJ y' → dzbar D z = 0
  out : DifferentiableOn ℂ (fun z => D (Bc y y' (H z))) (H ⁻¹' (FJ y)ᶜ)

/-- a multiple of a homeomorphism of the plane -/
def mulH (D : ℂ ≃ₜ ℂ) {c : ℂ} (hc : c ≠ 0) : ℂ ≃ₜ ℂ := D.trans (Homeomorph.mulLeft₀ c hc)

lemma mulH_apply (D : ℂ ≃ₜ ℂ) {c : ℂ} (hc : c ≠ 0) (z : ℂ) : mulH D hc z = c * D z := rfl
lemma mulH_symm (D : ℂ ≃ₜ ℂ) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    (mulH D hc).symm z = D.symm (z / c) := by
  rw [Homeomorph.symm_apply_eq, mulH_apply, D.apply_symm_apply, mul_div_cancel₀ _ hc]

lemma Dt.mul {H D : ℂ ≃ₜ ℂ} (h : Dt y y' H D K) {c : ℂ} (hc : c ≠ 0) : Dt y y' H (mulH D hc) K := by
  refine ⟨?_, by rw [mulH_apply, h.zero, mul_zero], ?_, h.out.const_mul c⟩
  · have := isQCGeometric_affine_comp (d := 0) h.qc hc
    convert this using 1
    funext z; rw [Function.comp, affineMap_apply, add_zero, mulH_apply]
  · filter_upwards [h.hol, ae_det h.qc] with z h1 h2 hz
    refine dz_hol ?_
    exact (hol_of_dz h2.1 (h1 hz)).const_mul c

/-- **existence, with one bound for all parameters** -/
theorem exists_dt {H : ℂ ≃ₜ ℂ} (hH : IsQCGeometric H K) (hy : y ∈ M) : ∃ K' : ℝ, ∀ y' ∈ M,
    ∃ D : ℂ ≃ₜ ℂ, Dt y y' H D K' ∧ D 1 = 1 := by
  have hHs := symm_geometric hH
  obtain ⟨b₁, -, hb₁⟩ := isQCAnalytic_of_isQCGeometric hHs.1 hHs
  obtain ⟨L, hL⟩ := mqc_global hb₁
  refine ⟨(1 + b₁.normInf) / (1 - b₁.normInf), fun y' hy' => ?_⟩
  set N := (FJ y')ᶜ with hN
  have hNo : IsOpen N := fjc y'
  set B := Bc y' y with hB
  set h : ℂ → ℂ := fun z => H.symm (B z) with hh
  have hBh := bc_hol hy' hy
  obtain ⟨L₁, hL₁⟩ : ∃ L₁, MQc N h L₁ := comp hL (of_hol hNo hBh (bc_inj hy' hy)) (mapsTo_univ _ _)
  -- the coefficient of `h`
  have hpull : ∀ {P : ℂ → Prop}, (∀ᵐ z, P z) → ∀ᵐ z, z ∈ N → P (B z) := fun {P} hP => by
    have h1 : volume (Bc y y' '' ({w | ¬ P w} ∩ (FJ y)ᶜ)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (((bc_hol hy hy').mono
          inter_subset_right).restrictScalars ℝ) (measure_mono_null inter_subset_left (ae_iff.1 hP))
    refine ae_iff.2 (measure_mono_null (fun z hz => ?_) h1)
    obtain ⟨h2, h3⟩ : z ∈ N ∧ ¬ P (B z) := by simpa using hz
    exact ⟨B z, ⟨h3, bc_mem hy' hy h2⟩, bc_inv hy' hy h2⟩
  have hc : ∀ᵐ z, z ∈ N → ‖dzbar h z‖ ≤ b₁.normInf * ‖dz h z‖ ∧ dz h z ≠ 0 := by
    filter_upwards [hpull (ae_det hHs), hpull (ae_bd hb₁)] with z h1 h2 hz
    have hBd := (hBh.differentiableAt (hNo.mem_nhds hz)).hasDerivAt
    obtain ⟨e1, e2⟩ := comp_right (F := H.symm) (G := B) (h1 hz).1 hBd
    rw [hh, e1, e2, norm_mul, norm_mul, RCLike.norm_conj, ← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right (h2 hz) (norm_nonneg _), mul_ne_zero (dz_ne_zero (h1 hz).2)
        (Koebe.deriv_ne_zero_of_injOn hNo hBh (bc_inj hy' hy) hz)⟩
  obtain ⟨b, hb1, hb2⟩ := exists_beltrami (μ := N.indicator fun z => dzbar h z / dz h z)
      ((coeff_meas h).indicator hNo.measurableSet) b₁.normInf_nonneg b₁.normInf_lt_one (by
    filter_upwards [hc] with z h1
    by_cases hz : z ∈ N
    · rw [indicator_of_mem hz, norm_div, div_le_iff₀ (norm_pos_iff.2 (h1 hz).2)]; exact (h1 hz).1
    · rw [indicator_of_notMem hz, norm_zero]; exact b₁.normInf_nonneg)
  obtain ⟨F, hF⟩ := mrmt_exists b
  set D₀ : ℂ ≃ₜ ℂ := hF.1.1.homeomorph F with hD₀
  have hD : IsQCAnalytic D₀ b := hF
  have hq : IsQCGeometric D₀ ((1 + b₁.normInf) / (1 - b₁.normInf)) := geo_le hD hb2
      b₁.normInf_lt_one
  -- `D₀ ∘ h⁻¹` is holomorphic
  have q1 := hol_quot hD hL₁ (by
    filter_upwards [hc] with z h1 hz
    rw [hb1, indicator_of_mem hz, div_mul_cancel₀ _ (h1 hz).2])
  have hDo : IsOpen (D₀ '' N) := D₀.isOpenMap _ hNo
  have q2 : InjOn (fun w => h (D₀.symm w)) (D₀ '' N) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩ e
    simp only [D₀.symm_apply_apply] at e
    rw [hL₁.inj ha hc e]
  obtain ⟨g1, g2⟩ := Two.inv_holo hDo q1 q2
  have q3 : ∀ z ∈ H ⁻¹' (FJ y)ᶜ, D₀ (Bc y y' (H z)) ∈ D₀ '' N ∧ h (D₀.symm (D₀ (Bc y y' (H z)))) =
      z := fun z hz => by
    refine ⟨mem_image_of_mem _ (bc_mem hy hy' hz), ?_⟩
    rw [D₀.symm_apply_apply]; simp only [hh, hB]
    rw [bc_inv hy hy' hz, H.symm_apply_apply]
  have q4 : DifferentiableOn ℂ (fun z => D₀ (Bc y y' (H z))) (H ⁻¹' (FJ y)ᶜ) := by
    refine (g2.mono fun z hz => ?_).congr fun z hz => ?_
    · exact ⟨_, (q3 z hz).1, (q3 z hz).2⟩
    · obtain ⟨a1, a2⟩ := g1 z ⟨_, (q3 z hz).1, (q3 z hz).2⟩
      exact (q2 a1 (q3 z hz).1 (a2.trans (q3 z hz).2.symm)).symm
  -- the normalization
  have h01 : D₀ 1 - D₀ 0 ≠ 0 := sub_ne_zero.2 fun e => one_ne_zero (D₀.injective e)
  set a := (D₀ 1 - D₀ 0)⁻¹ with ha
  have ha0 : a ≠ 0 := inv_ne_zero h01
  set D : ℂ ≃ₜ ℂ := (D₀.trans (Homeomorph.subRight (D₀ 0))).trans (Homeomorph.mulLeft₀ a ha0)
      with hDd
  have hDa : ∀ z, D z = a * (D₀ z - D₀ 0) := fun z => rfl
  refine ⟨D, ⟨?_, by rw [hDa, sub_self, mul_zero], ?_, ?_⟩, by rw [hDa]; exact inv_mul_cancel₀ h01⟩
  · have := isQCGeometric_affine_comp (d := -(a * D₀ 0)) hq ha0
    convert this using 1
    funext z; rw [Function.comp, affineMap_apply, hDa]; ring
  · filter_upwards [ae_det hq, hD.2.2] with z h1 h2 hz
    rw [hb1, indicator_of_notMem (fun h : z ∈ N => h hz), zero_mul] at h2
    refine dz_hol ?_
    exact ((hol_of_dz h1.1 h2).sub_const (D₀ 0)).const_mul a
  · exact (q4.sub_const (D₀ 0)).const_mul a

/-! ## 3. The conjugate map -/

/-- the conjugate of `f_y'` -/
def Gm (y' : ℂ) (D : ℂ ≃ₜ ℂ) (w : ℂ) : ℂ := D (f y' (D.symm w))

lemma gm_cont (D : ℂ ≃ₜ ℂ) : Continuous (Gm y' D) :=
  D.continuous.comp ((by unfold f; fun_prop : Continuous (f y')).comp D.symm.continuous)

/-- holomorphy outside `D (FJ y')` implies holomorphy near `D (FJ y')` -/
theorem gm_diff {D : ℂ ≃ₜ ℂ} (hD : IsQCGeometric D K) (hh : ∀ᵐ z, z ∈ FJ y' → dzbar D z = 0)
    {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (ho : ∀ p ∈ Ω, p ∉ FJ y' → DifferentiableAt ℂ (Gm y' D) (D p)) :
    ∀ p ∈ Ω, DifferentiableAt ℂ (Gm y' D) (D p) :=
  by
  obtain ⟨b, -, hb⟩ := isQCAnalytic_of_isQCGeometric hD.1 hD
  obtain ⟨L, hL⟩ := mqc_global hb
  have key : ∀ p ∈ Ω, p ≠ 0 → DifferentiableAt ℂ (Gm y' D) (D p) := fun p hp hp0 =>
    by
    set N := HP p ∩ Ω with hN
    have hNo : IsOpen N := (HP_open p).inter hΩ
    obtain ⟨L₂, hL₂⟩ :=
      comp (h := D) (s := f y') hL
        (of_hol hNo (fun w _ => (df w).differentiableAt.differentiableWithinAt)
          (fun a ha b hb e => HP_inj p ha.1 hb.1 (add_right_cancel e)))
        (mapsTo_univ _ _)
    have h1 :=
      hol_quot hb hL₂
        (by
          filter_upwards [hh, ae_f (x := y') hh, ae_det hD, ae_f (x := y') (ae_det hD),
            hb.2.2] with z a1 a2 a3 a4 a5 hz
          obtain ⟨e1, e2⟩ := comp_right (F := D) (G := f y') a4.1 (df z)
          by_cases hzJ : z ∈ FJ y'
          · have h2 : b.μ z = 0 := by
              rw [a1 hzJ] at a5
              exact (mul_eq_zero.1 a5.symm).resolve_right (dz_ne_zero a3.2)
            rw [h2, zero_mul]
            exact e2.trans (by rw [a2 (fj_iff.2 hzJ), zero_mul])
          · have h2 :
              ∀ v,
                fderiv ℝ (fun u => D (f y' u)) z v =
                  deriv (Gm y' D) (D z) * fderiv ℝ D z v :=
              fun v =>
              by
              have := comp_left (F := Gm y' D) (G := D) (z := z) (ho z hz.2 hzJ) a3.1 v
              simpa only [Gm, D.symm_apply_apply] using this
            exact coeff_of_prop a5 h2)
    exact
      h1.differentiableAt
        ((D.isOpenMap _ hNo).mem_nhds (mem_image_of_mem D ⟨mem_HP hp0, hp⟩))
  intro p hp
  by_cases hp0 : p = 0
  · subst hp0
    refine
      (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
          (gm_cont D).continuousAt).differentiableAt
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((D.isOpenMap _ hΩ).mem_nhds (mem_image_of_mem D hp))] with
      w hw hwΩ
    obtain ⟨q, hq, rfl⟩ := hwΩ
    exact key q hq fun e => hw (by rw [e]; rfl)
  · exact key p hp hp0

/-- the conjugate of `f_y'` is holomorphic on the image of a level of the potential -/
theorem Dt.gm_diff {g : ℂ → ℂ} {H D : ℂ ≃ₜ ℂ} {O : Set ℂ} {δ : ℝ} (hy : y ∈ M)
    (hy' : y' ∈ M) (h : Dt y y' H D K) (hg : DifferentiableOn ℂ g O) (hO : IsOpen O)
    (hdyn : ∀ z ∈ O, H (g z) = f y (H z)) (hδ : {z | Gr y z < δ} ⊆ H '' O) :
    ∀ p, Gr y' p < δ → DifferentiableAt ℂ (Gm y' D) (D p) :=
  by
  refine
    Ly.gm_diff (Ω := {p | Gr y' p < δ}) h.qc h.hol
      (isOpen_lt (Delay.Gr_continuous y') continuous_const) fun p hp hpJ => ?_
  set I : ℂ → ℂ := fun z => D (Bc y y' (H z)) with hI
  have hoo : IsOpen (H ⁻¹' (FJ y)ᶜ) := (fjc y).preimage H.continuous
  have hIi : InjOn I (H ⁻¹' (FJ y)ᶜ) := fun a ha b hb e =>
    H.injective (bc_inj hy hy' ha hb (D.injective e))
  obtain ⟨z, hz, hzp⟩ : Bc y' y p ∈ H '' O :=
    hδ (by change Gr y _ < δ; rw [bc_gr hy' hy hpJ]; exact hp)
  have hzJ : z ∈ H ⁻¹' (FJ y)ᶜ := by change H z ∉ FJ y; rw [hzp]; exact bc_mem hy' hy hpJ
  have hIz : I z = D p := by rw [hI]; dsimp only; rw [hzp, bc_inv hy' hy hpJ]
  have hId : ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ I u := by
    filter_upwards [hoo.mem_nhds hzJ] with u hu using
      h.out.differentiableAt (hoo.mem_nhds hu)
  rw [← hIz]
  refine descend hId (Koebe.deriv_ne_zero_of_injOn hoo h.out hIi hzJ) ?_
  have hgz : g z ∈ H ⁻¹' (FJ y)ᶜ := by
    change H (g z) ∉ FJ y
    rw [hdyn z hz]
    exact fun h => hzJ (fj_iff.1 h)
  have h1 : DifferentiableAt ℂ (fun u => I (g u)) z :=
    (h.out.differentiableAt (hoo.mem_nhds hgz)).comp z
      (hg.differentiableAt (hO.mem_nhds hz))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds hz, hoo.mem_nhds hzJ] with u hu huJ
  simp only [Gm, hI, D.symm_apply_apply]
  rw [hdyn u hu, bc_dyn hy hy' huJ]

/-- the conjugacy outside the filled Julia sets -/
lemma gm_dyn {g : ℂ → ℂ} {H D : ℂ ≃ₜ ℂ} {z : ℂ} (hy : y ∈ M) (hy' : y' ∈ M)
    (hd : H (g z) = f y (H z)) (hz : H z ∉ FJ y) :
    D (Bc y y' (H (g z))) = Gm y' D (D (Bc y y' (H z))) := by
  rw [Gm, D.symm_apply_apply, hd, bc_dyn hy hy' hz]

end MLC.Ly
