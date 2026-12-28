/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ArcSysE

/-! # Arcs and rays, part F

Part of the proof in `MLC/ArcSys.lean` (see the table there): the alternative for an arc
(`Rays.main`).
-/

public section

open Set Filter Topology Metric Complex

namespace MLC.ArcSys
open MLC.AlignM MLC.Cusp
open AmpFinal (Proper)
open MLC.ArmLoop (lift_eq mem_ball1)
open MLC.KahnTreeB (Un pt pt_cont pt_shift shift_ex VO)

/-! ## 9. The alternative for an arc -/

section
variable {T D N : Set ℂ} {Ψ P : ℂ → ℂ} {Θ : Set ℝ} {κ : ℝ} (Y : Rays T D N Ψ P Θ κ)
include Y

/-- the sign of the crossing -/
lemma Rays.sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {θ : ℝ} :
    (∀ w ≠ (⟨Real.log κ, 0⟩ : ℂ), ∀ s ∈ Icc (0 : ℝ) 1, (1 - s : ℂ) * (pt (Real.exp w.re)
        θ - pt κ (θ - σ * κ * w.im)) + s * (starRingEnd ℂ) (w - ⟨Real.log κ, 0⟩) ≠ 0) ∨
    ∀ w ≠ (⟨Real.log κ, 0⟩ : ℂ), ∀ s ∈ Icc (0 : ℝ) 1, (1 - s : ℂ) * (pt (Real.exp w.re)
        θ - pt κ (θ - σ * κ * w.im)) + s * (w - ⟨Real.log κ, 0⟩) ≠ 0 := by
  have hκ := Y.pos
  -- the real part vanishes only over the crossing
  have re0 : ∀ x s : ℝ, s ∈ Icc (0 : ℝ) 1 → (1 - s) * (Real.exp x - κ) + s * (x - Real.log κ) =
      0 → x = Real.log κ := fun x s hs h => by
    rcases lt_trichotomy x (Real.log κ) with h1 | h1 | h1
    · have h2 : Real.exp x < κ := (Real.lt_log_iff_exp_lt hκ).1 h1
      rcases hs.1.eq_or_lt with h3 | h3
      · rw [← h3] at h; linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h2.le), mul_pos h3 (sub_pos.2 h1)]
    · exact h1
    · have h2 : κ < Real.exp x := (Real.log_lt_iff_lt_exp hκ).1 h1
      rcases hs.1.eq_or_lt with h3 | h3
      · rw [← h3] at h; linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h2.le), mul_pos h3 (sub_pos.2 h1)]
  have im0 : ∀ y s : ℝ, s ∈ Icc (0 : ℝ) 1 → (1 - s) * (κ * y) + s * y = 0 → y = 0 :=
      fun y s hs h => by
    have h1 : ((1 - s) * κ + s) * y = 0 := by linarith
    refine (mul_eq_zero.1 h1).resolve_left fun h2 => ?_
    rcases hs.1.eq_or_lt with h3 | h3
    · rw [← h3] at h2; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) hκ.le]
  rcases hσ with rfl | rfl
  · refine Or.inr fun w hw s hs h => hw ?_
    have a := congrArg Complex.re h; have b := congrArg Complex.im h
    simp [pt] at a b
    exact Complex.ext (re0 _ s hs (by linarith)) (im0 _ s hs (by linarith))
  · refine Or.inl fun w hw s hs h => hw ?_
    have a := congrArg Complex.re h; have b := congrArg Complex.im h
    simp [pt] at a b
    exact Complex.ext (re0 _ s hs (by linarith)) (im0 _ s hs (by linarith))

private lemma Rays.exists_arc_lift (hDc : IsPreconnected Dᶜ) {b : C(unitInterval, ℂ)}
    (hb : Proper D b) :
    ∃ A : ℝ → ℂ, Continuous A ∧ (∀ y, A y ∈ ball (0 : ℂ) 1) ∧
      ∀ y, P (A y) = op b (sg y) := by
  obtain ⟨a, a1, a2⟩ := Y.univ.surj Y.cpt.isClosed.isOpen_compl hDc (op b (sg 0))
      (proper_op hb (sg_mem 0))
  have sc := sg_cont
  obtain ⟨G, g1, g2, g3, -⟩ := Y.univ.lift_convex Y.cpt.isClosed.isOpen_compl convex_univ (g :=
      fun z => op b (sg z.im)) ((op_cont b).comp (sc.comp continuous_im)).continuousOn
    (fun z _ => proper_op hb (sg_mem _)) (mem_univ 0) (mem_ball1.1 a1) (by simpa using a2)
  rw [continuousOn_univ] at g1
  exact ⟨fun y => G ⟨0, y⟩, g1.comp (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop
      : Continuous fun y : ℝ => ((0 : ℝ), y))), fun y => mem_ball1.2 (g2 _ trivial),
      fun y => g3 _ trivial⟩

omit Y in
private lemma arc_end_thresholds (m₀ m₁ : ℝ) :
    ∃ m : ℝ, (∀ y ≤ -m, y < m₀) ∧ (∀ y ≥ m, m₁ < y) ∧ 2 ≤ m := by
  set m := max (max (-m₀) m₁) 2 + 1 with hm
  have mm0 : ∀ y ≤ -m, y < m₀ := fun y h => by
    have hm0 : -m₀ ≤ max (max (-m₀) m₁) 2 := (le_max_left _ _).trans (le_max_left _ _)
    linarith only [h, hm0, hm]
  have mm1 : ∀ y ≥ m, m₁ < y := fun y h => by
    have hm1 : m₁ ≤ max (max (-m₀) m₁) 2 := (le_max_right _ _).trans (le_max_left _ _)
    linarith only [h, hm1, hm]
  have m2 : 2 ≤ m := by have := le_max_right (max (-m₀) m₁) 2; linarith
  exact ⟨m, mm0, mm1, m2⟩

/-- **The alternative**: an arc between the disks is homotopic to an arc whose interior avoids all
rays, or it cannot be made disjoint from one of the rays. -/
theorem Rays.main {C : Type*} [TopologicalSpace C] {e : C × ℝ → ℂ} {ϑ : ℂ → C} {r : ℂ → ℝ}
    (Z : Collar D N e ϑ r) (hDc : IsPreconnected Dᶜ)
    (hfoot : ∀ w ∈ N \ D, ∃ θ ∈ Θ, JoinedIn (N \ D) w (Ψ (pt κ θ))) {b : C(unitInterval, ℂ)}
        (hb : Proper D b) :
    (∃ b' : C(unitInterval, ℂ), Proper D b' ∧ OHom D (op b) (op b') ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
        op b' t ∉ RR Ψ Θ) ∨
    ∃ θ ∈ Θ, ∀ b₁ : ℝ → ℂ, OHom D (op b) b₁ → ∀ Hc, VO D Hc → (∀ t ∈ Ioo (0 : ℝ) 1, Hc (0, t) =
        Ψ (pt (t / (1 - t)) θ)) → ∃ t ∈ Ioo (0 : ℝ) 1, ∃ u ∈ Ioo (0 : ℝ) 1, b₁ t = Hc (1, u) := by
  have Pc := Y.univ.diff.continuousOn
  obtain ⟨A, hA, mA, lA⟩ := Y.exists_arc_lift hDc hb
  obtain ⟨u₀, u₁, n⟩ := Z.near (opath_op hb).const
  have n := n 0 i0
  dsimp only at n
  obtain ⟨m₀, hm₀⟩ := sg_small n.h0
  obtain ⟨m₁, hm₁⟩ := sg_large n.h1
  obtain ⟨m, mm0, mm1, m2⟩ := arc_end_thresholds m₀ m₁
  have col0 : ∀ y ≤ -m, A y ∈ ball (0 : ℂ) 1 ∩ P ⁻¹' (N \ D) := fun y h => ⟨mA y,
      by rw [mem_preimage, lA]; exact n.left _ ⟨(sg_mem y).1, (hm₀ y (mm0 y h)).le⟩⟩
  have col1 : ∀ y ≥ m, A y ∈ ball (0 : ℂ) 1 ∩ P ⁻¹' (N \ D) := fun y h => ⟨mA y, by
    rw [mem_preimage, lA]
    have := n.right (1 - sg y) ⟨(io (sg_mem y)).1, (hm₁ y (mm1 y h)).le⟩
    simpa [AlignM.flip] using this⟩
  have J0 : ∀ y ≤ -m, JoinedIn (ball 0 1 ∩ P ⁻¹' (N \ D)) (A y) (A (-m)) := fun y h => joined_of
      hA.continuousOn fun t ht => col0 t (by rw [uIcc_of_le h] at ht; exact ht.2)
  have J1 : ∀ y ≥ m, JoinedIn (ball 0 1 ∩ P ⁻¹' (N \ D)) (A y) (A m) := fun y h => joined_of
      hA.continuousOn fun t ht => col1 t (by rw [uIcc_of_ge h] at ht; exact ht.1)
  -- feet in the components of the ends
  have feet : ∀ z ∈ ball (0 : ℂ) 1 ∩ P ⁻¹' (N \ D), ∃ f, FootAt D N Ψ P Θ κ z f := fun z hz => by
    obtain ⟨θ, hθ, γ, hγ⟩ := hfoot (P z) hz.2
    obtain ⟨δ, d1, d2, d3, d4⟩ := Y.univ.path_lift Y.cpt.isClosed.isOpen_compl γ.continuous (fun t
        => (hγ t).2) (mem_ball1.1 hz.1) (by simp)
    obtain ⟨χ, c1, c2⟩ := Y.st_exists (ζ := pt κ θ) (pt_Hf Y.pos) (mem_ball1.2 (d2 1))
        (by rw [d3]; simp)
    refine ⟨_, χ, θ, 1, c1, hθ, Or.inl rfl, rfl, JoinedIn.trans (y := χ (pt κ θ))
        ?_ (c1.join (Bx_convex θ κ) (fun _ h => h.1) (Y.bx_col c1 hθ) (Y.root_bx θ)
        (Y.corner_bx (Or.inl rfl)))⟩
    exact ⟨⟨⟨δ, d1⟩, d4, c2.symm⟩, fun t => ⟨mem_ball1.2 (d2 t),
        by change P (δ t) ∈ N \ D; rw [d3]; exact hγ t⟩⟩
  obtain ⟨f₀, h₀⟩ := feet _ (col0 (-m) le_rfl)
  obtain ⟨f₁, h₁⟩ := feet _ (col1 m le_rfl)
  -- the segment between them meets finitely many rays
  have hseg : segment ℝ f₀ f₁ ⊆ ball 0 1 := (convex_ball _ _).segment_subset (Y.foot_free h₀).1
      (Y.foot_free h₁).1
  have hcs : IsCompact (segment ℝ f₀ f₁) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (by fun_prop)
  have hF := Y.fin_lines hcs hseg
  have hj : JoinedIn {z | z ∈ ball (0 : ℂ) 1 ∧ ∀ ℓ, IsLine P Ψ Θ ℓ → ℓ ∉ {ℓ | IsLine P Ψ Θ ℓ ∧ (ℓ
      ∩ segment ℝ f₀ f₁).Nonempty} → z ∉ ℓ} f₀ f₁ :=
    (JoinedIn.of_segment_subset subset_rfl).mono fun z hz => ⟨hseg hz, fun ℓ h1 h2 h3 => h2 ⟨h1,
        z, h3, hz⟩⟩
  -- the ends of the new arcs
  have ends : ∀ {e₀ f₀ : ℂ} {χ : ℂ → ℂ} {θ σ : ℝ} {ζ : ℂ}, St P Ψ χ → θ ∈ Θ → (σ = 1 ∨ σ = -1)
      → f₀ = χ (pt κ (θ + σ * κ)) → JoinedIn (ball 0 1 ∩ P ⁻¹' (N \ D)) e₀ f₀ → ζ ∈ Bx θ κ →
      JoinedIn (ball 0 1 ∩ P ⁻¹' (N \ D)) e₀ (χ ζ) := fun {e₀ f₀ χ θ σ ζ} c hθ hσ hf h hζ => (hf ▸
          h).trans (c.join (Bx_convex θ κ) (fun _ h => h.1) (Y.bx_col c hθ) (Y.corner_bx hσ) hζ)
  rcases Y.dich _ _ hF rfl f₀ f₁ h₀ h₁ hj with ⟨g₀, g₁, ⟨χ₀, θ₀, σ₀, c₀, hθ₀, hσ₀, e₀, j₀⟩, ⟨χ₁,
      θ₁, σ₁, c₁, hθ₁, hσ₁, e₁, j₁⟩, γ, hγ⟩ |
      ⟨g₀, g₁, χ, θ, σ, ⟨χ₀, θ₀, σ₀, c₀, hθ₀, hσ₀, e₀, j₀⟩, ⟨χ₁, θ₁, σ₁, c₁, hθ₁, hσ₁, e₁, j₁⟩, c,
          hθ, hσ, ⟨γ, hγ⟩, ⟨γ', hγ'⟩, D0, D1⟩
  · -- no ray
    have γm : ∀ t, γ.extend t ∈ Free P Ψ Θ := fun t => hγ _
    obtain ⟨B, b1, b2, b3, b4, b5, b', b6, b7⟩ := Y.mk_arc c₀ c₁ hθ₀ hθ₁ hσ₀ hσ₁ (m :=
        fun y => γ.extend ((y + 2) / 4)) (γ.continuous_extend.comp (by fun_prop)).continuousOn
        (fun y _ => (γm _).1)
      (by norm_num; exact e₀) (by norm_num; exact e₁)
    refine Or.inl ⟨b', b6, hom_of_lifts Z Y.univ hb b6 hA b1 mA b2 lA b7 (m := m) (fun y h => ?_)
        fun y h => ?_, fun t ht => ?_⟩
    · obtain ⟨ζ, k1, k2⟩ := b4 y (by linarith); rw [k2]; exact (J0 y h).trans (ends c₀ hθ₀ hσ₀ e₀
        j₀ k1.1)
    · obtain ⟨ζ, k1, k2⟩ := b5 y (by linarith); rw [k2]; exact (J1 y h).trans (ends c₁ hθ₁ hσ₁ e₁
        j₁ k1.1)
    · have h1 : B (lt t) ∈ Free P Ψ Θ := by
        rcases le_total (lt t) (-2) with h | h
        · obtain ⟨ζ, k1, k2⟩ := b4 _ h; rw [k2]; exact Y.hs_free c₀ hθ₀ hσ₀ ζ k1.2
        rcases le_total (lt t) 2 with h' | h'
        · rw [b3 _ ⟨h, h'⟩]; exact γm _
        · obtain ⟨ζ, k1, k2⟩ := b5 _ h'; rw [k2]; exact Y.hs_free c₁ hθ₁ hσ₁ ζ k1.2
      have h2 := h1.2; rwa [b7, sg_lt ht] at h2
  · -- one crossing
    refine Or.inr ⟨θ, hθ, fun b₁ hb₁ Hc hHc ec => ?_⟩
    have hL : IsLine P Ψ Θ (line χ θ) := ⟨χ, θ, c, hθ, rfl⟩
    have γm : ∀ t, γ.extend t ∈ ball (0 : ℂ) 1 \ line χ θ := fun t => hγ _
    have γm' : ∀ t, γ'.extend t ∈ ball (0 : ℂ) 1 \ line χ θ := fun t => hγ' _
    have hκ := Y.pos
    let v : ℝ → ℂ := fun y => χ (pt κ (θ - σ * κ * y))
    have vc : Continuous v := c.cont.comp_continuous (pt_cont.comp (by fun_prop : Continuous fun y
        : ℝ => (κ, θ - σ * κ * y))) fun y => pt_Hf Y.pos
    let μ : ℝ → ℂ := fun y => if y ≤ -1 then γ.extend (y + 2) else if y ≤ 1 then v y else
        γ'.extend (y - 1)
    have μ0 : ∀ y ≤ -1, μ y = γ.extend (y + 2) := fun y h => ite_eq_left h
    have μ1 : ∀ y ∈ Icc (-1 : ℝ) 1, μ y = v y := fun y h => by
      rcases h.1.eq_or_lt with h' | h'
      · rw [← h', μ0 _ le_rfl]; norm_num [v]
      · simp only [μ]; rw [ite_eq_right (not_le.2 h'), ite_eq_left h.2]
    have μ2 : ∀ y ≥ 1, μ y = γ'.extend (y - 1) := fun y h => by
      rcases h.eq_or_lt with h' | h'
      · rw [← h', μ1 _ ⟨by norm_num, le_rfl⟩]; simp [v, sub_eq_add_neg]
      · simp only [μ]; rw [ite_eq_right (by linarith), ite_eq_right (not_le.2 h')]
    have hμ : Continuous μ := by
      rw [← continuousOn_univ]
      refine glue_on (k := id) continuous_id (γ.continuous_extend.comp (by fun_prop)).continuousOn
          (glue_on (k := id) continuous_id vc.continuousOn (γ'.continuous_extend.comp (by
          fun_prop)).continuousOn
        fun y _ h => ?_) fun y _ h => ?_
      · have h : y = 1 := h
        rw [h, ← μ1 1 ⟨by norm_num, le_rfl⟩, μ2 1 le_rfl]
      · have h : y = -1 := h
        rw [h, ← μ0 _ le_rfl, μ1 _ ⟨le_rfl, by norm_num⟩]; exact (ite_eq_left (by norm_num)).symm
    have μm : ∀ y, μ y ∈ ball (0 : ℂ) 1 := fun y => by
      rcases le_total y (-1) with h | h
      · rw [μ0 y h]; exact (γm _).1
      rcases le_total y 1 with h' | h'
      · rw [μ1 y ⟨h, h'⟩]; exact c.maps (pt_Hf Y.pos)
      · rw [μ2 y h']; exact (γm' _).1
    obtain ⟨B, b1, b2, b3, b4, b5, b', b6, b7⟩ := Y.mk_arc c₀ c₁ hθ₀ hθ₁ hσ₀ hσ₁
        hμ.continuousOn (fun y _ => μm y) (by rw [μ0 _ (by norm_num)]; norm_num; exact e₀)
        (by rw [μ2 _ (by norm_num)]; norm_num; exact e₁)
    have hbb : OHom D (op b) (op b') := by
      refine hom_of_lifts Z Y.univ hb b6 hA b1 mA b2 lA b7 (m := m) (fun y h => ?_) fun y h => ?_
      · obtain ⟨ζ, k1, k2⟩ := b4 y (by linarith); rw [k2]; exact (J0 y h).trans (ends c₀ hθ₀ hσ₀
          e₀ j₀ k1.1)
      · obtain ⟨ζ, k1, k2⟩ := b5 y (by linarith); rw [k2]; exact (J1 y h).trans (ends c₁ hθ₁ hσ₁
          e₁ j₁ k1.1)
    obtain ⟨Hb, s1, s2, s3⟩ := hbb.symm.trans hb₁
    by_contra hdis
    push Not at hdis
    obtain ⟨O, o1, o2, o3⟩ := Z.nhd 1 one_pos
    let E : ℝ → ℂ := fun x => χ (pt (Real.exp x) θ)
    have Ec : Continuous E := c.cont.comp_continuous (pt_cont.comp (by fun_prop : Continuous fun x
        : ℝ => (Real.exp x, θ))) fun x => Real.exp_pos x
    have El : ∀ x, E x ∈ line χ θ := fun x => ⟨_, Real.exp_pos x, rfl⟩
    have k0 : χ (pt κ θ) = E (Real.log κ) := by simp only [E]; rw [Real.exp_log Y.pos]
    -- the derivative at the crossing
    have hd := ((Y.st_diff c).analyticAt (Hf_open.mem_nhds (pt_Hf (θ := θ) Y.pos))).hasStrictDerivAt
    have hd0 : deriv χ (pt κ θ) ≠ 0 := Koebe.deriv_ne_zero_of_injOn (strip_open θ
        Real.pi) ((Y.st_diff c).mono fun _ h => h.1) (Y.st_inj c θ) ⟨pt_Hf Y.pos,
        by change |θ - θ| < _; simpa using Real.pi_pos⟩
    have hd' := hd.isLittleO.def (half_pos (norm_pos_iff.2 hd0))
    let w₀ : ℂ := ⟨Real.log κ, 0⟩
    have ab : Tendsto (fun w : ℂ => (pt (Real.exp w.re) θ, pt κ (θ - σ * κ * w.im))) (𝓝 w₀)
        (𝓝 (pt κ θ, pt κ θ)) := by
      have h1 : Continuous fun w : ℂ => (pt (Real.exp w.re) θ, pt κ (θ - σ * κ * w.im)) :=
        (pt_cont.comp (by fun_prop : Continuous fun w : ℂ => (Real.exp w.re, θ))).prodMk
            (pt_cont.comp (by fun_prop : Continuous fun w : ℂ => (κ, θ - σ * κ * w.im)))
      have h2 := h1.tendsto w₀
      simpa [w₀, Real.exp_log Y.pos] using h2
    obtain ⟨ρ, r1, r2⟩ := Metric.eventually_nhds_iff_ball.1 (ab.eventually hd')
    refine linked Y.univ Y.cpt o1 o2 (fun w hw => ⟨(o3 w hw).1, hw.2⟩) b1 Ec b2 (fun x => c.maps
        (Real.exp_pos x)) s1 hHc (fun t ht => by rw [s2 t ht, b7, sg_lt ht])
      (fun t ht => by rw [ec t ht, ← exp_lt ht]; exact (c.lift (pt (Real.exp (lt t)) θ)
          (Real.exp_pos _)).symm) (fun t ht u hu => by rw [s3 t ht]; exact hdis t ht u hu) (m :=
          min (-2) (Real.log κ)) (fun x hx y hy hj => ?_) (w₀ := w₀) (fun x y h => ?_)
      (k := deriv χ (pt κ θ)) (g := fun w => pt (Real.exp w.re) θ - pt κ (θ - σ * κ * w.im)) (r :=
          min (ρ / 2) 1) (by positivity) hd0
      ((pt_cont.comp (by fun_prop : Continuous fun w : ℂ => (Real.exp w.re, θ))).sub (pt_cont.comp
          (by fun_prop : Continuous fun w : ℂ => (κ, θ - σ * κ * w.im)))) (fun w hw => ?_)
          (Y.sign hσ)
    · -- different components
      have hx' := lt_min_iff.1 hx
      have h1 : JoinedIn (ball 0 1 ∩ P ⁻¹' (N \ D)) (E x) (χ (pt κ θ)) := c.join (Bx_convex θ κ)
          (fun _ h => h.1) (Y.bx_col c hθ)
        ⟨Real.exp_pos x, ((Real.lt_log_iff_exp_lt Y.pos).1 hx'.2).le, by change |θ - θ| ≤ κ; simpa
            using Y.pos.le⟩ (Y.root_bx θ)
      have := min_le_left (-2) (Real.log κ)
      rcases hy with h | h
      · obtain ⟨ζ, k1, k2⟩ := b4 y (by linarith)
        exact D0 (((ends c₀ hθ₀ hσ₀ e₀ j₀ k1.1).trans (k2 ▸ hj)).trans h1)
      · obtain ⟨ζ, k1, k2⟩ := b5 y (by linarith)
        exact D1 (((ends c₁ hθ₁ hσ₁ e₁ j₁ k1.1).trans (k2 ▸ hj)).trans h1)
    · -- one crossing
      have hl : B y ∈ line χ θ := h ▸ El x
      have y1 : -2 < y := by
        by_contra! h'; obtain ⟨ζ, k1, k2⟩ := b4 y h'; exact Y.line_sub_free hL hl (k2 ▸ Y.hs_free
            c₀ hθ₀ hσ₀ ζ k1.2)
      have y2 : y < 2 := by
        by_contra! h'; obtain ⟨ζ, k1, k2⟩ := b5 y h'; exact Y.line_sub_free hL hl (k2 ▸ Y.hs_free
            c₁ hθ₁ hσ₁ ζ k1.2)
      rw [b3 y ⟨y1.le, y2.le⟩] at hl h
      have y3 : -1 < y := by by_contra! h'; rw [μ0 y h'] at hl; exact (γm _).2 hl
      have y4 : y < 1 := by by_contra! h'; rw [μ2 y h'] at hl; exact (γm' _).2 hl
      rw [μ1 y ⟨y3.le, y4.le⟩] at h
      have hy : |y| < 1 := abs_lt.2 ⟨y3, y4⟩
      have q1 : pt (Real.exp x) θ ∈ {ζ | ζ ∈ Hf ∧ |ζ.im - θ| < Real.pi} := ⟨Real.exp_pos x,
          by change |θ - θ| < Real.pi; simpa using Real.pi_pos⟩
      have q2 : pt κ (θ - σ * κ * y) ∈ {ζ | ζ ∈ Hf ∧ |ζ.im - θ| < Real.pi} := ⟨Y.pos, by
        change |θ - σ * κ * y - θ| < Real.pi
        have : |θ - σ * κ * y - θ| = κ * |y| := by
          rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, abs_of_pos Y.pos]; rcases hσ with
              rfl | rfl <;> simp
        rw [this]; exact (mul_lt_of_lt_one_right Y.pos hy).trans Y.lt_pi⟩
      have h5 : pt (Real.exp x) θ = pt κ (θ - σ * κ * y) := Y.st_inj c θ q1 q2 h
      have h6 : Real.exp x = κ := congrArg Complex.re h5
      have h7 : θ = θ - σ * κ * y := congrArg Complex.im h5
      refine ⟨by simp only [w₀]; rw [← h6, Real.log_exp], ?_⟩
      have h8 : κ * y = 0 := by rcases hσ with rfl | rfl <;> linarith
      exact (mul_eq_zero.1 h8).resolve_left Y.pos.ne'
    · have hw' : dist w w₀ ≤ min (ρ / 2) 1 := hw
      have h1 : |w.im| ≤ 1 := by
        have := (abs_im_le_norm (w - w₀)).trans ((dist_eq_norm w w₀ ▸ hw').trans (min_le_right _ _))
        simpa [w₀] using this
      rw [abs_le] at h1
      have h2 : B w.im = v w.im := by rw [b3 _ ⟨by linarith, by linarith⟩, μ1 _ h1]
      have h3 := r2 w (by rw [mem_ball]; linarith [min_le_left (ρ / 2) 1])
      rw [h2]
      simpa [E, v, mul_comm] using h3

end
end MLC.ArcSys
