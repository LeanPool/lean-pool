/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.DhG
public import LeanPool.MandelbrotLocalConnectivity.DhE
public import LeanPool.MandelbrotLocalConnectivity.LyItf

/-! # Close maps of one class: the statement `Ly.Close`

`fin`: the coefficient of a conjugacy near the filled Julia set, corrected on a null set. `pcls`:
the class of the pair of a map. `lyClose : Ly.Close`.
-/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Dh
open MLC.TnE MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Lit NoWanderingDomains
open MLC.HC (QL Kf Cls Tan fn cs Slice)

variable {g g' ψ φ χ p : ℂ → ℂ} {W X : Set ℂ} {R ρ : ℝ}

/--
what holds almost everywhere holds almost everywhere at the image under a quadratic-like map
-/
lemma ae_co (S : Co g ψ φ χ p W X R ρ) {P : ℂ → Prop} (hP : ∀ᵐ x, P x) :
    ∀ᵐ z, z ∈ W → P (g z) :=
  by
  have h1 : volume (χ '' ({x | ¬P x} ∩ X)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((S.dχ.restrictScalars ℝ).mono inter_subset_right)
      (measure_mono_null inter_subset_left (ae_iff.1 hP))
  have h2 : volume (ψ '' ({w | w ^ 2 ∈ χ '' ({x | ¬P x} ∩ X)} ∩ ball 0 1)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((S.src.diff.restrictScalars ℝ).mono inter_subset_right)
      (measure_mono_null inter_subset_left (null_sq h1))
  refine ae_iff.2 (measure_mono_null (fun z hz => ?_) h2)
  obtain ⟨hz, hn⟩ : z ∈ W ∧ ¬P (g z) := by simpa using hz
  rw [← S.src.image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have h3 := HC.sq_mem_ball hw
  rw [S.dyn w hw] at hn
  exact
    ⟨w,
      ⟨⟨φ (w ^ 2), ⟨hn, by rw [← S.tgt.image]; exact mem_image_of_mem φ h3⟩, S.left _ h3⟩,
        hw⟩,
      rfl⟩

/-- **the coefficient of a conjugacy `E` near the filled Julia set** -/
theorem fin (S : Co g ψ φ χ p W X R ρ) {N A : Set ℂ} {E : ℂ ≃ₜ ℂ} {b' : BeltramiCoeff}
    {k r : ℝ} (hE : IsQCAnalytic E b') (hk : b'.normInf ≤ k) (hk1 : k < 1)
    (hid : ∀ z : ℂ, r < ‖z‖ → E z = z) (hN : IsOpen N) (hNW : N ⊆ W)
    (hg' : ∀ z ∈ N, DifferentiableAt ℂ g' (E z)) (hdy : ∀ z ∈ N, E (g z) = g' (E z))
    (hA : IsCompact A) (hh : ∀ᵐ z, z ∈ A → DifferentiableAt ℂ E z) :
    ∃ b : BeltramiCoeff,
      IsPrincipalSolution b E ∧
        (∀ z, ‖b.μ z‖ ≤ k) ∧
          (∀ z, r < ‖z‖ → b.μ z = 0) ∧
            (∀ᵐ z, z ∈ N → b.μ (g z) * conj (deriv g z) = b.μ z * deriv g z) ∧
              ∀ z ∈ A, b.μ z = 0 :=
  by
  have hk0 : 0 ≤ k := b'.normInf_nonneg.trans hk
  set T : Set ℂ := {z | ‖b'.μ z‖ ≤ k} ∩ (closedBall 0 r ∩ Aᶜ) with hT
  have hTm : MeasurableSet T :=
    (measurableSet_le b'.measurable.norm measurable_const).inter
      (measurableSet_closedBall.inter hA.isClosed.measurableSet.compl)
  have hbd : ∀ z, ‖T.indicator b'.μ z‖ ≤ k := fun z =>
    by
    by_cases hz : z ∈ T
    · rw [indicator_of_mem hz]; exact hz.1
    · rw [indicator_of_notMem hz, norm_zero]; exact hk0
  obtain ⟨b, hb, -⟩ :=
    exists_beltrami (b'.measurable.indicator hTm) hk0 hk1 (.of_forall hbd)
  have hEb : IsQCAnalytic E b := by
    refine ⟨hE.1, hE.2.1, ?_⟩
    filter_upwards [hE.2.2, bel_of hE hk, hE.1.2, hh] with z a1 a2 a3 a4
    rw [hb]
    by_cases hz : z ∈ T
    · rw [indicator_of_mem hz]; exact a1
    rw [indicator_of_notMem hz, zero_mul]
    have h1 : ‖b'.μ z‖ ≤ k := by
      rw [Bel, a1, norm_mul] at a2
      exact le_of_mul_le_mul_right a2 (norm_pos_iff.2 (dz_ne_zero a3))
    by_cases h2 : z ∈ A
    · exact dz_hol (a4 h2)
    have h3 : r < ‖z‖ := by by_contra! h; exact hz ⟨h1, mem_closedBall_zero_iff.2 h, h2⟩
    have h4 : (E : ℂ → ℂ) =ᶠ[𝓝 z] fun u => u := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h3] with u
        hu using hid u hu
    exact dz_hol (differentiableAt_id.congr_of_eventuallyEq h4)
  have hr : ∀ z : ℂ, r < ‖z‖ → b.μ z = 0 := fun z hz => by
    rw [hb]
    exact
      indicator_of_notMem (fun h : z ∈ T => hz.not_ge (mem_closedBall_zero_iff.1 h.2.1)) _
  refine
    ⟨b, princ hEb hid hr, fun z => by rw [hb]; exact hbd z, hr, ?_, fun z hz => by
      rw [hb]
      exact indicator_of_notMem (fun h : z ∈ T => h.2.2 hz) _⟩
  have hd := IsQCAnalytic.ae_differentiableAt hEb
  filter_upwards [hEb.2.2, hd, ae_co S hEb.2.2, ae_co S hd, ae_co S hEb.1.2] with z a1 a2 a3
    a4 a5 hz
  have hzW := hNW hz
  have hg : HasDerivAt g (deriv g z) z :=
    (S.ql.diff.differentiableAt (S.ql.isOpen.mem_nhds hzW)).hasDerivAt
  obtain ⟨e1, e2⟩ :=
    wir_conj hg (hg' z hz).hasDerivAt a2 (a4 hzW)
      (by filter_upwards [hN.mem_nhds hz] with u hu using hdy u hu)
  rw [a3 hzW, a1] at e2
  refine mul_right_cancel₀ (dz_ne_zero (a5 hzW)) ?_
  linear_combination e2 - b.μ z * e1

/-- **the class of the pair** is the class of the map -/
theorem pcls (S : Co g ψ φ χ p W X R ρ) {U V : Set ℂ} (hQ : QL g U V) (hs : W ⊆ U) {y : M}
    (hy : Cls y g U) {ρ₁ : ℝ} (h1 : ρ ≤ ρ₁) (h2 : ρ₁ < 1) : PCls p ρ₁ y :=
  by
  obtain ⟨r1, r2⟩ := cls_res (y := y) hQ S.ql hs
  have h0 := r1 hy.1
  obtain ⟨K, hK⟩ := e1 h2
  obtain ⟨h, y', C, L⟩ := hK p R (S.pair.mono h1 h2 le_rfl S.pair.one_lt) (S.zero h0)
  have h3 : Cls y' g U := (cls_res hQ S.ql hs).2 (S.cls h0 y'.property (C.mono h1) L)
  have h4 : y' = y := strUnique _ _ _ _ _ hQ h3 hy
  exact ⟨K, h, h4 ▸ C, L⟩

lemma fn_sub {U : Set ℂ} (h h' : Tan U) {z : ℂ} (hz : z ∈ closure U) :
    ‖fn h z - fn h' z‖ ≤ ‖h - h'‖ :=
  by
  rw [HC.fn_of h hz, HC.fn_of h' hz, add_sub_add_right_eq_sub]
  exact (h - h').val.norm_coe_le_norm ⟨z, hz⟩

/-- a preconnected compact subset of the source stays in the source -/
lemma stay {U Q Z : Set ℂ} {h₀ : Tan U} (hQ : IsOpen Q) (hZ : IsCompact Z)
    (hp : IsPreconnected Z) (h0 : (0 : ℂ) ∈ Z) (hs : Z ⊆ cs (fn h₀) U Q) :
    ∀ᶠ h in 𝓝 h₀, Z ⊆ cs (fn h) U Q :=
  by
  have hZU : Z ⊆ U := fun z hz => (HC.cs_subset _ _ _ (hs hz)).1
  have h1 : IsCompact (fn h₀ '' Z) :=
    hZ.image_of_continuousOn ((HC.fn_diff h₀).1.continuousOn.mono hZU)
  obtain ⟨e, he, h2⟩ :=
    h1.exists_thickening_subset_open hQ
      (image_subset_iff.2 fun z hz => (HC.cs_subset _ _ _ (hs hz)).2)
  filter_upwards [ball_mem_nhds h₀ he] with h hh
  refine
    hp.subset_connectedComponentIn h0 fun z hz =>
      ⟨hZU hz, h2 (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hz, ?_⟩)⟩
  rw [dist_eq_norm]
  exact (fn_sub h h₀ (subset_closure (hZU hz))).trans_lt (mem_ball_iff_norm.1 hh)

/--
**P4: two maps of one class near the base point of a slice are conjugate near the filled Julia set
by a principal solution with small coefficient**
-/
theorem lyClose : Ly.Close := by
  intro y U Q h₀ S
  obtain
    ⟨φ, χ, p, c₀, a, R, ρ, Z, N, hφ, c1, c3, c4, ha, ha1, P, hZ, hZp, h0Z, hZs, hN,
      hKN, hNZ, hfr⟩ :=
    frame S.ql
  have hQo : IsOpen Q := HC.isOpen_unif hφ
  obtain ⟨V₀, hV₀⟩ := S.src
  have hUo : IsOpen U := hV₀.isOpen
  have hQU : Q ⊆ U := subset_closure.trans S.subQ
  have hR := P.one_lt
  have hρ := P.lt_one
  set t := 1 - a ^ 2 with ht
  have ht0 : 0 < t := by rw [ht]; nlinarith
  obtain ⟨d₁, hd₁, hcl⟩ :=
    close (ρ₁ := (1 + ρ) / 2) (s₁ := 1) (s := (1 + R) / 2) P (by linarith)
      (by linarith) one_pos (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨ε, hε, L, hL, hfr⟩ := hfr (min d₁ (t / 6)) (lt_min hd₁ (by positivity))
  set C := (L + 1) * (1 / d₁ + 1 / (t / 3)) with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨δ, hδ, hδs⟩ :=
    Metric.eventually_nhds_iff_ball.1 ((ql_near S).and (stay hQo hZ hZp h0Z hZs))
  have hbc : IsCompact (φ '' closedBall 0 (a ^ 2 + 2 * t / 3)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (hφ.diff.continuousOn.mono (closedBall_subset_ball (by linarith)))
  obtain ⟨r, hr⟩ := hbc.isBounded.subset_closedBall 0
  have hNc := hNZ.trans hZs
  refine
    ⟨N, r, C, min δ (min ε (1 / (2 * C))), hN, hKN, fun z hz =>
      (HC.cs_subset _ _ _ (hNc hz)).1, by positivity, fun h hh h' hh' x hx hx' => ?_⟩
  have near :
    ∀ h ∈ ball h₀ (min δ (min ε (1 / (2 * C)))),
      QL (fn h) (cs (fn h) U Q) Q ∧
        Z ⊆ cs (fn h) U Q ∧ Cl (fn h₀) (fn h) (cs (fn h₀) U Q) Z ε :=
    fun h hh =>
    by
    obtain ⟨q1, q2⟩ := hδs h (ball_subset_ball (min_le_left _ _) hh)
    refine
      ⟨q1, q2, (HC.fn_diff h).1.mono fun z hz => (HC.cs_subset _ _ _ hz).1,
        deriv_ql q1, fun z hz => ?_⟩
    exact
      (fn_sub h h₀ (subset_closure (HC.cs_subset _ _ _ (hZs hz)).1)).trans
        ((mem_ball_iff_norm.1 hh).le.trans
          ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨q1, q2, q3⟩ := near h hh
  obtain ⟨q1', q2', q3'⟩ := near h' hh'
  obtain ⟨v, v', q, q', ⟨n1, n1'⟩, ⟨n2, -⟩, ⟨n3, n3'⟩, ⟨n4, -⟩, n5, n6, n7⟩ :=
    hfr _ _ q3 q3' ‖h - h'‖ fun z hz =>
      fn_sub h h' (subset_closure (HC.cs_subset _ _ _ (hZs hz)).1)
  have K := n1.co ha hφ c1 c3 fun z hz => (c4 z hz).2
  have K' := n1'.co ha hφ c1 c3 fun z hz => (c4 z hz).2
  have hk1 : C * ‖h' - h‖ < 1 :=
    by
    have e1 :=
      mem_ball_iff_norm.1
        (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hh)
    have e2 :=
      mem_ball_iff_norm.1
        (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hh')
    have e3 : ‖h' - h‖ ≤ ‖h' - h₀‖ + ‖h - h₀‖ := by
      rw [← sub_sub_sub_cancel_right h' h h₀]; exact norm_sub_le _ _
    calc
      C * ‖h' - h‖ < C * (1 / (2 * C) + 1 / (2 * C)) := by gcongr; linarith
      _ = 1 := by field_simp; norm_num
  have hKf := McM.mcm511 _ _ _ _ _ q1 K.ql (n3.trans q2)
  have main :
    ∃ (E : ℂ ≃ₜ ℂ) (b' : BeltramiCoeff),
      IsQCAnalytic E b' ∧
        b'.normInf ≤ C * ‖h' - h‖ ∧
          (∀ z, z ∉ φ '' ball 0 (a ^ 2 + 2 * t / 3) → E z = z) ∧
            (∀ z ∈ N, E z ∈ U ∧ E (fn h z) = fn h' (E z)) ∧
              ∀ᵐ z, z ∈ Kf (fn h) (cs (fn h) U Q) → DifferentiableAt ℂ E z :=
    by
    rcases eq_or_ne h h' with rfl | hne
    · obtain ⟨K₁, hK₁⟩ := af_geo 0 1 one_ne_zero
      have e : Af 0 1 one_ne_zero = Homeomorph.refl ℂ :=
        Homeomorph.ext fun z => by rw [af_apply]; simp
      rw [e] at hK₁
      obtain ⟨b, b1, b2⟩ :=
        of_bel (φ := Homeomorph.refl ℂ) hK₁ le_rfl one_pos
          (.of_forall fun z => bel_id le_rfl z)
      exact
        ⟨Homeomorph.refl ℂ, b, b1, by simpa using b2, fun _ _ => rfl, fun z hz =>
          ⟨(HC.cs_subset _ _ _ (hNc hz)).1, rfl⟩,
          .of_forall fun z _ => differentiableAt_id⟩
    · have hd0 : 0 < ‖h' - h‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
      have e1 : (L + 1) * ‖h' - h‖ / d₁ ≤ C * ‖h' - h‖ :=
        by
        have : 0 ≤ (L + 1) * (1 / (t / 3)) * ‖h' - h‖ := by positivity
        have e :
          C * ‖h' - h‖ =
            (L + 1) * ‖h' - h‖ / d₁ + (L + 1) * (1 / (t / 3)) * ‖h' - h‖ :=
          by rw [hC]; ring
        linarith
      have e2 : (L + 1) * ‖h' - h‖ / (t / 3) ≤ C * ‖h' - h‖ :=
        by
        have : 0 ≤ (L + 1) * (1 / d₁) * ‖h' - h‖ := by positivity
        have e :
          C * ‖h' - h‖ =
            (L + 1) * ‖h' - h‖ / (t / 3) + (L + 1) * (1 / d₁) * ‖h' - h‖ :=
          by rw [hC]; ring
        linarith
      have e3 : L * ‖h - h'‖ ≤ (L + 1) * ‖h' - h‖ := by rw [norm_sub_rev]; nlinarith
      obtain ⟨D, b, b1, b2, b3, -, b5, b6⟩ :=
        hcl q q' x x.property n1.pair.diff n1'.pair.diff
          (fun w hw => (n5 w hw).1.trans (min_le_left _ _))
          (fun w hw => (n5 w hw).2.trans (min_le_left _ _))
          (pcls K q1 (n3.trans q2) hx (by linarith) (by linarith))
          (pcls K' q1' (n3'.trans q2') hx' (by linarith) (by linarith))
          ((L + 1) * ‖h' - h‖) (by positivity) ((div_lt_one hd₁).1 (e1.trans_lt hk1))
          fun w hw => by rw [norm_sub_rev]; exact (n7 w hw).trans e3
      have n4' := n4.trans (min_le_right _ _)
      obtain ⟨E, b', f1, f2, f3, f4, f5⟩ :=
        glueT (ρ₂ := a ^ 2 + t / 3) (ρ₃ := a ^ 2 + 2 * t / 3) n1 n1' ha hφ c1 c3
          (fun z hz => (c4 z hz).2) b1 (b2.trans e1) hk1 b3 (by linarith)
          (by linarith) (by linarith) (by linarith)
          (by
            rw [show a ^ 2 + 2 * t / 3 - (a ^ 2 + t / 3) = t / 3 by ring,
              norm_sub_rev]
            exact (div_le_div_of_nonneg_right (n6.trans e3) (by positivity)).trans e2)
          (by linarith) (by linarith) b5 b6
      refine ⟨E, b', f1, f2, f3, fun z hz => ?_, ?_⟩
      · obtain ⟨w, hw, rfl⟩ := n2 hz
        obtain ⟨w', hw', g1, g2⟩ := f4 w hw
        dsimp only
        rw [g2, g1]
        exact
          ⟨hQU (by rw [← hφ.image]; exact mem_image_of_mem φ (n1'.q_mem hw')), rfl⟩
      · filter_upwards [f5] with z f5 hz
        refine f5 (q1.subset (hz 0)) ?_
        rw [← K.kf.1, hKf]
        exact mem_image_of_mem (fun z => (χ z - v) / (a : ℂ) ^ 2) hz
  obtain ⟨E, b', f1, f2, f3, f4, f5⟩ := main
  have hid : ∀ z : ℂ, r < ‖z‖ → E z = z := fun z hz =>
    f3 z fun hz' =>
      hz.not_ge
        (mem_closedBall_zero_iff.1 (hr (image_mono ball_subset_closedBall hz')))
  obtain ⟨b, g1, g2, g3, g4, g5⟩ :=
    fin K f1 f2 hk1 hid hN n2
      (fun z hz => (HC.fn_diff h').1.differentiableAt (hUo.mem_nhds (f4 z hz).1))
      (fun z hz => (f4 z hz).2) q1.isCompact_Kf f5
  exact ⟨b, E, g1, g2, g3, g4, g5, f4⟩

end MLC.Dh
