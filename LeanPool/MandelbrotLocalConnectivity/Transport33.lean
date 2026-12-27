/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AnnulE
public import LeanPool.MandelbrotLocalConnectivity.Centers

/-! # The loop length under a quasiconformal map: [Jas26b, Lemma 3.3] and its use in (12.4)

Section 12.4 applies Lemma 3.3 to `ℂ \ (PBar_l ∪ h⁻¹{z_i : i ≢ 1})`. Lemma 3.3 is stated for the
domain `Y` of a parameter `c` as in Proposition 3.1(a), so it does not cover
this case literally. `loopLen_qc` is the general statement: `K` is a full continuum with more than
one point, `E` is a finite set outside `K`, and `H` is a
`κ`-quasiconformal homeomorphism of the plane; then `𝓛(H(K), H(E)) ≤ κ 𝓛(K, E)`. No dynamics and
no further hypothesis is needed. `𝓛` is `Annul.loopLen`, the quantity
of Definition 3.2; `loopBound_qc` gives the bound in the form `Bound.LoopBound` in which Lemma 3.4
uses it.

ACCEPTED hypotheses: `FinOrb.CuspUniformization`, `Schoenflies`, `JordanIndex`, `ExtRiemann` (as
in `MLC/AnnulE.lean`) and `RingQc` (quasi-invariance of moduli).
Proved: `H` respects inside and outside of simple closed curves (`Encl.map`), the lift to the
universal coverings conjugates the deck transformations of the two core
curves up to the orientation (`Core.exists_lift`), and (3.1) in the two directions that are used
(`Core.exists_disp` with `Kind.sub_strip`, `Core.loopLen_le_of_strip`). -/

@[expose] public section

open Set Filter Topology Complex Metric MeasureTheory
open scoped Real ComplexConjugate ENNReal
namespace MLC.Annul
open MLC.Harnack MLC.ArmLoop MLC.Cusp

variable {K E : Set ℂ} {φ Θ : ℂ → ℂ}

/-! ## 1. Simple closed curves under a homeomorphism of the plane -/

lemma wind_const_curve {a x : ℂ} (h : a ≠ x) : wind (fun _ => a) x = 0 :=
  by
  have h6 :=
    wind_eq (J := fun _ => a) (q := x) (L := fun _ => log (a - x)) continuousOn_const
      fun _ _ => exp_log (sub_ne_zero.2 h)
  rw [sub_self] at h6
  exact (mul_eq_zero.1 h6.symm).resolve_left two_pi_I_ne_zero

/-- A closed curve that does not wind around `x` is contractible in `ℂ \ {x}`. -/
lemma htpy_of_wind_zero {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) {x : ℂ}
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ x) (h : wind J x = 0) :
    FreeHtpy { x }ᶜ J (fun _ => J 0) :=
  by
  obtain ⟨L, h1, h2⟩ := exists_log_path hJ hx
  have h3 := wind_eq h1 h2
  rw [h, mul_zero, sub_eq_zero] at h3
  have hre : ContinuousOn (fun z : ℂ => (z.re : ℂ)) (Icc 0 1 ×ℂ Icc 0 1) :=
    (by fun_prop : Continuous fun z : ℂ => (z.re : ℂ)).continuousOn
  have hL : ContinuousOn (fun z : ℂ => L z.im) (Icc 0 1 ×ℂ Icc 0 1) :=
    h1.comp continuous_im.continuousOn fun z hz => hz.2
  refine
    ⟨fun z => x + exp ((1 - z.re) * L z.im + z.re * L 0), ?_, fun z _ => ?_, fun t ht => ?_,
      fun t _ => ?_, fun s _ => ?_⟩
  · exact
      continuousOn_const.add
        (((continuousOn_const.sub hre).mul hL).add (hre.mul continuousOn_const)).cexp
  · simp [exp_ne_zero]
  · simp [h2 t ht]
  · simp [h2 0 z0]
  · simp [h3]

lemma wind_zero_map (H : ℂ ≃ₜ ℂ) {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) {x : ℂ}
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ x) (h : wind J x = 0) :
    wind (fun t => H (J t)) (H x) = 0 :=
  by
  have h1 :=
    (htpy_of_wind_zero hJ hx h).map H.continuous (Y' := {H x}ᶜ) fun z hz h =>
      hz (H.injective h)
  rw [h1.wind_eq (x := H x) (by simp)]
  exact wind_const_curve fun h => hx 0 z0 (H.injective h)

lemma Encl.off {J : ℝ → ℂ} (h : Encl K E J) {x : ℂ} (hx : x ∈ K ∪ E) :
    ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ x := fun t ht he => h.avoid t ht (he ▸ hx)

/-- A homeomorphism of the plane respects "inside" and "outside". -/
lemma Encl.map (hJI : JordanIndex) (H : ℂ ≃ₜ ℂ) {J : ℝ → ℂ} (h : Encl K E J) :
    Encl (H '' K) (H '' E) (fun t => H (J t)) :=
  by
  have hc : ContinuousOn (fun t => H (J t)) (Icc 0 1) :=
    H.continuous.comp_continuousOn h.cont
  refine
    ⟨hc, by simp only [h.closed], fun s hs t ht he => h.inj hs ht (H.injective he),
      fun t ht => ?_, ?_, ?_⟩
  · rw [← image_union, mem_compl_iff, H.injective.mem_set_image]; exact h.avoid t ht
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ε, hε, hi⟩ :=
      hJI _ hc (by simp only [h.closed]) fun s hs t ht he => h.inj hs ht (H.injective he)
    have hoff := h.off (Or.inl hx)
    rcases hi (H x) fun t ht he => hoff t ht (H.injective he) with h1 | h1
    · have h2 := wind_zero_map H.symm hc (fun t ht he => hoff t ht (H.injective he)) h1
      simp only [H.symm_apply_apply] at h2
      rcases h.inside x hx with h3 | h3 <;> rw [h3] at h2 <;> simp at h2
    · rw [h1]; exact hε
  · rintro _ ⟨x, hx, rfl⟩
    exact wind_zero_map H h.cont (h.off (Or.inr hx)) (h.outside x hx)

/-! ## 2. The accepted fact -/

/--
**PROVED** (`RingD.ringQc_of_unif`; quasi-invariance of moduli). For a `κ`-quasiconformal
homeomorphism `h` of the plane, a lift `G` of `h` to an embedding of the ring
`{0 < Re s < m} / 2πi` into the ring `{0 < Re s < m'} / 2πi`, as an essential subring, satisfies
`m ≤ κ m'`. `G` is written in the logarithmic coordinate; `q` and `q'`
are locally injective holomorphic maps of the two rings to the plane, and `q' ∘ G = h ∘ q`.
Textbook content: quasiconformality with constant `κ` is a local property and is conformally
invariant [Lehto-Virtanen, Theorem I.9.1 and Section I.3], so `G` is
`κ`-quasiconformal; the modulus changes at most by the factor `κ` [LV, Section I.7]; an essential
subring has at most the modulus of the ring [LV, Section I.6.6].
-/
def RingQc : Prop :=
  ∀ (κ : ℝ) (h : ℂ ≃ₜ ℂ) (m m' : ℝ) (q q' G : ℂ → ℂ),
    1 ≤ κ →
      Centers.Qc κ h →
        0 < m →
          0 < m' →
            DifferentiableOn ℂ q (vstrip m) →
              (∀ s ∈ vstrip m, deriv q s ≠ 0) →
                (∀ s ∈ vstrip m, q (s + 2 * π * I) = q s) →
                  DifferentiableOn ℂ q' (vstrip m') →
                    (∀ s ∈ vstrip m', deriv q' s ≠ 0) →
                      (∀ s ∈ vstrip m', q' (s + 2 * π * I) = q' s) →
                        ContinuousOn G (vstrip m) →
                          InjOn G (vstrip m) →
                            MapsTo G (vstrip m) (vstrip m') →
                              (∀ s ∈ vstrip m, q' (G s) = h (q s)) →
                                ((∀ s ∈ vstrip m, G (s + 2 * π * I) = G s + 2 * π * I) ∨
                                    ∀ s ∈ vstrip m, G (s + 2 * π * I) = G s - 2 * π * I) →
                                  m ≤ κ * m'

/-! ## 3. The core curve of a strip -/

/-- the conformal map of the disk to the strip of width `h` around `s` -/
noncomputable def toStrip (h : ℝ) (s z : ℂ) : ℂ := s + (h / π : ℝ) * I * log ((1 + z) / (1 - z))

lemma cay_re {z : ℂ} (hz : ‖z‖ < 1) : 0 < ((1 + z) / (1 - z)).re := by
  have h0 : 1 - z ≠ 0 := one_sub_ne hz
  have h1 : ((1 + z) / (1 - z)).re = (1 - ‖z‖ ^ 2) / normSq (1 - z) := by
    rw [Complex.div_re, ← add_div, ← Complex.normSq_eq_norm_sq, normSq_apply z]; congr 1; simp; ring
  rw [h1]
  exact div_pos (by nlinarith [norm_nonneg z]) (normSq_pos.2 h0)

lemma toStrip_re {h : ℝ} (hh : 0 < h) (s : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    |(toStrip h s z).re - s.re| < h / 2 :=
  by
  have h1 := abs_arg_lt_pi_div_two_iff.2 (Or.inl (cay_re hz))
  have h2 : (toStrip h s z).re - s.re = -(h / π * ((1 + z) / (1 - z)).arg) := by
    rw [toStrip, mul_assoc, add_re, re_ofReal_mul]; simp [log_im]
  rw [h2, abs_neg, abs_mul, abs_of_pos (by positivity)]
  calc
    _ < h / π * (π / 2) := by gcongr
    _ = _ := by field_simp

lemma toStrip_deriv (h : ℝ) (s : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (toStrip h s)
      ((h / π : ℝ) * I *
        ((1 * (1 - z) - (1 + z) * (-1)) / (1 - z) ^ 2 / ((1 + z) / (1 - z))))
      z :=
  by
  have h0 : 1 - z ≠ 0 := one_sub_ne hz
  have h1 : HasDerivAt (fun z : ℂ => 1 + z) 1 z := (hasDerivAt_id' z).const_add 1
  have h2 : HasDerivAt (fun z : ℂ => 1 - z) (-1) z := (hasDerivAt_id' z).const_sub 1
  exact (((h1.div h2 h0).clog (Or.inl (cay_re hz))).const_mul _).const_add s

/--
In the image of a strip of width `h` the hyperbolic density at the center line is at most `π / h`.
-/
lemma lam_center {X : Set ℂ} {q : ℂ → ℂ} {J : Set ℝ} (hJ : IsOpen J)
    (hq : DifferentiableOn ℂ q (re ⁻¹' J)) (hm : MapsTo q (re ⁻¹' J) X) {h : ℝ} (hh : 0 < h)
    {s : ℂ} (hs : ∀ x : ℝ, |x - s.re| < h / 2 → x ∈ J) :
    lam X (q s) * ‖deriv q s‖ ≤ π / h :=
  by
  have hp := Real.pi_pos
  have hmt : MapsTo (toStrip h s) (ball 0 1) (re ⁻¹' J) := fun z hz =>
    hs _ (toStrip_re hh s (mem_ball1.1 hz))
  have hd : DifferentiableOn ℂ (fun z => q (toStrip h s z)) (ball 0 1) :=
    hq.comp
      (fun z hz =>
        (toStrip_deriv h s (mem_ball1.1 hz)).differentiableAt.differentiableWithinAt)
      hmt
  have h0 : toStrip h s 0 = s := by simp [toStrip]
  have hsJ : s ∈ re ⁻¹' J := hs _ (by simpa using half_pos hh)
  have h1 := lam_mul_le hd (fun z hz => hm (hmt hz)) (t := 0) (mem_ball_self one_pos)
  have h2 : HasDerivAt (fun z => q (toStrip h s z)) (deriv q s * ((h / π : ℝ) * I * 2)) 0 :=
    by
    have h3 := toStrip_deriv h s (z := 0) (by simp)
    refine HasDerivAt.comp (h₂ := q) 0 ?_ (by convert h3 using 1; norm_num)
    rw [h0];
    exact (hq.differentiableAt ((hJ.preimage continuous_re).mem_nhds hsJ)).hasDerivAt
  rw [h2.deriv, h0, norm_mul, norm_mul, norm_mul, norm_I, norm_real,
    Real.norm_of_nonneg (by positivity)] at h1
  simp only [mul_one, norm_zero, Complex.norm_ofNat] at h1
  norm_num at h1
  rw [le_div_iff₀ hh]
  have h4 :
    lam X (q s) * ‖deriv q s‖ * h = lam X (q s) * (‖deriv q s‖ * (h / π * 2)) * (π / 2) :=
    by field_simp
  rw [h4]; nlinarith

/-- the vertical curve -/
lemma line_deriv {q : ℂ → ℂ} {J : Set ℝ} (hJ : IsOpen J)
    (hq : DifferentiableOn ℂ q (re ⁻¹' J)) {x : ℝ} (hx : x ∈ J) (t : ℝ) :
    HasDerivAt (fun t : ℝ => q (x + t * (2 * π * I)))
      (deriv q (x + t * (2 * π * I)) * (2 * π * I)) t :=
  by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := ofRealCLM.hasDerivAt
  have h3 := (h1.mul_const (2 * π * I : ℂ)).const_add (x : ℂ)
  rw [one_mul] at h3
  refine HasDerivAt.comp (h₂ := q) t ?_ h3
  exact
    (hq.differentiableAt
        ((hJ.preimage continuous_re).mem_nhds (by simpa using hx))).hasDerivAt

lemma line_len {X : Set ℂ} {q : ℂ → ℂ} {J : Set ℝ} (hJ : IsOpen J)
    (hq : DifferentiableOn ℂ q (re ⁻¹' J)) (hm : MapsTo q (re ⁻¹' J) X) {h x : ℝ}
    (hh : 0 < h) (hs : ∀ y : ℝ, |y - x| < h / 2 → y ∈ J) :
    len X (fun t => q (x + t * (2 * π * I))) ≤ ENNReal.ofReal (2 * π ^ 2 / h) :=
  by
  have hp := Real.pi_pos
  have hx : x ∈ J := hs x (by simpa using half_pos hh)
  have h1 :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ENNReal.ofReal
          (lam X (q (x + t * (2 * π * I))) *
            ‖deriv (fun t : ℝ => q (x + t * (2 * π * I))) t‖) ≤
        ENNReal.ofReal (2 * π ^ 2 / h) :=
    fun t _ => by
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := lam_center hJ hq hm hh (s := x + t * (2 * π * I)) (by simpa using hs)
    rw [(line_deriv hJ hq hx t).deriv, norm_mul, ← mul_assoc]
    have h3 : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos hp]
    rw [h3]
    calc
      _ ≤ π / h * (2 * π) := by gcongr
      _ = _ := by ring
  refine (setLIntegral_mono' measurableSet_Icc h1).trans ?_
  simp

lemma line_smooth {q : ℂ → ℂ} {J : Set ℝ} (hJ : IsOpen J)
    (hq : DifferentiableOn ℂ q (re ⁻¹' J)) (h0 : ∀ s ∈ re ⁻¹' J, deriv q s ≠ 0) {x : ℝ}
    (hx : x ∈ J) : PwSmooth (fun t => q (x + t * (2 * π * I))) :=
  by
  have hS : IsOpen (re ⁻¹' J : Set ℂ) := hJ.preimage continuous_re
  have hmem : ∀ t : ℝ, (x + t * (2 * π * I) : ℂ) ∈ re ⁻¹' J := fun t => by simpa using hx
  have hcd : ContDiff ℝ 1 (fun t : ℝ => q (x + t * (2 * π * I))) :=
    by
    rw [contDiff_iff_contDiffAt]
    intro t
    have h1 : ContDiffAt ℝ 1 q (x + t * (2 * π * I)) :=
      ((hq.analyticAt (hS.mem_nhds (hmem t))).contDiffAt (n := 1)).restrict_scalars ℝ
    have h2 : ContDiff ℝ 1 (fun t : ℝ => (x + t * (2 * π * I) : ℂ)) :=
      contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const)
    exact ContDiffAt.comp (g := q) t h1 h2.contDiffAt
  refine
    ⟨hcd.continuous.continuousOn, ∅, fun a b _ hab _ _ => ⟨hcd.contDiffOn, fun t ht => ?_⟩⟩
  rw [(line_deriv hJ hq hx t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)]
  exact mul_ne_zero (h0 _ (hmem t)) two_pi_I_ne_zero

/-! ## 4. Lifts of the homeomorphism -/

/-- The lift of a homeomorphism `Y → Y'` to the universal coverings. -/
lemma lift_homeo {Y Y' : Set ℂ} {P P' : ℂ → ℂ} (hY : IsOpen Y) (hY' : IsOpen Y')
    (hP : Univ Y P) (hP' : Univ Y' P') (H : ℂ ≃ₜ ℂ) (hH : ∀ z, H z ∈ Y' ↔ z ∈ Y) {a b : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) (hab : P' b = H (P a)) :
    ∃ G : ℂ → ℂ,
      ContinuousOn G (ball 0 1) ∧
        MapsTo G (ball 0 1) (ball 0 1) ∧
          InjOn G (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, P' (G z) = H (P z)) ∧ G a = b :=
  by
  have hcv : Convex ℝ (ball (0 : ℂ) 1) := convex_ball _ _
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    hP'.lift_convex hY' hcv (H.continuous.comp_continuousOn hP.diff.continuousOn)
      (fun z hz => (hH _).2 (hP.maps hz)) ha (mem_ball1.1 hb) hab
  obtain ⟨F, f1, f2, f3, f4⟩ :=
    hP.lift_convex hY hcv (g := fun z => H.symm (P' z))
      (H.symm.continuous.comp_continuousOn hP'.diff.continuousOn)
      (fun z hz => (hH _).1 (by rw [H.apply_symm_apply]; exact hP'.maps hz)) hb
      (mem_ball1.1 ha) (by simp only [hab, H.symm_apply_apply])
  have gm : MapsTo G (ball 0 1) (ball 0 1) := fun z hz => mem_ball1.2 (g2 z hz)
  have h1 : ∀ z ∈ ball (0 : ℂ) 1, F (G z) = z :=
    lift_eq hcv.isPreconnected (q := P) (f1.comp g1 gm) continuousOn_id
      (fun z hz => hP.inj_near (f2 _ (gm hz)))
      (fun z hz => by rw [f3 _ (gm hz), g3 z hz]; exact H.symm_apply_apply _) ha
      (by rw [g4, f4])
  exact ⟨G, g1, gm, fun z hz w hw h => by rw [← h1 z hz, ← h1 w hw, h], g3, g4⟩

/-- The point of small displacement (from the proof of `loopBound`). -/
lemma Core.exists_disp (hS : Schoenflies) (hJI : JordanIndex) (hR : ExtRiemann)
    (hKc : IsCompact K) (hKn : IsConnected K) (hKf : IsPreconnected Kᶜ) (hKt : K.Nontrivial)
    (X : Ext K φ Θ) (hE : E.Finite) (hKE : Disjoint K E) {P T S Φ : ℂ → ℂ} {ρ : ℝ}
    (C : Core K E φ P T S Φ ρ) (hEρ : ∀ ζ ∈ vstrip ρ, φ (exp ζ) ∉ E) {L' : ℝ}
    (hL' : loopLen K E < L') : ∃ y ∈ ball (0 : ℂ) 1, dd y (T y) ≤ L' :=
  by
  have hL0 : 0 < L' := (loopLen_nonneg K E).trans_lt hL'
  have hρ := C.ρ_pos
  have hP := C.univ
  have hY : IsOpen (K ∪ E)ᶜ := (hKc.isClosed.union hE.isClosed).isOpen_compl
  have hYc := isConnected_Y X hE hKE
  obtain ⟨γ, hγ, hγl⟩ : ∃ γ, Around K E γ ∧ len (K ∪ E)ᶜ γ < ENNReal.ofReal L' :=
    by
    have hρ2 : 0 < ρ / 2 := by positivity
    have he := core_encl X hρ2 (by linarith) hKE hEρ
    have h1 : (⨅ γ ∈ {γ | Around K E γ}, len (K ∪ E)ᶜ γ) ≠ ⊤ :=
      ne_top_of_le_ne_top (core_len X hY hYc.isPreconnected hP hρ2 he.avoid)
        (iInf₂_le (core φ (ρ / 2))
          ⟨core_pw X hρ2, he.closed, he.avoid, _, he,
            FreeHtpy.refl he.cont he.avoid he.closed⟩)
    have h2 : (⨅ γ ∈ {γ | Around K E γ}, len (K ∪ E)ᶜ γ) < ENNReal.ofReal L' :=
      (ENNReal.lt_ofReal_iff_toReal_lt h1).2 hL'
    obtain ⟨γ, h3⟩ := iInf_lt_iff.1 h2
    obtain ⟨h4, h5⟩ := iInf_lt_iff.1 h3
    exact ⟨γ, h4, h5⟩
  obtain ⟨J, hJ, hγJ⟩ := hγ.htpy
  obtain ⟨r₀, hr₀, hcore⟩ := hJ.htpy_core hS hJI hR hKc hKn hKf hKt X
  set r := min ρ r₀ / 2 with hr
  have hm : 0 < min ρ r₀ := lt_min hρ hr₀
  have hr0 : 0 < r := by positivity
  have hrρ : r < ρ := by have := min_le_left ρ r₀; linarith
  have hrr : r < r₀ := by have := min_le_right ρ r₀; linarith
  have hmem : ∀ t : ℝ, (r + t * (2 * π * I) : ℂ) ∈ vstrip ρ := fun t =>
    by
    change (r + t * (2 * π * I) : ℂ).re ∈ Ioo 0 ρ
    simpa using ⟨hr0, hrρ⟩
  have hcl : Continuous fun t : ℝ => (r + t * (2 * π * I) : ℂ) :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have hδc : Continuous fun t : ℝ => Φ (r + t * (2 * π * I)) :=
    C.cont.comp_continuous hcl hmem
  have hδT : Φ (r + (1 : ℝ) * (2 * π * I)) = T (Φ (r + (0 : ℝ) * (2 * π * I))) := by
    rw [← C.eqv _ (hmem 0)]; congr 1; push_cast; ring
  have move :
    ∀ {R : ℂ → ℂ},
      DifferentiableOn ℂ R (ball 0 1) →
        MapsTo R (ball 0 1) (ball 0 1) →
          (∀ z ∈ ball (0 : ℂ) 1, P (R z) = P z) →
            ∀ {b δ : ℝ → ℂ},
              FreeHtpy (K ∪ E)ᶜ J b →
                ContinuousOn δ (Icc 0 1) →
                  (∀ t ∈ Icc (0 : ℝ) 1, ‖δ t‖ < 1) →
                    (∀ t ∈ Icc (0 : ℝ) 1, P (δ t) = b t) →
                      δ 1 = R (δ 0) → ∃ y ∈ ball (0 : ℂ) 1, dd y (R y) ≤ L' :=
    by
    intro R hR1 hR2 hR3 b δ hb k1 k2 k3 k4
    obtain ⟨δ₁, l1, l2, l3, l4⟩ := hb.symm.deck hP hY hR1.continuousOn hR2 hR3 k1 k2 k3 k4
    obtain ⟨δ₂, m1, m2, m3, m4⟩ := hγJ.symm.deck hP hY hR1.continuousOn hR2 hR3 l1 l2 l3 l4
    have h5 := (dd_le_len hP hY hγ.smooth m1 m2 m3).trans hγl.le
    rw [m4] at h5
    exact ⟨δ₂ 0, mem_ball1.2 (m2 0 z0), (ENNReal.ofReal_le_ofReal_iff hL0.le).1 h5⟩
  rcases hcore r hr0 hrr with h1 | h1
  · exact
      move C.aut.diff C.aut.maps C.deckT h1 hδc.continuousOn
        (fun t _ => mem_ball1.1 (C.maps (hmem t))) (fun t _ => C.lift _ (hmem t)) hδT
  · obtain ⟨y, hy, hd⟩ :=
      move C.aut.diff' C.aut.maps' C.deckS h1 (δ := fun t =>
        Φ (r + (1 - t : ℝ) * (2 * π * I)))
        (hδc.comp (continuous_const.sub continuous_id)).continuousOn
        (fun t _ => mem_ball1.1 (C.maps (hmem _))) (fun t _ => C.lift _ (hmem _))
        (by
          simp only [sub_self, sub_zero]
          rw [hδT, C.aut.left _ (C.maps (hmem 0))])
    exact ⟨S y, C.aut.maps' hy, by rw [C.aut.right y hy, dd_comm]; exact hd⟩

/--
The strip of the annular cover contains a strip of width `2π²/D` if some point is moved by at most
`D`.
-/
lemma Kind.sub_strip {J : Set ℝ} (hJ : Kind J) {D d : ℝ} (hD : 0 < D) (hd : d ≤ D)
    (h : ∀ h, J = Ioo 0 h → 2 * π ^ 2 ≤ h * d) :
    ∃ a : ℝ, ∀ x ∈ Ioo 0 (2 * π ^ 2 / D), a + x ∈ J :=
  by
  rcases hJ with ⟨w, h0, rfl⟩ | rfl | rfl
  · refine ⟨0, fun x hx => ⟨by linarith [hx.1], ?_⟩⟩
    have h1 : 2 * π ^ 2 / D ≤ w :=
      (div_le_iff₀ hD).2 ((h w rfl).trans (mul_le_mul_of_nonneg_left hd h0.le))
    linarith [hx.2]
  · exact ⟨0, fun x hx => by rw [mem_Ioi]; linarith [hx.1]⟩
  · exact ⟨-(2 * π ^ 2 / D), fun x hx => by rw [mem_Iio]; linarith [hx.2]⟩

/-- Two curves that go once up a periodic strip are freely homotopic. -/
lemma htpy_strip {Y : Set ℂ} {J : Set ℝ} (hJ : J.OrdConnected) {q : ℂ → ℂ}
    (hq : ContinuousOn q (re ⁻¹' J)) (hm : MapsTo q (re ⁻¹' J) Y)
    (hper : ∀ s ∈ re ⁻¹' J, q (s + 2 * π * I) = q s) {a b : ℝ → ℂ} (ha : Continuous a)
    (hb : Continuous b) (haJ : ∀ t, a t ∈ re ⁻¹' J) (hbJ : ∀ t, b t ∈ re ⁻¹' J)
    (ha1 : a 1 = a 0 + 2 * π * I) (hb1 : b 1 = b 0 + 2 * π * I) :
    FreeHtpy Y (fun t => q (a t)) (fun t => q (b t)) :=
  by
  have hconv : Convex ℝ (re ⁻¹' J : Set ℂ) := hJ.convex.linear_preimage reLm
  set M : ℂ → ℂ := fun z => ((1 - z.re : ℝ) : ℂ) * a z.im + ((z.re : ℝ) : ℂ) * b z.im with
    hM
  have hMm : MapsTo M (Icc 0 1 ×ℂ Icc 0 1) (re ⁻¹' J) := fun z hz =>
    by
    have := hconv (haJ z.im) (hbJ z.im) (sub_nonneg.2 hz.1.2) hz.1.1 (by ring)
    simpa only [real_smul] using this
  have hMc : Continuous M :=
    by
    have h1 : Continuous fun z : ℂ => a z.im := ha.comp continuous_im
    have h2 : Continuous fun z : ℂ => b z.im := hb.comp continuous_im
    have h3 : Continuous fun z : ℂ => ((1 - z.re : ℝ) : ℂ) := by fun_prop
    have h4 : Continuous fun z : ℂ => ((z.re : ℝ) : ℂ) := by fun_prop
    exact (h3.mul h1).add (h4.mul h2)
  refine
    ⟨fun z => q (M z), hq.comp hMc.continuousOn hMm, fun z hz => hm (hMm hz), fun t _ => ?_,
      fun t _ => ?_, fun s hs => ?_⟩
  · have : M (t * I) = a t := by simp [hM]
    simp only [this]
  · have : M (1 + t * I) = b t := by simp [hM]
    simp only [this]
  · have h1 : M (s + I) = M s + 2 * π * I :=
      by
      simp only [hM, add_re, ofReal_re, I_re, add_zero, add_im, ofReal_im, I_im, zero_add,
        ha1, hb1]
      push_cast; ring
    simp only [h1]
    exact hper _ (hMm ⟨by simpa using hs, by simp⟩)

/--
The annular cover of a core curve as a strip modulo `2πi`: `q = P ∘ χ` is the covering of `Y`, `ξ`
the inverse of `χ`.
-/
structure Strip (Y : Set ℂ) (P T χ ξ : ℂ → ℂ) (J : Set ℝ) : Prop where
  kind : Kind J
  univ : Univ Y P
  deck : ∀ z ∈ ball (0 : ℂ) 1, P (T z) = P z
  diff : DifferentiableOn ℂ χ (re ⁻¹' J)
  maps : MapsTo χ (re ⁻¹' J) (ball 0 1)
  diff' : DifferentiableOn ℂ ξ (ball 0 1)
  maps' : MapsTo ξ (ball 0 1) (re ⁻¹' J)
  left : ∀ s ∈ re ⁻¹' J, ξ (χ s) = s
  right : ∀ z ∈ ball (0 : ℂ) 1, χ (ξ z) = z
  eqv : ∀ s ∈ re ⁻¹' J, χ (s + 2 * π * I) = T (χ s)

namespace Strip
variable {Y : Set ℂ} {P T χ ξ : ℂ → ℂ} {J : Set ℝ} (Q : Strip Y P T χ ξ J)
include Q

lemma isOpen : IsOpen (re ⁻¹' J : Set ℂ) := Q.kind.isOpen.preimage continuous_re

lemma q_diff : DifferentiableOn ℂ (fun s => P (χ s)) (re ⁻¹' J) := Q.univ.diff.comp Q.diff Q.maps

lemma q_maps : MapsTo (fun s => P (χ s)) (re ⁻¹' J) Y := fun _ hs => Q.univ.maps (Q.maps hs)

lemma q_deriv : ∀ s ∈ re ⁻¹' J, deriv (fun s => P (χ s)) s ≠ 0 := fun s hs =>
  by
  have hd := (Q.diff.differentiableAt (Q.isOpen.mem_nhds hs)).hasDerivAt
  have hn := isOpen_ball.mem_nhds (Q.maps hs)
  have h1 := HasDerivAt.comp (h₂ := P) s (Q.univ.diff.differentiableAt hn).hasDerivAt hd
  have h2 := HasDerivAt.comp (h₂ := ξ) s (Q.diff'.differentiableAt hn).hasDerivAt hd
  have h3 : deriv ξ (χ s) * deriv χ s = 1 :=
    (h2.congr_of_eventuallyEq
          (by
            filter_upwards [Q.isOpen.mem_nhds hs] with y hy using
              (Q.left y hy).symm)).unique
      (hasDerivAt_id' s)
  have h4 : deriv (fun s => P (χ s)) s = deriv P (χ s) * deriv χ s := h1.deriv
  rw [h4]
  exact
    mul_ne_zero (Q.univ.deriv_ne _ (Q.maps hs)) (right_ne_zero_of_mul (h3 ▸ one_ne_zero))

lemma q_per : ∀ s ∈ re ⁻¹' J, P (χ (s + 2 * π * I)) = P (χ s) := fun s hs => by
  rw [Q.eqv s hs, Q.deck _ (Q.maps hs)]

omit Q in
lemma add : ∀ s ∈ re ⁻¹' J, s + 2 * π * I ∈ re ⁻¹' J := fun s hs => by
  have : (s + 2 * π * I).re = s.re := by simp
  rw [mem_preimage, this]; exact hs

lemma ξT : ∀ z ∈ ball (0 : ℂ) 1, ξ (T z) = ξ z + 2 * π * I := fun z hz => by
  have h1 := Q.eqv _ (Q.maps' hz)
  rw [Q.right z hz] at h1
  rw [← h1, Q.left _ (add _ (Q.maps' hz))]

end Strip

lemma mem_line {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) (t : ℝ) :
    (r + t * (2 * π * I) : ℂ) ∈ vstrip ρ :=
  by
  change (r + t * (2 * π * I) : ℂ).re ∈ Ioo 0 ρ
  simpa using ⟨hr, hrρ⟩

lemma cont_line (x : ℝ) : Continuous fun t : ℝ => (x + t * (2 * π * I) : ℂ) :=
  continuous_const.add (continuous_ofReal.mul continuous_const)

/-- the vertical curve of the strip is freely homotopic to the core curve -/
lemma Core.strip_htpy {P T S Φ χ ξ : ℂ → ℂ} {ρ : ℝ} (C : Core K E φ P T S Φ ρ) {J : Set ℝ}
    (Q : Strip (K ∪ E)ᶜ P T χ ξ J) {x r : ℝ} (hx : x ∈ J) (hr : 0 < r) (hrρ : r < ρ) :
    FreeHtpy (K ∪ E)ᶜ (fun t => P (χ (x + t * (2 * π * I)))) (core φ r) :=
  by
  have hc : Continuous fun t : ℝ => (r + t * (2 * π * I) : ℂ) := cont_line r
  have hc1 : Continuous fun t : ℝ => Φ (r + t * (2 * π * I)) :=
    C.cont.comp_continuous hc (mem_line hr hrρ)
  have hb : Continuous fun t : ℝ => ξ (Φ (r + t * (2 * π * I))) :=
    Q.diff'.continuousOn.comp_continuous hc1 fun t => C.maps (mem_line hr hrρ t)
  have hb1 :
    ξ (Φ (r + (1 : ℝ) * (2 * π * I))) = ξ (Φ (r + (0 : ℝ) * (2 * π * I))) + 2 * π * I := by
    rw [← Q.ξT _ (C.maps (mem_line hr hrρ 0)), ← C.eqv _ (mem_line hr hrρ 0)]; congr 2;
    push_cast; ring
  have ha : Continuous fun t : ℝ => (x + t * (2 * π * I) : ℂ) := cont_line x
  have haJ : ∀ t : ℝ, (x + t * (2 * π * I) : ℂ) ∈ re ⁻¹' J := fun t => by simpa using hx
  have hbJ : ∀ t : ℝ, ξ (Φ (r + t * (2 * π * I))) ∈ re ⁻¹' J := fun t =>
    Q.maps' (C.maps (mem_line hr hrρ t))
  have ha1 :
    (x + (1 : ℝ) * (2 * π * I) : ℂ) = (x + (0 : ℝ) * (2 * π * I) : ℂ) + 2 * π * I := by
    push_cast; ring
  have h1 :=
    htpy_strip (Y := (K ∪ E)ᶜ) (q := fun s => P (χ s)) (a := fun t : ℝ =>
      (x + t * (2 * π * I) : ℂ)) (b := fun t : ℝ => ξ (Φ (r + t * (2 * π * I))))
      Q.kind.ordConnected Q.q_diff.continuousOn Q.q_maps Q.q_per ha hb haJ hbJ ha1 hb1
  have h2 : (fun t : ℝ => P (χ (ξ (Φ (r + t * (2 * π * I)))))) = core φ r :=
    funext fun t => by
      rw [Q.right _ (C.maps (mem_line hr hrρ t)), C.lift _ (mem_line hr hrρ t)]; rfl
  rw [h2] at h1; exact h1

/-- A strip of width `h` in the annular cover bounds the loop length by `2π²/h`. -/
lemma Core.loopLen_le_of_strip (X : Ext K φ Θ) (hKE : Disjoint K E) {P T S Φ χ ξ : ℂ → ℂ}
    {ρ : ℝ} (C : Core K E φ P T S Φ ρ) (hEρ : ∀ ζ ∈ vstrip ρ, φ (exp ζ) ∉ E) {J : Set ℝ}
    (Q : Strip (K ∪ E)ᶜ P T χ ξ J) {h x : ℝ} (hh : 0 < h)
    (hs : ∀ y : ℝ, |y - x| < h / 2 → y ∈ J) : loopLen K E ≤ 2 * π ^ 2 / h :=
  by
  have hJo := Q.kind.isOpen
  have hx : x ∈ J := hs x (by simpa using half_pos hh)
  have hρ := C.ρ_pos
  have hl : ∀ t : ℝ, (x + t * (2 * π * I) : ℂ) ∈ re ⁻¹' J := fun t => by simpa using hx
  have he := core_encl X (half_pos hρ) (by linarith) hKE hEρ
  have hclosed : P (χ (x + (0 : ℝ) * (2 * π * I))) = P (χ (x + (1 : ℝ) * (2 * π * I))) := by
    rw [← Q.q_per _ (hl 0)]; congr 2; push_cast; ring
  have hsm := line_smooth hJo Q.q_diff Q.q_deriv hx
  have hA : Around K E (fun t => P (χ (x + t * (2 * π * I)))) :=
    ⟨hsm, hclosed, fun t _ => Q.q_maps (hl t), _, he,
      C.strip_htpy Q hx (half_pos hρ) (half_lt_self hρ)⟩
  exact
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((iInf₂_le _ hA).trans (line_len hJo Q.q_diff Q.q_maps hh hs))

lemma Core.exists_Strip (X : Ext K φ Θ) {P T S Φ : ℂ → ℂ} {ρ : ℝ}
    (C : Core K E φ P T S Φ ρ) :
    ∃ J χ ξ,
      Strip (K ∪ E)ᶜ P T χ ξ J ∧
        ∀ h, J = Ioo 0 h → ∀ x ∈ ball (0 : ℂ) 1, 2 * π ^ 2 ≤ h * dd x (T x) :=
  by
  obtain ⟨J, hJ, χ, ξ, a1, a2, a3, a4, a5, a6, a7, a8⟩ := exists_strip C.aut (C.no_fix X)
  exact ⟨J, χ, ξ, ⟨hJ, C.univ, C.deckT, a1, a2, a3, a4, a5, a6, a7⟩, a8⟩

/-- the universal covering of `ℂ \ (K ∪ E)` -/
lemma exists_univ (hU : MLC.FinOrb.CuspUniformization) (hKc : IsCompact K)
    (hKn : K.Nonempty) (X : Ext K φ Θ) (hE : E.Finite) (hKE : Disjoint K E)
    (hE0 : E.Nonempty) : ∃ P, Univ (K ∪ E)ᶜ P :=
  by
  obtain ⟨x, hx⟩ := hKn
  obtain ⟨w, hw⟩ := hE0
  have hY : IsOpen (K ∪ E)ᶜ := (hKc.isClosed.union hE.isClosed).isOpen_compl
  have hYc := isConnected_Y X hE hKE
  have hxw : x ≠ w := fun h => Set.disjoint_left.1 hKE hx (h ▸ hw)
  obtain ⟨p, hp⟩ :=
    hU _ w hY hYc (fun h => h (Or.inr hw))
      (by
        have h1 : (K ∪ E \ { w })ᶜ ∈ 𝓝 w :=
          (hKc.isClosed.union (hE.subset sdiff_subset).isClosed).isOpen_compl.mem_nhds
            (by
              rintro (h | h)
              · exact Set.disjoint_left.1 hKE h hw
              · exact h.2 rfl)
        filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with z h2 h3
        rintro (h | h)
        · exact h2 (Or.inl h)
        · exact h2 (Or.inr ⟨h, h3⟩))
      ⟨x, hxw, fun h => h (Or.inl hx)⟩
  exact ⟨_, hp.toCov.univ UpperHalfPlane.I⟩

lemma exists_core' (hU : MLC.FinOrb.CuspUniformization) (hKc : IsCompact K)
    (hKn : K.Nonempty) (X : Ext K φ Θ) (hE : E.Finite) (hKE : Disjoint K E)
    (hE0 : E.Nonempty) :
    ∃ P T S Φ ρ, Core K E φ P T S Φ ρ ∧ ∀ ζ ∈ vstrip ρ, φ (exp ζ) ∉ E :=
  by
  obtain ⟨P, hP⟩ := exists_univ hU hKc hKn X hE hKE hE0
  have hY : IsOpen (K ∪ E)ᶜ := (hKc.isClosed.union hE.isClosed).isOpen_compl
  obtain ⟨ρ, hρ, hfar⟩ :=
    X.far hE.isClosed.isOpen_compl fun y hy h => Set.disjoint_left.1 hKE hy h
  have hEρ : ∀ ζ ∈ vstrip ρ, φ (exp ζ) ∉ E := fun ζ hζ =>
    hfar _ (one_lt_exp_of hζ) (exp_lt_of hζ)
  obtain ⟨T, S, Φ, C⟩ := exists_core X hY (isConnected_Y X hE hKE).isPreconnected hP hρ hEρ
  exact ⟨P, T, S, Φ, ρ, C, hEρ⟩

/-- Without marked points the loop length is `0`. -/
lemma loopLen_no_marks (X : Ext K φ Θ) : loopLen K ∅ = 0 :=
  by
  have hJo : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hS : IsOpen (re ⁻¹' Ioi (0 : ℝ) : Set ℂ) := hJo.preimage continuous_re
  have h1 : ∀ s : ℂ, s ∈ re ⁻¹' Ioi (0 : ℝ) → 1 < ‖exp s‖ := fun s hs => by
    rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.2 hs
  have hq : DifferentiableOn ℂ (fun s => φ (exp s)) (re ⁻¹' Ioi (0 : ℝ)) :=
    X.φ_diff.comp differentiable_exp.differentiableOn fun s hs => h1 s hs
  have hm : MapsTo (fun s => φ (exp s)) (re ⁻¹' Ioi (0 : ℝ)) (K ∪ ∅)ᶜ := fun s hs => by
    rw [union_empty]; exact X.φ_notMem _ (h1 s hs)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (loopLen_nonneg _ _)
  have hp := Real.pi_pos
  have hh : 0 < 2 * π ^ 2 / ε := by positivity
  have he : Encl K ∅ (core φ (2 * π ^ 2 / ε / 2)) :=
    core_encl X (half_pos hh) (half_lt_self hh) (disjoint_empty K) fun _ _ h => h
  have h2 :=
    line_len hJo hq hm hh (x := 2 * π ^ 2 / ε / 2) fun y hy => by
      rw [mem_Ioi]
      linarith [(abs_lt.1 hy).1]
  refine
    (loopLen_le he (core_pw X (half_pos hh)) hε.le
          (h2.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))).trans
      (by linarith)
  field_simp

/--
A simple closed curve around `K` lifts to the universal covering to a path from `x` to `R x`,
where `R` is the deck transformation `T` of the core curve or its inverse.
-/
lemma Core.match_loop (hS : Schoenflies) (hJI : JordanIndex) (hR : ExtRiemann)
    (hKc : IsCompact K) (hKn : IsConnected K) (hKf : IsPreconnected Kᶜ) (hKt : K.Nontrivial)
    (X : Ext K φ Θ) (hE : E.Finite) {P T S Φ χ ξ : ℂ → ℂ} {ρ : ℝ} (C : Core K E φ P T S Φ ρ)
    {J : Set ℝ} (Q : Strip (K ∪ E)ᶜ P T χ ξ J) {γ : ℝ → ℂ} (hγ : Encl K E γ) :
    ∃ (R : ℂ → ℂ) (δ : ℝ → ℂ),
      ContinuousOn R (ball 0 1) ∧
        MapsTo R (ball 0 1) (ball 0 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1, P (R z) = P z) ∧
            ((∀ z ∈ ball (0 : ℂ) 1, ξ (R z) = ξ z + 2 * π * I) ∨
                ∀ z ∈ ball (0 : ℂ) 1, ξ (R z) = ξ z - 2 * π * I) ∧
              ContinuousOn δ (Icc 0 1) ∧
                (∀ t ∈ Icc (0 : ℝ) 1, ‖δ t‖ < 1) ∧
                  (∀ t ∈ Icc (0 : ℝ) 1, P (δ t) = γ t) ∧ δ 1 = R (δ 0) :=
  by
  have hρ := C.ρ_pos
  have hP := C.univ
  have hY : IsOpen (K ∪ E)ᶜ := (hKc.isClosed.union hE.isClosed).isOpen_compl
  obtain ⟨r₀, hr₀, hcore⟩ := hγ.htpy_core hS hJI hR hKc hKn hKf hKt X
  obtain ⟨r, hr0, hr1⟩ := exists_between (lt_min hρ hr₀)
  have hrρ : r < ρ := hr1.trans_le (min_le_left _ _)
  have hmem := mem_line hr0 hrρ
  have hδc : Continuous fun t : ℝ => Φ (r + t * (2 * π * I)) :=
    C.cont.comp_continuous (cont_line r) hmem
  have hδT : Φ (r + (1 : ℝ) * (2 * π * I)) = T (Φ (r + (0 : ℝ) * (2 * π * I))) := by
    rw [← C.eqv _ (hmem 0)]; congr 1; push_cast; ring
  rcases hcore r hr0 (hr1.trans_le (min_le_right _ _)) with h1 | h1
  · obtain ⟨δ, l1, l2, l3, l4⟩ :=
      h1.symm.deck hP hY C.aut.diff.continuousOn C.aut.maps C.deckT hδc.continuousOn
        (fun t _ => mem_ball1.1 (C.maps (hmem t))) (fun t _ => C.lift _ (hmem t)) hδT
    exact ⟨T, δ, C.aut.diff.continuousOn, C.aut.maps, C.deckT, Or.inl Q.ξT, l1, l2, l3, l4⟩
  · obtain ⟨δ, l1, l2, l3, l4⟩ :=
      h1.symm.deck hP hY C.aut.diff'.continuousOn C.aut.maps' C.deckS (δ₀ := fun t =>
        Φ (r + (1 - t : ℝ) * (2 * π * I)))
        (hδc.comp (continuous_const.sub continuous_id)).continuousOn
        (fun t _ => mem_ball1.1 (C.maps (hmem _))) (fun t _ => C.lift _ (hmem _))
        (by
          simp only [sub_self, sub_zero]
          rw [hδT, C.aut.left _ (C.maps (hmem 0))])
    refine
      ⟨S, δ, C.aut.diff'.continuousOn, C.aut.maps', C.deckS, Or.inr fun z hz => ?_, l1, l2,
        l3, l4⟩
    have h2 := Q.ξT _ (C.aut.maps' hz)
    rw [C.aut.right z hz] at h2
    rw [h2]; ring

/-- The lift `G` of `H` that conjugates the deck transformations of the two core curves. -/
lemma Core.exists_lift {K' E' : Set ℂ} {_φ' : ℂ → ℂ} {P T S Φ P' R : ℂ → ℂ} {ρ : ℝ}
    (C : Core K E φ P T S Φ ρ) (hY : IsOpen (K ∪ E)ᶜ) (hY' : IsOpen (K' ∪ E')ᶜ)
    (hP' : Univ (K' ∪ E')ᶜ P') (H : ℂ ≃ₜ ℂ) (hH : ∀ z, H z ∈ (K' ∪ E')ᶜ ↔ z ∈ (K ∪ E)ᶜ)
    (r1 : ContinuousOn R (ball 0 1)) (_r2 : MapsTo R (ball 0 1) (ball 0 1))
    (r3 : ∀ z ∈ ball (0 : ℂ) 1, P' (R z) = P' z) {r : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    {δ : ℝ → ℂ} (d1 : ContinuousOn δ (Icc 0 1)) (d2 : ∀ t ∈ Icc (0 : ℝ) 1, ‖δ t‖ < 1)
    (d3 : ∀ t ∈ Icc (0 : ℝ) 1, P' (δ t) = H (core φ r t)) (d4 : δ 1 = R (δ 0)) :
    ∃ G : ℂ → ℂ,
      ContinuousOn G (ball 0 1) ∧
        MapsTo G (ball 0 1) (ball 0 1) ∧
          InjOn G (ball 0 1) ∧
            (∀ z ∈ ball (0 : ℂ) 1, P' (G z) = H (P z)) ∧
              ∀ z ∈ ball (0 : ℂ) 1, G (T z) = R (G z) :=
  by
  have hmem := mem_line hr hrρ
  have hδc : Continuous fun t : ℝ => Φ (r + t * (2 * π * I)) :=
    C.cont.comp_continuous (cont_line r) hmem
  have hδT : Φ (r + (1 : ℝ) * (2 * π * I)) = T (Φ (r + (0 : ℝ) * (2 * π * I))) := by
    rw [← C.eqv _ (hmem 0)]; congr 1; push_cast; ring
  have hball : ∀ t : ℝ, Φ (r + t * (2 * π * I)) ∈ ball (0 : ℂ) 1 := fun t => C.maps (hmem t)
  obtain ⟨G, g1, g2, g3, g4, g5⟩ :=
    lift_homeo hY hY' C.univ hP' H hH (hball 0) (mem_ball1.2 (d2 0 z0))
      (by rw [d3 0 z0, C.lift _ (hmem 0)]; rfl)
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, δ t = G (Φ (r + t * (2 * π * I))) :=
    lift_eq isPreconnected_Icc (q := P') d1 (g1.comp_continuous hδc hball).continuousOn
      (fun t ht => hP'.inj_near (d2 t ht))
      (fun t ht => by rw [d3 t ht, g4 _ (hball t), C.lift _ (hmem t)]; rfl) z0 g5.symm
  refine
    ⟨G, g1, g2, g3, g4,
      lift_eq (convex_ball (0 : ℂ) 1).isPreconnected (q := P')
        (g1.comp C.aut.diff.continuousOn C.aut.maps) (r1.comp g1 g2)
        (fun z hz => hP'.inj_near (mem_ball1.1 (g2 (C.aut.maps hz))))
        (fun z hz => by rw [g4 _ (C.aut.maps hz), C.deckT z hz, r3 _ (g2 hz), g4 z hz])
        (hball 0) ?_⟩
  rw [← hδT, ← h1 1 z1, d4, h1 0 z0]

/-- the comparison of the two strips -/
lemma strip_final (hQ : RingQc) {H : ℂ ≃ₜ ℂ} {κ : ℝ} (hκ : 1 ≤ κ) (hH : Centers.Qc κ H)
    {Y : Set ℂ} {P T χ ξ : ℂ → ℂ} {J : Set ℝ} (Q : Strip Y P T χ ξ J)
    {P' T' S' Φ' χ' ξ' G R : ℂ → ℂ} {ρ' : ℝ} {J' : Set ℝ} (C' : Core K E φ P' T' S' Φ' ρ')
    (Q' : Strip (K ∪ E)ᶜ P' T' χ' ξ' J') (X : Ext K φ Θ) (hKE : Disjoint K E)
    (hEρ' : ∀ ζ ∈ vstrip ρ', φ (exp ζ) ∉ E) (g1 : ContinuousOn G (ball 0 1))
    (g2 : MapsTo G (ball 0 1) (ball 0 1)) (g3 : InjOn G (ball 0 1))
    (g4 : ∀ z ∈ ball (0 : ℂ) 1, P' (G z) = H (P z))
    (g5 : ∀ z ∈ ball (0 : ℂ) 1, G (T z) = R (G z))
    (r4 :
      (∀ z ∈ ball (0 : ℂ) 1, ξ' (R z) = ξ' z + 2 * π * I) ∨
        ∀ z ∈ ball (0 : ℂ) 1, ξ' (R z) = ξ' z - 2 * π * I)
    {B : ℝ} (hB : 0 < B) {a : ℝ} (ha : ∀ x ∈ Ioo 0 (2 * π ^ 2 / (B / κ)), a + x ∈ J) :
    loopLen K E ≤ B := by
  have hp := Real.pi_pos
  have hκ0 : 0 < κ := by linarith
  have big : ∀ x : ℝ, (∀ y : ℝ, |y - x| < 2 * π ^ 2 / B / 2 → y ∈ J') → loopLen K E ≤ B :=
    fun x hx =>
    by
    refine (C'.loopLen_le_of_strip X hKE hEρ' Q' (by positivity) hx).trans (le_of_eq ?_)
    field_simp
  have hb : 0 < 2 * π ^ 2 / B := by positivity
  rcases Q'.kind with ⟨w, h0, e⟩ | e | e
  · set m := 2 * π ^ 2 / (B / κ) with hm
    have hm0 : 0 < m := by positivity
    have hsh : MapsTo (fun s : ℂ => (a : ℂ) + s) (vstrip m) (re ⁻¹' J) := fun s hs =>
      by
      have : ((a : ℂ) + s).re = a + s.re := by simp
      rw [mem_preimage, this]; exact ha _ hs
    have hstrip : re ⁻¹' J' = vstrip w := by rw [e]; rfl
    have hadd : ∀ s : ℂ, (a : ℂ) + (s + 2 * π * I) = a + s + 2 * π * I := fun s => by ring
    have hbl : MapsTo (fun s : ℂ => χ (a + s)) (vstrip m) (ball 0 1) := fun s hs =>
      Q.maps (hsh hs)
    have hcs : ContinuousOn (fun s : ℂ => χ (a + s)) (vstrip m) :=
      Q.diff.continuousOn.comp (by fun_prop) hsh
    have hd1 : DifferentiableOn ℂ (fun s : ℂ => P (χ (a + s))) (vstrip m) :=
      Q.q_diff.comp (by fun_prop) hsh
    have hd2 : ∀ s ∈ vstrip m, deriv (fun s : ℂ => P (χ (a + s))) s ≠ 0 := fun s hs => by
      rw [deriv_comp_const_add (f := fun s => P (χ s))]; exact Q.q_deriv _ (hsh hs)
    have key : m ≤ κ * w :=
      hQ κ H m w (fun s => P (χ (a + s))) (fun s => P' (χ' s)) (fun s => ξ' (G (χ (a + s))))
        hκ hH hm0 h0 hd1 hd2 (fun s hs => by simp only [hadd]; exact Q.q_per _ (hsh hs))
        (hstrip ▸ Q'.q_diff) (hstrip ▸ Q'.q_deriv) (hstrip ▸ Q'.q_per)
        (Q'.diff'.continuousOn.comp (g1.comp hcs hbl) fun s hs => g2 (hbl hs))
        (fun s hs t ht h => by
          have h1 := congrArg χ' h
          simp only [Q'.right _ (g2 (hbl hs)), Q'.right _ (g2 (hbl ht))] at h1
          have h2 := congrArg ξ (g3 (hbl hs) (hbl ht) h1)
          rw [Q.left _ (hsh hs), Q.left _ (hsh ht)] at h2
          exact add_left_cancel h2)
        (fun s hs => hstrip ▸ Q'.maps' (g2 (hbl hs)))
        (fun s hs => by simp only [Q'.right _ (g2 (hbl hs)), g4 _ (hbl hs)])
        (r4.imp
          (fun h s hs => by
            simp only [hadd, Q.eqv _ (hsh hs), g5 _ (hbl hs), h _ (g2 (hbl hs))])
          fun h s hs => by
          simp only [hadd, Q.eqv _ (hsh hs), g5 _ (hbl hs), h _ (g2 (hbl hs))])
    have hbw : 2 * π ^ 2 / B ≤ w :=
      by
      have h2 : m = κ * (2 * π ^ 2 / B) := by rw [hm]; field_simp
      rw [h2] at key; exact le_of_mul_le_mul_left key hκ0
    refine big (2 * π ^ 2 / B / 2) fun y hy => ?_
    rw [abs_lt] at hy
    rw [e]; constructor <;> linarith [hy.1, hy.2]
  · refine big (2 * π ^ 2 / B / 2) fun y hy => ?_
    rw [abs_lt] at hy
    rw [e, mem_Ioi]; linarith [hy.1]
  · refine big (-(2 * π ^ 2 / B / 2)) fun y hy => ?_
    rw [abs_lt] at hy
    rw [e, mem_Iio]; linarith [hy.2]

/--
**[Jas26b, Lemma 3.3], in the generality that (12.4) needs.** `K` is a full continuum with more
than one point and `E` a finite set outside `K`; `H` is a
`κ`-quasiconformal homeomorphism of the plane. Then the loop length of `(H(K), H(E))` is at most
`κ` times that of `(K, E)`. There is no dynamics on `(K, E)`.
-/
theorem loopLen_qc (hU : MLC.FinOrb.CuspUniformization) (hQ : RingQc) (hS : Schoenflies)
    (hJI : JordanIndex) (hR : ExtRiemann) (hKc : IsCompact K) (hKn : IsConnected K)
    (hKf : IsPreconnected Kᶜ) (hKt : K.Nontrivial) (hE : E.Finite) (hKE : Disjoint K E)
    (H : ℂ ≃ₜ ℂ) {κ : ℝ} (hκ : 1 ≤ κ) (hH : Centers.Qc κ H) :
    loopLen (H '' K) (H '' E) ≤ κ * loopLen K E :=
  by
  set K' := H '' K with hK'
  set E' := H '' E with hE'
  have hKc' : IsCompact K' := hKc.image H.continuous
  have hKn' : IsConnected K' := hKn.image _ H.continuous.continuousOn
  have hKf' : IsPreconnected K'ᶜ := by rw [hK',
        ← image_compl_eq H.bijective]; exact hKf.image _ H.continuous.continuousOn
  have hKt' : K'.Nontrivial := hKt.image H.injective
  have hEf' : E'.Finite := hE.image H
  have hKE' : Disjoint K' E' := (disjoint_image_iff H.injective).2 hKE
  obtain ⟨φ, Θ, X⟩ := hR K hKc hKn hKf hKt
  obtain ⟨φ', Θ', X'⟩ := hR K' hKc' hKn' hKf' hKt'
  have hκ0 : 0 < κ := by linarith
  rcases E.eq_empty_or_nonempty with h0 | hE0
  · have : E' = ∅ := by rw [hE', h0, image_empty]
    rw [this, loopLen_no_marks X'];
    exact
      mul_nonneg hκ0.le
        (loopLen_nonneg _ _)
          -- both cores
  obtain ⟨P, T, S, Φ, ρ, C, hEρ⟩ := exists_core' hU hKc hKn.nonempty X hE hKE hE0
  obtain ⟨P', T', S', Φ', ρ', C', hEρ'⟩ :=
    exists_core' hU hKc' hKn'.nonempty X' hEf' hKE' (hE0.image H)
  obtain ⟨J, χ, ξ, Q, hw⟩ := C.exists_Strip X
  obtain ⟨J', χ', ξ', Q', -⟩ := C'.exists_Strip X'
  have hY : IsOpen (K ∪ E)ᶜ := (hKc.isClosed.union hE.isClosed).isOpen_compl
  have hY' : IsOpen (K' ∪ E')ᶜ := (hKc'.isClosed.union hEf'.isClosed).isOpen_compl
  have hHY : ∀ z, H z ∈ (K' ∪ E')ᶜ ↔ z ∈ (K ∪ E)ᶜ := fun z => by
    rw [hK', hE', ← image_union, mem_compl_iff, H.injective.mem_set_image, mem_compl_iff]
  have hρ := C.ρ_pos
  have hγ := (core_encl X (half_pos hρ) (half_lt_self hρ) hKE hEρ).map hJI H
  obtain ⟨R, δ, r1, r2, r3, r4, d1, d2, d3, d4⟩ :=
    C'.match_loop hS hJI hR hKc' hKn' hKf' hKt' X' hEf' Q' hγ
  obtain ⟨G, g1, g2, g3, g4, g5⟩ :=
    C.exists_lift (_φ' := φ') hY hY' C'.univ H hHY r1 r2 r3 (half_pos hρ) (half_lt_self hρ)
      d1 d2 d3 d4
  refine le_of_forall_gt_imp_ge_of_dense fun B hB => ?_
  have hB1 : loopLen K E < B / κ := by rw [lt_div_iff₀ hκ0, mul_comm]; exact hB
  have hB0 : 0 < B / κ := (loopLen_nonneg _ _).trans_lt hB1
  have hBp : 0 < B := by have := mul_pos hB0 hκ0; rwa [div_mul_cancel₀ _ hκ0.ne'] at this
  obtain ⟨y, hy, hd⟩ := C.exists_disp hS hJI hR hKc hKn hKf hKt X hE hKE hEρ hB1
  obtain ⟨a, ha⟩ := Q.kind.sub_strip hB0 hd fun h e => hw h e y hy
  exact strip_final hQ hκ hH Q C' Q' X' hKE' hEρ' g1 g2 g3 g4 g5 r4 hBp ha

end MLC.Annul
