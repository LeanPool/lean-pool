/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.MovingB
public import LeanPool.MandelbrotLocalConnectivity.MovingA

/-! ## 3. Holomorphic motions and Lemma 7.1 -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace MLC.Moving
open MLC.Pick

/--
A holomorphic motion of the sphere over the unit disk that fixes `∞`. By the λ-lemma of Mañé, Sad
and Sullivan the
maps `H s` are homeomorphisms and `(s, z) ↦ H s z`, `(s, z) ↦ (H s)⁻¹ z` are continuous; this is
part of the definition here.
-/
structure Motion where
  /-- The family of plane homeomorphisms parametrized by the motion disk. -/
  H : ℂ → ℂ ≃ₜ ℂ
  start : ∀ z, H 0 z = z
  hol : ∀ z, DifferentiableOn ℂ (fun s => H s z) (ball 0 1)
  cont : ContinuousOn (fun p : ℂ × ℂ => H p.1 p.2) (ball 0 1 ×ˢ univ)
  cont_symm : ContinuousOn (fun p : ℂ × ℂ => (H p.1).symm p.2) (ball 0 1 ×ˢ univ)

/-- the constant motion -/
noncomputable def Motion.const : Motion where
  H _ := Homeomorph.refl ℂ
  start _ := rfl
  hol _ := differentiableOn_const _
  cont := continuous_snd.continuousOn
  cont_symm := continuous_snd.continuousOn

/-- the restriction of a motion to the parameters `r s` -/
noncomputable def Motion.restrict (M : Motion) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : Motion
    where
  H s := M.H (r * s)
  start z := by rw [mul_zero]; exact M.start z
  hol z :=
    (M.hol z).comp (by fun_prop) fun s hs => by
      rw [mem_ball_zero_iff] at hs ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg h0]
      nlinarith [norm_nonneg s]
  cont :=
    M.cont.comp (f := fun p : ℂ × ℂ => ((r : ℂ) * p.1, p.2)) (by fun_prop) fun p hp =>
      ⟨by
        have hs := hp.1
        rw [mem_ball_zero_iff] at hs ⊢; rw [norm_mul, norm_real, Real.norm_of_nonneg h0];
        nlinarith [norm_nonneg p.1], trivial⟩
  cont_symm :=
    M.cont_symm.comp (f := fun p : ℂ × ℂ => ((r : ℂ) * p.1, p.2)) (by fun_prop) fun p hp =>
      ⟨by
        have hs := hp.1
        rw [mem_ball_zero_iff] at hs ⊢; rw [norm_mul, norm_real, Real.norm_of_nonneg h0];
        nlinarith [norm_nonneg p.1], trivial⟩

/--
PROVED (`Slod.moving`): Słodkowski's theorem [Sło91]. A holomorphic motion over the unit disk of
any set `S ⊂ ℂ` (with `∞` fixed)
extends to a holomorphic motion of the sphere. -/
def Slodkowski : Prop :=
  ∀ (S : Set ℂ) (m : ℂ → ℂ → ℂ),
    (∀ p ∈ S, m 0 p = p) →
      (∀ p ∈ S, DifferentiableOn ℂ (fun s => m s p) (ball 0 1)) →
        (∀ s ∈ ball (0 : ℂ) 1, InjOn (m s) S) →
          ∃ M : Motion, ∀ s ∈ ball (0 : ℂ) 1, ∀ p ∈ S, M.H s p = m s p

/--
`h` is the lift to based disks of a holomorphic motion of the plane without the finite set `W`, at
a time `|s| ≤ 1/2`.
By [BR86, Theorem 1] the time map is quasiconformal with dilatation at most `(1 + |s|) / (1 - |s|)
≤ 3`; so `h` is a
`3`-quasiconformal homeomorphism of the disk. -/
def LiftedMotion (h : ℂ → ℂ) : Prop :=
  ∃ (M : Motion) (W : Finset ℂ) (s α α' : ℂ) (π π' : ℂ → ℂ),
    2 ≤ W.card ∧
      ‖s‖ ≤ 1 / 2 ∧
        Based (W : Set ℂ)ᶜ α π ∧ Based (M.H s '' W)ᶜ α' π' ∧ IsLift π π' (M.H s) h

/--
PROVED (`MotionFacts.motionQI`): [BR86, Theorem 1] together with the textbook fact that a
`3`-quasiconformal homeomorphism of the disk is a
quasi-isometry of the hyperbolic metric (compactness of normalized quasiconformal maps, or Mori's
theorem). The second fact is
[Jas26b, Lemma 7.1(a)], for `h` and `h⁻¹`. -/
noncomputable def MotionQI : Prop :=
  ∃ C : ℝ,
    1 ≤ C ∧
      ∀ h,
        LiftedMotion h →
          ∀ u ∈ ball (0 : ℂ) 1,
            ∀ v ∈ ball (0 : ℂ) 1,
              dD (h u) (h v) ≤ C * (1 + dD u v) ∧ dD u v ≤ C * (1 + dD (h u) (h v))

/--
PROVED (`MotionFacts.motionModulus`): [BR86, Theorem 1] together with the quasi-invariance of the
modulus of an annulus under a
`3`-quasiconformal map and Grötzsch's comparison of nested annuli. The annulus between the image
of the circle `|u| = ρ` and
the unit circle is compared with `{t < |v| < 1}`. -/
noncomputable def MotionModulus : Prop :=
  ∀ h,
    LiftedMotion h →
      ∀ ρ t : ℝ,
        0 < ρ →
          ρ < 1 →
            0 < t →
              t < 1 →
                ((∀ u : ℂ, ‖u‖ = ρ → t ≤ ‖h u‖) → Real.log (1 / ρ) ≤ 3 * Real.log (1 / t)) ∧
                  ((∀ u : ℂ, ‖u‖ = ρ → ‖h u‖ ≤ t) → Real.log (1 / t) ≤ 3 * Real.log (1 / ρ))

/--
PROVED (`Displace.displacement`; textbook). A quasi-isometry `r` of the disk that commutes with
the deck transformations of the universal covering
of the plane without `N ≥ 2` points moves all points by a bounded distance, and the bound depends
only on the constant of `r`.
Indeed the covering group is a lattice; `r` extends to the circle (Morse lemma), the extension
fixes the fixed points of all
deck transformations, which are dense, and a quasi-isometry with the identity as boundary map is
at bounded distance from the
identity. The paper uses the same facts for quasiconformal maps. -/
def Displacement : Prop :=
  ∀ C : ℝ,
    ∃ C' : ℝ,
      0 ≤ C' ∧
        ∀ (W : Finset ℂ) (α : ℂ) (π r : ℂ → ℂ),
          2 ≤ W.card →
            Based (W : Set ℂ)ᶜ α π →
              ContinuousOn r (ball 0 1) →
                BijOn r (ball 0 1) (ball 0 1) →
                  (∀ u ∈ ball (0 : ℂ) 1,
                      ∀ v ∈ ball (0 : ℂ) 1,
                        dD (r u) (r v) ≤ C * (1 + dD u v) ∧
                          dD u v ≤ C * (1 + dD (r u) (r v))) →
                    (∀ g : ℂ → ℂ,
                        DifferentiableOn ℂ g (ball 0 1) →
                          (∀ u ∈ ball (0 : ℂ) 1, g u ∈ ball (0 : ℂ) 1 ∧ π (g u) = π u) →
                            ∀ u ∈ ball (0 : ℂ) 1, r (g u) = g (r u)) →
                      ∀ u ∈ ball (0 : ℂ) 1, dD (r u) u ≤ C'

/--
The relative map of two motions with the same marked points commutes with the deck transformations.
-/
lemma commutes {M M' : Motion} {W : Finset ℂ} {s α α' : ℂ} {π π' h h' k' : ℂ → ℂ}
    (hs : ‖s‖ ≤ 1 / 2) (hW : ∀ t ∈ ball (0 : ℂ) 1, ∀ w ∈ W, M.H t w = M'.H t w)
    (hα : ∀ t ∈ ball (0 : ℂ) 1, M.H t α = M'.H t α) (B : Based (W : Set ℂ)ᶜ α π)
    (B' : Based (M.H s '' W)ᶜ α' π') (L : IsLift π π' (M.H s) h)
    (L' : IsLift π π' (M'.H s) h') (hk : ∀ u ∈ ball (0 : ℂ) 1, k' (h' u) = u) {g : ℂ → ℂ}
    (hg : ContinuousOn g (ball 0 1))
    (hgm : ∀ u ∈ ball (0 : ℂ) 1, g u ∈ ball (0 : ℂ) 1 ∧ π (g u) = π u) :
    ∀ u ∈ ball (0 : ℂ) 1, k' (h (g u)) = g (k' (h u)) :=
  by
  set S : Set (ℝ × ℂ) := Ioo (-2) 2 ×ˢ ball 0 1 with hS
  have hSo : IsOpen S := isOpen_Ioo.prod isOpen_ball
  have hSc : Convex ℝ S := (convex_Ioo _ _).prod (convex_ball _ _)
  have hts : ∀ t ∈ Ioo (-2 : ℝ) 2, (t : ℂ) * s ∈ ball (0 : ℂ) 1 := fun t ht =>
    by
    rw [mem_ball_zero_iff, norm_mul, norm_real]
    have : ‖t‖ < 2 := by rw [Real.norm_eq_abs, abs_lt]; exact ht
    nlinarith [norm_nonneg s, norm_nonneg t]
  set K : ℝ × ℂ → ℂ := fun p => (M'.H (p.1 * s)).symm (M.H (p.1 * s) (π p.2)) with hK
  have hKc : ContinuousOn K S :=
    by
    have h1 : ContinuousOn (fun p : ℝ × ℂ => M.H (p.1 * s) (π p.2)) S :=
      M.cont.comp (f := fun p : ℝ × ℂ => ((p.1 : ℂ) * s, π p.2))
        (ContinuousOn.prodMk (by fun_prop)
          (B.diff.continuousOn.comp continuousOn_snd fun p hp => hp.2))
        fun p hp => ⟨hts _ hp.1, trivial⟩
    exact
      M'.cont_symm.comp (f := fun p : ℝ × ℂ => ((p.1 : ℂ) * s, M.H (p.1 * s) (π p.2)))
        (ContinuousOn.prodMk (by fun_prop) h1) fun p hp => ⟨hts _ hp.1, trivial⟩
  have hKY : ∀ p ∈ S, K p ∈ (W : Set ℂ)ᶜ := fun p hp hw =>
    by
    have h1 := hW _ (hts _ hp.1) _ hw
    have h2 : M'.H (p.1 * s) (K p) = M.H (p.1 * s) (π p.2) := by simp [hK]
    rw [h2] at h1
    have h3 := (M.H (p.1 * s)).injective h1
    rw [h3] at hw
    exact B.maps _ hp.2 hw
  have h00 : ((0 : ℝ), (0 : ℂ)) ∈ S := ⟨by constructor <;> norm_num, zero_D⟩
  have hK0 : ∀ u, K (0, u) = π u := fun u =>
    by
    have h1 : M'.H (((0 : ℝ) : ℂ) * s) (π u) = M.H (((0 : ℝ) : ℂ) * s) (π u) := by
      rw [ofReal_zero, zero_mul, M.start, M'.start]
    simp only [hK]; rw [← h1]; simp
  obtain ⟨G, hG1, hG2, hG3, hG4⟩ := B.lift hSo hSc hKc hKY h00 zero_D (by rw [hK0])
  have hI : IsPreconnected (Ioo (-2 : ℝ) 2) := isPreconnected_Ioo
  have hI0 : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by constructor <;> norm_num
  have hI1 : (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by constructor <;> norm_num
  have hGt : ∀ t ∈ Ioo (-2 : ℝ) 2, ContinuousOn (fun u => G (t, u)) (ball 0 1) :=
    fun t ht => hG1.comp (by fun_prop) fun u hu => ⟨ht, hu⟩
  have hGu : ∀ u ∈ ball (0 : ℂ) 1, ContinuousOn (fun t : ℝ => G (t, u)) (Ioo (-2) 2) :=
    fun u hu => hG1.comp (by fun_prop) fun t ht => ⟨ht, hu⟩
  have g0 : ∀ u ∈ ball (0 : ℂ) 1, G (0, u) = u :=
    B.lift_uniq preconn_D (hGt 0 hI0) continuousOn_id (fun u hu => hG2 _ ⟨hI0, hu⟩)
      (fun u hu => by rw [hG3 _ ⟨hI0, hu⟩, hK0]) zero_D hG4
  have g1 : ∀ t ∈ Ioo (-2 : ℝ) 2, G (t, 0) = 0 :=
    B.lift_uniq hI (hGu 0 zero_D) continuousOn_const (fun t ht => hG2 _ ⟨ht, zero_D⟩)
      (fun t ht => by
        rw [hG3 _ ⟨ht, zero_D⟩, B.zero]
        simp only [hK, B.zero]
        rw [hα _ (hts t ht)]; simp)
      hI0 hG4
  have hK1 : ∀ u, K (1, u) = (M'.H s).symm (M.H s (π u)) := fun u => by
    simp only [hK, ofReal_one, one_mul]
  have g2 : ∀ u ∈ ball (0 : ℂ) 1, h' (G (1, u)) = h u :=
    B'.lift_uniq preconn_D (L'.cont.comp (hGt 1 hI1) fun u hu => hG2 (1, u) ⟨hI1, hu⟩)
      L.cont (fun u hu => L'.maps _ (hG2 (1, u) ⟨hI1, hu⟩))
      (fun u hu => by
        have e := hG3 (1, u) ⟨hI1, hu⟩
        rw [hK1] at e
        change π' (h' (G (1, u))) = _
        rw [L'.eq _ (hG2 (1, u) ⟨hI1, hu⟩), e, L.eq u hu, Homeomorph.apply_symm_apply])
      zero_D (by rw [g1 1 hI1, L'.zero, L.zero])
  have g3 : ∀ u ∈ ball (0 : ℂ) 1, k' (h u) = G (1, u) := fun u hu => by
    rw [← g2 u hu, hk _ (hG2 (1, u) ⟨hI1, hu⟩)]
  intro u hu
  rw [g3 _ (hgm u hu).1, g3 u hu]
  refine
    (B.lift_uniq hI (F := fun t : ℝ => g (G (t, u))) (G := fun t : ℝ => G (t, g u))
        (hg.comp (hGu u hu) fun t ht => hG2 (t, u) ⟨ht, hu⟩) (hGu _ (hgm u hu).1)
        (fun t ht => (hgm _ (hG2 (t, u) ⟨ht, hu⟩)).1) (fun t ht => ?_) hI0 ?_ hI1).symm
  · rw [(hgm _ (hG2 (t, u) ⟨ht, hu⟩)).2, hG3 (t, u) ⟨ht, hu⟩,
      hG3 (t, g u) ⟨ht, (hgm u hu).1⟩]
    simp only [hK]; rw [(hgm u hu).2]
  · rw [g0 u hu, g0 _ (hgm u hu).1]

/--
**[Jas26b, Lemma 7.1(b)]**: the lifts at the same vertex of two motions with the same marked
points are at bounded distance.
-/
theorem lemma_7_1b (hQ : MotionQI) (hD : Displacement) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ (M M' : Motion) (W : Finset ℂ) (s α α' : ℂ) (π π' h h' : ℂ → ℂ),
          2 ≤ W.card →
            ‖s‖ ≤ 1 / 2 →
              (∀ t ∈ ball (0 : ℂ) 1, ∀ w ∈ W, M.H t w = M'.H t w) →
                (∀ t ∈ ball (0 : ℂ) 1, M.H t α = M'.H t α) →
                  M.H s α = α' →
                    Based (W : Set ℂ)ᶜ α π →
                      Based (M.H s '' W)ᶜ α' π' →
                        IsLift π π' (M.H s) h →
                          IsLift π π' (M'.H s) h' →
                            ∀ u ∈ ball (0 : ℂ) 1, dD (h u) (h' u) ≤ C :=
  by
  obtain ⟨C, hC, HC⟩ := hQ
  obtain ⟨C', hC', HC'⟩ := hD (2 * C ^ 2)
  refine
    ⟨C * (1 + C'), by positivity,
      fun M M' W s α α' π π' h h' hcard hs hW hα hα' B B' L L' => ?_⟩
  have hsD : s ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have hWs : M'.H s '' W = M.H s '' W := image_congr fun w hw => (hW s hsD w hw).symm
  have hY : ∀ z, M'.H s z ∈ (M.H s '' (W : Set ℂ))ᶜ ↔ z ∈ (W : Set ℂ)ᶜ := fun z => by
    rw [← hWs, mem_compl_iff, mem_compl_iff, (M'.H s).injective.mem_set_image]
  have hY' : ∀ z, M.H s z ∈ (M.H s '' (W : Set ℂ))ᶜ ↔ z ∈ (W : Set ℂ)ᶜ := fun z => by
    rw [mem_compl_iff, mem_compl_iff, (M.H s).injective.mem_set_image]
  obtain ⟨k', K', e1, e2⟩ := L'.inverse B B' hY (by rw [← hα s hsD, hα'])
  obtain ⟨k, K, e3, e4⟩ := L.inverse B B' hY' hα'
  have q := HC h ⟨M, W, s, α, α', π, π', hcard, hs, B, B', L⟩
  have q' := HC h' ⟨M', W, s, α, α', π, π', hcard, hs, B, hWs ▸ B', L'⟩
  have hm : ∀ u ∈ ball (0 : ℂ) 1, k' (h u) ∈ ball (0 : ℂ) 1 := fun u hu =>
    K'.maps _ (L.maps u hu)
  have hr :=
    HC' W α π (fun u => k' (h u)) hcard B (K'.cont.comp L.cont L.maps)
      ⟨hm, fun u hu v hv huv => by
        have := congrArg h' huv
        simp only [e2 _ (L.maps u hu), e2 _ (L.maps v hv)] at this
        rw [← e3 u hu, this, e3 v hv], fun u hu => ⟨k (h' u), K.maps _ (L'.maps u hu), by
          simp only;
          rw [e4 _ (L'.maps u hu), e1 u hu]⟩⟩
      (fun u hu v hv => by
        have a1 := q u hu v hv
        have a2 := q' _ (hm u hu) _ (hm v hv)
        rw [e2 _ (L.maps u hu), e2 _ (L.maps v hv)] at a2
        have a3 := dD_nonneg (mem_D.1 hu) (mem_D.1 hv)
        have a4 := dD_nonneg (mem_D.1 (hm u hu)) (mem_D.1 (hm v hv))
        constructor
        · calc
            _ ≤ C * (1 + C * (1 + dD u v)) := a2.2.trans (by gcongr; exact a1.1)
            _ ≤ _ := by
              nlinarith [mul_nonneg (by linarith : 0 ≤ C) a3,
                mul_nonneg (by linarith : 0 ≤ C - 1) (by linarith : 0 ≤ C)]
        · calc
            _ ≤ C * (1 + C * (1 + dD (k' (h u)) (k' (h v)))) :=
              a1.2.trans (by gcongr; exact a2.1)
            _ ≤ _ := by
              nlinarith [mul_nonneg (by linarith : 0 ≤ C) a4,
                mul_nonneg (by linarith : 0 ≤ C - 1) (by linarith : 0 ≤ C)])
      (fun g hg hgm => commutes hs hW hα B B' L L' e1 hg.continuousOn hgm)
  intro u hu
  have a1 := (q' _ (hm u hu) u hu).1
  rw [e2 _ (L.maps u hu)] at a1
  exact a1.trans (by gcongr; exact hr u hu)

end MLC.Moving
