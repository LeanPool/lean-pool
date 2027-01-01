/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AnnulB
public import LeanPool.MandelbrotLocalConnectivity.AnnulA

/-! chunk C: the annulus from the displacement; hyperbolic length and displacement; free homotopy -/

@[expose] public section

open Set Filter Topology Complex Metric MeasureTheory
open scoped Real ComplexConjugate ENNReal
namespace MLC.Annul
open MLC.Harnack MLC.ArmLoop MLC.Cusp

/-! ## 5. The strip of the core curve -/

/--
`Φ` is a lift of the collar `φ ∘ exp` of `K` to the universal covering `P` of `ℂ \ (K ∪ E)`, and
`T` (with inverse `S`) is the deck transformation
of the core curve of the collar. -/
structure Core (K E : Set ℂ) (φ P T S Φ : ℂ → ℂ) (ρ : ℝ) : Prop where
  ρ_pos : 0 < ρ
  univ : Univ (K ∪ E)ᶜ P
  aut : MLC.Ident.Aut T S
  deckT : ∀ z ∈ ball (0 : ℂ) 1, P (T z) = P z
  deckS : ∀ z ∈ ball (0 : ℂ) 1, P (S z) = P z
  cont : ContinuousOn Φ (vstrip ρ)
  maps : MapsTo Φ (vstrip ρ) (ball 0 1)
  lift : ∀ ζ ∈ vstrip ρ, P (Φ ζ) = φ (exp ζ)
  eqv : ∀ ζ ∈ vstrip ρ, Φ (ζ + 2 * π * I) = T (Φ ζ)

lemma mem_mid {ρ : ℝ} (hρ : 0 < ρ) : ((ρ / 2 : ℝ) : ℂ) ∈ vstrip ρ := by
  change (((ρ / 2 : ℝ) : ℂ)).re ∈ Ioo 0 ρ
  rw [ofReal_re]; constructor <;> linarith

lemma add_two_pi_mem {ρ : ℝ} {ζ : ℂ} (h : ζ ∈ vstrip ρ) : ζ + 2 * π * I ∈ vstrip ρ := by
  have := add_int_mem h 1; rwa [Int.cast_one, one_mul] at this

variable {K E : Set ℂ} {φ Θ P T S Φ : ℂ → ℂ} {ρ : ℝ}

/-- existence of the lift and of the deck transformation -/
lemma exists_core (X : Ext K φ Θ) (hY : IsOpen (K ∪ E)ᶜ) (hc : IsPreconnected (K ∪ E)ᶜ)
    (hP : Univ (K ∪ E)ᶜ P) (hρ : 0 < ρ) (hE : ∀ ζ ∈ vstrip ρ, φ (exp ζ) ∉ E) :
    ∃ T S Φ, Core K E φ P T S Φ ρ :=
  by
  have hg : MapsTo (fun ζ => φ (exp ζ)) (vstrip ρ) (K ∪ E)ᶜ := fun ζ hζ h =>
    h.elim (X.φ_notMem _ (one_lt_exp_of hζ)) (hE ζ hζ)
  have hgc : ContinuousOn (fun ζ => φ (exp ζ)) (vstrip ρ) :=
    X.φ_diff.continuousOn.comp continuous_exp.continuousOn fun ζ hζ => one_lt_exp_of hζ
  have hm := mem_mid hρ
  obtain ⟨a, ha, hPa⟩ := hP.surj hY hc _ (hg hm)
  obtain ⟨Φ, h1, h2, h3, h4⟩ :=
    hP.lift_convex hY convex_vstrip hgc hg hm (mem_ball1.1 ha) hPa
  have hm' := add_two_pi_mem hm
  have hexp : ∀ ζ : ℂ, exp (ζ + 2 * π * I) = exp ζ := fun ζ => by
    simpa using exp_add_int_I ζ 1
  have hab : P (Φ (((ρ / 2 : ℝ) : ℂ) + 2 * π * I)) = P (Φ ((ρ / 2 : ℝ) : ℂ)) := by
    rw [h3 _ hm', h3 _ hm, hexp]
  obtain ⟨T, k1, k2, k3, k4⟩ :=
    hP.lift P hP.diff hP.maps _ (mem_ball1.2 (h2 _ hm)) _ (mem_ball1.2 (h2 _ hm')) hab
  obtain ⟨S, l1, l2, l3, l4⟩ :=
    hP.lift P hP.diff hP.maps _ (mem_ball1.2 (h2 _ hm')) _ (mem_ball1.2 (h2 _ hm)) hab.symm
  refine
    ⟨T, S, Φ, hρ, hP, ⟨k1, k2, l1, l2, ?_, ?_⟩, k3, l3, h1, fun ζ hζ =>
      mem_ball1.2 (h2 ζ hζ), h3, ?_⟩
  · exact
      hP.lift_unique (F := fun z => S (T z)) (G := fun z => z) (l1.comp k1 k2)
        differentiableOn_id (fun z hz => l2 (k2 hz))
        (fun z hz => by rw [l3 _ (k2 hz), k3 z hz]) (mem_ball1.2 (h2 _ hm))
        (by simp only [k4, l4])
  · exact
      hP.lift_unique (F := fun z => T (S z)) (G := fun z => z) (k1.comp l1 l2)
        differentiableOn_id (fun z hz => k2 (l2 hz))
        (fun z hz => by rw [k3 _ (l2 hz), l3 z hz]) (mem_ball1.2 (h2 _ hm'))
        (by simp only [k4, l4])
  · refine
      lift_eq (S := vstrip ρ) convex_vstrip.isPreconnected (q := P)
        (h1.comp (by fun_prop) fun ζ hζ => add_two_pi_mem hζ)
        (k1.continuousOn.comp h1 fun ζ hζ => mem_ball1.2 (h2 ζ hζ))
        (fun ζ hζ => hP.inj_near (h2 _ (add_two_pi_mem hζ))) (fun ζ hζ => ?_) hm k4.symm
    rw [h3 _ (add_two_pi_mem hζ), k3 _ (mem_ball1.2 (h2 ζ hζ)), h3 ζ hζ, hexp]

namespace Core
variable (C : Core K E φ P T S Φ ρ)
include C

lemma no_fix (X : Ext K φ Θ) : ∀ z ∈ ball (0 : ℂ) 1, T z ≠ z :=
  by
  intro z hz h
  have hid : EqOn T (fun z => z) (ball 0 1) :=
    C.univ.lift_unique C.aut.diff differentiableOn_id C.aut.maps C.deckT hz h
  have hPK : ∀ z ∈ ball (0 : ℂ) 1, P z ∈ Kᶜ := fun z hz h => C.univ.maps hz (Or.inl h)
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) :=
    by
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
    unfold IsSimplyConnected; infer_instance
  obtain ⟨L, hLc, hLe⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball (g := fun z => Θ (P z))
      ((X.Θ_contOn).comp C.univ.diff.continuousOn hPK)
      (by
        rintro ⟨w, hw, h0⟩
        have := X.Θ_norm _ (hPK w hw)
        simp only at h0; rw [h0, norm_zero] at this; linarith)
  have hLe : ∀ z ∈ ball (0 : ℂ) 1, exp (L z) = Θ (P z) := fun z hz => hLe hz
  have hm := mem_mid C.ρ_pos
  have h1 :=
    const_of_exp_eq_one (f := fun ζ => L (Φ ζ) - ζ) (convex_vstrip (h := ρ)).isPreconnected
      ((hLc.comp C.cont C.maps).sub continuousOn_id)
      (fun ζ hζ => by
        rw [exp_sub, hLe _ (C.maps hζ), C.lift ζ hζ, X.Θ_φ _ (one_lt_exp_of hζ),
          div_self (exp_ne_zero _)])
      hm (add_two_pi_mem hm)
  simp only [C.eqv _ hm] at h1
  rw [hid (C.maps hm)] at h1
  exact two_pi_I_ne_zero (by linear_combination h1)

/--
**The annulus around `K`** [Jas26b, Section 3.2, "the annular cover"]. If the deck transformation
of the core curve moves some point by at most `D`,
there is a strip of width `2π²/D` around `K`. -/
theorem annulus (X : Ext K φ Θ) (hK : IsClosed K) {D : ℝ} (hD : 0 < D) {x : ℂ}
    (hx : x ∈ ball (0 : ℂ) 1) (hdd : dd x (T x) ≤ D) {V : Set ℂ} (hV : IsOpen V)
    (hKV : K ⊆ V) : ∃ q g, Annulus K E V Θ q g (2 * π ^ 2 / D) :=
  by
  obtain ⟨J, hJ, χ, ξ, a1, a2, a3, a4, a5, a6, a7, a8⟩ := exists_strip C.aut (C.no_fix X)
  have hp := Real.pi_pos
  have hadd : ∀ s ∈ re ⁻¹' J, s + 2 * π * I ∈ re ⁻¹' J := fun s hs =>
    by
    have : (s + 2 * π * I).re = s.re := by simp
    rw [mem_preimage, this]; exact hs
  have hξT : ∀ z ∈ ball (0 : ℂ) 1, ξ (T z) = ξ z + 2 * π * I := fun z hz =>
    by
    have h1 := a7 _ (a4 hz)
    rw [a6 z hz] at h1
    rw [← h1, a5 _ (hadd _ (a4 hz))]
  have hSo : IsOpen (re ⁻¹' J : Set ℂ) := hJ.isOpen.preimage continuous_re
  have hd : ∀ ζ ∈ vstrip ρ, ∃ d, d ≠ 0 ∧ HasStrictDerivAt (fun ζ => φ (exp ζ)) d ζ :=
    fun ζ hζ => by
    obtain ⟨d, h1, h2⟩ := X.strict (one_lt_exp_of hζ)
    exact ⟨d * exp ζ, mul_ne_zero h1 (exp_ne_zero _), h2.comp ζ (hasStrictDerivAt_exp ζ)⟩
  have hΦd : DifferentiableOn ℂ Φ (vstrip ρ) :=
    differentiableOn_of_lift (p := P) (f := fun ζ => φ (exp ζ)) isOpen_vstrip
      (fun ζ hζ =>
        (hd ζ hζ).choose_spec.2.hasDerivAt.differentiableAt.differentiableWithinAt)
      C.cont C.lift fun ζ hζ =>
      ⟨_, C.univ.deriv_ne _ (C.maps hζ),
        (C.univ.diff.analyticAt (isOpen_ball.mem_nhds (C.maps hζ))).hasStrictDerivAt⟩
  have hq : ∀ ζ ∈ vstrip ρ, P (χ (ξ (Φ ζ))) = φ (exp ζ) := fun ζ hζ => by
    rw [a6 _ (C.maps hζ), C.lift ζ hζ]
  have hqd : DifferentiableOn ℂ (fun s => P (χ s)) (re ⁻¹' J) := C.univ.diff.comp a1 a2
  have hΨd : DifferentiableOn ℂ (fun ζ => ξ (Φ ζ)) (vstrip ρ) := a3.comp hΦd C.maps
  have H : Eqv J ρ (fun ζ => ξ (Φ ζ)) :=
    by
    refine
      ⟨C.ρ_pos, hJ.isOpen, hJ.ordConnected, hΨd.continuousOn, fun ζ hζ => a4 (C.maps hζ),
        fun ζ hζ N hN => ?_, fun ζ hζ => ?_⟩
    · have h1 := (hΨd.analyticAt (isOpen_vstrip.mem_nhds hζ)).hasStrictDerivAt
      have h2 : deriv (fun ζ => ξ (Φ ζ)) ζ ≠ 0 := fun h0 =>
        by
        obtain ⟨d, k1, k2⟩ := hd ζ hζ
        have h3 :=
          (hqd.differentiableAt (hSo.mem_nhds (a4 (C.maps hζ)))).hasDerivAt.comp ζ
            h1.hasDerivAt
        have h4 :=
          (h3.congr_of_eventuallyEq
                (by
                  filter_upwards [isOpen_vstrip.mem_nhds hζ] with y hy using
                    (hq y hy).symm)).unique
            k2.hasDerivAt
        rw [h0, mul_zero] at h4; exact k1 h4.symm
      rw [← h1.map_nhds_eq h2]; exact image_mem_map hN
    · simp only [C.eqv ζ hζ, hξT _ (C.maps hζ)]
  obtain ⟨b1, b2⟩ :=
    strip_of_collar X hK hJ hqd (fun s hs => C.univ.maps (a2 hs))
      (fun s hs => by simp only [a7 s hs, C.deckT _ (a2 hs)]) H hq
  have hh : 0 < 2 * π ^ 2 / D := by positivity
  obtain ⟨g, hg⟩ :=
    b2 _ hh
      (by
        rcases hJ with ⟨h, h0, rfl⟩ | rfl | rfl
        · refine Ioo_subset_Ioo_right ((div_le_iff₀ hD).2 ((a8 h rfl x hx).trans ?_))
          exact mul_le_mul_of_nonneg_left hdd h0.le
        · exact Ioo_subset_Ioi_self
        · have := b1 (show (-1 : ℝ) ∈ Iio 0 by simp)
          simp at this; linarith)
      V hV hKV
  exact ⟨_, g, hg⟩

end Core

/-! ## 6. Length and displacement -/

/-- `f' ≤ g` off finitely many points -/
lemma sub_le_lintegral {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg0 : ∀ t, 0 ≤ g t)
    (T : Finset ℝ)
    (h :
      ∀ a b : ℝ,
        0 ≤ a →
          a < b →
            b ≤ 1 →
              Disjoint (Ioo a b) (T : Set ℝ) →
                ContinuousOn g (Ioo a b) ∧
                  ∀ t ∈ Ioo a b, ∃ f', HasDerivAt f f' t ∧ f' ≤ g t) :
    ENNReal.ofReal (f 1 - f 0) ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (g t) := by
  classical
  have key :
    ∀ n : ℕ,
      ∀ a b : ℝ,
        0 ≤ a →
          a < b →
            b ≤ 1 →
              (T.filter (· ∈ Ioo a b)).card ≤ n →
                ENNReal.ofReal (f b - f a) ≤ ∫⁻ t in Ioc a b, ENNReal.ofReal (g t) :=
    by
    intro n
    induction n with
    | zero =>
      intro a b ha hab hb hn
      have hd : Disjoint (Ioo a b) (T : Set ℝ) :=
        by
        rw [Set.disjoint_left]; intro t ht htT
        have : t ∈ T.filter (· ∈ Ioo a b) := Finset.mem_filter.2 ⟨htT, ht⟩
        rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hn)] at this; simp at this
      obtain ⟨h1, h2⟩ := h a b ha hab hb hd
      by_cases htop : ∫⁻ t in Ioc a b, ENNReal.ofReal (g t) = ⊤
      · rw [htop]; exact le_top
      have hm : AEStronglyMeasurable g (volume.restrict (Ioc a b)) := by
        rw [← restrict_Ioo_eq_restrict_Ioc]; exact h1.aestronglyMeasurable measurableSet_Ioo
      have hi : IntegrableOn g (Ioc a b) := ⟨hm, by
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0)];
          exact lt_top_iff_ne_top.2 htop⟩
      choose! f' hf' hf'g using h2
      have h3 :=
        intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab.le
          (hf.mono (Icc_subset_Icc ha hb)) (fun t ht => (hf' t ht).hasDerivWithinAt)
          ((integrableOn_Icc_iff_integrableOn_Ioc).2 hi) hf'g
      rw [intervalIntegral.integral_of_le hab.le] at h3
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hg0)]
      exact ENNReal.ofReal_le_ofReal h3
    | succ n ih =>
      intro a b ha hab hb hn
      rcases (T.filter (· ∈ Ioo a b)).eq_empty_or_nonempty with h0 | ⟨c, hc⟩
      · exact ih a b ha hab hb (by rw [h0]; simp)
      obtain ⟨hcT, hc⟩ := Finset.mem_filter.1 hc
      have hcard :
        ∀ a' b',
          Ioo a' b' ⊆ Ioo a b → c ∉ Ioo a' b' → (T.filter (· ∈ Ioo a' b')).card ≤ n :=
        fun a' b' hs hcn =>
        by
        have : T.filter (· ∈ Ioo a' b') ⊂ T.filter (· ∈ Ioo a b) :=
          by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun t ht => ?_, fun he => ?_⟩
          · rw [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, hs ht.2⟩
          · have : c ∈ T.filter (· ∈ Ioo a' b') := he ▸ Finset.mem_filter.2 ⟨hcT, hc⟩
            exact hcn (Finset.mem_filter.1 this).2
        have := Finset.card_lt_card this; omega
      have h1 :=
        ih a c ha hc.1 (hc.2.le.trans hb)
          (hcard _ _ (Ioo_subset_Ioo_right hc.2.le) fun h => lt_irrefl _ h.2)
      have h2 :=
        ih c b (ha.trans hc.1.le) hc.2 hb
          (hcard _ _ (Ioo_subset_Ioo_left hc.1.le) fun h => lt_irrefl _ h.1)
      rw [← Ioc_union_Ioc_eq_Ioc hc.1.le hc.2.le,
        lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
      calc
        _ = ENNReal.ofReal ((f c - f a) + (f b - f c)) := by congr 1; ring
        _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add h1 h2)
  refine
    (key _ 0 1 le_rfl one_pos le_rfl le_rfl).trans (lintegral_mono_set Ioc_subset_Icc_self)

/-- a lift that starts at `0` and ends on the positive axis -/
lemma dd_le_len₀ {Y : Set ℂ} {Q : ℂ → ℂ} (hQ : Univ Y Q) (hY : IsOpen Y) {γ δ : ℝ → ℂ}
    (hγ : PwSmooth γ) (hδc : ContinuousOn δ (Icc 0 1))
    (hδ1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖δ t‖ < 1) (hδ : ∀ t ∈ Icc (0 : ℝ) 1, Q (δ t) = γ t)
    (h0 : δ 0 = 0) {r : ℝ} (hr : 0 ≤ r) (h1 : δ 1 = r) :
    ENNReal.ofReal (dd 0 r) ≤ len Y γ :=
  by
  have hr1 : r < 1 := by
    have h := hδ1 1 (right_mem_Icc.2 zero_le_one)
    rwa [h1, norm_real, Real.norm_of_nonneg hr] at h
  have hre : ∀ t ∈ Icc (0 : ℝ) 1, |(δ t).re| < 1 := fun t ht =>
    (abs_re_le_norm _).trans_lt (hδ1 t ht)
  have hf :
    ContinuousOn (fun t => Real.log (1 + (δ t).re) - Real.log (1 - (δ t).re)) (Icc 0 1) :=
    by
    have hc : ContinuousOn (fun t => (δ t).re) (Icc 0 1) :=
      continuous_re.comp_continuousOn hδc
    refine
      ((continuousOn_const.add hc).log fun t ht => ?_).sub
        ((continuousOn_const.sub hc).log fun t ht => ?_)
    all_goals have := abs_lt.1 (hre t ht); have h3 := this.1; have h4 := this.2
    · intro (h : 1 + (δ t).re = 0); linarith
    · intro (h : 1 - (δ t).re = 0); linarith
  obtain ⟨hγc, T, hT⟩ := hγ
  have h3 :=
    sub_le_lintegral hf (g := fun t => lam Y (γ t) * ‖deriv γ t‖)
      (fun t => mul_nonneg (lam_nonneg _ _) (norm_nonneg _)) T
      (fun a b ha hab hb hd =>
        by
        obtain ⟨k1, -⟩ := hT a b ha hab hb hd
        have k1' := k1.mono Ioo_subset_Icc_self
        have hsub : Ioo a b ⊆ Icc 0 1 := fun t ht => ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
        refine ⟨?_, fun t ht => ?_⟩
        · have e1 : ContinuousOn (fun t => lam Y (γ t)) (Ioo a b) := fun t ht =>
            by
            have h4 := (hQ.lam_cont hY (mem_ball1.2 (hδ1 t (hsub ht)))).1
            rw [hδ t (hsub ht)] at h4
            exact
              (ContinuousAt.comp (g := lam Y) h4
                  (k1'.continuousOn.continuousAt
                    (Ioo_mem_nhds ht.1 ht.2))).continuousWithinAt
          exact e1.mul (k1'.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).norm
        · have ht' := hsub ht
          have hb1 := mem_ball1.2 (hδ1 t ht')
          have g1 : HasDerivAt γ (deriv γ t) t :=
            ((k1'.differentiableOn one_ne_zero).differentiableAt
                (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
          have g2 := (hQ.diff.analyticAt (isOpen_ball.mem_nhds hb1)).hasStrictDerivAt
          have g0 := hQ.deriv_ne _ hb1
          have g3 := (g2.to_localInverse g0).hasDerivAt
          rw [hδ t ht'] at g3
          have g4 := HasDerivAt.comp t g3 g1
          have hδat : ContinuousAt δ t :=
            (hδc.mono hsub).continuousAt (Ioo_mem_nhds ht.1 ht.2)
          have g5 : HasDerivAt δ ((deriv Q (δ t))⁻¹ * deriv γ t) t :=
            by
            refine g4.congr_of_eventuallyEq ?_
            filter_upwards [hδat.eventually
                (g2.hasStrictFDerivAt_equiv g0).eventually_left_inverse,
              Ioo_mem_nhds ht.1 ht.2] with s hs hs'
            rw [hδ s (hsub hs')] at hs
            exact hs.symm
          set w' := (deriv Q (δ t))⁻¹ * deriv γ t with hw'
          have g6 : HasDerivAt (fun t => (δ t).re) w'.re t := by
            exact reCLM.hasFDerivAt.comp_hasDerivAt t g5
          have g7 := abs_lt.1 (hre t ht')
          have p1 : 0 < 1 + (δ t).re := by linarith [g7.1]
          have p2 : 0 < 1 - (δ t).re := by linarith [g7.2]
          refine ⟨_, ((g6.const_add 1).log p1.ne').sub ((g6.const_sub 1).log p2.ne'), ?_⟩
          have g8 := hQ.lam_mul hY hb1
          rw [hδ t ht'] at g8
          have g9 : lam Y (γ t) * ‖deriv γ t‖ = 2 / (1 - ‖δ t‖ ^ 2) * ‖w'‖ :=
            by
            rw [← g8, hw', norm_mul, norm_inv]
            have := norm_ne_zero_iff.2 g0
            field_simp
          have hn := hδ1 t ht'
          have p3 : 0 < 1 - ‖δ t‖ ^ 2 := by nlinarith [norm_nonneg (δ t)]
          have p4 : (δ t).re ^ 2 ≤ ‖δ t‖ ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm _) 2
          rw [g9]
          have e1 :
            w'.re / (1 + (δ t).re) - -w'.re / (1 - (δ t).re) =
              2 / (1 - (δ t).re ^ 2) * w'.re :=
            by
            have p5 : 1 - (δ t).re ^ 2 ≠ 0 := by nlinarith
            field_simp; ring
          rw [e1]
          have p6 : 0 < 1 - (δ t).re ^ 2 := by linarith
          calc
            2 / (1 - (δ t).re ^ 2) * w'.re ≤ 2 / (1 - (δ t).re ^ 2) * ‖w'‖ :=
              mul_le_mul_of_nonneg_left (re_le_norm _) (by positivity)
            _ ≤ _ := by gcongr)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h3
  have hp : pd 0 (r : ℂ) = r := by simp [pd, abs_of_nonneg hr]
  rw [h0, h1, dd, hp, Real.log_div (by linarith) (by linarith)]; simp

/-- The hyperbolic length of a path is at least the distance between the ends of its lift.
-/
theorem dd_le_len {Y : Set ℂ} (hP : Univ Y P) (hY : IsOpen Y) {γ δ : ℝ → ℂ}
    (hγ : PwSmooth γ) (hδc : ContinuousOn δ (Icc 0 1))
    (hδ1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖δ t‖ < 1) (hδ : ∀ t ∈ Icc (0 : ℝ) 1, P (δ t) = γ t) :
    ENNReal.ofReal (dd (δ 0) (δ 1)) ≤ len Y γ :=
  by
  have h00 := hδ1 0 (left_mem_Icc.2 zero_le_one)
  have h11 := hδ1 1 (right_mem_Icc.2 zero_le_one)
  set a := δ 0 with ha
  set v := mob (-a) (δ 1) with hv
  have hna : ‖-a‖ < 1 := by simpa using h00
  obtain ⟨ω, hω, hωv⟩ : ∃ ω : ℂ, ‖ω‖ = 1 ∧ v = ω * (‖v‖ : ℂ) :=
    by
    rcases eq_or_ne v 0 with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · have : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
      exact
        ⟨v / ‖v‖, by rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)],
          by field_simp⟩
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.1 (by rw [hω]; exact one_ne_zero)
  have hQ := univ_rot (univ_mob hP h00) hω
  have h1 :=
    dd_le_len₀ hQ hY hγ (δ := fun t => ω⁻¹ * mob (-a) (δ t))
      (continuousOn_const.mul
        ((differentiableOn_mob hna).continuousOn.comp hδc fun t ht =>
          mem_ball1.2 (hδ1 t ht)))
      (fun t ht => by
        rw [norm_mul, norm_inv, hω, inv_one, one_mul]
        exact norm_mob_lt hna (hδ1 t ht))
      (fun t ht => by rw [mul_inv_cancel_left₀ hω0, mob_neg_mob h00 (hδ1 t ht), hδ t ht])
      (by simp [← ha, mob]) (norm_nonneg v)
      (by
        rw [← hv]; conv_lhs => rw [hωv]
        rw [inv_mul_cancel_left₀ hω0])
  have h2 : dd a (δ 1) = dd 0 (‖v‖ : ℂ) := by
    rw [dd_mob, ← hv, dd, dd, pd_zero, pd_zero, norm_real, norm_norm]
  rw [h2]; exact h1

/-! ## 7. Free homotopy -/

/-- `γ₀` and `γ₁` are freely homotopic in `Y`, as closed curves on `[0, 1]`. -/
def FreeHtpy (Y : Set ℂ) (γ₀ γ₁ : ℝ → ℂ) : Prop :=
  ∃ H : ℂ → ℂ,
    ContinuousOn H (Icc 0 1 ×ℂ Icc 0 1) ∧
      MapsTo H (Icc 0 1 ×ℂ Icc 0 1) Y ∧
        (∀ t ∈ Icc (0 : ℝ) 1, H (t * I) = γ₀ t) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, H (1 + t * I) = γ₁ t) ∧ ∀ s ∈ Icc (0 : ℝ) 1, H (s + I) = H s

lemma FreeHtpy.symm {Y : Set ℂ} {γ₀ γ₁ : ℝ → ℂ} (h : FreeHtpy Y γ₀ γ₁) : FreeHtpy Y γ₁ γ₀ :=
  by
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := h
  have hm : MapsTo (fun z : ℂ => 1 - conj z) (Icc 0 1 ×ℂ Icc 0 1) (Icc 0 1 ×ℂ Icc 0 1) :=
    fun z hz => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simpa only [sub_re, one_re, conj_re, sub_nonneg] using a2
    · simpa only [sub_re, one_re, conj_re, tsub_le_iff_right, le_add_iff_nonneg_right] using a1
    · simpa only [sub_im, one_im, conj_im, sub_neg_eq_add, zero_add] using a3
    · simpa only [sub_im, one_im, conj_im, sub_neg_eq_add, zero_add] using a4
  refine
    ⟨fun z => H (1 - conj z), h1.comp (by fun_prop) hm, h2.comp hm, fun t ht => ?_,
      fun t ht => ?_, fun s hs => ?_⟩
  · rw [← h4 t ht]; simp
  · rw [← h3 t ht]; simp
  · have := h5 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    push_cast at this
    simp only [map_add, conj_ofReal, conj_I]
    rw [← this]; congr 1; ring

/-- A deck transformation of a lift is carried along a free homotopy. -/
lemma FreeHtpy.deck {Y : Set ℂ} (hP : Univ Y P) (hY : IsOpen Y) {R : ℂ → ℂ}
    (hR : ContinuousOn R (ball 0 1)) (_hRm : MapsTo R (ball 0 1) (ball 0 1))
    (hRP : ∀ z ∈ ball (0 : ℂ) 1, P (R z) = P z) {γ₀ γ₁ δ₀ : ℝ → ℂ} (h : FreeHtpy Y γ₀ γ₁)
    (hc : ContinuousOn δ₀ (Icc 0 1)) (hδ1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖δ₀ t‖ < 1)
    (hδ : ∀ t ∈ Icc (0 : ℝ) 1, P (δ₀ t) = γ₀ t) (he : δ₀ 1 = R (δ₀ 0)) :
    ∃ δ₁ : ℝ → ℂ,
      ContinuousOn δ₁ (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ‖δ₁ t‖ < 1) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, P (δ₁ t) = γ₁ t) ∧ δ₁ 1 = R (δ₁ 0) :=
  by
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := h
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have mem :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (s + t * I : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 :=
    fun s hs t ht => ⟨by simpa using hs, by simpa using ht⟩
  have hconv : Convex ℝ (Icc 0 1 ×ℂ Icc 0 1 : Set ℂ) :=
    ((convex_Icc (0 : ℝ) 1).linear_preimage reLm).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage imLm)
  have m0 : (0 : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 := by simpa using mem 0 z0 0 z0
  obtain ⟨G, k1, k2, k3, k4⟩ :=
    hP.lift_convex hY hconv h1 h2 m0 (hδ1 0 z0) (by rw [hδ 0 z0, ← h3 0 z0]; simp)
  have e1 : ∀ t ∈ Icc (0 : ℝ) 1, G (t * I) = δ₀ t :=
    lift_eq (S := Icc (0 : ℝ) 1) isPreconnected_Icc (q := P)
      (k1.comp (by fun_prop) fun t ht => by simpa using mem 0 z0 t ht) hc
      (fun t ht => hP.inj_near (k2 _ (by simpa using mem 0 z0 t ht)))
      (fun t ht => by rw [k3 _ (by simpa using mem 0 z0 t ht), h3 t ht, hδ t ht]) z0
      (by simpa using k4)
  have ms : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 := fun s hs => by
    simpa using mem s hs 0 z0
  have ms' : ∀ s ∈ Icc (0 : ℝ) 1, (s + I : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 := fun s hs => by
    simpa using mem s hs 1 z1
  have e2 : ∀ s ∈ Icc (0 : ℝ) 1, G (s + I) = R (G s) :=
    lift_eq (S := Icc (0 : ℝ) 1) isPreconnected_Icc (q := P) (k1.comp (by fun_prop) ms')
      (hR.comp (k1.comp (by fun_prop) ms) fun s hs => mem_ball1.2 (k2 _ (ms s hs)))
      (fun s hs => hP.inj_near (k2 _ (ms' s hs)))
      (fun s hs => by
        rw [k3 _ (ms' s hs), hRP _ (mem_ball1.2 (k2 _ (ms s hs))), k3 _ (ms s hs), h5 s hs])
      z0
      (by
        have a1 := e1 1 z1
        have a2 := e1 0 z0
        simp only [ofReal_one, one_mul, ofReal_zero, zero_mul] at a1 a2
        simp only [ofReal_zero, zero_add]
        rw [a1, a2, he])
  have m1 : ∀ t ∈ Icc (0 : ℝ) 1, (1 + t * I : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 := fun t ht => by
    simpa using mem 1 z1 t ht
  refine
    ⟨fun t => G (1 + t * I), k1.comp (by fun_prop) m1, fun t ht => k2 _ (m1 t ht),
      fun t ht => by rw [k3 _ (m1 t ht), h4 t ht], ?_⟩
  have := e2 1 z1
  simpa using this

end MLC.Annul
