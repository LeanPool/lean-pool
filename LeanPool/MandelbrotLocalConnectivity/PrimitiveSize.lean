/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Normed.Module.Connected
public import LeanPool.MandelbrotLocalConnectivity.Koebe
public import LeanPool.MandelbrotLocalConnectivity.Shrink

/-! # The size of primitive copies: [Jas26a, Section 10] from [Jas26a, Corollary 9.2]

`primitive_size` proves [Jas26a, Theorem 1.1] (the last inclusion, `N ⊆ D(a, C r)`) from
`SizeInput`, whose
only NEW field is `near`, Corollary 9.2. The paper bounds the image of a small disk about `0` by a
Jordan
curve; here the maximum principle is used, as the tuning map is holomorphic on the main cardioid. -/

@[expose] public section

open Set Filter Topology Metric
open scoped ComplexConjugate

namespace MLC

/-! ## Riemann maps with different base points -/

/-- The inverse of a Riemann map is holomorphic. -/
lemma Unif.exists_inv {ω : ℂ → ℂ} {Ω : Set ℂ} {a : ℂ} (h : Unif ω Ω a) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g Ω ∧
        MapsTo g Ω (ball 0 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1, g (ω z) = z) ∧ ∀ w ∈ Ω, ω (g w) = w :=
  by
  have hsurj : ∀ w ∈ Ω, ∃ z ∈ ball (0 : ℂ) 1, ω z = w := fun w hw => by
    rw [← h.image] at hw; exact hw
  choose! g hg1 hg2 using hsurj
  have hgl : ∀ z ∈ ball (0 : ℂ) 1, g (ω z) = z := fun z hz =>
    by
    have hw : ω z ∈ Ω := by rw [← h.image]; exact mem_image_of_mem _ hz
    exact h.inj (hg1 _ hw) hz (hg2 _ hw)
  refine ⟨g, fun w hw => ?_, hg1, hgl, hg2⟩
  have hz := hg1 w hw
  have hs : HasStrictDerivAt ω (deriv ω (g w)) (g w) :=
    (h.diff.analyticAt (isOpen_ball.mem_nhds hz)).hasStrictDerivAt
  have h1 :=
    hs.to_local_left_inverse (Koebe.deriv_ne_zero_of_injOn isOpen_ball h.diff h.inj hz)
      (g := g) (by filter_upwards [isOpen_ball.mem_nhds hz] with z hz using hgl z hz)
  rw [hg2 w hw] at h1
  exact h1.hasDerivAt.differentiableAt.differentiableWithinAt

/-- `1 - |(s-t)/(1-tBars)|` is bounded below by `(1-|t|)(1-|s|)/2`. -/
lemma norm_moebius_le {t s : ℂ} (ht' : ‖t‖ < 1) (hs' : ‖s‖ < 1)
    (hden2 : 1 - conj t * s ≠ 0) :
    ‖(s - t) / (1 - conj t * s)‖ ≤ 1 - (1 - ‖t‖) * (1 - ‖s‖) / 2 :=
  by
  have k : ‖1 - conj t * s‖ ^ 2 - ‖s - t‖ ^ 2 = (1 - ‖t‖ ^ 2) * (1 - ‖s‖ ^ 2) :=
    by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im]
    ring
  have hp : 0 < ‖1 - conj t * s‖ := norm_pos_iff.2 hden2
  have hp2 : ‖1 - conj t * s‖ ≤ 1 + ‖t‖ * ‖s‖ :=
    by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, RCLike.norm_conj]
  rw [norm_div, div_le_iff₀ hp]
  have ht0 := norm_nonneg t
  have hs0 := norm_nonneg s
  have hd0 := norm_nonneg (s - t)
  generalize ‖t‖ = a at *
  generalize ‖s‖ = b at *
  generalize ‖1 - conj t * s‖ = P at *
  generalize ‖s - t‖ = D at *
  have hab : 0 < (1 - a) * (1 - b) := mul_pos (by linarith) (by linarith)
  have hab1 : a * b < 1 := by nlinarith
  set v := 1 - (1 - a) * (1 - b) / 2 with hv
  have hv0 : 0 ≤ v := by rw [hv]; nlinarith
  have hv1 : v ≤ 1 := by rw [hv]; linarith
  rw [← sq_le_sq₀ hd0 (by positivity)]
  have hp3 : P ^ 2 ≤ (1 + a * b) ^ 2 := pow_le_pow_left₀ hp.le hp2 2
  have h1 : (1 - v ^ 2) * P ^ 2 ≤ (1 - v ^ 2) * (1 + a * b) ^ 2 :=
    mul_le_mul_of_nonneg_left hp3 (by nlinarith)
  have h3 : a + b ≤ v * (1 + a * b) :=
    by
    have e : v * (1 + a * b) - (a + b) = (1 - a) * (1 - b) * (1 - a * b) / 2 := by rw [hv]; ring
    have := mul_nonneg hab.le (sub_nonneg.2 hab1.le)
    linarith
  have h4 : (a + b) ^ 2 ≤ (v * (1 + a * b)) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have h5 : (1 - v ^ 2) * (1 + a * b) ^ 2 ≤ (1 - a ^ 2) * (1 - b ^ 2) := by
    linear_combination h4
  linear_combination h1 + h5 - k

lemma moeb_den {t z : ℂ} (ht : ‖t‖ < 1) (hz : ‖z‖ < 1) : 1 + conj t * z ≠ 0 := by
  intro h
  have : ‖conj t * z‖ = 1 := by rw [← neg_eq_of_add_eq_zero_right h, norm_neg, norm_one]
  rw [norm_mul, RCLike.norm_conj] at this
  nlinarith [norm_nonneg t, norm_nonneg z]

/-- The disk automorphism taking `0` to `t`. -/
noncomputable def moeb (t z : ℂ) : ℂ := (z + t) / (1 + conj t * z)

lemma moeb_diff {t : ℂ} (ht : ‖t‖ < 1) : DifferentiableOn ℂ (moeb t) (ball 0 1) :=
  fun z hz =>
  (((differentiableAt_id.add_const t).fun_div
        ((differentiableAt_id.const_mul (conj t)).const_add 1)
        (moeb_den ht (mem_ball_zero_iff.1 hz)) :
      DifferentiableAt ℂ (fun z => (z + t) / (1 + conj t * z)) z)).differentiableWithinAt

lemma moeb_maps {t : ℂ} (ht : ‖t‖ < 1) : MapsTo (moeb t) (ball 0 1) (ball 0 1) :=
  by
  intro z hz
  have hz' := mem_ball_zero_iff.1 hz
  have key : ‖1 + conj t * z‖ ^ 2 - ‖z + t‖ ^ 2 = (1 - ‖t‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
    by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im]
    ring
  rw [mem_ball_zero_iff, moeb, norm_div, div_lt_one (norm_pos_iff.2 (moeb_den ht hz')), ←
    sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have : 0 < (1 - ‖t‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg t]) (by nlinarith [norm_nonneg z])
  linarith

/-- Every `s` in the disk is `moeb t z` with `|z|` controlled. -/
lemma exists_moeb_eq {t s : ℂ} (ht : ‖t‖ < 1) (hs : ‖s‖ < 1) :
    ∃ z ∈ ball (0 : ℂ) 1, moeb t z = s ∧ ‖z‖ ≤ 1 - (1 - ‖t‖) * (1 - ‖s‖) / 2 := by
  have hden2 : 1 - conj t * s ≠ 0 := by
    have := moeb_den ht (z := -s) (by rwa [norm_neg])
    rwa [mul_neg, ← sub_eq_add_neg] at this
  have h1 := norm_moebius_le ht hs hden2
  have hzb : ‖(s - t) / (1 - conj t * s)‖ < 1 := by
    have := mul_pos (sub_pos.2 ht) (sub_pos.2 hs); linarith
  refine ⟨_, mem_ball_zero_iff.2 hzb, ?_, h1⟩
  have h2 := moeb_den ht hzb
  rw [moeb, div_eq_iff h2]
  have e := div_mul_cancel₀ (s - t) hden2
  linear_combination e

/-- Change of base point (Schwarz-Pick): radii combine to a radius below `1`. -/
lemma Unif.switch {ω ω' : ℂ → ℂ} {Ω : Set ℂ} {x x' t : ℂ} (h : Unif ω Ω x) (h' : Unif ω' Ω x')
    (ht : ‖t‖ < 1) (hx : ω t = x') {s : ℂ} (hs : ‖s‖ < 1) :
    ∃ s' : ℂ, ω' s' = ω s ∧ ‖s'‖ ≤ 1 - (1 - ‖t‖) * (1 - ‖s‖) / 2 := by
  obtain ⟨g, hgd, hgm, hgl, hgr⟩ := h'.exists_inv
  have hωm : MapsTo ω (ball 0 1) Ω := fun z hz => by rw [← h.image]; exact mem_image_of_mem _ hz
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨g (ω s), hgr _ (hωm (mem_ball_zero_iff.2 hs)), ?_⟩
  obtain ⟨z, hz, hzs, hz1⟩ := exists_moeb_eq ht hs
  have hφd : DifferentiableOn ℂ (fun z => g (ω (moeb t z))) (ball 0 1) :=
    hgd.comp (h.diff.comp (moeb_diff ht) (moeb_maps ht)) (hωm.comp (moeb_maps ht))
  have hφ0 : g (ω (moeb t 0)) = 0 := by
    have : moeb t 0 = t := by simp [moeb]
    rw [this, hx, ← h'.zero, hgl 0 h00]
  have hSch := Complex.norm_le_norm_of_mapsTo_ball hφd
    (fun z hz => ball_subset_closedBall (hgm (hωm (moeb_maps ht hz)))) hφ0 (mem_ball_zero_iff.1 hz)
  rw [hzs] at hSch
  exact hSch.trans hz1

/-! ## The complement of a small disk in `M` -/

lemma ball_quarter_subset_M : ball (0 : ℂ) (1 / 4) ⊆ M := by
  intro c hc
  rw [mem_ball_zero_iff] at hc
  have h : ∀ n, ‖(f c)^[n] 0‖ ≤ 1 / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp only [f]
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow]; nlinarith [norm_nonneg ((f c)^[n] 0)]
  exact mem_M_iff.2 fun n => (h n).trans (by norm_num)

/-- `Y = M \ D_{1/8}`. -/
noncomputable def Yset : Set ℂ := M \ ball 0 (1 / 8)

lemma isCompact_Yset : IsCompact Yset := isCompact_M.diff isOpen_ball

lemma sphere_subset_Yset : sphere (0 : ℂ) (1 / 8) ⊆ Yset := fun z hz => by
  rw [mem_sphere_zero_iff_norm] at hz
  exact ⟨ball_quarter_subset_M (mem_ball_zero_iff.2 (by rw [hz]; norm_num)), fun h => by
    rw [mem_ball_zero_iff, hz] at h; exact lt_irrefl _ h⟩

lemma isPreconnected_Yset (hM : IsPreconnected M) : IsPreconnected Yset :=
  by
  rw [isPreconnected_closed_iff]
    -- it suffices to treat a separation in which the second set misses the circle
  have key :
    ∀ A B : Set ℂ,
      IsClosed A →
        IsClosed B →
          Yset ⊆ A ∪ B →
            (Yset ∩ A).Nonempty →
              (Yset ∩ B).Nonempty →
                Disjoint (sphere (0 : ℂ) (1 / 8)) B → (Yset ∩ (A ∩ B)).Nonempty :=
    by
    intro A B hA hB hAB hYA hYB hS
    have hYc : IsClosed Yset := isCompact_Yset.isClosed
    obtain ⟨x, -, hx1, hx2⟩ :=
      isPreconnected_closed_iff.1 hM ((Yset ∩ A) ∪ closedBall 0 (1 / 8)) (Yset ∩ B)
        ((hYc.inter hA).union isClosed_closedBall) (hYc.inter hB)
        (fun z hz => by
          by_cases hb : z ∈ ball (0 : ℂ) (1 / 8)
          · exact Or.inl (Or.inr (ball_subset_closedBall hb))
          · rcases hAB ⟨hz, hb⟩ with h | h
            · exact Or.inl (Or.inl ⟨⟨hz, hb⟩, h⟩)
            · exact Or.inr ⟨⟨hz, hb⟩, h⟩)
        (let ⟨y, hy⟩ := hYA;
        ⟨y, hy.1.1, Or.inl hy⟩)
        (let ⟨y, hy⟩ := hYB;
        ⟨y, hy.1.1, hy⟩)
    rcases hx1 with h | h
    · exact ⟨x, h.1, h.2, hx2.2⟩
    · exfalso
      have h1 := hx2.1.2
      rw [mem_ball_zero_iff, not_lt] at h1
      rw [mem_closedBall_zero_iff] at h
      exact hS.le_bot ⟨mem_sphere_zero_iff_norm.2 (le_antisymm h h1), hx2.2⟩
  intro A B hA hB hAB hYA hYB
  by_cases h1 : Disjoint (sphere (0 : ℂ) (1 / 8)) B
  · exact key A B hA hB hAB hYA hYB h1
  by_cases h2 : Disjoint (sphere (0 : ℂ) (1 / 8)) A
  · obtain ⟨x, hx, hxB, hxA⟩ := key B A hB hA (by rwa [union_comm]) hYB hYA h2
    exact
      ⟨x, hx, hxA, hxB⟩
        -- the circle is connected and meets both
  have hSc : IsPreconnected (sphere (0 : ℂ) (1 / 8)) :=
    isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 _
  obtain ⟨x, hx, hxA, hxB⟩ :=
    isPreconnected_closed_iff.1 hSc A B hA hB (sphere_subset_Yset.trans hAB)
      (not_disjoint_iff_nonempty_inter.1 h2) (not_disjoint_iff_nonempty_inter.1 h1)
  exact ⟨x, sphere_subset_Yset hx, hxA, hxB⟩

/-! ## The size of primitive copies -/

/--
What Section 10 of [Jas26a] uses apart from Corollary 9.2, for the primitive copies `w ++ [i]`,
with domains `Ω w i` and
polynomials `B w i` (the critical value of the normalized return). -/
structure SizeBase (T : TuningData) (Ω : List T.P → T.P → Set ℂ)
    (B : List T.P → T.P → ℂ → ℂ) (L : ℝ) : Prop where
  /-- NEW (definition of `Ω`, [Jas26a, Section 9]): the copy lies in `Ω` -/
  copy_sub : ∀ w i, ¬T.satellite i → ∀ y : M, ((T.comp (w ++ [i]) y : M) : ℂ) ∈ Ω w i
  /--
  ACCEPTED: `Ω` is a component of `{|B| < L}` for a polynomial `B`, so it is simply connected, and
  it
    has Riemann maps -/
  riemann : ∀ w i, ¬T.satellite i → ∀ x ∈ Ω w i, ∃ ω, Unif ω (Ω w i) x
  isOpen : ∀ w i, ¬T.satellite i → IsOpen (Ω w i)
  diff : ∀ w i, ¬T.satellite i → DifferentiableOn ℂ (B w i) (Ω w i)
  bound : ∀ w i, ¬T.satellite i → ∀ c ∈ Ω w i, ‖B w i c‖ ≤ L
  center : ∀ w i, ¬T.satellite i → B w i (T.center (w ++ [i])) = 0
  /--
  [Jas26a, Lemma 10.2], `1 / r = 2 |B'(a)|`: ACCEPTED, from [Mil00b, Theorem 6.5] and a computation
  -/
  radius :
    ∀ w i,
      ¬T.satellite i →
        ∀ ψ,
          Unif ψ (T.main (w ++ [i])) (T.center (w ++ [i])) →
            1 = 2 * ‖deriv ψ 0‖ * ‖deriv (B w i) (T.center (w ++ [i]))‖
  /-- ACCEPTED [Lyu99, §5.1]: the tuning map is holomorphic on the main cardioid -/
  holo :
    ∀ w i,
      ¬T.satellite i →
        ∃ F : ℂ → ℂ,
          DifferentiableOn ℂ F (ball 0 (1 / 4)) ∧
            ∀ y : M, (y : ℂ) ∈ ball (0 : ℂ) (1 / 4) → F y = (T.comp (w ++ [i]) y : M)

/-- What Section 10 of [Jas26a] uses. -/
structure SizeInput (T : TuningData) (Ω : List T.P → T.P → Set ℂ)
    (B : List T.P → T.P → ℂ → ℂ) (L : ℝ) : Prop extends SizeBase T Ω B L where
  /--
  NEW, [Jas26a, Corollary 9.2] with one radius: near `y ≠ 0` the images under all tuning maps stay
  within
    a bounded hyperbolic distance of the image of `y` -/
  near :
    ∀ y : M,
      (y : ℂ) ≠ 0 →
        ∃ V ∈ 𝓝 y,
          ∀ w i,
            ¬T.satellite i →
              ∀ ω,
                Unif ω (Ω w i) (T.comp (w ++ [i]) y : M) →
                  ∀ y' ∈ V, ∃ t : ℂ, ‖t‖ ≤ 1 / 2 ∧ ω t = (T.comp (w ++ [i]) y' : M)

variable {T : TuningData} {Ω : List T.P → T.P → Set ℂ} {B : List T.P → T.P → ℂ → ℂ} {L : ℝ}

/--
`Within ρ y y'`: in every primitive copy the image of `y'` is within radius `ρ` of the image of `y`.
-/
def Within (T : TuningData) (Ω : List T.P → T.P → Set ℂ) (ρ : ℝ) (y y' : M) : Prop :=
  ∀ w i,
    ¬T.satellite i →
      ∀ ω,
        Unif ω (Ω w i) (T.comp (w ++ [i]) y : M) →
          ∃ t : ℂ, ‖t‖ ≤ ρ ∧ ω t = (T.comp (w ++ [i]) y' : M)

lemma Within.trans (I : SizeInput T Ω B L) {ρ σ : ℝ} (hρ : ρ < 1) (hσ : σ < 1) {x y z : M}
    (h1 : Within T Ω ρ y x) (h2 : Within T Ω σ y z) :
    Within T Ω (1 - (1 - ρ) * (1 - σ) / 2) x z := by
  intro w i hi ω' hω'
  obtain ⟨ω, hω⟩ := I.riemann w i hi _ (I.copy_sub w i hi y)
  obtain ⟨t, ht, htx⟩ := h1 w i hi ω hω
  obtain ⟨s, hs, hsz⟩ := h2 w i hi ω hω
  obtain ⟨s', h3, h4⟩ := hω.switch hω' (ht.trans_lt hρ) htx (hs.trans_lt hσ)
  refine ⟨s', h4.trans ?_, h3.trans hsz⟩
  have : (1 - ρ) * (1 - σ) ≤ (1 - ‖t‖) * (1 - ‖s‖) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

lemma lt_one_comb {ρ σ : ℝ} (hρ : ρ < 1) (hσ : σ < 1) : 1 - (1 - ρ) * (1 - σ) / 2 < 1 := by
  have := mul_pos (sub_pos.2 hρ) (sub_pos.2 hσ); linarith

lemma Within.refl (y : M) : Within T Ω 0 y y := fun w i _ ω hω =>
  ⟨0, by simp, hω.zero⟩

lemma Within.mono {ρ σ : ℝ} (h : ρ ≤ σ) {y z : M} (h1 : Within T Ω ρ y z) : Within T Ω σ y z :=
  fun w i hi ω hω => let ⟨t, ht, e⟩ := h1 w i hi ω hω; ⟨t, ht.trans h, e⟩

/-- [Jas26a, Lemma 10.1]: every primitive copy has bounded hyperbolic diameter in `Ω`. -/
theorem hyperbolic_diameter (hM : IsPreconnected M) (I : SizeInput T Ω B L) :
    ∃ ρ < 1, 0 ≤ ρ ∧ ∀ x y : M, Within T Ω ρ x y := by
  classical
  have hne : ∀ y : M, (y : ℂ) ∈ Yset → (y : ℂ) ≠ 0 := fun y hy h => hy.2 (by rw [h]; simp)
  choose! V hV hVw using I.near
  let Y : Set M := {y | (y : ℂ) ∈ Yset}
  have hYimg : Subtype.val '' Y = Yset := by
    ext z; exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hz => ⟨⟨z, hz.1⟩, hz, rfl⟩⟩
  have hYcomp : IsCompact Y := Topology.IsInducing.subtypeVal.isCompact_iff.2 (hYimg ▸
      isCompact_Yset)
  have hYconn : IsPreconnected Y :=
    Topology.IsInducing.subtypeVal.isPreconnected_image.1 (hYimg ▸ isPreconnected_Yset hM)
  obtain ⟨S, hS⟩ := hYcomp.elim_nhds_subcover' (fun y _ => V y)
    fun y hy => hV y (hne y hy)
  -- the base point
  have h8 : (1 / 8 : ℂ) ∈ Yset := sphere_subset_Yset (by simp)
  let y₀ : M := ⟨1 / 8, h8.1⟩
  have hy₀ : y₀ ∈ Y := h8
  -- points at bounded distance from `y₀`, uniformly in the copy: open and closed in `Y`
  have hnear : ∀ y ∈ Y, ∀ y' ∈ V y, Within T Ω (1 / 2) y y' := fun y hy y' hy' w i hi ω hω =>
    hVw y (hne y hy) w i hi ω hω y' hy'
  have hstep : ∀ y ∈ Y, ∀ x ∈ V y, ∀ x' ∈ V y, ∀ ρ < 1, Within T Ω ρ y₀ x →
      ∃ σ < 1, Within T Ω σ y₀ x' := by
    intro y hy x hx x' hx' ρ hρ h
    have h1 := Within.trans I (by norm_num) (by norm_num) (hnear y hy x hx) (hnear y hy x' hx')
    have hτ : (1 : ℝ) - (1 - 1 / 2) * (1 - 1 / 2) / 2 < 1 := by norm_num
    -- `x → y₀` by symmetry, then `y₀ → x'`
    have h2 := Within.trans I hρ (by norm_num : (0 : ℝ) < 1) h (Within.refl y₀)
    exact ⟨_, lt_one_comb (lt_one_comb hρ (by norm_num)) hτ, Within.trans I (lt_one_comb hρ (by
        norm_num)) hτ h2 h1⟩
  let R : Set M := {x | ∃ ρ < 1, Within T Ω ρ y₀ x}
  have hYR : Y ⊆ R := by
    by_contra hcon
    obtain ⟨z, hz, hzR⟩ := not_subset.1 hcon
    let U₁ : Set M := ⋃ y ∈ {y ∈ Y | (V y ∩ R).Nonempty}, interior (V y)
    let U₂ : Set M := ⋃ y ∈ {y ∈ Y | ¬ (V y ∩ R).Nonempty}, interior (V y)
    have hU₁R : U₁ ⊆ R := by
      intro x hx
      simp only [U₁, mem_iUnion] at hx
      obtain ⟨y, ⟨hy, x₁, hx₁, ρ, hρ, h⟩, hxy⟩ := hx
      exact hstep y hy x₁ hx₁ x (interior_subset hxy) ρ hρ h
    have hU₂R : ∀ x ∈ U₂, x ∉ R := by
      intro x hx hxR
      simp only [U₂, mem_iUnion] at hx
      obtain ⟨y, ⟨hy, hn⟩, hxy⟩ := hx
      exact hn ⟨x, interior_subset hxy, hxR⟩
    have hself : ∀ y ∈ Y, y ∈ interior (V y) := fun y hy => mem_interior_iff_mem_nhds.2 (hV y (hne
        y hy))
    have hcov : Y ⊆ U₁ ∪ U₂ := by
      intro y hy
      by_cases h : (V y ∩ R).Nonempty
      · exact Or.inl (mem_biUnion (x := y) ⟨hy, h⟩ (hself y hy))
      · exact Or.inr (mem_biUnion (x := y) ⟨hy, h⟩ (hself y hy))
    have hy₀R : y₀ ∈ R := ⟨0, by norm_num, Within.refl y₀⟩
    obtain ⟨x, -, hx1, hx2⟩ := hYconn U₁ U₂ (isOpen_biUnion fun _ _ => isOpen_interior)
      (isOpen_biUnion fun _ _ => isOpen_interior) hcov
      ⟨y₀, hy₀, (hcov hy₀).resolve_right fun h => hU₂R _ h hy₀R⟩
      ⟨z, hz, (hcov hz).resolve_left fun h => hzR (hU₁R h)⟩
    exact hU₂R x hx2 (hU₁R hx1)
  -- one radius for all of `Y`
  obtain ⟨ρ, hρ1, hρ0, hρ⟩ : ∃ ρ < 1, 0 ≤ ρ ∧ ∀ y ∈ Y, Within T Ω ρ y₀ y := by
    choose! r hr1 hr2 using fun y (hy : y ∈ Y) => hYR hy
    have hτ : (1 : ℝ) / 2 < 1 := by norm_num
    -- radius for all points of `V y`
    have h1 : ∀ y ∈ Y, ∀ y' ∈ V y, Within T Ω
        (1 - (1 - (1 - (1 - r y) * (1 - 0) / 2)) * (1 - 1 / 2) / 2) y₀ y' := fun y hy y' hy' =>
      Within.trans I (lt_one_comb (hr1 y hy) one_pos) hτ
        (Within.trans I (hr1 y hy) one_pos (hr2 y hy) (Within.refl y₀)) (hnear y hy y' hy')
    let ϱ : M → ℝ := fun y => 1 - (1 - (1 - (1 - r y) * (1 - 0) / 2)) * (1 - 1 / 2) / 2
    have hϱ : ∀ y ∈ Y, ϱ y < 1 := fun y hy => lt_one_comb (lt_one_comb (hr1 y hy) one_pos) hτ
    have hSne : S.Nonempty := by
      obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hS hy₀); exact ⟨y, hy⟩
    obtain ⟨m, hm, hmax⟩ := S.exists_max_image (fun y => ϱ y) hSne
    refine ⟨max 0 (ϱ m), max_lt one_pos (hϱ m m.property), le_max_left _ _, fun y hy => ?_⟩
    obtain ⟨y', hy', hyy⟩ := mem_iUnion₂.1 (hS hy)
    exact (h1 y' y'.property y hyy).mono ((hmax y' hy').trans (le_max_right _ _))
  -- the disk about `0`, by the maximum principle
  have hall : ∀ y : M, Within T Ω ρ y₀ y := by
    intro y
    by_cases hy : y ∈ Y
    · exact hρ y hy
    have hyb : (y : ℂ) ∈ ball (0 : ℂ) (1 / 8) := by
      by_contra h; exact hy ⟨y.property, h⟩
    intro w i hi ω hω
    obtain ⟨F, hF, hFτ⟩ := I.holo w i hi
    obtain ⟨g, hgd, hgm, hgl, hgr⟩ := hω.exists_inv
    have hsub : closedBall (0 : ℂ) (1 / 8) ⊆ ball 0 (1 / 4) := closedBall_subset_ball (by norm_num)
    have hFm : MapsTo F (ball 0 (1 / 4)) (Ω w i) := fun z hz => by
      rw [hFτ ⟨z, ball_quarter_subset_M hz⟩ hz]; exact I.copy_sub w i hi _
    have hgF : DifferentiableOn ℂ (g ∘ F) (ball 0 (1 / 4)) := hgd.comp hF hFm
    have hcl : closure (ball (0 : ℂ) (1 / 8)) = closedBall 0 (1 / 8) := closure_ball 0 (by norm_num)
    have hmp := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) (1 / 8)) (C := ρ)
      (f := g ∘ F) isBounded_ball
      ((hgF.mono (by rw [hcl]; exact hsub)).diffContOnCl) (fun z hz => by
        rw [frontier_ball 0 (by norm_num)] at hz
        have hz' : (⟨z, (sphere_subset_Yset hz).1⟩ : M) ∈ Y := sphere_subset_Yset hz
        obtain ⟨t, ht, e⟩ := hρ _ hz' w i hi ω hω
        have hz4 : z ∈ ball (0 : ℂ) (1 / 4) := hsub (sphere_subset_closedBall hz)
        rw [Function.comp_apply, hFτ ⟨z, (sphere_subset_Yset hz).1⟩ hz4, ← e, hgl t
            (mem_ball_zero_iff.2 (ht.trans_lt hρ1))]
        exact ht) (subset_closure hyb)
    have hy4 := hsub (ball_subset_closedBall hyb)
    exact ⟨g (F y), hmp, by rw [hgr _ (hFm hy4), hFτ y hy4]⟩
  exact ⟨_, lt_one_comb hρ1 hρ1, by nlinarith, fun x y => Within.trans I hρ1 hρ1 (hall x) (hall y)⟩

/-- **[Jas26a, Theorem 1.1]**, `N ⊆ D(a, C r)`, from Corollary 9.2 and accepted facts
(`SizeInput`). This is
the field `primitive` of `NewClaims`. -/
theorem primitive_size (hM : IsPreconnected M) (I : SizeInput T Ω B L) :
    ∃ C : ℝ, ∀ w i, ¬ T.satellite i → ∀ ψ, Unif ψ (T.main (w ++ [i])) (T.center (w ++ [i])) →
      ∀ x ∈ T.copy (w ++ [i]), ‖(x : ℂ) - T.center (w ++ [i])‖ ≤ C * ‖deriv ψ 0‖ := by
  obtain ⟨ρ, hρ1, hρ0, hρ⟩ := hyperbolic_diameter hM I
  refine ⟨2 * L * ρ / (1 - ρ) ^ 2, fun w i hi ψ hψ x hx => ?_⟩
  obtain ⟨y, rfl⟩ := hx
  let o : M := ⟨0, zero_mem_M⟩
  have hctr : T.center (w ++ [i]) = ((T.comp (w ++ [i]) o : M) : ℂ) := rfl
  obtain ⟨ω, hω⟩ := I.riemann w i hi _ (I.copy_sub w i hi o)
  obtain ⟨t, ht, e⟩ := hρ o y w i hi ω hω
  have hg := Koebe.growth hω.diff hω.inj (ht.trans_lt hρ1)
  rw [e, hω.zero, ← hctr] at hg
  refine hg.trans ?_
  -- Schwarz's lemma for `B ∘ ω`
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hωm : MapsTo ω (ball 0 1) (Ω w i) := fun z hz => by
    rw [← hω.image]; exact mem_image_of_mem _ hz
  have ha : T.center (w ++ [i]) ∈ Ω w i := by rw [hctr]; exact I.copy_sub w i hi o
  have hL : 0 ≤ L := (norm_nonneg _).trans (I.bound w i hi _ ha)
  have hc0 : (B w i ∘ ω) 0 = 0 := by
    rw [Function.comp_apply, hω.zero, ← hctr]; exact I.center w i hi
  have hS := Complex.norm_deriv_le_div_of_mapsTo_ball (R₂ := L) ((I.diff w i hi).comp hω.diff hωm)
    (fun z hz => by
      rw [hc0, mem_closedBall_zero_iff]; exact I.bound w i hi _ (hωm hz)) one_pos
  have hd : deriv (B w i ∘ ω) 0 = deriv (B w i) (T.center (w ++ [i])) * deriv ω 0 := by
    rw [deriv_comp]
    · rw [hω.zero, ← hctr]
    · rw [hω.zero, ← hctr]; exact (I.diff w i hi).differentiableAt ((I.isOpen w i hi).mem_nhds ha)
    · exact hω.diff.differentiableAt (isOpen_ball.mem_nhds h00)
  rw [hd, norm_mul, div_one] at hS
  have hr := I.radius w i hi ψ hψ
  have hω' : ‖deriv ω 0‖ ≤ 2 * L * ‖deriv ψ 0‖ := by
    calc ‖deriv ω 0‖ = 1 * ‖deriv ω 0‖ := (one_mul _).symm
      _ = 2 * ‖deriv ψ 0‖ * (‖deriv (B w i) (T.center (w ++ [i]))‖ * ‖deriv ω 0‖) := by
          rw [hr]; ring
      _ ≤ 2 * ‖deriv ψ 0‖ * L := mul_le_mul_of_nonneg_left hS (by positivity)
      _ = _ := by ring
  have h1 : ‖t‖ / (1 - ‖t‖) ^ 2 ≤ ρ / (1 - ρ) ^ 2 := by
    have : (1 - ρ) ^ 2 ≤ (1 - ‖t‖) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact div_le_div₀ hρ0 ht (pow_pos (by linarith) 2) this
  calc ‖deriv ω 0‖ * ‖t‖ / (1 - ‖t‖) ^ 2 = ‖deriv ω 0‖ * (‖t‖ / (1 - ‖t‖) ^ 2) :=
      mul_div_assoc _ _ _
    _ ≤ (2 * L * ‖deriv ψ 0‖) * (ρ / (1 - ρ) ^ 2) := mul_le_mul hω' h1 (by positivity)
        (by positivity)
    _ = _ := by ring

end MLC
