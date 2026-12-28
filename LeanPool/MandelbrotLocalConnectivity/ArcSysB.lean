/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ArcSysA
public import LeanPool.MandelbrotLocalConnectivity.KahnTreeB

/-! # Arcs and rays, part B

Part of the proof in `MLC/ArcSys.lean` (see the table there): a lift of an arc and a lift of a ray
that cross once are linked (`linked`). No hypotheses beyond the universal covering, which is an
argument.
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.ArcSys
open MLC.AlignM MLC.Cusp
open MLC.ArmLoop (wind wind_eq lift_eq mem_ball1)
open MLC.KahnTreeB (VO)

/-! ## 4. The parameter on the line -/

/-- `ℝ → (0, 1)` -/
noncomputable def sg (y : ℝ) : ℝ := Real.exp y / (1 + Real.exp y)
/-- `(0, 1) → ℝ` -/
noncomputable def lt (t : ℝ) : ℝ := Real.log (t / (1 - t))

lemma sg_mem (y : ℝ) : sg y ∈ Ioo (0 : ℝ) 1 := by
  have := Real.exp_pos y
  exact ⟨by unfold sg; positivity, by unfold sg; rw [div_lt_one (by positivity)]; linarith⟩
lemma sg_cont : Continuous sg := by
  unfold sg; exact Real.continuous_exp.div (by fun_prop)
    fun y => by have := Real.exp_pos y; positivity
lemma sg_ratio (y : ℝ) : sg y / (1 - sg y) = Real.exp y := by
  have h := Real.exp_pos y
  have : 1 - sg y = 1 / (1 + Real.exp y) := by unfold sg; field_simp; ring
  rw [this]; unfold sg; field_simp
lemma exp_lt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : Real.exp (lt t) = t / (1 - t) :=
  Real.exp_log (div_pos ht.1 (by linarith [ht.2]))
lemma sg_lt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : sg (lt t) = t := by
  have : 1 - t ≠ 0 := by linarith [ht.2]
  unfold sg; rw [exp_lt ht]; field_simp; ring
lemma lt_sg (y : ℝ) : lt (sg y) = y := by unfold lt; rw [sg_ratio, Real.log_exp]
lemma lt_cont : ContinuousOn lt (Ioo 0 1) := fun t ht => by
  have h1 : 1 - t ≠ 0 := (sub_pos.2 ht.2).ne'
  have h2 : t / (1 - t) ≠ 0 := div_ne_zero ht.1.ne' h1
  have h3 : ContinuousAt (fun t : ℝ => t / (1 - t)) t := by
    have h4 : ContinuousAt (fun t : ℝ => 1 - t) t := by fun_prop
    have h5 : ContinuousAt (fun t : ℝ => t) t := by fun_prop
    exact h5.div h4 h1
  exact (h3.log h2).continuousWithinAt
lemma sg_mono {x y : ℝ} (h : x < y) : sg x < sg y := by
  have h1 := Real.exp_lt_exp.2 h; have := Real.exp_pos x; have := Real.exp_pos y
  unfold sg; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
lemma sg_small {δ : ℝ} (hδ : 0 < δ) : ∃ m, ∀ y < m, sg y < δ :=
  by
  have h : min δ (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
  exact
    ⟨lt (min δ (1 / 2)), fun y hy => by
      have := sg_mono hy; rw [sg_lt h] at this
      exact this.trans_le (min_le_left _ _)⟩
lemma sg_large {δ : ℝ} (hδ : 0 < δ) : ∃ m, ∀ y > m, 1 - sg y < δ :=
  by
  have h : min δ (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
  exact
    ⟨lt (1 - min δ (1 / 2)), fun y hy => by
      have := sg_mono hy; rw [sg_lt (io h)] at this
      linarith [min_le_left δ (1 / 2)]⟩

/-! ## 5. Lifts that cross once -/

lemma joined_of {S : Set ℂ} {f : ℝ → ℂ} {a b : ℝ} (hf : ContinuousOn f (uIcc a b))
    (hm : ∀ t ∈ uIcc a b, f t ∈ S) : JoinedIn S (f a) (f b) :=
  by
  have h : IsPathConnected (uIcc a b) :=
    (convex_uIcc a b).isPathConnected ⟨a, left_mem_uIcc⟩
  exact
    ((h.image' hf).joinedIn _ ⟨a, left_mem_uIcc, rfl⟩ _ ⟨b, right_mem_uIcc, rfl⟩).mono
      (by rintro _ ⟨t, ht, rfl⟩; exact hm t ht)

/-- the homotopy `H` in the parameter on the line, lifted -/
lemma lift_line {D : Set ℂ} {P : ℂ → ℂ} (hP : Univ Dᶜ P) (hD : IsClosed D) {H : ℝ × ℝ → ℂ}
    (hH : ContinuousOn H (Icc 0 1 ×ˢ Ioo 0 1))
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∉ D) {B : ℝ → ℂ}
    (hB : Continuous B) (mB : ∀ y, B y ∈ ball (0 : ℂ) 1)
    (e : ∀ t ∈ Ioo (0 : ℝ) 1, H (0, t) = P (B (lt t))) :
    ∃ L : ℝ × ℝ → ℂ,
      ContinuousOn L (Icc 0 1 ×ˢ univ) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ y, L (s, y) ∈ ball (0 : ℂ) 1 ∧ P (L (s, y)) = H (s, sg y)) ∧
          ∀ y, L (0, y) = B y :=
  by
  have e' : ∀ y, H (0, sg y) = P (B y) := fun y => by rw [e _ (sg_mem y), lt_sg]
  have hK : Convex ℝ {z : ℂ | z.re ∈ Icc (0 : ℝ) 1} :=
    (convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm
  have sc := sg_cont
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    hP.lift_convex hD.isOpen_compl hK (g := fun z => H (z.re, sg z.im))
      (hH.comp (by fun_prop) fun z hz => ⟨hz, sg_mem _⟩) (fun z hz => ha _ hz _ (sg_mem _))
      (y₀ := 0) (a := B 0) (by simp) (mem_ball1.1 (mB 0)) (by simp [e'])
  have m : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, (⟨s, y⟩ : ℂ) ∈ {z : ℂ | z.re ∈ Icc (0 : ℝ) 1} :=
    fun s hs y => hs
  have mk : Continuous fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  refine
    ⟨fun q => G ⟨q.1, q.2⟩, g1.comp mk.continuousOn fun q hq => hq.1, fun s hs y =>
      ⟨mem_ball1.2 (g2 _ (m s hs y)), g3 _ (m s hs y)⟩, fun y => ?_⟩
  refine
    lift_eq (S := univ) isPreconnected_univ (f := fun y : ℝ => G ⟨0, y⟩) (g := B) (q := P)
      ?_ hB.continuousOn (fun y _ => hP.inj_near (g2 _ (m 0 i0 y))) (fun y _ => ?_)
      (mem_univ 0) g4 y (mem_univ y)
  · rw [continuousOn_univ];
    exact
      g1.comp_continuous (mk.comp (by fun_prop : Continuous fun y : ℝ => ((0 : ℝ), y)))
        fun y => m 0 i0 y
  · exact (g3 _ (m 0 i0 y)).trans (e' y)

/-- **Linked arcs cannot be made disjoint.** `B` and `C` are lifts of a path `b` between the holes
and of a path `c` from the holes to `∞`; they cross exactly once, and the end of `C` at the holes
is in
another component over the collar than the ends of `B`. -/
theorem linked {D N : Set ℂ} {P : ℂ → ℂ} (hP : Univ Dᶜ P) (hD : IsCompact D) {O : Set ℂ}
    (hO : IsOpen O) (hDO : D ⊆ O) (hON : O \ D ⊆ N \ D) {B C : ℝ → ℂ} (hB : Continuous B)
    (hC : Continuous C)
    (mB : ∀ y, B y ∈ ball (0 : ℂ) 1) (mC : ∀ y, C y ∈ ball (0 : ℂ) 1) {Hb Hc : ℝ × ℝ → ℂ}
        (hb : OHtp D Hb) (hc : VO D Hc) (eb : ∀ t ∈ Ioo (0 : ℝ) 1, Hb (0, t) = P (B (lt t)))
    (ec : ∀ t ∈ Ioo (0 : ℝ) 1, Hc (0, t) = P (C (lt t))) (dis : ∀ t ∈ Ioo (0 : ℝ) 1,
        ∀ u ∈ Ioo (0 : ℝ) 1, Hb (1, t) ≠ Hc (1, u)) {m : ℝ}
    (nj : ∀ x < m, ∀ y, (y < m ∨ -m < y) → ¬ JoinedIn (ball 0 1 ∩ P ⁻¹' (N \ D)) (B y) (C x))
        {w₀ : ℂ} (cr : ∀ x y, C x = B y → x = w₀.re ∧ y = w₀.im)
    {k : ℂ} {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hk : k ≠ 0) (hg : Continuous g) (e : ∀ w ∈
        closedBall w₀ r, ‖C w.re - B w.im - k * g w‖ ≤ ‖k‖ / 2 * ‖g w‖)
    (hs : (∀ w ≠ w₀, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s : ℂ) * g w + s * (starRingEnd ℂ) (w - w₀) ≠ 0)
        ∨ ∀ w ≠ w₀, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s : ℂ) * g w + s * (w - w₀) ≠ 0) : False := by
  obtain ⟨Lb, b1, b2, b3⟩ := lift_line hP hD.isClosed hb.cont hb.avoid hB mB eb
  obtain ⟨Lc, c1, c2, c3⟩ := lift_line hP hD.isClosed hc.cont hc.avoid hC mC ec
  -- all times at which the projections can meet
  obtain ⟨δ₁, d1, d1'⟩ := hc.src O hO hDO
  obtain ⟨δ₂, d2, d2'⟩ := hb.src O hO hDO
  obtain ⟨δ₃, d3, d3'⟩ := hb.tgt O hO hDO
  -- `b` is bounded
  have bbd : ∃ Rb, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, ‖Hb (s, t)‖ ≤ Rb := by
    obtain ⟨R₀, r0⟩ := hD.isBounded.exists_norm_le
    obtain ⟨δ, k1, k2⟩ := hb.src (ball 0 (R₀ + 1)) isOpen_ball fun w hw => by
        rw [mem_ball_zero_iff]; linarith [r0 w hw]
    obtain ⟨δ', k1', k2'⟩ := hb.tgt (ball 0 (R₀ + 1)) isOpen_ball fun w hw =>
        by rw [mem_ball_zero_iff]; linarith [r0 w hw]
    have p1 : 0 < min δ (1 / 2) := by positivity
    have p2 : 0 < min δ' (1 / 2) := by positivity
    have hcp : IsCompact (Hb '' (Icc 0 1 ×ˢ Icc (min δ (1 / 2)) (1 - min δ' (1 / 2)))) :=
        (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (hb.cont.mono (prod_mono_right fun t ht => ⟨p1.trans_le ht.1, by linarith [ht.2]⟩))
    obtain ⟨R₁, r1⟩ := hcp.isBounded.exists_norm_le
    refine ⟨max R₁ (R₀ + 1), fun s hs t ht => ?_⟩
    by_cases h : t < min δ (1 / 2)
    · exact (mem_ball_zero_iff.1 (k2 s hs t ht (h.trans_le (min_le_left _ _)))).le.trans
        (le_max_right _ _)
    by_cases h' : 1 - t < min δ' (1 / 2)
    · exact (mem_ball_zero_iff.1 (k2' s hs t ht (h'.trans_le (min_le_left _ _)))).le.trans
        (le_max_right _ _)
    · exact (r1 _ ⟨(s, t), ⟨hs, by linarith, by linarith⟩, rfl⟩).trans (le_max_left _ _)
  obtain ⟨Rb, rb⟩ := bbd
  obtain ⟨δ₄, d4, d4'⟩ := hc.top Rb
  have cpt : ∀ {a b : ℝ}, 0 < a → b < 1 → ∀ {H : ℝ × ℝ → ℂ}, ContinuousOn H (Icc 0 1 ×ˢ Ioo 0 1)
      → IsClosed (H '' (Icc 0 1 ×ˢ Icc a b)) := fun h h' H hH =>
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hH.mono (prod_mono_right fun t ht
        => ⟨h.trans_le ht.1, ht.2.trans_lt h'⟩))).isClosed
  -- the middle part of `c` stays away from the holes
  obtain ⟨m₁, e1⟩ := sg_small d1
  obtain ⟨m₂, e2⟩ := sg_small d2
  obtain ⟨m₃, e3⟩ := sg_large d3
  obtain ⟨m₄, e4⟩ := sg_large d4
  set M₁ := min m₁ m with hM₁
  have cM := cpt (sg_mem M₁).1 (sg_mem m₄).2 hc.cont
  obtain ⟨δ₅, d5, d5'⟩ := hb.src _ cM.isOpen_compl (by
    rintro w hw ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩; exact hc.avoid s hs t ⟨(sg_mem _).1.trans_le ht.1,
        ht.2.trans_lt (sg_mem _).2⟩ hw)
  obtain ⟨δ₆, d6, d6'⟩ := hb.tgt _ cM.isOpen_compl (by
    rintro w hw ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩; exact hc.avoid s hs t ⟨(sg_mem _).1.trans_le ht.1,
        ht.2.trans_lt (sg_mem _).2⟩ hw)
  obtain ⟨m₅, e5⟩ := sg_small d5
  obtain ⟨m₆, e6⟩ := sg_large d6
  set M₂ := min (min m₂ m₅) m with hM₂
  set M₃ := max (max m₃ m₆) (-m) with hM₃
  have cM' := cpt (sg_mem M₂).1 (sg_mem M₃).2 hb.cont
  obtain ⟨δ₇, d7, d7'⟩ := hc.src _ cM'.isOpen_compl (by
    rintro w hw ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩; exact hb.avoid s hs t ⟨(sg_mem _).1.trans_le ht.1,
        ht.2.trans_lt (sg_mem _).2⟩ hw)
  obtain ⟨m₇, e7⟩ := sg_small d7
  have sle : ∀ {x y}, x ≤ y → sg x ≤ sg y := fun {x y} h => by rcases h.lt_or_eq with h | h; exacts
    [(sg_mono h).le, h ▸ le_rfl]
  -- the ends of the lifts stay in their components
  have stay : ∀ {H L : ℝ × ℝ → ℂ} {A : ℝ → ℂ}, (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t)
      ∉ D) → ContinuousOn L (Icc 0 1 ×ˢ univ) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y, L (s, y) ∈ ball (0 : ℂ) 1 ∧ P (L (s, y)) = H (s, sg y)) → (∀ y,
          L (0, y) = A y) → ∀ y, (∀ s ∈ Icc (0 : ℝ) 1, H (s, sg y) ∈ O) → ∀ s ∈ Icc (0 : ℝ) 1,
      JoinedIn (ball 0 1 ∩ P ⁻¹' (N \ D)) (A y) (L (s, y)) := fun {H L A} ha l1 l2 l3 y hy s hs =>
          by
    rw [← l3 y]
    have hu : uIcc 0 s ⊆ Icc (0 : ℝ) 1 := by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    refine joined_of (f := fun s => L (s, y)) (l1.comp (by fun_prop) fun s hs => ⟨hu hs, trivial⟩)
        fun s hs => ⟨(l2 s (hu hs) y).1, ?_⟩
    rw [mem_preimage, (l2 s (hu hs) y).2]; exact hON ⟨hy s (hu hs), ha s (hu hs) _ (sg_mem y)⟩
  have zer : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x y, Lc (s, x) = Lb (s, y) → (m₇ ≤ x ∧ x ≤ m₄)
      ∧ M₂ ≤ y ∧ y ≤ M₃ := fun s hs x y h => by
    have h' : Hc (s, sg x) = Hb (s, sg y) := by rw [← (c2 s hs x).2, h, (b2 s hs y).2]
    have x4 : x ≤ m₄ := by
      by_contra! h1
      have := d4' s hs _ (sg_mem x) (e4 x h1)
      rw [h'] at this; exact absurd (rb s hs _ (sg_mem y)) (not_le.2 this)
    have hy : M₂ ≤ y ∧ y ≤ M₃ := by
      by_contra hcon
      have hyO : (∀ s ∈ Icc (0 : ℝ) 1, Hb (s, sg y) ∈ O) ∧ (y < m ∨ -m < y) ∧ Hb (s, sg y)
          ∉ Hc '' (Icc 0 1 ×ˢ Icc (sg M₁) (sg m₄)) := by
        rw [not_and_or, not_le, not_le] at hcon
        rcases hcon with h1 | h1
        · simp only [M₂, lt_min_iff] at h1
          exact ⟨fun s hs => d2' s hs _ (sg_mem y) (e2 y h1.1.1), Or.inl h1.2, d5' s hs _ (sg_mem
              y) (e5 y h1.1.2)⟩
        · simp only [M₃, max_lt_iff] at h1
          exact ⟨fun s hs => d3' s hs _ (sg_mem y) (e3 y h1.1.1), Or.inr h1.2, d6' s hs _ (sg_mem
              y) (e6 y h1.1.2)⟩
      obtain ⟨k1, k2, k3⟩ := hyO
      have hx : x < M₁ := by
        by_contra! h1
        exact k3 ⟨(s, sg x), ⟨hs, sle h1, sle x4⟩, h'⟩
      simp only [M₁, lt_min_iff] at hx
      have j1 := stay hb.avoid b1 b2 b3 y k1 s hs
      have j2 := stay hc.avoid c1 c2 c3 x (fun s hs => d1' s hs _ (sg_mem x) (e1 x hx.1)) s hs
      rw [h] at j2
      exact nj x hx.2 y k2 (j1.trans j2.symm)
    refine ⟨⟨?_, x4⟩, hy⟩
    by_contra! h1
    exact d7' s hs _ (sg_mem x) (e7 x h1) ⟨(s, sg y), ⟨hs, sle hy.1, sle hy.2⟩, h'.symm⟩
  refine no_link (F := fun v => Lc (v.1, v.2.re) - Lb (v.1, v.2.im)) (w₀ := w₀) (R :=
      (|m₇| + |m₄| + |w₀.re|) + (|M₂| + |M₃| + |w₀.im|) + 1) ?_ (fun s hs w hw => ?_)
      (fun w hw => ?_) (fun w hw => ?_) hr hk hg
    (fun w hw => ?_) hs
  · exact (c1.comp (f := fun v : ℝ × ℂ => (v.1, v.2.re)) (s := Icc 0 1 ×ˢ univ) (by fun_prop)
      fun v hv => ⟨hv.1, trivial⟩).sub
      (b1.comp (f := fun v : ℝ × ℂ => (v.1, v.2.im)) (s := Icc 0 1 ×ˢ univ) (by fun_prop)
          fun v hv => ⟨hv.1, trivial⟩)
  · obtain ⟨⟨k1, k2⟩, k3, k4⟩ := zer s hs _ _ (sub_eq_zero.1 hw)
    have a1 : |(w - w₀).re| ≤ |m₇| + |m₄| + |w₀.re| := by
      rw [sub_re, abs_le]; constructor <;> linarith [neg_abs_le m₇, le_abs_self m₄,
          neg_abs_le w₀.re, le_abs_self w₀.re, abs_nonneg m₇, abs_nonneg m₄]
    have a2 : |(w - w₀).im| ≤ |M₂| + |M₃| + |w₀.im| := by
      rw [sub_im, abs_le]; constructor <;> linarith [neg_abs_le M₂, le_abs_self M₃,
          neg_abs_le w₀.im, le_abs_self w₀.im, abs_nonneg M₂, abs_nonneg M₃]
    linarith [norm_le_abs_re_add_abs_im (w - w₀)]
  · have h := sub_eq_zero.1 hw
    refine dis (sg w.im) (sg_mem _) (sg w.re) (sg_mem _) ?_
    rw [← (b2 1 i1 _).2, ← (c2 1 i1 _).2]; exact congrArg P h.symm
  · have h := sub_eq_zero.1 hw
    dsimp only at h
    rw [b3, c3] at h
    obtain ⟨h1, h2⟩ := cr _ _ h
    exact Complex.ext h1 h2
  · dsimp only; rw [b3, c3]; exact e w hw

end MLC.ArcSys
