/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignModel

/-! # Arcs and rays, part A

Part of the proof in `MLC/ArcSys.lean` (see the table there): winding numbers, and homotopies from
lifts. No hypotheses from the literature.
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.ArcSys
open MLC.AlignM MLC.Cusp
open MLC.ArmLoop (wind wind_eq lift_eq mem_ball1)

/-! ## 1. Winding numbers -/

/-- the winding number does not change in a family of loops -/
lemma wind_inv {G : ℝ × ℝ → ℂ} (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, G (s, t) ≠ 0)
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, G (s, 0) = G (s, 1)) :
    wind (fun t => G (0, t)) 0 = wind (fun t => G (1, t)) 0 :=
  by
  refine
    Annul.FreeHtpy.wind_eq (Y := {0}ᶜ)
      ⟨fun z => G (z.re, z.im), hG.comp (by fun_prop) fun z hz => ⟨hz.1, hz.2⟩, fun z hz =>
        h0 _ hz.1 _ hz.2, fun t _ => by simp, fun t _ => by simp, fun s hs => ?_⟩
      (by simp)
  simpa using (h1 s hs).symm

/-- the unit circle -/
noncomputable def ec (t : ℝ) : ℂ := exp (2 * Real.pi * t * I)
lemma ec_cont : Continuous ec := by unfold ec; fun_prop
lemma ec_norm (t : ℝ) : ‖ec t‖ = 1 := by
  have : ec t = exp (((2 * Real.pi * t : ℝ) : ℂ) * I) := by unfold ec; push_cast; rfl
  rw [this, norm_exp_ofReal_mul_I]
lemma ec_ne (t : ℝ) : ec t ≠ 0 := exp_ne_zero _
lemma ec_01 : ec 0 = ec 1 := by unfold ec; simp [exp_two_pi_mul_I]

/--
A family of functions with zeros in a bounded set cannot begin with one that has one simple zero
and end with one that has none.
-/
theorem no_link_conj {F : ℝ × ℂ → ℂ} (hF : ContinuousOn F (Icc 0 1 ×ˢ univ))
    {w₀ : ℂ} {R : ℝ}
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, F (s, w) = 0 → ‖w - w₀‖ < R)
    (h1 : ∀ w, F (1, w) ≠ 0) (h0 : ∀ w, F (0, w) = 0 → w = w₀) {k : ℂ}
    {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hk : k ≠ 0) (hg : Continuous g)
    (e : ∀ w ∈ closedBall w₀ r, ‖F (0, w) - k * g w‖ ≤ ‖k‖ / 2 * ‖g w‖)
    (hs :
      ∀ w ≠ w₀,
        ∀ s ∈ Icc (0 : ℝ) 1,
          (1 - s : ℂ) * g w + s * (starRingEnd ℂ) (w - w₀) ≠ 0) :
    False := by
  set R' := max R r with hR'
  have p : 0 < R' := lt_max_of_lt_right hr
  have hne : ∀ {ρ : ℝ} (t : ℝ), 0 < ρ → w₀ + ρ * ec t ≠ w₀ := fun {ρ} t hρ h =>
    by
    have : (ρ : ℂ) * ec t = 0 := by simpa using h
    rcases mul_eq_zero.1 this with h | h
    · exact hρ.ne' (by exact_mod_cast h)
    · exact ec_ne t h
  have mem : ∀ t : ℝ, w₀ + r * ec t ∈ closedBall w₀ r := fun t => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, ec_norm,
      norm_real, Real.norm_of_nonneg hr.le];
    linarith
  have ec_c := ec_cont
  have a :
    wind (fun t => F (1, w₀ + ((0 : ℝ) * R' : ℝ) * ec t)) 0 =
      wind (fun t => F (1, w₀ + ((1 : ℝ) * R' : ℝ) * ec t)) 0 :=
    wind_inv (G := fun x => F (1, w₀ + ((x.1 * R' : ℝ) : ℂ) * ec x.2))
      (hF.comp (by fun_prop) fun x _ => ⟨i1, trivial⟩) (fun _ _ _ _ => h1 _)
      fun s _ => by simp only [ec_01]
  have b :
    wind (fun t => F (0, w₀ + (R' : ℝ) * ec t)) 0 =
      wind (fun t => F (1, w₀ + (R' : ℝ) * ec t)) 0 :=
    wind_inv (G := fun x => F (x.1, w₀ + (R' : ℂ) * ec x.2))
      (hF.comp (by fun_prop) fun x hx => ⟨hx.1, trivial⟩)
      (fun s hs t _ h => by
        have := hz s hs _ h
        rw [add_sub_cancel_left, norm_mul, ec_norm, norm_real,
          Real.norm_of_nonneg p.le, mul_one] at this
        exact absurd (le_max_left R r) (not_le.2 this))
      fun s _ => by simp only [ec_01]
  have c :
    wind (fun t => F (0, w₀ + (((1 - 0) * R' + 0 * r : ℝ) : ℂ) * ec t)) 0 =
      wind (fun t => F (0, w₀ + (((1 - 1) * R' + 1 * r : ℝ) : ℂ) * ec t)) 0 :=
    wind_inv (G := fun x =>
      F (0, w₀ + (((1 - x.1) * R' + x.1 * r : ℝ) : ℂ) * ec x.2))
      (hF.comp (by fun_prop) fun x _ => ⟨i0, trivial⟩)
      (fun s hs t _ h => by
        refine hne t ?_ (h0 _ h)
        rcases hs.1.eq_or_lt with h | h
        · rw [← h]; simpa using p
        · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) p.le, mul_pos h hr])
      fun s _ => by simp only [ec_01]
  have g0 : ∀ t, g (w₀ + r * ec t) ≠ 0 := fun t h =>
    hs _ (hne t hr) 0 i0 (by simp [h])
  have d :
    wind
        (fun t =>
          (1 - (0 : ℝ) : ℂ) * F (0, w₀ + r * ec t) +
            (0 : ℝ) * (k * g (w₀ + r * ec t)))
        0 =
      wind
        (fun t =>
          (1 - (1 : ℝ) : ℂ) * F (0, w₀ + r * ec t) +
            (1 : ℝ) * (k * g (w₀ + r * ec t)))
        0 :=
    by
    refine
      wind_inv (G := fun x =>
        (1 - (x.1 : ℝ) : ℂ) * F (0, w₀ + r * ec x.2) +
          (x.1 : ℝ) * (k * g (w₀ + r * ec x.2)))
        ?_ (fun s hs' t _ h => ?_) fun s _ => by simp only [ec_01]
    · have q :
        ContinuousOn (fun x : ℝ × ℝ => F (0, w₀ + r * ec x.2))
          (Icc 0 1 ×ˢ Icc 0 1) :=
        hF.comp (by fun_prop) fun x _ => ⟨i0, trivial⟩
      exact
        (ContinuousOn.mul (by fun_prop) q).add
          (Continuous.continuousOn (by fun_prop))
    · have h2 :
        k * g (w₀ + r * ec t) =
          -((1 - s : ℝ) * (F (0, w₀ + r * ec t) - k * g (w₀ + r * ec t))) :=
        by dsimp only at h; push_cast; linear_combination h
      have h3 := congrArg norm h2
      rw [norm_neg, norm_mul, norm_mul, norm_real,
        Real.norm_of_nonneg (by linarith [hs'.2])] at h3
      have h4 := e _ (mem t)
      have h5 : 0 < ‖k‖ * ‖g (w₀ + r * ec t)‖ :=
        mul_pos (norm_pos_iff.2 hk) (norm_pos_iff.2 (g0 t))
      have h6 :=
        mul_le_of_le_one_left
          (norm_nonneg (F (0, w₀ + r * ec t) - k * g (w₀ + r * ec t)))
          (by linarith [hs'.1] : 1 - s ≤ 1)
      nlinarith
  have d' :
    wind
        (fun t =>
          k *
            ((1 - (0 : ℝ) : ℂ) * g (w₀ + r * ec t) +
              (0 : ℝ) * (starRingEnd ℂ) (w₀ + r * ec t - w₀)))
        0 =
      wind
        (fun t =>
          k *
            ((1 - (1 : ℝ) : ℂ) * g (w₀ + r * ec t) +
              (1 : ℝ) * (starRingEnd ℂ) (w₀ + r * ec t - w₀)))
        0 :=
    wind_inv (G := fun x =>
      k *
        ((1 - (x.1 : ℝ) : ℂ) * g (w₀ + r * ec x.2) +
          (x.1 : ℝ) * (starRingEnd ℂ) (w₀ + r * ec x.2 - w₀)))
      (Continuous.continuousOn (by have := Complex.continuous_conj; fun_prop))
      (fun s hs' t _ => mul_ne_zero hk (hs _ (hne t hr) s hs')) fun s _ => by
      simp only [ec_01]
  have qr : k * r ≠ 0 := mul_ne_zero hk (by exact_mod_cast hr.ne')
  have f :=
    wind_eq (J := fun t =>
      k *
        ((1 - (1 : ℝ) : ℂ) * g (w₀ + r * ec t) +
          (1 : ℝ) * (starRingEnd ℂ) (w₀ + r * ec t - w₀)))
      (q := 0) (L := fun t : ℝ => log (k * r) - 2 * Real.pi * t * I)
      (by fun_prop) fun t _ =>
      by
      have : (starRingEnd ℂ) (ec t) = exp (-(2 * Real.pi * t * I)) := by
        unfold ec; rw [← exp_conj]; congr 1; simp [Complex.conj_ofNat]
      rw [sub_eq_add_neg, exp_add, exp_log qr]
      simp [this]; ring
  have w0 : wind (fun t => F (1, w₀ + ((0 : ℝ) * R' : ℝ) * ec t)) 0 = 0 := by
    simp only [zero_mul, ofReal_zero, add_zero]; exact wind_const' (h1 _)
  simp only [one_mul, zero_mul, sub_zero, add_zero, sub_self, zero_add,
    ofReal_zero, ofReal_one] at a b c d d' f w0
  rw [← d', ← d, ← c, b, ← a, w0] at f
  have : (2 * Real.pi * I : ℂ) = 0 := by linear_combination -f
  exact two_pi_I_ne_zero this

/-- the same for both orientations -/
theorem no_link {F : ℝ × ℂ → ℂ} (hF : ContinuousOn F (Icc 0 1 ×ˢ univ)) {w₀ : ℂ} {R : ℝ}
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, F (s, w) = 0 → ‖w - w₀‖ < R) (h1 : ∀ w, F (1, w) ≠ 0)
    (h0 : ∀ w, F (0, w) = 0 → w = w₀) {k : ℂ} {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hk : k ≠ 0)
    (hg : Continuous g) (e : ∀ w ∈ closedBall w₀ r, ‖F (0, w) - k * g w‖ ≤ ‖k‖ / 2 * ‖g w‖)
    (hs :
      (∀ w ≠ w₀,
          ∀ s ∈ Icc (0 : ℝ) 1, (1 - s : ℂ) * g w + s * (starRingEnd ℂ) (w - w₀) ≠ 0) ∨
        ∀ w ≠ w₀, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s : ℂ) * g w + s * (w - w₀) ≠ 0) :
    False := by
  rcases hs with hs | hs
  · exact no_link_conj hF hz h1 h0 hr hk hg e hs
  let ν : ℂ → ℂ := fun w => w₀ + (starRingEnd ℂ) (w - w₀)
  have νc : Continuous ν := by have := Complex.continuous_conj; fun_prop
  have νs : ∀ w, ν w - w₀ = (starRingEnd ℂ) (w - w₀) := fun w => by simp only [ν]; ring
  have νn : ∀ w, ‖ν w - w₀‖ = ‖w - w₀‖ := fun w => by rw [νs, Complex.norm_conj]
  have ν0 : ∀ w, ν w = w₀ → w = w₀ := fun w h => by
    have := νn w; rw [h, sub_self, norm_zero] at this; exact sub_eq_zero.1 (norm_eq_zero.1
        this.symm)
  refine
    no_link_conj (F := fun x => F (x.1, ν x.2)) (g := fun w => g (ν w))
      (hF.comp (by fun_prop) fun x hx => ⟨hx.1, trivial⟩)
      (fun s hs w h => νn w ▸ hz s hs _ h) (fun w => h1 _) (fun w h => ν0 w (h0 _ h)) hr hk
      (by fun_prop)
      (fun w hw => e _ (by rw [mem_closedBall, dist_eq_norm, νn, ← dist_eq_norm]; exact hw))
      fun w hw s hs' => ?_
  rw [← νs]; exact hs _ (fun h => hw (ν0 w h)) s hs'

/-! ## 2. Filling a square in the disk -/

/-- a square with given sides in the disk -/
lemma fill {a b : ℝ} (hab : a < b) {p₀ p₁ e₀ e₁ : ℝ → ℂ} (h₀ : ContinuousOn p₀ (Icc a b))
    (h₁ : ContinuousOn p₁ (Icc a b)) (k₀ : ContinuousOn e₀ (Icc 0 1))
    (k₁ : ContinuousOn e₁ (Icc 0 1)) (m₀ : MapsTo p₀ (Icc a b) (ball 0 1))
    (m₁ : MapsTo p₁ (Icc a b) (ball 0 1)) (n₀ : MapsTo e₀ (Icc 0 1) (ball 0 1))
    (n₁ : MapsTo e₁ (Icc 0 1) (ball 0 1)) (c1 : p₀ a = e₀ 0) (c2 : p₀ b = e₁ 0)
    (c3 : p₁ a = e₀ 1) (c4 : p₁ b = e₁ 1) :
    ∃ K : ℝ × ℝ → ℂ,
      ContinuousOn K (Icc 0 1 ×ˢ Icc a b) ∧
        (∀ q, K q ∈ ball (0 : ℂ) 1) ∧
          (∀ t ∈ Icc a b, K (0, t) = p₀ t) ∧
            (∀ t ∈ Icc a b, K (1, t) = p₁ t) ∧
              (∀ s ∈ Icc (0 : ℝ) 1, K (s, a) = e₀ s) ∧
                ∀ s ∈ Icc (0 : ℝ) 1, K (s, b) = e₁ s :=
  by
  let f : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall
  have fs : f.source = univ := rfl
  have ft : f.target = ball 0 1 := rfl
  have fc : Continuous f := by rw [← continuousOn_univ, ← fs]; exact f.continuousOn
  have gc : ContinuousOn f.symm (ball 0 1) := ft ▸ f.continuousOn_symm
  have fg : ∀ z ∈ ball (0 : ℂ) 1, f (f.symm z) = z := fun z hz => f.right_inv (ft ▸ hz)
  let g := f.symm
  let τ : ℝ → ℝ := fun t => (t - a) / (b - a)
  have τa : τ a = 0 := by simp [τ]
  have τb : τ b = 1 := div_self (by linarith)
  let K : ℝ × ℝ → ℂ := fun q =>
    (1 - q.1 : ℂ) * g (p₀ q.2) + q.1 * g (p₁ q.2) + (1 - τ q.2 : ℂ) * g (e₀ q.1) +
        τ q.2 * g (e₁ q.1) -
      ((1 - q.1 : ℂ) * (1 - τ q.2) * g (e₀ 0) + (1 - q.1 : ℂ) * τ q.2 * g (e₁ 0) +
          q.1 * (1 - τ q.2) * g (e₀ 1) +
        q.1 * τ q.2 * g (e₁ 1))
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  refine
    ⟨fun q => f (K q), fc.comp_continuousOn ?_, fun q =>
      ft ▸ f.map_source (fs ▸ mem_univ _), fun t ht => ?_, fun t ht => ?_, fun s hs => ?_,
      fun s hs => ?_⟩
  · have q0 : ContinuousOn (fun q : ℝ × ℝ => g (p₀ q.2)) (Icc 0 1 ×ˢ Icc a b) :=
      gc.comp (h₀.comp (by fun_prop) fun q hq => hq.2) fun q hq => m₀ hq.2
    have q1 : ContinuousOn (fun q : ℝ × ℝ => g (p₁ q.2)) (Icc 0 1 ×ˢ Icc a b) :=
      gc.comp (h₁.comp (by fun_prop) fun q hq => hq.2) fun q hq => m₁ hq.2
    have q2 : ContinuousOn (fun q : ℝ × ℝ => g (e₀ q.1)) (Icc 0 1 ×ˢ Icc a b) :=
      gc.comp (k₀.comp (by fun_prop) fun q hq => hq.1) fun q hq => n₀ hq.1
    have q3 : ContinuousOn (fun q : ℝ × ℝ => g (e₁ q.1)) (Icc 0 1 ×ˢ Icc a b) :=
      gc.comp (k₁.comp (by fun_prop) fun q hq => hq.1) fun q hq => n₁ hq.1
    have s1 : ContinuousOn (fun q : ℝ × ℝ => (q.1 : ℂ)) (Icc 0 1 ×ˢ Icc a b) := by fun_prop
    have s2 : ContinuousOn (fun q : ℝ × ℝ => (τ q.2 : ℂ)) (Icc 0 1 ×ˢ Icc a b) :=
      Continuous.continuousOn (by simp only [τ]; fun_prop)
    have o : ContinuousOn (fun _ : ℝ × ℝ => (1 : ℂ)) (Icc 0 1 ×ˢ Icc a b) :=
      continuousOn_const
    exact
      ((((((o.sub s1).mul q0).add (s1.mul q1)).add ((o.sub s2).mul q2)).add
            (s2.mul q3))).sub
        (((((((o.sub s1).mul (o.sub s2)).mul continuousOn_const).add
                  (((o.sub s1).mul s2).mul continuousOn_const))).add
              ((s1.mul (o.sub s2)).mul continuousOn_const)).add
          ((s1.mul s2).mul continuousOn_const))
  · have : K (0, t) = g (p₀ t) := by simp only [K]; push_cast; ring
    change f (K _) = _; rw [this]; exact fg _ (m₀ ht)
  · have : K (1, t) = g (p₁ t) := by simp only [K]; push_cast; ring
    change f (K _) = _; rw [this]; exact fg _ (m₁ ht)
  · have : K (s, a) = g (e₀ s) := by simp only [K, τa, c1, c3]; push_cast; ring
    change f (K _) = _; rw [this]; exact fg _ (n₀ hs)
  · have : K (s, b) = g (e₁ s) := by simp only [K, τb, c2, c4]; push_cast; ring
    change f (K _) = _; rw [this]; exact fg _ (n₁ hs)

/-! ## 3. Paths whose lifts have the same ends are homotopic -/

section Ends
variable {D : Set ℂ} {C : Type*} [TopologicalSpace C] {N : Set ℂ} {e : C × ℝ → ℂ}
  {θ : ℂ → C} {r : ℂ → ℝ} (X : Collar D N e θ r) {P : ℂ → ℂ}

lemma slide2_congr {S : Type*} {C : Type*} {e : C × ℝ → S} {θ : S → C} {r : S → ℝ}
    {γ γ' : ℝ → S} {t₀ t₁ : ℝ} (h0 : t₀ < 1 / 2) (h1 : t₁ < 1 / 2)
    (h : ∀ t ∈ Icc t₀ (1 - t₁), γ t = γ' t) (t : ℝ) :
    slide2 e θ r γ t₀ t₁ (1, t) = slide2 e θ r γ' t₀ t₁ (1, t) :=
  by
  have a : γ t₀ = γ' t₀ := h _ ⟨le_rfl, by linarith⟩
  have b : γ (1 - t₁) = γ' (1 - t₁) := h _ ⟨by linarith, le_rfl⟩
  unfold slide2 slide AlignM.flip
  dsimp only
  split_ifs with g1 g2 g2
  · simp [max_eq_right g2, a]
  · exact h t ⟨(not_le.1 g2).le, by linarith⟩
  · simp [max_eq_right g2, b]
  · rw [sub_sub_cancel]; exact h t ⟨by linarith, by linarith⟩

include X in
/--
**Two paths in the complement of `D` whose lifts to the disk end in the same components over the
collar are homotopic.**
-/
theorem same_ends (hP : ContinuousOn P (ball 0 1)) (hPm : ∀ z ∈ ball (0 : ℂ) 1, P z ∉ D)
    {b b' β β' : ℝ → ℂ} (hb : OPath D b) (hb' : OPath D b') {t₀ t₁ : ℝ}
    (n : Near D N b t₀ t₁) (n' : Near D N b' t₀ t₁) (hβ : ContinuousOn β (Icc t₀ (1 - t₁)))
    (hβ' : ContinuousOn β' (Icc t₀ (1 - t₁))) (mβ : MapsTo β (Icc t₀ (1 - t₁)) (ball 0 1))
    (mβ' : MapsTo β' (Icc t₀ (1 - t₁)) (ball 0 1))
    (l : ∀ t ∈ Icc t₀ (1 - t₁), P (β t) = b t) (l' : ∀ t ∈ Icc t₀ (1 - t₁), P (β' t) = b' t)
    (j₀ : JoinedIn (ball 0 1 ∩ P ⁻¹' (N \ D)) (β t₀) (β' t₀))
    (j₁ : JoinedIn (ball 0 1 ∩ P ⁻¹' (N \ D)) (β (1 - t₁)) (β' (1 - t₁))) : OHom D b b' :=
  by
  have h0 := n.h0; have h0' := n.h0'; have h1 := n.h1; have h1' := n.h1'
  have hab : t₀ < 1 - t₁ := by linarith
  obtain ⟨g₀, g0⟩ := j₀
  obtain ⟨g₁, g1⟩ := j₁
  have ex0 : ∀ s, g₀.extend s ∈ ball (0 : ℂ) 1 ∩ P ⁻¹' (N \ D) := fun s => g0 _
  have ex1 : ∀ s, g₁.extend s ∈ ball (0 : ℂ) 1 ∩ P ⁻¹' (N \ D) := fun s => g1 _
  obtain ⟨K, K1, K2, K3, K4, K5, K6⟩ :=
    fill hab hβ hβ' g₀.continuous_extend.continuousOn g₁.continuous_extend.continuousOn mβ
      mβ' (fun s _ => (ex0 s).1) (fun s _ => (ex1 s).1) (by simp) (by simp) (by simp)
      (by simp)
  let κ : ℝ → ℝ := fun t => max t₀ (min t (1 - t₁))
  have κm : ∀ t, κ t ∈ Icc t₀ (1 - t₁) := fun t =>
    ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩
  have κe : ∀ t ∈ Icc t₀ (1 - t₁), κ t = t := fun t ht => by
    simp only [κ]
    rw [min_eq_left ht.2, max_eq_right ht.1]
  have a0 := κe t₀ ⟨le_rfl, hab.le⟩
  have a1 := κe (1 - t₁) ⟨hab.le, le_rfl⟩
  let H : ℝ × ℝ → ℂ := fun q => P (K (q.1, κ q.2))
  have Hc : ContinuousOn H (Icc 0 1 ×ˢ univ) :=
    hP.comp (K1.comp (by fun_prop) fun q hq => ⟨hq.1, κm _⟩) fun q _ => K2 _
  have Hd : ∀ q, H q ∉ D := fun q => hPm _ (K2 _)
  have H0 : ∀ s ∈ Icc (0 : ℝ) 1, H (s, t₀) ∈ N \ D := fun s hs => by
    simp only [H]
    rw [a0, K5 s hs]; exact (ex0 s).2
  have H1 : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 1 - t₁) ∈ N \ D := fun s hs => by
    simp only [H]
    rw [a1, K6 s hs]; exact (ex1 s).2
  have H1' : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 1 - (1 - (1 - t₁))) ∈ N \ D := fun s hs => by
    rw [sub_sub_cancel]; exact H1 s hs
  have A :=
    X.slide_family (t₀ := t₀) (H := H) (Hc.mono (prod_mono_right (subset_univ _))) h0
      (by linarith) H0
  have B :=
    X.slide_family (t₀ := t₁) (H := fun q => H (q.1, 1 - q.2))
      (Hc.comp (by fun_prop) fun q hq => ⟨hq.1, trivial⟩) h1 (by linarith) H1
  have half :
    ∀ s,
      slide e θ r (fun t => H (s, t)) t₀ (1, 1 / 2) =
        slide e θ r (fun t => H (s, 1 - t)) t₁ (1, 1 / 2) :=
    fun s => by rw [slide_far _ h0', slide_far _ h1']; norm_num
  have av :
    ∀ (γ : ℝ → ℂ) (t₀ : ℝ),
      0 < t₀ → (∀ t, γ t ∉ D) → γ t₀ ∈ N \ D → ∀ t, 0 < t → slide e θ r γ t₀ (1, t) ∉ D :=
    fun γ t₀ h0 h1 h2 t ht => by
    unfold slide; dsimp only; split_ifs with h
    · have := div_mem (X.r_pos _ h2) ht h
      exact (X.e_pos _ _ (by simpa using this)).2
    · exact h1 t
  have z0 : ∀ (γ : ℝ → ℂ) (t₀ : ℝ), 0 < t₀ → slide e θ r γ t₀ (1, 0) ∈ D := fun γ t₀ h0 =>
    by unfold slide; rw [ite_eq_left h0.le]; simpa using X.e_zero _
  have L : LHtp D fun q : ℝ × ℝ => slide2 e θ r (fun t => H (q.1, t)) t₀ t₁ (1, q.2) :=
    by
    refine
      ⟨glue_half (f := fun q : ℝ × ℝ => slide e θ r (fun t => H (q.1, t)) t₀ (1, q.2)) (g :=
          fun q : ℝ × ℝ => slide e θ r (fun t => H (q.1, 1 - t)) t₁ (1, q.2)) A B fun s _ =>
          half s,
        fun s hs t ht => ?_, fun s hs => ?_, fun s hs => ?_⟩
    · unfold slide2; dsimp only; split_ifs
      · exact av _ _ h0 (fun t => Hd _) (H0 s hs) t ht.1
      · exact av (AlignM.flip fun t => H (s, t)) _ h1 (fun t => Hd _) (H1 s hs) _ (io ht).1
    · unfold slide2; rw [ite_eq_left (by norm_num)]; exact z0 _ _ h0
    · unfold slide2; rw [ite_eq_right (by norm_num)];
      simpa using z0 (AlignM.flip fun t => H (s, t)) _ h1
  have key :
    ∀ {b : ℝ → ℂ},
      OPath D b → Near D N b t₀ t₁ → OHom D b fun t => slide2 e θ r b t₀ t₁ (1, t) :=
    fun {b} hb n =>
    ⟨_, X.slide2_ohtp hb n, fun t ht =>
      slide2_zero (fun t ht => X.right _ (sub_int (n.left t ht)))
        (fun t ht => X.right _ (sub_int (n.right t ht))) ht,
      fun _ _ => rfl⟩
  refine
    (key hb n).trans
      (OHom.trans ⟨_, L.toOHtp, fun t _ => ?_, fun t _ => ?_⟩ (key hb' n').symm)
  · exact
      slide2_congr h0' h1' (fun t ht => by simp only [H]; rw [κe t ht, K3 t ht, l t ht]) t
  · exact
      slide2_congr h0' h1' (fun t ht => by simp only [H]; rw [κe t ht, K4 t ht, l' t ht]) t

end Ends
end MLC.ArcSys
