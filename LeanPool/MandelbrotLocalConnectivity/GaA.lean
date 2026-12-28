/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbO

/-! # Logarithms along a curve crossing a ray I

Package T8 of `notes-review/AL-blueprint-B.md`.

`r` are the external rays of `K` (`StarRot.Ex`), `C ⊆ K` is a compact connected set, and the ray
`θ` lands at the point `a` of `C`.
* `cut`: a logarithm `L` of `z - a` outside `C`, continuous off the ray `θ`, that jumps by
  `2πi·d`, `d = 1` or `d = -1`, at EVERY point of the ray.
  (`d` is the winding number of an equipotential. A large round circle has the winding number `1`,
  and it is a multiple of `d`.)
* `gauge`: if `V` is a set off the ray such that `C ∪ V` is closed, connected and unbounded, there
  is an integer-valued function that is locally constant outside `C`, `V` and the ray,
  and is larger by `1` on the positive side of the ray. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Ga
open MLC.StarRot

/-- the positive side of the ray `θ` -/
def Sd (r : ℝ → ℝ → ℂ) (θ : ℝ) (z : ℂ) : Prop := ∃ x t, 0 < t ∧ x ∈ Ioo θ (θ + 1 / 2) ∧ z = r x t

lemma pi_ne : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero

/-- a continuous function with values in `2πiℤ` is locally constant -/
lemma int_loc {X : Type*} [TopologicalSpace X] {f : X → ℂ} {x : X} (hf : ContinuousAt f x)
    (h : ∀ᶠ y in 𝓝 x, ∃ n : ℤ, f y = n * (2 * π * I)) : ∀ᶠ y in 𝓝 x, f y = f x :=
  by
  obtain ⟨m, hm⟩ := h.self_of_nhds
  filter_upwards [h, hf.eventually (ball_mem_nhds _ Real.two_pi_pos)] with y ⟨n, hn⟩ hy
  replace hy : dist (f y) (f x) < 2 * π := hy
  rw [dist_eq_norm, hn, hm, ← sub_mul, norm_mul, norm_mul, norm_mul, norm_I, mul_one,
    norm_real, Complex.norm_two, Real.norm_of_nonneg Real.pi_pos.le] at hy
  have h1 : ‖((n : ℂ) - m)‖ < 1 := by nlinarith [Real.pi_pos]
  rw [← Int.cast_sub, norm_intCast] at h1
  have h2 : |n - m| < 1 := by exact_mod_cast h1
  rw [hn, hm, sub_eq_zero.1 (Int.abs_lt_one_iff.1 h2)]

lemma exp_diff {u v : ℂ} (h : exp u = exp v) : ∃ n : ℤ, u - v = n * (2 * π * I) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h; exact ⟨n, by rw [hn]; ring⟩

variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {θ : ℝ}

lemma noint {x x' : ℝ} (h : |x' - x| < 1) {n : ℤ} (e : x' = x + n) : n = 0 := by
  rw [e, add_sub_cancel_left] at h; exact Int.abs_lt_one_iff.1 (by exact_mod_cast h)

lemma sd_iff (X : Ex r K) {φ t : ℝ} (hφ : φ ∈ Ioo (θ - 1 / 2) (θ + 1 / 2)) (ht : 0 < t) :
    Sd r θ (r φ t) ↔ θ < φ :=
  by
  refine ⟨fun ⟨x, t', ht', hx, e⟩ => ?_, fun h => ⟨φ, t, ht, ⟨h, hφ.2⟩, rfl⟩⟩
  obtain ⟨-, n, hn⟩ := (X.inj _ _ _ _ ht ht').1 e
  by_contra! h
  have h1 := hx.1; have h2 := hx.2; have h3 := hφ.1
  rcases lt_trichotomy n 0 with h0 | rfl | h0
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    linarith
  · simp at hn; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
    linarith

/-- angle and potential near the ray `θ` -/
lemma coord (X : Ex r K) (θ : ℝ) :
    ∃ E : ℂ → ℝ × ℝ,
      (∀ φ ∈ Ioo (θ - 1 / 2) (θ + 1 / 2), ∀ t, 0 < t → E (r φ t) = (φ, t)) ∧
        ∀ t, 0 < t → ContinuousAt E (r θ t) :=
  by
  classical
  let S : Set (ℝ × ℝ) := Ioo (θ - 1 / 2) (θ + 1 / 2) ×ˢ Ioi 0
  have hS : InjOn (fun q : ℝ × ℝ => r q.1 q.2) S :=
    by
    rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨x', t'⟩ ⟨hx', ht'⟩ e
    obtain ⟨rfl, n, hn⟩ := (X.inj _ _ _ _ ht ht').1 e
    have :=
      noint (x := x) (x' := x')
        (abs_lt.2 ⟨by linarith [hx.2, hx'.1], by linarith [hx.1, hx'.2]⟩) hn
    rw [this] at hn
    simp only [Int.cast_zero, add_zero] at hn
    rw [hn]
  have hE : ∀ q ∈ S, Function.invFunOn (fun q : ℝ × ℝ => r q.1 q.2) S (r q.1 q.2) = q :=
    fun q hq => hS.leftInvOn_invFunOn hq
  refine
    ⟨Function.invFunOn (fun q : ℝ × ℝ => r q.1 q.2) S, fun φ hφ t ht => hE (φ, t) ⟨hφ, ht⟩,
      fun t ht => ?_⟩
  have h0 : (θ, t) ∈ S := ⟨⟨by linarith, by linarith⟩, ht⟩
  rw [ContinuousAt, hE (θ, t) h0]
  intro O hO
  obtain ⟨O', h1, h2, h3⟩ := _root_.mem_nhds_iff.1 hO
  have h4 :=
    X.opn (O' ∩ S) (fun q hq => ⟨mem_univ _, hq.2.2⟩)
      (h2.inter (isOpen_Ioo.prod isOpen_Ioi))
  have h5 : (fun q : ℝ × ℝ => r q.1 q.2) '' (O' ∩ S) ∈ 𝓝 (r θ t) :=
    h4.mem_nhds ⟨(θ, t), ⟨h3, h0⟩, rfl⟩
  rw [mem_map]
  filter_upwards [h5]
  rintro _ ⟨q, hq, rfl⟩
  exact h1 (by rw [hE q hq.2]; exact hq.1)

/-- a logarithm of `z - a` along a large circle -/
lemma circle_log {a : ℂ} {R : ℝ} (h : ‖a‖ < R) :
    ∃ M : ℝ → ℂ,
      Continuous M ∧
        (∀ s : ℝ, exp (M s) = R * exp (2 * π * I * s) - a) ∧ M 1 - M 0 = 2 * π * I :=
  by
  have hR : 0 < R := (norm_nonneg a).trans_lt h
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  let z : ℝ → ℂ := fun s => R * exp (2 * π * I * s)
  have hz : ∀ s, z s ≠ 0 := fun s => mul_ne_zero hR' (exp_ne_zero _)
  have hzn : ∀ s, ‖z s‖ = R := fun s => by
    simp only [z]
    rw [norm_mul, norm_real, Real.norm_of_nonneg hR.le,
      show (2 * π * I * s : ℂ) = ((2 * π * s : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, mul_one]
  have hs : ∀ s, 1 - a / z s ∈ slitPlane := fun s =>
    by
    refine Or.inl ?_
    have h1 : ‖a / z s‖ < 1 := by rw [norm_div, hzn, div_lt_one hR]; exact h
    have h2 := (abs_le.1 (abs_re_le_norm (a / z s))).2
    simp only [sub_re, one_re]; linarith
  have hc : Continuous z := by fun_prop
  refine
    ⟨fun s => Complex.log R + 2 * π * I * s + Complex.log (1 - a / z s), ?_, fun s => ?_,
      ?_⟩
  · refine
      (by fun_prop : Continuous fun s : ℝ => Complex.log R + 2 * π * I * s).add
        (continuous_iff_continuousAt.2 fun s => ?_)
    exact
      ContinuousAt.clog ((continuous_const.sub (continuous_const.div hc hz)).continuousAt)
        (hs s)
  · rw [exp_add, exp_add, exp_log hR', exp_log (slitPlane_ne_zero (hs s))]
    change z s * (1 - a / z s) = z s - a
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (hz s)]
  · have : z 1 = z 0 := by simp [z, exp_two_pi_mul_I]
    simp only [this]; push_cast; ring

/--
the jump of a logarithm at the ray is a unit: its multiple is the winding number `1` of a large
circle
-/
lemma jump_unit (X : Ex r K) {C : Set ℂ} (hC : IsCompact C) {a : ℂ} (ha : a ∈ C) {L : ℂ → ℂ}
    {d : ℤ} (p1 : ∀ z ∉ C, exp (L z) = z - a)
    (p2 : ∀ z ∉ C, z ∉ r θ '' Ioi 0 → ContinuousAt L z)
    (p3 :
      ∀ t,
        0 < t →
          ∃ Λ : ℂ → ℂ,
            ContinuousAt Λ (r θ t) ∧
              ∀ᶠ z in 𝓝 (r θ t),
                exp (Λ z) = z - a ∧
                  (Sd r θ z → L z = Λ z + d * (2 * π * I)) ∧ (¬Sd r θ z → L z = Λ z)) :
    d = 1 ∨ d = -1 :=
  by
  obtain ⟨R, hR⟩ := hC.isBounded.subset_ball (0 : ℂ)
  have haR : ‖a‖ < R := by simpa using hR ha
  obtain ⟨M, M1, M2, M3⟩ := circle_log haR
  obtain ⟨z, hz⟩ : ∃ z : ℝ → ℂ, z = fun s : ℝ => (R * exp (2 * π * I * s) : ℂ) := ⟨_, rfl⟩
  have zc : Continuous z := by rw [hz]; fun_prop
  replace M2 : ∀ s, exp (M s) = z s - a := fun s => by rw [M2, hz]
  have zC : ∀ s, z s ∉ C := fun s hs =>
    by
    have h1 := hR hs
    rw [mem_ball_zero_iff, hz] at h1; simp only at h1
    rw [norm_mul, norm_real, Real.norm_of_nonneg ((norm_nonneg a).trans haR.le),
      show (2 * π * I * s : ℂ) = ((2 * π * s : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, mul_one] at h1
    exact lt_irrefl _ h1
  have h01 : z 1 = z 0 := by rw [hz]; simp [exp_two_pi_mul_I]
  clear hz
  have key :
    ∀ s,
      ∀ᶠ s' in 𝓝 s, ∃ k : ℤ, (M s - L (z s)) - (M s' - L (z s')) = k * (d * (2 * π * I)) :=
    fun s => by
    by_cases h1 : z s ∈ r θ '' Ioi 0
    · obtain ⟨t, ht, e⟩ := h1
      obtain ⟨Λ, q1, q2⟩ := p3 t ht
      have h4 : L (z s) = Λ (z s) := by
        rw [← e]
        exact
          q2.self_of_nhds.2.2
            (by rw [sd_iff X ⟨by linarith, by linarith⟩ ht]; exact lt_irrefl _)
      rw [e] at q1 q2
      have q3 := zc.continuousAt.eventually q2
      have q4 : ContinuousAt (fun s' => Λ (z s')) s := ContinuousAt.comp q1 zc.continuousAt
      have h2 :=
        int_loc (f := fun s' => M s' - Λ (z s')) (x := s) (M1.continuousAt.sub q4)
          (by
            filter_upwards [q3] with s' h3
            exact exp_diff ((M2 s').trans h3.1.symm))
      filter_upwards [h2, q3] with s' h5 h6
      by_cases h7 : Sd r θ (z s')
      · refine ⟨1, ?_⟩; have h8 := h6.2.1 h7; push_cast; linear_combination -h5 - h4 + h8
      · refine ⟨0, ?_⟩; have h8 := h6.2.2 h7; push_cast; linear_combination -h5 - h4 + h8
    · have q4 : ContinuousAt (fun s' => L (z s')) s :=
        ContinuousAt.comp (p2 _ (zC s) h1) zc.continuousAt
      have h2 :=
        int_loc (f := fun s' => M s' - L (z s')) (x := s) (M1.continuousAt.sub q4)
          (Eventually.of_forall fun s' => exp_diff ((M2 s').trans (p1 _ (zC s')).symm))
      filter_upwards [h2] with s' h3
      exact ⟨0, by rw [h3]; simp⟩
  obtain ⟨k, hk⟩ :=
    isPreconnected_univ.induction₂
      (fun s s' => ∃ k : ℤ, (M s - L (z s)) - (M s' - L (z s')) = k * (d * (2 * π * I)))
      (fun s _ => by rw [nhdsWithin_univ]; exact key s)
      (fun _ _ _ _ _ _ ⟨k, hk⟩ ⟨k', hk'⟩ =>
        ⟨k + k', by push_cast; linear_combination hk + hk'⟩)
      (fun _ _ _ _ ⟨k, hk⟩ => ⟨-k, by push_cast; linear_combination -hk⟩) (mem_univ (1 : ℝ))
      (mem_univ (0 : ℝ))
  have h2 : ((k * d : ℤ) : ℂ) * (2 * π * I) = (1 : ℤ) * (2 * π * I) := by
    rw [h01] at hk
    push_cast
    linear_combination M3 - hk
  have h3 : k * d = 1 := by exact_mod_cast mul_right_cancel₀ pi_ne h2
  exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right k h3)

/-- **the logarithm that jumps at the ray**, for any base point `a` of `C`; `b` is the landing
point -/
theorem cut' (X : Ex r K) {C : Set ℂ} (hC : IsCompact C) (hc : IsPreconnected C) (hCK : C ⊆ K)
    {a b : ℂ} (ha : a ∈ C) (hb : b ∈ C) (h : Ld r θ b) :
    ∃ (L : ℂ → ℂ) (d : ℤ), (d = 1 ∨ d = -1) ∧ (∀ z ∉ C, exp (L z) = z - a) ∧
      (∀ z ∉ C, z ∉ r θ '' Ioi 0 → ContinuousAt L z) ∧
      ∀ t, 0 < t → ∃ Λ : ℂ → ℂ, ContinuousAt Λ (r θ t) ∧ ∀ᶠ z in 𝓝 (r θ t),
        exp (Λ z) = z - a ∧ (Sd r θ z → L z = Λ z + d * (2 * π * I)) ∧
          (¬ Sd r θ z → L z = Λ z) := by
  classical
  have o1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := mem_Ioi.2 one_pos
  have hrC : ∀ φ t, 0 < t → r φ t ∉ C := fun φ t ht h => X.esc φ t ht (hCK h)
  -- the logarithm in the coordinates angle, potential
  have cH : Convex ℝ ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := convex_univ.prod (convex_Ioi 0)
  obtain ⟨l, l1, l2⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp (U := (univ : Set ℝ) ×ˢ Ioi (0 : ℝ))
      (cH.isSimplyConnected ⟨((0 : ℝ), (1 : ℝ)), mem_univ _, one_pos (α := ℝ)⟩)
      (isOpen_univ.prod isOpen_Ioi) (g := fun q : ℝ × ℝ => r q.1 q.2 - a)
      (X.cont.sub continuousOn_const) (by
        rintro ⟨q, hq, e⟩
        exact hrC q.1 q.2 hq.2 (by rw [sub_eq_zero.1 e]; exact ha))
  have l2 : ∀ φ t, 0 < t → exp (l (φ, t)) = r φ t - a :=
    fun φ t ht => l2 (x := (φ, t)) ⟨mem_univ _, ht⟩
  -- its period
  obtain ⟨d, hd⟩ : ∃ d : ℤ, ∀ φ t, 0 < t → l (φ + 1, t) = l (φ, t) + d * (2 * π * I) := by
    have e : ∀ φ t, 0 < t → exp (l (φ + 1, t)) = exp (l (φ, t)) := fun φ t ht => by
      rw [l2 _ _ ht, l2 _ _ ht]
      have hshift := X.add φ 1 ht
      push_cast at hshift
      rw [hshift]
    obtain ⟨d, hd⟩ := exp_diff (e 0 1 one_pos)
    refine ⟨d, fun φ t ht => ?_⟩
    have h1 := ArmLoop.log_unique cH.isPreconnected (L₁ := fun q : ℝ × ℝ => l (q.1 + 1, q.2))
      (l1.comp (by fun_prop) fun q hq => ⟨mem_univ _, hq.2⟩) l1 (fun q hq => e q.1 q.2 hq.2)
      (x := (0, 1)) (y := (φ, t)) ⟨mem_univ _, o1⟩ ⟨mem_univ _, ht⟩
    simp only at h1; linear_combination h1 + hd
  -- the logarithm outside `C ∪ ray`
  have hF : IsClosed (C ∪ ry r b θ) := hC.isClosed.union (X.ry_closed h)
  have hFb : ¬ Bornology.IsBounded (C ∪ ry r b θ) := fun hb => by
    obtain ⟨T, hT⟩ := X.inf _ hb
    exact hT θ (max T 1) (le_max_left _ _) (by positivity)
      (Or.inr (Or.inr ⟨max T 1, mem_Ioi.2 (by positivity), rfl⟩))
  obtain ⟨L, L1, L2⟩ := Pb.log_off hF (hc.union b hb (Or.inl rfl) (X.ry_conn h)) hFb (Or.inl ha)
  have mF : ∀ z ∉ C, z ∉ r θ '' Ioi 0 → z ∈ (C ∪ ry r b θ)ᶜ := by
    rintro z h1 h2 (h3 | rfl | h3)
    exacts [h1 h3, h1 hb, h2 h3]
  have off : ∀ φ ∈ Ioo θ (θ + 1), ∀ t, 0 < t → r φ t ∉ r θ '' Ioi 0 := by
    rintro φ hφ t ht ⟨t', ht', e⟩
    obtain ⟨-, n, hn⟩ := (X.inj _ _ _ _ ht' ht).1 e
    have := noint (x := θ) (x' := φ) (abs_lt.2 ⟨by linarith [hφ.1], by linarith [hφ.2]⟩) hn
    rw [this] at hn
    exact hφ.1.ne' (by simpa only [Int.cast_zero, add_zero] using hn)
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ : ℂ, exp κ = 1 ∧
      ∀ φ ∈ Ioo θ (θ + 1), ∀ t, 0 < t → L (r φ t) = l (φ, t) + κ := by
    have m0 : θ + 1 / 2 ∈ Ioo θ (θ + 1) := ⟨by linarith, by linarith⟩
    have e : ∀ q ∈ Ioo θ (θ + 1) ×ˢ Ioi (0 : ℝ), exp (L (r q.1 q.2)) = exp (l q) :=
      fun q hq => by rw [L2 _ (mF _ (hrC _ _ hq.2) (off _ hq.1 _ hq.2)), l2 q.1 q.2 hq.2]
    refine ⟨L (r (θ + 1 / 2) 1) - l (θ + 1 / 2, 1), ?_, fun φ hφ t ht => ?_⟩
    · rw [exp_sub, e (θ + 1 / 2, 1) ⟨m0, o1⟩, div_self (exp_ne_zero _)]
    · have h1 := ArmLoop.log_unique (isPreconnected_Ioo.prod isPreconnected_Ioi)
        (L₁ := fun q : ℝ × ℝ => L (r q.1 q.2))
        (L1.comp (X.cont.mono fun q hq => ⟨mem_univ _, hq.2⟩) fun q hq =>
          mF _ (hrC _ _ hq.2) (off _ hq.1 _ hq.2))
        (l1.mono fun q hq => ⟨mem_univ _, hq.2⟩) e
        (x := (θ + 1 / 2, 1)) (y := (φ, t)) ⟨m0, o1⟩ ⟨hφ, ht⟩
      simp only at h1
      linear_combination h1
  obtain ⟨E, E1, E2⟩ := coord X θ
  let Λ : ℂ → ℂ := fun z => l (E z) + d * (2 * π * I) + κ
  let L' : ℂ → ℂ := fun z => if z ∈ r θ '' Ioi 0 then Λ z else L z
  have eΛ : ∀ φ ∈ Ioo (θ - 1 / 2) (θ + 1 / 2), ∀ t, 0 < t →
      Λ (r φ t) = l (φ, t) + d * (2 * π * I) + κ :=
    fun φ hφ t ht => by simp only [Λ, E1 φ hφ t ht]
  have xΛ : ∀ φ ∈ Ioo (θ - 1 / 2) (θ + 1 / 2), ∀ t, 0 < t →
      exp (Λ (r φ t)) = r φ t - a := fun φ hφ t ht => by
    rw [eΛ φ hφ t ht, exp_add, exp_add, hκ, mul_one, exp_int_mul_two_pi_mul_I, mul_one, l2 _ _ ht]
  have mθ : θ ∈ Ioo (θ - 1 / 2) (θ + 1 / 2) := ⟨by linarith, by linarith⟩
  have p1 : ∀ z ∉ C, exp (L' z) = z - a := fun z hz => by
    simp only [L']; split_ifs with h1
    · obtain ⟨t, ht, rfl⟩ := h1; exact xΛ θ mθ t ht
    · exact L2 z (mF z hz h1)
  have p2 : ∀ z ∉ C, z ∉ r θ '' Ioi 0 → ContinuousAt L' z := fun z hz h1 => by
    refine (L1.continuousAt (hF.isOpen_compl.mem_nhds (mF z hz h1))).congr ?_
    filter_upwards [hF.isOpen_compl.mem_nhds (mF z hz h1)] with w hw
    exact (ite_eq_right fun h2 => hw (Or.inr (Or.inr h2))).symm
  have p3 : ∀ t, 0 < t → ContinuousAt Λ (r θ t) ∧ ∀ᶠ z in 𝓝 (r θ t),
      exp (Λ z) = z - a ∧ (Sd r θ z → L' z = Λ z + (-d : ℤ) * (2 * π * I)) ∧
        (¬ Sd r θ z → L' z = Λ z) := fun t ht => by
    constructor
    · have h1 : ContinuousAt l (E (r θ t)) := by
        rw [E1 θ mθ t ht]
        exact l1.continuousAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, ht⟩)
      exact ((ContinuousAt.comp h1 (E2 t ht)).add continuousAt_const).add continuousAt_const
    · have hopen := X.opn (Ioo (θ - 1 / 2) (θ + 1 / 2) ×ˢ Ioi 0)
        (prod_mono_left (subset_univ _)) (isOpen_Ioo.prod isOpen_Ioi)
      filter_upwards [hopen.mem_nhds ⟨(θ, t), ⟨mθ, ht⟩, rfl⟩]
      rintro _ ⟨⟨φ, s⟩, ⟨hφ, hs⟩, rfl⟩
      replace hs : 0 < s := hs
      simp only
      rw [sd_iff X hφ hs]
      refine ⟨xΛ φ hφ s hs, fun h1 => ?_, fun h1 => ?_⟩
      · have m1 : φ ∈ Ioo θ (θ + 1) := ⟨h1, by linarith [hφ.2]⟩
        rw [eΛ φ hφ s hs]
        simp only [L']
        rw [ite_eq_right (off φ m1 s hs), hκ' φ m1 s hs]
        push_cast
        ring
      · rcases (not_lt.1 h1).eq_or_lt with rfl | h2
        · exact ite_eq_left ⟨s, hs, rfl⟩
        · have m1 : φ + 1 ∈ Ioo θ (θ + 1) := ⟨by linarith [hφ.1], by linarith⟩
          have e1 : r (φ + 1) s = r φ s := by have := X.add φ 1 hs; push_cast at this; exact this
          have h3 := off _ m1 s hs; have h4 := hκ' _ m1 s hs
          rw [e1] at h3 h4
          rw [eΛ φ hφ s hs]; simp only [L']; rw [ite_eq_right h3, h4, hd φ s hs]
  refine ⟨L', -d, ?_, p1, p2, fun t ht => ⟨Λ, p3 t ht⟩⟩
  exact jump_unit X hC (r := r) (θ := θ) (L := L') (d := -d) ha p1 p2
    fun t ht => ⟨Λ, p3 t ht⟩

/-- `cut'` with the landing point as base point -/
theorem cut (X : Ex r K) {C : Set ℂ} (hC : IsCompact C) (hc : IsPreconnected C)
    (hCK : C ⊆ K) {a : ℂ} (ha : a ∈ C) (h : Ld r θ a) :
    ∃ (L : ℂ → ℂ) (d : ℤ),
      (d = 1 ∨ d = -1) ∧
        (∀ z ∉ C, exp (L z) = z - a) ∧
          (∀ z ∉ C, z ∉ r θ '' Ioi 0 → ContinuousAt L z) ∧
            ∀ t,
              0 < t →
                ∃ Λ : ℂ → ℂ,
                  ContinuousAt Λ (r θ t) ∧
                    ∀ᶠ z in 𝓝 (r θ t),
                      exp (Λ z) = z - a ∧
                        (Sd r θ z → L z = Λ z + d * (2 * π * I)) ∧
                          (¬Sd r θ z → L z = Λ z) :=
  cut' X hC hc hCK ha ha h

/--
**the gauge**: an integer that changes only at the ray `θ`, and is larger by `1` on its positive
side. `V` is the obstacle (a vertical arc).
-/
theorem gauge (X : Ex r K) {C V : Set ℂ} (hC : IsCompact C) (hc : IsPreconnected C)
    (hCK : C ⊆ K) {a : ℂ} (ha : a ∈ C) (h : Ld r θ a) (hV : IsClosed (C ∪ V))
    (hVc : IsPreconnected (C ∪ V)) (hVb : ¬Bornology.IsBounded (C ∪ V))
    (hVr : ∀ t, 0 < t → r θ t ∉ V) :
    ∃ N : ℂ → ℤ,
      (∀ z ∉ C ∪ V, z ∉ r θ '' Ioi 0 → ∀ᶠ y in 𝓝 z, N y = N z) ∧
        ∀ t,
          0 < t →
            ∀ᶠ y in 𝓝 (r θ t),
              (Sd r θ y → N y = N (r θ t) + 1) ∧ (¬Sd r θ y → N y = N (r θ t)) :=
  by
  classical
  obtain ⟨L, d, hd, L1, L2, L3⟩ := cut X hC hc hCK ha h
  obtain ⟨L₀, a1, a2⟩ := Pb.log_off hV hVc hVb (Or.inl ha)
  have hN : ∀ z, ∃ n : ℤ, z ∉ C ∪ V → L z - L₀ z = n * (2 * π * I) := fun z =>
    by
    by_cases h1 : z ∈ C ∪ V
    · exact ⟨0, fun h => absurd h1 h⟩
    · obtain ⟨n, hn⟩ :=
        exp_diff (u := L z) (v := L₀ z) (by rw [L1 z fun h => h1 (Or.inl h), a2 z h1]);
      exact ⟨n, fun _ => hn⟩
  choose N hN using hN
  have cN : ∀ {m n : ℤ}, (m : ℂ) * (2 * π * I) = n * (2 * π * I) → m = n := fun h => by
    exact_mod_cast mul_right_cancel₀ pi_ne h
  have hd2 : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  refine ⟨fun z => d * N z, fun z hz h1 => ?_, fun t ht => ?_⟩
  · have h2 :=
      int_loc (f := fun y => L y - L₀ y) (x := z)
        ((L2 z (fun h => hz (Or.inl h)) h1).sub
          (a1.continuousAt (hV.isOpen_compl.mem_nhds hz)))
        (by filter_upwards [hV.isOpen_compl.mem_nhds hz] with y hy using ⟨N y, hN y hy⟩)
    filter_upwards [h2, hV.isOpen_compl.mem_nhds hz] with y h3 hy
    rw [hN y hy, hN z hz] at h3; rw [cN h3]
  · have hz : r θ t ∉ C ∪ V := fun h => h.elim (fun h => X.esc θ t ht (hCK h)) (hVr t ht)
    obtain ⟨Λ, q1, q2⟩ := L3 t ht
    have h2 :=
      int_loc (f := fun y => Λ y - L₀ y) (x := r θ t)
        (q1.sub (a1.continuousAt (hV.isOpen_compl.mem_nhds hz)))
        (by
          filter_upwards [hV.isOpen_compl.mem_nhds hz, q2] with y hy h3 using
            exp_diff (by rw [h3.1, a2 y hy]))
    have h4 : L (r θ t) = Λ (r θ t) :=
      q2.self_of_nhds.2.2
        (by rw [sd_iff X ⟨by linarith, by linarith⟩ ht]; exact lt_irrefl _)
    have h5 := hN _ hz
    filter_upwards [h2, hV.isOpen_compl.mem_nhds hz, q2] with y h3 hy h6
    have h7 := hN y hy
    refine ⟨fun h8 => ?_, fun h8 => ?_⟩
    · have h9 := h6.2.1 h8
      have : N y = N (r θ t) + d :=
        cN (by push_cast; linear_combination -h7 + h9 + h3 + h5 - h4)
      rw [this, mul_add, hd2]
    · have h9 := h6.2.2 h8
      rw [cN (m := N y) (n := N (r θ t)) (by linear_combination -h7 + h9 + h3 + h5 - h4)]

end MLC.Ga
