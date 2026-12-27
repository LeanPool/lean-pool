/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbS

/-! # Tools for the pull-back argument (`Tun.PullBack`), VII: the index and doubling

Proof: `notes-review/PullBack-proof.md`, 4.1 (g). **`orient`**: in the coordinate `s` with `Φ (2
s) = f_c^n (Φ s)` the closed sector `SBar` has the translates of ONE region, numbered by `k`, over
it; and for `Φ s ∈ SBar'`
* `k (2 s) = 2 k s`, if `Φ s` is on a ray with angle in `[t, t + ℓ/2^n]` (the half of the ray `t`:
  the digit `0`);
* `k (2 s) = 2 k s + 1`, if `Φ s` is on a ray with angle in `[t' - ℓ/2^n, t']` (the half of the
  ray `t'`: the digit `1`). -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Pb
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.MilS
open MLC.StarRot hiding St
open MLC.Str (St)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)

namespace Ctx
variable {n : ℕ} {t t' ε : ℝ} {c y y' : ℂ} {K N : Set ℂ} {Φ b : ℂ → ℂ}
  (X : Ctx c n y t t' y' K Φ b ε N)
include X

/-- `SBar'`, its rays, its interior -/
lemma clos' {z : ℂ} (h : z ∈ closure (Sec' (Rb c) n y y' t t')) :
    z ∈ Sec' (Rb c) n y y' t t' ∨
      z ∈
        ry (Rb c) y t ∪ ry (Rb c) y t' ∪
          (ry (Rb c) y' (t + (t' - t) / 2 ^ n) ∪ ry (Rb c) y' (t' - (t' - t) / 2 ^ n)) :=
  by
  by_contra! h1
  have h2 :=
    mem_connectedComponentIn (F :=
      (ry (Rb c) y t ∪ ry (Rb c) y t' ∪
          (ry (Rb c) y' (t + (t' - t) / 2 ^ n) ∪ ry (Rb c) y' (t' - (t' - t) / 2 ^ n)))ᶜ)
      h1.2
  obtain ⟨v, hv, hv'⟩ :=
    mem_closure_iff.1 h _ (X.A.four_closed.isOpen_compl.connectedComponentIn (x := z)) h2
  exact
    h1.1
      (comp_sub X.A.mid_mem isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) hv hv' h2)

lemma sec'_open : IsOpen (Sec' (Rb c) n y y' t t') :=
  X.A.four_closed.isOpen_compl.connectedComponentIn

/-- the rays with angles in the two short intervals are in `SBar'` -/
lemma left_clos {θ u : ℝ} (hθ : θ ∈ Icc t (t + (t' - t) / 2 ^ n)) (hu : 0 < u) :
    Rb c θ u ∈ closure (Sec' (Rb c) n y y' t t') :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num X.A
  have h1 : Continuous fun θ => Rb c θ u := (X.arc_facts (a := 0) (b' := 0) hu).2.2
  have h2 :
    MapsTo (fun θ => Rb c θ u) (Ioo t (t + (t' - t) / 2 ^ n)) (Sec' (Rb c) n y y' t t') :=
    fun x hx => X.A.mem_sec' hx hu
  exact map_mem_closure (x := θ) h1 (by rw [closure_Ioo (by linarith)]; exact hθ) h2

/-- the interval next to `t'`; the points at small potentials are over the sector near `y`, so in
`S'` -/
lemma right_sec' {θ u : ℝ} (hθ : θ ∈ Ioo (t' - (t' - t) / 2 ^ n) t') (hu : 0 < u)
    : Rb c θ u ∈ Sec' (Rb c) n y y' t t' := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num X.A
  have p0 : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨m', hm'⟩ := X.A.C.per'
  have hbox : ∀ x ∈ Ioo (t' - (t' - t) / 2 ^ n) t', ∀ v, 0 < v → Rb c x v ∉ ry (Rb c)
      y t ∪ ry (Rb c) y t' ∪ (ry (Rb c) y' (t + (t' - t) / 2 ^ n) ∪ ry (Rb c) y' (t' - (t' - t)
      / 2 ^ n)) := fun x hx v hv h => by
    have h1 := X.A.four_map h
    rw [X.A.X.step_iter _ _ _ hv] at h1
    have h2 : 2 ^ n * x + ((-m' : ℤ) : ℝ) ∈ Ioo t t' := by
      have h3 := mul_lt_mul_of_pos_left hx.1 p0; have h4 := mul_lt_mul_of_pos_left hx.2 p0
      rw [mul_sub, hm', mul_div_cancel₀ _ p0.ne'] at h3
      constructor <;> push_cast <;> linarith
    have h3 := X.A.X.mem_sec X.A.C.mem n2 (by linarith) h2 (mul_pos p0 hv)
    rw [X.A.X.add _ _ (mul_pos p0 hv)] at h3
    exact Dat.not_pair h3 h1
  -- a point near `t'`
  obtain ⟨V, hV, hVo, hVy⟩ := _root_.eventually_nhds_iff.1 X.loc
  obtain ⟨v, hv, hv'⟩ := ((X.A.C.land'.eventually (hVo.mem_nhds hVy)).and
      self_mem_nhdsWithin).exists
  have hc := (X.arc_facts (a := 0) (b' := 0) hv').2.2
  have h1 : ∀ᶠ x in 𝓝[<] t', Rb c x v ∈ V := (hc.continuousAt.eventually (hVo.mem_nhds
      hv)).filter_mono nhdsWithin_le_nhds
  obtain ⟨x, hx, hx'⟩ := (h1.and (Ioo_mem_nhdsLT (show t' - (t' - t) / 2 ^ n < t' by
      linarith))).exists
  have h2 : Rb c x v ∈ Sec' (Rb c) n y y' t t' := by
    refine hV _ hx ?_
    rw [X.A.X.step_iter _ _ _ hv', ← X.A.X.add _ (-m') (mul_pos p0 hv')]
    have h3 := mul_lt_mul_of_pos_left hx'.1 p0; have h4 := mul_lt_mul_of_pos_left hx'.2 p0
    rw [mul_sub, hm', mul_div_cancel₀ _ p0.ne'] at h3
    exact X.A.X.mem_sec X.A.C.mem n2 (by linarith) (by constructor <;> push_cast <;> linarith)
        (mul_pos p0 hv')
  exact comp_sub X.A.mid_mem (X.A.X.box_conn (t' - (t' - t) / 2 ^ n) t')
      (by rintro _ ⟨q, hq, rfl⟩; exact hbox q.1 hq.1 q.2 hq.2) ⟨(x, v), ⟨hx', hv'⟩, rfl⟩
      h2 ⟨(θ, u), ⟨hθ, hu⟩, rfl⟩

lemma right_clos {θ u : ℝ} (hθ : θ ∈ Icc (t' - (t' - t) / 2 ^ n) t') (hu : 0 < u) :
    Rb c θ u ∈ closure (Sec' (Rb c) n y y' t t') :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num X.A
  have h1 : Continuous fun θ => Rb c θ u := (X.arc_facts (a := 0) (b' := 0) hu).2.2
  have h2 :
    MapsTo (fun θ => Rb c θ u) (Ioo (t' - (t' - t) / 2 ^ n) t') (Sec' (Rb c) n y y' t t') :=
    fun x hx => X.right_sec' hx hu
  exact map_mem_closure (x := θ) h1 (by rw [closure_Ioo (by linarith)]; exact hθ) h2

lemma clos_two {z : ℂ} (h : z ∈ closure (Sec' (Rb c) n y y' t t')) :
    z ∈ closure (Sec (Rb c) y t t') ∧ (f c)^[n] z ∈ closure (Sec (Rb c) y t t') :=
  ⟨closure_mono X.A.sec'_sub h, map_mem_closure (f_cont c n) h X.maps⟩

/-! ## 1. Doubling on the four rays -/

/-- the change of the index under doubling -/
def pp (κ : ℂ → ℂ) (s : ℂ) : ℂ := κ (2 * s) - 2 * κ s

/-- **Doubling on the four rays.** -/
theorem pp_four {Ω L : ℂ → ℂ} {C δ : ℝ} (k : Kap c y t t' Φ ε Ω L C δ) : ∃ u₁ > 0,
    ∀ s ∈ St (ε / 2), ∀ u, 0 < u → u < u₁ →
    (Φ s = Rb c t u ∨ Φ s = Rb c (t + (t' - t) / 2 ^ n) u → pp (kp Ω L Φ) s = 0) ∧ (Φ s =
        Rb c t' u ∨ Φ s = Rb c (t' - (t' - t) / 2 ^ n) u → pp (kp Ω L Φ) s = 2 * π * I) := by
  obtain ⟨σ, u₀, C₀, S⟩ := X.exists_lft X.A.C.per X.A.C.land
  obtain ⟨σ', u₀', C₀', S'⟩ := X.exists_lft X.A.C.per' X.A.C.land'
  obtain ⟨v1, v2⟩ := X.rays_val k S S'
  obtain ⟨n1, n2, n3, n4, n5⟩ := num X.A
  have hu₀ := S.u0; have hu₀' := S'.u0
  have hε := X.Z.pos
  have hp := Real.pi_gt_three
  have p : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have p0 : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨m₁, hm₁⟩ := X.A.C.per; obtain ⟨m₂, hm₂⟩ := X.A.C.per'
  have hd0 : 0 < ‖y' - y‖ := norm_pos_iff.2 (sub_ne_zero.2 X.A.ne)
  set r := ‖y' - y‖ / 2 with hr
  have hr0 : 0 < r := by positivity
  set B := max (max C₀ C₀') 1 with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨d, hd, e1⟩ := X.Z.cone B _ (ball_mem_nhds y hr0)
  set d' := min (min δ d) (1 / (C + B)) with hd'
  have hC := k.C0; have hδ := k.δ0
  have hd'0 : 0 < d' := by positivity
  obtain ⟨w₁, hw₁, g1⟩ := S.small d' hd'0
  obtain ⟨w₂, hw₂, g2⟩ := S'.small d' hd'0
  -- the rays at `y'` are not near `y`
  have hfar : ∀ {θ : ℝ}, Ld (Rb c) θ y' → ∃ w > 0, ∀ u, 0 < u → u < w → Rb c θ u ∉ ball y r :=
      fun {θ} hl => by
    obtain ⟨w, hw, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hl (ball_mem_nhds y' hr0))
    refine ⟨w, hw, fun u hu hu' h => ?_⟩
    have h2 := h1 ⟨hu, hu'⟩
    rw [mem_preimage, mem_ball_iff_norm] at h2
    rw [mem_ball_iff_norm] at h
    have h3 := norm_sub_le_norm_sub_add_norm_sub y' (Rb c θ u) y
    rw [norm_sub_rev y' (Rb c θ u)] at h3
    linarith
  obtain ⟨w₃, hw₃, g3⟩ := hfar X.A.l₃
  obtain ⟨w₄, hw₄, g4⟩ := hfar X.A.l₄
  refine ⟨min (min (min u₀ u₀') (min w₁ w₂)) (min w₃ w₄) / 2 ^ n, by positivity, fun s hs u hu hu'
      => ?_⟩
  rw [lt_div_iff₀ p0, mul_comm] at hu'
  simp only [lt_min_iff] at hu'
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hu'
  have hle : u ≤ 2 ^ n * u := by nlinarith
  have hu2 : 0 < 2 ^ n * u := mul_pos p0 hu
  have hsε : s ∈ St ε := St_mono (by linarith) hs
  have hg := X.Z.dyn s hs
  -- the general step at `y'`
  have key : ∀ {τ : ℝ → ℂ} {v₀ θ θ' a : ℝ} {j₀ : ℤ}, Lft c n Φ ε θ τ v₀ a → a ≤ B → 2 ^ n * u < v₀
      → (τ (2 ^ n * u)).re < d' → Rb c θ' u ∉ ball y r → 2 ^ n * θ' = θ + j₀ → Φ s = Rb c θ' u →
      ∃ j : ℤ, 2 * s = τ (2 ^ n * u) + 2 * π * I * ((2 * j + 1 : ℤ) : ℂ) ∧ kp Ω L Φ s =
          2 * π * I * j := by
    intro τ v₀ θ θ' a j₀ T ha q1 q2 q3 q4 q5
    have q6 : Φ (2 * s) = Rb c θ (2 ^ n * u) := by rw [← hg, q5, X.A.X.step_iter _ _ _ hu, q4,
        X.A.X.add _ _ hu2]
    obtain ⟨i, hi, hi'⟩ := X.over_lft T (two_St hs) ⟨hu2, q1⟩ q6
    have hre : 2 * s.re = (τ (2 ^ n * u)).re := by have := congrArg Complex.re hi; simpa using this
    have him : 2 * s.im = (τ (2 ^ n * u)).im + 2 * π * i := by have := congrArg Complex.im hi; simpa
      using this
    have hs0 := hs.1
    have hre2 : (2 * s).re = 2 * s.re := by simp
    rw [hre2] at hi'
    have hi2 : |(τ (2 ^ n * u)).im| ≤ B * (2 * s.re) := hi'.trans (mul_le_mul_of_nonneg_right ha
        (by linarith))
    have hsd : 2 * s.re < d' := by rw [hre]; exact q2
    rcases Int.even_or_odd' i with ⟨j, rfl | rfl⟩
    · exfalso
      have h7 : s = τ (2 ^ n * u) / 2 + 2 * π * I * j := by push_cast at hi; linear_combination hi
          / 2
      have h8 : ‖τ (2 ^ n * u) / 2‖ ≤ B * (τ (2 ^ n * u) / 2).re := by
        have h9 := (T.cone _ ⟨hu2, q1⟩).trans (mul_le_mul_of_nonneg_right ha (T.st _ ⟨hu2,
            q1⟩).1.le)
        have e : (τ (2 ^ n * u) / 2).re = (τ (2 ^ n * u)).re / 2 := by simp
        rw [norm_div, e]; simp; linarith
      have e : (τ (2 ^ n * u) / 2).re = s.re := by simp; linarith
      have h9 : τ (2 ^ n * u) / 2 ∈ St d := ⟨by rw [e]; exact hs0,
        by rw [e]; have := (min_le_left (min δ d) (1 / (C + B))).trans (min_le_right _ _); linarith⟩
      have h10 : τ (2 ^ n * u) / 2 ∈ St ε := ⟨by rw [e]; exact hs0, by rw [e]; exact hsε.2⟩
      have h11 := e1 _ h9 h8
      rw [← X.per h10 j, ← h7, q5] at h11
      exact q3 h11
    · refine ⟨j, hi, ?_⟩
      have h7 : s + 2 * π * I * ((-j : ℤ) : ℂ) ∈ Dl C δ := by
        obtain ⟨x1, x2⟩ := abs_le.1 hi2
        have hx : (C + B) * (2 * s.re) < 1 := by
          have := hsd.trans_le (min_le_right _ _)
          rw [lt_div_iff₀ (by positivity)] at this; linarith
        have x3 : 0 < B * s.re := mul_pos hB0 hs0
        have x4 : 0 < C * s.re := mul_pos hC hs0
        push_cast at him
        have f1 : (s + 2 * π * I * ((-j : ℤ) : ℂ)).re = s.re := by simp
        have f2 : (s + 2 * π * I * ((-j : ℤ) : ℂ)).im = s.im - 2 * π * j := by simp; ring
        refine ⟨⟨by rw [f1]; exact hs0, by rw [f1]; have :=
          (min_le_left (min δ d) (1 / (C + B))).trans (min_le_left _ _); linarith⟩, ?_, ?_⟩ <;>
          simp only [mem_ofPred_eq, f1, f2] <;> linarith
      have h8 := (k.dl _ h7).2
      rw [X.kp_shift k.op hsε] at h8
      push_cast at h8; linear_combination h8
  constructor
  · rintro (h | h)
    · obtain ⟨m, hm, -⟩ := X.over_lft S hsε ⟨hu, by linarith⟩ h
      have e : 2 * s = σ (2 ^ n * u) + 2 * π * I * ((2 * m : ℤ) : ℂ) :=
          by rw [← S.dbl u hu h1, hm]; push_cast; ring
      rw [pp, e, hm, X.kp_shift k.op (St_mono (by linarith) (S.st _ ⟨hu2, h1⟩)), X.kp_shift k.op
          (St_mono (by linarith) (S.st u ⟨hu, by linarith⟩)), v1 _ ⟨hu2, h1⟩, v1 u ⟨hu,
          by linarith⟩]
      push_cast; ring
    · obtain ⟨j, hj, hj'⟩ := key (j₀ := m₁) S' ((le_max_right _ _).trans
        (le_max_left _ _)) h2 (g2 _ hu2 h4) (g3 u hu (by linarith))
        (by rw [mul_add, hm₁, mul_div_cancel₀ _ p0.ne']; ring) h
      rw [pp, hj, hj', X.kp_shift k.op (St_mono (by linarith) (S'.st _ ⟨hu2, h2⟩)), v2 _ ⟨hu2, h2⟩]
      push_cast; ring
  · rintro (h | h)
    · obtain ⟨m, hm, -⟩ := X.over_lft S' hsε ⟨hu, by linarith⟩ h
      have e : 2 * s = σ' (2 ^ n * u) + 2 * π * I * ((2 * m : ℤ) : ℂ) :=
          by rw [← S'.dbl u hu h2, hm]; push_cast; ring
      rw [pp, e, hm, X.kp_shift k.op (St_mono (by linarith) (S'.st _ ⟨hu2, h2⟩)),
          X.kp_shift k.op (St_mono (by linarith) (S'.st u ⟨hu, by linarith⟩)), v2 _ ⟨hu2, h2⟩,
          v2 u ⟨hu, by linarith⟩]
      push_cast; ring
    · obtain ⟨j, hj, hj'⟩ := key (j₀ := m₂) S ((le_max_left _ _).trans
        (le_max_left _ _)) h1 (g1 _ hu2 h3) (g4 u hu (by linarith))
        (by rw [mul_sub, hm₂, mul_div_cancel₀ _ p0.ne']; ring) h
      rw [pp, hj, hj', X.kp_shift k.op (St_mono (by linarith) (S.st _ ⟨hu2, h1⟩)), v1 _ ⟨hu2, h1⟩]
      push_cast; ring

/-! ## 2. The two halves -/

/-- the logarithm of `z - y'` on `SBar'` against the index `kp`: constant on each half, with the
difference `2πi` -/
theorem halves {Ω L : ℂ → ℂ} {C δ : ℝ} (k : Kap c y t t' Φ ε Ω L C δ) : ∃ (E : ℂ → ℂ) (u₁ : ℝ),
    0 < u₁ ∧ ContinuousOn E (St ε ∩ Φ ⁻¹' closure (Sec' (Rb c) n y y' t t')) ∧ (∀ s ∈ St ε,
    Φ s ∈ closure (Sec' (Rb c) n y y' t t') → exp (E s) = 1) ∧
    ∀ s ∈ St ε, ∀ θ u, 0 < u → u < u₁ → Φ s = Rb c θ u → (θ ∈ Icc t (t + (t' - t) / 2 ^ n) → E s =
        0) ∧ (θ ∈ Icc (t' - (t' - t) / 2 ^ n) t' → E s = 2 * π * I) := by
  obtain ⟨σ, u₀, C₀, S⟩ := X.exists_lft X.A.C.per X.A.C.land
  obtain ⟨σ', u₀', C₀', S'⟩ := X.exists_lft X.A.C.per' X.A.C.land'
  obtain ⟨v1, v2⟩ := X.rays_val k S S'
  obtain ⟨n1, n2, n3, n4, n5⟩ := num X.A
  have hu₀ := S.u0; have hu₀' := S'.u0
  have hε := X.Z.pos
  obtain ⟨Ω', l, ρ, hρ, -, l1, l2, o1, o2, o3, o4⟩ := X.index
  obtain ⟨L', q1, q2⟩ := log_S' X.A
  set D := closure (Sec' (Rb c) n y y' t t') with hD
  have hDS : D ⊆ closure (Sec (Rb c) y t t') := closure_mono X.A.sec'_sub
  -- the function, before the normalization
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, ∀ s, E s = Ω' s - L' (Φ s) - kp Ω L Φ s := ⟨_, fun _ => rfl⟩
  have hEc : ContinuousOn E (St ε ∩ Φ ⁻¹' D) := (((o1.mono inter_subset_left).sub (q1.comp
      (X.Z.cont.mono inter_subset_left) fun s hs => ⟨hs.2, (X.over_ne hs.1).2⟩)).sub ((X.kp_cont
      k.oc k.lc).mono fun s hs => ⟨hs.1, hDS hs.2⟩)).congr fun s _ => hE s
  have hEe : ∀ s ∈ St ε, Φ s ∈ D → exp (E s) = 1 := fun s hs h => by
    rw [hE, exp_sub, X.kp_exp k.oe k.le hs (hDS h), div_one, exp_sub, o2 s hs, q2 _ ⟨h,
        (X.over_ne hs).2⟩, div_self]
    rw [← o2 s hs]; exact exp_ne_zero _
  -- transport along an arc
  have arc : ∀ {a b' u : ℝ}, 0 < u → (∀ θ ∈ Icc a b', Rb c θ u ∈ D) → ∀ {θ θ' : ℝ},
      θ ∈ Icc a b' → θ' ∈ Icc a b' → ∀ {s s' : ℂ}, s ∈ St ε → s' ∈ St ε → Φ s = Rb c θ u → Φ s' =
      Rb c θ' u → E s = E s' := by
    intro a b' u hu hab θ θ' hθ hθ' s s' hs hs' h h'
    obtain ⟨T1, T2, T3⟩ := X.arc_facts (a := a) (b' := b') hu
    obtain ⟨lm, r1, r2, r3⟩ := X.lam k.oc k.oe o1 o2 T1 T2 hs hs'
    have hne : ∀ θ : ℝ, Rb c θ u ≠ y := fun θ => X.A.X.ray_ne X.A.C.mem θ u hu
    have hne' : ∀ θ : ℝ, Rb c θ u ≠ y' := fun θ => X.A.X.ray_ne (X.fil X.hy') θ u hu
    have r4 := ArmLoop.log_unique (isPreconnected_Icc (a := a) (b := b')) (L₁ := fun θ : ℝ => L
        (Rb c θ u) + lm (Rb c θ u)) (L₂ := fun θ : ℝ => L' (Rb c θ u))
      ((k.lc.comp T3.continuousOn fun θ hθ => ⟨hDS (hab θ hθ), hne θ⟩).add (r1.comp
          T3.continuousOn fun θ hθ => ⟨θ, hθ, rfl⟩)) (q1.comp T3.continuousOn fun θ hθ => ⟨hab θ
          hθ, hne' θ⟩)
      (fun θ hθ => by rw [exp_add, k.le _ ⟨hDS (hab θ hθ), hne θ⟩, r2 _ ⟨θ, hθ, rfl⟩,
          q2 _ ⟨hab θ hθ, hne' θ⟩, mul_div_cancel₀ _ (sub_ne_zero.2 (hne θ))]) hθ hθ'
    rw [h, h'] at r3
    rw [hE, hE, kp, kp, h, h']
    linear_combination r3 - r4
  have hl : ∀ {u : ℝ}, 0 < u → ∀ θ ∈ Icc t (t + (t' - t) / 2 ^ n), Rb c θ u ∈ D :=
      fun hu θ hθ => X.left_clos hθ hu
  have hr : ∀ {u : ℝ}, 0 < u → ∀ θ ∈ Icc (t' - (t' - t) / 2 ^ n) t', Rb c θ u ∈ D :=
      fun hu θ hθ => X.right_clos hθ hu
  have tl : t ∈ Icc t (t + (t' - t) / 2 ^ n) := ⟨le_rfl, by linarith⟩
  have tr : t' ∈ Icc (t' - (t' - t) / 2 ^ n) t' := ⟨by linarith, le_rfl⟩
  -- on `σ` and on `σ'`
  have m1 : ∀ u ∈ Ioo 0 u₀, σ u ∈ St ε := fun u hu => St_mono (by linarith) (S.st u hu)
  have m2 : ∀ u ∈ Ioo 0 u₀', σ' u ∈ St ε := fun u hu => St_mono (by linarith) (S'.st u hu)
  have c1 : ∀ u ∈ Ioo 0 u₀, ∀ v ∈ Ioo 0 u₀, E (σ u) = E (σ v) := fun u hu v hv =>
    const_on isPreconnected_Ioo (F := fun x => E (σ x)) (hEc.comp S.cont fun x hx => ⟨m1 x hx,
        by rw [mem_preimage, S.eq x hx]; exact hl hx.1 t tl⟩) (fun x hx => hEe _ (m1 x hx)
        (by rw [S.eq x hx]; exact hl hx.1 t tl)) hu hv
  have c2 : ∀ u ∈ Ioo 0 u₀', ∀ v ∈ Ioo 0 u₀', E (σ' u) = E (σ' v) := fun u hu v hv =>
    const_on isPreconnected_Ioo (F := fun x => E (σ' x)) (hEc.comp S'.cont fun x hx => ⟨m2 x hx,
        by rw [mem_preimage, S'.eq x hx]; exact hr hx.1 t' tr⟩) (fun x hx => hEe _ (m2 x hx)
        (by rw [S'.eq x hx]; exact hr hx.1 t' tr)) hu hv
  -- the difference
  obtain ⟨v, hv, hv', hdiff⟩ : ∃ v ∈ Ioo 0 u₀, v ∈ Ioo 0 u₀' ∧ E (σ' v) = E (σ v) + 2 * π * I := by
    obtain ⟨d, hd, e1⟩ := o4 (max C₀ C₀')
    obtain ⟨w, hw, e2⟩ := S.small d hd
    obtain ⟨w', hw', e2'⟩ := S'.small d hd
    have hly : ContinuousAt l y := l1.continuousAt (ball_mem_nhds y hρ)
    have hyD : y ∈ D := X.A.y_clos.1
    have hLy : ContinuousWithinAt L' (D \ {y'}) y := q1 y ⟨hyD, fun h => X.A.ne h.symm⟩
    have hL : ∀ {θ : ℝ}, Ld (Rb c) θ y → (∀ u, 0 < u → Rb c θ u ∈ D) → Tendsto (fun u => L' (Rb c
        θ u)) (𝓝[>] 0) (𝓝 (L' y)) := fun {θ} h1 h2 =>
      hLy.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1,
        by filter_upwards [self_mem_nhdsWithin] with u hu using ⟨h2 u
        hu, X.A.X.ray_ne (X.fil X.hy') θ u hu⟩⟩)
    have hlim := ((hly.tendsto.comp X.A.C.land').sub (hly.tendsto.comp X.A.C.land)).sub ((hL
        X.A.C.land' fun u hu => hr hu t' tr).sub (hL X.A.C.land fun u hu => hl hu t tl))
    rw [sub_self, sub_self, sub_self] at hlim
    have h1 : ∀ᶠ u : ℝ in 𝓝[>] 0, dist (l (Rb c t' u) - l (Rb c t u) - (L' (Rb c t' u)
        - L' (Rb c t u))) 0 < 2 * π := hlim.eventually (ball_mem_nhds _ (by positivity))
    obtain ⟨v, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT (show (0 : ℝ) < min (min w w') (min u₀ u₀')
        by positivity))).exists
    obtain ⟨hv, hv'⟩ := h3
    simp only [lt_min_iff] at hv'
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hv'
    refine ⟨v, ⟨hv, g3⟩, ⟨hv, g4⟩, ?_⟩
    have i1 := S.st v ⟨hv, g3⟩; have i2 := S'.st v ⟨hv, g4⟩
    have k1 := (e1 (σ v) ⟨⟨i1.1, e2 v hv g1⟩, (S.cone v ⟨hv, g3⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) i1.1.le)⟩).2.2
    have k2 := (e1 (σ' v) ⟨⟨i2.1, e2' v hv g2⟩, (S'.cone v ⟨hv, g4⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) i2.1.le)⟩).2.2
    rw [S.eq v ⟨hv, g3⟩] at k1; rw [S'.eq v ⟨hv, g4⟩] at k2
    have e : E (σ' v) - E (σ v) - 2 * π * I = l (Rb c t' v) - l (Rb c t v) - (L' (Rb c t' v)
        - L' (Rb c t v)) := by
      rw [hE, hE, S.eq v ⟨hv, g3⟩, S'.eq v ⟨hv, g4⟩, k1, k2, v1 v ⟨hv, g3⟩, v2 v ⟨hv, g4⟩]; ring
    by_contra hcon
    have h5 := ArmLoop.two_pi_le (z := E (σ' v) - E (σ v) - 2 * π * I) (by
      rw [exp_sub, exp_sub, exp_two_pi_mul_I, hEe _ (m1 v ⟨hv, g3⟩)
          (by rw [S.eq v ⟨hv, g3⟩]; exact hl hv t tl), hEe _ (m2 v ⟨hv, g4⟩)
          (by rw [S'.eq v ⟨hv, g4⟩]; exact hr hv t' tr)]; norm_num)
          fun h => hcon (by linear_combination h)
    rw [dist_zero_right, ← e] at h2
    linarith
  have e0 : exp (E (σ v)) = 1 := hEe _ (m1 v hv) (by rw [S.eq v hv]; exact hl hv.1 t tl)
  refine ⟨fun s => E s - E (σ v), min u₀ u₀', lt_min hu₀ hu₀', hEc.sub continuousOn_const,
      fun s hs h => by rw [exp_sub, e0, hEe s hs h, div_one], fun s hs θ u hu hu' h => ⟨fun hθ =>
      ?_, fun hθ => ?_⟩⟩
  · have hu2 : u ∈ Ioo 0 u₀ := ⟨hu, hu'.trans_le (min_le_left _ _)⟩
    simp only
    rw [arc hu (hl hu) hθ tl hs (m1 u hu2) h (S.eq u hu2), c1 u hu2 v hv, sub_self]
  · have hu2 : u ∈ Ioo 0 u₀' := ⟨hu, hu'.trans_le (min_le_right _ _)⟩
    simp only
    rw [arc hu (hr hu) hθ tr hs (m2 u hu2) h (S'.eq u hu2), c2 u hu2 v hv', hdiff]; ring

/-- **The index of the closed sector in the strip, and doubling.** -/
theorem orient : ∃ (k : ℂ → ℤ) (δ B : ℝ), 0 < δ ∧ δ ≤ ε / 2 ∧ 0 < B ∧
    (∀ s ∈ St ε, Φ s ∈ closure (Sec (Rb c) y t t') → ∀ m : ℤ, k (s + 2 * π * I * m) = k s + m) ∧
    (∀ T ⊆ St ε ∩ Φ ⁻¹' closure (Sec (Rb c) y t t'), IsPreconnected T → ∀ s ∈ T, ∀ s' ∈ T, k s =
        k s') ∧
    (∀ s ∈ St δ, Φ s ∈ closure (Sec (Rb c) y t t') → -(B * s.re) ≤ s.im - 2 * π * k s ∧ s.im - 2 *
        π * k s ≤ 2 * π + B * s.re) ∧
    (∀ s ∈ St δ, Φ s ∈ closure (Sec' (Rb c) n y y' t t') → k (2 * s) = 2 * k s ∨ k (2 * s) =
        2 * k s + 1) ∧
    ∀ s ∈ St δ, ∀ θ u, 0 < u → Φ s = Rb c θ u → (θ ∈ Icc t (t + (t' - t) / 2 ^ n) → k (2 * s) =
        2 * k s) ∧ (θ ∈ Icc (t' - (t' - t) / 2 ^ n) t' → k (2 * s) = 2 * k s + 1) := by
  obtain ⟨Ω, L, C, δ₀, κ⟩ := X.exists_kap
  obtain ⟨B, hB, d, hd, hdδ, h1⟩ := X.kp_bound κ
  obtain ⟨w, hw, h2⟩ := X.pp_four κ
  obtain ⟨E, w', hw', g1, g2, g3⟩ := X.halves κ
  obtain ⟨d', hd', h3⟩ := X.pot (lt_min hw hw')
  obtain ⟨n1, n2, n3, n4, n5⟩ := num X.A
  have hε := X.Z.pos
  have hδ₀ := κ.δε
  set δ := min d d' with hδ
  have hδ0 : 0 < δ := lt_min hd hd'
  have hδε : δ ≤ ε / 2 := (min_le_left _ _).trans (hdδ.trans hδ₀)
  set D := closure (Sec' (Rb c) n y y' t t') with hD
  have tp : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  -- the integers
  have hk : ∀ s, ∃ k : ℤ, s ∈ St ε → Φ s ∈ closure (Sec (Rb c) y t t') → kp Ω L Φ s =
      2 * π * I * k := fun s => by
    by_cases h : s ∈ St ε ∧ Φ s ∈ closure (Sec (Rb c) y t t')
    · obtain ⟨k, hk⟩ := int_of_exp (X.kp_exp κ.oe κ.le h.1 h.2); exact ⟨k, fun _ _ => hk⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose k hk using hk
  have inj : ∀ {a b : ℤ}, (2 * π * I * a : ℂ) = 2 * π * I * b → a = b := fun h => by
      exact_mod_cast mul_left_cancel₀ tp h
  have hS : ∀ s ∈ St δ, s ∈ St ε ∧ 2 * s ∈ St ε ∧ s ∈ St (ε / 2) := fun s hs => ⟨St_mono (by
      linarith) hs, two_St (St_mono hδε hs), St_mono hδε hs⟩
  have hD2 : ∀ s ∈ St δ, Φ s ∈ D → Φ s ∈ closure (Sec (Rb c) y t t') ∧ Φ (2 * s) ∈ closure (Sec
      (Rb c) y t t') := fun s hs h => by
    rw [← X.Z.dyn s (hS s hs).2.2]; exact X.clos_two h
  set A : Set ℂ := St ε ∩ Φ ⁻¹' D with hA
  have hcl : ∀ s ∈ St δ, s ∈ closure A → s ∈ A := fun s hs h => ⟨(hS s hs).1, by
    have h4 : ContinuousWithinAt Φ A s := (X.Z.cont s (hS s hs).1).mono inter_subset_left
    have h5 : Φ s ∈ closure D := h4.mem_closure h fun x (hx : x ∈ A) => hx.2
    rwa [hD, isClosed_closure.closure_eq] at h5⟩
  have hppc : ContinuousOn (pp (kp Ω L Φ)) (A ∩ St δ) := by
    have h4 := X.kp_cont κ.oc κ.lc
    exact (h4.comp (f := fun s => 2 * s) (by fun_prop) fun s (hs : s ∈ A ∩ St δ) => ⟨(hS s
        hs.2).2.1, (hD2 s hs.2 hs.1.2).2⟩).sub (continuousOn_const.mul (h4.mono fun s (hs : s ∈ A
        ∩ St δ) => ⟨hs.1.1, (hD2 s hs.2 hs.1.2).1⟩))
  have hppe : ∀ s ∈ A ∩ St δ, exp (pp (kp Ω L Φ) s) = 1 := fun s hs => by
    rw [pp, exp_sub, X.kp_exp κ.oe κ.le (hS s hs.2).2.1 (hD2 s hs.2 hs.1.2).2, two_mul, exp_add,
        X.kp_exp κ.oe κ.le hs.1.1 (hD2 s hs.2 hs.1.2).1]; norm_num
  -- the points that are not on the four rays are interior
  have hint : ∀ s ∈ A ∩ St δ, (∀ u, 0 < u → u < w → u < w' → Φ s ≠ Rb c t u ∧ Φ s ≠ Rb c t' u ∧ Φ
      s ≠ Rb c (t + (t' - t) / 2 ^ n) u ∧ Φ s ≠ Rb c (t' - (t' - t) / 2 ^ n) u) → A ∈ 𝓝 s :=
      fun s hs h => by
    have h4 : Φ s ∈ Sec' (Rb c) n y y' t t' := by
      refine (X.clos' hs.1.2).resolve_right fun h5 => ?_
      have h6 := h3 s (St_mono (min_le_right _ _) hs.2)
      obtain ⟨o1, o2⟩ := X.over_ne hs.1.1
      have key : ∀ {θ : ℝ} {u : ℝ}, 0 < u → Rb c θ u = Φ s → u < w ∧ u < w' := fun {θ u} hu e => by
        rw [← e, X.A.X.gr _ _ hu] at h6; exact lt_min_iff.1 h6
      rcases h5 with ((h5 | ⟨u, hu, e⟩) | h5 | ⟨u, hu, e⟩) | (h5 | ⟨u, hu, e⟩) | h5 | ⟨u, hu, e⟩
      · exact o1 h5
      · exact (h u hu (key hu e).1 (key hu e).2).1 e.symm
      · exact o1 h5
      · exact (h u hu (key hu e).1 (key hu e).2).2.1 e.symm
      · exact o2 h5
      · exact (h u hu (key hu e).1 (key hu e).2).2.2.1 e.symm
      · exact o2 h5
      · exact (h u hu (key hu e).1 (key hu e).2).2.2.2 e.symm
    filter_upwards [(Str.St_open ε).mem_nhds hs.1.1, (X.Z.cont.continuousAt ((Str.St_open
        ε).mem_nhds hs.1.1)).preimage_mem_nhds (X.sec'_open.mem_nhds h4)] with x hx hx'
    exact ⟨hx, subset_closure hx'⟩
  have tl : t ∈ Icc t (t + (t' - t) / 2 ^ n) := ⟨le_rfl, by linarith⟩
  have tl' : t + (t' - t) / 2 ^ n ∈ Icc t (t + (t' - t) / 2 ^ n) := ⟨by linarith, le_rfl⟩
  have tr : t' ∈ Icc (t' - (t' - t) / 2 ^ n) t' := ⟨by linarith, le_rfl⟩
  have tr' : t' - (t' - t) / 2 ^ n ∈ Icc (t' - (t' - t) / 2 ^ n) t' := ⟨le_rfl, by linarith⟩
  -- a point over the ray `t`
  obtain ⟨u₀, hu₀, h4⟩ := X.reach X.A.C.land X.hy hδ0
  obtain ⟨u, hu, hu1⟩ : ∃ u, 0 < u ∧ u < min u₀ (min w w') := exists_between (lt_min hu₀ (lt_min
      hw hw'))
  simp only [lt_min_iff] at hu1
  obtain ⟨s₀, hs₀, e₀⟩ := h4 u hu hu1.1
  -- the two values
  have H1 : ∀ s ∈ A ∩ St δ, pp (kp Ω L Φ) s ∈ ({0, 2 * π * I} : Set ℂ) := by
    refine clop (Str.St_convex δ).isPreconnected (Str.St_open δ) hcl hppc hppe (fun s hs h => hint
        s hs fun u hu hu1 hu2 => ?_) ⟨s₀, hs₀, fun _ => Or.inl ((h2 s₀ (hS s₀ hs₀).2.2 u hu
        hu1.2.1).1 (Or.inl e₀))⟩
    obtain ⟨f1, f2⟩ := h2 s (hS s hs.2).2.2 u hu hu1
    exact ⟨fun e => h (Or.inl (f1 (Or.inl e))), fun e => h (Or.inr (f2 (Or.inl e))),
        fun e => h (Or.inl (f1 (Or.inr e))), fun e => h (Or.inr (f2 (Or.inr e)))⟩
  have H2 : ∀ s ∈ A ∩ St δ, pp (kp Ω L Φ) s - E s ∈ ({0} : Set ℂ) := by
    refine clop (Str.St_convex δ).isPreconnected (Str.St_open δ) hcl (hppc.sub (g1.mono
        inter_subset_left)) (fun s hs => by rw [exp_sub, hppe s hs, g2 s hs.1.1 hs.1.2, div_one])
        (fun s hs h => hint s hs fun u hu hu1 hu2 => ?_)
      ⟨s₀, hs₀, fun h => by
        rw [(h2 s₀ (hS s₀ hs₀).2.2 u hu hu1.2.1).1 (Or.inl e₀), (g3 s₀ h.1 t u hu hu1.2.2 e₀).1
            tl]; simp⟩
    obtain ⟨f1, f2⟩ := h2 s (hS s hs.2).2.2 u hu hu1
    have f3 := fun θ => g3 s hs.1.1 θ u hu hu2
    refine ⟨fun e => h ?_, fun e => h ?_, fun e => h ?_, fun e => h ?_⟩
    · rw [f1 (Or.inl e), (f3 _ e).1 tl]; simp
    · rw [f2 (Or.inl e), (f3 _ e).2 tr]; simp
    · rw [f1 (Or.inr e), (f3 _ e).1 tl']; simp
    · rw [f2 (Or.inr e), (f3 _ e).2 tr']; simp
  -- from `pp` to `k`
  have hpk : ∀ s ∈ St δ, Φ s ∈ D → pp (kp Ω L Φ) s = 2 * π * I * ((k (2 * s) - 2 * k s : ℤ) : ℂ)
      := fun s hs h => by
    rw [pp, hk s (hS s hs).1 (hD2 s hs h).1, hk _ (hS s hs).2.1 (hD2 s hs h).2]; push_cast; ring
  have hp0 : ∀ s ∈ St δ, Φ s ∈ D → pp (kp Ω L Φ) s = 0 → k (2 * s) = 2 * k s := fun s hs h h5 => by
    rw [hpk s hs h] at h5
    have := inj (b := 0) (by rw [h5]; simp); omega
  have hp1 : ∀ s ∈ St δ, Φ s ∈ D → pp (kp Ω L Φ) s = 2 * π * I → k (2 * s) = 2 * k s + 1 :=
      fun s hs h h5 => by
    rw [hpk s hs h] at h5
    have := inj (b := 1) (by rw [h5]; simp); omega
  refine ⟨k, δ, B, hδ0, hδε, hB, fun s hs h m => ?_, fun T hT hTc s hs s' hs' => ?_,
      fun s hs h => ?_, fun s hs h => ?_, fun s hs θ u hu e => ⟨fun hθ => ?_, fun hθ => ?_⟩⟩
  · have h5 := X.kp_shift (L := L) κ.op hs m
    rw [hk s hs h, hk _ (st_int hs m) (by rw [X.per hs]; exact h)] at h5
    exact inj (by rw [h5]; push_cast; ring)
  · have h5 := const_on hTc ((X.kp_cont κ.oc κ.lc).mono hT) (fun x hx => X.kp_exp κ.oe κ.le (hT
      hx).1 (hT hx).2) hs hs'
    rw [hk s (hT hs).1 (hT hs).2, hk s' (hT hs').1 (hT hs').2] at h5
    exact inj h5
  · obtain ⟨j, j1, j2⟩ := h1 s (St_mono (min_le_left _ _) hs) h
    rw [hk s (hS s hs).1 h] at j1
    rw [inj j1]; exact j2
  · rcases H1 s ⟨⟨(hS s hs).1, h⟩, hs⟩ with h5 | h5
    · exact Or.inl (hp0 s hs h h5)
    · exact Or.inr (hp1 s hs h h5)
  · have h5 : Φ s ∈ D := by rw [e]; exact X.left_clos hθ hu
    have h6 := h3 s (St_mono (min_le_right _ _) hs)
    rw [e, X.A.X.gr _ _ hu, lt_min_iff] at h6
    have h7 := H2 s ⟨⟨(hS s hs).1, h5⟩, hs⟩
    rw [(g3 s (hS s hs).1 θ u hu h6.2 e).1 hθ, sub_zero] at h7
    exact hp0 s hs h5 h7
  · have h5 : Φ s ∈ D := by rw [e]; exact X.right_clos hθ hu
    have h6 := h3 s (St_mono (min_le_right _ _) hs)
    rw [e, X.A.X.gr _ _ hu, lt_min_iff] at h6
    have h7 := H2 s ⟨⟨(hS s hs).1, h5⟩, hs⟩
    rw [(g3 s (hS s hs).1 θ u hu h6.2 e).2 hθ] at h7
    exact hp1 s hs h5 (sub_eq_zero.1 h7)

end Ctx
end MLC.Pb
