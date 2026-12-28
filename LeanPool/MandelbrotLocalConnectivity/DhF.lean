/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnEF

/-! # The maps near a quadratic-like map as pairs, with Lipschitz dependence

`frame`: fix a quadratic-like `g₀ : V' → V`, `0 ∈ K(g₀)`, and a coordinate `φ` of `V`. Every `g`
near `g₀` on a compact set `Z ⊆ V'` is, in the coordinate `u = v + a² z` of `V` with `v` the
critical value of `g`, a pair `q`: `g (φ (v + a² q w)) = φ (v + a² w²)`. The pairs are near one
fixed pair,
and **`q` and `v` are Lipschitz functions of `g`** in the supremum norm on `Z`. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Dh
open MLC.TnE MLC.Str NoWanderingDomains
open MLC.HC (QL Kf Cls)

/-- `g` is the pair `q` in the coordinate `φ (v + a² z)` -/
structure Nr (g φ χ : ℂ → ℂ) (a R ρ : ℝ) (v : ℂ) (q : ℂ → ℂ) : Prop where
  pair : Pair q R ρ
  small : ‖v‖ + a ^ 2 < 1
  dyn : ∀ w ∈ ball (0 : ℂ) R, g (φ (v + a ^ 2 * q w)) = φ (v + a ^ 2 * w ^ 2)
  crit : φ (v + a ^ 2 * q 0) = 0

namespace Nr
variable {g φ χ q : ℂ → ℂ} {a R ρ : ℝ} {v c₀ : ℂ} {V : Set ℂ}

lemma aff_mem (N : Nr g φ χ a R ρ v q) {u : ℂ} (hu : ‖u‖ ≤ 1) : v + a ^ 2 * u ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
  nlinarith [N.small, sq_nonneg a, norm_nonneg u]

lemma q_mem (N : Nr g φ χ a R ρ v q) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    v + a ^ 2 * q w ∈ ball (0 : ℂ) 1 :=
  N.aff_mem ((N.pair.bd w hw).trans N.pair.lt_one.le)

/-- the source of the restriction -/
def W (φ q : ℂ → ℂ) (a : ℝ) (v : ℂ) : Set ℂ := (fun w => φ (v + a ^ 2 * q w)) '' ball 0 1

/-- the pair is a quadratic-like restriction of `g` -/
theorem co (N : Nr g φ χ a R ρ v q) (ha : 0 < a) (hφ : Unif φ V c₀)
    (c1 : DifferentiableOn ℂ χ V) (c3 : ∀ w ∈ ball (0 : ℂ) 1, χ (φ w) = w)
    (c4 : ∀ z ∈ V, φ (χ z) = z) :
    Co g (fun w => φ (v + a ^ 2 * q w)) (fun w => φ (v + a ^ 2 * w))
      (fun z => (χ z - v) / a ^ 2) q (W φ q a v) ((fun w => φ (v + a ^ 2 * w)) '' ball 0 1)
      R ρ :=
  by
  have P := N.pair
  have hR := P.one_lt
  have hac : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.2 ha.ne')
  have h1b : ball (0 : ℂ) 1 ⊆ ball 0 R := ball_subset_ball hR.le
  have h1c : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  have hb2 : ∀ w ∈ ball (0 : ℂ) 1, v + a ^ 2 * w ∈ ball (0 : ℂ) 1 := fun w hw =>
    N.aff_mem (mem_ball_zero_iff.1 hw).le
  have hd : DifferentiableOn ℂ (fun w => φ (v + a ^ 2 * q w)) (ball 0 R) :=
    hφ.diff.comp ((P.diff.const_mul _).const_add v) fun w hw => N.q_mem hw
  have hi : InjOn (fun w => φ (v + a ^ 2 * q w)) (ball 0 R) := fun x hx y hy e =>
    P.inj hx hy
      (mul_left_cancel₀ hac (add_left_cancel (hφ.inj (N.q_mem hx) (N.q_mem hy) e)))
  have hg0 : g 0 = φ v :=
    by
    have := N.dyn 0 (mem_ball_self (one_pos.trans hR))
    rw [N.crit] at this; rw [this]; congr 1; ring
  have hu1 : Unif (fun w => φ (v + a ^ 2 * q w)) (W φ q a v) 0 :=
    ⟨hd.mono h1b, hi.mono h1b, rfl, N.crit⟩
  have hu2 :
    Unif (fun w => φ (v + a ^ 2 * w)) ((fun w => φ (v + a ^ 2 * w)) '' ball 0 1) (g 0) :=
    ⟨hφ.diff.comp (by fun_prop) hb2, fun x hx y hy e =>
      mul_left_cancel₀ hac (add_left_cancel (hφ.inj (hb2 x hx) (hb2 y hy) e)), rfl, by
      simp only [mul_zero, add_zero, hg0]⟩
  have hdy : ∀ t ∈ ball (0 : ℂ) 1, g (φ (v + a ^ 2 * q t)) = φ (v + a ^ 2 * t ^ 2) :=
    fun t ht => N.dyn t (h1b ht)
  have hcl :
    (fun w => φ (v + a ^ 2 * q w)) '' closedBall 0 1 ⊆
      (fun w => φ (v + a ^ 2 * w)) '' ball 0 1 :=
    by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨q w, mem_ball_zero_iff.2 ((P.bd w (h1c hw)).trans_lt P.lt_one), rfl⟩
  have hcc : IsCompact ((fun w => φ (v + a ^ 2 * q w)) '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hd.continuousOn.mono h1c)
  have hcs : closure (W φ q a v) ⊆ (fun w => φ (v + a ^ 2 * q w)) '' closedBall 0 1 :=
    closure_minimal (image_mono ball_subset_closedBall) hcc.isClosed
  have mφ : ∀ t ∈ ball (0 : ℂ) 1, φ t ∈ V := fun t ht => by
    rw [← hφ.image]
    exact mem_image_of_mem φ ht
  have hXV : (fun w => φ (v + a ^ 2 * w)) '' ball 0 1 ⊆ V :=
    by rintro _ ⟨w, hw, rfl⟩; exact mφ _ (hb2 w hw)
  have hl : ∀ w ∈ ball (0 : ℂ) 1, (χ (φ (v + a ^ 2 * w)) - v) / a ^ 2 = w := fun w hw => by
    rw [c3 _ (hb2 w hw), add_sub_cancel_left, mul_div_cancel_left₀ _ hac]
  refine
    ⟨⟨⟨_, _, hu1, hu2, hdy⟩, hcc.of_isClosed_subset isClosed_closure hcs, hcs.trans hcl⟩,
      hu1, hu2, hdy, ((c1.mono hXV).sub_const v).div_const _, ?_, hl, ?_, fun w hw => ?_, P⟩
  · rintro _ ⟨w, hw, rfl⟩
    change (χ (φ (v + a ^ 2 * w)) - v) / a ^ 2 ∈ ball (0 : ℂ) 1
    rwa [hl w hw]
  · intro z hz
    rw [mul_div_cancel₀ _ hac, add_sub_cancel, c4 _ (hXV hz)]
  · exact hl _ (mem_ball_zero_iff.2 ((P.bd w (h1b hw)).trans_lt P.lt_one))

end Nr

/-- a holomorphic function is uniformly Lipschitz near a compact subset of its domain -/
lemma lip_near {χ : ℂ → ℂ} {V C : Set ℂ} (hV : IsOpen V) (hχ : DifferentiableOn ℂ χ V)
    (hC : IsCompact C) (hCV : C ⊆ V) :
    ∃ ε > 0,
      ∃ L : ℝ,
        0 ≤ L ∧
          ∀ x ∈ C,
            ball x ε ⊆ V ∧ ∀ y ∈ ball x ε, ∀ y' ∈ ball x ε, ‖χ y - χ y'‖ ≤ L * ‖y - y'‖ :=
  by
  obtain ⟨e, he, h1⟩ := hC.exists_cthickening_subset_open hV hCV
  obtain ⟨B, hB⟩ :=
    (hC.cthickening (r := e)).exists_bound_of_continuousOn (hχ.continuousOn.mono h1)
  refine ⟨e / 2, half_pos he, |B| / (e / 2), by positivity, fun x hx => ?_⟩
  have hsub : ∀ y ∈ ball x (e / 2), closedBall y (e / 2) ⊆ cthickening e C :=
    fun y hy z hz => by
    refine mem_cthickening_of_dist_le z x e C hx ?_
    rw [mem_closedBall] at hz; rw [mem_ball] at hy
    linarith [dist_triangle z y x]
  have hbV : ball x (e / 2) ⊆ V := fun y hy =>
    h1 (hsub y hy (mem_closedBall_self (half_pos he).le))
  refine ⟨hbV, fun y hy y' hy' => ?_⟩
  refine
    (convex_ball x (e / 2)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (fun z hz => hχ.differentiableAt (hV.mem_nhds (hbV hz))) (fun z hz => ?_) hy' hy
  exact
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos he)
      ((hχ.mono ((hsub z hz).trans h1)).diffContOnCl_ball subset_rfl) fun u hu =>
      (hB u (hsub z hz (sphere_subset_closedBall hu))).trans (le_abs_self B)

/-- a map near the identity covers a smaller disk -/
lemma cover {s : ℂ → ℂ} {r₀ r : ℝ} (hr : r₀ < r) (hr0 : 0 < r₀)
    (hd : DifferentiableOn ℂ s (ball 0 r)) (hi : InjOn s (ball 0 r)) (h0 : s 0 = 0)
    (hs : ∀ w ∈ ball (0 : ℂ) r, ‖s w - w‖ ≤ (r - r₀) / 2) :
    ball (0 : ℂ) r₀ ⊆ s '' ball 0 r :=
  by
  obtain ⟨r₁, h1, h2⟩ := exists_between (show (r + r₀) / 2 < r by linarith)
  have hc : closedBall (0 : ℂ) r₁ ⊆ ball 0 r := closedBall_subset_ball h2
  have hb : ball (0 : ℂ) r₁ ⊆ ball 0 r := ball_subset_ball h2.le
  have ho : IsOpen (s '' ball 0 r₁) :=
    IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) isOpen_ball
      (hd.continuousOn.mono hb) (hi.mono hb) rfl
  have hC : IsCompact (s '' closedBall 0 r₁) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hd.continuousOn.mono hc)
  refine
    ((convex_ball (0 : ℂ) r₀).isPreconnected.subset_of_closure_inter_subset ho
          ⟨0, mem_ball_self hr0, 0, mem_ball_self (by linarith), h0⟩ ?_).trans
      (image_mono hb)
  rintro z ⟨h3, h4⟩
  obtain ⟨w, hw, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) hC.isClosed h3
  refine ⟨w, mem_ball_zero_iff.2 ?_, rfl⟩
  have h5 := hs w (hc hw)
  have h6 := norm_sub_norm_le w (s w)
  rw [norm_sub_rev] at h6
  linarith [mem_ball_zero_iff.1 h4]

/--
the maps near `g₀` for which the pairs are constructed: holomorphic near `Z`, critical point `0`,
near `g₀` on `Z`
-/
structure Cl (g₀ g : ℂ → ℂ) (V' Z : Set ℂ) (ε : ℝ) : Prop where
  diff : DifferentiableOn ℂ g V'
  crit : deriv g 0 = 0
  near : ∀ z ∈ Z, ‖g z - g₀ z‖ ≤ ε

/--
the fixed data: the coordinates `ψ` of the source and `φ` of the target of `g₀`, and the radii
-/
structure Fr (g₀ ψ φ χ : ℂ → ℂ) (V' V : Set ℂ) (r₀ a₀ a r a₂ a₃ a₁ ρ : ℝ) : Prop where
  src : Unif ψ V' 0
  tgt : Unif φ V (g₀ 0)
  openV' : IsOpen V'
  sub : V' ⊆ V
  dχ : DifferentiableOn ℂ χ V
  left : ∀ w ∈ ball (0 : ℂ) 1, χ (φ w) = w
  right : ∀ z ∈ V, φ (χ z) = z
  bd : ∀ t ∈ ball (0 : ℂ) 1, ‖χ (ψ t)‖ ≤ r₀
  dyn : ∀ t ∈ ball (0 : ℂ) 1, g₀ (ψ t) = φ (t ^ 2)
  pos : 0 < a₀
  l0 : a₀ < a
  l1 : a < r
  l2 : r < a₂
  l3 : a₂ < a₃
  l4 : a₃ < a₁
  l5 : a₁ < 1
  hr0 : 0 ≤ r₀
  hρ : r₀ < ρ * a ^ 2
  hρ1 : ρ < 1

/-- the pair of a map -/
def pr (χ ψ s : ℂ → ℂ) (a : ℝ) (v : ℂ) (w : ℂ) : ℂ := (χ (ψ (s (a * w))) - v) / a ^ 2

/-- the small constants -/
structure Sm (g₀ ψ χ : ℂ → ℂ) (V Z : Set ℂ) (r₀ a₀ a r a₂ a₃ a₁ ρ η L₁ L₂ ε₁ ε₂ δ : ℝ) :
    Prop where
  L1 : 0 ≤ L₁
  hk : ∀ x ∈ ball (0 : ℂ) a₁, ∀ y ∈ ball (0 : ℂ) a₁, ‖χ (ψ x) - χ (ψ y)‖ ≤ L₁ * ‖x - y‖
  e1 : ε₁ ≤ r / 2
  e2 : ε₁ ≤ a₃ - a₂
  e3 : ε₁ ≤ (a - a₀) / 2
  e4 : L₁ * ε₁ ≤ η * a ^ 2 / 2
  j0 : 0 < δ
  j2 : δ ≤ (1 - a ^ 2) / 2
  j3 : δ ≤ ρ * a ^ 2 - r₀
  j4 : δ ≤ η * a ^ 2 / 2
  j6 : δ ≤ r / 4 * ((a₁ - a₃) / 2)
  e0 : 0 < ε₂
  L2 : 0 ≤ L₂
  hχ :
    ∀ x ∈ g₀ '' Z,
      ball x ε₂ ⊆ V ∧ ∀ y ∈ ball x ε₂, ∀ y' ∈ ball x ε₂, ‖χ y - χ y'‖ ≤ L₂ * ‖y - y'‖
  root :
    ∀ P : ℂ → ℂ,
      DifferentiableOn ℂ P (ball 0 a₁) →
        deriv P 0 = 0 →
          (∀ t ∈ ball (0 : ℂ) a₁, ‖P t - t ^ 2‖ ≤ δ) →
            ∃ s : ℂ → ℂ,
              DifferentiableOn ℂ s (ball 0 a₂) ∧
                InjOn s (ball 0 a₂) ∧
                  MapsTo s (ball 0 a₂) (ball 0 a₁) ∧
                    s 0 = 0 ∧
                      (∀ w ∈ ball (0 : ℂ) a₂, P (s w) = P 0 + w ^ 2) ∧
                        ∀ w ∈ ball (0 : ℂ) a₂, ‖s w - w‖ ≤ ε₁

/-- the source coordinate of a map near `g₀` -/
structure So (g₀ g ψ χ s : ℂ → ℂ) (Z : Set ℂ) (a₁ a₂ ε₁ ε₂ δ : ℝ) : Prop where
  n1 : ∀ z ∈ Z, g z ∈ ball (g₀ z) ε₂
  n2 : DifferentiableOn ℂ (fun t => χ (g (ψ t))) (ball 0 a₁)
  n3 : ∀ t ∈ ball (0 : ℂ) a₁, ‖χ (g (ψ t)) - t ^ 2‖ ≤ δ
  s1 : DifferentiableOn ℂ s (ball 0 a₂)
  s2 : MapsTo s (ball 0 a₂) (ball 0 a₁)
  s3 : ∀ w ∈ ball (0 : ℂ) a₂, χ (g (ψ (s w))) = χ (g 0) + w ^ 2
  s4 : ∀ w ∈ ball (0 : ℂ) a₂, ‖s w - w‖ ≤ ε₁

section
variable {g₀ ψ φ χ g g' : ℂ → ℂ} {V' V : Set ℂ} {r₀ a₀ a r a₂ a₃ a₁ ρ η L₁ L₂ ε₁ ε₂ δ : ℝ}

/-- one map near `g₀` -/
theorem one_map (F : Fr g₀ ψ φ χ V' V r₀ a₀ a r a₂ a₃ a₁ ρ)
    (S : Sm g₀ ψ χ V (ψ '' closedBall 0 a₁) r₀ a₀ a r a₂ a₃ a₁ ρ η L₁ L₂ ε₁ ε₂ δ)
    (C : Cl g₀ g V' (ψ '' closedBall 0 a₁) (min (ε₂ / 2) (δ / (L₂ + 1)))) :
    ∃ s,
      So g₀ g ψ χ s (ψ '' closedBall 0 a₁) a₁ a₂ ε₁ ε₂ δ ∧
        Nr g φ χ a (r / a) ρ (χ (g 0)) (pr χ ψ s a (χ (g 0))) ∧
          ψ '' ball 0 a₀ ⊆ Nr.W φ (pr χ ψ s a (χ (g 0))) a (χ (g 0)) ∧
            Nr.W φ (pr χ ψ s a (χ (g 0))) a (χ (g 0)) ⊆ ψ '' closedBall 0 a₁ ∧
              ‖χ (g 0)‖ ≤ δ ∧
                ∀ w ∈ ball (0 : ℂ) (r / a),
                  ‖pr χ ψ s a (χ (g 0)) w - pr χ ψ id a 0 w‖ ≤ η :=
  by
  obtain
    ⟨h1, h2, hVo, hUV', c1, c3, c4, hr, h3, ha₀, ha0, b7, b8, b6, b4, b1, hr0, d1, d2⟩ := F
  obtain ⟨l1', hkL, e1, e2, e3, e4, j0, j2, j3, j4, j6, l0, l1, l2, i4⟩ := S
  set Z := ψ '' closedBall 0 a₁ with hZ
  have hXo : IsOpen V := HC.isOpen_unif h2
  have mψ : MapsTo ψ (ball 0 1) V' := fun w hw => by
    rw [← h1.image]
    exact mem_image_of_mem ψ hw
  have h0D : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hχi : InjOn χ V := fun a ha b hb e => by rw [← c4 a ha, ← c4 b hb, e]
  have ha : 0 < a := ha₀.trans ha0
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hac2 : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hac
  have ha2 : 0 < a ^ 2 := by positivity
  have hna : ‖(a : ℂ) ^ 2‖ = a ^ 2 := by rw [norm_pow, norm_real, Real.norm_of_nonneg ha.le]
  have bbD : ball (0 : ℂ) a₁ ⊆ ball 0 1 := ball_subset_ball b1.le
  have hR : 1 < r / a := (one_lt_div ha).2 b7
  have mR : ∀ w ∈ ball (0 : ℂ) (r / a), (a : ℂ) * w ∈ ball (0 : ℂ) r := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢; rw [norm_mul, norm_real, Real.norm_of_nonneg ha.le];
    rwa [lt_div_iff₀' ha] at hw
  set k : ℂ → ℂ := fun t => χ (ψ t) with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) := c1.comp h1.diff fun t ht => hUV' (mψ ht)
  have hki : InjOn k (ball 0 1) := fun x hx y hy e =>
    h1.inj hx hy (hχi (hUV' (mψ hx)) (hUV' (mψ hy)) e)
  have hφk : ∀ t ∈ ball (0 : ℂ) 1, φ (k t) = ψ t := fun t ht => c4 _ (hUV' (mψ ht))
  have hbb : ball (0 : ℂ) a₁ ⊆ closedBall 0 a₁ := ball_subset_closedBall
  have n1 : ∀ z ∈ Z, g z ∈ ball (g₀ z) ε₂ := fun z hz => by
    rw [mem_ball, dist_eq_norm]
    exact ((C.near z hz).trans (min_le_left _ _)).trans_lt (half_lt_self l0)
  have n2 : ∀ t ∈ ball (0 : ℂ) a₁, g (ψ t) ∈ V := fun t ht =>
    (l2 _ (mem_image_of_mem g₀ (mem_image_of_mem ψ (hbb ht)))).1
      (n1 _ (mem_image_of_mem ψ (hbb ht)))
  have n3 : ∀ t ∈ ball (0 : ℂ) a₁, ‖χ (g (ψ t)) - t ^ 2‖ ≤ δ := fun t ht =>
    by
    have hz : ψ t ∈ Z := mem_image_of_mem ψ (hbb ht)
    have := (l2 _ (mem_image_of_mem g₀ hz)).2 _ (n1 _ hz) _ (mem_ball_self l0)
    rw [h3 t (bbD ht), c3 _ (HC.sq_mem_ball (bbD ht)), ← h3 t (bbD ht)] at this
    refine this.trans ?_
    have h5 := (C.near _ hz).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h5
    nlinarith [norm_nonneg (g (ψ t) - g₀ (ψ t))]
  have n4 : DifferentiableOn ℂ (fun t => χ (g (ψ t))) (ball 0 a₁) :=
    c1.comp (C.diff.comp (h1.diff.mono bbD) fun t ht => mψ (bbD ht)) n2
  have h0a : (0 : ℂ) ∈ ball (0 : ℂ) a₁ := mem_ball_self (by linarith)
  have n5 : deriv (fun t => χ (g (ψ t))) 0 = 0 :=
    by
    have o1 := (h1.diff.differentiableAt (isOpen_ball.mem_nhds h0D)).hasDerivAt
    have o2 : HasDerivAt g (deriv g (ψ 0)) (ψ 0) :=
      (C.diff.differentiableAt (hVo.mem_nhds (mψ h0D))).hasDerivAt
    have o3 := (c1.differentiableAt (hXo.mem_nhds (n2 0 h0a))).hasDerivAt
    have o4 := (o3.comp (0 : ℂ) (o2.comp (0 : ℂ) o1)).deriv
    rw [h1.zero, C.crit, zero_mul, mul_zero] at o4
    exact o4
  obtain ⟨s, s1, s2, s3, s4, s5, s6⟩ := i4 _ n4 n5 n3
  simp only [h1.zero] at s5
  have hpr : pr χ ψ s a (χ (g 0)) = fun w => (k (s (a * w)) - χ (g 0)) / a ^ 2 := rfl
  refine ⟨s, ?_⟩
  rw [hpr]
  have n6 : ‖χ (g 0)‖ ≤ δ := by have := n3 0 h0a; rwa [h1.zero, zero_pow two_ne_zero, sub_zero]
      at this
  set v := χ (g 0) with hv
  have m3 : ∀ w ∈ ball (0 : ℂ) (r / a), (a : ℂ) * w ∈ ball (0 : ℂ) a₂ := fun w hw =>
    ball_subset_ball b8.le (mR w hw)
  have m4 : ∀ w ∈ ball (0 : ℂ) (r / a), s (a * w) ∈ ball (0 : ℂ) a₁ := fun w hw =>
    s3 (m3 w hw)
  have hvq : ∀ w, v + (a : ℂ) ^ 2 * ((k (s (a * w)) - v) / a ^ 2) = k (s (a * w)) :=
    fun w => by rw [mul_div_cancel₀ _ hac2, add_sub_cancel]
  have hφq :
    ∀ w ∈ ball (0 : ℂ) (r / a),
      φ (v + (a : ℂ) ^ 2 * ((k (s (a * w)) - v) / a ^ 2)) = ψ (s (a * w)) :=
    fun w hw => by rw [hvq, hφk _ (bbD (m4 w hw))]
  have h0R : (0 : ℂ) ∈ ball (0 : ℂ) (r / a) := mem_ball_self (one_pos.trans hR)
  have b1R : ball (0 : ℂ) 1 ⊆ ball 0 (r / a) := ball_subset_ball hR.le
  refine
    ⟨⟨n1, n4, n3, s1, s3, s5, s6⟩,
      ⟨⟨hR, d2, ?_, ?_, fun w hw => ?_⟩, by linarith, fun w hw => ?_, ?_⟩, ?_, ?_, n6,
      fun w hw => ?_⟩
  · exact
      ((hkd.comp (s1.comp (by fun_prop) m3) fun w hw => bbD (m4 w hw)).sub_const
            v).div_const
        _
  · intro x hx y hy e
    exact
      mul_left_cancel₀ hac
        (s2 (m3 x hx) (m3 y hy)
          (hki (bbD (m4 x hx)) (bbD (m4 y hy))
            (sub_left_injective ((div_left_inj₀ hac2).1 e))))
  · rw [norm_div, hna, div_le_iff₀ ha2]
    exact (norm_sub_le _ _).trans (by linarith [hr _ (bbD (m4 w hw))])
  · rw [hφq w hw, ← c4 _ (n2 _ (m4 w hw)), s5 _ (m3 w hw), mul_pow]
  · rw [hφq 0 h0R, mul_zero, s4, h1.zero]
  · rintro _ ⟨t, ht, rfl⟩
    have b9 : ball (0 : ℂ) a ⊆ ball 0 a₂ := ball_subset_ball (b7.trans b8).le
    obtain ⟨u, hu, rfl⟩ :=
      cover ha0 ha₀ (s1.mono b9) (s2.mono b9) s4 (fun w hw => (s6 w (b9 hw)).trans e3) ht
    have hu' : u / a ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hu ⊢
      rwa [norm_div, norm_real, Real.norm_of_nonneg ha.le, div_lt_one ha]
    refine ⟨u / a, hu', ?_⟩
    dsimp only
    rw [hφq _ (b1R hu'), mul_div_cancel₀ _ hac]
  · rintro _ ⟨w, hw, rfl⟩
    dsimp only
    rw [hφq _ (b1R hw)]; exact mem_image_of_mem ψ (hbb (m4 w (b1R hw)))
  · have u1 := hkL _ (m4 w hw) _ (ball_subset_ball (by linarith) (mR w hw))
    have u2 := s6 _ (m3 w hw)
    have u3 :
      (k (s (a * w)) - v) / a ^ 2 - pr χ ψ id a 0 w =
        ((k (s (a * w)) - k (a * w)) - v) / a ^ 2 :=
      by simp only [pr, id, hk]; ring
    rw [u3, norm_div, hna, div_le_iff₀ ha2]
    refine (norm_sub_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left u2 l1'
    linarith

/-- a small function has a small Lipschitz constant on a smaller disk -/
lemma lip_small {E : ℂ → ℂ} {a a₃ a₁ δ : ℝ} (h : a₃ < a₁)
    (hE : DifferentiableOn ℂ E (ball 0 a₁)) (hb : ∀ t ∈ ball (0 : ℂ) a₁, ‖E t‖ ≤ δ)
    (hδ : δ ≤ a * ((a₁ - a₃) / 2)) {x y : ℂ} (hx : x ∈ ball (0 : ℂ) a₃)
    (hy : y ∈ ball (0 : ℂ) a₃) : ‖E y - E x‖ ≤ a * ‖y - x‖ :=
  (convex_ball (0 : ℂ) a₃).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (fun _ hz => hE.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball h.le hz)))
    (fun t ht =>
      (small_deriv h hE hb t ht).trans (by rw [div_le_iff₀ (by linarith)]; exact hδ))
    hx hy

/-- the source coordinate is a Lipschitz function of the map -/
theorem two_maps (F : Fr g₀ ψ φ χ V' V r₀ a₀ a r a₂ a₃ a₁ ρ) (S : Sm g₀ ψ χ V (ψ '' closedBall 0
    a₁) r₀ a₀ a r a₂ a₃ a₁ ρ η L₁ L₂ ε₁ ε₂ δ) {s s' : ℂ → ℂ}
    (X : So g₀ g ψ χ s (ψ '' closedBall 0 a₁) a₁ a₂ ε₁ ε₂ δ) (X' : So g₀ g' ψ χ s' (ψ ''
        closedBall 0 a₁) a₁ a₂ ε₁ ε₂ δ) {d : ℝ} (hd : ∀ z ∈ ψ '' closedBall 0 a₁,
        ‖g z - g' z‖ ≤ d) :
    ‖χ (g 0) - χ (g' 0)‖ ≤ L₂ * d ∧ ∀ w ∈ ball (0 : ℂ) (r / a), ‖pr χ ψ s a (χ (g 0))
        w - pr χ ψ s' a (χ (g' 0)) w‖ ≤ (L₁ * (4 * L₂ / r) + L₂) / a ^ 2 * d := by
  obtain ⟨h1, h2, hVo, hUV', c1, c3, c4, hr, h3, ha₀, ha0, b7, b8, b6, b4, b1, hr0, d1, d2⟩ := F
  obtain ⟨l1', hkL, e1, e2, e3, e4, j0, j2, j3, j4, j6, l0, l1, l2, -⟩ := S
  obtain ⟨n1, n2, n3, s1, s2, s3, s4⟩ := X
  obtain ⟨n1', n2', n3', s1', s2', s3', s4'⟩ := X'
  set Z := ψ '' closedBall 0 a₁ with hZ
  have ha : 0 < a := ha₀.trans ha0
  have hrp : 0 < r := ha.trans b7
  have ha2 : 0 < a ^ 2 := by positivity
  have hna : ‖(a : ℂ) ^ 2‖ = a ^ 2 := by rw [norm_pow, norm_real, Real.norm_of_nonneg ha.le]
  have mR : ∀ w ∈ ball (0 : ℂ) (r / a), (a : ℂ) * w ∈ ball (0 : ℂ) r := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢; rw [norm_mul, norm_real, Real.norm_of_nonneg ha.le]; rwa
        [lt_div_iff₀' ha] at hw
  have h0a : (0 : ℂ) ∈ closedBall (0 : ℂ) a₁ := mem_closedBall_self (by linarith)
  have h0Z : (0 : ℂ) ∈ Z := ⟨0, h0a, h1.zero⟩
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hd 0 h0Z)
  have hch : ∀ z ∈ Z, ‖χ (g z) - χ (g' z)‖ ≤ L₂ * d := fun z hz => ((l2 _ (mem_image_of_mem g₀
      hz)).2 _ (n1 z hz) _ (n1' z hz)).trans (mul_le_mul_of_nonneg_left (hd z hz) l1)
  have hvv := hch 0 h0Z
  -- the sources
  have hss : ∀ u ∈ closedBall (0 : ℂ) r, ‖s u - s' u‖ ≤ 4 * L₂ * d / r := fun u hu => by
    have hrc : closedBall (0 : ℂ) r ⊆ ball 0 a₂ := closedBall_subset_ball b8
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) r) (f :=
        fun u => s u - s' u) isBounded_ball (((s1.sub s1').mono hrc).diffContOnCl_ball subset_rfl)
        (fun z hz => ?_) (by rwa [closure_ball _ hrp.ne'])
    rw [frontier_ball _ hrp.ne', mem_sphere_zero_iff_norm] at hz
    have hz2 : z ∈ ball (0 : ℂ) a₂ := mem_ball_zero_iff.2 (by linarith)
    have i1 := s4 z hz2
    have i2 := s4' z hz2
    have k1 : s z ∈ ball (0 : ℂ) a₃ := mem_ball_zero_iff.2 (by
      have := norm_le_norm_add_norm_sub' (s z) z; linarith)
    have k2 : s' z ∈ ball (0 : ℂ) a₃ := mem_ball_zero_iff.2 (by
      have := norm_le_norm_add_norm_sub' (s' z) z; linarith)
    have hE := lip_small (a := r / 4) b4 (n2'.sub (differentiable_pow 2).differentiableOn)
        n3' j6 k2 k1
    have k3 : r ≤ ‖s z + s' z‖ := by
      have q1 : ‖(2 : ℂ) * z‖ = 2 * r := by rw [norm_mul, hz]; norm_num
      have q2 : (2 : ℂ) * z = (s z + s' z) - ((s z - z) + (s' z - z)) := by ring
      have q3 := norm_sub_le (s z + s' z) ((s z - z) + (s' z - z))
      rw [← q2, q1] at q3
      linarith [norm_add_le (s z - z) (s' z - z)]
    have k4 : ‖χ (g' (ψ (s z))) - χ (g' (ψ (s' z)))‖ ≤ 2 * (L₂ * d) := by
      have q1 := hch (ψ (s z)) (mem_image_of_mem ψ (ball_subset_closedBall (s2 hz2)))
      have q2 : χ (g' (ψ (s z))) - χ (g' (ψ (s' z))) = (χ (g 0) - χ (g' 0)) - (χ (g (ψ (s z)))
          - χ (g' (ψ (s z)))) := by rw [s3 z hz2, s3' z hz2]; ring
      rw [q2]; exact (norm_sub_le _ _).trans (by linarith)
    have k5 : ‖s z - s' z‖ * r ≤ 2 * (L₂ * d) + r / 4 * ‖s z - s' z‖ := by
      have q1 : (s z - s' z) * (s z + s' z) = (χ (g' (ψ (s z))) - χ (g' (ψ (s' z))))
          - ((χ (g' (ψ (s z))) - s z ^ 2) - (χ (g' (ψ (s' z))) - s' z ^ 2)) := by ring
      calc _ ≤ ‖s z - s' z‖ * ‖s z + s' z‖ := mul_le_mul_of_nonneg_left k3 (norm_nonneg _)
        _ = ‖(s z - s' z) * (s z + s' z)‖ := (norm_mul _ _).symm
        _ ≤ _ := by rw [q1]; exact (norm_sub_le _ _).trans (add_le_add k4 hE)
    rw [le_div_iff₀ hrp]
    have := mul_nonneg l1 hd0
    linarith
  refine ⟨hvv, fun w hw => ?_⟩
  have u1 := hkL _ (s2 (ball_subset_ball b8.le (mR w hw))) _ (s2' (ball_subset_ball b8.le (mR w
      hw)))
  have u2 := mul_le_mul_of_nonneg_left (hss _ (ball_subset_closedBall (mR w hw))) l1'
  have u3 : pr χ ψ s a (χ (g 0)) w - pr χ ψ s' a (χ (g' 0)) w = ((χ (ψ (s (a * w)))
      - χ (ψ (s' (a * w)))) - (χ (g 0) - χ (g' 0))) / (a : ℂ) ^ 2 := by simp only [pr]; ring
  rw [u3, norm_div, hna]
  calc _ ≤ (L₁ * (4 * L₂ * d / r) + L₂ * d) / a ^ 2 :=
      by gcongr; exact (norm_sub_le _ _).trans (add_le_add (u1.trans u2) hvv)
    _ = (L₁ * (4 * L₂ / r) + L₂) / a ^ 2 * d := by ring

end

/-- **the maps near `g₀` are pairs near a fixed pair, and the pair is a Lipschitz function of the
map** -/
theorem frame {g₀ : ℂ → ℂ} {V' V : Set ℂ} (hQ : QL g₀ V' V) :
    ∃ (φ χ p : ℂ → ℂ) (c₀ : ℂ) (a R ρ : ℝ) (Z N : Set ℂ), Unif φ V c₀ ∧ DifferentiableOn ℂ χ V ∧
        (∀ w ∈ ball (0 : ℂ) 1, χ (φ w) = w) ∧ (∀ z ∈ V, χ z ∈ ball (0 : ℂ) 1 ∧ φ (χ z) = z)
        ∧ 0 < a ∧ a < 1 ∧ Pair p R ρ ∧
      IsCompact Z ∧ IsPreconnected Z ∧ (0 : ℂ) ∈ Z ∧ Z ⊆ V' ∧ IsOpen N ∧ Kf g₀ V' ⊆ N ∧ N ⊆ Z ∧
      ∀ η > 0, ∃ ε > 0, ∃ L : ℝ, 0 ≤ L ∧ ∀ g g' : ℂ → ℂ, Cl g₀ g V' Z ε → Cl g₀ g' V' Z ε → ∀ d :
          ℝ, (∀ z ∈ Z, ‖g z - g' z‖ ≤ d) →
        ∃ (v v' : ℂ) (q q' : ℂ → ℂ), (Nr g φ χ a R ρ v q ∧ Nr g' φ χ a R ρ v' q')
            ∧ (N ⊆ Nr.W φ q a v ∧ N ⊆ Nr.W φ q' a v') ∧ (Nr.W φ q a v ⊆ Z ∧ Nr.W φ q' a v' ⊆ Z)
            ∧ (‖v‖ ≤ η ∧ ‖v'‖ ≤ η) ∧
          (∀ w ∈ ball (0 : ℂ) R, ‖q w - p w‖ ≤ η ∧ ‖q' w - p w‖ ≤ η) ∧ ‖v - v'‖ ≤ L * d ∧ ∀ w ∈
              ball (0 : ℂ) R, ‖q w - q' w‖ ≤ L * d := by
  have hVo : IsOpen V' := hQ.isOpen
  have hg₀ := hQ.diff
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, hUc, hUV⟩ := id hQ
  obtain ⟨χ, c1, c2, c3, c4⟩ := h2.exists_inv
  have hXo : IsOpen V := HC.isOpen_unif h2
  have mφ : MapsTo φ (ball 0 1) V := fun w hw => by rw [← h2.image]; exact mem_image_of_mem φ hw
  have mψ : MapsTo ψ (ball 0 1) V' := fun w hw => by rw [← h1.image]; exact mem_image_of_mem ψ hw
  have h0D : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hUV' : V' ⊆ V := subset_closure.trans hUV
  have h0U : (0 : ℂ) ∈ V' := by rw [← h1.zero]; exact mψ h0D
  have hχi : InjOn χ V := fun a ha b hb e => by rw [← c4 a ha, ← c4 b hb, e]
  -- the radii
  obtain ⟨x, hx, hxm⟩ := hUc.exists_isMaxOn ⟨0, subset_closure h0U⟩
      (continuous_norm.comp_continuousOn (c1.continuousOn.mono hUV))
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = ‖χ x‖ := ⟨_, rfl⟩
  have hr1 : r₀ < 1 := by rw [hr₀]; exact mem_ball_zero_iff.1 (c2 (hUV hx))
  have hr0 : 0 ≤ r₀ := by rw [hr₀]; exact norm_nonneg _
  have hr : ∀ t ∈ ball (0 : ℂ) 1, ‖χ (ψ t)‖ ≤ r₀ :=
    fun t ht => by rw [hr₀]; exact hxm (subset_closure (mψ ht))
  obtain ⟨a₀, ha₀, ha₀1, har⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ r₀ < a ^ 2 := by
    have h5 : Real.sqrt ((r₀ + 1) / 2) ^ 2 = (r₀ + 1) / 2 := Real.sq_sqrt (by linarith)
    have h6 : 0 < Real.sqrt ((r₀ + 1) / 2) := Real.sqrt_pos.2 (by linarith)
    exact ⟨_, h6, by nlinarith, by linarith⟩
  obtain ⟨a₁, b0, b1⟩ := exists_between ha₀1
  obtain ⟨a, ha0, b2⟩ := exists_between b0
  obtain ⟨a₃, b3, b4⟩ := exists_between b2
  obtain ⟨a₂, b5, b6⟩ := exists_between b3
  obtain ⟨r, b7, b8⟩ := exists_between b5
  have ha : 0 < a := ha₀.trans ha0
  have hrp : 0 < r := ha.trans b7
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hac2 : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hac
  have ha2 : 0 < a ^ 2 := by positivity
  have hna : ‖(a : ℂ) ^ 2‖ = a ^ 2 := by rw [norm_pow, norm_real, Real.norm_of_nonneg ha.le]
  have har' : r₀ < a ^ 2 := har.trans (by nlinarith)
  obtain ⟨ρ, d1, d2⟩ := exists_between ((div_lt_one ha2).2 har')
  rw [div_lt_iff₀ ha2] at d1
  have b1D : closedBall (0 : ℂ) a₁ ⊆ ball 0 1 := closedBall_subset_ball b1
  have bbD : ball (0 : ℂ) a₁ ⊆ ball 0 1 := ball_subset_ball b1.le
  have h01 : ball (0 : ℂ) a₀ ⊆ closedBall 0 a₁ := (ball_subset_ball b0.le).trans
      ball_subset_closedBall
  have hR : 1 < r / a := (one_lt_div ha).2 b7
  have mR : ∀ w ∈ ball (0 : ℂ) (r / a), (a : ℂ) * w ∈ ball (0 : ℂ) r := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢; rw [norm_mul, norm_real, Real.norm_of_nonneg ha.le]; rwa
        [lt_div_iff₀' ha] at hw
  -- the coordinate change
  set k : ℂ → ℂ := fun t => χ (ψ t) with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) := c1.comp h1.diff fun t ht => hUV' (mψ ht)
  have hki : InjOn k (ball 0 1) := fun x hx y hy e => h1.inj hx hy (hχi (hUV' (mψ hx))
      (hUV' (mψ hy)) e)
  have hφk : ∀ t ∈ ball (0 : ℂ) 1, φ (k t) = ψ t := fun t ht => c4 _ (hUV' (mψ ht))
  set L₁ : ℝ := 1 / ((1 - a₁) / 2) with hL₁
  have hL₁0 : 0 < L₁ := by rw [hL₁]; exact div_pos one_pos (by linarith)
  have hkL : ∀ x ∈ ball (0 : ℂ) a₁, ∀ y ∈ ball (0 : ℂ) a₁, ‖k x - k y‖ ≤ L₁ * ‖x - y‖ :=
      fun x hx y hy =>
    (convex_ball (0 : ℂ) a₁).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (fun z hz =>
        hkd.differentiableAt (isOpen_ball.mem_nhds (bbD hz))) (small_deriv b1 hkd fun t ht => (hr
        t ht).trans hr1.le) hy hx
  set p : ℂ → ℂ := pr χ ψ id a 0 with hp
  have hpw : p = fun w => k (a * w) / a ^ 2 := by funext w; simp only [hp, pr, id, sub_zero, hk]
  have hP : Pair p (r / a) ρ := by
    rw [hpw]
    have m : MapsTo (fun w : ℂ => (a : ℂ) * w) (ball 0 (r / a)) (ball 0 1) := fun w hw => bbD
        (ball_subset_ball (by linarith) (mR w hw))
    refine ⟨hR, d2, (hkd.comp (by fun_prop) m).div_const _, fun x hx y hy e => mul_left_cancel₀
        hac (hki (m hx) (m hy) ((div_left_inj₀ hac2).1 e)), fun w hw => ?_⟩
    rw [norm_div, hna, div_le_iff₀ ha2]; exact (hr _ (m hw)).trans d1.le
  set Z := ψ '' closedBall 0 a₁ with hZ
  have hZc : IsCompact Z := (isCompact_closedBall _ _).image_of_continuousOn
      (h1.diff.continuousOn.mono b1D)
  have hZV : Z ⊆ V' := by rintro _ ⟨t, ht, rfl⟩; exact mψ (b1D ht)
  have hKN : Kf g₀ V' ⊆ ψ '' ball 0 a₀ := fun z hz => by
    have h5 : z ∈ V' := hz 0
    rw [← h1.image] at h5
    obtain ⟨t, ht, rfl⟩ := h5
    refine ⟨t, mem_ball_zero_iff.2 ?_, rfl⟩
    have h6 : g₀ (ψ t) ∈ V' := hz 1
    rw [← h1.image] at h6
    obtain ⟨t', ht', e⟩ := h6
    have h7 := hr t' ht'
    rw [e, h3 t ht, c3 _ (HC.sq_mem_ball ht), norm_pow] at h7
    exact lt_of_pow_lt_pow_left₀ 2 ha₀.le (h7.trans_lt har)
  refine ⟨φ, χ, p, g₀ 0, a, r / a, ρ, Z, ψ '' ball 0 a₀, h2, c1, c3, fun z hz => ⟨c2 hz, c4 z hz⟩,
      ha, b2.trans b1, hP, hZc,
    (convex_closedBall (0 : ℂ) a₁).isPreconnected.image _ (h1.diff.continuousOn.mono b1D), ⟨0,
        mem_closedBall_self (by linarith), h1.zero⟩, hZV,
    IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) isOpen_ball (h1.diff.continuousOn.mono
        (h01.trans b1D)) (h1.inj.mono (h01.trans b1D)) rfl, hKN, image_mono h01, fun η hη => ?_⟩
  -- the small constants
  obtain ⟨ε₁, e0, e1, e2, e3, e4⟩ : ∃ ε₁ > 0, ε₁ ≤ r / 2 ∧ ε₁ ≤ a₃ - a₂ ∧ ε₁ ≤ (a - a₀)
      / 2 ∧ L₁ * ε₁ ≤ η * a ^ 2 / 2 := by
    refine ⟨min (r / 2) (min (a₃ - a₂) (min ((a - a₀) / 2) (η * a ^ 2 / 2 / L₁))),
        lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by positivity))),
        min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
    have := (min_le_right (r / 2) (min (a₃ - a₂) (min ((a - a₀) / 2) (η * a ^ 2 / 2 / L₁)))).trans
        ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀' hL₁0] at this
  obtain ⟨δ₁, i3, i4⟩ := root (ha.trans (b7.trans b8)) (b6.trans b4) e0
  obtain ⟨δ, j0, j1, j2, j3, j4, j5, j6⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ (1 - a ^ 2) / 2 ∧ δ ≤ ρ * a ^ 2 -
      r₀ ∧ δ ≤ η * a ^ 2 / 2 ∧ δ ≤ η ∧ δ ≤ r / 4 * ((a₁ - a₃) / 2) := by
    refine ⟨min δ₁ (min ((1 - a ^ 2) / 2) (min (ρ * a ^ 2 - r₀) (min (η * a ^ 2 / 2)
        (min η (r / 4 * ((a₁ - a₃) / 2)))))), lt_min i3 (lt_min (by nlinarith) (lt_min (by
        linarith) (lt_min (by positivity) (lt_min hη (mul_pos (by linarith) (by linarith)))))),
        ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  obtain ⟨ε₂, l0, L₂, l1, l2⟩ := lip_near hXo c1 (hZc.image_of_continuousOn (hg₀.continuousOn.mono
      hZV)) (by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; rw [h3 t (b1D ht)]; exact mφ (HC.sq_mem_ball (b1D ht)))
  have F : Fr g₀ ψ φ χ V' V r₀ a₀ a r a₂ a₃ a₁ ρ := ⟨h1, h2, hVo, hUV', c1, c3, c4, hr, h3, ha₀,
      ha0, b7, b8, b6, b4, b1, hr0, d1, d2⟩
  have S : Sm g₀ ψ χ V Z r₀ a₀ a r a₂ a₃ a₁ ρ η L₁ L₂ ε₁ ε₂ δ := ⟨hL₁0.le, hkL, e1, e2, e3, e4,
      j0, j2, j3, j4, j6, l0, l1, l2, fun P p1 p2 p3 => i4 P p1 p2 fun t ht => (p3 t ht).trans j1⟩
  refine ⟨min (ε₂ / 2) (δ / (L₂ + 1)), lt_min (half_pos l0) (by positivity), L₂ + (L₁ * (4 * L₂ /
      r) + L₂) / a ^ 2, by positivity, fun g g' C C' d hd => ?_⟩
  obtain ⟨s, X, N1, N2, N3, N4, N5⟩ := one_map F S C
  obtain ⟨s', X', N1', N2', N3', N4', N5'⟩ := one_map F S C'
  obtain ⟨t1, t2⟩ := two_maps F S X X' hd
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hd 0 ⟨0, mem_closedBall_self (by linarith), h1.zero⟩)
  have hL0 : 0 ≤ (L₁ * (4 * L₂ / r) + L₂) / a ^ 2 := by positivity
  exact ⟨_, _, _, _, ⟨N1, N1'⟩, ⟨N2, N2'⟩, ⟨N3, N3'⟩, ⟨N4.trans j5, N4'.trans j5⟩,
      fun w hw => ⟨N5 w hw, N5' w hw⟩, t1.trans (mul_le_mul_of_nonneg_right (by linarith) hd0),
      fun w hw => (t2 w hw).trans (mul_le_mul_of_nonneg_right (by linarith) hd0)⟩

end MLC.Dh
