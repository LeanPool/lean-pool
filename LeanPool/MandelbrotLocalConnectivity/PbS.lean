/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbR
public import LeanPool.MandelbrotLocalConnectivity.MilSJ

/-! # Tools for the pull-back argument (`Tun.PullBack`), VI: the index in the sector

Proof: `notes-review/PullBack-proof.md`, 4.1 (e), (f). `kp s = Ω s - L (Φ s)`, a function with
values in `2πiℤ` for `Φ s ∈ SBar`; `Ω` and `L` are logarithms of `Φ - y` in the strip and of `z -
y` on `SBar`.
* `exists_kap`: it can be normalized to be `0` between the cones at `0` and `2πi`;
* `rays_diff`: it is less by `2πi` on the lift `σ'` of the ray `t'` than on the lift `σ` of the
  ray `t`. Here the orientation is used;
* `rays_val`: **`kp = 0` on `σ`, `kp = -2πi` on `σ'`**;
* `kp_bound`: `|Im s - Im kp s|` is bounded. -/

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

/-- the region between the cones at `0` and `2πi` -/
def Dl (C δ : ℝ) : Set ℂ := St δ ∩ ({s | C * s.re < s.im} ∩ {s | s.im < 2 * π - C * s.re})

lemma dl_conn (C δ : ℝ) : IsPreconnected (Dl C δ) :=
  by
  refine
    Convex.isPreconnected
      ((Str.St_convex δ).inter
        (Convex.inter (fun a ha b hb p q hp hq hpq => ?_) fun a ha b hb p q hp hq hpq =>
          ?_))
  · simp only [mem_ofPred_eq] at ha hb ⊢
    simp only [add_re, add_im, real_smul, re_ofReal_mul, im_ofReal_mul]
    rcases hp.eq_or_lt with rfl | hp
    · rw [zero_add] at hpq; subst hpq; linarith
    · nlinarith [mul_lt_mul_of_pos_left ha hp, mul_le_mul_of_nonneg_left hb.le hq]
  · simp only [mem_ofPred_eq] at ha hb ⊢
    simp only [add_re, add_im, real_smul, re_ofReal_mul, im_ofReal_mul]
    have e : 2 * π = p * (2 * π) + q * (2 * π) := by rw [← add_mul, hpq, one_mul]
    rcases hp.eq_or_lt with rfl | hp
    · rw [zero_add] at hpq; subst hpq; linarith
    · nlinarith [mul_lt_mul_of_pos_left ha hp, mul_le_mul_of_nonneg_left hb.le hq]

/-- the index in the sector -/
def kp (Ω L Φ : ℂ → ℂ) (s : ℂ) : ℂ := Ω s - L (Φ s)

/-- the logarithms `Ω`, `L`, normalized -/
structure Kap (c : ℂ) (y : ℂ) (t t' : ℝ) (Φ : ℂ → ℂ) (ε : ℝ) (Ω L : ℂ → ℂ) (C δ : ℝ) : Prop where
  C0 : 0 < C
  δ0 : 0 < δ
  δε : δ ≤ ε / 2
  Cδ : C * δ < 1
  oc : ContinuousOn Ω (St ε)
  oe : ∀ s ∈ St ε, exp (Ω s) = Φ s - y
  op : ∀ s ∈ St ε, Ω (s + 2 * π * I) = Ω s + 2 * π * I
  lc : ContinuousOn L (closure (Sec (Rb c) y t t') \ {y})
  le : ∀ z ∈ closure (Sec (Rb c) y t t') \ {y}, exp (L z) = z - y
  cone : ∀ s ∈ St δ, Φ s ∉ Sec (Rb c) y t t' → ∃ m : ℤ, ‖s - 2 * π * I * m‖ ≤ C * s.re
  dl : ∀ s ∈ Dl C δ, Φ s ∈ Sec (Rb c) y t t' ∧ kp Ω L Φ s = 0

/-- the lift of a ray -/
structure Lft (c : ℂ) (n : ℕ) (Φ : ℂ → ℂ) (ε θ : ℝ) (σ : ℝ → ℂ) (u₀ C : ℝ) : Prop where
  u0 : 0 < u₀
  cont : ContinuousOn σ (Ioo 0 u₀)
  st : ∀ u ∈ Ioo 0 u₀, σ u ∈ St (ε / 2)
  eq : ∀ u ∈ Ioo 0 u₀, Φ (σ u) = Rb c θ u
  cone : ∀ u ∈ Ioo 0 u₀, ‖σ u‖ ≤ C * (σ u).re
  dbl : ∀ u, 0 < u → 2 ^ n * u < u₀ → 2 * σ u = σ (2 ^ n * u)
  small : ∀ δ > 0, ∃ u₁ > 0, ∀ u, 0 < u → u < u₁ → (σ u).re < δ

lemma abs_int {m : ℤ} {a : ℝ} (h1 : |a| < 1) (h2 : |a + 2 * π * m| ≤ π) : m = 0 := by
  have hp := Real.pi_gt_three
  obtain ⟨h3, h4⟩ := abs_lt.1 h1; obtain ⟨h5, h6⟩ := abs_le.1 h2
  refine int_abs ?_ ?_
  · by_contra! h; nlinarith
  · by_contra! h; nlinarith

namespace Ctx
variable {n : ℕ} {t t' ε : ℝ} {c y y' : ℂ} {K N : Set ℂ} {Φ b : ℂ → ℂ}
  (X : Ctx c n y t t' y' K Φ b ε N)
include X

/-- the points of the strip over the closed sector -/
lemma over_ne {s : ℂ} (hs : s ∈ St ε) : Φ s ≠ y ∧ Φ s ≠ y' :=
  ⟨fun e => (X.Z.mem s hs).2 (e ▸ X.hy), fun e => (X.Z.mem s hs).2 (e ▸ X.hy')⟩

lemma kp_cont {Ω L : ℂ → ℂ} (oc : ContinuousOn Ω (St ε))
    (lc : ContinuousOn L (closure (Sec (Rb c) y t t') \ { y })) :
    ContinuousOn (kp Ω L Φ) (St ε ∩ Φ ⁻¹' closure (Sec (Rb c) y t t')) :=
  (oc.mono inter_subset_left).sub
    (lc.comp (X.Z.cont.mono inter_subset_left) fun _ hs => ⟨hs.2, (X.over_ne hs.1).1⟩)

lemma kp_exp {Ω L : ℂ → ℂ} (oe : ∀ s ∈ St ε, exp (Ω s) = Φ s - y)
    (le : ∀ z ∈ closure (Sec (Rb c) y t t') \ { y }, exp (L z) = z - y) {s : ℂ}
    (hs : s ∈ St ε) (h : Φ s ∈ closure (Sec (Rb c) y t t')) : exp (kp Ω L Φ s) = 1 := by
  rw [kp, exp_sub, oe s hs, le _ ⟨h, (X.over_ne hs).1⟩, div_self]; rw [← oe s hs];
  exact exp_ne_zero _

lemma kp_shift {Ω L : ℂ → ℂ} (op : ∀ s ∈ St ε, Ω (s + 2 * π * I) = Ω s + 2 * π * I) {s : ℂ}
    (hs : s ∈ St ε) (m : ℤ) : kp Ω L Φ (s + 2 * π * I * m) = kp Ω L Φ s + 2 * π * I * m :=
  by rw [kp, kp, shift_int op m s hs, X.per hs]; ring

theorem exists_kap : ∃ (Ω L : ℂ → ℂ) (C δ : ℝ), Kap c y t t' Φ ε Ω L C δ :=
  by
  obtain ⟨Ω, o1, o2, o3⟩ := X.Z.log y X.hy
  obtain ⟨L, l1, l2⟩ := log_S X.A
  obtain ⟨C, hC, δ₀, hδ₀, h1⟩ := X.off_cone
  have hε := X.Z.pos
  set δ := min (min δ₀ (ε / 2)) (1 / (2 * C)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hCδ : C * δ < 1 := by
    calc
      C * δ ≤ C * (1 / (2 * C)) := by gcongr; exact min_le_right _ _
      _ < 1 := by field_simp; norm_num
  have hp := Real.pi_gt_three
  have h2 : ∀ s ∈ Dl C δ, Φ s ∈ Sec (Rb c) y t t' := fun s hs =>
    by
    by_contra h
    obtain ⟨m, hm⟩ := h1 s (St_mono ((min_le_left _ _).trans (min_le_left _ _)) hs.1) h
    have h3 := (abs_im_le_norm _).trans hm
    have e : (s - 2 * π * I * m).im = s.im - 2 * π * m := by simp
    rw [e] at h3
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    have h6 := hs.2.1; have h7 := hs.2.2
    simp only [mem_ofPred_eq] at h6 h7
    have h8 : (0 : ℝ) < m := by by_contra! h8; nlinarith
    have h9 : (m : ℝ) < 1 := by by_contra! h9; nlinarith
    have h8 : (0 : ℤ) < m := by exact_mod_cast h8
    have h9 : m < (1 : ℤ) := by exact_mod_cast h9
    omega
      -- the base point
  set q : ℂ := (δ / 2 : ℝ) + π * I with hq
  have hqD : q ∈ Dl C δ := by
    have hsmall : C * (δ / 2) < 1 := by nlinarith
    have hre : q.re = δ / 2 := by simp [hq]
    have him : q.im = π := by simp [hq]
    change (0 < q.re ∧ q.re < δ) ∧ C * q.re < q.im ∧ q.im < 2 * π - C * q.re
    rw [hre, him]
    exact ⟨⟨half_pos hδ0, half_lt_self hδ0⟩, by linarith [Real.pi_gt_three],
      by linarith [Real.pi_gt_three]⟩
  have hDε : Dl C δ ⊆ St ε := fun _ hs => St_mono (by linarith) hs.1
  have h3 : ∀ s ∈ Dl C δ, kp Ω L Φ s = kp Ω L Φ q := fun s hs =>
    const_on (dl_conn C δ)
      ((X.kp_cont o1 l1).mono fun s hs => ⟨hDε hs, subset_closure (h2 s hs)⟩)
      (fun s hs => X.kp_exp o2 l2 (hDε hs) (subset_closure (h2 s hs))) hs hqD
  refine
    ⟨Ω, fun z => L z + kp Ω L Φ q, C, δ, hC, hδ0, hδε, hCδ, o1, o2, o3,
      l1.add continuousOn_const, fun z hz => ?_, fun s hs =>
      h1 s (St_mono ((min_le_left _ _).trans (min_le_left _ _)) hs), fun s hs =>
      ⟨h2 s hs, ?_⟩⟩
  · rw [exp_add, X.kp_exp o2 l2 (hDε hqD) (subset_closure (h2 q hqD)), mul_one, l2 z hz]
  · have := h3 s hs
    rw [← sub_eq_zero] at this
    rw [← this]; simp only [kp]; ring

theorem exists_lft {θ : ℝ} (hθ : ∃ m : ℤ, 2 ^ n * θ = θ + m) (hl : Ld (Rb c) θ y) :
    ∃ σ u₀ C, Lft c n Φ ε θ σ u₀ C :=
  by
  obtain ⟨m, hm⟩ := hθ
  obtain ⟨σ, u₀, C, h0, h1, h2, h3, h4⟩ := X.lift_ray hm hl
  exact
    ⟨σ, u₀, C, h0, h1, fun u hu => (h2 u hu).1, fun u hu => (h2 u hu).2.1, fun u hu =>
      (h2 u hu).2.2, h3, h4⟩

/-! ## The difference of the logarithms of `z - y'` and `z - y` -/

/-- the points `R(θ,u)`, `θ ∈ [a, b]` -/
lemma arc_facts {a b' u : ℝ} (hu : 0 < u) :
    IsCompact ((fun θ => Rb c θ u) '' Icc a b') ∧
      Disjoint K ((fun θ => Rb c θ u) '' Icc a b') ∧ Continuous fun θ => Rb c θ u :=
  by
  have h1 : Continuous fun θ => Rb c θ u :=
    X.A.X.cont.comp_continuous (f := fun θ : ℝ => (θ, u)) (by fun_prop) fun θ =>
      ⟨mem_univ _, hu⟩
  refine ⟨isCompact_Icc.image h1, disjoint_left.2 ?_, h1⟩
  rintro _ h ⟨θ, -, rfl⟩; exact X.A.X.esc θ u hu (X.fil h)

/-- **`Ω' - Ω` between two points of the strip can be read off in the plane.** -/
theorem lam {Ω Ω' : ℂ → ℂ} (o1 : ContinuousOn Ω (St ε))
    (o2 : ∀ s ∈ St ε, exp (Ω s) = Φ s - y) (o1' : ContinuousOn Ω' (St ε))
    (o2' : ∀ s ∈ St ε, exp (Ω' s) = Φ s - y') {T : Set ℂ} (hT : IsCompact T)
    (hTK : Disjoint K T) {s s' : ℂ} (hs : s ∈ St ε) (hs' : s' ∈ St ε) :
    ∃ l : ℂ → ℂ,
      ContinuousOn l T ∧
        (∀ z ∈ T, exp (l z) = (z - y') / (z - y)) ∧
          l (Φ s') - l (Φ s) = (Ω' s' - Ω s') - (Ω' s - Ω s) :=
  by
  have h1 : segment ℝ s s' ⊆ St ε := (Str.St_convex ε).segment_subset hs hs'
  have h2 : IsCompact (segment ℝ s s') := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (by fun_prop)
  have h3 : IsCompact (Φ '' segment ℝ s s') := h2.image_of_continuousOn (X.Z.cont.mono h1)
  obtain ⟨l, l1, l2⟩ :=
    log_of_joined (F := Φ '' segment ℝ s s' ∪ T) (h3.union hT).isClosed X.conn
      (disjoint_union_right.2
        ⟨disjoint_left.2 (by rintro _ h ⟨x, hx, rfl⟩; exact (X.Z.mem x (h1 hx)).2 h), hTK⟩)
      X.hy' X.hy
  refine ⟨l, l1.mono subset_union_right, fun z hz => l2 z (Or.inr hz), ?_⟩
  exact
    (ArmLoop.log_unique (convex_segment s s').isPreconnected (L₁ := fun x => Ω' x - Ω x)
        (L₂ := fun x => l (Φ x)) ((o1'.mono h1).sub (o1.mono h1))
        (l1.comp (X.Z.cont.mono h1) fun x hx => Or.inl ⟨x, hx, rfl⟩)
        (fun x hx => by
          rw [exp_sub, o2' x (h1 hx), o2 x (h1 hx), l2 _ (Or.inl ⟨x, hx, rfl⟩)])
        (left_mem_segment ℝ s s') (right_mem_segment ℝ s s')).symm

/-- the points of the rays with angles in `[t, t']` are in the closed sector -/
lemma icc_clos {θ u : ℝ} (hθ : θ ∈ Icc t t') (hu : 0 < u) :
    Rb c θ u ∈ closure (Sec (Rb c) y t t') :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num X.A
  have h1 : Continuous fun θ => Rb c θ u := (X.arc_facts (a := 0) (b' := 0) hu).2.2
  have h2 : MapsTo (fun θ => Rb c θ u) (Ioo t t') (Sec (Rb c) y t t') := fun x hx =>
    X.A.X.mem_sec X.A.C.mem n2 (by linarith) hx hu
  have h3 := map_mem_closure (x := θ) h1 (by rw [closure_Ioo n2.ne]; exact hθ) h2
  exact h3

/-- **`kp` is less by `2πi` on the ray `t'` than on the ray `t`.** -/
theorem rays_diff {Ω L : ℂ → ℂ} {C δ : ℝ} (k : Kap c y t t' Φ ε Ω L C δ) {σ σ' : ℝ → ℂ}
    {u₀ u₀' C₀ C₀' : ℝ} (S : Lft c n Φ ε t σ u₀ C₀) (S' : Lft c n Φ ε t' σ' u₀' C₀') :
    ∃ u₁ > 0, ∀ u, 0 < u → u < u₁ → kp Ω L Φ (σ' u) = kp Ω L Φ (σ u) - 2 * π * I :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num X.A
  have hε := X.Z.pos
  obtain ⟨Ω', l, ρ, hρ, -, l1, l2, o1, o2, o3, o4⟩ := X.index
  have hGy' : Gr c y' = 0 := X.A.X.gK _ (X.fil X.hy')
  obtain ⟨Λ₀, m1, m2⟩ := Str.ext_log X.hc hGy'
  have m3 : ∀ w : ℂ, 0 < w.re → exp (w + Λ₀ (exp w)) = Str.X c w - y' := fun w hw => by
    rw [exp_add, Str.X, m2 _ (Str.one_lt_exp hw)]
  have hj :=
    jump X.A X.hc (Λ := fun w => w + Λ₀ (exp w))
      (continuousOn_id.add (m1.comp (by fun_prop) fun w hw => Str.one_lt_exp hw)) m3
      fun w hw => by rw [exp_periodic]; ring
  obtain ⟨d, hd, e1⟩ := o4 (max C₀ C₀')
  obtain ⟨v, hv, e2⟩ := S.small d hd
  obtain ⟨v', hv', e2'⟩ := S'.small d hd
  have hly : ContinuousAt l y := l1.continuousAt (ball_mem_nhds y hρ)
  have hlim := ((hly.tendsto.comp X.A.C.land').sub (hly.tendsto.comp X.A.C.land)).sub hj
  rw [sub_self, zero_sub] at hlim
  have h1 :
    ∀ᶠ u : ℝ in 𝓝[>] 0,
      dist
          (l (Rb c t' u) - l (Rb c t u) -
            ((u + 2 * π * I * t' + Λ₀ (exp (u + 2 * π * I * t'))) -
              (u + 2 * π * I * t + Λ₀ (exp (u + 2 * π * I * t)))))
          (-(2 * π * I)) <
        2 * π :=
    hlim.eventually (ball_mem_nhds _ (by positivity))
  obtain ⟨v₁, hv₁, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  refine ⟨min (min v v') (min (min u₀ u₀') v₁),
    lt_min (lt_min hv hv') (lt_min (lt_min S.u0 S'.u0) hv₁), fun u hu hu' => ?_⟩
  rw [lt_min_iff, lt_min_iff, lt_min_iff, lt_min_iff] at hu'
  obtain ⟨⟨g1, g2⟩, ⟨g3, g4⟩, g5⟩ := hu'
  have h3 := h2 ⟨hu, g5⟩
  rw [mem_ofPred_eq] at h3
  have i1 := S.st u ⟨hu, g3⟩; have i2 := S'.st u ⟨hu, g4⟩
  have j1 : σ u ∈ St ε := St_mono (by linarith) i1;
  have j2 : σ' u ∈ St ε := St_mono (by linarith) i2
  have k1 :=
    (e1 (σ u)
          ⟨⟨i1.1, e2 u hu g1⟩,
            (S.cone u ⟨hu, g3⟩).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) i1.1.le)⟩).2.2
  have k2 :=
    (e1 (σ' u)
          ⟨⟨i2.1, e2' u hu g2⟩,
            (S'.cone u ⟨hu, g4⟩).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) i2.1.le)⟩).2.2
  rw [S.eq u ⟨hu, g3⟩] at k1; rw [S'.eq u ⟨hu, g4⟩] at k2
  obtain ⟨T1, T2, T3⟩ := X.arc_facts (a := t) (b' := t') hu
  obtain ⟨lm, q1, q2, q3⟩ := X.lam k.oc k.oe o1 o2 T1 T2 j1 j2
  rw [S.eq u ⟨hu, g3⟩, S'.eq u ⟨hu, g4⟩] at q3
  have hne : ∀ θ : ℝ, Rb c θ u ≠ y := fun θ => X.A.X.ray_ne X.A.C.mem θ u hu
  have q4 :=
    ArmLoop.log_unique (isPreconnected_Icc (a := t) (b := t')) (L₁ := fun θ : ℝ =>
      L (Rb c θ u) + lm (Rb c θ u)) (L₂ := fun θ : ℝ =>
      ((u + 2 * π * I * θ : ℂ) + Λ₀ (exp (u + 2 * π * I * θ))))
      ((k.lc.comp T3.continuousOn fun θ hθ => ⟨X.icc_clos hθ hu, hne θ⟩).add
        (q1.comp T3.continuousOn fun θ hθ => ⟨θ, hθ, rfl⟩))
      ((by fun_prop : Continuous fun θ : ℝ => (u + 2 * π * I * θ : ℂ)).continuousOn.add
        (m1.comp (by fun_prop) fun θ _ => Str.one_lt_exp (by simpa using hu)))
      (fun θ hθ => by
        rw [exp_add, k.le _ ⟨X.icc_clos hθ hu, hne θ⟩, q2 _ ⟨θ, hθ, rfl⟩,
          m3 _ (by simpa using hu), ← rb_X X.hc _ hu,
          mul_div_cancel₀ _ (sub_ne_zero.2 (hne θ))])
      (left_mem_Icc.2 n2.le) (right_mem_Icc.2 n2.le)
  have c1 : Rb c t u ∈ closure (Sec (Rb c) y t t') := X.icc_clos (left_mem_Icc.2 n2.le) hu
  have c2 : Rb c t' u ∈ closure (Sec (Rb c) y t t') := X.icc_clos (right_mem_Icc.2 n2.le) hu
  have x1 := X.kp_exp k.oe k.le j1 (by rw [S.eq u ⟨hu, g3⟩]; exact c1)
  have x2 := X.kp_exp k.oe k.le j2 (by rw [S'.eq u ⟨hu, g4⟩]; exact c2)
  have e :
    kp Ω L Φ (σ' u) - kp Ω L Φ (σ u) =
      l (Rb c t' u) - l (Rb c t u) -
        ((u + 2 * π * I * t' + Λ₀ (exp (u + 2 * π * I * t'))) -
          (u + 2 * π * I * t + Λ₀ (exp (u + 2 * π * I * t)))) :=
    by
    rw [kp, kp, S.eq u ⟨hu, g3⟩, S'.eq u ⟨hu, g4⟩]
    rw [k1, k2] at q3
    linear_combination q3 - q4
  by_contra hcon
  have h5 :=
    ArmLoop.two_pi_le (z := kp Ω L Φ (σ' u) - kp Ω L Φ (σ u) + 2 * π * I)
      (by rw [exp_add, exp_sub, x1, x2, exp_two_pi_mul_I]; norm_num) fun h =>
      hcon (by linear_combination h)
  rw [← e, dist_eq_norm, sub_neg_eq_add] at h3
  linarith

/-- **the first exit** from the sector along a path in the strip -/
theorem exit {Ω L : ℂ → ℂ} {C δ : ℝ} (k : Kap c y t t' Φ ε Ω L C δ) {γ : ℝ → ℂ}
    (hγ : Continuous γ) (hγS : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ St ε)
    (h0 : Φ (γ 0) ∈ closure (Sec (Rb c) y t t')) :
    ((∀ τ ∈ Icc (0 : ℝ) 1, Φ (γ τ) ∈ Sec (Rb c) y t t') ∧ kp Ω L Φ (γ 1) = kp Ω L Φ (γ 0)) ∨
      ∃ τ ∈ Icc (0 : ℝ) 1,
        Φ (γ τ) ∈ ry (Rb c) y t ∪ ry (Rb c) y t' ∧ kp Ω L Φ (γ τ) = kp Ω L Φ (γ 0) :=
  by
  have key :
    ∀ τ ∈ Icc (0 : ℝ) 1,
      (∀ x ∈ Icc 0 τ, Φ (γ x) ∈ closure (Sec (Rb c) y t t')) →
        kp Ω L Φ (γ τ) = kp Ω L Φ (γ 0) :=
    fun τ hτ h =>
    by
    have h1 : ∀ x ∈ Icc 0 τ, γ x ∈ St ε := fun x hx => hγS x ⟨hx.1, hx.2.trans hτ.2⟩
    exact
      const_on (isPreconnected_Icc (a := 0) (b := τ)) (F := fun x => kp Ω L Φ (γ x))
        ((X.kp_cont k.oc k.lc).comp hγ.continuousOn fun x hx => ⟨h1 x hx, h x hx⟩)
        (fun x hx => X.kp_exp k.oe k.le (h1 x hx) (h x hx)) (right_mem_Icc.2 hτ.1)
        (left_mem_Icc.2 hτ.1)
  have hc : ContinuousOn (fun τ => Φ (γ τ)) (Icc 0 1) := X.Z.cont.comp hγ.continuousOn hγS
  by_cases h : ∀ τ ∈ Icc (0 : ℝ) 1, Φ (γ τ) ∈ Sec (Rb c) y t t'
  · exact
      Or.inl ⟨h, key 1 (right_mem_Icc.2 zero_le_one) fun x hx => subset_closure (h x hx)⟩
  · push Not at h
    set T := Icc (0 : ℝ) 1 ∩ (fun τ => Φ (γ τ)) ⁻¹' (Sec (Rb c) y t t')ᶜ with hT
    have hTc : IsCompact T :=
      isCompact_Icc.of_isClosed_subset
        (hc.preimage_isClosed_of_isClosed isClosed_Icc X.A.secO.isClosed_compl)
        inter_subset_left
    obtain ⟨τ, hτ, hmin⟩ :=
      hTc.exists_isLeast (by obtain ⟨τ, h1, h2⟩ := h; exact ⟨τ, h1, h2⟩)
    have h1 : ∀ x ∈ Ico 0 τ, Φ (γ x) ∈ Sec (Rb c) y t t' := fun x hx => by
      by_contra h2
      exact absurd (hmin ⟨⟨hx.1, hx.2.le.trans hτ.1.2⟩, h2⟩) (not_le.2 hx.2)
    have h2 : Φ (γ τ) ∈ closure (Sec (Rb c) y t t') :=
      by
      rcases hτ.1.1.eq_or_lt with h3 | h3
      · rw [← h3]; exact h0
      · have h4 : ContinuousWithinAt (fun τ => Φ (γ τ)) (Ico 0 τ) τ :=
          (hc τ hτ.1).mono fun x hx => ⟨hx.1, hx.2.le.trans hτ.1.2⟩
        exact h4.mem_closure (by rw [closure_Ico h3.ne]; exact right_mem_Icc.2 h3.le) h1
    refine Or.inr ⟨τ, hτ.1, (X.A.clos h2).resolve_left hτ.2, key τ hτ.1 fun x hx => ?_⟩
    rcases hx.2.eq_or_lt with h3 | h3
    · rw [h3]; exact h2
    · exact subset_closure (h1 x ⟨hx.1, h3⟩)

lemma kp_lft {Ω L : ℂ → ℂ} {C δ : ℝ} (k : Kap c y t t' Φ ε Ω L C δ) {θ u₀ C₀ : ℝ}
    (hθ : θ ∈ Icc t t') {σ : ℝ → ℂ} (S : Lft c n Φ ε θ σ u₀ C₀) {u v : ℝ}
    (hu : u ∈ Ioo 0 u₀) (hv : v ∈ Ioo 0 u₀) : kp Ω L Φ (σ u) = kp Ω L Φ (σ v) :=
  by
  have h1 : ∀ x ∈ Ioo 0 u₀, σ x ∈ St ε ∧ Φ (σ x) ∈ closure (Sec (Rb c) y t t') :=
    fun x hx => ⟨St_mono (by linarith [X.Z.pos]) (S.st x hx), by
      rw [S.eq x hx]
      exact X.icc_clos hθ hx.1⟩
  exact
    const_on isPreconnected_Ioo (F := fun x => kp Ω L Φ (σ x))
      ((X.kp_cont k.oc k.lc).comp S.cont fun x hx => h1 x hx)
      (fun x hx => X.kp_exp k.oe k.le (h1 x hx).1 (h1 x hx).2) hu hv

/-- the points of the strip over a ray -/
lemma over_lft {θ u₀ C₀ : ℝ} {σ : ℝ → ℂ} (S : Lft c n Φ ε θ σ u₀ C₀) {s : ℂ} (hs : s ∈ St ε)
    {u : ℝ} (hu : u ∈ Ioo 0 u₀) (h : Φ s = Rb c θ u) :
    ∃ m : ℤ, s = σ u + 2 * π * I * m ∧ |(σ u).im| ≤ C₀ * s.re :=
  by
  obtain ⟨m, hm⟩ :=
    X.ovr (St_mono (by linarith [X.Z.pos]) (S.st u hu)) hs ((S.eq u hu).trans h.symm)
  refine ⟨m, hm, ?_⟩
  have e : s.re = (σ u).re := by rw [hm]; simp
  rw [e]; exact (abs_im_le_norm _).trans (S.cone u hu)

/-- the points of the strip over the pair -/
lemma over_pair {σ σ' : ℝ → ℂ} {u₀ u₀' C₀ C₀' : ℝ} (S : Lft c n Φ ε t σ u₀ C₀)
    (S' : Lft c n Φ ε t' σ' u₀' C₀') {s : ℂ} (hs : s ∈ St ε) (hG : Gr c (Φ s) < min u₀ u₀')
    (h : Φ s ∈ ry (Rb c) y t ∪ ry (Rb c) y t') :
    (∃ u ∈ Ioo 0 u₀, ∃ m : ℤ, s = σ u + 2 * π * I * m ∧ |(σ u).im| ≤ max C₀ C₀' * s.re) ∨
      ∃ u ∈ Ioo 0 u₀',
        ∃ m : ℤ, s = σ' u + 2 * π * I * m ∧ |(σ' u).im| ≤ max C₀ C₀' * s.re :=
  by
  obtain ⟨u, hu, h1, h2⟩ := X.on_pair hs h
  rw [h1, lt_min_iff] at hG
  rcases h2 with h2 | h2
  · obtain ⟨m, h3, h4⟩ := X.over_lft S hs ⟨hu, hG.1⟩ h2
    exact
      Or.inl
        ⟨u, ⟨hu, hG.1⟩, m, h3,
          h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.1.le)⟩
  · obtain ⟨m, h3, h4⟩ := X.over_lft S' hs ⟨hu, hG.2⟩ h2
    exact
      Or.inr
        ⟨u, ⟨hu, hG.2⟩, m, h3,
          h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.1.le)⟩

/-- **The values of the index on the pair.** -/
theorem rays_val {Ω L : ℂ → ℂ} {C δ : ℝ} (k : Kap c y t t' Φ ε Ω L C δ) {σ σ' : ℝ → ℂ}
    {u₀ u₀' C₀ C₀' : ℝ} (S : Lft c n Φ ε t σ u₀ C₀) (S' : Lft c n Φ ε t' σ' u₀' C₀') :
    (∀ u ∈ Ioo 0 u₀, kp Ω L Φ (σ u) = 0) ∧ ∀ u ∈ Ioo 0 u₀', kp Ω L Φ (σ' u) = -(2 * π * I) := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := num X.A
  have hε := X.Z.pos
  have hu₀ := S.u0; have hu₀' := S'.u0
  have hp := Real.pi_gt_three
  have hδ := k.δ0; have hδε := k.δε; have hC := k.C0
  have tl : t ∈ Icc t t' := left_mem_Icc.2 n2.le
  have tr : t' ∈ Icc t t' := right_mem_Icc.2 n2.le
  obtain ⟨u₁, hu₁, h1⟩ := X.rays_diff k S S'
  obtain ⟨d, hd, h2⟩ := X.pot (lt_min hu₀ hu₀')
  set B := max C₀ C₀' with hB
  obtain ⟨x, hx0, hxδ, hxd, hxB⟩ : ∃ x : ℝ, 0 < x ∧ x < δ ∧ x < d ∧ B * x < 1 := by
    refine ⟨min (min δ d) (1 / max B 1) / 2, by positivity, ?_, ?_, ?_⟩
    · have := (min_le_left (min δ d) (1 / max B 1)).trans (min_le_left _ _); have : 0 < min (min δ
        d) (1 / max B 1) := by positivity
      linarith
    · have := (min_le_left (min δ d) (1 / max B 1)).trans (min_le_right _ _); have : 0 < min (min
        δ d) (1 / max B 1) := by positivity
      linarith
    · have h3 : min (min δ d) (1 / max B 1) ≤ 1 / max B 1 := min_le_right _ _
      have h4 : (0 : ℝ) < max B 1 := by positivity
      have h5 : 0 < min (min δ d) (1 / max B 1) := by positivity
      calc B * (min (min δ d) (1 / max B 1) / 2) ≤ max B 1 * (min (min δ d) (1 / max B 1) / 2) :=
          by gcongr; exact le_max_left _ _
        _ ≤ max B 1 * (1 / max B 1 / 2) := by gcongr
        _ < 1 := by field_simp; norm_num
  -- the common value on each ray
  set v := min u₁ (min u₀ u₀') / 2 with hv
  have hv0 : 0 < min u₁ (min u₀ u₀') := by positivity
  have hv1 : v < u₁ := by have := min_le_left u₁ (min u₀ u₀'); linarith
  have hv2 : v ∈ Ioo 0 u₀ := ⟨by positivity, by
    have hle := (min_le_right u₁ (min u₀ u₀')).trans (min_le_left _ _)
    linarith⟩
  have hv3 : v ∈ Ioo 0 u₀' := ⟨by positivity, by
    have hle := (min_le_right u₁ (min u₀ u₀')).trans (min_le_right _ _)
    linarith⟩
  have hdiff := h1 v hv2.1 hv1
  -- the exit along a vertical segment
  have hex : ∀ γ : ℝ → ℂ, Continuous γ → (∀ τ ∈ Icc (0 : ℝ) 1, (γ τ).re = x ∧ |(γ τ).im| ≤ π)
      → Φ (γ 0) ∈ closure (Sec (Rb c) y t t') → kp Ω L Φ (γ 1) ≠ kp Ω L Φ (γ 0) →
      kp Ω L Φ (σ v) = kp Ω L Φ (γ 0) ∨ kp Ω L Φ (σ' v) = kp Ω L Φ (γ 0) := fun γ hγ h3 h4 h5 => by
    have h6 : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ St ε := fun τ hτ => ⟨by rw [(h3 τ hτ).1]; exact hx0,
        by rw [(h3 τ hτ).1]; linarith⟩
    rcases X.exit k hγ h6 h4 with ⟨-, h7⟩ | ⟨τ, hτ, h7, h8⟩
    · exact absurd h7 h5
    · have h9 := h2 (γ τ) ⟨by rw [(h3 τ hτ).1]; exact hx0, by rw [(h3 τ hτ).1]; exact hxd⟩
      rcases X.over_pair S S' (h6 τ hτ) h9 h7 with ⟨u, hu, m, e, h10⟩ | ⟨u, hu, m, e, h10⟩
      · have e2 : (γ τ).im = (σ u).im + 2 * π * m := by rw [e]; simp
        have : m = 0 := abs_int (h10.trans_lt (by rw [(h3 τ hτ).1]; exact hxB)) (e2 ▸ (h3 τ hτ).2)
        rw [this, Int.cast_zero, mul_zero, add_zero] at e
        left; rw [← h8, e]; exact X.kp_lft k tl S hv2 hu
      · have e2 : (γ τ).im = (σ' u).im + 2 * π * m := by rw [e]; simp
        have : m = 0 := abs_int (h10.trans_lt (by rw [(h3 τ hτ).1]; exact hxB)) (e2 ▸ (h3 τ hτ).2)
        rw [this, Int.cast_zero, mul_zero, add_zero] at e
        right; rw [← h8, e]; exact X.kp_lft k tr S' hv3 hu
  -- the two ends
  have hCx : C * x < 1 := by have := k.Cδ; nlinarith
  obtain ⟨a1, a2⟩ := k.dl (x + π * I) ⟨⟨by simpa using hx0, by simpa using hxδ⟩,
      by simp; linarith, by simp; linarith⟩
  have hsa : (x + π * I : ℂ) ∈ St ε := ⟨by simpa using hx0, by simp; linarith⟩
  have e0 : (x + π * I : ℂ) + 2 * π * I * ((-1 : ℤ) : ℂ) = x + (-π : ℝ) * I := by push_cast; ring
  have b1 : Φ (x + (-π : ℝ) * I) = Φ (x + π * I) := by rw [← e0, X.per hsa]
  have b2 : kp Ω L Φ (x + (-π : ℝ) * I) = -(2 * π * I) :=
    by rw [← e0, X.kp_shift k.op hsa, a2]; push_cast; ring
  have hne : -(2 * π * I : ℂ) ≠ 0 := neg_ne_zero.2 two_pi_I_ne_zero
  have c1 := hex (fun τ => x + ((π - 2 * π * τ : ℝ) : ℂ) * I) (by fun_prop) (fun τ hτ => ⟨by simp,
      by
    have : ((x : ℂ) + ((π - 2 * π * τ : ℝ) : ℂ) * I).im = π - 2 * π * τ := by simp
    rw [this, abs_le]; constructor <;> nlinarith [hτ.1, hτ.2]⟩)
  have c2 := hex (fun τ => x + ((-π + 2 * π * τ : ℝ) : ℂ) * I) (by fun_prop) (fun τ hτ => ⟨by
      simp, by
    have : ((x : ℂ) + ((-π + 2 * π * τ : ℝ) : ℂ) * I).im = -π + 2 * π * τ := by simp
    rw [this, abs_le]; constructor <;> nlinarith [hτ.1, hτ.2]⟩)
  simp only [mul_zero, sub_zero, mul_one, add_zero, show π - 2 * π = -π by ring, show -π + 2 * π =
      π by ring, b2, a2, b1] at c1 c2
  have c1 := c1 (subset_closure a1) hne
  have c2 := c2 (subset_closure a1) hne.symm
  have key : kp Ω L Φ (σ v) = 0 := by
    rcases c1 with c1 | c1
    · exact c1
    · rw [c1] at hdiff
      rcases c2 with c2 | c2
      · rw [c2] at hdiff
        have : (4 * (π * I) : ℂ) = 0 := by linear_combination hdiff
        simp [Real.pi_ne_zero] at this
      · rw [c1] at c2; exact absurd c2.symm hne
  rw [key, zero_sub] at hdiff
  exact ⟨fun u hu => by rw [X.kp_lft k tl S hu hv2, key], fun u hu => by rw [X.kp_lft k tr S' hu
      hv3, hdiff]⟩

/-- **The index and the imaginary part of `s`.** -/
theorem kp_bound {Ω L : ℂ → ℂ} {C δ : ℝ} (k : Kap c y t t' Φ ε Ω L C δ) : ∃ B > 0, ∃ d > 0,
    d ≤ δ ∧ ∀ s ∈ St d, Φ s ∈ closure (Sec (Rb c) y t t') → ∃ j : ℤ, kp Ω L Φ s =
    2 * π * I * j ∧ -(B * s.re) ≤ s.im - 2 * π * j ∧ s.im - 2 * π * j ≤ 2 * π + B * s.re := by
  obtain ⟨σ, u₀, C₀, S⟩ := X.exists_lft X.A.C.per X.A.C.land
  obtain ⟨σ', u₀', C₀', S'⟩ := X.exists_lft X.A.C.per' X.A.C.land'
  obtain ⟨v1, v2⟩ := X.rays_val k S S'
  have hu₀ := S.u0; have hu₀' := S'.u0
  have hp := Real.pi_gt_three
  have hε := X.Z.pos
  have hδ := k.δ0; have hδε := k.δε; have hC := k.C0
  obtain ⟨d, hd, h2⟩ := X.pot (lt_min hu₀ hu₀')
  set B := max (max C₀ C₀') 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B, hB0, min (min δ d) (1 / B), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      fun s hs hsc => ?_⟩
  have hs1 : s ∈ St δ := St_mono ((min_le_left _ _).trans (min_le_left _ _)) hs
  have hs2 : s ∈ St d := St_mono ((min_le_left _ _).trans (min_le_right _ _)) hs
  have hs3 : B * s.re < 1 := by
    have := (hs.2.trans_le (min_le_right _ _) : s.re < 1 / B)
    rw [lt_div_iff₀ hB0] at this; linarith
  have hsε : s ∈ St ε := St_mono (by linarith) hs1
  have hBs : 0 < B * s.re := mul_pos hB0 hs.1
  obtain ⟨i, i1, i2, i3⟩ := to_strip s
  set s' := s + 2 * π * I * i with hs'
  have hs'ε : s' ∈ St ε := st_int hsε i
  suffices H : ∃ j : ℤ, kp Ω L Φ s' = 2 * π * I * j ∧ -(B * s.re) ≤ s'.im - 2 * π * j ∧ s'.im - 2
      * π * j ≤ 2 * π + B * s.re by
    obtain ⟨j, j1, j2, j3⟩ := H
    rw [hs', X.kp_shift k.op hsε] at j1
    have e : s'.im = s.im + 2 * π * i := by simp [hs']
    refine ⟨j - i, by push_cast; linear_combination j1, ?_, ?_⟩ <;> push_cast <;> rw [e]
        at j2 j3 <;> linarith
  set v := s'.im with hv
  have hγe : ∀ τ : ℝ, ((s.re : ℂ) + (((1 - τ) * v + τ * π : ℝ) : ℂ) * I).re = s.re ∧ ((s.re : ℂ)
      + (((1 - τ) * v + τ * π : ℝ) : ℂ) * I).im = (1 - τ) * v + τ * π := fun τ => ⟨by simp, by simp⟩
  have hCx : C * s.re < 1 := by have := k.Cδ; nlinarith [hs1.2]
  obtain ⟨a1, a2⟩ := k.dl (s.re + π * I) ⟨⟨by simpa using hs.1, by simpa using hs1.2⟩,
      by simp; linarith, by simp; linarith⟩
  have e0 : (s.re : ℂ) + (v : ℂ) * I = s' := by rw [← i1, hv, re_add_im]
  have hex := X.exit k (γ := fun τ => (s.re : ℂ) + (((1 - τ) * v + τ * π : ℝ) : ℂ) * I)
      (by fun_prop) (fun τ _ => ⟨by rw [(hγe τ).1]; exact hs.1, by rw [(hγe τ).1]; exact hsε.2⟩)
    (by simp only [sub_zero, one_mul, zero_mul, add_zero]; rw [e0, hs', X.per hsε]; exact hsc)
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add, e0, a2] at hex
  rcases hex with ⟨-, h3⟩ | ⟨τ, hτ, h3, h4⟩
  · exact ⟨0, by rw [← h3]; simp, by push_cast; linarith, by push_cast; linarith⟩
  · obtain ⟨g1, g2⟩ := hγe τ
    set q : ℂ := (s.re : ℂ) + (((1 - τ) * v + τ * π : ℝ) : ℂ) * I with hq
    have hqε : q ∈ St ε := ⟨by rw [g1]; exact hs.1, by rw [g1]; exact hsε.2⟩
    have hG := h2 q ⟨by rw [g1]; exact hs.1, by rw [g1]; exact hs2.2⟩
    have hle : max C₀ C₀' * q.re ≤ B * s.re :=
      by rw [g1]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hs.1.le
    -- the number of the cone, and the index there
    obtain ⟨m, w, hw, e, h5⟩ : ∃ (m : ℤ) (w : ℝ), |w| ≤ B * s.re ∧ (1 - τ) * v + τ * π =
        w + 2 * π * m ∧ (kp Ω L Φ s' = 2 * π * I * m ∨ kp Ω L Φ s' = 2 * π * I * ((m - 1 : ℤ)
        : ℂ)) := by
      rcases X.over_pair S S' hqε hG h3 with ⟨u, hu, m, e, h10⟩ | ⟨u, hu, m, e, h10⟩
      · refine ⟨m, (σ u).im, h10.trans hle, by rw [← g2, e]; simp, Or.inl ?_⟩
        rw [← h4, e, X.kp_shift k.op (St_mono (by linarith) (S.st u hu)), v1 u hu, zero_add]
      · refine ⟨m, (σ' u).im, h10.trans hle, by rw [← g2, e]; simp, Or.inr ?_⟩
        rw [← h4, e, X.kp_shift k.op (St_mono (by linarith) (S'.st u hu)), v2 u hu]; push_cast; ring
    obtain ⟨w1, w2⟩ := abs_le.1 hw
    have t0 := hτ.1; have t1 : 0 ≤ 1 - τ := by linarith [hτ.2]
    by_cases hvp : v ≤ π
    · have f1 : v ≤ (1 - τ) * v + τ * π := by nlinarith
      have f2 : (1 - τ) * v + τ * π ≤ π := by nlinarith
      have : m = 0 := abs_int (hw.trans_lt hs3) (by rw [← e, abs_le]; constructor <;> linarith)
      subst this
      rw [Int.cast_zero, mul_zero, add_zero] at e
      rcases h5 with h5 | h5
      · exact ⟨0, h5, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨0 - 1, h5, by push_cast; linarith, by push_cast; linarith⟩
    · push Not at hvp
      have f1 : (1 - τ) * v + τ * π ≤ v := by nlinarith
      have f2 : π ≤ (1 - τ) * v + τ * π := by nlinarith
      have h6 : m - 1 = 0 := abs_int (hw.trans_lt hs3) (by push_cast; rw [show w + 2 * π * ((m :
          ℝ) - 1) = (1 - τ) * v + τ * π - 2 * π by rw [e]; ring, abs_le]; constructor <;> linarith)
      obtain rfl : m = 1 := by omega
      rw [Int.cast_one, mul_one] at e
      rcases h5 with h5 | h5
      · exact ⟨1, h5, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨1 - 1, h5, by push_cast; linarith, by push_cast; linarith⟩

end Ctx
end MLC.Pb
