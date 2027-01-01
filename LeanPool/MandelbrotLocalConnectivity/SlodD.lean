/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SlodC
public import LeanPool.MandelbrotLocalConnectivity.Collars
public import LeanPool.MandelbrotLocalConnectivity.LemmaA2

/-! # Słodkowski's theorem

`IsMot A m`: `m` is a holomorphic motion of the set `A ⊆ ℂ` over the unit disk, with `∞` fixed: `m
0 a = a`, `s ↦ m s a` is holomorphic, and `m s` is injective
on `A`.

* `IsMot.qs`, `IsMot.qs_small`: the λ-lemma of Mañé, Sad and Sullivan: ratios `|m s a - m s z| /
  |m s b - m s z|` are controlled by `|a - z| / |b - z|`,
  uniformly over all motions and `|s| ≤ ρ < 1` (from Schottky's theorem);
* `IsMot.continuousOn`, `IsMot.continuousOn_inv`: a motion of the plane by bijections is jointly
  continuous, and so is its inverse;
* `slodkowski`: **every holomorphic motion of a set `A ⊆ ℂ` over the unit disk extends to a
  holomorphic motion of the plane by homeomorphisms.**

Schottky's theorem is the hypothesis `Near.Schottky`; it is proved in `MLC/SchottkyProof.lean`
from the uniformization theorem. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Slod
open MLC.Near (Schottky)

/-- a holomorphic motion over the unit disk of the set `A ⊆ ℂ`, with `∞` fixed -/
structure IsMot (A : Set ℂ) (m : ℂ → ℂ → ℂ) : Prop where
  start : ∀ a ∈ A, m 0 a = a
  hol : ∀ a ∈ A, DifferentiableOn ℂ (fun s => m s a) (ball 0 1)
  inj : ∀ s ∈ ball (0 : ℂ) 1, InjOn (m s) A

/-! ## 1. The λ-lemma -/

lemma rot_mem {s z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (h : ‖s‖ ≤ 1) : s * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt hz

/-- rotation of a function on the disk, so that a given point becomes positive -/
lemma exists_rot (s : ℂ) : ∃ e : ℂ, ‖e‖ = 1 ∧ e * ((‖s‖ : ℝ) : ℂ) = s := by
  refine ⟨exp (arg s * I), norm_exp_ofReal_mul_I _, ?_⟩
  rw [mul_comm]; exact norm_mul_exp_arg_mul_I s

/-- Schottky's theorem on the disk `|s| ≤ ρ` -/
lemma schottky_disk (hS : Schottky) (K : ℝ) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ S : ℝ,
      1 ≤ S ∧
        ∀ g : ℂ → ℂ,
          DifferentiableOn ℂ g (ball 0 1) →
            (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) →
              ‖g 0‖ ≤ K → ∀ s : ℂ, ‖s‖ ≤ ρ → ‖g s‖ ≤ S :=
  by
  obtain ⟨S, H⟩ := _root_.MLC.Near.Cyc.along_disk hS K hρ
  refine ⟨max 1 S, le_max_left _ _, fun g hg h01 h0 s hs => ?_⟩
  obtain ⟨e, he, hes⟩ := exists_rot s
  have h1 :=
    H (fun z => g (e * z)) (hg.comp (by fun_prop) fun z hz => rot_mem hz he.le)
      (fun z hz => h01 _ (rot_mem hz he.le)) 0 ⟨le_rfl, (norm_nonneg s).trans hs⟩
      (by simpa using h0) ‖s‖ ⟨norm_nonneg s, hs⟩
  simp only [hes] at h1
  exact h1.trans (le_max_right _ _)

lemma schottky_disk_small (hS : Schottky) {ρ ε' : ℝ} (hρ : ρ < 1) (hε' : 0 < ε') :
    ∃ ε > 0,
      ∀ g : ℂ → ℂ,
        DifferentiableOn ℂ g (ball 0 1) →
          (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) →
            ‖g 0‖ ≤ ε → ∀ s : ℂ, ‖s‖ ≤ ρ → ‖g s‖ ≤ ε' :=
  by
  obtain ⟨ε, hε, H⟩ := _root_.MLC.Near.schottky_small hS hρ hε'
  refine ⟨ε, hε, fun g hg h01 h0 s hs => ?_⟩
  obtain ⟨e, he, hes⟩ := exists_rot s
  have h1 :=
    H (fun z => g (e * z)) (hg.comp (by fun_prop) fun z hz => rot_mem hz he.le)
      (fun z hz => h01 _ (rot_mem hz he.le)) 0 ⟨le_rfl, (norm_nonneg s).trans hs⟩
      (by simpa using h0) ‖s‖ ⟨norm_nonneg s, hs⟩
  simpa only [hes] using h1

variable {A : Set ℂ} {m : ℂ → ℂ → ℂ}

lemma IsMot.sub_ne (h : IsMot A m) {a z : ℂ} (ha : a ∈ A) (hz : z ∈ A) (haz : a ≠ z) {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) 1) : m s a - m s z ≠ 0 :=
  sub_ne_zero.2 fun e => haz (h.inj s hs ha hz e)

/-- the ratio of three moving points -/
lemma IsMot.ratio (h : IsMot A m) {a b z : ℂ} (ha : a ∈ A) (hb : b ∈ A) (hz : z ∈ A)
    (haz : a ≠ z) (hbz : b ≠ z) (hab : a ≠ b) :
    DifferentiableOn ℂ (fun s => (m s a - m s z) / (m s b - m s z)) (ball 0 1) ∧
      ∀ s ∈ ball (0 : ℂ) 1,
        (m s a - m s z) / (m s b - m s z) ≠ 0 ∧ (m s a - m s z) / (m s b - m s z) ≠ 1 :=
  by
  refine
    ⟨((h.hol a ha).sub (h.hol z hz)).fun_div ((h.hol b hb).sub (h.hol z hz)) fun s hs =>
        h.sub_ne hb hz hbz hs,
      fun s hs =>
      ⟨div_ne_zero (h.sub_ne ha hz haz hs) (h.sub_ne hb hz hbz hs), fun e => ?_⟩⟩
  rw [div_eq_one_iff_eq (h.sub_ne hb hz hbz hs)] at e
  exact hab (h.inj s hs ha hb (by linear_combination e))

/-- **λ-lemma**, first form: comparable distances stay comparable. -/
theorem IsMot.qs (hS : Schottky) (K : ℝ) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ S : ℝ,
      1 ≤ S ∧
        ∀ (A : Set ℂ) (m : ℂ → ℂ → ℂ),
          IsMot A m →
            ∀ a ∈ A,
              ∀ b ∈ A,
                ∀ z ∈ A,
                  b ≠ z →
                    ‖a - z‖ ≤ K * ‖b - z‖ →
                      ∀ s : ℂ, ‖s‖ ≤ ρ → ‖m s a - m s z‖ ≤ S * ‖m s b - m s z‖ :=
  by
  obtain ⟨S, hS1, H⟩ := schottky_disk hS K hρ
  refine ⟨S, hS1, fun A m h a ha b hb z hz hbz hle s hs => ?_⟩
  by_cases haz : a = z
  · rw [haz, sub_self, norm_zero]; positivity
  by_cases hab : a = b
  · rw [hab]; exact le_mul_of_one_le_left (norm_nonneg _) hS1
  obtain ⟨h1, h2⟩ := h.ratio ha hb hz haz hbz hab
  have hs1 : s ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hs.trans_lt hρ)
  have h3 :=
    H _ h1 h2
      (by
        rw [h.start a ha, h.start b hb, h.start z hz, norm_div,
          div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hbz))];
        exact hle)
      s hs
  rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 (h.sub_ne hb hz hbz hs1))] at h3

/-- **λ-lemma**, second form: relatively small distances stay relatively small. -/
theorem IsMot.qs_small (hS : Schottky) {ρ ε' : ℝ} (hρ : ρ < 1) (hε' : 0 < ε') :
    ∃ ε > 0,
      ∀ (A : Set ℂ) (m : ℂ → ℂ → ℂ),
        IsMot A m →
          ∀ a ∈ A,
            ∀ b ∈ A,
              ∀ z ∈ A,
                b ≠ z →
                  ‖a - z‖ ≤ ε * ‖b - z‖ →
                    ∀ s : ℂ, ‖s‖ ≤ ρ → ‖m s a - m s z‖ ≤ ε' * ‖m s b - m s z‖ :=
  by
  obtain ⟨ε, hε, H⟩ := schottky_disk_small hS hρ hε'
  refine ⟨min ε (1 / 2), by positivity, fun A m h a ha b hb z hz hbz hle s hs => ?_⟩
  have hb0 : 0 < ‖b - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hbz)
  by_cases haz : a = z
  · rw [haz, sub_self, norm_zero]; positivity
  have hab : a ≠ b := by
    rintro rfl
    have := min_le_right ε (1 / 2)
    nlinarith
  obtain ⟨h1, h2⟩ := h.ratio ha hb hz haz hbz hab
  have hs1 : s ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hs.trans_lt hρ)
  have h3 :=
    H _ h1 h2
      (by
        rw [h.start a ha, h.start b hb, h.start z hz, norm_div, div_le_iff₀ hb0]
        exact hle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hb0.le))
      s hs
  rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 (h.sub_ne hb hz hbz hs1))] at h3

/-! ## 2. Motions of the plane -/

lemma ball_nhds_le {s₀ : ℂ} (hs : s₀ ∈ ball (0 : ℂ) 1) : ∃ ρ < 1, ∀ᶠ s in 𝓝 s₀, ‖s‖ ≤ ρ := by
  obtain ⟨ρ, h1, h2⟩ := exists_between (mem_ball_zero_iff.1 hs)
  exact ⟨ρ, h2, (continuous_norm.tendsto s₀).eventually_le_const h1⟩

lemma IsMot.tendsto_fst (h : IsMot univ m) {p : ℂ × ℂ}
    (hp : p ∈ ball (0 : ℂ) 1 ×ˢ (univ : Set ℂ)) (z : ℂ) :
    Tendsto (fun q : ℂ × ℂ => m q.1 z) (𝓝[ball 0 1 ×ˢ univ] p) (𝓝 (m p.1 z)) :=
  (((h.hol z trivial).differentiableAt
            (isOpen_ball.mem_nhds hp.1)).continuousAt.tendsto.comp
        continuous_fst.continuousAt).mono_left
    nhdsWithin_le_nhds

lemma norm_le_within {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ) 1 ×ˢ (univ : Set ℂ)) :
    ∃ ρ < 1, ∀ᶠ q : ℂ × ℂ in 𝓝[ball 0 1 ×ˢ univ] p, ‖q.1‖ ≤ ρ :=
  by
  obtain ⟨ρ, h1, h2⟩ := ball_nhds_le hp.1
  exact ⟨ρ, h1, nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually h2)⟩

/-- **a motion of the plane is jointly continuous** -/
theorem IsMot.continuousOn (hS : Schottky) (h : IsMot univ m) :
    ContinuousOn (fun p : ℂ × ℂ => m p.1 p.2) (ball 0 1 ×ˢ univ) :=
  by
  intro p hp
  obtain ⟨ρ, hρ, hev⟩ := norm_le_within hp
  set N := ‖m p.1 (p.2 + 1) - m p.1 p.2‖ + 1
  have hN : 0 < N := by positivity
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := IsMot.qs_small hS hρ (ε' := ε / (2 * N)) (by positivity)
  have h1 :=
    ((h.tendsto_fst hp (p.2 + 1)).sub (h.tendsto_fst hp p.2)).norm.eventually_lt_const
      (show _ < N by simp [N])
  have h2 := Metric.tendsto_nhds.1 (h.tendsto_fst hp p.2) (ε / 2) (by positivity)
  have h3 : ∀ᶠ q : ℂ × ℂ in 𝓝[ball 0 1 ×ˢ univ] p, ‖q.2 - p.2‖ ≤ δ :=
    by
    refine nhdsWithin_le_nhds ?_
    have : Tendsto (fun q : ℂ × ℂ => ‖q.2 - p.2‖) (𝓝 p) (𝓝 0) :=
      by
      have := ((continuous_snd.sub (continuous_const (y := p.2))).norm).tendsto p
      simpa using this
    exact this.eventually_le_const hδ
  filter_upwards [hev, h1, h2, h3] with q k0 k1 k2 k3
  have k4 :=
    H univ m h q.2 trivial (p.2 + 1) trivial p.2 trivial (by simp) (by simpa using k3) q.1
      k0
  have k5 : ‖m q.1 q.2 - m q.1 p.2‖ < ε / 2 :=
    k4.trans_lt
      (by
        calc
          _ < ε / (2 * N) * N := mul_lt_mul_of_pos_left k1 (by positivity)
          _ = ε / 2 := by field_simp)
  rw [← dist_eq_norm] at k5
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- **the inverse of a motion of the plane is jointly continuous** -/
theorem IsMot.continuousOn_inv (hS : Schottky) (h : IsMot univ m) {n : ℂ → ℂ → ℂ}
    (hn : ∀ s ∈ ball (0 : ℂ) 1, ∀ w, m s (n s w) = w) :
    ContinuousOn (fun p : ℂ × ℂ => n p.1 p.2) (ball 0 1 ×ˢ univ) :=
  by
  intro p hp
  obtain ⟨ρ, hρ, hev⟩ := norm_le_within hp
  obtain ⟨S, hS1, H⟩ := IsMot.qs hS 1 hρ
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  set z₀ := n p.1 p.2
  have hz₀ : m p.1 z₀ = p.2 := hn _ hp.1 _
  have hne : z₀ + ε ≠ z₀ := by simpa using hε.ne'
  have h1 := ((h.tendsto_fst hp (z₀ + ε)).sub (h.tendsto_fst hp z₀)).norm
  have h2 : Tendsto (fun q : ℂ × ℂ => S * ‖q.2 - m q.1 z₀‖) (𝓝[ball 0 1 ×ˢ univ] p) (𝓝 0) :=
    by
    have :=
      (((continuous_snd.tendsto p).mono_left nhdsWithin_le_nhds).sub
            (h.tendsto_fst hp z₀)).norm.const_mul
        S
    simpa [hz₀] using this
  have h3 := h2.eventually_lt h1 (norm_pos_iff.2 (h.sub_ne trivial trivial hne hp.1))
  filter_upwards [hev, h3, self_mem_nhdsWithin] with q k0 k1 k2
  by_contra hcon
  rw [not_lt, dist_eq_norm] at hcon
  have k3 :=
    H univ m h (z₀ + ε) trivial (n q.1 q.2) trivial z₀ trivial
      (fun e => by rw [e, sub_self, norm_zero] at hcon; linarith)
      (by simpa [abs_of_pos hε] using hcon) q.1 k0
  rw [hn _ k2.1] at k3
  linarith

/-! ## 3. Limits of motions of the plane -/

/-- Limits of motions of the plane by bijections, if two of the moving points converge to
different limits. -/
theorem limit {ι : Type*} (hS : Schottky) (𝒰 : Ultrafilter ι) {G : ι → ℂ → ℂ → ℂ} (hG : ∀ i,
    IsMot univ (G i)) (hsurj : ∀ i, ∀ s ∈ ball (0 : ℂ) 1, Function.Surjective (G i s))
    {a₁ a₂ : ℂ} (ha : a₂ ≠ a₁) {l₁ l₂ : ℂ → ℂ} (h1 : ∀ s ∈ ball (0 : ℂ) 1, Tendsto (fun i => G i s
        a₁) 𝒰 (𝓝 (l₁ s))) (h2 : ∀ s ∈ ball (0 : ℂ) 1, Tendsto (fun i => G i s a₂) 𝒰 (𝓝 (l₂ s)))
    (hl : ∀ s ∈ ball (0 : ℂ) 1, l₂ s ≠ l₁ s) (hb : ∀ ρ < 1, ∃ C : ℝ, ∀ i, ∀ s : ℂ,
        ‖s‖ ≤ ρ → ‖G i s a₁‖ ≤ C ∧ ‖G i s a₂‖ ≤ C) :
    ∃ M : ℂ → ℂ → ℂ, IsMot univ M ∧ (∀ s ∈ ball (0 : ℂ) 1, Function.Surjective (M s)) ∧ ∀ z,
        ∀ s ∈ ball (0 : ℂ) 1, Tendsto (fun i => G i s z) 𝒰 (𝓝 (M s z)) := by
  have ha0 : 0 < ‖a₂ - a₁‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
  -- local bounds
  have hbd : ∀ ρ < 1, ∀ z, ∃ C : ℝ, ∀ i, ∀ s : ℂ, ‖s‖ ≤ ρ → ‖G i s z‖ ≤ C := fun ρ hρ z => by
    obtain ⟨C, hC⟩ := hb ρ hρ
    obtain ⟨S, hS1, H⟩ := IsMot.qs hS (‖z - a₁‖ / ‖a₂ - a₁‖) hρ
    refine ⟨S * (C + C) + C, fun i s hs => ?_⟩
    have k1 := H univ _ (hG i) z trivial a₂ trivial a₁ trivial ha (by rw [div_mul_cancel₀ _
        ha0.ne']) s hs
    obtain ⟨k2, k3⟩ := hC i s hs
    calc ‖G i s z‖ = ‖(G i s z - G i s a₁) + G i s a₁‖ := by rw [sub_add_cancel]
      _ ≤ ‖G i s z - G i s a₁‖ + ‖G i s a₁‖ := norm_add_le _ _
      _ ≤ S * ‖G i s a₂ - G i s a₁‖ + C := add_le_add k1 k2
      _ ≤ _ := by gcongr; exact (norm_sub_le _ _).trans (add_le_add k3 k2)
  have hloc : ∀ x ∈ ball (0 : ℂ) 1, ∃ r > 0, ∃ ρ < 1, ball x r ⊆ ball 0 1 ∧ ∀ w ∈ ball x r,
      ‖w‖ ≤ ρ := fun x hx => by
    obtain ⟨ρ, k1, k2⟩ := ball_nhds_le hx
    obtain ⟨r, hr, k3⟩ := Metric.eventually_nhds_iff_ball.1 k2
    exact ⟨r, hr, ρ, k1, fun w hw => mem_ball_zero_iff.2 ((k3 w hw).trans_lt k1), k3⟩
  have hmon : ∀ z, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ TendstoLocallyUniformlyOn (fun i
      s => G i s z) g 𝒰 (ball 0 1) := fun z =>
    Ident.montel isOpen_ball fun x hx => by
      obtain ⟨r, hr, ρ, hρ, k1, k2⟩ := hloc x hx
      obtain ⟨C, hC⟩ := hbd ρ hρ z
      exact ⟨r, hr, C, Eventually.of_forall fun i => ⟨((hG i).hol z trivial).mono k1,
          fun w hw => hC i w (k2 w hw)⟩⟩
  choose M hMd hMt using hmon
  have hpt : ∀ z, ∀ s ∈ ball (0 : ℂ) 1, Tendsto (fun i => G i s z) 𝒰 (𝓝 (M z s)) :=
      fun z s hs => (hMt z).tendsto_at hs
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hM0 : ∀ z, M z 0 = z := fun z => tendsto_nhds_unique (hpt z 0 h0)
      (by simp only [(hG _).start z trivial]; exact tendsto_const_nhds)
  refine ⟨fun s z => M z s, ⟨fun z _ => hM0 z, fun z _ => hMd z, fun s hs z _ z' _ hzz => ?_⟩,
      fun s hs ω => ?_, hpt⟩
  · -- injectivity, by Hurwitz
    by_contra hne
    have k1 : TendstoLocallyUniformlyOn (fun i s => G i s z - G i s z') (fun s => M z s - M z' s)
        𝒰 (ball 0 1) := (hMt z).fun_sub (hMt z')
    rcases Ident.hurwitz isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected k1 ((hMd z).sub (hMd
        z')) fun x hx => by
      obtain ⟨r, hr, ρ, hρ, k2, -⟩ := hloc x hx
      exact ⟨r, hr, Eventually.of_forall fun i => ⟨(((hG i).hol z trivial).sub ((hG i).hol z'
          trivial)).mono k2,
        fun w hw => (hG i).sub_ne trivial trivial hne (k2 hw)⟩⟩ with k2 | k2
    · exact k2 s hs (sub_eq_zero.2 hzz)
    · have := k2 0 h0
      rw [hM0, hM0] at this
      exact hne (sub_eq_zero.1 this)
  · -- surjectivity
    have hsρ : ‖s‖ < 1 := mem_ball_zero_iff.1 hs
    choose ζ hζ using fun i => hsurj i s hs ω
    -- the preimages are bounded
    have hlim0 : 0 < ‖l₂ s - l₁ s‖ := norm_pos_iff.2 (sub_ne_zero.2 (hl s hs))
    set ε' := ‖l₂ s - l₁ s‖ / (‖ω - l₁ s‖ + 1)
    have hε' : 0 < ε' := by positivity
    obtain ⟨ε, hε, H⟩ := IsMot.qs_small hS hsρ hε'
    have k1 : ∀ᶠ i in 𝒰, ζ i ∈ closedBall a₁ (‖a₂ - a₁‖ / ε) := by
      have k2 : Tendsto (fun i => ε' * ‖ω - G i s a₁‖) 𝒰 (𝓝 (ε' * ‖ω - l₁ s‖)) :=
          ((tendsto_const_nhds.sub (h1 s hs)).norm).const_mul _
      have k3 := ((h2 s hs).sub (h1 s hs)).norm
      have k4 : ε' * ‖ω - l₁ s‖ < ‖l₂ s - l₁ s‖ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
      filter_upwards [k2.eventually_lt k3 k4] with i k5
      by_contra hcon
      rw [mem_closedBall, not_le, dist_eq_norm, div_lt_iff₀ hε] at hcon
      have k6 := H univ _ (hG i) a₂ trivial (ζ i) trivial a₁ trivial (fun e => by
        rw [e, sub_self, norm_zero, zero_mul] at hcon; linarith) (by linarith) s le_rfl
      rw [hζ i] at k6; linarith
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall a₁ (‖a₂ - a₁‖ / ε)).ultrafilter_le_nhds (𝒰.map ζ)
        (le_principal_iff.2 (Ultrafilter.mem_map.2 k1))
    have hz' : Tendsto ζ 𝒰 (𝓝 z) := hz
    refine ⟨z, ?_⟩
    -- equicontinuity at `z`
    have k2 : Tendsto (fun i => G i s (ζ i) - G i s z) 𝒰 (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
      intro η hη
      set N := ‖M (z + 1) s - M z s‖ + 1
      have hN : 0 < N := by positivity
      obtain ⟨δ, hδ, H'⟩ := IsMot.qs_small hS hsρ (ε' := η / N) (by positivity)
      have k3 := ((hpt (z + 1) s hs).sub (hpt z s hs)).norm.eventually_lt_const (show _ < N by
          simp [N])
      filter_upwards [k3, Metric.tendsto_nhds.1 hz' δ hδ] with i k4 k5
      have k6 := H' univ _ (hG i) (ζ i) trivial (z + 1) trivial z trivial (by simp)
          (by rw [dist_eq_norm] at k5; simpa using k5.le) s le_rfl
      rw [dist_zero_right, norm_norm]
      exact k6.trans_lt (by
        calc _ < η / N * N := mul_lt_mul_of_pos_left k4 (by positivity)
          _ = η := by field_simp)
    have k3 := (hpt z s hs).add k2
    simp only [add_sub_cancel, hζ, add_zero] at k3
    exact tendsto_nhds_unique k3 tendsto_const_nhds

/-! ## 4. The theorem -/

/--
the extension of a finite part of the motion, over a slightly smaller disk that is rescaled to the
unit disk
-/
lemma exists_finite (h : IsMot A m) (E : Finset A) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ G : ℂ → ℂ → ℂ,
      IsMot univ G ∧
        (∀ s ∈ ball (0 : ℂ) 1, Function.Surjective (G s)) ∧
          ∀ a ∈ E, ∀ s ∈ ball (0 : ℂ) 1, G s a = m (r * s) a :=
  by
  obtain ⟨H, h1, h2, h3, h4⟩ :=
    finite_ext (ι := E) (F := fun a s => m s (a : A)) (fun a => h.hol _ a.val.property)
      (fun a b hab s hs e => hab (Subtype.ext (Subtype.ext (h.inj s hs a.val.property b.val.property
          e)))) hr0
      hr1
  have hmem : ∀ s ∈ ball (0 : ℂ) 1, (r : ℂ) * s ∈ ball (0 : ℂ) r := fun s hs => by
    rw [mem_ball_zero_iff] at hs ⊢; rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le];
    exact mul_lt_of_lt_one_right hr0 hs
  refine
    ⟨fun s z => H (r * s) z,
      ⟨fun z _ => by simp [h2], fun z _ => (h1 z).comp (by fun_prop) hmem, fun s hs =>
        (h3 _ (hmem s hs)).1.injOn⟩,
      fun s hs => (h3 _ (hmem s hs)).2, fun a ha s hs => ?_⟩
  have := h4 ⟨a, ha⟩ _ (hmem s hs)
  simpa only [h.start _ a.property] using this

/--
**Słodkowski's theorem**, for motions with `∞` fixed: a holomorphic motion over the unit disk of
any set `A ⊆ ℂ` extends to a holomorphic motion of the plane
by surjective maps. By `IsMot.continuousOn` and `IsMot.continuousOn_inv` the extension and its
inverse are jointly continuous.
-/
theorem slodkowski (hS : Schottky) (h : IsMot A m) :
    ∃ M : ℂ → ℂ → ℂ,
      IsMot univ M ∧
        (∀ s ∈ ball (0 : ℂ) 1, Function.Surjective (M s)) ∧
          ∀ s ∈ ball (0 : ℂ) 1, ∀ a ∈ A, M s a = m s a :=
  by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₁, ha₁⟩
  · exact
      ⟨fun _ z => z,
        ⟨fun _ _ => rfl, fun _ _ => differentiableOn_const _, fun _ _ => injOn_id _⟩,
        fun _ _ => Function.surjective_id, fun _ _ a ha => ha.elim⟩
  by_cases hA : ∃ a₂ ∈ A, a₂ ≠ a₁
  swap
  · push Not at hA
    refine
      ⟨fun s z => z + (m s a₁ - a₁),
        ⟨fun z _ => by rw [h.start _ ha₁]; ring, fun z _ =>
          (differentiableOn_const z).add ((h.hol _ ha₁).sub_const _), fun s _ =>
          (add_left_injective _).injOn⟩,
        fun s _ w => ⟨w - (m s a₁ - a₁), by ring⟩, fun s _ a ha => by rw [hA a ha]; ring⟩
  obtain ⟨a₂, ha₂, hne⟩ := hA
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr0 : ∀ n, 0 < r n := fun n =>
    by
    have : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    change 0 < 1 - 1 / ((n : ℝ) + 2); linarith
  have hr1 : ∀ n, r n < 1 := fun n => by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    change 1 - 1 / ((n : ℝ) + 2) < 1; linarith
  have hrt : Tendsto r atTop (𝓝 1) :=
    by
    have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub this
    rwa [sub_zero] at h2
  classical
  let ι := Finset A × ℕ
  let e : ι → Finset A := fun i => insert ⟨a₁, ha₁⟩ (insert ⟨a₂, ha₂⟩ i.1)
  choose G hG hGs hGe using fun i : ι => exists_finite h (e i) (hr0 i.2) (hr1 i.2)
  let 𝒰 : Ultrafilter ι := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ι) ≤ atTop := Ultrafilter.of_le _
  have hrs : ∀ s ∈ ball (0 : ℂ) 1, Tendsto (fun i : ι => (r i.2 : ℂ) * s) 𝒰 (𝓝 s) :=
    fun s _ =>
    by
    have k1 : Tendsto (fun i : ι => i.2) 𝒰 atTop :=
      (tendsto_snd.comp (by rw [← prod_atTop_atTop_eq]; exact tendsto_id)).mono_left h𝒰
    have k2 := ((continuous_ofReal.tendsto 1).comp (hrt.comp k1)).mul_const s
    simpa using k2
  have hlim :
    ∀ a ∈ A,
      (∀ᶠ i in 𝒰, ∀ s ∈ ball (0 : ℂ) 1, G i s a = m (r i.2 * s) a) →
        ∀ s ∈ ball (0 : ℂ) 1, Tendsto (fun i => G i s a) 𝒰 (𝓝 (m s a)) :=
    fun a ha hev s hs =>
    by
    have k1 :=
      ((h.hol a ha).differentiableAt (isOpen_ball.mem_nhds hs)).continuousAt.tendsto.comp
        (hrs s hs)
    refine k1.congr' ?_
    filter_upwards [hev] with i hi
    exact (hi s hs).symm
  have he₁ : ∀ i, ∀ s ∈ ball (0 : ℂ) 1, G i s a₁ = m (r i.2 * s) a₁ := fun i =>
    hGe i ⟨a₁, ha₁⟩ (Finset.mem_insert_self _ _)
  have he₂ : ∀ i, ∀ s ∈ ball (0 : ℂ) 1, G i s a₂ = m (r i.2 * s) a₂ := fun i =>
    hGe i ⟨a₂, ha₂⟩ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨M, hM, hMs, hMt⟩ :=
    limit hS 𝒰 hG hGs hne (hlim a₁ ha₁ (Eventually.of_forall he₁))
      (hlim a₂ ha₂ (Eventually.of_forall he₂)) (fun s hs e => hne (h.inj s hs ha₂ ha₁ e))
      fun ρ hρ =>
      by
      have k0 : ∀ a ∈ A, ∃ C : ℝ, ∀ s ∈ closedBall (0 : ℂ) ρ, ‖m s a‖ ≤ C := fun a ha => by
        exact
          (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
            ((h.hol a ha).continuousOn.mono (closedBall_subset_ball hρ))
      obtain ⟨C₁, k1⟩ := k0 a₁ ha₁
      obtain ⟨C₂, k2⟩ := k0 a₂ ha₂
      refine ⟨max C₁ C₂, fun i s hs => ?_⟩
      have hs1 : s ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hs.trans_lt hρ)
      have k3 : (r i.2 : ℂ) * s ∈ closedBall (0 : ℂ) ρ :=
        by
        rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg (hr0 _).le]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hr1 _).le).trans hs
      rw [he₁ i s hs1, he₂ i s hs1]
      exact ⟨(k1 _ k3).trans (le_max_left _ _), (k2 _ k3).trans (le_max_right _ _)⟩
  refine ⟨M, hM, hMs, fun s hs a ha => tendsto_nhds_unique (hMt a s hs) (hlim a ha ?_ s hs)⟩
  refine h𝒰 ?_
  filter_upwards [eventually_ge_atTop (({⟨a, ha⟩} : Finset A), 0)] with i hi
  exact
    hGe i ⟨a, ha⟩
      (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (hi.1 (Finset.mem_singleton_self _))))

end MLC.Slod
