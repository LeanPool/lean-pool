/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbP
public import LeanPool.MandelbrotLocalConnectivity.CaraA

/-! # Tools for the pull-back argument (`Tun.PullBack`), V: the outside of the sector in the strip

Proof: `notes-review/PullBack-proof.md`, 4.1 (a) to (d).
* `index`: near `y` the coordinate `s` has an index in `2πiℤ`; it is `0` in each cone at `0`, near
  `0`;
* `off_cone`: **if `Φ s` is not in the sector, `s` is in a cone at a point of `2πiℤ`.** -/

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

/-- the cone at `0` -/
def Co0 (C δ : ℝ) : Set ℂ := St δ ∩ {s | ‖s‖ ≤ C * s.re}

lemma co0_conn (C δ : ℝ) : IsPreconnected (Co0 C δ) :=
  by
  refine Convex.isPreconnected ((Str.St_convex δ).inter fun a ha b hb p q hp hq _ => ?_)
  simp only [mem_ofPred_eq] at ha hb ⊢
  calc
    ‖p • a + q • b‖ ≤ ‖p • a‖ + ‖q • b‖ := norm_add_le _ _
    _ = p * ‖a‖ + q * ‖b‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq]
    _ ≤ p * (C * a.re) + q * (C * b.re) := by gcongr
    _ = C * (p • a + q • b).re := by simp; ring

lemma real_co0 {C δ x : ℝ} (hC : 1 ≤ C) (h0 : 0 < x) (h1 : x < δ) : (x : ℂ) ∈ Co0 C δ :=
  ⟨⟨by simpa using h0, by simpa using h1⟩, by
    simp only [mem_ofPred_eq, norm_real, ofReal_re, Real.norm_of_nonneg h0.le]; nlinarith⟩

lemma co0_mono {C C' δ δ' : ℝ} (hC : C ≤ C') (hδ : δ ≤ δ') : Co0 C δ ⊆ Co0 C' δ' := fun _ hs =>
  ⟨St_mono hδ hs.1, le_trans hs.2 (mul_le_mul_of_nonneg_right hC hs.1.1.le)⟩

/-- a translate by `2πi m` of a point with bounded imaginary part -/
lemma to_strip (s : ℂ) :
    ∃ m : ℤ, (s + 2 * π * I * m).re = s.re ∧ (s + 2 * π * I * m).im ∈ Icc 0 (2 * π) :=
  by
  have hp : (0 : ℝ) < 2 * π := by positivity
  refine ⟨-⌊s.im / (2 * π)⌋, by simp, ?_⟩
  have h1 := Int.floor_le (s.im / (2 * π))
  have h2 := (Int.lt_floor_add_one (s.im / (2 * π))).le
  rw [le_div_iff₀ hp] at h1
  rw [div_le_iff₀ hp] at h2
  constructor <;> simp <;> nlinarith

namespace Ctx
variable {n : ℕ} {t t' ε : ℝ} {c y y' : ℂ} {K N : Set ℂ} {Φ b : ℂ → ℂ}
  (X : Ctx c n y t t' y' K Φ b ε N)
include X

lemma per' :
    (2 : ℝ) ^ n * t = t + (X.A.C.per.choose : ℤ) ∧
      (2 : ℝ) ^ n * t' = t' + (X.A.C.per'.choose : ℤ) :=
  ⟨X.A.C.per.choose_spec, X.A.C.per'.choose_spec⟩

/-- **The index at `y`.** -/
theorem index :
    ∃ (Ω' l : ℂ → ℂ) (ρ : ℝ),
      0 < ρ ∧
        ρ ≤ ‖y' - y‖ / 2 ∧
          ContinuousOn l (ball y ρ) ∧
            (∀ z ∈ ball y ρ, exp (l z) = z - y') ∧
              ContinuousOn Ω' (St ε) ∧
                (∀ s ∈ St ε, exp (Ω' s) = Φ s - y') ∧
                  (∀ s ∈ St ε, Ω' (s + 2 * π * I) = Ω' s + 2 * π * I) ∧
                    ∀ C : ℝ,
                      ∃ δ > 0, ∀ s ∈ Co0 C δ, s ∈ St ε ∧ Φ s ∈ ball y ρ ∧ Ω' s = l (Φ s) :=
  by
  obtain ⟨Ω₀, o1, o2, o3⟩ := X.Z.log y' X.hy'
  have hd : 0 < ‖y' - y‖ := norm_pos_iff.2 (sub_ne_zero.2 X.A.ne)
  set ρ := ‖y' - y‖ / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨l, l1, l2⟩ :=
    Cara.log_far (K := ball y ρ) (b := y') (c := y) (R := ρ)
      (fun z hz => by rwa [mem_ball_iff_norm] at hz)
      (by linarith)
        -- the cones
  have key : ∀ C : ℝ, ∃ δ > 0, ∀ s ∈ Co0 C δ, s ∈ St ε ∧ Φ s ∈ ball y ρ := fun C =>
    by
    obtain ⟨δ, hδ, h1⟩ := X.Z.cone C _ (ball_mem_nhds y hρ0)
    exact
      ⟨min δ ε, lt_min hδ X.Z.pos, fun s hs =>
        ⟨St_mono (min_le_right _ _) hs.1, h1 s (St_mono (min_le_left _ _) hs.1) hs.2⟩⟩
  choose d hd0 hd1 using key
  have hQ : ∀ C, ∀ s ∈ Co0 C (d C), ∀ s' ∈ Co0 C (d C), Ω₀ s - l (Φ s) = Ω₀ s' - l (Φ s') :=
    fun C s hs s' hs' =>
    by
    refine
      const_on (F := fun s => Ω₀ s - l (Φ s)) (co0_conn C (d C)) ?_ (fun s hs => ?_) hs hs'
    · exact
        (o1.mono fun s hs => (hd1 C s hs).1).sub
          (l1.comp (X.Z.cont.mono fun s hs => (hd1 C s hs).1) fun s hs => (hd1 C s hs).2)
    · obtain ⟨a1, a2⟩ := hd1 C s hs
      rw [exp_sub, o2 s a1, l2 _ a2, div_self]
      rw [← o2 s a1]; exact exp_ne_zero _
  have hx1 : ((d 1 / 2 : ℝ) : ℂ) ∈ Co0 1 (d 1) :=
    real_co0 le_rfl (half_pos (hd0 1)) (half_lt_self (hd0 1))
  set a := Ω₀ ((d 1 / 2 : ℝ) : ℂ) - l (Φ ((d 1 / 2 : ℝ) : ℂ)) with ha
  have hae : exp a = 1 := by
    obtain ⟨a1, a2⟩ := hd1 1 _ hx1
    rw [ha, exp_sub, o2 _ a1, l2 _ a2, div_self]
    rw [← o2 _ a1]; exact exp_ne_zero _
  refine
    ⟨fun s => Ω₀ s - a, l, ρ, hρ0, le_rfl, l1, l2, o1.sub continuousOn_const, fun s hs => by
      rw [exp_sub, hae, div_one, o2 s hs], fun s hs => by simp only; rw [o3 s hs]; ring,
      fun C => ?_⟩
  refine ⟨min (d (max C 1)) (d 1), lt_min (hd0 _) (hd0 _), fun s hs => ?_⟩
  have hs' : s ∈ Co0 (max C 1) (d (max C 1)) :=
    co0_mono (le_max_left _ _) (min_le_left _ _) hs
  obtain ⟨a1, a2⟩ := hd1 _ s hs'
  refine ⟨a1, a2, ?_⟩
  have hm : 0 < min (d (max C 1)) (d 1) := lt_min (hd0 _) (hd0 _)
  have hx : ((min (d (max C 1)) (d 1) / 2 : ℝ) : ℂ) ∈ Co0 1 (min (d (max C 1)) (d 1)) :=
    real_co0 le_rfl (half_pos hm) (half_lt_self hm)
  have h1 := hQ _ s hs' _ (co0_mono (le_max_right _ _) (min_le_left _ _) hx)
  have h2 := hQ 1 _ (co0_mono le_rfl (min_le_right _ _) hx) _ hx1
  rw [h2] at h1
  linear_combination h1

/-- the points near `K` that are not in the sector are near `y` -/
lemma off_near {V : Set ℂ} (hV : IsOpen V) (hy : y ∈ V) :
    ∃ δ > 0, ∀ s ∈ St δ, Φ s ∉ Sec (Rb c) y t t' → Φ s ∈ V :=
  by
  obtain ⟨δ, hδ, h1⟩ :=
    X.Z.near (Sec (Rb c) y t t' ∪ V) (X.A.secO.union hV) fun z hz =>
      by
      rcases X.A.clos (closure_mono X.A.sec'_sub (X.cl hz)) with h | h
      · exact Or.inl h
      · right; rw [X.A.pair_K h (X.fil hz)]; exact hy
  exact ⟨δ, hδ, fun s hs h => (h1 s hs).resolve_left h⟩

/-- outside of the sector the orbit stays outside, near `K` -/
lemma off_two :
    ∃ δ > 0,
      δ ≤ ε / 2 ∧ ∀ s ∈ St δ, Φ s ∉ Sec (Rb c) y t t' → Φ (2 * s) ∉ Sec (Rb c) y t t' :=
  by
  obtain ⟨V, hV, hVo, hVy⟩ := _root_.eventually_nhds_iff.1 X.loc
  obtain ⟨δ, hδ, h1⟩ := X.off_near hVo hVy
  refine
    ⟨min δ (ε / 2), lt_min hδ (half_pos X.Z.pos), min_le_right _ _, fun s hs h h2 => h ?_⟩
  rw [← X.Z.dyn s (St_mono (min_le_right _ _) hs)] at h2
  exact X.A.sec'_sub (hV _ (h1 s (St_mono (min_le_left _ _) hs) h) h2)

/-- the points of the complement of the sector that are not on the pair are interior -/
lemma off_int {z : ℂ} (h1 : z ∉ Sec (Rb c) y t t')
    (h2 : z ∉ ry (Rb c) y t ∪ ry (Rb c) y t') : ∀ᶠ w in 𝓝 z, w ∉ Sec (Rb c) y t t' :=
  by
  have h3 : z ∉ closure (Sec (Rb c) y t t') := fun h => (X.A.clos h).elim h1 h2
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h3] with w hw h using
    hw (subset_closure h)

/-- the points of the strip over a point of the pair -/
lemma on_pair {s : ℂ} (hs : s ∈ St ε) (h : Φ s ∈ ry (Rb c) y t ∪ ry (Rb c) y t') :
    ∃ u > 0, Gr c (Φ s) = u ∧ (Φ s = Rb c t u ∨ Φ s = Rb c t' u) :=
  by
  have hne : Φ s ≠ y := fun e => (X.Z.mem s hs).2 (e ▸ X.hy)
  rcases h with (h | ⟨u, hu, h⟩) | h | ⟨u, hu, h⟩
  · exact absurd h hne
  · exact ⟨u, hu, by rw [← h, X.A.X.gr _ _ hu], Or.inl h.symm⟩
  · exact absurd h hne
  · exact ⟨u, hu, by rw [← h, X.A.X.gr _ _ hu], Or.inr h.symm⟩

/-- **Outside of the sector `s` is in a cone at a point of `2πiℤ`.** -/
theorem off_cone :
    ∃ C > 0,
      ∃ δ > 0,
        ∀ s ∈ St δ, Φ s ∉ Sec (Rb c) y t t' → ∃ m : ℤ, ‖s - 2 * π * I * m‖ ≤ C * s.re :=
  by
  obtain ⟨Ω, l, ρ, hρ, -, l1, l2, o1, o2, o3, o4⟩ := X.index
  obtain ⟨σ, u₀, C₀, hu₀, a1, a2, a3, a4⟩ := X.lift_ray X.per'.1 X.A.C.land
  obtain ⟨σ', u₀', C₀', hu₀', b1, b2, b3, b4⟩ := X.lift_ray X.per'.2 X.A.C.land'
  have p : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have p0 : (0 : ℝ) < 2 ^ n := by
    positivity
      -- the size of the strip
  obtain ⟨d₁, hd₁, e1⟩ := X.off_near isOpen_ball (mem_ball_self hρ : y ∈ ball y ρ)
  obtain ⟨d₂, hd₂, hd₂ε, e2⟩ := X.off_two
  obtain ⟨d₃, hd₃, e3⟩ := o4 (max C₀ C₀')
  obtain ⟨u₁, hu₁, e4⟩ := a4 d₃ hd₃
  obtain ⟨u₁', hu₁', e4'⟩ := b4 d₃ hd₃
  obtain ⟨d₄, hd₄, e5⟩ :=
    X.pot (u₁ := min (min u₁ u₁') (min u₀ u₀') / 2 ^ n) (by positivity)
  set δ := min (min (d₁ / 2) d₂) d₄ with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ d₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ d₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ4 : δ ≤ d₄ := min_le_right _ _
  have hδε : δ ≤ ε / 2 := hδ2.trans hd₂ε
  have hε := X.Z.pos
  set A : Set ℂ := {s | s ∈ St δ ∧ Φ s ∉ Sec (Rb c) y t t'} with hA
  have hS1 : ∀ s ∈ St δ, s ∈ St ε ∧ 2 * s ∈ St ε ∧ 2 * s ∈ St d₁ := fun s hs =>
    ⟨St_mono (by linarith) hs, two_St (St_mono hδε hs), two_St (St_mono hδ1 hs)⟩
  have hA1 : ∀ s ∈ A, Φ s ∈ ball y ρ ∧ Φ (2 * s) ∈ ball y ρ := fun s hs =>
    ⟨e1 s (St_mono (by linarith) hs.1) hs.2,
      e1 _ (hS1 s hs.1).2.2 (e2 s (St_mono hδ2 hs.1) hs.2)⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → ℂ, ∀ s, Q s = Ω s - l (Φ s) := ⟨_, fun _ => rfl⟩
  have hQe : ∀ s ∈ St ε, Φ s ∈ ball y ρ → exp (Q s) = 1 := fun s hs h => by
    rw [hQ, exp_sub, o2 s hs, l2 _ h, div_self]; rw [← o2 s hs]; exact exp_ne_zero _
  have hQs : ∀ (m : ℤ), ∀ s ∈ St ε, Q (s + 2 * π * I * m) = Q s + 2 * π * I * m :=
    fun m s hs => by rw [hQ, hQ, shift_int o3 m s hs, X.per hs]; ring
  have hQc : ContinuousOn Q (St ε ∩ Φ ⁻¹' ball y ρ) :=
    ((o1.mono inter_subset_left).sub
          (l1.comp (X.Z.cont.mono inter_subset_left) fun s hs => hs.2)).congr
      fun s _ => hQ s
  have hQA : ContinuousOn Q A := hQc.mono fun s hs => ⟨(hS1 s hs.1).1, (hA1 s hs).1⟩
  have hQA2 : ContinuousOn (fun s => Q (2 * s)) A :=
    hQc.comp (by fun_prop) fun s hs =>
      ⟨(hS1 s hs.1).2.1, (hA1 s hs).2⟩
        -- on the rays
  have hray :
    ∀ {θ : ℝ} {τ : ℝ → ℂ} {v₀ B : ℝ},
      (∀ u ∈ Ioo 0 v₀, τ u ∈ St (ε / 2) ∧ Φ (τ u) = Rb c θ u ∧ ‖τ u‖ ≤ B * (τ u).re) →
        (∀ u, 0 < u → 2 ^ n * u < v₀ → 2 * τ u = τ (2 ^ n * u)) →
          B ≤ max C₀ C₀' →
            ∀ {v₁ : ℝ},
              (∀ u, 0 < u → u < v₁ → (τ u).re < d₃) →
                ∀ s ∈ St δ,
                  ∀ u,
                    0 < u →
                      2 ^ n * u < v₀ →
                        2 ^ n * u < v₁ → Φ s = Rb c θ u → Q (2 * s) - 2 * Q s = 0 :=
    by
    intro θ τ v₀ B f1 f2 hB v₁ f3 s hs u hu h1 h2 h3
    have h4 : u ≤ 2 ^ n * u := by nlinarith
    have g1 := f1 u ⟨hu, by linarith⟩
    have g2 := f1 (2 ^ n * u) ⟨mul_pos p0 hu, h1⟩
    have hz : ∀ v ∈ Ioo 0 v₀, v < v₁ → Q (τ v) = 0 := fun v hv hv' =>
      by
      have g := f1 v hv
      rw [hQ,
        (e3 (τ v)
              ⟨⟨g.1.1, f3 v hv.1 hv'⟩,
                g.2.2.trans (mul_le_mul_of_nonneg_right hB g.1.1.le)⟩).2.2,
        sub_self]
    have g3 : τ u ∈ St ε := St_mono (by linarith) g1.1
    obtain ⟨m, rfl⟩ := X.ovr g3 (hS1 s hs).1 (g1.2.1.trans h3.symm)
    have h5 : 2 * (τ u + 2 * π * I * m) = τ (2 ^ n * u) + 2 * π * I * ((2 * m : ℤ) : ℂ) :=
      by rw [← f2 u hu h1]; push_cast; ring
    rw [h5, hQs _ _ (St_mono (by linarith) g2.1), hQs _ _ g3,
      hz _ ⟨hu, by linarith⟩ (by linarith), hz _ ⟨mul_pos p0 hu, h1⟩ h2]
    push_cast; ring
  have hF : ∀ s ∈ A ∩ St δ, Q (2 * s) - 2 * Q s ∈ ({0} : Set ℂ) :=
    by
    refine
      clop (Str.St_convex δ).isPreconnected (Str.St_open δ)
        (fun s hs hs' => ⟨hs, fun h => ?_⟩)
        ((hQA2.sub (continuousOn_const.mul hQA)).mono inter_subset_left) (fun s hs => ?_)
        (fun s hs h => ?_) ?_
    · obtain ⟨w, hw, hw'⟩ :=
        mem_closure_iff_nhds.1 hs' _
          ((X.Z.cont.continuousAt ((Str.St_open ε).mem_nhds (hS1 s hs).1)).preimage_mem_nhds
            (X.A.secO.mem_nhds h))
      exact hw'.2 hw
    · rw [exp_sub, hQe _ (hS1 s hs.2).2.1 (hA1 s hs.1).2, two_mul, exp_add,
        hQe _ (hS1 s hs.2).1 (hA1 s hs.1).1];
      norm_num
    · have h2 : Φ s ∉ ry (Rb c) y t ∪ ry (Rb c) y t' := fun h3 =>
        h (by
            obtain ⟨u, hu, h4, h5⟩ := X.on_pair (hS1 s hs.2).1 h3
            have h6 := e5 s (St_mono hδ4 hs.2)
            rw [h4, lt_div_iff₀ p0, mul_comm, lt_min_iff, lt_min_iff, lt_min_iff] at h6
            rcases h5 with h5 | h5
            · exact hray a2 a3 (le_max_left _ _) e4 s hs.2 u hu h6.2.1 h6.1.1 h5
            · exact hray b2 b3 (le_max_right _ _) e4' s hs.2 u hu h6.2.2 h6.1.2 h5)
      filter_upwards [(Str.St_open δ).mem_nhds hs.2,
        (X.Z.cont.continuousAt ((Str.St_open ε).mem_nhds (hS1 s hs.2).1)).eventually
          (X.off_int hs.1.2 h2)] with
        w h3 h4 using ⟨h3, h4⟩
    · obtain ⟨n1, n2, n3, n4, n5⟩ := num X.A
      obtain ⟨u₂, hu₂, h1⟩ := X.reach X.A.l₃ X.hy' hδ0
      obtain ⟨s, hs, h2⟩ := h1 (u₂ / 2) (by positivity) (by linarith)
      exact
        ⟨s, hs, fun h =>
          absurd
            (X.A.X.mem_sec X.A.C.mem n2 (by linarith) ⟨by linarith, by linarith⟩
              (by positivity))
            (h2 ▸ h.2)⟩
          -- a fundamental domain
  set P : Set ℂ :=
    (Icc (δ / 4) (δ / 2) ×ℂ Icc 0 (2 * π)) ∩ {s | Φ s ∉ Sec (Rb c) y t t'} with hP
  have hP0 : Icc (δ / 4) (δ / 2) ×ℂ Icc 0 (2 * π) ⊆ St δ := fun s hs =>
    ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
  have hPc : IsCompact P :=
    by
    have h1 : IsCompact (Icc (δ / 4) (δ / 2) ×ℂ Icc 0 (2 * π)) :=
      isCompact_Icc.reProdIm isCompact_Icc
    exact
      (X.Z.cont.mono fun s hs => (hS1 s (hP0 hs)).1).preimage_isClosed_of_isClosed
          h1.isClosed X.A.secO.isClosed_compl |>
        fun h => h1.of_isClosed_subset h inter_subset_left
  have hPA : P ⊆ A := fun s hs => ⟨hP0 hs.1, hs.2⟩
  obtain ⟨B, hB⟩ :=
    (hPc.image_of_continuousOn (f := fun s => s - Q s)
        (continuousOn_id.sub (hQA.mono hPA))).isBounded.exists_norm_le
  have hB0 : ∀ s ∈ A, s.re ∈ Icc (δ / 4) (δ / 2) → ‖s - Q s‖ ≤ B := fun s hs hr =>
    by
    obtain ⟨m, m1, m2⟩ := to_strip s
    have h1 : s + 2 * π * I * m ∈ P :=
      ⟨⟨by rw [mem_preimage, m1]; exact hr, m2⟩, by
        rw [mem_ofPred_eq, X.per (hS1 s hs.1).1]; exact hs.2⟩
    have h2 := hB _ ⟨_, h1, rfl⟩
    simp only at h2
    rwa [hQs m s (hS1 s hs.1).1, add_sub_add_right_eq_sub] at h2
  have hB1 : 0 ≤ max B 1 := by positivity
  have hsm : ∀ r, δ / 4 ≤ r → B ≤ max B 1 / (δ / 4) * r := fun r hr =>
    by
    refine (le_max_left B 1).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; gcongr
  have key :
    ∀ j : ℕ,
      ∀ s ∈ A, δ / 4 / 2 ^ j ≤ s.re → s.re < δ / 2 → ‖s - Q s‖ ≤ max B 1 / (δ / 4) * s.re :=
    fun j => by
    induction j with
    | zero =>
      intro s hs h1 h2
      rw [pow_zero, div_one] at h1
      exact (hB0 s hs ⟨h1, h2.le⟩).trans (hsm _ h1)
    | succ j ih =>
      intro s hs h1 h2
      by_cases h3 : δ / 4 ≤ s.re
      · exact (hB0 s hs ⟨h3, h2.le⟩).trans (hsm _ h3)
      · push Not at h3
        have h4 : 2 * s ∈ A :=
          ⟨⟨by simpa using hs.1.1, by simp; linarith⟩, e2 s (St_mono hδ2 hs.1) hs.2⟩
        have h5 :=
          ih (2 * s) h4
            (by rw [pow_succ, ← div_div, div_le_iff₀ two_pos] at h1; simp; linarith)
            (by simp; linarith)
        have h6 : Q (2 * s) = 2 * Q s := sub_eq_zero.1 (hF s ⟨hs, hs.1⟩)
        rw [h6, ← mul_sub, norm_mul] at h5
        simp at h5; linarith
  refine ⟨max B 1 / (δ / 4), by positivity, δ / 2, by positivity, fun s hs h => ?_⟩
  have hsA : s ∈ A := ⟨St_mono (by linarith) hs, h⟩
  obtain ⟨m, hm⟩ := int_of_exp (hQe s (hS1 s hsA.1).1 (hA1 s hsA).1)
  obtain ⟨j, hj⟩ :=
    exists_pow_lt_of_lt_one (div_pos hs.1 (by positivity : 0 < δ / 4))
      (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨m, ?_⟩
  rw [← hm]
  refine key j s hsA ?_ hs.2
  rw [inv_pow, lt_div_iff₀ (by positivity)] at hj
  rw [div_eq_inv_mul]; exact hj.le

end Ctx
end MLC.Pb
