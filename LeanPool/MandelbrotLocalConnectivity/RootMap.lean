/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Sides
public import LeanPool.MandelbrotLocalConnectivity.Centers
public import LeanPool.MandelbrotLocalConnectivity.SatRoot
public import LeanPool.MandelbrotLocalConnectivity.Linearize

/-! # The dynamics at the root of a satellite component: [Jas26b, Section 10.2 and Lemma 10.2(b)]

`rootFacts` proves `Centers.RootFacts`, the hypothesis of `Centers.section_10'` on the parabolic
parameter `ψ(1)`, from accepted facts only; `section_10''` is
`section_10'` without it. The three facts that the paper adds to the literature are proved here:

* `exists_dyn`, `root_dyn` (field `Dyn.phases`): the Fatou component `D₀` of `0` has exact period
  `n = k n₋`. On a component the orbits converge to the parabolic point from
  one direction (`dir_const`); `f^(n₋ s)` multiplies the direction by `ξ^s ≠ 1`.
* `Dyn.normal_form`, `drift`, `Dyn.rootModel`, `root_model`: the return on `D₀` is `a (v - 1/v) +
  β` in the half-plane, and `a = 1`, `β = 0`. The normal form is proved
  by hand (no theorem on Blaschke products is used): `0` is the only preimage of the critical
  value in `D₀` (`Dyn.one_zero`), since a Fatou component without `0` contains no
  two opposite points (`no_opposite`).
* `rays_fixed`: the rays that land on the parabolic cycle are fixed by `f^n`. In the Fatou
  coordinate of a repelling petal a ray of period `m` under `f^n` is a curve
  invariant under the translation by `m`; such a curve meets its translate by `1` (`chord`), and
  rays of different angles are disjoint. This replaces the argument
  with the order of the finitely many rays in a gap, so the finiteness of their number is not
  needed.

Hypotheses, all ACCEPTED: `Flower` (Leau-Fatou, with Fatou coordinates), `ParaJordan` (Fatou
components of parabolic quadratic polynomials are Jordan domains),
`OneCycle` (one non-repelling cycle), `Centers.RaysLand` (landing of rays). -/

@[expose] public section

section
open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.RootMap

/-! ## A curve that is invariant under a translation meets its other translates -/

lemma small_turn {θ : ℝ → ℝ} (hθ : Continuous θ) {φ : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Real.cos (θ t - φ)) : |θ 1 - θ 0| < π := by
  -- otherwise `cos` has a zero between
  have key : ∀ a b : ℝ, a + π ≤ b → ∃ y ∈ Icc a b, Real.cos (y - φ) = 0 := fun a b hab =>
    by
    have hp := Real.pi_pos
    obtain ⟨n, hn1, hn2⟩ : ∃ n : ℤ, a - φ ≤ n * π + π / 2 ∧ n * π + π / 2 < a - φ + π :=
      by
      refine ⟨⌈(a - φ - π / 2) / π⌉, ?_, ?_⟩
      · have := Int.le_ceil ((a - φ - π / 2) / π); rw [div_le_iff₀ hp] at this; linarith
      · have := Int.ceil_lt_add_one ((a - φ - π / 2) / π)
        have h2 : (⌈(a - φ - π / 2) / π⌉ : ℝ) * π < ((a - φ - π / 2) / π + 1) * π :=
          mul_lt_mul_of_pos_right this hp
        rw [add_mul, div_mul_cancel₀ _ hp.ne'] at h2; linarith
    refine ⟨n * π + π / 2 + φ, ⟨by linarith, by linarith⟩, ?_⟩
    rw [add_sub_cancel_right, Real.cos_eq_zero_iff]; exact ⟨n, by ring⟩
  by_contra! hcon
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  rcases le_abs.1 hcon with h1 | h1
  · obtain ⟨y, hy, h2⟩ := key (θ 0) (θ 1) (by linarith)
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc h01 hθ.continuousOn hy
    exact (h t ht).ne' h2
  · obtain ⟨y, hy, h2⟩ := key (θ 1) (θ 0) (by linarith)
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' h01 hθ.continuousOn hy
    exact (h t ht).ne' h2

/-- the two-dimensional intermediate value theorem (Poincaré-Miranda) on the unit square -/
theorem miranda {F : ℝ × ℝ → ℂ} (hF : Continuous F) (hl : ∀ t ∈ Icc (0 : ℝ) 1, (F (0, t)).re < 0)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (F (1, t)).re)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (F (s, 0)).im) (ht : ∀ s ∈ Icc (0 : ℝ) 1, (F (s, 1)).im < 0) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, F (s, t) = 0 := by
  by_contra! hcon
  let π₀ : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hπc : Continuous π₀ := by fun_prop
  have hπm : ∀ x, π₀ x ∈ Icc (0 : ℝ) 1 := fun x => ⟨le_max_left _ _, max_le zero_le_one
      (min_le_left _ _)⟩
  have hπi : ∀ x ∈ Icc (0 : ℝ) 1, π₀ x = x := fun x hx => by simp only [π₀]; rw [min_eq_right
      hx.2, max_eq_right hx.1]
  obtain ⟨L, hL, hLe⟩ := Sides.exists_log2 (H := fun p : ℝ × ℝ => F (π₀ p.1, π₀ p.2))
      (by fun_prop) fun p => hcon _ (hπm _) _ (hπm _)
  have hre : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (F (s, t)).re = Real.exp (L (s,
      t)).re * Real.cos (L (s, t)).im ∧
      (F (s, t)).im = Real.exp (L (s, t)).re * Real.sin (L (s, t)).im := fun s hs t ht => by
    have := hLe (s, t)
    simp only [hπi s hs, hπi t ht] at this
    rw [← this]; exact ⟨exp_re _, exp_im _⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have him : ∀ g : ℝ → ℝ × ℝ, Continuous g → Continuous fun t => (L (g t)).im := fun g hg =>
      continuous_im.comp (hL.comp hg)
  have pos : ∀ {x y : ℝ}, 0 < Real.exp x * y → 0 < y := fun h => (mul_pos_iff_of_pos_left
      (Real.exp_pos _)).1 h
  have neg : ∀ {x y : ℝ}, Real.exp x * y < 0 → 0 < -y := fun {x y} h => (mul_pos_iff_of_pos_left
      (Real.exp_pos x)).1 (by linarith)
  -- signs on the sides
  have sr : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Real.cos (L (1, t)).im := fun t h => pos (by
      rw [← (hre 1 h1 t h).1]; exact hr t h)
  have sl : ∀ t ∈ Icc (0 : ℝ) 1, 0 < -Real.cos (L (0, t)).im := fun t h => neg (by
      rw [← (hre 0 h0 t h).1]; exact hl t h)
  have sb : ∀ s ∈ Icc (0 : ℝ) 1, 0 < Real.sin (L (s, 0)).im := fun s h => pos (by
      rw [← (hre s h 0 h0).2]; exact hb s h)
  have st : ∀ s ∈ Icc (0 : ℝ) 1, 0 < -Real.sin (L (s, 1)).im := fun s h => neg (by
      rw [← (hre s h 1 h1).2]; exact ht s h)
  have ar := small_turn (θ := fun t => (L (1, t)).im) (him _ (by fun_prop)) (φ := 0)
      fun t h => by simpa using sr t h
  have al := small_turn (θ := fun t => (L (0, t)).im) (him _ (by fun_prop)) (φ := π)
      fun t h => by rw [Real.cos_sub_pi]; exact sl t h
  have ab := small_turn (θ := fun s => (L (s, 0)).im) (him _ (by fun_prop)) (φ := π / 2)
      fun s h => by rw [Real.cos_sub_pi_div_two]; exact sb s h
  have at' := small_turn (θ := fun s => (L (s, 1)).im) (him _ (by fun_prop)) (φ := -(π / 2))
      fun s h => by
    rw [sub_neg_eq_add, Real.cos_add_pi_div_two]; exact st s h
  -- all four turns are in the same direction
  have turn : ∀ x : ℝ, |x| < π → Real.sin x < 0 → x < 0 := fun x h1 h2 => by
    by_contra! h3; exact absurd (Real.sin_nonneg_of_nonneg_of_le_pi h3 (abs_lt.1 h1).2.le)
        (not_le.2 h2)
  have t1 := turn _ ar (by
    rw [Real.sin_sub]
    nlinarith [mul_pos (st 1 h1) (sr 0 h0), mul_pos (sr 1 h1) (sb 1 h1)])
  have t2 := turn ((L (0, 1)).im - (L (1, 1)).im) (by rw [abs_sub_comm]; exact at') (by
    rw [Real.sin_sub]; nlinarith [mul_pos (st 0 h0) (sr 1 h1), mul_pos (sl 1 h1) (st 1 h1)])
  have t3 := turn ((L (0, 0)).im - (L (0, 1)).im) (by rw [abs_sub_comm]; exact al) (by
    rw [Real.sin_sub]; nlinarith [mul_pos (sb 0 h0) (sl 1 h1), mul_pos (sl 0 h0) (st 0 h0)])
  have t4 := turn _ ab (by
    rw [Real.sin_sub]
    nlinarith [mul_pos (sb 1 h1) (sl 0 h0), mul_pos (sr 0 h0) (sb 0 h0)])
  linarith

/--
**A curve that is invariant under the translation by `m` meets its translate by `1`.** This
replaces the argument "`fⁿ` preserves the linear order of
the finitely many rays in each gap" in [Jas26b, Section 10.2]. -/
theorem chord {a : ℝ → ℂ} (ha : Continuous a) {P m : ℝ} (hP : 0 < P) (hm : 0 < m)
    (hper : ∀ t, a (t + P) = a t - m) : ∃ s t, a s = a t + 1 :=
  by
  have himp : Function.Periodic (fun t => (a t).im) P := fun t => by simp [hper]
  have hrep : Function.Periodic (fun t => (a t).re + m / P * t) P := fun t => by
    simp only [hper, sub_re, ofReal_re]; field_simp; ring
  have himc : Continuous fun t => (a t).im := continuous_im.comp ha
  have hrec : Continuous fun t => (a t).re + m / P * t := by have := continuous_re.comp ha; fun_prop
  obtain ⟨t₁, -, h1⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := P)).exists_isMinOn ⟨0, le_rfl, hP.le⟩
      himc.continuousOn
  obtain ⟨t₂, ht₂, h2⟩ :=
    (isCompact_Icc (a := t₁) (b := t₁ + P)).exists_isMaxOn ⟨t₁, le_rfl, by linarith⟩
      himc.continuousOn
  have hmin : ∀ t, (a t₁).im ≤ (a t).im := fun t =>
    by
    obtain ⟨y, hy, e⟩ := himp.exists_mem_Ico₀ hP t
    rw [e]; exact h1 (Ico_subset_Icc_self hy)
  have hmax : ∀ t, (a t).im ≤ (a t₂).im := fun t =>
    by
    obtain ⟨y, hy, e⟩ := himp.exists_mem_Ico hP t t₁
    rw [e]; exact h2 (Ico_subset_Icc_self hy)
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := P)).exists_bound_of_continuousOn hrec.continuousOn
  have hCb : ∀ t, |(a t).re + m / P * t| ≤ C := fun t =>
    by
    obtain ⟨y, hy, e⟩ := hrep.exists_mem_Ico₀ hP t
    rw [e]; exact hC y (Ico_subset_Icc_self hy)
  obtain ⟨C', hC'⟩ :=
    (isCompact_Icc (a := t₁) (b := t₂)).exists_bound_of_continuousOn
      (continuous_re.comp ha).continuousOn
  set S := (|C| + |C'| + 2) * (P / m) with hS
  have hSm : m / P * S = |C| + |C'| + 2 := by rw [hS]; field_simp
  let pr : ℝ → ℝ := fun τ => max t₁ (min t₂ τ)
  have hprc : Continuous pr := by fun_prop
  have hprm : ∀ τ, pr τ ∈ Icc t₁ t₂ := fun τ =>
    ⟨le_max_left _ _, max_le ht₂.1 (min_le_left _ _)⟩
  let Λ : ℝ → ℂ := fun τ => a (pr τ) + 1 + ((τ - pr τ : ℝ) : ℂ) * I
  have hΛc : Continuous Λ := by fun_prop
  have hΛre : ∀ τ, |(Λ τ).re| ≤ |C'| + 1 := fun τ =>
    by
    have h3 : |(a (pr τ)).re| ≤ C' := hC' _ (hprm τ)
    have e : (Λ τ).re = (a (pr τ)).re + 1 := by simp [Λ]
    rw [e]
    have := abs_add_le (a (pr τ)).re 1
    rw [abs_one] at this; linarith [le_abs_self C']
  have hΛim : ∀ τ, (Λ τ).im = (a (pr τ)).im + (τ - pr τ) := fun τ => by simp [Λ]
  have plo : ∀ τ, τ ≤ t₁ → pr τ = t₁ := fun τ h => by
    simp only [pr]
    rw [min_eq_right (h.trans ht₂.1), max_eq_left h]
  have phi : ∀ τ, t₂ ≤ τ → pr τ = t₂ := fun τ h => by
    simp only [pr]
    rw [min_eq_left h, max_eq_right ht₂.1]
  have pmid : ∀ τ ∈ Icc t₁ t₂, pr τ = τ := fun τ h => by
    simp only [pr]
    rw [min_eq_right h.2, max_eq_right h.1]
  let σ : ℝ → ℝ := fun s => S - 2 * S * s
  let τ : ℝ → ℝ := fun t => (t₁ - 1) + (t₂ - t₁ + 2) * t
  have hcc := le_abs_self C
  obtain ⟨s, -, t, -, h3⟩ :=
    miranda (F := fun p => a (σ p.1) - Λ (τ p.2)) (by fun_prop)
      (fun t _ => by
        have e : σ 0 = S := by simp [σ]
        have h4 := abs_le.1 (hCb S); have h5 := abs_le.1 (hΛre (τ t))
        simp only [e, sub_re]; linarith [h4.2, h5.1])
      (fun t _ => by
        have e : σ 1 = -S := by simp only [σ]; ring
        have h4 := abs_le.1 (hCb (-S)); have h5 := abs_le.1 (hΛre (τ t))
        have h6 : m / P * -S = -(|C| + |C'| + 2) := by rw [mul_neg, hSm]
        simp only [e, sub_re]; linarith [h4.1, h5.2])
      (fun s _ => by
        have e : τ 0 = t₁ - 1 := by simp [τ]
        simp only [e, sub_im]; rw [hΛim, plo _ (by linarith)]; linarith [hmin (σ s)])
      (fun s _ => by
        have e : τ 1 = t₂ + 1 := by simp only [τ]; ring
        simp only [e, sub_im]; rw [hΛim, phi _ (by linarith)]; linarith [hmax (σ s)])
  have h4 : a (σ s) = Λ (τ t) := sub_eq_zero.1 h3
  have h5 := congrArg im h4
  rw [hΛim] at h5
  by_cases h6 : τ t ∈ Icc t₁ t₂
  · refine ⟨σ s, τ t, ?_⟩
    rw [h4]; simp only [Λ]; rw [pmid _ h6]; simp
  · exfalso
    rcases lt_or_ge (τ t) t₁ with h7 | h7
    · rw [plo _ h7.le] at h5; linarith [hmin (σ s)]
    · have h8 : t₂ < τ t := by by_contra! h9; exact h6 ⟨h7, h9⟩
      rw [phi _ h8.le] at h5; linarith [hmax (σ s)]

end MLC.RootMap
end

section
open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.RootMap
open MLC.Delay MLC.FinOrb MLC.Centers

/-! ## The flower theorem -/

/--
the orbit of `z` under `g = f_c^n` converges to `α` from the direction `v`: `k^(1/N) (g^k(z) - α)
→ v`
-/
def Dir (c α : ℂ) (n N : ℕ) (v z : ℂ) : Prop :=
  Tendsto (fun k : ℕ => (((k : ℝ) ^ (1 / (N : ℝ)) : ℝ) : ℂ) * ((f c)^[n * k] z - α)) atTop
    (𝓝 v)

/--
The conclusions of the flower theorem for `g = f_c^n` at `α`, with `g(α + u) = α + u + a u^(N+1) +
…`.
-/
structure Flow (c α a : ℂ) (n N : ℕ) : Prop where
  /--
  an orbit that converges to `α` without landing on it does so from one of the `N` attraction
  vectors
  -/
  dir :
    ∀ z,
      Tendsto (fun k => (f c)^[n * k] z) atTop (𝓝 α) →
        (∀ k, (f c)^[n * k] z ≠ α) → ∃ v, N * a * v ^ N = -1 ∧ Dir c α n N v z
  /-- the parabolic basins are open -/
  opn : ∀ v, N * a * v ^ N = -1 → IsOpen {z | Dir c α n N v z}
  /--
  the attracting petals, in the inverse `χ` of the Fatou coordinate, and the critical point in the
  immediate basin
  -/
  petal :
    ∀ v,
      N * a * v ^ N = -1 →
        ∃ (χ : ℂ → ℂ) (R : ℝ),
          DifferentiableOn ℂ χ {w | R < w.re} ∧
            (∀ w : ℂ, R < w.re → (f c)^[n] (χ w) = χ (w + 1)) ∧
              (∀ w : ℂ, R < w.re → Dir c α n N v (χ w)) ∧
                (∀ z,
                    Dir c α n N v z → ∃ (m : ℕ) (w : ℂ), R < w.re ∧ (f c)^[n * m] z = χ w) ∧
                  ∃ κ ∈ connectedComponentIn {z | Dir c α n N v z} (χ ((R + 1 : ℝ) : ℂ)),
                    deriv (f c)^[n] κ = 0
  /-- the `N` repelling petals `Q j` with their Fatou coordinates `φ j` -/
  rep :
    ∃ (Q : Fin N → Set ℂ) (φ : Fin N → ℂ → ℂ),
      ∃ U ∈ 𝓝 α,
        (∀ j, IsOpen (Q j)) ∧
          (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
            (∀ z ∈ U, z ≠ α → (∃ v, N * a * v ^ N = -1 ∧ Dir c α n N v z) ∨ ∃ j, z ∈ Q j) ∧
              (∀ j, ∀ z ∈ U, (f c)^[n] z ∈ Q j → z ∈ Q j) ∧
                ∀ j,
                  ContinuousOn (φ j) (Q j) ∧
                    InjOn (φ j) (Q j) ∧
                      ∀ z ∈ Q j, (f c)^[n] z ∈ Q j → φ j ((f c)^[n] z) = φ j z + 1

/--
**The Leau-Fatou flower theorem with Fatou coordinates.** PROVED (`Flw.flower`): Milnor, *Dynamics
in One Complex Variable* [Mil90, Section 7: 7.2, 7.7, 7.10], in the
3rd edition Lemma 10.1 (orbits converge from an attraction vector), Theorem 10.7 (flower theorem:
`N` attracting and `N` repelling petals whose union with `α` is a
neighbourhood; petals of the same kind are disjoint; a repelling petal is an attracting petal of
the local inverse), Theorem 10.9 (Fatou coordinate of a petal,
an injective solution of `φ(g z) = φ(z) + 1`, whose image contains a half-plane for a suitable
attracting petal), Theorem 10.15 (every immediate basin
contains a critical point). It is stated for the iterates `g = f_c^n`. -/
def Flower : Prop :=
  ∀ (c α : ℂ) (n N : ℕ) (a : ℂ),
    0 < n →
      0 < N →
        a ≠ 0 →
          (fun u => (f c)^[n] (α + u) - α - u - a * u ^ (N + 1)) =O[𝓝 0]
              (fun u => u ^ (N + 2)) →
            Flow c α a n N

/-- the form of the theorem used in `MLC/SatRoot.lean` -/
lemma Flower.leauFatou (hF : Flower) : SatRoot.LeauFatou := fun c α n N a hn hN ha h v hv => by
  obtain ⟨χ, R, -, -, -, -, κ, h1, h2⟩ := (hF c α n N a hn hN ha h).petal v hv
  exact ⟨κ, h2, connectedComponentIn_subset _ _ h1⟩

/-! ## Components of the interior of the filled Julia set -/

variable {c α v z : ℂ} {n N : ℕ}

lemma dir_zero (hN : 0 < N) :
    Tendsto (fun k : ℕ => ((((k : ℝ) ^ (1 / (N : ℝ)) : ℝ) : ℂ))⁻¹) atTop (𝓝 0) :=
  by
  have h : Tendsto (fun k : ℕ => (k : ℝ) ^ (1 / (N : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have := (Complex.continuous_ofReal.tendsto 0).comp h.inv_tendsto_atTop
  simpa [Function.comp_def] using this

lemma dir_ne {k : ℕ} (hk : 0 < k) : ((((k : ℝ) ^ (1 / (N : ℝ)) : ℝ) : ℂ)) ≠ 0 := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  exact_mod_cast (Real.rpow_pos_of_pos this _).ne'

lemma Dir.lim (h : Dir c α n N v z) (hN : 0 < N) :
    Tendsto (fun k => (f c)^[n * k] z) atTop (𝓝 α) :=
  by
  have h2 := ((dir_zero hN).mul h).add_const α
  rw [zero_mul, zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [inv_mul_cancel_left₀ (dir_ne hk), sub_add_cancel]

/--
a holomorphic map that commutes with `g` and fixes `α` multiplies the direction by its derivative
-/
lemma Dir.map (h : Dir c α n N v z) (hN : 0 < N) {F : ℂ → ℂ} {μ : ℂ} (hF : HasDerivAt F μ α)
    (hα : F α = α) (hcom : ∀ k, (f c)^[n * k] (F z) = F ((f c)^[n * k] z)) :
    Dir c α n N (μ * v) (F z) :=
  by
  have h1 : ContinuousAt (dslope F α) α := continuousAt_dslope_same.2 hF.differentiableAt
  have h2 : Tendsto (fun k => dslope F α ((f c)^[n * k] z)) atTop (𝓝 μ) := by
    have := h1.tendsto.comp (h.lim hN); rwa [dslope_same, hF.deriv] at this
  refine (h2.mul h).congr fun k => ?_
  have := sub_smul_dslope F α ((f c)^[n * k] z)
  rw [smul_eq_mul, hα] at this
  rw [hcom, ← this]; ring

lemma iter_mul (k : ℕ) (z : ℂ) : (f c)^[n * k] z = ((f c)^[n])^[k] z := by rw [Function.iterate_mul]

lemma Gr_of_lim (hn : 0 < n) (hα : (f c)^[n] α = α)
    (h : Tendsto (fun k => (f c)^[n * k] z) atTop (𝓝 α)) : Gr c z = 0 :=
  by
  have h0 : Gr c α = 0 := by
    have := Gr_iter c α n
    rw [hα] at this
    have h2 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two hn.ne'
    nlinarith
  by_contra hne
  have hpos : 0 < Gr c z := lt_of_le_of_ne (Gr_nonneg _ _) (Ne.symm hne)
  have h1 := ((Gr_continuous c).tendsto α).comp h
  rw [h0] at h1
  obtain ⟨k, hk⟩ := (h1.eventually (gt_mem_nhds hpos)).exists
  simp only [Function.comp, Gr_iter] at hk
  have h2 : (1 : ℝ) ≤ 2 ^ (n * k) := one_le_pow₀ one_le_two
  nlinarith

/--
**Vitali**: if the orbits of points that accumulate at a point of a connected open part of the
Fatou set converge to `α`, all orbits do
-/
lemma vitali {V : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V) (hVK : V ⊆ intK c)
    {S : Set ℂ} {x₀ : ℂ} (hx₀ : x₀ ∈ V) (hS : ∃ᶠ x in 𝓝[≠] x₀, x ∈ S)
    (h : ∀ x ∈ S, Tendsto (fun k => (f c)^[n * k] x) atTop (𝓝 α)) :
    TendstoLocallyUniformlyOn (fun k => (f c)^[n * k]) (fun _ => α) atTop V :=
  by
  refine Lin.tendstoLocallyUniformlyOn_const hV hVc (fun x hx => ?_) hx₀ hS h
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV x hx
  refine
    ⟨r, hr, 1 + ‖c‖,
      Eventually.of_forall fun k =>
        ⟨((differentiable_f c).iterate _).differentiableOn, fun w hw => ?_⟩⟩
  exact norm_le_of_Gr' (interior_subset (iter_intK (hVK (hrV hw)) _))

/-- a parabolic point that attracts an orbit is in the Julia set -/
lemma notMem_intK (hd : HasDerivAt (f c)^[n] 1 α) (hα : (f c)^[n] α = α)
    (h : Tendsto (fun k => (f c)^[n * k] z) atTop (𝓝 α)) (hne : ∀ k, (f c)^[n * k] z ≠ α) :
    α ∉ intK c := fun hK =>
  by
  have hVo : IsOpen (connectedComponentIn (intK c) α) :=
    (isOpen_intK c).connectedComponentIn
  have hαV := mem_connectedComponentIn hK
  have h1 :=
    vitali (S := range fun k => (f c)^[n * k] z) hVo isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) hαV
      (by
        have : Tendsto (fun k => (f c)^[n * k] z) atTop (𝓝[≠] α) :=
          tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall hne⟩
        exact this.frequently (Eventually.of_forall fun k => mem_range_self k).frequently)
      (by
        rintro _ ⟨i, rfl⟩
        refine (h.comp (tendsto_add_atTop_nat i)).congr fun k => ?_
        simp only [Function.comp]; rw [← Function.iterate_add_apply, mul_add])
  have h2 :=
    (h1.deriv
          (Eventually.of_forall fun k => ((differentiable_f c).iterate _).differentiableOn)
          hVo).tendsto_at
      hαV
  have h3 : ∀ k, deriv (f c)^[n * k] α = 1 := fun k => by
    rw [Function.iterate_mul]; simpa using (HasDerivAt.iterate α hd hα k).deriv
  simp only [Function.comp, h3, deriv_const] at h2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

/--
**On a component of the Fatou set the orbits converge to the parabolic point from one direction**
("the attracting petal that is eventually reached is locally
constant", proof of [Jas26b, Lemma 10.2(b)]) -/
lemma dir_const {a : ℂ} (Fl : Flow c α a n N) (hN : 0 < N) (hd : HasDerivAt (f c)^[n] 1 α)
    (hα : (f c)^[n] α = α) {S : Set ℂ} (hS : IsPreconnected S) (hSK : S ⊆ intK c) {z₀ : ℂ}
    (h0 : z₀ ∈ S) (hv : N * a * v ^ N = -1) (hz : Dir c α n N v z₀) :
    ∀ z ∈ S, Dir c α n N v z :=
  by
  have v0 : ∀ v, N * a * v ^ N = -1 → v ≠ 0 := fun v hv h => by
    rw [h, zero_pow hN.ne', mul_zero] at hv; norm_num at hv
  have hne : ∀ k, (f c)^[n * k] z₀ ≠ α := fun k hk =>
    by
    refine v0 v hv (tendsto_nhds_unique hz (tendsto_const_nhds.congr' ?_))
    filter_upwards [eventually_ge_atTop k] with m hm
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [mul_add, Nat.add_comm (n * k), Function.iterate_add_apply, hk, iter_mul,
      Function.iterate_fixed hα, sub_self, mul_zero]
  have hJ : α ∉ intK c := notMem_intK hd hα (hz.lim hN) hne
  set V := connectedComponentIn (intK c) z₀
  have hVo : IsOpen V := (isOpen_intK c).connectedComponentIn
  have h0V : z₀ ∈ V := mem_connectedComponentIn (hSK h0)
  have hVK : V ⊆ intK c := connectedComponentIn_subset _ _
  have hAo := Fl.opn v hv
  have h1 :=
    vitali hVo isPreconnected_connectedComponentIn hVK h0V (S := {z | Dir c α n N v z})
      (Eventually.frequently (mem_nhdsWithin_of_mem_nhds (hAo.mem_nhds hz))) fun x hx =>
      Dir.lim hx hN
  have hsub : V ⊆ {z | Dir c α n N v z} :=
    by
    refine
      IsPreconnected.subset_left_of_subset_union (v :=
        ⋃ v' ∈ {v' : ℂ | v' ≠ v ∧ N * a * v' ^ N = -1}, {z | Dir c α n N v' z}) hAo
        (isOpen_biUnion fun v' hv' => Fl.opn v' hv'.2) ?_ (fun z hz => ?_) ⟨z₀, h0V, hz⟩
        isPreconnected_connectedComponentIn
    · rw [Set.disjoint_left]; intro z h2 h3
      obtain ⟨v', hv', h4⟩ := mem_iUnion₂.1 h3
      exact hv'.1 (tendsto_nhds_unique h4 h2)
    · obtain ⟨v', h2, h3⟩ :=
        Fl.dir z (h1.tendsto_at hz) fun k hk =>
          hJ (by rw [← hk]; exact iter_intK (hVK hz) _)
      by_cases e : v' = v
      · subst e; exact Or.inl h3
      · exact Or.inr (mem_iUnion₂.2 ⟨v', ⟨e, h2⟩, h3⟩)
  exact fun z hzS => hsub (hS.subset_connectedComponentIn h0 hSK hzS)

/-! ## The basin of the critical point at a parabolic parameter -/

/--
The dynamics on `D₀ = basin c 0` at a parabolic parameter: `D₀` is invariant under `g = f_c^n`,
has exact period `n`, and the critical orbit converges to a
point `x₀` of the boundary through a petal `χ`. -/
structure Dyn (c : ℂ) (n : ℕ) (x₀ : ℂ) (χ : ℂ → ℂ) (R : ℝ) (m : ℕ) (w₀ : ℂ) : Prop where
  pos : 0 < n
  zero : (0 : ℂ) ∈ basin c 0
  maps : MapsTo (f c)^[n] (basin c 0) (basin c 0)
  phases : ∀ j : ℕ, 0 < j → j < n → (f c)^[j] 0 ∉ basin c 0
  lim : Tendsto (fun k => (f c)^[n * k] 0) atTop (𝓝 x₀)
  bdry : x₀ ∈ frontier (basin c 0)
  fix : (f c)^[n] x₀ = x₀
  χd : DifferentiableOn ℂ χ {w | R < w.re}
  χm : ∀ w : ℂ, R < w.re → χ w ∈ basin c 0
  χg : ∀ w : ℂ, R < w.re → (f c)^[n] (χ w) = χ (w + 1)
  w₀R : R < w₀.re
  start : (f c)^[n * m] 0 = χ w₀

theorem exists_dyn (hF : Flower) {ξ : ℂ} {nm k : ℕ} (hα : IsCycle c nm α ξ) (hk : 0 < k)
    (hξ : IsPrimitiveRoot ξ k) (hn : n = nm * k) : ∃ x₀ χ R m w₀, Dyn c n x₀ χ R m w₀ :=
  by
  have hnm := hα.pos
  have hn0 : 0 < n := by rw [hn]; exact Nat.mul_pos hnm hk
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hk.ne'
  have hdm : HasDerivAt (f c)^[nm] ξ α :=
    by
    have h1 := ((differentiable_f c).iterate nm).differentiableAt (x := α) |>.hasDerivAt
    rwa [hα.mult] at h1
  have hpow : ∀ s : ℕ, (f c)^[nm * s] α = α ∧ HasDerivAt (f c)^[nm * s] (ξ ^ s) α :=
    fun s => by
    rw [Function.iterate_mul]
    exact ⟨Function.iterate_fixed hα.fix s, HasDerivAt.iterate α hdm hα.fix s⟩
  have hfix : (f c)^[n] α = α := by rw [hn]; exact (hpow k).1
  have hd : HasDerivAt (f c)^[n] 1 α := by rw [hn]; have := (hpow k).2; rwa [hξ.pow_eq_one] at this
  obtain ⟨a, ha, hO⟩ := hF.leauFatou.nondeg hnm hk hα.per hξ hdm
  rw [← hn] at hO
  have Fl := hF c α n k a hn0 hk ha hO
  obtain ⟨v, hv0, hv⟩ := SatRoot.exists_attr hk ha
  obtain ⟨χ, R, hχd, hχg, hχA, hχ, κ, hκB, hκ⟩ := Fl.petal v hv
  set A := {z | Dir c α n k v z} with hA
  have hAK : A ⊆ intK c :=
    interior_maximal (fun z hz => Gr_of_lim hn0 hfix (Dir.lim hz hk)) (Fl.opn v hv)
  have hne : ∀ z ∈ A, ∀ i, (f c)^[n * i] z ≠ α := fun z hz i hi =>
    by
    refine
      hv0
        (tendsto_nhds_unique (show Dir c α n k v z from hz) (tendsto_const_nhds.congr' ?_))
    filter_upwards [eventually_ge_atTop i] with m hm
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [mul_add, Nat.add_comm (n * i), Function.iterate_add_apply, hi, iter_mul,
      Function.iterate_fixed hfix, sub_self, mul_zero]
  have hR1 : R < (((R + 1 : ℝ) : ℂ)).re := by rw [ofReal_re]; linarith
  have hJ : α ∉ intK c := notMem_intK hd hfix (Dir.lim (hχA _ hR1) hk) (hne _ (hχA _ hR1))
  set B := connectedComponentIn A (χ ((R + 1 : ℝ) : ℂ)) with hB
  have hBA : B ⊆ A := connectedComponentIn_subset _ _
  have hχB : ∀ w : ℂ, R < w.re → χ w ∈ B := fun w hw =>
    by
    have h1 : IsPreconnected (χ '' {w | R < w.re}) :=
      (convex_halfSpace_re_gt R).isPreconnected.image _ hχd.continuousOn
    exact
      h1.subset_connectedComponentIn (mem_image_of_mem _ hR1)
        (MapsTo.image_subset (t := A) fun w hw => hχA w hw) (mem_image_of_mem _ hw)
  have hc : ∀ i, Continuous (f c)^[i] := fun i =>
    ((differentiable_f c).iterate i).continuous
  have hBpc : IsPreconnected B := isPreconnected_connectedComponentIn
  have hgB : ∀ z ∈ B, (f c)^[n] z ∈ B :=
    by
    have h1 : IsPreconnected ((f c)^[n] '' B) := hBpc.image _ (hc n).continuousOn
    have h2 : (f c)^[n] '' B ⊆ intK c :=
      image_subset_iff.2 fun z hz => iter_intK (hAK (hBA hz)) n
    have h3 : χ (((R + 1 : ℝ) : ℂ) + 1) ∈ (f c)^[n] '' B := ⟨_, hχB _ hR1, hχg _ hR1⟩
    have hR2 : R < (((R + 1 : ℝ) : ℂ) + 1).re := by rw [add_re, ofReal_re, one_re]; linarith
    have h4 := dir_const Fl hk hd hfix h1 h2 h3 hv (hχA _ hR2)
    have h5 : connectedComponentIn A (χ (((R + 1 : ℝ) : ℂ) + 1)) = B :=
      (connectedComponentIn_eq (hχB _ hR2)).symm
    exact fun z hz => by
      rw [← h5]
      exact
        h1.subset_connectedComponentIn h3 (fun z hz => h4 z hz)
          (mem_image_of_mem _ hz)
            -- the critical point
  rw [(iter_deriv c κ n).deriv, Finset.prod_eq_zero_iff] at hκ
  obtain ⟨j, hj, hj0⟩ := hκ
  rw [Finset.mem_range] at hj
  have hj0' : (f c)^[j] κ = 0 := (mul_eq_zero.1 hj0).resolve_left two_ne_zero
  have com : ∀ i l z, (f c)^[i] ((f c)^[l] z) = (f c)^[l] ((f c)^[i] z) := fun i l z => by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
  set S := (f c)^[j] '' B with hS
  have hSpc : IsPreconnected S := hBpc.image _ (hc j).continuousOn
  have hSK : S ⊆ intK c := image_subset_iff.2 fun z hz => iter_intK (hAK (hBA hz)) j
  have h0S : (0 : ℂ) ∈ S := ⟨κ, hκB, hj0'⟩
  have hSD : S ⊆ basin c 0 := hSpc.subset_connectedComponentIn h0S hSK
  have hDK : basin c 0 ⊆ intK c := connectedComponentIn_subset _ _
  have hDpc : IsPreconnected (basin c 0) := isPreconnected_connectedComponentIn
  have hmaps : MapsTo (f c)^[n] (basin c 0) (basin c 0) :=
    by
    have h1 : IsPreconnected ((f c)^[n] '' basin c 0) := hDpc.image _ (hc n).continuousOn
    have h2 : (f c)^[n] '' basin c 0 ⊆ intK c :=
      image_subset_iff.2 fun z hz => iter_intK (hDK hz) n
    have h3 : (f c)^[n] 0 ∈ basin c 0 := hSD ⟨(f c)^[n] κ, hgB κ hκB, by rw [com, hj0']⟩
    have h4 : connectedComponentIn (intK c) ((f c)^[n] 0) = basin c 0 :=
      (connectedComponentIn_eq h3).symm
    exact fun z hz => by
      rw [← h4]
      exact
        h1.subset_connectedComponentIn (mem_image_of_mem _ (hSD h0S)) h2
          (mem_image_of_mem _ hz)
  have hlim : Tendsto (fun k => (f c)^[n * k] 0) atTop (𝓝 ((f c)^[j] α)) :=
    by
    refine (((hc j).tendsto α).comp (Dir.lim (hBA hκB) hk)).congr fun i => ?_
    simp only [Function.comp]; rw [com, hj0']
  have hxJ : (f c)^[j] α ∉ intK c := fun h =>
    hJ
      (by
        have := iter_intK h (n - j)
        rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hj.le, hfix] at this)
  obtain ⟨m, w₀, hw₀, hm⟩ := hχ κ (hBA hκB)
  refine
    ⟨(f c)^[j] α, fun w => (f c)^[j] (χ w), R, m, w₀, hn0, hSD h0S, hmaps,
      fun i hi hin hiD => ?_, hlim, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, hw₀, ?_⟩
  · -- the components have exact period `n`
    have h1 : IsPreconnected ((f c)^[n - j] '' basin c 0) :=
      hDpc.image _ (hc _).continuousOn
    have h2 : (f c)^[n - j] '' basin c 0 ⊆ intK c :=
      image_subset_iff.2 fun z hz => iter_intK (hDK hz) _
    have hy : (f c)^[n - j] 0 = (f c)^[n] κ := by
      rw [← hj0', ← Function.iterate_add_apply, Nat.sub_add_cancel hj.le]
    have h3 : Dir c α n k v ((f c)^[n - j] 0) := by rw [hy]; exact hBA (hgB κ hκB)
    have h4 :=
      dir_const Fl hk hd hfix h1 h2 (mem_image_of_mem _ (hSD h0S)) hv h3 _
        (mem_image_of_mem _ hiD)
    rw [com] at h4
    set y := (f c)^[n - j] 0
    have h5 : (f c)^[i] α = α :=
      by
      refine
        tendsto_nhds_unique (((hc i).tendsto α).comp (h3.lim hk))
          ((h4.lim hk).congr fun l => ?_)
      simp only [Function.comp]; rw [com]
    have h6 : nm ∣ i := by rw [← hα.per]; exact Function.IsPeriodicPt.minimalPeriod_dvd h5
    obtain ⟨s, rfl⟩ := h6
    have h7 := h3.map hk (hpow s).2 (hpow s).1 fun l => com _ _ _
    have h8 : ξ ^ s = 1 :=
      mul_right_cancel₀ hv0 ((tendsto_nhds_unique h7 h4).trans (one_mul v).symm)
    have h9 : s < k := lt_of_mul_lt_mul_left (by rwa [← hn]) (Nat.zero_le nm)
    exact hξ.pow_ne_one_of_pos_of_lt (pos_of_mul_pos_right hi hnm.le).ne' h9 h8
  · refine mem_closure_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    rw [iter_mul]; exact hmaps.iterate k (hSD h0S)
  · exact fun h => hxJ (hDK (interior_subset h))
  · rw [com, hfix]
  · exact ((differentiable_f c).iterate j).comp_differentiableOn hχd
  · exact fun w hw => hSD (mem_image_of_mem _ (hχB w hw))
  · exact fun w hw => by rw [com, hχg w hw]
  · rw [← hj0', com, hm]

end MLC.RootMap
end

section
open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.RootMap

/-! ## The iteration `v ↦ a (v - 1/v) + β` in the half-plane -/

/-- a sequence with `y_{j+1} ≤ y_j (1 + K/(j+1)²)` is bounded -/
lemma prod_bdd {y : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hy : ∀ j, 0 ≤ y j) (h : ∀ j, y (j + 1)
    ≤ y j * (1 + K / ((j : ℝ) + 1) ^ 2)) :
    ∀ j, y j ≤ y 0 * Real.exp (2 * K) := by
  have key : ∀ j : ℕ, y j ≤ y 0 * Real.exp (2 * K * (1 - 1 / ((j : ℝ) + 1))) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have h1 : 1 + K / ((j : ℝ) + 1) ^ 2 ≤ Real.exp (2 * K / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by
        refine le_trans ?_ (Real.add_one_le_exp _)
        rw [add_comm]; gcongr ?_ + 1
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hK (mul_nonneg hj.le (Nat.cast_nonneg j : (0 : ℝ) ≤ j))]
      calc y (j + 1) ≤ y j * (1 + K / ((j : ℝ) + 1) ^ 2) := h j
        _ ≤ (y 0 * Real.exp (2 * K * (1 - 1 / ((j : ℝ) + 1)))) * Real.exp (2 * K / (((j : ℝ) + 1)
            * ((j : ℝ) + 2))) :=
          mul_le_mul ih h1 (by positivity) (by have := hy 0; positivity)
        _ = _ := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; field_simp; ring
  refine fun j => (key j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hy 0))
  have : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
  nlinarith [mul_nonneg hK this]

/-- **Lemma 10.2(b), the values of the constants**: if the orbit `v_j` of a map `a (v - 1/v) + β`
of the half-plane tends to `∞` and the hyperbolic distances between
consecutive points tend to `0`, then `a = 1` and `β = 0`. -/
theorem drift {v : ℕ → ℂ} {a β : ℝ} (ha : 0 < a) (him : ∀ j, 0 < (v j).im) (hv : ∀ j, v (j + 1) =
    a * (v j - 1 / v j) + β)
    (hinf : Tendsto (fun j => ‖v j‖) atTop atTop) (hρ : Tendsto (fun j => ‖v (j + 1)
        - v j‖ / ‖v (j + 1) - conj (v j)‖) atTop (𝓝 0)) : a = 1 ∧ β = 0 := by
  have v0 : ∀ j, v j ≠ 0 := fun j h => by
    have hpos := him j
    rw [h, zero_im] at hpos
    exact lt_irrefl _ hpos
  have hden : ∀ j, 0 < ‖v (j + 1) - conj (v j)‖ := fun j => norm_pos_iff.2 fun h => by
    have := congrArg im h; simp only [sub_im, conj_im, zero_im] at this; linarith [him j,
        him (j + 1)]
  have hinv : Tendsto (fun j => 1 / v j) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; simp only [one_div, norm_inv]; exact
        hinf.inv_tendsto_atTop
  have a1 : a = 1 := by
    by_contra hne
    have h1 : 0 < |a - 1| := abs_pos.2 (sub_ne_zero.2 hne)
    set M := |β| + a with hM
    have hM0 : 0 < M := by positivity
    -- far out the quotient is at least `|a - 1| / (2 (a + 2))`
    have h2 : ∀ᶠ j in atTop, |a - 1| / (2 * (a + 2)) ≤ ‖v (j + 1) - v j‖ / ‖v (j + 1)
        - conj (v j)‖ := by
      filter_upwards [hinf.eventually_ge_atTop (max 1 (2 * M / |a - 1|)), hinf.eventually_ge_atTop
          M] with j h3 h4
      have h5 : 1 ≤ ‖v j‖ := (le_max_left _ _).trans h3
      have h6 : 2 * M ≤ |a - 1| * ‖v j‖ := by have := (le_max_right _ _).trans h3; rwa
          [div_le_iff₀' h1] at this
      have h7 : ‖(β : ℂ) - a / v j‖ ≤ M := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_real, Real.norm_eq_abs, norm_div, norm_real, Real.norm_of_nonneg ha.le]
        have : a / ‖v j‖ ≤ a := div_le_self ha.le h5
        linarith
      have e1 : v (j + 1) - v j = ((a - 1 : ℝ) : ℂ) * v j + (β - a / v j) :=
          by rw [hv]; push_cast; ring
      have e2 : v (j + 1) - conj (v j) = a * v j + (β - a / v j) - conj (v j) := by rw [hv]; ring
      have h8 : |a - 1| * ‖v j‖ - M ≤ ‖v (j + 1) - v j‖ := by
        have := norm_sub_le_norm_add (((a - 1 : ℝ) : ℂ) * v j) (β - a / v j)
        rw [← e1, norm_mul, norm_real, Real.norm_eq_abs] at this; linarith
      have h9 : ‖v (j + 1) - conj (v j)‖ ≤ (a + 2) * ‖v j‖ := by
        rw [e2]
        refine (norm_sub_le _ _).trans ?_
        have := norm_add_le (a * v j) (β - a / v j)
        rw [norm_mul, norm_real, Real.norm_of_nonneg ha.le] at this
        rw [norm_conj]; linarith
      rw [div_le_div_iff₀ (by positivity) (hden j)]
      nlinarith [mul_le_mul_of_nonneg_left h9 h1.le]
    exact absurd (ge_of_tendsto hρ h2) (not_le.2 (by positivity))
  refine ⟨a1, ?_⟩
  subst a1
  by_contra hβ
  have hβ' : 0 < |β| := abs_pos.2 hβ
  have hstep : ∀ j, v (j + 1) - v j = β - 1 / v j := fun j => by rw [hv, ofReal_one]; ring
  have h1 : Tendsto (fun j => ‖v (j + 1) - v j‖) atTop (𝓝 |β|) := by
    have := (tendsto_const_nhds (x := (β : ℂ)).sub hinv).norm
    rw [sub_zero, norm_real, Real.norm_eq_abs] at this
    exact this.congr fun j => by rw [hstep]
  -- the real parts grow linearly
  have hsg : β / |β| * β = |β| := by rw [div_mul_eq_mul_div, ← abs_mul_abs_self, mul_div_assoc,
      div_self hβ'.ne', mul_one]
  set σ := β / |β| with hσ
  have hσ1 : |σ| = 1 := by rw [hσ, abs_div, abs_abs, div_self hβ'.ne']
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hinf.eventually_ge_atTop (2 / |β|))
  have hre : ∀ j ≥ J, σ * (v j).re + |β| / 2 ≤ σ * (v (j + 1)).re := fun j hj => by
    have h2 : (v (j + 1)).re = (v j).re + β - (1 / v j).re := by
      have := congrArg re (hstep j); simp only [sub_re, ofReal_re] at this ⊢; linarith
    have h3 : |σ * (1 / v j).re| ≤ |β| / 2 := by
      rw [abs_mul, hσ1, one_mul]
      refine (abs_re_le_norm _).trans ?_
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.2 (v0 j))]
      have := hJ j hj; rw [div_le_iff₀ hβ'] at this; linarith
    rw [h2]; nlinarith [(abs_le.1 h3).2]
  have hlin : ∀ i : ℕ, σ * (v J).re + i * (|β| / 2) ≤ σ * (v (J + i)).re := fun i => by
    induction i with
    | zero => simp
    | succ i ih => have := hre (J + i) (by omega); push_cast; rw [← add_assoc]; linarith
  obtain ⟨L, hL⟩ := exists_nat_ge ((|σ * (v J).re| + |β| / 2) / (|β| / 2))
  rw [div_le_iff₀ (by positivity)] at hL
  have hbig : ∀ i : ℕ, ((i : ℝ) + 1) * (|β| / 2) ≤ ‖v (J + L + i)‖ := fun i => by
    have h2 := hlin (L + i); rw [← add_assoc] at h2; push_cast at h2
    have h3 : σ * (v (J + L + i)).re ≤ ‖v (J + L + i)‖ := by
      refine (le_abs_self _).trans ?_; rw [abs_mul, hσ1, one_mul]; exact abs_re_le_norm _
    have h4 := neg_abs_le (σ * (v J).re)
    nlinarith
  -- so the imaginary parts are bounded
  have him' : ∀ j, (v (j + 1)).im = (v j).im * (1 + 1 / ‖v j‖ ^ 2) := fun j => by
    have h2 := congrArg im (hstep j)
    have h3 : (1 / v j).im = -(v j).im / ‖v j‖ ^ 2 := by rw [one_div, inv_im, normSq_eq_norm_sq]
    rw [sub_im, sub_im, ofReal_im, h3] at h2
    rw [mul_add, mul_one, mul_one_div]; linear_combination h2
  have hb := prod_bdd (y := fun i => (v (J + L + i)).im) (K := 4 / |β| ^ 2) (by positivity)
      (fun j => (him _).le) (fun i => by
    change (v (J + L + i + 1)).im ≤ _
    rw [him']
    refine mul_le_mul_of_nonneg_left ?_ (him _).le
    gcongr 1 + ?_
    have h2 : (((i : ℝ) + 1) * (|β| / 2)) ^ 2 ≤ ‖v (J + L + i)‖ ^ 2 := pow_le_pow_left₀ (by
        positivity) (hbig i) 2
    calc 1 / ‖v (J + L + i)‖ ^ 2 ≤ 1 / (((i : ℝ) + 1) * (|β| / 2)) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) h2
      _ = _ := by field_simp; norm_num)
  set M := (v (J + L + 0)).im * Real.exp (2 * (4 / |β| ^ 2)) with hM
  have hM0 : 0 ≤ M := mul_nonneg (him _).le (Real.exp_pos _).le
  -- and the quotient does not tend to zero
  have h2 : ∀ᶠ j in atTop, |β| / 2 / (2 * |β| + 2 * M) ≤ ‖v (j + 1) - v j‖ / ‖v (j + 1)
      - conj (v j)‖ := by
    filter_upwards [h1.eventually (Ioo_mem_nhds (by linarith : |β| / 2 < |β|) (by linarith : |β| <
        2 * |β|)), eventually_ge_atTop (J + L)] with j h3 h4
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h4
    have h5 := hb i
    have h6 : ‖v (J + L + i + 1) - conj (v (J + L + i))‖ ≤ 2 * |β| + 2 * M := by
      have e : v (J + L + i + 1) - conj (v (J + L + i)) = (v (J + L + i + 1) - v (J + L + i))
          + ((2 * (v (J + L + i)).im : ℝ) : ℂ) * I := by
        have := sub_conj (v (J + L + i)); rw [← this]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg
        (by have := him (J + L + i); positivity)]
      exact add_le_add h3.2.le (by linarith)
    exact div_le_div₀ (norm_nonneg _) h3.1.le (hden _) h6
  exact absurd (ge_of_tendsto hρ h2) (not_le.2 (by positivity))

/--
**Schwarz-Pick**: a holomorphic map of a right half-plane into the upper half-plane contracts, so
the distances between the images of `w + j` and `w + j + 1`
tend to zero ("by comparison with the translation in a petal") -/
lemma rho {h : ℂ → ℂ} {R : ℝ} {w₀ : ℂ} (hd : DifferentiableOn ℂ h {w | R < w.re})
    (hm : ∀ w : ℂ, R < w.re → 0 < (h w).im) :
    Tendsto
      (fun j : ℕ => ‖h (w₀ + j + 1) - h (w₀ + j)‖ / ‖h (w₀ + j + 1) - conj (h (w₀ + j))‖)
      atTop (𝓝 0) :=
  by
  have hlim : Tendsto (fun j : ℕ => 1 / (w₀.re + j - R)) atTop (𝓝 0) :=
    by
    have h1 : Tendsto (fun j : ℕ => w₀.re - R + (j : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    refine h1.inv_tendsto_atTop.congr fun j => ?_
    simp only [Pi.inv_apply, one_div]; congr 1; ring
  refine squeeze_zero' (Eventually.of_forall fun j => by positivity) ?_ hlim
  obtain ⟨J, hJ⟩ := exists_nat_gt (1 + R - w₀.re)
  filter_upwards [eventually_ge_atTop J] with j hj
  have hj' : (J : ℝ) ≤ j := by exact_mod_cast hj
  set z := w₀ + j with hz
  set r := w₀.re + j - R with hr
  have hr1 : 1 < r := by linarith
  have hsub : ball z r ⊆ {w | R < w.re} := fun w hw =>
    by
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := (abs_lt.1 ((abs_re_le_norm (w - z)).trans_lt hw)).1
    have h2 : z.re = w₀.re + j := by simp [hz]
    rw [sub_re, h2] at h1; change R < w.re; linarith
  have hzR := hm z (hsub (mem_ball_self (by linarith)))
  set ζ := h z with hζ
  have hden : ∀ w : ℂ, 0 < w.im → w - conj ζ ≠ 0 := fun w hw h => by
    have := congrArg im h; simp only [sub_im, conj_im, zero_im] at this; linarith
  have h1 :=
    Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := fun w => (h w - ζ) / (h w - conj ζ))
      (c := z) (R₁ := r) (R₂ := 1) (z := z + 1)
      (((hd.mono hsub).sub_const _).div ((hd.mono hsub).sub_const _) fun w hw =>
        hden _ (hm w (hsub hw)))
      (fun w hw => by
        have h2 := hm w (hsub hw)
        rw [mem_closedBall, dist_eq_norm, ← hζ, sub_self, zero_div, sub_zero, norm_div]
        refine div_le_one_of_le₀ ?_ (norm_nonneg _)
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
        simp only [sub_re, sub_im, conj_re, conj_im]
        nlinarith [mul_pos h2 hzR])
      (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_one]; exact hr1)
  simp only [dist_eq_norm, ← hζ, sub_self, zero_div, sub_zero, add_sub_cancel_left,
    norm_one, mul_one] at h1
  rwa [norm_div] at h1

end MLC.RootMap
end

section
open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.RootMap
open MLC.Delay MLC.FinOrb MLC.Centers

/-! ## Moebius maps of the disk -/

/-- `z ↦ (z - p)/(1 - pBar z)` -/
noncomputable def mob (p z : ℂ) : ℂ := (z - p) / (1 - conj p * z)

lemma mob_id (p z : ℂ) :
    ‖1 - conj p * z‖ ^ 2 - ‖z - p‖ ^ 2 = (1 - ‖p‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
  by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im]
  ring

variable {p z : ℂ}

lemma mob_den (hp : ‖p‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - conj p * z ≠ 0 := fun h => by
  have h1 : ‖conj p * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, norm_conj] at h1
  nlinarith [norm_nonneg p, norm_nonneg z]

lemma mob_norm (hp : ‖p‖ < 1) (hz : ‖z‖ ≤ 1) :
    (1 - ‖mob p z‖ ^ 2) * ‖1 - conj p * z‖ ^ 2 = (1 - ‖p‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
  by
  have h := norm_ne_zero_iff.2 (mob_den hp hz)
  rw [← mob_id, mob, norm_div, div_pow, sub_mul, one_mul,
    div_mul_cancel₀ _ (pow_ne_zero 2 h)]

lemma mob_sq (hp : ‖p‖ < 1) : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]

lemma mob_le (hp : ‖p‖ < 1) (hz : ‖z‖ ≤ 1) : ‖mob p z‖ ≤ 1 :=
  by
  have h := mob_norm hp hz
  have h1 : 0 < ‖1 - conj p * z‖ ^ 2 := by have := norm_pos_iff.2 (mob_den hp hz); positivity
  have h2 : 0 ≤ (1 - ‖p‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
    mul_nonneg (mob_sq hp).le (by nlinarith [norm_nonneg z])
  rw [← h] at h2
  have := nonneg_of_mul_nonneg_left h2 h1
  nlinarith [norm_nonneg (mob p z)]

lemma mob_lt (hp : ‖p‖ < 1) (hz : ‖z‖ < 1) : ‖mob p z‖ < 1 := by
  have h := mob_norm hp hz.le
  have h2 := mul_pos (mob_sq hp) (mob_sq hz)
  rw [← h] at h2
  have := pos_of_mul_pos_left h2 (by positivity)
  nlinarith [norm_nonneg (mob p z)]

lemma mob_one (hp : ‖p‖ < 1) (hz : ‖z‖ = 1) : ‖mob p z‖ = 1 := by
  have h := mob_norm hp hz.le
  rw [hz] at h
  have h1 : ‖1 - conj p * z‖ ^ 2 ≠ 0 := by have := norm_pos_iff.2 (mob_den hp hz.le); positivity
  have h2 : 1 - ‖mob p z‖ ^ 2 = 0 := (mul_eq_zero.1 (h.trans (by ring))).resolve_right h1
  nlinarith [norm_nonneg (mob p z)]

lemma mob_mob (hp : ‖p‖ < 1) (hz : ‖z‖ ≤ 1) : mob (-p) (mob p z) = z :=
  by
  have h1 := mob_den hp hz
  have h2 : ((1 : ℂ) - p * conj p) ≠ 0 := by
    rw [mul_conj, normSq_eq_norm_sq]; exact_mod_cast (mob_sq hp).ne'
  rw [mob, mob, map_neg]
  generalize conj p = q at *
  have e1 : (z - p) / (1 - q * z) - -p = z * (1 - p * q) / (1 - q * z) := by
    rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]; ring
  have e2 : 1 - -q * ((z - p) / (1 - q * z)) = (1 - p * q) / (1 - q * z) := by
    rw [eq_div_iff h1, sub_mul, mul_assoc, div_mul_cancel₀ _ h1]; ring
  rw [e1, e2, div_div_div_cancel_right₀ h1, mul_div_assoc, div_self h2, mul_one]

lemma mob_mob' (hp : ‖p‖ < 1) (hz : ‖z‖ ≤ 1) : mob p (mob (-p) z) = z := by
  have := mob_mob (p := -p) (by rwa [norm_neg]) hz; rwa [neg_neg] at this

lemma mob_diffAt (hp : ‖p‖ < 1) (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ (mob p) z := by
  unfold mob;
  exact
    (by fun_prop : DifferentiableAt ℂ (fun z => z - p) z).div (by fun_prop) (mob_den hp hz)

/-! ## Charts of Jordan domains -/

/-- a map into the closed disk converges if its image under the chart does -/
lemma lift_tendsto {Ψ : ℂ → ℂ} (h : JordanChart Ψ) {ι : Type*} {l : Filter ι} {u : ι → ℂ}
    {y : ℂ} (hu : ∀ᶠ i in l, u i ∈ closedBall (0 : ℂ) 1) (hy : y ∈ closedBall (0 : ℂ) 1)
    (hl : Tendsto (fun i => Ψ (u i)) l (𝓝 (Ψ y))) : Tendsto u l (𝓝 y) :=
  by
  rw [tendsto_iff_ultrafilter]
  intro 𝒰 h𝒰
  obtain ⟨y', hy', h1⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (𝒰.map u)
      (le_principal_iff.2 (Ultrafilter.mem_map.2 (h𝒰 hu)))
  have h1' : Tendsto u 𝒰 (𝓝 y') := h1
  have h2 : Tendsto u 𝒰 (𝓝[closedBall 0 1] y') := tendsto_nhdsWithin_iff.2 ⟨h1', h𝒰 hu⟩
  have h3 := tendsto_nhds_unique ((h.cont y' hy').tendsto.comp h2) (hl.mono_left h𝒰)
  rw [← h.inj hy' hy h3]; exact h1'

/-- the chart can be normalized by the images of `0` and `1` -/
lemma normalize {Ψ : ℂ → ℂ} (h : JordanChart Ψ) {D : Set ℂ} (himg : Ψ '' ball 0 1 = D)
    {z₀ x₀ : ℂ} (hz : z₀ ∈ D) {b₁ : ℂ} (hb₁ : ‖b₁‖ = 1) (hx : x₀ = Ψ b₁) :
    ∃ Ψ' : ℂ → ℂ, JordanChart Ψ' ∧ Ψ' '' ball 0 1 = D ∧ Ψ' 0 = z₀ ∧ Ψ' 1 = x₀ :=
  by
  rw [← himg] at hz
  obtain ⟨b₀, hb₀, rfl⟩ := hz
  rw [mem_ball_zero_iff] at hb₀
  have hb₀' : ‖-b₀‖ < 1 := by rwa [norm_neg]
  set μ := mob b₀ b₁
  have hμ : ‖μ‖ = 1 := mob_one hb₀ hb₁
  have hμ0 : μ ≠ 0 := fun h => by rw [h, norm_zero] at hμ; norm_num at hμ
  have hm : ∀ z, ‖μ * z‖ = ‖z‖ := fun z => by rw [norm_mul, hμ, one_mul]
  have hin : ∀ z, ‖z‖ ≤ 1 → ‖μ * z‖ ≤ 1 := fun z hz => by rwa [hm]
  have hd : ∀ z, ‖z‖ ≤ 1 → DifferentiableAt ℂ (fun z => mob (-b₀) (μ * z)) z := fun z hz =>
    DifferentiableAt.comp (g := mob (-b₀)) (f := fun z => μ * z) z
      (mob_diffAt hb₀' (hin z hz)) (by fun_prop)
  have hmc : MapsTo (fun z => mob (-b₀) (μ * z)) (closedBall 0 1) (closedBall 0 1) :=
    fun z hz => by rw [mem_closedBall_zero_iff] at hz ⊢; exact mob_le hb₀' (hin z hz)
  have hmb : MapsTo (fun z => mob (-b₀) (μ * z)) (ball 0 1) (ball 0 1) := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢; exact mob_lt hb₀' (by rwa [hm])
  refine ⟨fun z => Ψ (mob (-b₀) (μ * z)), ⟨?_, fun x hx y hy e => ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact
      h.cont.comp
        (fun z hz => (hd z (mem_closedBall_zero_iff.1 hz)).continuousAt.continuousWithinAt)
        hmc
  · have h1 := congrArg (mob b₀) (h.inj (hmc hx) (hmc hy) e)
    simp only at h1
    rw [mob_mob' hb₀ (hin x (mem_closedBall_zero_iff.1 hx)),
      mob_mob' hb₀ (hin y (mem_closedBall_zero_iff.1 hy))] at h1
    exact mul_left_cancel₀ hμ0 h1
  · exact
      h.diff.comp (fun z hz => (hd z (mem_ball_zero_iff.1 hz).le).differentiableWithinAt)
        hmb
  · rw [← himg]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem _ (hmb hz)
    · rintro _ ⟨b, hb, rfl⟩
      rw [mem_ball_zero_iff] at hb
      refine ⟨μ⁻¹ * mob b₀ b, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, norm_inv, hμ, inv_one, one_mul];
        exact mob_lt hb₀ hb
      · simp only; rw [mul_inv_cancel_left₀ hμ0, mob_mob hb₀ hb.le]
  · simp [mob]
  · simp only [mul_one]; rw [hx, mob_mob hb₀ hb₁.le]

/-! ## Degree two: the normal form in the half-plane -/

lemma theta_sub {F : ℂ → ℂ} {d x : ℂ} (h : HasDerivAt F d x) (hd : d ≠ 0) :
    (fun z => F z - F x) =Θ[𝓝 x] fun z => z - x :=
  by
  refine ⟨h.differentiableAt.isBigO_sub, ?_⟩
  have h1 : Tendsto (fun z => (dslope F x z)⁻¹) (𝓝 x) (𝓝 d⁻¹) :=
    by
    have := (continuousAt_dslope_same.2 h.differentiableAt).tendsto
    rw [dslope_same, h.deriv] at this; exact this.inv₀ hd
  have h2 := (h1.isBigO_one ℂ).mul (Asymptotics.isBigO_refl (fun z => F z - F x) (𝓝 x))
  simp only [one_mul] at h2
  refine h2.congr' ?_ EventuallyEq.rfl
  have h3 : ∀ᶠ z in 𝓝 x, dslope F x z ≠ 0 :=
    by
    have := (continuousAt_dslope_same.2 h.differentiableAt).tendsto
    rw [dslope_same, h.deriv] at this; exact this.eventually_ne hd
  filter_upwards [h3] with z hz
  have := sub_smul_dslope F x z
  rw [smul_eq_mul] at this; rw [← this]; field_simp

/--
a continuous function on the closed disk that is holomorphic inside, of modulus one on the circle,
with one zero, at `0`, which has order two, is `λ b²`
-/
lemma eq_sq {G : ℂ → ℂ} (hc : ContinuousOn G (closedBall 0 1))
    (hd : DifferentiableOn ℂ G (ball 0 1)) (h1 : ∀ b, ‖b‖ = 1 → ‖G b‖ = 1)
    (hz : ∀ b ∈ ball (0 : ℂ) 1, G b = 0 → b = 0) (hΘ : G =Θ[𝓝 0] fun b => b ^ 2) :
    ∃ lam : ℂ, ∀ b ∈ closedBall (0 : ℂ) 1, G b = lam * b ^ 2 :=
  by
  have hb0 : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have hcb0 : closedBall (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := closedBall_mem_nhds _ one_pos
  have G0 : G 0 = 0 := by
    obtain ⟨C, hC⟩ := hΘ.1.bound
    have := hC.self_of_nhds
    simpa using this
  have hG' : deriv G 0 = 0 :=
    by
    have h2 : HasDerivAt G 0 0 :=
      by
      rw [hasDerivAt_iff_isLittleO]
      simp only [G0, sub_zero, smul_zero]
      exact
        hΘ.1.trans_isLittleO
          (by simpa using (Asymptotics.isLittleO_pow_id (𝕜 := ℂ) (n := 2) one_lt_two))
    exact h2.deriv
  set K := dslope G 0
  set H := dslope K 0 with hH
  have hKd : DifferentiableOn ℂ K (ball 0 1) := (differentiableOn_dslope hb0).2 hd
  have hKc : ContinuousOn K (closedBall 0 1) :=
    (continuousOn_dslope hcb0).2 ⟨hc, hd.differentiableAt hb0⟩
  have hHd : DifferentiableOn ℂ H (ball 0 1) := (differentiableOn_dslope hb0).2 hKd
  have hHc : ContinuousOn H (closedBall 0 1) :=
    (continuousOn_dslope hcb0).2 ⟨hKc, hKd.differentiableAt hb0⟩
  have e : ∀ b, G b = b ^ 2 * H b := fun b =>
    by
    have h4 : K 0 = 0 := by change dslope G 0 0 = 0; rw [dslope_same, hG']
    have h2 : (b - 0) • K b = G b - G 0 := sub_smul_dslope G 0 b
    have h3 : (b - 0) • H b = K b - K 0 := sub_smul_dslope K 0 b
    rw [smul_eq_mul, sub_zero, G0, sub_zero] at h2
    rw [smul_eq_mul, sub_zero, h4, sub_zero] at h3
    rw [← h2, ← h3]; ring
  have H0 : H 0 ≠ 0 := fun h =>
    by
    have h2 : (fun b : ℂ => b ^ 2) =o[𝓝 0] fun b : ℂ => b ^ 2 :=
      by
      refine hΘ.2.trans_isLittleO ?_
      have h3 : Tendsto H (𝓝 0) (𝓝 0) := by have := (hHc.continuousAt hcb0).tendsto; rwa [h] at this
      have h4 :=
        (Asymptotics.isBigO_refl (fun b : ℂ => b ^ 2) (𝓝 0)).mul_isLittleO
          ((Asymptotics.isLittleO_one_iff ℂ).2 h3)
      simp only [mul_one] at h4
      exact h4.congr_left fun b => (e b).symm
    refine Asymptotics.isLittleO_irrefl ?_ h2
    have h3 : ∀ᶠ b : ℂ in 𝓝[≠] 0, b ^ 2 ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with b hb using pow_ne_zero 2 hb
    exact h3.frequently.filter_mono nhdsWithin_le_nhds
  have Hne : ∀ b ∈ closedBall (0 : ℂ) 1, H b ≠ 0 := fun b hb h =>
    by
    have h2 : G b = 0 := by rw [e, h, mul_zero]
    rcases (mem_closedBall_zero_iff.1 hb).lt_or_eq with h3 | h3
    · have := hz b (mem_ball_zero_iff.2 h3) h2; rw [this] at h; exact H0 h
    · have := h1 b h3; rw [h2, norm_zero] at this; exact zero_ne_one this
  have Hone : ∀ b ∈ sphere (0 : ℂ) 1, ‖H b‖ = 1 := fun b hb =>
    by
    have hb' := mem_sphere_zero_iff_norm.1 hb
    have := h1 b hb'; rwa [e, norm_mul, norm_pow, hb', one_pow, one_mul] at this
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hfr : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball _ one_ne_zero
  have D1 : DiffContOnCl ℂ H (ball 0 1) := ⟨hHd, by rwa [hcl]⟩
  have D2 : DiffContOnCl ℂ (fun b => (H b)⁻¹) (ball 0 1) :=
    ⟨hHd.inv fun b hb => Hne b (ball_subset_closedBall hb), by rw [hcl]; exact hHc.inv₀ Hne⟩
  have b1 : ∀ b ∈ closedBall (0 : ℂ) 1, ‖H b‖ ≤ 1 := fun b hb =>
    norm_le_of_forall_mem_frontier_norm_le isBounded_ball D1
      (fun z hz => (Hone z (by rwa [← hfr])).le) (by rwa [hcl])
  have b2 : ‖(H 0)⁻¹‖ ≤ 1 :=
    norm_le_of_forall_mem_frontier_norm_le (f := fun b => (H b)⁻¹) isBounded_ball D2
      (fun z hz => by rw [norm_inv, Hone z (by rwa [← hfr]), inv_one])
      (by rw [hcl]; exact mem_closedBall_self zero_le_one)
  have b3 : 1 ≤ ‖H 0‖ := by
    rw [norm_inv] at b2
    have h2 := norm_pos_iff.2 H0
    rwa [inv_le_one₀ h2] at b2
  have h4 :=
    eqOn_closedBall_of_isMaxOn_norm D1 fun b hb =>
      (b1 b (ball_subset_closedBall hb)).trans b3
  exact ⟨H 0, fun b hb => by rw [e, h4 hb]; simp only [Function.const]; ring⟩

/-- the computation: `M⁻¹(λ b²)`, `M(b) = (b - p)/(1 - pBar b)`, `λ = M(1)`, in the coordinate
`v`, `b = (v - i)/(v + i)` -/
lemma half_plane {p v F : ℂ} (hp : ‖p‖ < 1) (hv : 0 < v.im) (hF : ‖F‖ < 1) (h : mob p F =
    mob p 1 * Centers.cay v ^ 2) :
    cinv F = (((1 - ‖p‖ ^ 2) / (2 * ‖1 - p‖ ^ 2) : ℝ) : ℂ) * (v - 1 / v) + ((-(2 * p.im)
        / ‖1 - p‖ ^ 2 : ℝ) : ℂ) := by
  have v0 : v ≠ 0 := fun h => by rw [h, zero_im] at hv; exact lt_irrefl _ hv
  have hvi : v + I ≠ 0 := add_I_ne hv.le
  have p1 : 1 - p ≠ 0 := fun h => by rw [← sub_eq_zero.1 h, norm_one] at hp; exact lt_irrefl _ hp
  have q1 : 1 - conj p ≠ 0 := fun h => by
    have := congrArg conj h; rw [map_sub, map_one, conj_conj, map_zero] at this; exact p1 this
  have F1 : 1 - F ≠ 0 := fun h => by rw [← sub_eq_zero.1 h, norm_one] at hF; exact lt_irrefl _ hF
  have hden := mob_den hp hF.le
  have e1 : ((‖1 - p‖ ^ 2 : ℝ) : ℂ) = (1 - p) * (1 - conj p) := by rw [← normSq_eq_norm_sq,
      ← mul_conj, map_sub, map_one]
  have e2 : ((‖p‖ ^ 2 : ℝ) : ℂ) = p * conj p := by rw [← normSq_eq_norm_sq, ← mul_conj]
  have e3 : ((2 * p.im : ℝ) : ℂ) = -I * (p - conj p) := by rw [sub_conj]; linear_combination ((2 *
      p.im : ℝ) : ℂ) * I_sq
  have e4 : (((1 - ‖p‖ ^ 2) / (2 * ‖1 - p‖ ^ 2) : ℝ) : ℂ) = (1 - p * conj p) / (2 * ((1 - p)
      * (1 - conj p))) := by
    rw [ofReal_div, ofReal_sub, ofReal_mul, e1, e2]; norm_num
  have e5 : ((-(2 * p.im) / ‖1 - p‖ ^ 2 : ℝ) : ℂ) = I * (p - conj p) / ((1 - p) * (1 - conj p)) :=
      by
    rw [ofReal_div, ofReal_neg, e1, e3]; ring
  rw [e4, e5, cinv]
  rw [mob, mob, mul_one, Centers.cay, div_pow, div_eq_iff hden] at h
  generalize conj p = q at *
  have hI := I_sq
  -- solve for `F`
  have h2 : (F - p) * ((1 - q) * (v + I) ^ 2) = (1 - p) * (v - I) ^ 2 * (1 - q * F) :=
      by rw [h]; field_simp
  rw [div_eq_iff F1]
  have h3 : (2 * v * ((1 - p) * (1 - q))) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero v0)
      (mul_ne_zero p1 q1)
  refine mul_left_cancel₀ h3 ?_
  have e6 : 2 * v * ((1 - p) * (1 - q)) * (((1 - p * q) / (2 * ((1 - p) * (1 - q))) * (v - 1 / v)
      + I * (p - q) / ((1 - p) * (1 - q))) * (1 - F))
      = ((1 - p * q) * (v ^ 2 - 1) + 2 * v * I * (p - q)) * (1 - F) := by field_simp
  rw [e6]
  linear_combination h2 - ((F - p) * (1 - q) - (1 - p) * (1 - q * F)) * hI

end MLC.RootMap
end

section
open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.RootMap
open MLC.Delay MLC.FinOrb MLC.Centers

/-- all components of the interior of `K_c` are Jordan domains -/
def Charts (c : ℂ) : Prop :=
  ∀ z ∈ intK c, ∃ Ψ : ℂ → ℂ, JordanChart Ψ ∧ Ψ '' ball 0 1 = connectedComponentIn (intK c) z

/--
**The bounded Fatou components of a parabolic quadratic polynomial are Jordan domains.** PROVED
where used (`ParaJ.paraJordan`): the Julia set of a parabolic polynomial is locally connected
(Douady-Hubbard, *Étude dynamique des polynômes complexes*, Exposé X; [Mil90, Section 18]), so the
boundary of a component of the interior of the full set `K_c` is a
Jordan curve, and the Riemann map extends to a homeomorphism of the closed disk (Carathéodory).
-/
def ParaJordan : Prop :=
  ∀ (c x : ℂ) (l : ℕ),
    0 < l → (f c)^[l] x = x → (∃ q : ℕ, 0 < q ∧ deriv (f c)^[l] x ^ q = 1) → Charts c

variable {c : ℂ} {n : ℕ}

lemma intK_neg {z : ℂ} (h : z ∈ intK c) : -z ∈ intK c := by
  have h1 : IsOpen ((fun z : ℂ => -z) ⁻¹' intK c) := (isOpen_intK c).preimage continuous_neg
  refine interior_maximal (fun w hw => ?_) h1 (show -(-z) ∈ intK c by rwa [neg_neg])
  have h2 : Gr c (-w) = 0 := interior_subset hw
  have h3 := Gr_f c w
  have h4 := Gr_f c (-w)
  rw [show f c (-w) = f c w by simp [f], h2, mul_zero] at h4
  change Gr c w = 0; linarith

lemma intK_back {z : ℂ} (k : ℕ) (h : (f c)^[k] z ∈ intK c) : z ∈ intK c :=
  by
  have h1 : IsOpen ((f c)^[k] ⁻¹' intK c) :=
    (isOpen_intK c).preimage ((differentiable_f c).iterate k).continuous
  refine interior_maximal (fun w hw => ?_) h1 h
  have h2 : Gr c ((f c)^[k] w) = 0 := interior_subset hw
  rw [Gr_iter] at h2
  exact (mul_eq_zero.1 h2).resolve_left (by positivity)

lemma JordanChart.unif {Ψ : ℂ → ℂ} (h : JordanChart Ψ) {D : Set ℂ}
    (himg : Ψ '' ball 0 1 = D) : Unif Ψ D (Ψ 0) :=
  ⟨h.diff, h.inj.mono ball_subset_closedBall, himg, rfl⟩

/--
**A component of the Fatou set that does not contain `0` contains no two opposite points**,
because it is simply connected: `√z` would be odd and even. So `f_c` is
injective on it ("exactly one step has degree two") -/
lemma no_opposite (hC : Charts c) {z₀ : ℂ} (h0 : (0 : ℂ) ∉ connectedComponentIn (intK c) z₀)
    {w : ℂ} (hw : w ∈ connectedComponentIn (intK c) z₀)
    (hw' : -w ∈ connectedComponentIn (intK c) z₀) : False :=
  by
  have hz₀ : z₀ ∈ intK c := by
    by_contra h; rw [connectedComponentIn_eq_empty h] at hw; exact hw
  obtain ⟨Ψ, J, himg⟩ := hC z₀ hz₀
  set V := connectedComponentIn (intK c) z₀
  have hVc : IsPreconnected V := isPreconnected_connectedComponentIn
  have hVK : V ⊆ intK c := connectedComponentIn_subset _ _
  have hneg : ∀ z ∈ V, -z ∈ V := fun z hz =>
    by
    have h1 : IsPreconnected ((fun z : ℂ => -z) '' V) :=
      hVc.image _ continuous_neg.continuousOn
    have h2 :=
      h1.subset_connectedComponentIn (mem_image_of_mem _ hw)
        ((image_subset_iff (t := intK c)).2 fun z hz => intK_neg (hVK hz))
    rw [← connectedComponentIn_eq hw'] at h2
    exact h2 (mem_image_of_mem _ hz)
  obtain ⟨G, hGd, hGm, -, hGr⟩ := (JordanChart.unif J himg).exists_inv
  have hq : ∀ b ∈ ball (0 : ℂ) 1, Ψ b ≠ 0 := fun b hb h =>
    h0 (by rw [← h, ← himg]; exact mem_image_of_mem _ hb)
  obtain ⟨l, -, hl, hle⟩ := Koebe.exists_log J.diff hq
  set S : ℂ → ℂ := fun z => exp (l (G z) / 2) with hS
  have hSc : ContinuousOn S V :=
    by
    have h1 : ContinuousOn l (ball 0 1) := fun b hb =>
      (hl b hb).continuousAt.continuousWithinAt
    exact ((h1.comp hGd.continuousOn hGm).div_const 2).cexp
  have hS2 : ∀ z ∈ V, S z ^ 2 = z / Ψ 0 := fun z hz => by
    rw [hS]; simp only
    rw [← exp_natCast_mul, show ((2 : ℕ) : ℂ) * (l (G z) / 2) = l (G z) by push_cast; ring,
      hle _ (hGm hz), hGr z hz]
  have hS0 : ∀ z, S z ≠ 0 := fun z => exp_ne_zero _
  have h1 : EqOn ((fun z => S (-z)) ^ 2) ((fun z => I * S z) ^ 2) V := fun z hz => by
    simp only [Pi.pow_apply]; rw [hS2 _ (hneg z hz), mul_pow, hS2 z hz, I_sq]; ring
  have key : ∀ ε : ℂ, ε ^ 2 = -1 → (∀ z ∈ V, S (-z) = ε * S z) → False := fun ε hε h =>
    by
    have h2 := h w hw
    have h3 := h (-w) (hneg w hw)
    rw [neg_neg, h2, ← mul_assoc, ← pow_two, hε] at h3
    exact hS0 w (by linear_combination h3 / 2)
  rcases
    hVc.eq_or_eq_neg_of_sq_eq (hSc.comp continuous_neg.continuousOn hneg)
      (continuousOn_const.mul hSc) h1 (fun _ => mul_ne_zero I_ne_zero (hS0 _)) with
    h | h
  · exact key I I_sq fun z hz => h hz
  · exact
      key (-I) (by rw [neg_sq, I_sq]) fun z hz => by
        exact (h hz).trans (show -(I * S z) = -I * S z by ring)

variable {x₀ w₀ : ℂ} {χ : ℂ → ℂ} {R : ℝ} {m : ℕ}

/-- the only preimage of the critical value in `D₀` is `0` -/
lemma Dyn.one_zero (D : Dyn c n x₀ χ R m w₀) (hC : Charts c) {z : ℂ} (hz : z ∈ basin c 0)
    (h : (f c)^[n] z = (f c)^[n] 0) : z = 0 := by
  classical
  have hex : ∃ i, (f c)^[i] z = (f c)^[i] 0 := ⟨n, h⟩
  have h1 := Nat.find_spec hex
  have hin : Nat.find hex ≤ n := Nat.find_min' hex h
  rcases hi : Nat.find hex with _ | i
  · rw [hi] at h1; exact h1
  · exfalso
    rw [hi] at h1 hin
    have h2 : (f c)^[i] z ≠ (f c)^[i] 0 := Nat.find_min hex (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h1
    have h3 : (f c)^[i] z = -(f c)^[i] 0 := by
      unfold f at h1 ⊢; exact (sq_eq_sq_iff_eq_or_eq_neg.1 (add_right_cancel h1)).resolve_left h2
    have hDK : basin c 0 ⊆ intK c := connectedComponentIn_subset _ _
    have h4 : IsPreconnected ((f c)^[i] '' basin c 0) :=
      isPreconnected_connectedComponentIn.image _
        ((differentiable_f c).iterate i).continuous.continuousOn
    have h5 :=
      h4.subset_connectedComponentIn (mem_image_of_mem _ D.zero)
        ((image_subset_iff (t := intK c)).2 fun z hz => iter_intK (hDK hz) i)
    have hw := h5 (mem_image_of_mem _ D.zero)
    have hw' := h5 (mem_image_of_mem _ hz)
    rw [h3] at hw'
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [Function.iterate_zero, id, neg_zero] at h2 h3; exact h2 h3
    · refine no_opposite hC (fun h0 => D.phases i hi0 (by omega) ?_) hw hw'
      have h6 : basin c 0 = connectedComponentIn (intK c) 0 := rfl
      rw [h6, ← connectedComponentIn_eq h0]; exact hw

/-- the critical point is simple -/
lemma Dyn.theta (D : Dyn c n x₀ χ R m w₀) :
    (fun z => (f c)^[n] z - (f c)^[n] 0) =Θ[𝓝 0] fun z => z ^ 2 :=
  by
  obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by have := D.pos; omega⟩
  have h1 := iter_deriv c (f c 0) n
  have h2 : (∏ j ∈ Finset.range n, 2 * (f c)^[j] (f c 0)) ≠ 0 :=
    by
    refine Finset.prod_ne_zero_iff.2 fun j hj h => ?_
    have h3 := (mul_eq_zero.1 h).resolve_left two_ne_zero
    rw [← Function.iterate_succ_apply] at h3
    exact
      D.phases (j + 1) (by omega) (by have := Finset.mem_range.1 hj; omega)
        (by rw [h3]; exact D.zero)
  have h4 := (theta_sub h1 h2).comp_tendsto ((differentiable_f c).continuous.tendsto 0)
  refine h4.trans_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp [f]

lemma theta_mob {p : ℂ} (hp : ‖p‖ < 1) : mob p =Θ[𝓝 p] fun z => z - p :=
  by
  have h0 := mob_den hp hp.le
  have h1 :
    HasDerivAt (mob p)
      ((1 * (1 - conj p * p) - (p - p) * (0 - conj p * 1)) / (1 - conj p * p) ^ 2) p :=
    ((hasDerivAt_id' p).sub_const p).fun_div
      ((hasDerivAt_const p 1).fun_sub ((hasDerivAt_id' p).const_mul _)) h0
  have h2 :=
    theta_sub h1 (by
      rw [sub_self, zero_mul, sub_zero, one_mul]
      exact div_ne_zero h0 (pow_ne_zero 2 h0))
  have h3 : mob p p = 0 := by simp [mob]
  simpa only [h3, sub_zero] using h2

/--
**The return in the half-plane is `a (v - 1/v) + β`** with `a > 0` and `β` real ("a degree-two
self-map of the half-plane with this Denjoy-Wolff point has one
finite simple pole, whose position and residue are fixed by the critical point"); here with the
chart `Ψ`, `Ψ(0) = 0` and `Ψ(1) = x₀`.
-/
theorem Dyn.normal_form (D : Dyn c n x₀ χ R m w₀) (hC : Charts c) {Ψ : ℂ → ℂ}
    (J : JordanChart Ψ) (himg : Ψ '' ball 0 1 = basin c 0) (h0 : Ψ 0 = 0) (h1 : Ψ 1 = x₀) :
    ∃ a β : ℝ,
      0 < a ∧
        ∀ v : ℂ,
          0 < v.im →
            0 < (a * (v - 1 / v) + β : ℂ).im ∧
              (f c)^[n] (Ψ (Centers.cay v)) = Ψ (Centers.cay (a * (v - 1 / v) + β)) :=
  by
  set g := (f c)^[n] with hg
  have hgd : Differentiable ℂ g := (differentiable_f c).iterate n
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsub : closure (basin c 0) ⊆ Ψ '' closedBall 0 1 :=
    by
    rw [← himg]
    exact
      closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall _ _).image_of_continuousOn J.cont).isClosed
  have hsup : ∀ b ∈ closedBall (0 : ℂ) 1, Ψ b ∈ closure (basin c 0) := fun b hb =>
    by
    rw [← himg]; rw [← hcl] at hb
    exact
      (show ContinuousOn Ψ (closure (ball 0 1)) by rw [hcl]; exact J.cont).image_closure
        (mem_image_of_mem _ hb)
  have hex : ∀ b ∈ closedBall (0 : ℂ) 1, ∃ b' ∈ closedBall (0 : ℂ) 1, Ψ b' = g (Ψ b) :=
    fun b hb => hsub (D.maps.closure hgd.continuous (hsup b hb))
  choose! F hF hFg using hex
  have hFc : ContinuousOn F (closedBall 0 1) := fun b hb =>
    by
    refine
      lift_tendsto J (by filter_upwards [self_mem_nhdsWithin] with b hb using hF b hb)
        (hF b hb) ?_
    rw [hFg b hb]
    refine ((hgd.continuous.comp_continuousOn J.cont) b hb).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb using (hFg b hb).symm
  have hFb : ∀ b ∈ ball (0 : ℂ) 1, F b ∈ ball (0 : ℂ) 1 := fun b hb =>
    by
    have h2 : g (Ψ b) ∈ Ψ '' ball 0 1 := by
      rw [himg]
      exact D.maps (by rw [← himg]; exact mem_image_of_mem _ hb)
    obtain ⟨b', hb', e⟩ := h2
    rwa [J.inj (hF b (ball_subset_closedBall hb)) (ball_subset_closedBall hb')
        (by rw [hFg b (ball_subset_closedBall hb), e])]
  obtain ⟨G, hGd, hGm, hGl, -⟩ := (JordanChart.unif J himg).exists_inv
  have hΨD : MapsTo Ψ (ball 0 1) (basin c 0) := fun b hb => by
    rw [← himg]
    exact mem_image_of_mem _ hb
  have hFd : DifferentiableOn ℂ F (ball 0 1) :=
    by
    refine
      ((hGd.comp (hgd.comp_differentiableOn J.diff) (D.maps.comp hΨD))).congr fun b hb => ?_
    simp only [Function.comp]; rw [← hFg b (ball_subset_closedBall hb), hGl _ (hFb b hb)]
  have hF1 : ∀ b, ‖b‖ = 1 → ‖F b‖ = 1 := fun b hb =>
    by
    have hb' : b ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hb.le
    refine le_antisymm (mem_closedBall_zero_iff.1 (hF b hb')) (not_lt.1 fun h => ?_)
    have h2 : g (Ψ b) ∈ intK c := by
      rw [← hFg b hb']
      exact connectedComponentIn_subset _ _ (hΨD (mem_ball_zero_iff.2 h))
    have h3 := mem_ball_zero_iff.1 (mem_ball_of_intK J himg hb' (intK_back n h2))
    rw [hb] at h3; exact lt_irrefl _ h3
  set p := F 0 with hp
  have hp1 : ‖p‖ < 1 := mem_ball_zero_iff.1 (hFb 0 b0)
  have hFp : Ψ p = g 0 := by rw [hp, hFg 0 (ball_subset_closedBall b0), h0]
  have hder : ∀ b ∈ ball (0 : ℂ) 1, HasDerivAt Ψ (deriv Ψ b) b ∧ deriv Ψ b ≠ 0 :=
    fun b hb =>
    ⟨(J.diff.differentiableAt (isOpen_ball.mem_nhds hb)).hasDerivAt,
      Koebe.deriv_ne_zero_of_injOn isOpen_ball J.diff (J.inj.mono ball_subset_closedBall)
        hb⟩
  have hF0 : Tendsto F (𝓝 0) (𝓝 p) :=
    (hFd.differentiableAt (isOpen_ball.mem_nhds b0)).continuousAt
  have hΨ0 : Tendsto Ψ (𝓝 0) (𝓝 0) := by
    have hc := (hder 0 b0).1.continuousAt.tendsto
    rwa [h0] at hc
  have hΘ : (fun b => mob p (F b)) =Θ[𝓝 0] fun b => b ^ 2 :=
    by
    have t1 := (theta_mob hp1).comp_tendsto hF0
    have t2 := (theta_sub (hder p (hFb 0 b0)).1 (hder p (hFb 0 b0)).2).comp_tendsto hF0
    have t3 := D.theta.comp_tendsto hΨ0
    have t4 := (theta_sub (hder 0 b0).1 (hder 0 b0).2)
    simp only [h0, sub_zero] at t4
    have t5 :
      ((fun z => Ψ z - Ψ p) ∘ F) =ᶠ[𝓝 0] ((fun z => (f c)^[n] z - (f c)^[n] 0) ∘ Ψ) :=
      by
      filter_upwards [isOpen_ball.mem_nhds b0] with b hb
      simp only [Function.comp]; rw [hFg b (ball_subset_closedBall hb), hFp]
    exact ((t1.trans t2.symm).trans (t5.trans_isTheta t3)).trans (t4.pow 2)
  obtain ⟨lam, hlam⟩ :=
    eq_sq (G := fun b => mob p (F b))
      (fun b hb =>
        ((mob_diffAt hp1
              (mem_closedBall_zero_iff.1 (hF b hb))).continuousAt.comp_continuousWithinAt
          (hFc b hb)))
      (fun b hb =>
        (mob_diffAt hp1 (mem_ball_zero_iff.1 (hFb b hb)).le).comp_differentiableWithinAt b
          (hFd b hb))
      (fun b hb => mob_one hp1 (hF1 b hb))
      (fun b hb h => by
        have hb' := ball_subset_closedBall hb
        have h2 : F b = p :=
          sub_eq_zero.1
            ((div_eq_zero_iff.1 h).resolve_right
              (mob_den hp1 (mem_closedBall_zero_iff.1 (hF b hb'))))
        have h3 := D.one_zero hC (hΨD hb) (by change g (Ψ b) = g 0; rw [← hFg b hb', h2, hFp])
        exact J.inj hb' (ball_subset_closedBall b0) (by rw [h3, h0]))
      hΘ
  have o1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hF11 : F 1 = 1 := J.inj (hF 1 o1) o1 (by rw [hFg 1 o1, h1]; exact D.fix)
  have hl1 : lam = mob p 1 := by
    have h := hlam 1 o1
    simp only [hF11, one_pow, mul_one] at h
    exact h.symm
  have p1 : 0 < ‖1 - p‖ :=
    norm_pos_iff.2 fun h => by
      rw [← sub_eq_zero.1 h, norm_one] at hp1
      exact lt_irrefl _ hp1
  refine
    ⟨(1 - ‖p‖ ^ 2) / (2 * ‖1 - p‖ ^ 2), -(2 * p.im) / ‖1 - p‖ ^ 2,
      div_pos (mob_sq hp1) (by positivity), fun v hv => ?_⟩
  have hb : Centers.cay v ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (norm_cay_lt hv)
  have hb' := ball_subset_closedBall hb
  have h2 :=
    half_plane hp1 hv (mem_ball_zero_iff.1 (hFb _ hb))
      (by have := hlam _ hb'; rwa [hl1] at this)
  rw [← h2]
  exact ⟨cinv_im (mem_ball_zero_iff.1 (hFb _ hb)), by rw [cay_cinv (hFb _ hb), hFg _ hb']⟩

/--
**[Jas26b, Lemma 10.2(b), first half]: the parabolic model.** There is a conformal map `Φ₀` of the
half-plane onto `D₀` with `Φ₀(i) = 0` and
`f^n ∘ Φ₀ = Φ₀ ∘ g`, `g(v) = v - 1/v`. -/
theorem Dyn.rootModel (D : Dyn c n x₀ χ R m w₀) (hC : Charts c) : ∃ Φ₀, RootModel c n Φ₀ :=
  by
  have h0K : (0 : ℂ) ∈ intK c := connectedComponentIn_subset _ _ D.zero
  obtain ⟨Ψ₁, J₁, himg₁⟩ := hC 0 h0K
  obtain ⟨b₁, hb₁, hx₁⟩ := bdry_coord (i := 0) J₁ himg₁ D.bdry
  obtain ⟨Ψ, J, himg, h0, h1⟩ := normalize J₁ himg₁ (mem_connectedComponentIn h0K) hb₁ hx₁
  replace himg : Ψ '' ball 0 1 = basin c 0 := himg
  obtain ⟨a, β, ha, hnf⟩ := D.normal_form hC J himg h0 h1
  obtain ⟨G, hGd, hGm, hGl, hGr⟩ := (JordanChart.unif J himg).exists_inv
  have hcm : MapsTo Centers.cay {v | 0 ≤ v.im} (closedBall 0 1) := fun v hv =>
    mem_closedBall_zero_iff.2 (norm_cay_le hv)
  have hcm' : MapsTo Centers.cay {v | 0 < v.im} (ball 0 1) := fun v hv =>
    mem_ball_zero_iff.2 (norm_cay_lt hv)
  have hp : HP (fun v => Ψ (Centers.cay v)) (basin c 0) :=
    by
    refine
      ⟨J.cont.comp (cay_contOn continuousOn_id fun v hv => hv) hcm, fun v hv w hw e => ?_,
        ?_, ?_⟩
    · rw [← cinv_cay hv, J.inj (hcm hv) (hcm hw) e, cinv_cay hw]
    · refine J.diff.comp (fun v hv => ?_) hcm'
      unfold Centers.cay
      exact
        ((by fun_prop : DifferentiableAt ℂ (fun v => v - I) v).div (by fun_prop)
            (add_I_ne (le_of_lt hv))).differentiableWithinAt
    · rw [← himg]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩; exact mem_image_of_mem _ (hcm' hv)
      · rintro _ ⟨b, hb, rfl⟩
        exact
          ⟨cinv b, cinv_maps hb, by simp only; rw [cay_cinv hb]⟩
  -- The critical orbit in the petal.
  have hw : ∀ j : ℕ, R < (w₀ + j).re := fun j => by
    rw [add_re, natCast_re]; have := D.w₀R; have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith
  have horb : ∀ j : ℕ, (f c)^[n * (m + j)] 0 = χ (w₀ + j) := fun j => by
    induction j with
    | zero => simpa using D.start
    | succ j ih =>
      rw [← add_assoc, mul_add, mul_one, Nat.add_comm, Function.iterate_add_apply, ih,
        D.χg _ (hw j)];
      congr 1; push_cast; ring
  set h : ℂ → ℂ := fun w => cinv (G (χ w)) with hh
  have hhd : DifferentiableOn ℂ h {w | R < w.re} :=
    cinv_diff.comp (hGd.comp D.χd fun w hw => D.χm w hw) fun w hw => hGm (D.χm w hw)
  have hhm : ∀ w : ℂ, R < w.re → 0 < (h w).im := fun w hw => cinv_maps (hGm (D.χm w hw))
  have hΨh : ∀ w : ℂ, R < w.re → Ψ (Centers.cay (h w)) = χ w := fun w hw => by
    rw [hh]
    simp only; rw [cay_cinv (hGm (D.χm w hw)), hGr _ (D.χm w hw)]
  have hstep : ∀ j : ℕ, h (w₀ + (j + 1 : ℕ)) = a * (h (w₀ + j) - 1 / h (w₀ + j)) + β :=
    fun j => by
    obtain ⟨h2, h3⟩ := hnf _ (hhm _ (hw j))
    refine hp.inj (le_of_lt (hhm _ (hw _))) (le_of_lt h2) ?_
    rw [← h3, hΨh _ (hw _), hΨh _ (hw _), D.χg _ (hw j)]; congr 1; push_cast; ring
  have hlim : Tendsto (fun j : ℕ => G (χ (w₀ + j))) atTop (𝓝 1) :=
    by
    refine
      lift_tendsto J
        (Eventually.of_forall fun j => ball_subset_closedBall (hGm (D.χm _ (hw j))))
        (by simp) ?_
    rw [h1]
    refine (D.lim.comp (tendsto_add_atTop_nat m)).congr fun j => ?_
    simp only [Function.comp]; rw [Nat.add_comm, horb, hGr _ (D.χm _ (hw j))]
  have hinf : Tendsto (fun j : ℕ => ‖h (w₀ + j)‖) atTop atTop :=
    by
    have h2 : Tendsto (fun j : ℕ => 1 - G (χ (w₀ + j))) atTop (𝓝[≠] 0) := by
      refine
        tendsto_nhdsWithin_iff.2
          ⟨by simpa using hlim.const_sub 1,
            Eventually.of_forall fun j => cinv_ball (hGm (D.χm _ (hw j)))⟩
    have h3 : Tendsto (fun j : ℕ => ‖I * (1 + G (χ (w₀ + j)))‖) atTop (𝓝 2) :=
      by
      have := ((hlim.const_add 1).const_mul I).norm
      rwa [norm_mul, norm_I, one_mul, show (1 : ℂ) + 1 = 2 by norm_num, norm_ofNat] at this
    refine
      (h3.pos_mul_atTop two_pos
            ((tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).comp h2)).congr
        fun j => ?_
    simp only [Function.comp, hh, Centers.cinv]; rw [norm_div, norm_inv, div_eq_mul_inv]
  have hρ := rho (w₀ := w₀) hhd hhm
  obtain ⟨rfl, rfl⟩ :=
    drift (v := fun j : ℕ => h (w₀ + j)) ha (fun j => hhm _ (hw j)) hstep hinf
      (hρ.congr fun j => by simp only [Nat.cast_add, Nat.cast_one, add_assoc])
  refine
    ⟨_, hp, by simp only [Centers.cay, sub_self, zero_div, h0], fun v hv => ?_, D.phases⟩
  have := (hnf v hv).2
  simpa only [ofReal_one, one_mul, ofReal_zero, add_zero] using this

end MLC.RootMap
end

section
open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.RootMap
open MLC.Delay MLC.FinOrb MLC.Centers MLC.Cusp

/-! ## The rays at a parabolic point -/

/-- `chord` for a curve that is defined on a half-line -/
theorem chord_half {b : ℝ → ℂ} (hb : ContinuousOn b (Ici 0)) {P m : ℝ} (hP : 0 < P)
    (hm : 0 < m) (hper : ∀ t, 0 ≤ t → b (t + P) = b t - m) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ b s = b t + 1 :=
  by
  have sh : ∀ (i : ℕ) (t : ℝ), 0 ≤ t → b (t + i * P) = b t - i * m := fun i t ht => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show t + ((i + 1 : ℕ) : ℝ) * P = (t + i * P) + P by push_cast; ring,
        hper _ (by positivity), ih];
      push_cast; ring
  let N : ℝ → ℕ := fun t => ⌈|t| / P⌉₊
  have hN : ∀ t, 0 ≤ t + N t * P := fun t =>
    by
    have h1 := Nat.le_ceil (|t| / P)
    rw [div_le_iff₀ hP] at h1
    have := neg_abs_le t; simp only [N]; linarith
  let B : ℝ → ℂ := fun t => b (t + N t * P) + N t * m
  have key : ∀ (j : ℕ) (t : ℝ), 0 ≤ t + j * P → B t = b (t + j * P) + j * m := fun j t ht =>
    by
    have h1 := sh (N t) _ ht
    have h2 := sh j _ (hN t)
    rw [show t + (j : ℝ) * P + N t * P = t + N t * P + j * P by ring, h2] at h1
    simp only [B]; linear_combination h1
  have hB : Continuous B := by
    rw [continuous_iff_continuousAt]
    intro t
    have h1 : 0 < t + ((N t + 1 : ℕ) : ℝ) * P := by have := hN t; push_cast; linarith
    have h2 :
      ContinuousAt (fun s : ℝ => b (s + ((N t + 1 : ℕ) : ℝ) * P) + ((N t + 1 : ℕ) : ℂ) * m)
        t :=
      by
      refine ContinuousAt.add ?_ continuousAt_const
      exact
        ContinuousAt.comp (f := fun s : ℝ => s + ((N t + 1 : ℕ) : ℝ) * P)
          (hb.continuousAt (Ici_mem_nhds h1)) (by fun_prop)
    refine h2.congr ?_
    have h3 : ∀ᶠ s : ℝ in 𝓝 t, 0 < s + ((N t + 1 : ℕ) : ℝ) * P :=
      (by fun_prop : ContinuousAt (fun s : ℝ => s + ((N t + 1 : ℕ) : ℝ) * P) t).eventually
        (lt_mem_nhds h1)
    filter_upwards [h3] with s hs using (key _ _ hs.le).symm
  have hBp : ∀ t, B (t + P) = B t - m := fun t =>
    by
    have h1 := hN t
    rw [key (N t) (t + P) (by linarith), key (N t) t h1,
      show t + P + N t * P = t + N t * P + P by ring, hper _ h1];
    ring
  obtain ⟨s, t, h⟩ := chord hB hP hm hBp
  have hs := hN s; have ht := hN t
  have h1 : 0 ≤ s + ((N s + N t : ℕ) : ℝ) * P :=
    by push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (N t) : (0 : ℝ) ≤ N t) hP.le]
  have h2 : 0 ≤ t + ((N s + N t : ℕ) : ℝ) * P := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (N s) : (0 : ℝ) ≤ N s) hP.le]
  refine ⟨_, _, h1, h2, ?_⟩
  rw [key _ s h1, key _ t h2] at h
  linear_combination h

variable {Y : ℂ → ℂ → ℂ} {c x : ℂ} {n : ℕ}

/-- **"The rays that land on the parabolic cycle are fixed by `fⁿ`"** [Jas26b, Section 10.2]: a
ray that lands at a fixed point of `f^n` of multiplier one is fixed by
`f^n`. The ray stays in one repelling petal; there `f^n` is a translation by `1`, so the ray
becomes a curve invariant under a translation by its period, and it
meets its translate by `1` (`chord`). -/
theorem rays_fixed (hF : Flower) (hRL : RaysLand) (hY : Ext Y) (hG : Gr c 0 = 0) (hn : 0 < n)
    (hx : (f c)^[n] x = x) (hd : HasDerivAt (f c)^[n] 1 x)
    {ϑ : ℝ} (hl : Lands Y c ϑ x) : ∃ a : ℤ, 2 ^ n * ϑ - ϑ = a := by
  obtain ⟨N, g, hN, -, hg0, -, hO⟩ := SatRoot.exists_expansion hn hx hd
  have Fl := hF c x n N (g 0) hn hN hg0 hO
  obtain ⟨Q, φ, U, hU, hQo, hQd, hcov, hback, hφ⟩ := Fl.rep
  obtain ⟨m, hm, hper⟩ := (hRL Y hY c hG ϑ).2 x n hn hx (Or.inr ⟨1, one_pos, by rw [hd.deriv,
      one_pow]⟩) hl
  have hGx : Gr c x = 0 := Gr_of_lim hn hx (tendsto_const_nhds.congr fun k => by rw [iter_mul,
      Function.iterate_fixed hx])
  have hGr : ∀ ang d : ℝ, 0 < Gr c (ray Y c ang d) := fun ang d => by
    have h1 := Real.log_pos (one_lt_wd ang d)
    rw [ray, hY.gr _ _ (one_lt_wd ang d) (by rwa [hG])]; exact h1
  -- the points of the rays near `x` are in the repelling petals
  have hrep : ∀ ang d : ℝ, ray Y c ang d ∈ U → ∃ j, ray Y c ang d ∈ Q j := fun ang d h => by
    refine (hcov _ h fun h1 => ?_).resolve_left fun ⟨v, _, h1⟩ => ?_
    · have := hGr ang d; rw [h1, hGx] at this; exact lt_irrefl _ this
    · have := hGr ang d; rw [Gr_of_lim hn hx (Dir.lim h1 hN)] at this; exact lt_irrefl _ this
  obtain ⟨ang, hang⟩ : ∃ ang : ℕ → ℝ, ang = fun i => (2 : ℝ) ^ (n * i) * ϑ := ⟨_, rfl⟩
  have hstep : ∀ (i : ℕ) (d : ℝ), ray Y c (ang (i + 1)) d = (f c)^[n] (ray Y c (ang i) (d + n)) :=
      fun i d => by
    rw [iter_ray hY hG, add_sub_cancel_right]; congr 1; simp only [hang]; ring
  have hland : ∀ i, Lands Y c (ang i) x := fun i => by
    induction i with
    | zero => simpa [hang] using hl
    | succ i ih =>
      have h1 := (((differentiable_f c).iterate n).continuous.tendsto x).comp (ih.comp
          (tendsto_atTop_add_const_right _ (n : ℝ) tendsto_id))
      rw [hx] at h1
      exact h1.congr fun d => (hstep i d).symm
  -- one petal for the ray
  obtain ⟨j, hj⟩ : ∃ j, ∀ᶠ d in atTop, ray Y c (ang 0) d ∈ Q j := by
    obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 ((hland 0).eventually hU)
    obtain ⟨j, hj⟩ := hrep _ _ (hd₀ d₀ le_rfl)
    refine ⟨j, eventually_atTop.2 ⟨d₀, fun d hd => ?_⟩⟩
    have h1 : IsPreconnected (ray Y c (ang 0) '' Ici d₀) := isPreconnected_Ici.image _
        (continuous_ray hY hG _).continuousOn
    refine IsPreconnected.subset_left_of_subset_union (v := ⋃ i ∈ {i | i ≠ j}, Q i) (hQo j)
        (isOpen_biUnion fun i _ => hQo i) ?_ ?_
      ⟨_, mem_image_of_mem _ self_mem_Ici, hj⟩ h1 (mem_image_of_mem _ hd)
    · rw [Set.disjoint_left]; intro z h2 h3
      obtain ⟨i, hi, h4⟩ := mem_iUnion₂.1 h3
      exact Set.disjoint_left.1 (hQd i j hi) h4 h2
    · rintro _ ⟨d, hd, rfl⟩
      obtain ⟨i, hi⟩ := hrep _ _ (hd₀ d hd)
      by_cases e : i = j
      · subst e; exact Or.inl hi
      · exact Or.inr (mem_iUnion₂.2 ⟨i, e, hi⟩)
  -- the same petal for its images
  have hall : ∀ i, ∀ᶠ d in atTop, ray Y c (ang i) d ∈ Q j := fun i => by
    induction i with
    | zero => exact hj
    | succ i ih =>
      have hs : Tendsto (fun d : ℝ => d + n) atTop atTop := tendsto_atTop_add_const_right _ _
          tendsto_id
      filter_upwards [(hland (i + 1)).eventually hU, hs.eventually ih, hs.eventually ((hland
          i).eventually hU)] with d h1 h2 h3
      obtain ⟨j', hj'⟩ := hrep _ _ h1
      have h4 := hback j' _ h3 (by rw [← hstep]; exact hj')
      by_cases e : j' = j
      · subst e; exact hj'
      · exact absurd h2 (Set.disjoint_left.1 (hQd j' j e) h4)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℝ, ∀ i ∈ Finset.range (m + 2), ∀ d ≥ d₀, ray Y c (ang i) d ∈ Q j := by
    have h1 := (Finset.eventually_all (Finset.range (m + 2))).2 fun i _ => hall i
    obtain ⟨d₀, h2⟩ := eventually_atTop.1 h1
    exact ⟨d₀, fun i hi d hd => h2 d hd i hi⟩
  obtain ⟨hφc, hφi, hφg⟩ := hφ j
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hval : ∀ i ≤ m, ∀ d ≥ d₀, φ j (ray Y c (ang i) d) = φ j (ray Y c (ang 0) (d + n * i))
      + i := fun i => by
    induction i with
    | zero => intro _ d _; simp
    | succ i ih =>
      intro hi d hd
      have h1 := hd₀ i (Finset.mem_range.2 (by omega)) (d + n) (by linarith)
      have h2 := hd₀ (i + 1) (Finset.mem_range.2 (by omega)) d hd
      rw [hstep] at h2 ⊢
      rw [hφg _ h1 h2, ih (by omega) (d + n) (by linarith), show d + n + n * (i : ℝ) =
          d + n * ((i + 1 : ℕ) : ℝ) by push_cast; ring]
      push_cast; ring
  have hangm : ∀ d, ray Y c (ang m) d = ray Y c (ang 0) d := fun d => by
    have h1 : ∀ l : ℕ, ∃ a : ℤ, 2 ^ (m * l) * ϑ - ϑ = a := fun l => by
      obtain ⟨a, ha⟩ := hper
      induction l with
      | zero => exact ⟨0, by simp⟩
      | succ l ih =>
        obtain ⟨b, hb⟩ := ih
        refine ⟨2 ^ m * b + a, ?_⟩
        push_cast; rw [mul_add, mul_one, pow_add, ← hb, ← ha]; ring
    obtain ⟨a, ha⟩ := h1 n
    have h2 : ang m = ang 0 + a := by simp only [hang,
        mul_zero, pow_zero, one_mul]; rw [← ha, mul_comm n m]; ring
    rw [h2, ray_add_int]
  have h0m : (0 : ℕ) ∈ Finset.range (m + 2) := Finset.mem_range.2 (by omega)
  obtain ⟨s, t, hs, ht, h⟩ := chord_half (b := fun t => φ j (ray Y c (ang 0) (d₀ + n + t))) (P :=
      n * m) (m := m)
    (hφc.comp ((continuous_ray hY hG _).comp (by fun_prop)).continuousOn fun t ht => hd₀ 0 h0m _
        (by have : (0 : ℝ) ≤ t := ht; linarith))
    (by positivity) hm0 (fun t ht => by
      have := hval m le_rfl (d₀ + n + t) (by linarith)
      rw [hangm] at this
      rw [show d₀ + n + (t + n * m) = d₀ + n + t + n * m by ring, this]; push_cast; ring)
  have h1 := hd₀ 0 h0m (d₀ + n + t) (by linarith)
  have h2 := hd₀ 1 (Finset.mem_range.2 (by omega)) (d₀ + t) (by linarith)
  have h3 := hstep 0 (d₀ + t)
  rw [show d₀ + t + n = d₀ + n + t by ring] at h3
  rw [zero_add] at h3
  rw [h3] at h2
  rw [← hφg _ h1 h2, ← h3] at h
  rw [← h3] at h2
  have h4 := hφi (hd₀ 0 h0m _ (by linarith)) h2 h
  have hlog : ∀ ang d : ℝ, Gr c 0 < Real.log ‖wd ang d‖ :=
    fun ang d => by rw [hG]; exact Real.log_pos (one_lt_wd ang d)
  have h5 := hY.inj _ _ c (one_lt_wd _ _) (hlog _ _) (one_lt_wd _ _) (hlog _ _) h4
  have h6 : uc (ang 0) = uc (ang 1) := by
    have h7 := congrArg norm h5
    rw [norm_wd, norm_wd] at h7
    rw [wd, wd, h7] at h5
    exact mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne') h5
  obtain ⟨a, ha⟩ := uc_eq h6.symm
  refine ⟨a, ?_⟩
  rw [← ha, hang]; simp

/-! ## The root of a satellite component -/

/--
**A quadratic polynomial with a parabolic cycle has no other non-repelling cycle**: a case of the
theorem that a quadratic polynomial has at most one non-repelling cycle (Fatou, Douady-Hubbard,
Shishikura; [Mil00b, 6.1 and
its proof]). PROVED from the flower theorem in `MLC/OneCycle.lean` (`oneCycle`). -/
def OneCycle : Prop :=
  ∀ (c α ξ : ℂ) (n k : ℕ),
    IsCycle c n α ξ →
      0 < k →
        IsPrimitiveRoot ξ k →
          ∀ (x : ℂ) (l : ℕ),
            0 < l → (f c)^[l] x = x → ‖deriv (f c)^[l] x‖ ≤ 1 → ∃ i, x = (f c)^[i] α

/-- the parabolic fixed point `1/2` of `z² + 1/4` -/
lemma isCycle_quarter : IsCycle (1 / 4) 1 (1 / 2) 1
    where
  pos := one_pos
  per :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2
      (show f (1 / 4) (1 / 2) = 1 / 2 by simp [f]; norm_num)
  mult := by rw [Function.iterate_one, (FinOrb.hasDerivAt_f _ _).deriv]; norm_num

/--
the parabolic cycle at the root: exact period `n₋` and multiplier a primitive `k`-th root of unity
-/
lemma root_cycle {κ C₁ : ℝ} (hκ : 0 < κ) {ψp ψ : ℂ → ℂ} {nm k : ℕ}
    (S : Sat κ C₁ ψp ψ nm k) : ∃ α ξ : ℂ, IsPrimitiveRoot ξ k ∧ IsCycle (ψ 1) nm α ξ :=
  by
  obtain ⟨ξ, Z, m, W, A⟩ := S.att
  have hk : k ≠ 0 := by have := A.two_le; omega
  have h1 : ‖ξ‖ = 1 := A.prim.norm'_eq_one hk
  obtain ⟨w, -, hw⟩ :=
    S.par.continues hκ (μ := ξ) (by linarith) (A.prim.ne_one (by have := A.two_le; omega))
  exact ⟨w ξ, ξ, A.prim, by rw [A.root]; exact hw.self_of_nhds⟩

/--
**"The `k` petals at a point belong to different Fatou components", "at `c(0)` the parabolic basin
has period `n`"** [Jas26b, proof of Lemma 10.2(b)], for the component of
`0` at the root `ψ(1)`: it is mapped into itself by `f^n`, `n = k n₋`, and does not contain
`f^j(0)` for `0 < j < n` (`Dyn.phases`).
-/
theorem root_dyn (hF : Flower) {κ C₁ : ℝ} (hκ : 0 < κ) {ψp ψ : ℂ → ℂ} {nm k : ℕ}
    (S : Sat κ C₁ ψp ψ nm k) : ∃ x₀ χ R m w₀, Dyn (ψ 1) (k * nm) x₀ χ R m w₀ :=
  by
  obtain ⟨α, ξ, hξ, hα⟩ := root_cycle hκ S
  exact exists_dyn hF hα (by have := S.two_le; omega) hξ (mul_comm k nm)

/-- **[Jas26b, Lemma 10.2(b), first half]** at the root of a satellite component -/
theorem root_model (hF : Flower) (hJ : ParaJordan) {κ C₁ : ℝ} (hκ : 0 < κ) {ψp ψ : ℂ → ℂ}
    {nm k : ℕ} (S : Sat κ C₁ ψp ψ nm k) : ∃ Φ₀, RootModel (ψ 1) (k * nm) Φ₀ :=
  by
  obtain ⟨α, ξ, hξ, hα⟩ := root_cycle hκ S
  obtain ⟨x₀, χ, R, m, w₀, D⟩ := root_dyn hF hκ S
  exact
    D.rootModel
      (hJ _ α nm hα.pos hα.fix
        ⟨k, by have := S.two_le; omega, by rw [hα.mult, hξ.pow_eq_one]⟩)

/--
**[Jas26b, Section 10.2 and Lemma 10.2(b)], the dynamics at the root**: `RootFacts` from accepted
facts only
-/
theorem rootFacts (hF : Flower) (hJ : ParaJordan) (hO : OneCycle) (hRL : RaysLand)
    {κ C₁ : ℝ} (hκ : 0 < κ) : RootFacts κ C₁ :=
  by
  intro Y hY p ψp ψ nm k _ S _
  obtain ⟨α, ξ, hξ, hα⟩ := root_cycle hκ S
  have hk : 0 < k := by have := S.two_le; omega
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hk.ne'
  have hξ1 : ‖ξ‖ = 1 := hξ.norm'_eq_one hk.ne'
  have hn : 0 < k * nm := Nat.mul_pos hk hα.pos
  obtain ⟨x₀, χ, R, m, w₀, D⟩ := root_dyn hF hκ S
  have hG : Gr (ψ 1) 0 = 0 := Gr_basin D.zero
  have hcyc :
    ∀ (x : ℂ) (l : ℕ),
      0 < l →
        (f (ψ 1))^[l] x = x →
          ‖deriv (f (ψ 1))^[l] x‖ ≤ 1 →
            (f (ψ 1))^[k * nm] x = x ∧ HasDerivAt (f (ψ 1))^[k * nm] 1 x :=
    fun x l hl hx hd =>
    by
    obtain ⟨i, rfl⟩ := hO (ψ 1) α ξ nm k hα hk hξ x l hl hx hd
    have h1 : IsCycle (ψ 1) nm ((f (ψ 1))^[i] α) ξ := SatRoot.isCycle_shift hα i
    have h2 : (f (ψ 1))^[i] α ∈ cyc (ψ 1) nm ((f (ψ 1))^[i] α) :=
      Finset.mem_image.2 ⟨0, Finset.mem_range.2 hα.pos, rfl⟩
    have h3 := h1.hasDerivAt_mul hξ0 h2 k
    rwa [hξ.pow_eq_one] at h3
  refine
    ⟨⟨fun x l hl hx => ?_, fun ϑ x l hl hx hla ⟨q, hq, hd⟩ => ?_⟩, root_model hF hJ hκ S⟩
  · by_cases h : 1 < ‖deriv (f (ψ 1))^[l] x‖
    · exact Or.inl h
    · exact Or.inr (hcyc x l hl hx (not_lt.1 h)).1
  · have h1 : ‖deriv (f (ψ 1))^[l] x‖ = 1 := norm_eq_one_of_pow_eq_one hd hq.ne'
    obtain ⟨h2, h3⟩ := hcyc x l hl hx h1.le
    exact rays_fixed hF hRL hY hG hn h2 h3 hla

end MLC.RootMap
end
