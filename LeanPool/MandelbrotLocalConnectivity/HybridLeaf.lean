/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BdF

/-! # [Jas26a, Section 8.2]: the equation of a hybrid class in a Banach slice

`lyu417` proves `Lyu417` of `MLC.HybridCharts` from four ACCEPTED statements: `LyuLeaves` ([Lyu99,
Lemma 4.17]: the maps of
class `y` near `g` lie on leaves that are graphs with bounded slopes), `LyuCodim` ([Lyu99, Theorem
4.11]: the class has no
interior in the slice), `DH4` ([DH85, Theorem 4]) and `Walsh`. The two NEW steps of the paper are
proved here:

* `Leaves.one_leaf`: no other leaf of class `y` comes near `g`, so the zeros of `Ψ` near `g` are
  all maps of class `y`.
  The paper says "the line is transverse to the class, so the straightening is not constant on
  it". `Leaves.not_const` proves
  this from `LyuCodim`. If the class contained the vertical line near `g`, the leaves through the
  points of the line would
  meet every line of a direction close to `v` in points that accumulate at `g`; by `DH4` the class
  would contain these
  lines too, hence an open set. The leaves and `DH4` alone do not exclude a class that fills a
  neighborhood of `g`.
* `Collar.continued`: the continued restriction. In place of Rouche's theorem, the map in the
  coordinates `ψ, φ` is close to
  `t²` on a disk larger than the unit disk, with critical point `0`; its normalized square root is
  close to the identity
  and has a holomorphic inverse over the unit disk (`disc`), which gives the Riemann map of the
  continued source.

`chartsAt` and `mlc_of_section8` are the final results of Section 8, from accepted facts (`Lit8`)
and `New8`.

Also proved: the existence of the disks `U` and `Q` by repeated pullback (`QL.pull`, `QL.deep`,
`exists_slice`).
The formulations of the results of [Lyu99] and [DH85] follow their quotation in [Jas26a]; the
sources were not at hand. -/

@[expose] public section

namespace MLC
namespace HC
section
open Set Filter Topology Metric

/-! ## One leaf -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The projection to the horizontal space `ker D` along `v`. -/
noncomputable def hor (D : E →L[ℂ] ℂ) (v : E) (hv : D v = 1) :
    E →L[ℂ] LinearMap.ker (D : E →ₗ[ℂ] ℂ) :=
  (ContinuousLinearMap.id ℂ E - D.smulRight v).codRestrict _ fun u => by simp [hv]

lemma hor_coe (D : E →L[ℂ] ℂ) (v : E) (hv : D v = 1) (u : E) :
    (hor D v hv u : E) = u - D u • v :=
  rfl

lemma hor_self (D : E →L[ℂ] ℂ) (v : E) (hv : D v = 1) : hor D v hv v = 0 := by
  ext; simp [hor_coe, hv]

lemma ker_D {D : E →L[ℂ] ℂ} (x : LinearMap.ker (D : E →ₗ[ℂ] ℂ)) : D (x : E) = 0 := x.property

/-- Leaves of one class near `h₀`: graphs over one ball of the horizontal space `ker D` of
analytic functions with slopes
bounded by one constant; the points of a leaf lie in `W₀` and in the class; two leaves are equal
or disjoint; through every
point of the class near `h₀` there is a leaf. -/
structure Leaves (P : E → Prop) (W₀ : Set E) (h₀ : E) (D : E →L[ℂ] ℂ) (v : E) (ρ ε C : ℝ)
    (ℱ : Set (LinearMap.ker (D : E →ₗ[ℂ] ℂ) → ℂ)) : Prop where
  vert : D v = 1
  ρ_pos : 0 < ρ
  ε_pos : 0 < ε
  C_nonneg : 0 ≤ C
  an : ∀ φ ∈ ℱ, AnalyticOnNhd ℂ φ (ball 0 ρ)
  slope : ∀ φ ∈ ℱ, ∀ x ∈ ball (0 : LinearMap.ker (D : E →ₗ[ℂ] ℂ)) ρ, ∀ x' ∈ ball 0 ρ,
      ‖φ x - φ x'‖ ≤ C * ‖x - x'‖
  mem : ∀ φ ∈ ℱ, ∀ x ∈ ball (0 : LinearMap.ker (D : E →ₗ[ℂ] ℂ)) ρ, h₀ + (x : E) + φ x • v ∈ W₀
  cls : ∀ φ ∈ ℱ, ∀ x ∈ ball (0 : LinearMap.ker (D : E →ₗ[ℂ] ℂ)) ρ, P (h₀ + (x : E) + φ x • v)
  disj : ∀ φ ∈ ℱ, ∀ φ' ∈ ℱ, EqOn φ φ' (ball 0 ρ) ∨ ∀ x ∈ ball (0 : LinearMap.ker (D : E →ₗ[ℂ] ℂ))
      ρ, φ x ≠ φ' x
  through : ∀ h ∈ ball h₀ ε, P h → ∃ φ ∈ ℱ, ∃ x ∈ ball (0 : LinearMap.ker (D : E →ₗ[ℂ] ℂ)) ρ, h =
      h₀ + (x : E) + φ x • v

section
variable {P : E → Prop} {W₀ : Set E} {h₀ : E} {D : E →L[ℂ] ℂ} {v : E} {ρ ε C : ℝ}
  {ℱ : Set (LinearMap.ker (D : E →ₗ[ℂ] ℂ) → ℂ)}

/-- coordinates of a point of a leaf -/
lemma Leaves.coord (L : Leaves P W₀ h₀ D v ρ ε C ℱ) {x : LinearMap.ker (D : E →ₗ[ℂ] ℂ)}
    {z : ℂ} {h : E} (hh : h = h₀ + (x : E) + z • v) :
    D (h - h₀) = z ∧ hor D v L.vert (h - h₀) = x :=
  by
  have e : h - h₀ = (x : E) + z • v := by rw [hh]; abel
  have h1 : D (h - h₀) = z := by rw [e, map_add, map_smul, ker_D, L.vert]; simp
  refine ⟨h1, ?_⟩
  ext
  rw [hor_coe, h1, e]; abel

lemma Leaves.point (L : Leaves P W₀ h₀ D v ρ ε C ℱ) (h : E) :
    h = h₀ + (hor D v L.vert (h - h₀) : E) + D (h - h₀) • v := by
  rw [hor_coe]; abel

/-- The straightening is not constant on the vertical line: otherwise a leaf passes through each
of its points near `h₀`,
these leaves meet every line close to the vertical one in points accumulating at `h₀`, so the
straightening is constant on
all these lines, and the class contains an open set. -/
lemma Leaves.not_const (L : Leaves P W₀ h₀ D v ρ ε C ℱ) (hW : W₀ ∈ 𝓝 h₀)
    (dich : ∀ (u : E) (r : ℝ), 0 < r → (∀ l ∈ ball (0 : ℂ) r, h₀ + l • u ∈ W₀) →
      (∀ l ∈ ball (0 : ℂ) r, P (h₀ + l • u)) ∨ ∀ᶠ l in 𝓝[≠] (0 : ℂ), ¬ P (h₀ + l • u))
    (codim : ∀ O ⊆ W₀, IsOpen O → O.Nonempty → ∃ h ∈ O, ¬ P h) {r : ℝ} (hr : 0 < r)
    (hc : ∀ l ∈ ball (0 : ℂ) r, P (h₀ + l • v)) : False := by
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.1 hW
  -- lines close to the vertical one
  set O₁ : Set E := {u | ‖hor D v L.vert u‖ * (2 * C + 1) < 1 ∧ ‖D u - 1‖ < 1 / 4 ∧ ‖u‖ < ‖v‖ + 1}
      with hO₁
  have hO₁o : IsOpen O₁ := by
    have k1 : Continuous fun u : E => ‖hor D v L.vert u‖ * (2 * C + 1) := by fun_prop
    have k2 : Continuous fun u : E => ‖D u - 1‖ := by fun_prop
    exact (isOpen_lt k1 continuous_const).inter ((isOpen_lt k2 continuous_const).inter
      (isOpen_lt continuous_norm continuous_const))
  have hvO : v ∈ O₁ := ⟨by rw [hor_self]; simp, by rw [L.vert]; simp, by linarith⟩
  set r₂ : ℝ := δ / (‖v‖ + 1) with hr₂
  have hr₂0 : 0 < r₂ := by positivity
  have hin : ∀ u ∈ O₁, ∀ l ∈ ball (0 : ℂ) r₂, h₀ + l • u ∈ W₀ := by
    intro u hu l hl
    refine hδW ?_
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
    rw [mem_ball_zero_iff, hr₂, lt_div_iff₀ (by positivity)] at hl
    exact (mul_le_mul_of_nonneg_left hu.2.2.le (norm_nonneg _)).trans_lt hl
  have hall : ∀ u ∈ O₁, ∀ l ∈ ball (0 : ℂ) r₂, P (h₀ + l • u) := by
    intro u hu
    refine (dich u r₂ hr₂0 (hin u hu)).resolve_right fun hiso => ?_
    obtain ⟨η, hη, hηP⟩ := Metric.mem_nhdsWithin_iff.1 hiso
    set p := hor D v L.vert u with hp
    set d := D u with hd
    have hd1 : 3 / 4 ≤ ‖d‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (1 - d)
      rw [norm_one, sub_sub_cancel, norm_sub_rev] at h1
      linarith [hu.2.1]
    have hd0 : d ≠ 0 := norm_pos_iff.1 (by linarith)
    have hpC : C * ‖p‖ ≤ 1 / 2 := by have := hu.1; nlinarith [norm_nonneg p]
    have hp1 : ‖p‖ ≤ 1 := by
      have := hu.1
      nlinarith [norm_nonneg p, mul_nonneg L.C_nonneg (norm_nonneg p)]
    -- a small point of the vertical line
    set m := min (min r (η / 8)) (min (ρ / 8) (ε / (‖v‖ + 1))) with hm
    have hm0 : 0 < m := by have := L.ρ_pos; have := L.ε_pos; positivity
    set l : ℂ := ((m / 2 : ℝ) : ℂ) with hl
    have hln : ‖l‖ = m / 2 := by rw [hl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hl0 : l ≠ 0 := norm_pos_iff.1 (by rw [hln]; positivity)
    have m1 : m ≤ r := (min_le_left _ _).trans (min_le_left _ _)
    have m2 : m ≤ η / 8 := (min_le_left _ _).trans (min_le_right _ _)
    have m3 : m ≤ ρ / 8 := (min_le_right _ _).trans (min_le_left _ _)
    have m4 : m ≤ ε / (‖v‖ + 1) := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨φ, hφ, x, hx, hxe⟩ := L.through (h₀ + l • v) (by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, hln]
      rw [le_div_iff₀ (by positivity)] at m4
      nlinarith [norm_nonneg v]) (hc l (by rw [mem_ball_zero_iff, hln]; linarith))
    have hx0 : x = 0 ∧ φ x = l := by
      obtain ⟨c1, c2⟩ := L.coord hxe
      rw [add_sub_cancel_left, map_smul, L.vert, smul_eq_mul, mul_one] at c1
      rw [add_sub_cancel_left, map_smul, hor_self, smul_zero] at c2
      exact ⟨c2.symm, c1.symm⟩
    obtain ⟨rfl, hφ0⟩ := hx0
    -- the leaf meets the line of `u`
    let Φ : ℂ → ℂ := fun s => φ (s • p) / d
    have hball : ∀ s : ℂ, ‖s‖ ≤ 4 * ‖l‖ → s • p ∈ ball (0 : LinearMap.ker (D : E →ₗ[ℂ] ℂ)) ρ :=
        fun s hs => by
      rw [mem_ball_zero_iff, norm_smul]
      have : ‖s‖ * ‖p‖ ≤ ‖s‖ := mul_le_of_le_one_right (norm_nonneg _) hp1
      have := L.ρ_pos; linarith
    have hlip : ∀ a b : ℂ, ‖a‖ ≤ 4 * ‖l‖ → ‖b‖ ≤ 4 * ‖l‖ → ‖Φ a - Φ b‖ ≤ 2 / 3 * ‖a - b‖ := by
      intro a b ha hb
      have h1 := L.slope φ hφ _ (hball a ha) _ (hball b hb)
      rw [← sub_smul, norm_smul] at h1
      have h2 : Φ a - Φ b = (φ (a • p) - φ (b • p)) / d := by simp only [Φ]; ring
      rw [h2, norm_div, div_le_iff₀ (by linarith)]
      calc _ ≤ C * (‖a - b‖ * ‖p‖) := h1
        _ = (C * ‖p‖) * ‖a - b‖ := by ring
        _ ≤ 1 / 2 * ‖a - b‖ := by gcongr
        _ ≤ 2 / 3 * ‖a - b‖ * ‖d‖ := by nlinarith [norm_nonneg (a - b)]
    have hΦ0 : ‖Φ 0‖ ≤ 4 / 3 * ‖l‖ := by
      simp only [Φ, zero_smul, hφ0, norm_div]
      rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg l]
    have hmaps : MapsTo Φ (closedBall 0 (4 * ‖l‖)) (closedBall 0 (4 * ‖l‖)) := fun a ha => by
      rw [mem_closedBall_zero_iff] at *
      have h5 := hlip a 0 ha (by simp)
      rw [sub_zero] at h5
      calc ‖Φ a‖ = ‖(Φ a - Φ 0) + Φ 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖Φ a - Φ 0‖ + ‖Φ 0‖ := norm_add_le _ _
        _ ≤ 4 * ‖l‖ := by linarith
    have hcon : ContractingWith (2 / 3) (hmaps.restrict Φ (closedBall 0 (4 * ‖l‖))
        (closedBall 0 (4 * ‖l‖))) := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      have := hlip a b (mem_closedBall_zero_iff.1 a.property) (mem_closedBall_zero_iff.1 b.property)
      simpa [Subtype.dist_eq, dist_eq_norm] using this
    obtain ⟨s, hs, hfix, -⟩ := hcon.exists_fixedPoint' (isCompact_closedBall _ _).isComplete hmaps
      (mem_closedBall_self (by positivity)) (edist_ne_top _ _)
    rw [mem_closedBall_zero_iff] at hs
    have hfix' : φ (s • p) = s * d := by
      have : φ (s • p) / d = s := hfix
      rw [div_eq_iff hd0] at this; exact this
    have hs0 : s ≠ 0 := fun h => by
      rw [h, zero_smul, hφ0, zero_mul] at hfix'; exact hl0 hfix'
    refine hηP ⟨mem_ball_zero_iff.2 (show ‖s‖ < η by linarith), hs0⟩ ?_
    have h6 := L.cls φ hφ _ (hball s hs)
    rw [hfix'] at h6
    convert h6 using 1
    have e : ((s • p : LinearMap.ker (D : E →ₗ[ℂ] ℂ)) : E) = s • (u - d • v) := by
      rw [Submodule.coe_smul, hp, hor_coe]
    rw [e, smul_sub, smul_smul]; abel
  -- an open set in the class
  set t : ℂ := ((r₂ / 2 : ℝ) : ℂ) with ht
  have htn : ‖t‖ = r₂ / 2 := by rw [ht, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have ht0 : t ≠ 0 := norm_pos_iff.1 (by rw [htn]; positivity)
  have htb : t ∈ ball (0 : ℂ) r₂ := by rw [mem_ball_zero_iff, htn]; linarith
  have hopen : IsOpen ((fun u : E => h₀ + t • u) '' O₁) :=
    ((Homeomorph.addLeft h₀).isOpenMap.comp (Homeomorph.smulOfNeZero t ht0).isOpenMap) _ hO₁o
  obtain ⟨_, ⟨u, hu, rfl⟩, h2⟩ := codim _ (by rintro _ ⟨u, hu, rfl⟩; exact hin u hu t htb)
      hopen ⟨_, v, hvO, rfl⟩
  exact h2 (hall u hu t htb)

/-- **[Jas26a, Section 8.2]**: "No other leaf of class `y` comes near `g`." The class near `h₀` is
the leaf through `h₀`. -/
lemma Leaves.one_leaf (L : Leaves P W₀ h₀ D v ρ ε C ℱ) (hW : W₀ ∈ 𝓝 h₀) (hP : P h₀)
    (dich : ∀ (u : E) (r : ℝ), 0 < r → (∀ l ∈ ball (0 : ℂ) r, h₀ + l • u ∈ W₀) →
      (∀ l ∈ ball (0 : ℂ) r, P (h₀ + l • u)) ∨ ∀ᶠ l in 𝓝[≠] (0 : ℂ), ¬ P (h₀ + l • u))
    (codim : ∀ O ⊆ W₀, IsOpen O → O.Nonempty → ∃ h ∈ O, ¬ P h) :
    ∃ φ ∈ ℱ, φ 0 = 0 ∧ ∀ᶠ h in 𝓝 h₀, (P h ↔ D (h - h₀) = φ (hor D v L.vert (h - h₀))) := by
  obtain ⟨φ, hφ, x, hx, hxe⟩ := L.through h₀ (mem_ball_self L.ε_pos) hP
  obtain ⟨c1, c2⟩ := L.coord hxe
  rw [sub_self, map_zero] at c1 c2
  subst c2
  refine ⟨φ, hφ, c1.symm, ?_⟩
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.1 hW
  have hiso : ∀ᶠ l in 𝓝[≠] (0 : ℂ), ¬ P (h₀ + l • v) := by
    have hr : 0 < δ / (‖v‖ + 1) := by positivity
    refine (dich v _ hr fun l hl => hδW ?_).resolve_left fun hc => L.not_const hW dich codim hr hc
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
    rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hl
    nlinarith [norm_nonneg l]
  obtain ⟨η, hη, hηP⟩ := Metric.mem_nhdsWithin_iff.1 hiso
  have t1 : Tendsto (fun h : E => hor D v L.vert (h - h₀)) (𝓝 h₀) (𝓝 0) := by
    have : Continuous fun h : E => hor D v L.vert (h - h₀) := by fun_prop
    simpa using this.tendsto h₀
  have t2 : Tendsto (fun h : E => ‖D (h - h₀)‖ + C * ‖hor D v L.vert (h - h₀)‖) (𝓝 h₀) (𝓝 0) := by
    have : Continuous fun h : E => ‖D (h - h₀)‖ + C * ‖hor D v L.vert (h - h₀)‖ := by fun_prop
    simpa using this.tendsto h₀
  filter_upwards [t1.eventually_mem (ball_mem_nhds 0 L.ρ_pos), t2.eventually_lt_const hη,
      ball_mem_nhds h₀ L.ε_pos]
    with h h1 h2 h3
  constructor
  · intro hPh
    obtain ⟨φ', hφ', x, hx', he⟩ := L.through h h3 hPh
    obtain ⟨d1, d2⟩ := L.coord he
    have h0 : φ' 0 = 0 := by
      by_contra hne
      refine hηP ⟨mem_ball_zero_iff.2 ?_, hne⟩ ?_
      · have h4 := L.slope φ' hφ' 0 (mem_ball_self L.ρ_pos) x hx'
        rw [zero_sub, norm_neg, ← d2] at h4
        calc ‖φ' 0‖ = ‖(φ' 0 - φ' x) + φ' x‖ := by rw [sub_add_cancel]
          _ ≤ ‖φ' 0 - φ' x‖ + ‖φ' x‖ := norm_add_le _ _
          _ ≤ C * ‖hor D v L.vert (h - h₀)‖ + ‖D (h - h₀)‖ :=
              by rw [d1]; rw [← d2]; rw [d2] at h4 ⊢; gcongr
          _ < η := by linarith
      · have := L.cls φ' hφ' 0 (mem_ball_self L.ρ_pos)
        simpa using this
    rcases L.disj φ' hφ' φ hφ with h5 | h5
    · rw [d1, d2]; exact h5 hx'
    · exact absurd (h0.trans c1) (h5 0 (mem_ball_self L.ρ_pos))
  · intro he
    rw [L.point h, he]
    exact L.cls φ hφ _ h1

/--
The equation: vertical coordinate minus the function whose graph is the leaf through `h₀`.
-/
lemma Leaves.equation (L : Leaves P W₀ h₀ D v ρ ε C ℱ) (hW : W₀ ∈ 𝓝 h₀) (hP : P h₀)
    (dich :
      ∀ (u : E) (r : ℝ),
        0 < r →
          (∀ l ∈ ball (0 : ℂ) r, h₀ + l • u ∈ W₀) →
            (∀ l ∈ ball (0 : ℂ) r, P (h₀ + l • u)) ∨ ∀ᶠ l in 𝓝[≠] (0 : ℂ), ¬P (h₀ + l • u))
    (codim : ∀ O ⊆ W₀, IsOpen O → O.Nonempty → ∃ h ∈ O, ¬P h) :
    ∃ Ψ : E → ℂ, ∀ᶠ h in 𝓝 h₀, AnalyticAt ℂ Ψ h ∧ fderiv ℂ Ψ h ≠ 0 ∧ (Ψ h = 0 ↔ P h) :=
  by
  obtain ⟨φ, hφ, h0, hz⟩ := L.one_leaf hW hP dich codim
  refine ⟨fun h => D (h - h₀) - φ (hor D v L.vert (h - h₀)), ?_⟩
  have hc : Continuous fun h : E => hor D v L.vert (h - h₀) := by fun_prop
  have t1 :
    ∀ᶠ h in 𝓝 h₀, hor D v L.vert (h - h₀) ∈ ball (0 : LinearMap.ker (D : E →ₗ[ℂ] ℂ)) ρ :=
    hc.continuousAt.eventually_mem (by simpa using ball_mem_nhds _ L.ρ_pos)
  filter_upwards [hz, t1] with h h1 h2
  have han : AnalyticAt ℂ (fun h => D (h - h₀) - φ (hor D v L.vert (h - h₀))) h :=
    by
    have a1 : AnalyticAt ℂ (fun h : E => h - h₀) h := analyticAt_id.sub analyticAt_const
    refine ((D.analyticAt _).comp a1).sub ?_
    exact
      AnalyticAt.comp (g := φ) (f := fun h => hor D v L.vert (h - h₀)) (L.an φ hφ _ h2)
        (((hor D v L.vert).analyticAt _).comp a1)
  refine ⟨han, fun hd => ?_, by rw [h1, sub_eq_zero]⟩
  have h3 : HasDerivAt (fun t : ℂ => h + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add h
  have hf := han.differentiableAt.hasFDerivAt
  have e0 : h = h + (0 : ℂ) • v := by simp
  rw [hd] at hf
  have h4 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℂ => h + t • v) (0 : ℂ) (e0 ▸ hf) h3
  have h5 : HasDerivAt (fun t : ℂ => (D (h - h₀) - φ (hor D v L.vert (h - h₀))) + t) 1 0 :=
    (hasDerivAt_id (0 : ℂ)).const_add _
  have h6 := h4.unique (h5.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  · simp at h6
  · have e : h + t • v - h₀ = (h - h₀) + t • v := by abel
    simp only [Function.comp_apply, e, map_add, map_smul, hor_self, L.vert, smul_zero,
      add_zero, smul_eq_mul, mul_one]
    ring

end
end
section
open Set Filter Topology Metric

/-! ## The continued restriction in a disk -/

/-- Inverse of a map near the identity. -/
lemma near_id {s : ℂ → ℂ} {R η : ℝ} (hR : 1 < R) (hs : DifferentiableOn ℂ s (ball 0 R))
    (hη0 : 0 ≤ η)
    (hb : ∀ t ∈ ball (0 : ℂ) R, ‖s t‖ ≤ η) (hη : 4 * η ≤ R - 1) :
    ∃ τ : ℂ → ℂ, DifferentiableOn ℂ τ (ball 0 1) ∧ ContinuousOn τ (closedBall 0 1) ∧
      ∀ w ∈ closedBall (0 : ℂ) 1, τ w ∈ ball (0 : ℂ) R ∧ τ w + s (τ w) = w := by
  set r := 1 + η with hr
  have hrR : r + (R - 1) / 2 < R := by rw [hr]; linarith
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have hder : ∀ t ∈ closedBall (0 : ℂ) r, ‖deriv s t‖ ≤ 1 / 2 := by
    intro t ht
    have hR2 : 0 < (R - 1) / 2 := by linarith
    have h1 : closedBall t ((R - 1) / 2) ⊆ ball 0 R := fun z hz => by
      rw [mem_closedBall_zero_iff] at ht
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      calc ‖z‖ = ‖(z - t) + t‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - t‖ + ‖t‖ := norm_add_le _ _
        _ < R := by linarith
    have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR2
      ((hs.mono h1).diffContOnCl_ball Subset.rfl) (fun z hz => hb z (h1 (sphere_subset_closedBall
          hz)))
    refine h2.trans ?_
    rw [div_le_iff₀ hR2]; linarith
  have hlip : ∀ a ∈ closedBall (0 : ℂ) r, ∀ b ∈ closedBall (0 : ℂ) r, ‖s a - s b‖ ≤ 1 / 2 * ‖a -
      b‖ := fun a ha b hb =>
    (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => hs.differentiableAt (isOpen_ball.mem_nhds (hsub hx))) hder hb ha
  have hex : ∀ w ∈ closedBall (0 : ℂ) 1, ∃ t ∈ closedBall (0 : ℂ) r, t + s t = w := by
    intro w hw
    have hmaps : MapsTo (fun t => w - s t) (closedBall 0 r) (closedBall 0 r) := fun t ht => by
      rw [mem_closedBall_zero_iff] at *
      refine (norm_sub_le _ _).trans ?_
      have := hb t (hsub (mem_closedBall_zero_iff.2 ht)); linarith
    have hcon : ContractingWith (1 / 2) (hmaps.restrict (fun t => w - s t) (closedBall 0 r)
        (closedBall 0 r)) := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      have := hlip _ b.property _ a.property
      rw [norm_sub_rev (b : ℂ)] at this
      simpa [Subtype.dist_eq, dist_eq_norm] using this
    obtain ⟨t, ht, hfix, -⟩ := hcon.exists_fixedPoint' (isCompact_closedBall _ _).isComplete hmaps
      (mem_closedBall_self (by linarith)) (edist_ne_top _ _)
    refine ⟨t, ht, ?_⟩
    have : w - s t = t := hfix
    linear_combination -this
  choose! τ hτ1 hτ2 using hex
  have hτL : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ w' ∈ closedBall (0 : ℂ) 1, dist (τ w) (τ w')
      ≤ (2 : NNReal) * dist w w' := by
    intro w hw w' hw'
    have h1 := hlip _ (hτ1 w hw) _ (hτ1 w' hw')
    have h2 : τ w - τ w' = (w - w') - (s (τ w) - s (τ w')) :=
        by linear_combination hτ2 w hw - hτ2 w' hw'
    have h3 : ‖τ w - τ w'‖ ≤ ‖w - w'‖ + ‖s (τ w) - s (τ w')‖ := by rw [h2]; exact norm_sub_le _ _
    rw [dist_eq_norm, dist_eq_norm]; push_cast; linarith
  have hcont : ContinuousOn τ (closedBall 0 1) := (LipschitzOnWith.of_dist_le_mul hτL).continuousOn
  refine ⟨τ, fun w hw => ?_, hcont, fun w hw => ⟨hsub (hτ1 w hw), hτ2 w hw⟩⟩
  have hw' := ball_subset_closedBall hw
  have hd := (hasDerivAt_id (τ w)).add (hs.differentiableAt (isOpen_ball.mem_nhds (hsub (hτ1 w
      hw')))).hasDerivAt
  have hne : 1 + deriv s (τ w) ≠ 0 := fun h => by
    have h1 := hder _ (hτ1 w hw')
    rw [← neg_eq_of_add_eq_zero_right h, norm_neg, norm_one] at h1; norm_num at h1
  exact (hd.of_local_left_inverse (hcont.continuousAt (closedBall_mem_nhds_of_mem hw)) hne
    (by filter_upwards [isOpen_ball.mem_nhds hw] with x hx using hτ2 x (ball_subset_closedBall
        hx))).differentiableAt.differentiableWithinAt

/-- The principal root is near one, near one. -/
lemma root_near' {u : ℂ} (hu : ‖u - 1‖ < 1) :
    u ∈ Complex.slitPlane ∧ ‖u ^ (1 / 2 : ℂ) - 1‖ ≤ ‖u - 1‖ :=
  by
  have h1 : u ∈ Complex.slitPlane := by
    left
    have := (Complex.abs_re_le_norm (u - 1)).trans_lt hu
    rw [abs_lt] at this; simp at this; linarith
  refine ⟨h1, ?_⟩
  have h2 : 0 ≤ (u ^ (1 / 2 : ℂ)).re :=
    by
    have h3 : (u ^ (1 / 2 : ℂ)) = Complex.exp (Complex.log u * (1 / 2)) :=
      Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h1) _
    rw [h3, Complex.exp_re]
    refine mul_nonneg (Real.exp_nonneg _) (Real.cos_nonneg_of_mem_Icc ?_)
    have e : (Complex.log u * (1 / 2)).im = Complex.arg u / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.im_mul_ofReal,
        Complex.log_im];
      ring
    rw [e]
    constructor <;> linarith [Complex.neg_pi_lt_arg u, Complex.arg_le_pi u]
  have h4 : 1 ≤ ‖u ^ (1 / 2 : ℂ) + 1‖ :=
    by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.one_re]; linarith
  have h5 : u - 1 = (u ^ (1 / 2 : ℂ) - 1) * (u ^ (1 / 2 : ℂ) + 1) :=
    by
    have : (u ^ (1 / 2 : ℂ)) ^ 2 = u := by rw [← Complex.cpow_nat_mul]; simp
    linear_combination -this
  rw [h5, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) h4

/-- A function with a double zero at the center of a disk, divided by the square. -/
lemma div_sq {E : ℂ → ℂ} {R η : ℝ} (hR : 1 < R) (hE : DifferentiableOn ℂ E (ball 0 R))
    (h0 : E 0 = 0) (h1 : deriv E 0 = 0) (hb : ∀ t ∈ ball (0 : ℂ) R, ‖E t‖ ≤ η) :
    ∃ e : ℂ → ℂ,
      DifferentiableOn ℂ e (ball 0 R) ∧
        (∀ t ∈ ball (0 : ℂ) R, ‖e t‖ ≤ η) ∧ ∀ t, E t = t ^ 2 * e t :=
  by
  have hR0 : 0 < R := by linarith
  have key :
    ∀ E : ℂ → ℂ,
      DifferentiableOn ℂ E (ball 0 R) →
        E 0 = 0 →
          (∀ t ∈ ball (0 : ℂ) R, ‖E t‖ ≤ η) →
            DifferentiableOn ℂ (dslope E 0) (ball 0 R) ∧
              (∀ t ∈ ball (0 : ℂ) R, ‖dslope E 0 t‖ ≤ η) ∧ ∀ t, E t = t * dslope E 0 t :=
    by
    intro E hE h0 hb
    refine
      ⟨(Complex.differentiableOn_dslope (ball_mem_nhds 0 hR0)).2 hE, fun t ht => ?_,
        fun t => ?_⟩
    · have hη : 0 ≤ η := (norm_nonneg _).trans (hb 0 (mem_ball_self hR0))
      have :=
        Complex.norm_dslope_le_div_of_mapsTo_ball (R₂ := η) hE
          (fun z hz => by rw [h0]; exact mem_closedBall_zero_iff.2 (hb z hz)) ht
      exact this.trans (div_le_self hη hR.le)
    · have := sub_smul_dslope E 0 t
      rw [h0, sub_zero, sub_zero, smul_eq_mul] at this; exact this.symm
  obtain ⟨a1, a2, a3⟩ := key E hE h0 hb
  obtain ⟨b1, b2, b3⟩ := key _ a1 (by rw [dslope_same, h1]) a2
  exact ⟨_, b1, b2, fun t => by rw [a3 t, b3 t]; ring⟩

/-- A map near `t²`, with critical point `0`, on a disk larger than the unit disk: over the unit
disk it is a double cover
branched over its value at `0`. -/
lemma disc {F : ℂ → ℂ} {R ε : ℝ} (hR : 1 < R) (hR2 : R ≤ 2) (hF : DifferentiableOn ℂ F (ball 0 R))
    (h1 : deriv F 0 = 0)
    (hb : ∀ t ∈ ball (0 : ℂ) R, ‖F t - t ^ 2‖ ≤ ε) (hε : 200 * ε ≤ R - 1) :
    ∃ τ : ℂ → ℂ, DifferentiableOn ℂ τ (ball 0 1) ∧ ContinuousOn τ (closedBall 0 1)
        ∧ InjOn τ (closedBall 0 1) ∧ τ 0 = 0 ∧
      ‖F 0‖ < 1 ∧ ∀ w ∈ closedBall (0 : ℂ) 1, τ w ∈ ball (0 : ℂ) R ∧ F (τ w) = moeb (F 0) (w ^ 2)
          := by
  have hR0 : 0 < R := by linarith
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR0
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hb 0 h00)
  set a := F 0 with ha
  have ha1 : ‖a‖ ≤ ε := by simpa using hb 0 h00
  have hsq : ∀ t, HasDerivAt (fun t : ℂ => t ^ 2) (2 * t) t :=
      fun t => by simpa using hasDerivAt_pow 2 t
  obtain ⟨e, he, heb, hee⟩ := div_sq (E := fun t => F t - t ^ 2 - a) (η := 2 * ε) hR
    ((hF.sub (differentiable_pow 2).differentiableOn).sub_const a) (by simp [ha])
    (by
      have h2 := ((hF.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt.sub (hsq
          0)).sub_const a
      have h3 := h2.deriv
      rw [h1] at h3; simpa using h3)
    (fun t ht => (norm_sub_le _ _).trans (by linarith [hb t ht]))
  have hFe : ∀ t, F t - a = t ^ 2 * (1 + e t) := fun t => by linear_combination hee t
  have hF5 : ∀ t ∈ ball (0 : ℂ) R, ‖F t‖ ≤ 5 := fun t ht => by
    have h2 := hb t ht
    rw [mem_ball_zero_iff] at ht
    calc ‖F t‖ = ‖(F t - t ^ 2) + t ^ 2‖ := by rw [sub_add_cancel]
      _ ≤ ‖F t - t ^ 2‖ + ‖t ^ 2‖ := norm_add_le _ _
      _ ≤ 5 := by rw [norm_pow]; nlinarith [norm_nonneg t]
  set c := (starRingEnd ℂ) a with hc
  have hcn : ‖c‖ ≤ ε := by rw [hc, RCLike.norm_conj]; exact ha1
  have hcF : ∀ t ∈ ball (0 : ℂ) R, ‖c * F t‖ ≤ 5 * ε := fun t ht => by
    rw [norm_mul]
    calc _ ≤ ε * 5 := mul_le_mul hcn (hF5 t ht) (norm_nonneg _) hε0
      _ = _ := by ring
  have hden : ∀ t ∈ ball (0 : ℂ) R, 1 / 2 ≤ ‖1 - c * F t‖ := fun t ht => by
    have h2 := norm_sub_norm_le (1 : ℂ) (c * F t)
    rw [norm_one] at h2
    linarith [hcF t ht]
  have hden0 : ∀ t ∈ ball (0 : ℂ) R, 1 - c * F t ≠ 0 := fun t ht => norm_pos_iff.1 (by
      linarith [hden t ht])
  set q : ℂ → ℂ := fun t => (1 + e t) / (1 - c * F t) with hq
  have hq1 : ∀ t ∈ ball (0 : ℂ) R, ‖q t - 1‖ ≤ 14 * ε := fun t ht => by
    have h2 : q t - 1 = (e t + c * F t) / (1 - c * F t) := by
      have := hden0 t ht
      simp only [hq]; field_simp; ring
    rw [h2, norm_div, div_le_iff₀ (by linarith [hden t ht])]
    calc _ ≤ ‖e t‖ + ‖c * F t‖ := norm_add_le _ _
      _ ≤ 14 * ε * (1 / 2) := by linarith [heb t ht, hcF t ht]
      _ ≤ _ := by gcongr; exact hden t ht
  have hqd : DifferentiableOn ℂ q (ball 0 R) := (he.const_add 1).div ((hF.const_mul c).const_sub
      1) hden0
  have hq2 : ∀ t ∈ ball (0 : ℂ) R, ‖q t - 1‖ < 1 := fun t ht => (hq1 t ht).trans_lt (by linarith)
  set s : ℂ → ℂ := fun t => t * (q t ^ (1 / 2 : ℂ) - 1) with hs
  have hsd : DifferentiableOn ℂ s (ball 0 R) :=
    differentiableOn_id.mul ((hqd.cpow_const fun t ht => (root_near' (hq2 t ht)).1).sub_const 1)
  obtain ⟨τ, t1, t2, t3⟩ := near_id (η := 25 / 100 * (R - 1)) hR hsd (by linarith) (fun t ht => by
    have h2 := ((root_near' (hq2 t ht)).2).trans (hq1 t ht)
    rw [mem_ball_zero_iff] at ht
    simp only [hs, norm_mul]
    calc _ ≤ 2 * (14 * ε) := mul_le_mul (by linarith) h2 (norm_nonneg _) (by norm_num)
      _ ≤ _ := by linarith) (by linarith)
  have hσ : ∀ w ∈ closedBall (0 : ℂ) 1, τ w * q (τ w) ^ (1 / 2 : ℂ) = w := fun w hw => by
    have := (t3 w hw).2
    simp only [hs] at this; linear_combination this
  have h01 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  refine ⟨τ, t1, t2, fun w hw w' hw' h => by rw [← (t3 w hw).2, ← (t3 w' hw').2, h], ?_,
      by linarith,
    fun w hw => ⟨(t3 w hw).1, ?_⟩⟩
  · rcases mul_eq_zero.1 (hσ 0 h01) with h | h
    · exact h
    · exfalso
      have h2 : q (τ 0) ≠ 0 := Complex.slitPlane_ne_zero (root_near' (hq2 _ (t3 0 h01).1)).1
      exact h2 ((Complex.cpow_eq_zero_iff _ _).1 h).1
  · have hb' := (t3 w hw).1
    have hsqq : (q (τ w) ^ (1 / 2 : ℂ)) ^ 2 = q (τ w) := by rw [← Complex.cpow_nat_mul]; simp
    have h2 : w ^ 2 * (1 - c * F (τ w)) = F (τ w) - a := by
      have h5 : w ^ 2 = τ w ^ 2 * q (τ w) := by
        conv_lhs => rw [← hσ w hw]
        rw [mul_pow, hsqq]
      rw [h5, hFe]
      have := hden0 _ hb'
      simp only [hq]; field_simp
    have h3 : 1 + c * w ^ 2 ≠ 0 := fun h => by
      have h4 : ‖c * w ^ 2‖ = 1 := by rw [← neg_eq_of_add_eq_zero_right h, norm_neg, norm_one]
      rw [norm_mul, norm_pow] at h4
      rw [mem_closedBall_zero_iff] at hw
      have : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
      nlinarith [norm_nonneg c, norm_nonneg w]
    rw [moeb, eq_div_iff h3]
    linear_combination -h2

/-- `moeb a` maps the unit circle to itself. -/
lemma moeb_circle {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) : ‖moeb a z‖ = 1 :=
  by
  have key :
    ‖1 + (starRingEnd ℂ) a * z‖ ^ 2 - ‖z + a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
    by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im]
    ring
  have hne : 1 + (starRingEnd ℂ) a * z ≠ 0 := fun h =>
    by
    have h4 : ‖(starRingEnd ℂ) a * z‖ = 1 := by
      rw [← neg_eq_of_add_eq_zero_right h, norm_neg, norm_one]
    rw [norm_mul, RCLike.norm_conj, hz, mul_one] at h4; exact ha.ne h4
  rw [hz, one_pow, sub_self, mul_zero, sub_eq_zero] at key
  rw [moeb, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hne)]
  exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 key).symm

lemma moeb_zero (a : ℂ) : moeb a 0 = a := by simp [moeb]

lemma moeb_image {a : ℂ} (ha : ‖a‖ < 1) : moeb a '' ball 0 1 = ball 0 1 := by
  refine Subset.antisymm (moeb_maps ha).image_subset fun s hs => ?_
  obtain ⟨z, hz, h, -⟩ := exists_moeb_eq ha (mem_ball_zero_iff.1 hs)
  exact ⟨z, hz, h⟩

lemma moeb_inj {a : ℂ} (ha : ‖a‖ < 1) : InjOn (moeb a) (ball 0 1) := by
  intro z hz w hw h
  have h1 := moeb_den ha (mem_ball_zero_iff.1 hz)
  have h2 := moeb_den ha (mem_ball_zero_iff.1 hw)
  rw [moeb, moeb, div_eq_div_iff h1 h2] at h
  have h3 : (z - w) * (1 - (starRingEnd ℂ) a * a) = 0 := by linear_combination h
  refine sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right fun h4 => ?_)
  have h5 : ‖(starRingEnd ℂ) a * a‖ = 1 := by rw [← sub_eq_zero.1 h4, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h5
  nlinarith [norm_nonneg a]

lemma unif_moeb {φ : ℂ → ℂ} {V : Set ℂ} {b a : ℂ} (h : Unif φ V b) (ha : ‖a‖ < 1) :
    Unif (fun t => φ (moeb a t)) V (φ a) :=
  ⟨h.diff.comp (moeb_diff ha) (moeb_maps ha), h.inj.comp (moeb_inj ha) (moeb_maps ha), by
    rw [show (fun t => φ (moeb a t)) = φ ∘ moeb a from rfl, image_comp, moeb_image ha, h.image], by
    simp only [moeb_zero]⟩

end
section
open Set Filter Topology Metric Asymptotics

/-- The inverse of a univalent map of a disk about `0`. -/
lemma inv_R {ω : ℂ → ℂ} {R : ℝ} (hd : DifferentiableOn ℂ ω (ball 0 R))
    (hi : InjOn ω (ball 0 R)) :
    IsOpen (ω '' ball 0 R) ∧
      ∃ g : ℂ → ℂ,
        DifferentiableOn ℂ g (ω '' ball 0 R) ∧
          MapsTo g (ω '' ball 0 R) (ball 0 R) ∧
            (∀ z ∈ ball (0 : ℂ) R, g (ω z) = z) ∧ ∀ w ∈ ω '' ball 0 R, ω (g w) = w :=
  by
  have hst : ∀ z ∈ ball (0 : ℂ) R, HasStrictDerivAt ω (deriv ω z) z ∧ deriv ω z ≠ 0 :=
    fun z hz =>
    ⟨(hd.analyticAt (isOpen_ball.mem_nhds hz)).hasStrictDerivAt,
      Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi hz⟩
  refine ⟨?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨t, ht, rfl⟩
    rw [← (hst t ht).1.map_nhds_eq (hst t ht).2]
    exact image_mem_map (isOpen_ball.mem_nhds ht)
  have hsurj : ∀ w ∈ ω '' ball 0 R, ∃ z ∈ ball (0 : ℂ) R, ω z = w := fun w hw => hw
  choose! g hg1 hg2 using hsurj
  have hgl : ∀ z ∈ ball (0 : ℂ) R, g (ω z) = z := fun z hz =>
    hi (hg1 _ (mem_image_of_mem _ hz)) hz (hg2 _ (mem_image_of_mem _ hz))
  refine ⟨g, fun w hw => ?_, hg1, hgl, hg2⟩
  have hz := hg1 w hw
  have h1 :=
    (hst _ hz).1.to_local_left_inverse (hst _ hz).2 (g := g)
      (by filter_upwards [isOpen_ball.mem_nhds hz] with z hz using hgl z hz)
  rw [hg2 w hw] at h1
  exact h1.hasDerivAt.differentiableAt.differentiableWithinAt

lemma Nrm.deriv {g : ℂ → ℂ} (h : Nrm g) : HasDerivAt g 0 0 :=
  by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, smul_zero, sub_zero]
  have h2 : (fun z : ℂ => z ^ 2) =o[𝓝 0] fun z : ℂ => z := by
    simpa using isLittleO_pow_id (𝕜 := ℂ) one_lt_two
  have h3 : (fun z : ℂ => z ^ 3) =o[𝓝 0] fun z : ℂ => z := by
    simpa using isLittleO_pow_id (𝕜 := ℂ) (n := 3) (by norm_num)
  exact ((h.trans_isLittleO h3).add h2).congr_left fun z => by ring

/--
A quadratic-like restriction `g : ψ(D) → Q = φ(D)` with `g(ψ(t)) = φ(t²)`, that extends over a
collar: `ψ` and `φ`
are univalent on a larger disk, and `ψ` maps it into `Q`. -/
structure Collar (g ψ φ : ℂ → ℂ) (R : ℝ) (Q : Set ℂ) : Prop where
  hR : 1 < R
  ψd : DifferentiableOn ℂ ψ (ball 0 R)
  ψi : InjOn ψ (ball 0 R)
  φd : DifferentiableOn ℂ φ (ball 0 R)
  φi : InjOn φ (ball 0 R)
  ψ0 : ψ 0 = 0
  eq : ∀ t : ℂ, ‖t‖ < R → ‖t ^ 2‖ < R → g (ψ t) = φ (t ^ 2)
  im : φ '' ball 0 1 = Q
  sub : ψ '' ball 0 R ⊆ Q

/--
**The continued restriction** ([Jas26a, Section 8.2]): for `f` close to `g` in the slice, `f` is
quadratic-like from the
component `Q'_f` of `f⁻¹(Q)` about `0` onto `Q`, and `Q'_f` stays in a fixed neighborhood of the
closed source of `g`.
-/
lemma Collar.continued {g ψ φ : ℂ → ℂ} {R : ℝ} {U Q : Set ℂ} (N : Collar g ψ φ R Q)
    (hU : IsOpen U) (hQU : closure Q ⊆ U) {h₀ : Tan U} (he : EqOn (fn h₀) g U) {ρ : ℝ}
    (hρ : 1 < ρ) :
    ∀ᶠ h in 𝓝 h₀, QL (fn h) (cs (fn h) U Q) Q ∧ closure (cs (fn h) U Q) ⊆ ψ '' ball 0 ρ :=
  by
  have hR := N.hR
  obtain ⟨R₁, ⟨a1, a2, a3⟩, a4⟩ : ∃ R₁ : ℝ, (R₁ < ρ ∧ R₁ < 2 ∧ R₁ ^ 2 < R) ∧ 1 < R₁ :=
    by
    have c1 : ∀ᶠ x : ℝ in 𝓝[>] 1, x < ρ ∧ x < 2 ∧ x ^ 2 < R :=
      by
      refine
        (nhdsWithin_le_nhds (a := (1 : ℝ)))
          ((eventually_lt_nhds hρ).and ((eventually_lt_nhds one_lt_two).and ?_))
      exact
        (continuous_pow 2).continuousAt.eventually_lt continuousAt_const (by simpa using hR)
    exact (c1.and self_mem_nhdsWithin).exists
  have hR₁0 : 0 < R₁ := by linarith
  have hR₁R : R₁ < R := lt_trans (by nlinarith) a3
  have hsubR : closedBall (0 : ℂ) R₁ ⊆ ball 0 R := closedBall_subset_ball hR₁R
  have hQU' : Q ⊆ U := subset_closure.trans hQU
  have hψU : ∀ t ∈ ball (0 : ℂ) R, ψ t ∈ U := fun t ht =>
    hQU' (N.sub (mem_image_of_mem _ ht))
  have hsqR : ∀ t ∈ closedBall (0 : ℂ) R₁, ‖t ^ 2‖ < R := fun t ht =>
    by
    rw [mem_closedBall_zero_iff] at ht
    rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_lt a3
  obtain ⟨hφo, Φ, hΦd, hΦm, hΦl, hΦr⟩ := inv_R N.φd N.φi
  set ε : ℝ := (R₁ - 1) / 200 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have key :=
    tube (l := 𝓝 h₀) (isCompact_closedBall (0 : ℂ) R₁) (P := fun h t =>
      fn h (ψ t) ∈ φ '' ball 0 R ∧ ‖Φ (fn h (ψ t)) - t ^ 2‖ < ε) fun t ht =>
      by
      have ht' := hsubR ht
      have e1 : fn h₀ (ψ t) = φ (t ^ 2) := by
        rw [he (hψU t ht'), N.eq t (mem_ball_zero_iff.1 ht') (hsqR t ht)]
      have htq : t ^ 2 ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (hsqR t ht)
      have c0 :
        Tendsto (fun q : Tan U × ℂ => fn h₀ (ψ q.2)) (𝓝 h₀ ×ˢ 𝓝 t) (𝓝 (fn h₀ (ψ t))) :=
        by
        have : ContinuousAt (fun s => fn h₀ (ψ s)) t :=
          ((((fn_diff h₀).1.differentiableAt (hU.mem_nhds (hψU t ht'))).comp t
              (N.ψd.differentiableAt (isOpen_ball.mem_nhds ht')))).continuousAt
        exact this.tendsto.comp tendsto_snd
      have c1 :
        Tendsto (fun q : Tan U × ℂ => fn q.1 (ψ q.2) - fn h₀ (ψ q.2)) (𝓝 h₀ ×ˢ 𝓝 t) (𝓝 0) :=
        by
        refine squeeze_zero_norm' (a := fun q => ‖q.1 - h₀‖) ?_ ?_
        · filter_upwards [tendsto_snd.eventually (isOpen_ball.mem_nhds ht')] with q hq
          exact fn_sub_le _ _ (subset_closure (hψU _ hq))
        · have : Tendsto (fun h : Tan U => ‖h - h₀‖) (𝓝 h₀) (𝓝 0) :=
            tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id
          exact this.comp tendsto_fst
      have c2 :
        Tendsto (fun q : Tan U × ℂ => fn q.1 (ψ q.2)) (𝓝 h₀ ×ˢ 𝓝 t) (𝓝 (φ (t ^ 2))) :=
        by
        have := c1.add c0
        rw [zero_add, e1] at this
        exact this.congr fun q => by ring
      have hmem : φ (t ^ 2) ∈ φ '' ball 0 R := mem_image_of_mem _ htq
      have c3 :
        Tendsto (fun q : Tan U × ℂ => Φ (fn q.1 (ψ q.2)) - q.2 ^ 2) (𝓝 h₀ ×ˢ 𝓝 t) (𝓝 0) :=
        by
        have h1 :=
          ((hΦd.differentiableAt (hφo.mem_nhds hmem)).continuousAt.tendsto.comp c2).sub
            (((continuous_pow 2).tendsto t).comp (tendsto_snd (f := 𝓝 h₀)))
        rw [hΦl _ htq, sub_self] at h1; exact h1
      exact
        (c2.eventually_mem (hφo.mem_nhds hmem)).and
          (c3.norm.eventually_lt_const (by simpa using hε0))
  filter_upwards [key] with h hh
  have hb1 : ball (0 : ℂ) R₁ ⊆ closedBall 0 R₁ := ball_subset_closedBall
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) R₁ := mem_ball_self hR₁0
  have h0U : (0 : ℂ) ∈ U := by rw [← N.ψ0]; exact hψU 0 (hsubR (hb1 h00))
  set F : ℂ → ℂ := fun t => Φ (fn h (ψ t)) with hF
  have hfψ : ∀ t ∈ ball (0 : ℂ) R, DifferentiableAt ℂ (fun t => fn h (ψ t)) t := fun t ht =>
    ((fn_diff h).1.differentiableAt (hU.mem_nhds (hψU t ht))).comp t
      (N.ψd.differentiableAt (isOpen_ball.mem_nhds ht))
  have hFd : DifferentiableOn ℂ F (ball 0 R₁) := fun t ht =>
    ((hΦd.differentiableAt (hφo.mem_nhds (hh t (hb1 ht)).1)).comp t
        (hfψ t (hsubR (hb1 ht)))).differentiableWithinAt
  have hF1 : deriv F 0 = 0 :=
    by
    have d1 : HasDerivAt (fn h) 0 (ψ 0) := by rw [N.ψ0]; exact (fn_nrm hU h0U h).deriv
    have d2 :=
      d1.comp (0 : ℂ)
        (N.ψd.differentiableAt (isOpen_ball.mem_nhds (hsubR (hb1 h00)))).hasDerivAt
    have d3 :=
      ((hΦd.differentiableAt (hφo.mem_nhds (hh 0 (hb1 h00)).1)).hasDerivAt).comp (0 : ℂ) d2
    exact (by simpa using d3.deriv : deriv (Φ ∘ fn h ∘ ψ) 0 = 0)
  obtain ⟨τ, t1, t2, t3, t4, t5, t6⟩ :=
    disc a4 a2.le hFd hF1 (fun t ht => (hh t (hb1 ht)).2.le) (by rw [hε]; linarith)
  set a := F 0 with ha
  have hbb : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hτR : ∀ w ∈ closedBall (0 : ℂ) 1, τ w ∈ ball (0 : ℂ) R := fun w hw =>
    hsubR (hb1 (t6 w hw).1)
  have hfF : ∀ t ∈ ball (0 : ℂ) R₁, fn h (ψ t) = φ (F t) := fun t ht =>
    (hΦr _ (hh t (hb1 ht)).1).symm
  have hφU : Unif φ Q (φ 0) :=
    by
    have hs := ball_subset_ball (x := (0 : ℂ)) hR.le
    exact ⟨N.φd.mono hs, N.φi.mono hs, N.im, rfl⟩
  have hS : Unif (fun t => ψ (τ t)) ((fun t => ψ (τ t)) '' ball 0 1) 0 :=
    by
    refine
      ⟨N.ψd.comp t1 fun w hw => hτR w (hbb hw), fun w hw w' hw' e => ?_, rfl, by
        simp only [t4, N.ψ0]⟩
    exact t3 (hbb hw) (hbb hw') (N.ψi (hτR w (hbb hw)) (hτR w' (hbb hw')) e)
  set S := (fun t => ψ (τ t)) '' ball 0 1 with hSdef
  have hrel : ∀ w ∈ closedBall (0 : ℂ) 1, fn h (ψ (τ w)) = φ (moeb a (w ^ 2)) := fun w hw =>
    by rw [hfF _ (t6 w hw).1, (t6 w hw).2]
  have hfS : ∀ z ∈ S, fn h z ∈ Q := by
    rintro _ ⟨w, hw, rfl⟩
    simp only [hrel w (hbb hw), ← N.im]
    exact mem_image_of_mem _ (moeb_maps t5 (sq_mem_ball hw))
  have hCc : IsCompact ((fun t => ψ (τ t)) '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn (N.ψd.continuousOn.comp t2 hτR)
  have hcl : closure S ⊆ (fun t => ψ (τ t)) '' closedBall 0 1 :=
    closure_minimal (image_mono hbb) hCc.isClosed
  have hCρ : (fun t => ψ (τ t)) '' closedBall 0 1 ⊆ ψ '' ball 0 R₁ := by
    rintro _ ⟨w, hw, rfl⟩; exact mem_image_of_mem _ (t6 w hw).1
  have hRR : ψ '' ball 0 R₁ ⊆ Q := (image_mono (ball_subset_ball hR₁R.le)).trans N.sub
  have hSU : S ⊆ U := subset_closure.trans (hcl.trans (hCρ.trans (hRR.trans hQU')))
  have hcs : cs (fn h) U Q = S :=
    by
    have h0S : (0 : ℂ) ∈ S := mem_unif hS
    have h0m : (0 : ℂ) ∈ {z ∈ U | fn h z ∈ Q} := ⟨h0U, hfS 0 h0S⟩
    refine
      Subset.antisymm ?_
        ((isPreconnected_unif hS).subset_connectedComponentIn h0S fun z hz =>
          ⟨hSU hz, hfS z hz⟩)
    refine
      isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (isOpen_unif hS)
        ⟨0, mem_connectedComponentIn h0m, h0S⟩ ?_
    rintro z ⟨hz1, hz2⟩
    obtain ⟨w, hw, rfl⟩ := hcl hz1
    have h1 : fn h (ψ (τ w)) ∈ Q := (cs_subset _ _ _ hz2).2
    rw [hrel w hw, ← N.im] at h1
    obtain ⟨x, hx, hxe⟩ := h1
    have h2 : moeb a (w ^ 2) ∈ ball (0 : ℂ) R := by
      rw [← (t6 w hw).2]; exact hΦm (hh _ (hb1 (t6 w hw).1)).1
    have h3 := N.φi (ball_subset_ball hR.le hx) h2 hxe
    refine
      ⟨w, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hw) fun h4 => ?_),
        rfl⟩
    have h5 := moeb_circle t5 (z := w ^ 2) (by rw [norm_pow, h4, one_pow])
    rw [← h3] at h5
    exact (mem_ball_zero_iff.1 hx).ne h5
  rw [hcs]
  refine
    ⟨⟨⟨_, fun s => φ (moeb a s), hS, ?_, fun t ht => hrel t (hbb ht)⟩,
        hCc.of_isClosed_subset isClosed_closure hcl, hcl.trans (hCρ.trans hRR)⟩,
      hcl.trans (hCρ.trans (image_mono (ball_subset_ball a1.le)))⟩
  have := unif_moeb hφU t5
  rwa [show φ a = fn h 0 by rw [← hfF 0 h00, N.ψ0]] at this

/-! ## Deeper restrictions -/

/-- Holomorphic square root on the unit disk. -/
lemma exists_sqrt' {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (ball 0 1))
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, s z ^ 2 = q z :=
  by
  have ha : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨l, hl⟩ := ((hq.deriv isOpen_ball).div hq h0).isExactOn_ball
  have hd : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt (fun w => q w * Complex.exp (-l w)) 0 w :=
    by
    intro w hw
    have h1 :=
      (hq.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.mul (hl w hw).neg.cexp
    have hw0 := h0 w hw
    convert h1 using 1
    simp only [Pi.div_apply]
    field_simp; ring
  have hcon : ∀ z ∈ ball (0 : ℂ) 1, q z * Complex.exp (-l z) = q 0 * Complex.exp (-l 0) :=
    fun z hz =>
    by
    refine
      (convex_ball 0 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
        (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw => ?_) hz
        ha
    rw [fderivWithin_of_isOpen isOpen_ball hw, (hd w hw).hasFDerivAt.fderiv]
    ext; simp
  refine
    ⟨fun z => (q 0 * Complex.exp (-l 0)) ^ (1 / 2 : ℂ) * Complex.exp (l z / 2), ?_,
      fun z hz => ?_⟩
  · exact fun z hz =>
      ((((hl z hz).div_const 2).cexp.const_mul _).differentiableAt).differentiableWithinAt
  · have e1 : ((q 0 * Complex.exp (-l 0)) ^ (1 / 2 : ℂ)) ^ 2 = q 0 * Complex.exp (-l 0) :=
      by simp
    rw [mul_pow, e1, ← hcon z hz, ← Complex.exp_natCast_mul, mul_assoc, ← Complex.exp_add]
    have : -l z + ((2 : ℕ) : ℂ) * (l z / 2) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, mul_one]

/-- The pullback `g : V' ∩ g⁻¹(V') → V'` of a quadratic-like map `g : V' → V` is quadratic-like. -/
lemma QL.pull {g : ℂ → ℂ} {V' V : Set ℂ} (h : QL g V' V) (h0 : g 0 ∈ V') : QL g (V' ∩ g ⁻¹' V')
    V' := by
  obtain ⟨⟨ψ, φ, hψ, hφ, hψφ⟩, hc, hs⟩ := h
  obtain ⟨Φ, hΦd, hΦm, hΦl, hΦr⟩ := hφ.exists_inv
  have hV : V' ⊆ V := subset_closure.trans hs
  have hψm : ∀ t ∈ ball (0 : ℂ) 1, ψ t ∈ V' :=
    fun t ht => by rw [← hψ.image]; exact mem_image_of_mem _ ht
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨b, hb, hbe⟩ : ∃ b ∈ ball (0 : ℂ) 1, ψ b = g 0 := by rw [← hψ.image] at h0; exact h0
  have hb1 := mem_ball_zero_iff.1 hb
  have hψb := unif_moeb hψ hb1
  rw [hbe] at hψb
  -- the Riemann map of the pullback of `V'` in the disk of `V`
  set κ : ℂ → ℂ := fun x => Φ (ψ (moeb b x)) with hκ
  have hκV : ∀ x ∈ ball (0 : ℂ) 1, ψ (moeb b x) ∈ V := fun x hx => hV (hψm _ (moeb_maps hb1 hx))
  have hκd : DifferentiableOn ℂ κ (ball 0 1) := hΦd.comp hψb.diff hκV
  have hκm : ∀ x ∈ ball (0 : ℂ) 1, κ x ∈ ball (0 : ℂ) 1 := fun x hx => hΦm (hκV x hx)
  have hκφ : ∀ x ∈ ball (0 : ℂ) 1, φ (κ x) = ψ (moeb b x) := fun x hx => hΦr _ (hκV x hx)
  have hκi : InjOn κ (ball 0 1) := fun x hx x' hx' e =>
    hψb.inj hx hx' (by simp only [← hκφ x hx, ← hκφ x' hx', e])
  have hκ0 : κ 0 = 0 := by
    simp only [hκ, moeb_zero, hbe]; rw [← hφ.zero]; exact hΦl 0 h00
  have hk : ∀ x, κ x = x * dslope κ 0 x := fun x => by
    have := sub_smul_dslope κ 0 x
    rw [hκ0, sub_zero, sub_zero, smul_eq_mul] at this; exact this.symm
  obtain ⟨r, hrd, hr2⟩ := exists_sqrt' (q := dslope κ 0)
    ((Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hκd) fun x hx h1 => by
      by_cases hx0 : x = 0
      · subst hx0; rw [dslope_same] at h1
        exact Koebe.deriv_ne_zero_of_injOn isOpen_ball hκd hκi h00 h1
      · have := hk x
        rw [h1, mul_zero, ← hκ0] at this
        exact hx0 (hκi hx h00 this)
  set l : ℂ → ℂ := fun t => t * r (t ^ 2) with hl
  have hlsq : ∀ t ∈ ball (0 : ℂ) 1, l t ^ 2 = κ (t ^ 2) := fun t ht => by
    simp only [hl]; rw [mul_pow, hr2 _ (sq_mem_ball ht), ← hk]
  have hlm : ∀ t ∈ ball (0 : ℂ) 1, l t ∈ ball (0 : ℂ) 1 := fun t ht => by
    have h1 := mem_ball_zero_iff.1 (hκm _ (sq_mem_ball ht))
    rw [← hlsq t ht, norm_pow] at h1
    exact mem_ball_zero_iff.2 ((pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1)
  have hld : DifferentiableOn ℂ l (ball 0 1) :=
    differentiableOn_id.mul (hrd.comp (differentiable_pow 2).differentiableOn fun t ht =>
        sq_mem_ball ht)
  have hneg : ∀ t, l (-t) = -l t := fun t => by simp only [hl, neg_sq]; ring
  have hli : InjOn l (ball 0 1) := by
    intro t ht t' ht' e
    have h1 : t ^ 2 = t' ^ 2 := hκi (sq_mem_ball ht) (sq_mem_ball ht') (by rw [← hlsq t ht,
        ← hlsq t' ht', e])
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
    · exact h2
    · rw [h2, hneg] at e
      have h3 : l t' = 0 := self_eq_neg.1 e.symm
      have h4 : κ (t' ^ 2) = κ 0 := by rw [← hlsq t' ht', h3, hκ0]; ring
      have h5 := hκi (sq_mem_ball ht') h00 h4
      rw [h2, pow_eq_zero_iff two_ne_zero |>.1 h5, neg_zero]
  have hg : ∀ t ∈ ball (0 : ℂ) 1, g (ψ (l t)) = ψ (moeb b (t ^ 2)) := fun t ht => by
    rw [hψφ _ (hlm t ht), hlsq t ht, hκφ _ (sq_mem_ball ht)]
  have him : (fun t => ψ (l t)) '' ball 0 1 = V' ∩ g ⁻¹' V' := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨hψm _ (hlm t ht), ?_⟩
      rw [mem_preimage, hg t ht]; exact hψm _ (moeb_maps hb1 (sq_mem_ball ht))
    · rintro z ⟨hz1, hz2⟩
      rw [← hψ.image] at hz1
      obtain ⟨u, hu, rfl⟩ := hz1
      rw [mem_preimage, hψφ u hu, ← hψb.image] at hz2
      obtain ⟨x, hx, hxe⟩ := hz2
      have h1 : κ x = u ^ 2 := hφ.inj (hκm x hx) (sq_mem_ball hu) (by rw [hκφ x hx]; exact hxe)
      obtain ⟨t, rfl⟩ : ∃ t : ℂ, t ^ 2 = x := ⟨x ^ (1 / 2 : ℂ),
          by rw [← Complex.cpow_nat_mul]; simp⟩
      have ht : t ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_pow] at hx
        exact mem_ball_zero_iff.2 ((pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hx)
      rw [← hlsq t ht] at h1
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
      · exact ⟨t, ht, by simp only [h2]⟩
      · exact ⟨-t, by simpa using ht, by simp only [hneg, h2, neg_neg]⟩
  -- the source is relatively compact
  obtain ⟨θ, hθ1, hθ⟩ : ∃ θ < 1, ∀ z ∈ closure V', ‖Φ z‖ ≤ θ := by
    obtain ⟨z, hz, hmax⟩ := hc.exists_isMaxOn ⟨g 0, subset_closure h0⟩ ((hΦd.continuousOn.mono
        hs).norm)
    exact ⟨‖Φ z‖, mem_ball_zero_iff.1 (hΦm (hs hz)), fun w hw => isMaxOn_iff.1 hmax w hw⟩
  have hsq : Real.sqrt θ < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hθ1
  have hCc : IsCompact (ψ '' closedBall 0 (Real.sqrt θ)) := (isCompact_closedBall _
      _).image_of_continuousOn
    (hψ.diff.continuousOn.mono (closedBall_subset_ball hsq))
  have hCV : ψ '' closedBall 0 (Real.sqrt θ) ⊆ V' := by
    rw [← hψ.image]; exact image_mono (closedBall_subset_ball hsq)
  have hcl : closure (V' ∩ g ⁻¹' V') ⊆ ψ '' closedBall 0 (Real.sqrt θ) := by
    refine closure_minimal ?_ hCc.isClosed
    rintro z ⟨hz1, hz2⟩
    rw [← hψ.image] at hz1
    obtain ⟨u, hu, rfl⟩ := hz1
    have h8 := hθ _ (subset_closure (mem_preimage.1 hz2))
    rw [hψφ u hu, hΦl _ (sq_mem_ball hu), norm_pow] at h8
    exact mem_image_of_mem _ (mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le h8))
  refine ⟨⟨fun t => ψ (l t), _, ⟨hψ.diff.comp hld hlm, hψ.inj.comp hli hlm, him, ?_⟩, hψb, hg⟩,
    hCc.of_isClosed_subset isClosed_closure hcl, hcl.trans hCV⟩
  simp [hl, hψ.zero]

end
section
open Set Filter Topology Metric Asymptotics Polynomial

/-! ## The accepted inputs -/

/--
A Jordan disk with analytic boundary: the image of the unit disk under a univalent map of a larger
disk.
-/
def ADisk (U : Set ℂ) : Prop :=
  ∃ (χ : ℂ → ℂ) (R : ℝ),
    1 < R ∧ DifferentiableOn ℂ χ (ball 0 R) ∧ InjOn χ (ball 0 R) ∧ χ '' ball 0 1 = U

/-- A Banach slice `B(U)` with base point `h₀`, as in [Lyu99, Section 4.1] and [Jas26a, Section
8.2]: `U` is an analytic
Jordan disk, `fn h₀` is quadratic-like on `U`, `Q ⋐ U` is the target of a restriction, given by
its component `cs` about
`0`, and `fn h₀` has class `y`. -/
structure Slice (y : ℂ) (U Q : Set ℂ) (h₀ : Tan U) : Prop where
  diskU : ADisk U
  diskQ : ADisk Q
  subQ : closure Q ⊆ U
  src : ∃ V, QL (fn h₀) U V
  ql : QL (fn h₀) (cs (fn h₀) U Q) Q
  cls : Cls y (fn h₀) (cs (fn h₀) U Q)

/-- **[Lyu99, Lemma 4.17 and its proof]**, as [Jas26a, Section 8.2] quotes it. ACCEPTED (Lyubich
1999). In a Banach slice
`B(U)` of a quadratic-like `g` of class `y`, for `U` close enough to the filled Julia set (`U ⊆
N₀`), the maps of class `y`
near `g` lie on leaves of the class: graphs, over one ball of a closed hyperplane `ker D`, of
analytic functions with values
along a transverse vector `v` and with slopes bounded by one constant; two leaves are equal or
disjoint. See `Leaves`.

The statement speaks only of leaves of the class `y`, not of all maps with connected filled Julia
set, which is weaker. It does
NOT say that there is one leaf of class `y` near `g`, or that `v` is transverse to the class in
any sense except that the
leaves are graphs. The neighborhood `W₀` is one where the restriction over `Q` exists, so that the
class of a map is defined.
Written from the quotation in [Jas26a]; compared later with [Lyu99, Lemma 4.17]: it agrees. -/
def LyuLeaves : Prop :=
  ∀ (y : M) (g : ℂ → ℂ) (V' V : Set ℂ), QL g V' V → Nrm g → Cls y g V' → ∃ N₀ : Set ℂ,
      IsOpen N₀ ∧ Kf g V' ⊆ N₀ ∧
    ∀ (U Q : Set ℂ) (h₀ : Tan U), U ⊆ N₀ ∩ V' → EqOn (fn h₀) g U → Slice y U Q h₀ →
      ∀ W₀ ∈ 𝓝 h₀, (∀ h ∈ W₀, QL (fn h) (cs (fn h) U Q) Q) →
        ∃ (D : Tan U →L[ℂ] ℂ) (v : Tan U) (ρ ε C : ℝ) (ℱ : Set (LinearMap.ker (D : Tan U →ₗ[ℂ] ℂ)
            → ℂ)),
          Leaves (fun h => Cls y (fn h) (cs (fn h) U Q)) W₀ h₀ D v ρ ε C ℱ

/--
**[Lyu99, Theorem 4.11]**: hybrid classes are complex submanifolds of codimension one. ACCEPTED
(Lyubich 1999). Only this
consequence is assumed: near `g`, the class contains no nonempty open subset of the slice.
[Jas26a, Section 8.2] uses
it silently, in "the line is transverse to the class, so the straightening is not constant on it".
The leaves of
`LyuLeaves` and the dichotomy `DH4` do not give it: both would hold if all maps near `g` had class
`y`.
-/
def LyuCodim : Prop :=
  ∀ (y : M) (g : ℂ → ℂ) (V' V : Set ℂ),
    QL g V' V →
      Nrm g →
        Cls y g V' →
          ∃ N₀ : Set ℂ,
            IsOpen N₀ ∧
              Kf g V' ⊆ N₀ ∧
                ∀ (U Q : Set ℂ) (h₀ : Tan U),
                  U ⊆ N₀ ∩ V' →
                    EqOn (fn h₀) g U →
                      Slice y U Q h₀ →
                        ∃ W₁ ∈ 𝓝 h₀,
                          ∀ O ⊆ W₁,
                            IsOpen O →
                              O.Nonempty →
                                (∀ h ∈ O, QL (fn h) (cs (fn h) U Q) Q) →
                                  ∃ h ∈ O, ¬Cls y (fn h) (cs (fn h) U Q)

/-- **[DH85, Theorem 4]**, as [Jas26a, Section 8.2] quotes it. ACCEPTED (Douady-Hubbard 1985). In
an analytic family of
quadratic-like maps over a disk of parameters, the parameters of class `y ∈ M` are isolated,
unless the straightening is
constant; stated only at the center of the disk. The family is `F l : cs (F l) U Q → Q`, with a
fixed target; that the
closed sources stay in one compact subset `T` of `Q` makes it an analytic family in the sense of
[DH85, Chapter II, §1]
(properness over the parameter disk; the total space of the sources is a disk bundle over a disk).
-/
def DH4 : Prop :=
  ∀ (y : M) (U Q T : Set ℂ) (r : ℝ) (F : ℂ → ℂ → ℂ), 0 < r → ADisk U → ADisk Q → closure Q ⊆ U →
      IsCompact T → T ⊆ Q →
    DifferentiableOn ℂ (fun p : ℂ × ℂ => F p.1 p.2) (ball 0 r ×ˢ U) →
    (∀ l ∈ ball (0 : ℂ) r, QL (F l) (cs (F l) U Q) Q ∧ closure (cs (F l) U Q) ⊆ T) →
    (∀ l ∈ ball (0 : ℂ) r, Cls y (F l) (cs (F l) U Q)) ∨ ∀ᶠ l in 𝓝[≠] (0 : ℂ), ¬ Cls y (F l)
        (cs (F l) U Q)

/--
**Walsh's theorem** (1926; a case of Mergelyan's theorem): polynomials are uniformly dense in the
functions holomorphic in
a Jordan disk and continuous on its closure; here only for analytic boundary. PROVED (`HC.walsh`;
textbook).
-/
def Walsh : Prop :=
  ∀ U : Set ℂ,
    ADisk U →
      ∀ F : ℂ → ℂ,
        DiffContOnCl ℂ F U → ∀ ε > 0, ∃ P : ℂ[X], ∀ z ∈ closure U, ‖F z - P.eval z‖ ≤ ε

/-! ## Deep restrictions -/

lemma Kf_pull {g : ℂ → ℂ} {V' A : Set ℂ} (h : Kf g V' ⊆ A) : Kf g V' ⊆ A ∩ g ⁻¹' A :=
  fun _ hz => ⟨h hz, h (Kf_maps hz)⟩

/-- "Pull it back repeatedly. The resulting disks shrink to `K(g)`." -/
lemma QL.deep {g : ℂ → ℂ} {V' V N : Set ℂ} (h : QL g V' V) (h0 : 0 ∈ Kf g V')
    (hN : IsOpen N) (hK : Kf g V' ⊆ N) :
    ∃ A V₁, QL g A V₁ ∧ closure A ⊆ N ∩ V' ∧ Kf g V' ⊆ A :=
  by
  let L : ℕ → Set ℂ := fun n => Nat.rec V' (fun _ S => S ∩ g ⁻¹' S) n
  have hLs : ∀ n, L (n + 1) = L n ∩ g ⁻¹' L n := fun n => rfl
  have hKL : ∀ n, Kf g V' ⊆ L n := fun n => by
    induction n with
    | zero => exact Kf_subset
    | succ n ih => rw [hLs]; exact Kf_pull ih
  have hq : ∀ n, QL g (L (n + 1)) (L n) := fun n => by
    induction n with
    | zero => exact h.pull (hKL 0 (Kf_maps h0))
    | succ n ih => exact ih.pull (hKL (n + 1) (Kf_maps h0))
  have hanti : Antitone fun n => closure (L (n + 1)) :=
    antitone_nat_of_succ_le fun n => closure_mono (hq (n + 1)).subset
  have hit : ∀ k n z, z ∈ L (n + k) → g^[k] z ∈ L n := fun k => by
    induction k with
    | zero => exact fun n z hz => hz
    | succ k ih =>
      intro n z hz
      rw [Function.iterate_succ_apply]
      exact ih n (g z) hz.2
  obtain ⟨n, hn⟩ :=
    exists_subset_nhds_of_isCompact (V := fun n => closure (L (n + 1))) hanti.directed_ge
      (fun n => (hq n).2.1) (U := N ∩ V')
      (mem_nhdsSet_iff_forall.2 fun z hz =>
        by
        have hz' : z ∈ Kf g V' := fun k =>
          by
          have h1 := (hq k).2.2 (mem_iInter.1 hz k)
          exact hit k 0 z (by rwa [zero_add])
        exact (hN.inter h.isOpen).mem_nhds ⟨hK hz', Kf_subset hz'⟩)
  exact ⟨_, _, hq n, hn, hKL (n + 1)⟩

lemma unif_scale {ψ : ℂ → ℂ} {V K : Set ℂ} {a : ℂ} (h : Unif ψ V a) (hK : IsCompact K)
    (hKV : K ⊆ V) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ r, ρ < r → K ⊆ ψ '' ball 0 r :=
  by
  obtain ⟨χ, hχ, hm, hl, hr⟩ := h.exists_inv
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 2, by norm_num, by norm_num, fun r _ => empty_subset _⟩
  · obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne ((hχ.continuousOn.mono hKV).norm)
    have h1 : ‖χ z‖ < 1 := mem_ball_zero_iff.1 (hm (hKV hz))
    refine
      ⟨(1 + ‖χ z‖) / 2, by positivity, by linarith, fun r hr' w hw =>
        ⟨χ w, ?_, hr w (hKV hw)⟩⟩
    have := isMaxOn_iff.1 hmax w hw
    rw [mem_ball_zero_iff]; linarith

lemma mul_image {ψ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (fun t : ℂ => ψ (r * t)) '' ball 0 R = ψ '' ball 0 (r * R) :=
  by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩
    refine mem_image_of_mem _ ?_
    rw [mem_ball_zero_iff] at *
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]; gcongr
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t / r, ?_, by simp only [mul_div_cancel₀ _ hr']⟩
    rw [mem_ball_zero_iff] at *
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_iff₀ hr]; linarith

/-- rescaling a univalent map of the unit disk -/
lemma unif_res {ψ : ℂ → ℂ} {V : Set ℂ} {a : ℂ} (h : Unif ψ V a) {r R : ℝ} (hr : 0 < r)
    (hR : r * R ≤ 1) :
    DifferentiableOn ℂ (fun t : ℂ => ψ (r * t)) (ball 0 R) ∧
      InjOn (fun t : ℂ => ψ (r * t)) (ball 0 R) :=
  by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hm : MapsTo (fun t : ℂ => (r : ℂ) * t) (ball 0 R) (ball 0 1) := fun t ht =>
    by
    rw [mem_ball_zero_iff] at *
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_lt_mul_of_pos_left ht hr).trans_le hR
  exact
    ⟨h.diff.comp (by fun_prop) hm, h.inj.comp (fun _ _ _ _ e => mul_left_cancel₀ hr' e) hm⟩

lemma unif_adisk {ψ : ℂ → ℂ} {V : Set ℂ} {a : ℂ} (h : Unif ψ V a) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) : ADisk (ψ '' ball 0 r) :=
  by
  obtain ⟨h1, h2⟩ := unif_res h (r := r) (R := 1 / r) hr (by field_simp; exact le_rfl)
  exact ⟨_, 1 / r, (one_lt_div hr).2 hr1, h1, h2, by rw [mul_image hr, mul_one]⟩

/-- restriction of a quadratic-like map to a slightly smaller target with analytic boundary
-/
lemma collar_of {g ψ φ : ℂ → ℂ} {V' V : Set ℂ} (hψ : Unif ψ V' 0) (hφ : Unif φ V (g 0))
    (he : ∀ t ∈ ball (0 : ℂ) 1, g (ψ t) = φ (t ^ 2)) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hV : V' ⊆ φ '' ball 0 (r ^ 2)) :
    Collar g (fun t => ψ (r * t)) (fun t => φ ((r ^ 2 : ℝ) * t)) (1 / r)
      (φ '' ball 0 (r ^ 2)) :=
  by
  have hr2 : 0 < r ^ 2 := by positivity
  have e1 : r * (1 / r) = 1 := by field_simp
  obtain ⟨h1, h2⟩ := unif_res hψ (r := r) (R := 1 / r) hr e1.le
  obtain ⟨h3, h4⟩ :=
    unif_res hφ (r := r ^ 2) (R := 1 / r) hr2
      (by
        have : r ^ 2 * (1 / r) = r := by field_simp
        rw [this]; exact hr1.le)
  refine
    ⟨(one_lt_div hr).2 hr1, h1, h2, h3, h4, by simp [hψ.zero], fun t ht _ => ?_, by
      rw [mul_image hr2, mul_one], ?_⟩
  · have : (r : ℂ) * t ∈ ball (0 : ℂ) 1 :=
      by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      rw [lt_div_iff₀ hr] at ht; linarith
    simp only [he _ this, mul_pow]; push_cast; rfl
  · rw [mul_image hr, e1, hψ.image]; exact hV

lemma Collar.ql {g ψ φ : ℂ → ℂ} {R : ℝ} {U V : Set ℂ} (N : Collar g ψ φ R V)
    (h0 : φ 0 = g 0) (hU : ψ '' ball 0 1 = U) (hc : IsCompact (closure U))
    (hs : closure U ⊆ V) : QL g U V :=
  by
  have hsub := ball_subset_ball (x := (0 : ℂ)) N.hR.le
  refine
    ⟨⟨ψ, φ, ⟨N.ψd.mono hsub, N.ψi.mono hsub, hU, N.ψ0⟩,
        ⟨N.φd.mono hsub, N.φi.mono hsub, N.im, h0⟩, fun t ht => ?_⟩,
      hc, hs⟩
  exact N.eq t (mem_ball_zero_iff.1 (hsub ht)) (mem_ball_zero_iff.1 (hsub (sq_mem_ball ht)))

/-- A line in the slice is an analytic family. -/
lemma fn_line {U : Set ℂ} (h₀ u : Tan U) (l : ℂ) {z : ℂ} (hz : z ∈ closure U) :
    fn (h₀ + l • u) z = fn h₀ z + l * (fn u z - z ^ 2) := by
  rw [fn_of _ hz, fn_of _ hz, fn_of _ hz]
  have : (h₀ + l • u).val ⟨z, hz⟩ = h₀.val ⟨z, hz⟩ + l * u.val ⟨z, hz⟩ := rfl
  rw [this]; ring

lemma fn_line_diff {U : Set ℂ} (h₀ u : Tan U) (r : ℝ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => fn (h₀ + p.1 • u) p.2) (ball 0 r ×ˢ U) := by
  have hm : MapsTo (Prod.snd : ℂ × ℂ → ℂ) (ball 0 r ×ˢ U) U := fun p hp => hp.2
  have h1 : DifferentiableOn ℂ (fun p : ℂ × ℂ => fn h₀ p.2) (ball 0 r ×ˢ U) :=
    (fn_diff h₀).1.comp differentiable_snd.differentiableOn hm
  have h2 : DifferentiableOn ℂ (fun p : ℂ × ℂ => fn u p.2) (ball 0 r ×ˢ U) :=
    (fn_diff u).1.comp differentiable_snd.differentiableOn hm
  have h3 : DifferentiableOn ℂ (fun p : ℂ × ℂ => p.2 ^ 2) (ball 0 r ×ˢ U) := by fun_prop
  exact (h1.add (differentiable_fst.differentiableOn.mul (h2.sub h3))).congr fun p hp =>
    fn_line h₀ u p.1 (subset_closure hp.2)

/-- The restriction over `Q` of a map of class `y` has class `y`. -/
lemma Cls.cs {y : ℂ} {g f : ℂ → ℂ} {V' U Q : Set ℂ} (h : Cls y g V') (hUV : U ⊆ V')
    (hQU : Q ⊆ U) (hQ : IsOpen Q) (hKQ : Kf g V' ⊆ Q) (he : EqOn f g U) :
    Cls y f (cs f U Q) :=
  by
  refine h.transfer (N := Q) ?_ hQ hKQ fun z hz => (he (hQU hz)).symm
  have hsub : HC.cs f U Q ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
  have e : EqOn f g (HC.cs f U Q) := fun z hz => he (hsub hz)
  refine Subset.antisymm (fun z hz n => ?_) (fun z hz => ?_)
  · have h9 := hz n
    rw [← Kf_iterate_congr e hz n] at h9
    exact hUV (hsub h9)
  · have hKcs : Kf g V' ⊆ HC.cs f U Q :=
      by
      refine
        h.2.1.isPreconnected.subset_connectedComponentIn h.1 fun w hw => ⟨hQU (hKQ hw), ?_⟩
      rw [he (hQU (hKQ hw))]; exact hKQ (Kf_maps hw)
    rw [Kf_congr e]
    exact fun n =>
      hKcs
        (by
          have : ∀ m, g^[m] z ∈ Kf g V' := fun m => by
            induction m with
            | zero => exact hz
            | succ m ih => rw [Function.iterate_succ_apply']; exact Kf_maps ih
          exact this n)

/-- A slice about `g`, arbitrarily close to its filled Julia set, whose restriction over `Q`
extends over a collar. -/
lemma exists_slice {y : ℂ} {g : ℂ → ℂ} {V' V N : Set ℂ} (hq : QL g V' V) (hn : Nrm g)
    (hc : Cls y g V') (hN : IsOpen N)
    (hK : Kf g V' ⊆ N) : ∃ (U Q : Set ℂ) (h₀ : Tan U) (ψ φ : ℂ → ℂ) (R : ℝ),
        Slice y U Q h₀ ∧ Collar g ψ φ R Q ∧
      closure U ⊆ N ∩ V' ∧ Kf g V' ⊆ Q ∧ ∀ z ∈ closure U, fn h₀ z = g z := by
  obtain ⟨A, V₁, hA, hAN, hKA⟩ := hq.deep hc.1 hN hK
  have hB := hA.pull (hKA (Kf_maps hc.1))
  have hKB := Kf_pull hKA
  set B := A ∩ g ⁻¹' A
  have hC := hB.pull (hKB (Kf_maps hc.1))
  have hKC := Kf_pull hKB
  set C := B ∩ g ⁻¹' B
  have hD := hC.pull (hKC (Kf_maps hc.1))
  have hKD := Kf_pull hKC
  set D := C ∩ g ⁻¹' C
  obtain ⟨⟨ψ₀, φ₀, a1, a2, a3⟩, -⟩ := id hB
  obtain ⟨⟨ψ₁, φ₁, b1, b2, b3⟩, -⟩ := id hD
  have pick : ∀ {ρ₁ ρ₂ : ℝ}, 0 < ρ₁ → ρ₁ < 1 → 0 < ρ₂ → ρ₂ < 1 → ∃ r, 0 < r ∧ r < 1 ∧ ρ₁ <
      r ∧ ρ₂ < r ^ 2 := by
    intro ρ₁ ρ₂ h1 h2 h3 h4
    refine ⟨(1 + max ρ₁ ρ₂) / 2, by positivity, by linarith [max_lt h2 h4],
        by linarith [le_max_left ρ₁ ρ₂, max_lt h2 h4], ?_⟩
    have h5 := le_max_right ρ₁ ρ₂
    have h6 := max_lt h2 h4
    nlinarith [sq_nonneg (1 - max ρ₁ ρ₂), mul_pos (sub_pos.2 h6) (sub_pos.2 h6)]
  -- the disk of the slice
  obtain ⟨ρ₁, p1, p2, p3⟩ := unif_scale a1 hC.2.1 hC.2.2
  obtain ⟨ρ₂, p4, p5, p6⟩ := unif_scale a2 hB.2.1 hB.2.2
  obtain ⟨r, r0, r1, r2, r3⟩ := pick p1 p2 p4 p5
  have hUB : ψ₀ '' ball 0 r ⊆ B := by rw [← a1.image]; exact image_mono (ball_subset_ball r1.le)
  have hCU : closure C ⊆ ψ₀ '' ball 0 r := p3 r r2
  have cl0 := collar_of a1 a2 a3 r0 r1 (subset_closure.trans (p6 _ r3))
  have hUc : IsCompact (closure (ψ₀ '' ball 0 r)) := hB.2.1.of_isClosed_subset
      isClosed_closure (closure_mono hUB)
  have hUq : QL g (ψ₀ '' ball 0 r) (φ₀ '' ball 0 (r ^ 2)) :=
    cl0.ql (by simp [a2.zero]) (by rw [mul_image r0, mul_one]) hUc ((closure_mono
        hUB).trans (p6 _ r3))
  have hUA : closure (ψ₀ '' ball 0 r) ⊆ A := (closure_mono hUB).trans hB.2.2
  have hUD : ADisk (ψ₀ '' ball 0 r) := unif_adisk a1 r0 r1
  set U := ψ₀ '' ball 0 r
  -- the target of the restriction
  obtain ⟨ρ₃, q1, q2, q3⟩ := unif_scale b2 hD.2.1 hD.2.2
  obtain ⟨s, s0, s1, -, s3⟩ := pick q1 q2 q1 q2
  have hDQ : closure D ⊆ φ₁ '' ball 0 (s ^ 2) := q3 _ s3
  have cl1 := collar_of b1 b2 b3 s0 s1 (subset_closure.trans hDQ)
  have hQC : φ₁ '' ball 0 (s ^ 2) ⊆ C := by
    rw [← b2.image]; exact image_mono (ball_subset_ball (pow_le_one₀ s0.le s1.le))
  have hQD : ADisk (φ₁ '' ball 0 (s ^ 2)) := unif_adisk b2 (by positivity)
      (pow_lt_one₀ s0.le s1 two_ne_zero)
  set Q := φ₁ '' ball 0 (s ^ 2)
  have hQU : closure Q ⊆ U := (closure_mono hQC).trans hCU
  have hKQ : Kf g V' ⊆ Q := hKD.trans (subset_closure.trans hDQ)
  have hUV : closure U ⊆ N ∩ V' := hUA.trans (subset_closure.trans hAN)
  have hUo : IsOpen U := hUq.isOpen
  have hQo : IsOpen Q := by
    obtain ⟨χ, R, c1, c2, c3, c4⟩ := hQD
    have hs := ball_subset_ball (x := (0 : ℂ)) c1.le
    rw [← c4]; exact (inv_R (c2.mono hs) (c3.mono hs)).1
  -- the base point
  obtain ⟨h₀, hh₀⟩ := exists_tan (U := U) (F := fun z => g z - z ^ 2)
      (hUc.isBounded.subset subset_closure)
    (by
      refine DifferentiableOn.diffContOnCl fun z hz => ?_
      exact ((hq.diff.differentiableAt (hq.isOpen.mem_nhds (hUV hz).2)).sub
        (differentiable_pow 2).differentiableAt).differentiableWithinAt)
    (hn.congr_left fun z => by ring)
  have he : ∀ z ∈ closure U, fn h₀ z = g z := fun z hz => by rw [fn_of h₀ hz, hh₀ ⟨z, hz⟩]; ring
  have heU : EqOn (fn h₀) g U := fun z hz => he z (subset_closure hz)
  have hcont := (cl1.continued hUo hQU heU one_lt_two).self_of_nhds
  exact ⟨U, Q, h₀, _, _, _, ⟨hUD, hQD, hQU, ⟨_, hUq.congr heU.symm⟩, hcont.1,
    hc.cs (fun z hz => (hUV (subset_closure hz)).2) (subset_closure.trans hQU)
        hQo hKQ heU⟩, cl1, hUV, hKQ, he⟩

/-- **[Jas26a, Section 8.2]**: the equation of a hybrid class in a Banach slice, `Lyu417`, from
accepted results only. -/
theorem lyu417 (A1 : LyuLeaves) (A2 : LyuCodim) (A3 : DH4) (A4 : Walsh) : Lyu417 := by
  intro y g V' V hq hn hc N hN hKN
  obtain ⟨N₁, n1, n2, n3⟩ := A1 y g V' V hq hn hc
  obtain ⟨N₂, m1, m2, m3⟩ := A2 y g V' V hq hn hc
  obtain ⟨U, Q, h₀, ψ, φ, R, hS, hcol, hU, hKQ, he⟩ := exists_slice hq hn hc ((hN.inter n1).inter
      m1)
    (subset_inter (subset_inter hKN n2) m2)
  have heU : EqOn (fn h₀) g U := fun z hz => he z (subset_closure hz)
  obtain ⟨V₀, hUq⟩ := hS.src
  have hUo := hUq.isOpen
  have hUs : U ⊆ closure U := subset_closure
  -- a compact set containing the continued sources
  obtain ⟨ρ, hρ1, hρR⟩ := exists_between hcol.hR
  set T := ψ '' closedBall 0 ρ with hT
  have hTc : IsCompact T := (isCompact_closedBall _ _).image_of_continuousOn
    (hcol.ψd.continuousOn.mono (closedBall_subset_ball hρR))
  have hTQ : T ⊆ Q := (image_mono (closedBall_subset_ball hρR)).trans hcol.sub
  have hsρ := ball_subset_ball (x := (0 : ℂ)) hρR.le
  have hTi : ψ '' ball 0 ρ ⊆ interior T :=
    interior_maximal (image_mono ball_subset_closedBall) (inv_R (hcol.ψd.mono hsρ)
        (hcol.ψi.mono hsρ)).1
  have hcont := hcol.continued hUo hS.subQ heU hρ1
  obtain ⟨W₁, w1, w2⟩ := m3 U Q h₀ (fun z hz => ⟨(hU (hUs hz)).1.2, (hU (hUs hz)).2⟩) heU hS
  set W₀ : Set (Tan U) := {h | QL (fn h) (cs (fn h) U Q) Q ∧ closure (cs (fn h) U Q)
      ⊆ ψ '' ball 0 ρ} ∩ W₁ with hW₀
  have hW₀n : W₀ ∈ 𝓝 h₀ := inter_mem hcont w1
  obtain ⟨D, v, ρ', ε, C, ℱ, L⟩ := n3 U Q h₀ (fun z hz => ⟨(hU (hUs hz)).1.1.2, (hU (hUs hz)).2⟩)
      heU hS W₀ hW₀n
    fun h hh => hh.1.1
  obtain ⟨Ψ, hΨ⟩ := L.equation hW₀n hS.cls
    (fun u r hr hl => A3 y U Q T r (fun l => fn (h₀ + l • u)) hr hS.diskU hS.diskQ hS.subQ hTc hTQ
        (fn_line_diff h₀ u r)
      fun l hlr => ⟨(hl l hlr).1.1, (hl l hlr).1.2.trans (hTi.trans interior_subset)⟩)
    (fun O hO hOo hOn => w2 O (hO.trans inter_subset_right) hOo hOn fun h hh => (hO hh).1.1)
  have hQo : IsOpen Q := by
    have hs := ball_subset_ball (x := (0 : ℂ)) hcol.hR.le
    rw [← hcol.im]; exact (inv_R (hcol.φd.mono hs) (hcol.φi.mono hs)).1
  have hall := hΨ.and hcont
  refine ⟨U, Q, T, interior {h | (AnalyticAt ℂ Ψ h ∧ fderiv ℂ Ψ h ≠ 0 ∧ (Ψ h = 0 ↔ Cls y (fn h)
      (cs (fn h) U Q))) ∧
      QL (fn h) (cs (fn h) U Q) Q ∧ closure (cs (fn h) U Q) ⊆ ψ '' ball 0 ρ}, Ψ, h₀, ?_,
          mem_interior_iff_mem_nhds.2 hall,
    fun z hz => ⟨(hU hz).1.1.1, (hU hz).2⟩, hKQ, he⟩
  exact
    { openU := hUo
      bdd := hUq.2.1.isBounded.subset subset_closure
      conn := hUq.isPreconnected
      openQ := hQo
      subQ := hS.subQ
      compT := hTc
      subT := hTQ
      openW := isOpen_interior
      an := fun h hh => (interior_subset hh).1.1
      subm := fun h hh => (interior_subset hh).1.2.1
      ql := fun h hh => (interior_subset hh).2.1
      trap := fun h hh => (interior_subset hh).2.2.trans hTi
      zero := fun h hh => (interior_subset hh).1.2.2
      poly := A4 U hS.diskU }

end
section
variable {T : TuningData} {b D θ L : ℝ}

/--
The inputs of [Jas26a, Section 8] from the literature. All fields are ACCEPTED; the citations are
in the docstrings of the
statements. -/
structure Lit8 (T : TuningData) : Prop where
  leaves : LyuLeaves
  codim : LyuCodim
  dh4 : DH4
  walsh : Walsh
  lyu413 : Lyu413
  mcm511 : McM511
  renorm : RenormCopy T
  trans : Transverse T
  /--
  the only center of period two is `-1`, the center of a satellite copy ([Jas26a, Section 5.1])
  -/
  period : ∀ i, ¬T.satellite i → 3 ≤ T.period i

/-- `Lyu417` is proved. -/
lemma Lit8.inner (A8 : Lit8 T) : Lit8' T :=
  ⟨lyu417 A8.leaves A8.codim A8.dh4 A8.walsh, A8.lyu413, A8.mcm511, A8.renorm, A8.trans, A8.period⟩

/-- **[Jas26a, Section 8]**: the finitely many charts exist. -/
theorem chartsAt (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1) (hL : 2 * (D ^ 2 / b ^ 2) < L)
    (A8 : Lit8 T) (N8 : New8 T b D θ) : ChartsAt T (Omega T L) :=
  chartsAt' hb hD hθ hL A8.inner N8

end
section
open Set Filter Topology Metric Asymptotics

/-! ## The slices exist -/

end

end HC
end MLC
