/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CuspLift

/-! # The half-plane models at the center, for [Jas26b, Section 6] -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate UpperHalfPlane

namespace MLC.FinOrb

/-- `p` precomposed with a horizontal translation is again a cusp covering -/
lemma Cusp.shift {Y : Set ℂ} {w : ℂ} {p : ℍ → ℂ} (h : Cusp Y w p) (x : ℝ) :
    Cusp Y w fun z => p (x +ᵥ z) :=
  by
  have hc : ∀ z : ℍ, ((x +ᵥ z : ℍ) : ℂ) = z + x := fun z => by
    rw [UpperHalfPlane.coe_vadd, add_comm]
  have hT : Hol (up fun z : ℍ => x +ᵥ z) :=
    hol_of (g := fun z => z + x) (fun _ => by fun_prop) hc
  obtain ⟨φ, h1, h2, h3, h4⟩ := h.chart
  have hx : ‖ee x‖ = 1 := by rw [norm_ee]; simp
  have hm : ∀ t : ℂ, ee x * t ∈ ball (0 : ℂ) 1 ↔ t ∈ ball (0 : ℂ) 1 := fun t => by simp [hx]
  refine
    ⟨⟨h.hol.comp hT, ?_, fun z => h.maps _, fun y hy => ?_⟩, fun t => φ (ee x * t), ?_, by
      simp [h2], ?_, fun z => ?_⟩
  · have hc' : ∀ (x : ℝ) (z : ℍ), ((x +ᵥ z : ℍ) : ℂ) = z + x := fun x z => by
      rw [UpperHalfPlane.coe_vadd, add_comm]
    have hT' : ∀ x : ℝ, Continuous fun z : ℍ => x +ᵥ z := fun x =>
      (hol_of (g := fun z => z + x) (fun _ => by fun_prop) (hc' x) :
          Hol (up fun z : ℍ => x +ᵥ z)).upc
    exact
      h.cov.comp_homeomorph
        ⟨⟨fun z => x +ᵥ z, fun z => -x +ᵥ z, fun z => neg_vadd_vadd x z, fun z =>
            vadd_neg_vadd x z⟩,
          hT' x, hT' (-x)⟩
  · obtain ⟨z, hz⟩ := h.surj y hy
    exact ⟨-x +ᵥ z, by simpa using hz⟩
  · exact h1.comp (by fun_prop) fun t ht => (hm t).2 ht
  · have e1 : HasDerivAt φ (deriv φ 0) (ee x * 0) := by
      rw [mul_zero]; exact (h1.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have e2 :=
      HasDerivAt.comp (h₂ := φ) (h := fun t => ee x * t) (0 : ℂ) e1
        ((hasDerivAt_id (0 : ℂ)).const_mul (ee x))
    have e3 : deriv (fun t => φ (ee x * t)) 0 = deriv φ 0 * (ee x * 1) := e2.deriv
    rw [e3]; exact mul_ne_zero h3 (by simpa using ee_ne x)
  · rw [h4, hc, ee_add, mul_comm]

/--
The half-plane model of one arm: the covering at the puncture `w`, the lift `L z = z + τ (e z)` of
the internal coordinate,
and the foot `i y` of the lifted arm, over the vertex `v`. -/
structure Arm (Y : Set ℂ) (w v : ℂ) (B : ℂ → ℂ) where
  /-- The half-plane covering at the puncture of the arm. -/
  p : ℍ → ℂ
  /-- The lift of the internal coordinate into the covering half-plane. -/
  L : ℍ → ℍ
  /-- The holomorphic correction to the identity in the lift of the internal coordinate. -/
  τ : ℂ → ℂ
  /-- The positive imaginary coordinate of the foot over the vertex. -/
  y : ℝ
  cusp : Cusp Y w p
  hol : Hol (up L)
  lift : ∀ z : ℍ, p (L z) = B (ee z)
  diff : DifferentiableOn ℂ τ (ball 0 1)
  form : ∀ z : ℍ, (L z : ℂ) = z + τ (ee z)
  im : ∀ t : ℂ, ‖t‖ < 1 → 0 ≤ (τ t).im
  y_pos : 0 < y
  foot : p (ii y) = v
  lim : Tendsto (fun s : ℝ => L (ii s)) (𝓝[>] 0) (𝓝 (ii y))

theorem exists_arm (hU : CuspUniformization) {Y : Set ℂ} (hYo : IsOpen Y)
    (hYc : IsConnected Y) {w v : ℂ} (hw : w ∉ Y) (hw' : ∀ᶠ z in 𝓝[≠] w, z ∈ Y)
    (hb : ∃ b, b ≠ w ∧ b ∉ Y) {B : ℂ → ℂ} (hB : DifferentiableOn ℂ B (ball 0 1))
    (hi : InjOn B (ball 0 1)) (h0 : B 0 = w) (hY : ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 → B t ∈ Y)
    (hv : v ∈ Y) (hlim : Tendsto (fun t : ℝ => B t) (𝓝[<] 1) (𝓝 v)) :
    Nonempty (Arm Y w v B) :=
  by
  obtain ⟨p, hp⟩ := hU Y w hYo hYc hw hw' hb
  obtain ⟨L, τ, h1, h2, h3, h4, h5⟩ :=
    hp.exists_L hB
      (MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball hB hi (mem_ball_self one_pos)) h0 hY
  obtain ⟨a, ha, hla⟩ := hp.toCov.exists_foot hB.continuousOn hY h1.upc h2 hv hlim
  set x := a.re with hx
  have hc : ∀ (x : ℝ) (z : ℍ), ((x +ᵥ z : ℍ) : ℂ) = z + x := fun x z => by
    rw [UpperHalfPlane.coe_vadd, add_comm]
  have hT : ∀ x : ℝ, Hol (up fun z : ℍ => x +ᵥ z) := fun x =>
    hol_of (g := fun z => z + x) (fun _ => by fun_prop) (hc x)
  have hii : ii a.im = -x +ᵥ a :=
    UpperHalfPlane.ext
      (by
        rw [coe_ii a.im_pos, hc]
        apply Complex.ext <;> simp [hx])
  refine
    ⟨⟨fun z => p (x +ᵥ z), fun z => -x +ᵥ L z, fun t => τ t - x, a.im, hp.shift x,
        (hT (-x)).up_comp h1, fun z => ?_, h3.sub_const _, fun z => ?_, fun t ht => ?_,
        a.im_pos, ?_, ?_⟩⟩
  · rw [vadd_neg_vadd, h2]
  · rw [hc, h4]; push_cast; ring
  · rw [sub_im, ofReal_im, sub_zero]; exact h5 t ht
  · rw [hii, vadd_neg_vadd, ha]
  · rw [hii]; exact ((hT (-x)).upc.tendsto a).comp hla

/-- Inverse lifts between two coverings of the same domain. -/
theorem exists_inv {Y : Set ℂ} {p p' : ℍ → ℂ} (h : Cov Y p) (h' : Cov Y p') {c : ℂ}
    (hc : c ∉ Y) (hY : ∀ z, f c z ∈ Y → z ∈ Y) (m : ℕ) {a b : ℍ}
    (hab : (f c)^[m] (p' b) = p a) :
    ∃ J : ℍ → ℍ, Hol (up J) ∧ (∀ z, (f c)^[m] (p' (J z)) = p z) ∧ J a = b :=
  by
  obtain ⟨b', hb'⟩ := h.surj (p' b) (h'.maps b)
  obtain ⟨g, -, hg, -, hg1, -, hg2, -⟩ := h.exists_iso h' (a := b') (b := b) hb'.symm
  obtain ⟨J, hJ, hJ1, hJ2⟩ := h.invLift hc hY m (x := a) (y := b') (by rw [hb', hab])
  exact
    ⟨g ∘ J, hg.up_comp hJ, fun z => by rw [Function.comp_apply, hg1, hJ1], by
      rw [Function.comp_apply, hJ2, hg2]⟩

end MLC.FinOrb
