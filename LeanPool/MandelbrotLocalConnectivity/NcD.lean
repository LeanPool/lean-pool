/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcC

/-! # Lifts of curves and of vertical arcs under `f`

`notes-review/AL-blueprint-B.md`, package T4.
* `lift_f`: a curve that meets the critical value `c` at most in its end points has a lift. In
  both cases that occur the curve may start at `c`.
* `Vrt.lift`: **a lift of a vertical arc is a vertical arc**, if it starts in a petal. `liftV`:
  lifts exist. -/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Nc
open MLC.StarRot MLC.Prim

noncomputable section

/-- a square root along an interval, for a function that is zero at most at the end points
-/
lemma root {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℂ} (hu : ContinuousOn u I)
    (h : ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Ioo x y, u t ≠ 0) :
    ∃ g : ℝ → ℂ, ContinuousOn g I ∧ ∀ t ∈ I, g t ^ 2 = u t := by
  classical
  set J : Set ℝ := {t ∈ I | u t ≠ 0}
  have hJ : J.OrdConnected :=
    ⟨fun x hx y hy t ht =>
      ⟨hI.out hx.1 hy.1 ht, by
        rcases eq_or_lt_of_le ht.1 with h1 | h1
        · exact h1 ▸ hx.2
        rcases eq_or_lt_of_le ht.2 with h2 | h2
        · exact h2 ▸ hy.2
        exact h x hx.1 y hy.1 t ⟨h1, h2⟩⟩⟩
  obtain ⟨g, g1, g2⟩ : ∃ g : ℝ → ℂ, ContinuousOn g J ∧ ∀ t ∈ J, g t ^ 2 = u t :=
    by
    rcases J.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
    · exact ⟨fun _ => 0, by simp [h0], by simp [h0]⟩
    have := hJ.convex.contractibleSpace ⟨x₀, hx₀⟩
    have := hJ.convex.locallyPathConnectedSpace
    have hc : Continuous fun t : J => u t :=
      continuousOn_iff_continuous_domRestrict.1 (hu.mono fun t ht => ht.1)
    obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (u x₀) two_pos
    obtain ⟨F, ⟨-, h2⟩, -⟩ :=
      (isCoveringMapOn_npow (𝕜 := ℂ) 2 (by norm_num)).existsUnique_continuousMap_lifts
        ⟨fun t : J => u t, hc⟩ (a₀ := ⟨x₀, hx₀⟩) (e₀ := e) he fun t => t.property.2
    refine
      ⟨fun t => if h : t ∈ J then F ⟨t, h⟩ else 0,
        continuousOn_iff_continuous_domRestrict.2 (F.continuous.congr fun t => ?_),
        fun t ht => ?_⟩
    · simp [Set.domRestrict]
    · simp only [ht, dite_true]; exact congrFun h2 ⟨t, ht⟩
  refine ⟨fun t => if t ∈ J then g t else 0, fun t ht => ?_, fun t ht => ?_⟩
  · by_cases h1 : t ∈ J
    · have h2 : J ∈ 𝓝[I] t := by
        filter_upwards [(hu t ht).eventually_ne h1.2, self_mem_nhdsWithin] with s h3
          h4 using ⟨h4, h3⟩
      have h3 : ContinuousWithinAt g I t := (g1 t h1).mono_of_mem_nhdsWithin h2
      refine h3.congr_of_eventuallyEq ?_ (ite_eq_left h1)
      filter_upwards [h2] with s hs using ite_eq_left hs
    · have h2 : u t = 0 := by by_contra h3; exact h1 ⟨ht, h3⟩
      rw [ContinuousWithinAt, ite_eq_right h1, tendsto_zero_iff_norm_tendsto_zero]
      have h3 : Tendsto (fun s => √‖u s‖) (𝓝[I] t) (𝓝 0) := by
        have := ((hu t ht).norm.tendsto.sqrt); rwa [h2, norm_zero, Real.sqrt_zero] at this
      refine
        squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _)
          (Eventually.of_forall fun s => ?_) h3
      split_ifs with h4
      · rw [← g2 s h4, norm_pow, Real.sqrt_sq (norm_nonneg _)]
      · rw [norm_zero]; exact Real.sqrt_nonneg _
  · by_cases h1 : t ∈ J
    · simp only [h1, ite_true]; exact g2 t h1
    · have h2 : u t = 0 := by by_contra h3; exact h1 ⟨ht, h3⟩
      simp only [h1, ite_false, h2]; norm_num

/-- a lift of a curve that meets `c` at most in its end points -/
lemma lift_f {c : ℂ} {I : Set ℝ} (hI : I.OrdConnected) {γ : ℝ → ℂ} (hγ : ContinuousOn γ I)
    (h : ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Ioo x y, γ t ≠ c) :
    ∃ g : ℝ → ℂ, ContinuousOn g I ∧ ∀ t ∈ I, f c (g t) = γ t :=
  by
  obtain ⟨g, h1, h2⟩ :=
    root hI (u := fun t => γ t - c) (hγ.sub continuousOn_const) fun x hx y hy t ht =>
      sub_ne_zero.2 (h x hx y hy t ht)
  exact ⟨g, h1, fun t ht => by simp only [f]; rw [h2 t ht]; ring⟩

section
variable {c : ℂ} {p q : ℕ} [NeZero p] [NeZero q] {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ}

/--
**A lift of a vertical arc is a vertical arc.** The potential doubles, so the lift is run at
double speed.
-/
theorem Vrt.lift (N : NestP c r p q K a θ) (hZ : MapsTo (f c) Z Z) {k : Pt p q} {x : ℝ}
    {v g : ℝ → ℂ} (h : Vrt r K a Z (k + 1) x v) (hg : ContinuousOn g (Ici 0))
    (e : ∀ t, 0 ≤ t → f c (g t) = v (2 * t)) (h0 : g 0 ∈ K k) : ∃ x', Vrt r K a Z k x' g :=
  by
  obtain ⟨G, X⟩ := N.dyn
  obtain ⟨T, hT, far⟩ := h.far
  have key : ∀ x', Ld r (2 * x') = Ld r x → x' ∉ Th r a Z := fun x' hx' h' =>
    h.ang
      (by
        rcases h' with ⟨j, hj⟩ | ⟨z, hz, hz'⟩
        · left; exact ⟨j + 1, by have := X.ld_step hj; rwa [N.cyc, hx'] at this⟩
        · right; exact ⟨_, hZ hz, by have := X.ld_step hz'; rwa [hx'] at this⟩)
  have h1 : ∀ t ∈ Ici (T / 2), f c (g t) = f c (r (x / 2) t) := fun t ht =>
    by
    have ht' : T / 2 ≤ t := ht
    rw [e t (by linarith), far _ (by linarith), N.step _ (by linarith)]; congr 1; ring
  have h2 : EqOn (g ^ 2) (r (x / 2) ^ 2) (Ici (T / 2)) := fun t ht => by
    have := h1 t ht; simp only [f] at this; exact add_right_cancel this
  have hpos : ∀ t ∈ Ici (T / 2), 0 < t := fun t ht => lt_of_lt_of_le (half_pos hT) ht
  have h3 :=
    isPreconnected_Ici.eq_or_eq_neg_of_sq_eq (hg.mono fun t ht => (hpos t ht).le)
      ((N.ex.cray (x / 2)).mono hpos) h2 fun {t} ht h =>
      N.ex.esc _ _ (hpos t ht) (by rw [h]; exact N.sub 0 N.crit)
  have mk :
    ∀ x', Ld r (2 * x') = Ld r x → (∀ t ∈ Ici (T / 2), g t = r x' t) → Vrt r K a Z k x' g :=
    fun x' hx' hh =>
    { ang := key x' hx'
      cont := hg
      start := h0
      cusp := fun j hj =>
        h.cusp (j + 1)
          (by have := e 0 le_rfl; rw [hj, N.cyc, mul_zero] at this; exact this.symm)
      off := fun t ht i hi =>
        h.off (2 * t) (by positivity) (i + 1)
          (by rw [← e t ht.le]; exact N.pre_iff.2 (Or.inl hi))
      far := ⟨T / 2, half_pos hT, fun t ht => hh t ht⟩ }
  rcases h3 with h3 | h3
  · exact ⟨x / 2, mk _ (by congr 1; ring) h3⟩
  · refine ⟨x / 2 + 1 / 2, mk _ ?_ fun t ht => by rw [N.rneg _ (hpos t ht)]; exact h3 ht⟩
    ext y
    rw [show 2 * (x / 2 + 1 / 2) = x + (1 : ℤ) by push_cast; ring]
    refine ⟨fun h => ?_, N.ex.ld_add 1⟩
    have := N.ex.ld_add (-1) h
    rwa [show x + (1 : ℤ) + (-1 : ℤ) = x by push_cast; ring] at this

/-- **Lifts of vertical arcs.** From the petal `1` there are two that start in `K 0`. -/
theorem liftV (N : NestP c r p q K a θ) (hZ : MapsTo (f c) Z Z) {k : Pt p q} {x : ℝ}
    {v : ℝ → ℂ} (h : Vrt r K a Z (k + 1) x v) :
    ∃ x' v',
      Vrt r K a Z k x' v' ∧
        (∀ t, 0 ≤ t → f c (v' t) = v (2 * t)) ∧
          (k = 0 → ∃ x'', Vrt r K a Z k x'' fun t => -v' t) :=
  by
  obtain ⟨-, -, -, hc⟩ := N.slit
  obtain ⟨g, g1, g2⟩ :=
    lift_f (c := c) (I := Ici 0) ordConnected_Ici (γ := fun t => v (2 * t))
      (h.cont.comp (by fun_prop) fun t (ht : 0 ≤ t) => show (0 : ℝ) ≤ 2 * t by positivity)
      fun x hx y _ t ht e =>
      h.off (2 * t) (by have : (0 : ℝ) ≤ x := hx; linarith [ht.1]) 1 (e ▸ hc)
  have key :
    ∀ g : ℝ → ℂ,
      ContinuousOn g (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ), f c (g t) = v (2 * t)) →
          g 0 ∈ K k →
            ∃ x' v',
              Vrt r K a Z k x' v' ∧
                (∀ t, 0 ≤ t → f c (v' t) = v (2 * t)) ∧
                  (k = 0 → ∃ x'', Vrt r K a Z k x'' fun t => -v' t) :=
    fun g g1 g2 h0 => by
    obtain ⟨x', hx'⟩ := h.lift N hZ g1 g2 h0
    exact
      ⟨x', g, hx', g2, fun hk =>
        h.lift N hZ g1.neg (fun t ht => by rw [fz]; exact g2 t ht)
          (by subst hk; exact N.sym _ h0)⟩
  have h1 : f c (g 0) ∈ K (k + 1) := by rw [g2 0 self_mem_Ici, mul_zero]; exact h.start
  rcases N.pre_iff.1 h1 with h2 | h2
  · exact key g g1 g2 h2
  · exact key (fun t => -g t) g1.neg (fun t ht => by rw [fz]; exact g2 t ht) h2
end
end
end MLC.Nc
