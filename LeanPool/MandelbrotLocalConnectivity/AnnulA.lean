/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.MultBound
public import LeanPool.MandelbrotLocalConnectivity.Koebe

/-! chunk A: exterior maps, and the end of a covering strip that belongs to `K` -/

@[expose] public section

open Set Filter Topology Complex Metric
open scoped Real
namespace MLC.Annul
open MLC.Harnack

/-! ## 1. The exterior map -/

/--
`φ : {|w| > 1} → ℂ \ K` is conformal with `φ(∞) = ∞`, and `Θ` is its inverse. For a full continuum
`K` with more than one point this is the
Riemann mapping theorem (PROVED: `extRiemann`). -/
structure Ext (K : Set ℂ) (φ Θ : ℂ → ℂ) : Prop where
  φ_diff : DifferentiableOn ℂ φ {w | 1 < ‖w‖}
  φ_notMem : ∀ w : ℂ, 1 < ‖w‖ → φ w ∉ K
  φ_inf : Tendsto φ (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)
  Θ_inf : Tendsto Θ (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)
  Θ_norm : ∀ u ∉ K, 1 < ‖Θ u‖
  Θ_φ : ∀ w : ℂ, 1 < ‖w‖ → Θ (φ w) = w
  φ_Θ : ∀ u ∉ K, φ (Θ u) = u

/--
PROVED (`extRiemann`; Riemann mapping theorem for the complement of a full continuum in the sphere).
-/
def ExtRiemann : Prop :=
  ∀ K : Set ℂ,
    IsCompact K → IsConnected K → IsPreconnected Kᶜ → K.Nontrivial → ∃ φ Θ, Ext K φ Θ

namespace Ext
variable {K : Set ℂ} {φ Θ : ℂ → ℂ} (X : Ext K φ Θ)
include X

omit X in
lemma isOpen_ext : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm

lemma inj : InjOn φ {w | 1 < ‖w‖} := fun w hw v hv h => by rw [← X.Θ_φ w hw, h, X.Θ_φ v hv]

lemma strict {w : ℂ} (hw : 1 < ‖w‖) : ∃ d, d ≠ 0 ∧ HasStrictDerivAt φ d w :=
  ⟨deriv φ w, MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ext X.φ_diff X.inj hw,
    (X.φ_diff.analyticAt (isOpen_ext.mem_nhds hw)).hasStrictDerivAt⟩

lemma Θ_cont {u : ℂ} (hu : u ∉ K) : ContinuousAt Θ u :=
  MLC.Bound.continuousAt_inverse X.φ_diff X.Θ_norm X.Θ_φ X.φ_Θ hu

lemma Θ_contOn : ContinuousOn Θ Kᶜ := fun _ hu => (X.Θ_cont hu).continuousWithinAt

lemma Θ_diff (hK : IsClosed K) : DifferentiableOn ℂ Θ Kᶜ :=
  differentiableOn_of_lift (p := φ) (f := fun u => u) hK.isOpen_compl differentiableOn_id
    X.Θ_contOn X.φ_Θ fun u hu => X.strict (X.Θ_norm u hu)

lemma near {x : ℂ} (hx : x ∈ K) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ u in 𝓝 x, u ∉ K → ‖Θ u‖ < 1 + ε :=
  MLC.Bound.norm_near_one X.φ_diff.continuousOn X.φ_notMem X.φ_inf X.φ_Θ hx hε

/-- `φ(w)` is bounded for bounded `w`. -/
lemma bdd (R : ℝ) : ∃ B : ℝ, ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < R → ‖φ w‖ ≤ B :=
  by
  have h1 : ∀ᶠ u in Bornology.cobounded ℂ, R < ‖Θ u‖ :=
    (tendsto_norm_cobounded_atTop.comp X.Θ_inf).eventually (eventually_gt_atTop _)
  obtain ⟨B, -, hB⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h1
  refine ⟨B, fun w hw hR => ?_⟩
  by_contra! h
  have := hB (x := φ w) h.le
  rw [X.Θ_φ w hw] at this; linarith

/-- `φ(w) → K` as `|w| → 1`. -/
lemma far {O : Set ℂ} (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ ρ > 0, ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < Real.exp ρ → φ w ∈ O :=
  by
  obtain ⟨B, hB⟩ := X.bdd 2
  have hc : IsCompact (closedBall (0 : ℂ) B ∩ Oᶜ) :=
    (isCompact_closedBall _ _).inter_right hO.isClosed_compl
  have hsub : closedBall (0 : ℂ) B ∩ Oᶜ ⊆ Kᶜ := fun u hu h => hu.2 (hKO h)
  obtain ⟨m, hm1, hm⟩ : ∃ m : ℝ, 1 < m ∧ ∀ u ∈ closedBall (0 : ℂ) B ∩ Oᶜ, m ≤ ‖Θ u‖ :=
    by
    rcases (closedBall (0 : ℂ) B ∩ Oᶜ).eq_empty_or_nonempty with h | h
    · exact ⟨2, one_lt_two, by rw [h]; simp⟩
    · obtain ⟨u, hu, hmin⟩ := hc.exists_isMinOn h (X.Θ_contOn.mono hsub).norm
      exact ⟨_, X.Θ_norm u (hsub hu), hmin⟩
  refine ⟨Real.log (min m 2), Real.log_pos (lt_min hm1 one_lt_two), fun w hw hwm => ?_⟩
  rw [Real.exp_log (by positivity)] at hwm
  by_contra h
  have := hm (φ w) ⟨by simpa using hB w hw (hwm.trans_le (min_le_right _ _)), h⟩
  rw [X.Θ_φ w hw] at this
  exact absurd (hwm.trans_le (min_le_left _ _)) (not_lt.2 this)

end Ext

lemma one_lt_exp_of {ρ : ℝ} {ζ : ℂ} (h : ζ ∈ vstrip ρ) : 1 < ‖exp ζ‖ := by
  rw [Complex.norm_exp, Real.one_lt_exp_iff]; exact h.1

lemma exp_lt_of {ρ : ℝ} {ζ : ℂ} (h : ζ ∈ vstrip ρ) : ‖exp ζ‖ < Real.exp ρ := by
  rw [Complex.norm_exp]; exact Real.exp_lt_exp.2 h.2

lemma vstrip_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : vstrip ρ ⊆ vstrip ρ' := fun _ hs =>
  ⟨hs.1, hs.2.trans_le h⟩

lemma exp_add_int_I (s : ℂ) (n : ℤ) : exp (s + n * (2 * π * I)) = exp s := by
  rw [exp_eq_exp_iff_exists_int]; exact ⟨n, rfl⟩

/-! ## 2. The end of the strip -/

/--
`Ψ` maps the strip `0 < Re ζ < ρ` into the strip `Re s ∈ J`, commutes with `2πi`, and is open.
-/
structure Eqv (J : Set ℝ) (ρ : ℝ) (Ψ : ℂ → ℂ) : Prop where
  ρ_pos : 0 < ρ
  J_open : IsOpen J
  J_conn : J.OrdConnected
  cont : ContinuousOn Ψ (vstrip ρ)
  maps : ∀ ζ ∈ vstrip ρ, (Ψ ζ).re ∈ J
  opn : ∀ ζ ∈ vstrip ρ, ∀ N ∈ 𝓝 ζ, Ψ '' N ∈ 𝓝 (Ψ ζ)
  eqv : ∀ ζ ∈ vstrip ρ, Ψ (ζ + 2 * π * I) = Ψ ζ + 2 * π * I

lemma add_int_mem {ρ : ℝ} {ζ : ℂ} (h : ζ ∈ vstrip ρ) (n : ℤ) : ζ + n * (2 * π * I) ∈ vstrip ρ := by
  have : (ζ + n * (2 * π * I)).re = ζ.re := by simp
  change (ζ + n * (2 * π * I)).re ∈ Ioo 0 ρ
  rw [this]; exact h

/-- a translate of `ζ` by a multiple of `2πi` has imaginary part in `[0, 2π]` -/
lemma exists_shift (ζ : ℂ) : ∃ n : ℤ, (ζ + n * (2 * π * I)).im ∈ Icc 0 (2 * π) :=
  by
  have hp := Real.two_pi_pos
  refine ⟨-⌊ζ.im / (2 * π)⌋, ?_⟩
  have h2 := Int.floor_le (ζ.im / (2 * π))
  have h3 := Int.lt_floor_add_one (ζ.im / (2 * π))
  rw [le_div_iff₀ hp] at h2
  rw [div_lt_iff₀ hp] at h3
  have :
    (ζ + (-⌊ζ.im / (2 * π)⌋ : ℤ) * (2 * π * I)).im = ζ.im - ⌊ζ.im / (2 * π)⌋ * (2 * π) := by
    simp; ring
  rw [this]; constructor <;> linarith

namespace Eqv
variable {J : Set ℝ} {ρ : ℝ} {Ψ : ℂ → ℂ} (H : Eqv J ρ Ψ)
include H

lemma eqv_int {ζ : ℂ} (h : ζ ∈ vstrip ρ) (n : ℤ) :
    Ψ (ζ + n * (2 * π * I)) = Ψ ζ + n * (2 * π * I) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := H.eqv _ (add_int_mem h n)
    rw [ih] at this
    push_cast at this ⊢
    rw [show ζ + (n + 1) * (2 * π * I) = ζ + n * (2 * π * I) + 2 * π * I by ring, this];
    ring
  | pred n ih =>
    have := H.eqv _ (add_int_mem h (-n - 1))
    push_cast at this ih ⊢
    rw [show ζ + (-n - 1) * (2 * π * I) + 2 * π * I = ζ + -n * (2 * π * I) by ring,
      ih] at this
    linear_combination -this

/-- `Ψ` tends to the left end. -/
def _root_.MLC.Annul.ToLeft (J : Set ℝ) (ρ : ℝ) (Ψ : ℂ → ℂ) : Prop :=
  ∀ x ∈ J, ∃ η > 0, ∀ ζ ∈ vstrip ρ, ζ.re < η → (Ψ ζ).re < x

/-- The image of a strip next to the axis contains a strip at the left end of `J`. -/
lemma cover (hl : ToLeft J ρ Ψ) {η : ℝ} (hη : 0 < η) :
    ∃ x₁ ∈ J, ∀ s : ℂ, s.re ∈ J → s.re < x₁ → ∃ ζ ∈ vstrip η, Ψ ζ = s :=
  by
  have hp := Real.two_pi_pos
  set e := min η ρ / 2 with he
  have hm0 : 0 < min η ρ := lt_min hη H.ρ_pos
  have he0 : 0 < e := by positivity
  have heη : e < η := by have := min_le_left η ρ; linarith
  have heρ : e < ρ := by have := min_le_right η ρ; linarith
      -- the minimum on the line `Re ζ = e`
  have hrect : ∀ a, 0 < a → a ≤ e → Icc a e ×ℂ Icc 0 (2 * π) ⊆ vstrip ρ :=
    fun a ha _ z hz => ⟨ha.trans_le hz.1.1, hz.1.2.trans_lt heρ⟩
  have hLc : IsCompact (Icc e e ×ℂ Icc 0 (2 * π)) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨z₀, hz₀, hmin⟩ :=
    hLc.exists_isMinOn (f := fun ζ => (Ψ ζ).re) ⟨(e : ℂ), by simp [mem_reProdIm, hp.le]⟩
      (continuous_re.comp_continuousOn (H.cont.mono (hrect e he0 le_rfl)))
  have hz₀' := hrect e he0 le_rfl hz₀
  set x₁ := (Ψ z₀).re with hx₁
  have hx₁J : x₁ ∈ J := H.maps _ hz₀'
  have hline : ∀ ζ : ℂ, ζ.re = e → x₁ ≤ (Ψ ζ).re := fun ζ hζ =>
    by
    obtain ⟨n, hn⟩ := exists_shift ζ
    have h1 : ζ ∈ vstrip ρ := ⟨by rw [hζ]; exact he0, by rw [hζ]; exact heρ⟩
    have h2 := hmin (a := ζ + n * (2 * π * I)) ⟨by simp [hζ], hn⟩
    simp only [mem_ofPred_eq, H.eqv_int h1] at h2
    simpa using h2
  refine ⟨x₁, hx₁J, ?_⟩
  set S : Set ℂ := {s | s.re ∈ J ∧ s.re < x₁} with hS
  set A : Set ℂ := Ψ '' vstrip e with hA
  have hSc : IsPreconnected S :=
    by
    have : Convex ℝ S :=
      (H.J_conn.convex.inter (convex_Iio x₁)).linear_preimage Complex.reLm
    exact this.isPreconnected
  have hsub : vstrip e ⊆ vstrip ρ := vstrip_mono heρ.le
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨ζ, hζ, rfl⟩
    exact H.opn ζ (hsub hζ) _ (isOpen_vstrip.mem_nhds hζ)
  have key : S ⊆ A :=
    by
    refine hSc.subset_of_closure_inter_subset hAo ?_ ?_
    · obtain ⟨d, hd, hd'⟩ := hl x₁ hx₁J
      set ζ : ℂ := ((min d e / 2 : ℝ) : ℂ) with hζ
      have hm : 0 < min d e := lt_min hd he0
      have h1 : ζ.re = min d e / 2 := by simp [hζ]
      have h2 : ζ ∈ vstrip e :=
        ⟨by rw [h1]; positivity, by rw [h1]; have := min_le_right d e; linarith⟩
      exact
        ⟨Ψ ζ,
          ⟨H.maps _ (hsub h2),
            hd' ζ (hsub h2) (by rw [h1]; have := min_le_left d e; linarith)⟩,
          ζ, h2, rfl⟩
    · rintro s ⟨hsA, hsJ, hsx⟩
      obtain ⟨x₀, hx₀, hx₀s⟩ : ∃ x₀ ∈ J, x₀ < s.re :=
        by
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 H.J_open _ hsJ
        exact
          ⟨s.re - ε / 2,
            hb (by rw [mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith), by
            linarith⟩
      obtain ⟨d, hd, hd'⟩ := hl x₀ hx₀
      set a := min d e with ha
      have ha0 : 0 < a := lt_min hd he0
      have hRc : IsCompact (Icc a e ×ℂ Icc 0 (2 * π)) :=
        isCompact_Icc.reProdIm isCompact_Icc
      have hIc : IsCompact ((fun ζ => exp (Ψ ζ)) '' (Icc a e ×ℂ Icc 0 (2 * π))) :=
        hRc.image_of_continuousOn (H.cont.mono (hrect a ha0 (min_le_right _ _))).cexp
      have h1 : exp s ∈ (fun ζ => exp (Ψ ζ)) '' (Icc a e ×ℂ Icc 0 (2 * π)) :=
        by
        have h2 : s ∈ closure (A ∩ {z | x₀ < z.re}) :=
          IsOpen.closure_inter (isOpen_lt continuous_const continuous_re) ⟨hsA, hx₀s⟩
        have h3 : exp s ∈ closure (exp '' (A ∩ {z | x₀ < z.re})) :=
          image_closure_subset_closure_image continuous_exp ⟨s, h2, rfl⟩
        refine hIc.isClosed.closure_subset_iff.2 ?_ h3
        rintro _ ⟨_, ⟨⟨ζ, hζ, rfl⟩, hx⟩, rfl⟩
        obtain ⟨n, hn⟩ := exists_shift ζ
        refine ⟨ζ + n * (2 * π * I), ⟨⟨?_, ?_⟩, hn⟩, ?_⟩
        · by_contra! h
          have h4 : ζ.re < d :=
            by
            have h5 : (ζ + n * (2 * π * I)).re = ζ.re := by simp
            rw [h5] at h
            exact h.trans_le (min_le_left _ _)
          exact absurd (hd' ζ (hsub hζ) h4) (not_lt.2 (le_of_lt hx))
        · have h5 : (ζ + n * (2 * π * I)).re = ζ.re := by simp
          rw [h5]; exact hζ.2.le
        · simp only
          rw [H.eqv_int (hsub hζ), exp_add_int_I]
      obtain ⟨ζ, hζ, he'⟩ := h1
      have hζρ := hrect a ha0 (min_le_right _ _) hζ
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 he'.symm
      rw [← H.eqv_int hζρ] at hn
      refine ⟨_, ⟨(add_int_mem hζρ n).1, ?_⟩, hn.symm⟩
      have h5 : (ζ + n * (2 * π * I)).re = ζ.re := by simp
      rw [h5]
      refine lt_of_le_of_ne hζ.1.2 fun h => ?_
      have := hline (ζ + n * (2 * π * I)) (by rw [h5, h])
      rw [← hn] at this; linarith
  intro s hs hsx
  obtain ⟨ζ, hζ, h⟩ := key ⟨hs, hsx⟩
  exact ⟨ζ, vstrip_mono heη.le hζ, h⟩

/-- If `Ψ` leaves every compact set, it tends to one of the ends. -/
lemma ends (hc : ∀ C ⊆ J, IsCompact C → ∃ η > 0, ∀ ζ ∈ vstrip ρ, ζ.re < η → (Ψ ζ).re ∉ C) :
    ToLeft J ρ Ψ ∨ ∀ x ∈ J, ∃ η > 0, ∀ ζ ∈ vstrip ρ, ζ.re < η → x < (Ψ ζ).re := by
  -- on one side of each level
  have side :
    ∀ x ∈ J,
      ∃ η > 0, η ≤ ρ ∧ ((∀ ζ ∈ vstrip η, (Ψ ζ).re < x) ∨ ∀ ζ ∈ vstrip η, x < (Ψ ζ).re) :=
    by
    intro x hx
    obtain ⟨η, hη, h⟩ := hc { x } (singleton_subset_iff.2 hx) isCompact_singleton
    have hm : 0 < min η ρ := lt_min hη H.ρ_pos
    refine ⟨min η ρ, hm, min_le_right _ _, ?_⟩
    have hsub : vstrip (min η ρ) ⊆ vstrip ρ := vstrip_mono (min_le_right _ _)
    have hpre : IsPreconnected ((fun ζ => (Ψ ζ).re) '' vstrip (min η ρ)) :=
      convex_vstrip.isPreconnected.image _
        (continuous_re.comp_continuousOn (H.cont.mono hsub))
    have hne : ∀ ζ ∈ vstrip (min η ρ), (Ψ ζ).re ≠ x := fun ζ hζ =>
      h ζ (hsub hζ) (hζ.2.trans_le (min_le_left _ _))
    by_contra! hcon
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hcon
    obtain ⟨ζ, hζ, he⟩ := hpre.ordConnected.out ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩ ⟨hb', ha'⟩
    exact hne ζ hζ he
  have pt : ∀ η > 0, ∀ η' > 0, ∃ ζ ∈ vstrip η, ζ ∈ vstrip η' := fun η hη η' hη' =>
    by
    have hm : 0 < min η η' := lt_min hη hη'
    have h1 : (((min η η' / 2 : ℝ)) : ℂ).re = min η η' / 2 := ofReal_re _
    have h2 := min_le_left η η'
    have h3 := min_le_right η η'
    exact
      ⟨((min η η' / 2 : ℝ) : ℂ), ⟨by rw [h1]; positivity, by rw [h1]; linarith⟩,
        ⟨by rw [h1]; positivity, by rw [h1]; linarith⟩⟩
  by_cases h : ∀ x ∈ J, ∃ η > 0, η ≤ ρ ∧ ∀ ζ ∈ vstrip η, (Ψ ζ).re < x
  · exact
      Or.inl fun x hx => by
        obtain ⟨η, h1, -, h2⟩ := h x hx
        exact ⟨η, h1, fun ζ hζ hη => h2 ζ ⟨hζ.1, hη⟩⟩
  right
  push Not at h
  obtain ⟨x₀, hx₀, h0⟩ := h
  obtain ⟨η₀, hη₀, hη₀ρ, h1⟩ := side x₀ hx₀
  have h1 : ∀ ζ ∈ vstrip η₀, x₀ < (Ψ ζ).re :=
    h1.resolve_left fun h => by
      obtain ⟨ζ, hζ, h'⟩ := h0 η₀ hη₀ hη₀ρ
      exact absurd (h ζ hζ) (not_lt.2 h')
  intro x hx
  obtain ⟨η, hη, -, h2⟩ := side x hx
  rcases h2 with h2 | h2
  · exfalso
    obtain ⟨d, hd, h3⟩ := hc (Icc x₀ x) (H.J_conn.out hx₀ hx) isCompact_Icc
    obtain ⟨ζ, hζ1, hζ2⟩ := pt (min η₀ d) (lt_min hη₀ hd) η hη
    have h4 := vstrip_mono (min_le_left _ _) hζ1
    exact
      h3 ζ (vstrip_mono hη₀ρ h4) (hζ1.2.trans_le (min_le_right _ _))
        ⟨(h1 ζ h4).le, (h2 ζ hζ2).le⟩
  · exact ⟨η, hη, fun ζ hζ h3 => h2 ζ ⟨hζ.1, h3⟩⟩

/-- the reflected map -/
lemma refl : Eqv (Neg.neg ⁻¹' J) ρ (fun ζ => -(starRingEnd ℂ) (Ψ ζ)) :=
  by
  refine
    ⟨H.ρ_pos, H.J_open.preimage continuous_neg, ⟨fun x hx y hy z hz => ?_⟩,
      (continuous_conj.comp_continuousOn H.cont).neg, fun ζ hζ => ?_, fun ζ hζ N hN => ?_,
      fun ζ hζ => ?_⟩
  · exact H.J_conn.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩
  · simpa using H.maps ζ hζ
  · have h1 := H.opn ζ hζ N hN
    let r : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph.trans (Homeomorph.neg ℂ)
    have h2 : r '' (Ψ '' N) ∈ 𝓝 (r (Ψ ζ)) := by rw [← r.map_nhds_eq]; exact image_mem_map h1
    rw [image_image] at h2
    exact h2
  · rw [H.eqv ζ hζ]
    simp [Complex.conj_ofNat]; ring

end Eqv

/-! ## 3. The means, and the strip -/
lemma mean_shift {J : Set ℝ} (hJ : J.OrdConnected) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (re ⁻¹' J))
    (hw : ∀ s : ℂ, s.re ∈ J → g (s + 2 * π * I) = g s + 2 * π * I)
    {x x' : ℝ} (hx : x ∈ J) (hx' : x' ∈ J) :
    (∫ y in (0 : ℝ)..2 * π, (g (x + y * I)).re) - 2 * π * x =
      (∫ y in (0 : ℝ)..2 * π, (g (x' + y * I)).re) - 2 * π * x' := by
  have hsub : uIcc x x' ⊆ J := hJ.uIcc_subset hx hx'
  have hrect : uIcc x x' ×ℂ uIcc (0 : ℝ) (2 * π) ⊆ re ⁻¹' J := fun s hs => hsub hs.1
  have h := integral_boundary_rect_eq_zero_of_differentiableOn g (x + (0 : ℝ) * I)
    (x' + (2 * π : ℝ) * I) (by simpa using hg.mono hrect)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at h
  have h1 : ∫ u : ℝ in x..x', g (u + (2 * π : ℝ) * I) =
      (∫ u : ℝ in x..x', g (u + (0 : ℝ) * I)) + (x' - x) * (2 * π * I) := by
    have e1 : ∀ u ∈ uIcc x x', g (u + (2 * π : ℝ) * I) = g (u + (0 : ℝ) * I) + 2 * π * I :=
    fun u hu => by
      have := hw (u + (0 : ℝ) * I) (by simpa using hsub hu)
      rw [← this]; congr 1; push_cast; ring
    rw [intervalIntegral.integral_congr e1, intervalIntegral.integral_add]
    · simp; ring
    · refine ContinuousOn.intervalIntegrable (hg.continuousOn.comp (by fun_prop) fun u hu => ?_)
      simpa using hsub hu
    · exact intervalIntegrable_const
  rw [h1] at h
  have hi : ∀ a ∈ J, IntervalIntegrable (fun y : ℝ => g (a + y * I))
      MeasureTheory.volume 0 (2 * π) := fun a ha => ContinuousOn.intervalIntegrable
      (hg.continuousOn.comp (by fun_prop) fun u hu => by simpa using ha)
  have hr : ∀ a ∈ J, ∫ y in (0 : ℝ)..2 * π, (g (a + y * I)).re =
    (∫ y in (0 : ℝ)..2 * π, g (a + y * I)).re := fun a ha =>
    (Complex.reCLM.intervalIntegral_comp_comm (hi a ha))
  rw [hr x hx, hr x' hx']
  have h2 := congrArg Complex.im h
  simp at h2
  linarith

/-- **The strip around `K`.** `q` is a holomorphic map of the strip `Re s ∈ J` to the complement
of `K ∪ E`, with period `2πi`; `J` is `(0, h)`, or a
half-line. A collar of `K` lifts to `q` by `Ψ`. Then `J` has the left end `0`, this end belongs to
`K`, and `q` winds once around `K`: every
strip `0 < Re s < h'`, `h' ∈ J`, is an `Annulus`. In [Jas26b, proof of Lemma 3.4]: "the lift of
`U` is a neighborhood of an end of `Y₀`, which we put at
`Re s = 0`. This end is not a puncture". Here the other end is excluded by the orientation, and a
puncture because `Re g > 0`. -/
theorem strip_of_collar {K E : Set ℂ} {φ Θ : ℂ → ℂ} (X : Ext K φ Θ) (hK : IsClosed K)
    {J : Set ℝ} (hJ : (∃ h > 0, J = Ioo 0 h) ∨ J = Ioi 0 ∨ J = Iio 0)
    {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (re ⁻¹' J)) (hqY : ∀ s : ℂ, s.re ∈ J → q s ∉ K ∪ E)
    (hper : ∀ s : ℂ, s.re ∈ J → q (s + 2 * π * I) = q s) {ρ : ℝ} {Ψ : ℂ → ℂ} (H : Eqv J ρ Ψ)
    (hΨ : ∀ ζ ∈ vstrip ρ, q (Ψ ζ) = φ (exp ζ)) :
    (J ⊆ Ioi 0) ∧ ∀ h' > 0, Ioo 0 h' ⊆ J → ∀ V, IsOpen V →
      K ⊆ V → ∃ g, Annulus K E V Θ q g h' := by
  have hp := Real.two_pi_pos
  have hJo := H.J_open
  have hSo : IsOpen (re ⁻¹' J) := hJo.preimage continuous_re
  have hSc : Convex ℝ (re ⁻¹' J : Set ℂ) := H.J_conn.convex.linear_preimage Complex.reLm
  have hqK : ∀ s ∈ re ⁻¹' J, q s ∈ Kᶜ := fun s hs h => hqY s hs (Or.inl h)
  have hΘq : DifferentiableOn ℂ (fun s => Θ (q s)) (re ⁻¹' J) := (X.Θ_diff hK).comp hq hqK
  have hΘ0 : ∀ s ∈ re ⁻¹' J, Θ (q s) ≠ 0 := fun s hs h => by
    have := X.Θ_norm _ (hqK s hs)
    rw [h, norm_zero] at this
    linarith
  have hΘΨ : ∀ ζ ∈ vstrip ρ, Θ (q (Ψ ζ)) = exp ζ := fun ζ hζ => by
    rw [hΨ ζ hζ, X.Θ_φ _ (one_lt_exp_of hζ)]
  -- `Ψ` leaves the compact sets
  have hc : ∀ C ⊆ J, IsCompact C → ∃ η > 0, ∀ ζ ∈ vstrip ρ, ζ.re < η → (Ψ ζ).re ∉ C := by
    intro C hC hCc
    rcases C.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · exact ⟨1, one_pos, by simp [h0]⟩
    have hR : IsCompact (C ×ℂ Icc 0 (2 * π)) := hCc.reProdIm isCompact_Icc
    obtain ⟨z, hz, hmin⟩ := hR.exists_isMinOn ⟨(x : ℂ), by simpa [mem_reProdIm, hp.le] using hx⟩
      (hΘq.continuousOn.mono (fun s (hs : s ∈ C ×ℂ Icc 0 (2 * π)) => hC hs.1)).norm
    have h1 := X.Θ_norm _ (hqK z (hC hz.1))
    refine ⟨Real.log ‖Θ (q z)‖, Real.log_pos h1, fun ζ hζ hη hmem => ?_⟩
    obtain ⟨n, hn⟩ := exists_shift (Ψ ζ)
    have h2 : ‖Θ (q z)‖ ≤ ‖Θ (q (Ψ ζ + n * (2 * π * I)))‖ :=
      hmin (a := Ψ ζ + n * (2 * π * I)) ⟨by simpa using hmem, hn⟩
    rw [← H.eqv_int hζ, hΘΨ _ (add_int_mem hζ n), exp_add_int_I, Complex.norm_exp] at h2
    have h3 := Real.exp_lt_exp.2 hη
    rw [Real.exp_log (by linarith)] at h3; linarith
  -- the logarithm
  have hsc : IsSimplyConnected (re ⁻¹' J : Set ℂ) := by
    obtain ⟨ζ, hζ⟩ : (vstrip ρ).Nonempty := ⟨((ρ / 2 : ℝ) : ℂ), by
      have := H.ρ_pos
      change (((ρ / 2 : ℝ) : ℂ)).re ∈ Ioo 0 ρ
      rw [ofReal_re]; constructor <;> linarith⟩
    have : ContractibleSpace (re ⁻¹' J : Set ℂ) := hSc.contractibleSpace ⟨Ψ ζ, H.maps ζ hζ⟩
    unfold IsSimplyConnected; infer_instance
  obtain ⟨g, hgc, hge⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hSo hΘq.continuousOn
    (by rintro ⟨s, hs, h⟩; exact hΘ0 s hs h)
  have hge : ∀ s ∈ re ⁻¹' J, exp (g s) = Θ (q s) := fun s hs => hge hs
  have hgd : DifferentiableOn ℂ g (re ⁻¹' J) := differentiableOn_of_lift (p := exp) hSo hΘq hgc hge
    fun s _ => ⟨_, exp_ne_zero _, hasStrictDerivAt_exp _⟩
  have hpos : ∀ s ∈ re ⁻¹' J, 0 < (g s).re := fun s hs => by
    rw [← Real.one_lt_exp_iff, re_of_exp (hge s hs)]; exact X.Θ_norm _ (hqK s hs)
  have hgΨ : ∀ ζ ∈ vstrip ρ, (g (Ψ ζ)).re = ζ.re := fun ζ hζ => by
    rw [← Real.exp_eq_exp, re_of_exp (hge _ (H.maps ζ hζ)), hΘΨ ζ hζ, Complex.norm_exp]
  have hmemJ : ∀ s ∈ re ⁻¹' J, s + 2 * π * I ∈ re ⁻¹' J := fun s hs => by
    have : (s + 2 * π * I).re = s.re := by simp
    rw [mem_preimage, this]; exact hs
  have hw : ∀ s : ℂ, s.re ∈ J → g (s + 2 * π * I) = g s + 2 * π * I := by
    have h1 : ∀ ζ ∈ vstrip ρ, ∀ ζ' ∈ vstrip ρ, g (Ψ ζ) - ζ = g (Ψ ζ') - ζ' := fun ζ hζ ζ' hζ' =>
      const_of_exp_eq_one (f := fun ζ => g (Ψ ζ) - ζ) convex_vstrip.isPreconnected
        ((hgc.comp H.cont H.maps).sub continuousOn_id)
        (fun z hz => by rw [exp_sub, hge _ (H.maps z hz), hΘΨ z hz, div_self (exp_ne_zero _)])
        hζ hζ'
    have hζ : ((ρ / 2 : ℝ) : ℂ) ∈ vstrip ρ := by
      have := H.ρ_pos
      change (((ρ / 2 : ℝ) : ℂ)).re ∈ Ioo 0 ρ
      rw [ofReal_re]; constructor <;> linarith
    intro s hs
    have h2 := const_of_exp_eq_one (f := fun s => g (s + 2 * π * I) - g s) hSc.isPreconnected
      ((hgc.comp (by fun_prop) hmemJ).sub hgc) (fun z hz => by
        rw [exp_sub, hge _ (hmemJ z hz), hge z hz, hper z hz, div_self (hΘ0 z hz)]) hs (H.maps _ hζ)
    have h3 := h1 (((ρ / 2 : ℝ) : ℂ) + 2 * π * I)
      (by have := add_int_mem hζ 1; rwa [Int.cast_one, one_mul] at this) _ hζ
    rw [← H.eqv _ hζ] at h2
    have h4 : g (Ψ (((ρ / 2 : ℝ) : ℂ) + 2 * π * I)) - g (Ψ ((ρ / 2 : ℝ) : ℂ)) = 2 * π * I := by
      linear_combination h3
    rw [h4] at h2; linear_combination h2
  -- positivity and smallness of the means
  have mpos : ∀ x ∈ J, 0 < ∫ y in (0 : ℝ)..2 * π, (g (x + y * I)).re := fun x hx => by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_
      (fun y _ => hpos _ (by simpa using hx)) hp
    exact ContinuousOn.intervalIntegrable (continuous_re.comp_continuousOn
      (hgc.comp (by fun_prop) fun u hu => by simpa using hx))
  have mle : ∀ x ∈ J, ∀ η, (∀ y : ℝ, (g (x + y * I)).re ≤ η) →
      ∫ y in (0 : ℝ)..2 * π, (g (x + y * I)).re ≤ 2 * π * η := fun x hx η h => by
    have h1 := intervalIntegral.integral_mono_on (a := 0) (b := 2 * π)
      (μ := MeasureTheory.volume) hp.le (ContinuousOn.intervalIntegrable
        (continuous_re.comp_continuousOn (hgc.comp (by fun_prop) fun u hu => by simpa using hx)))
      (intervalIntegrable_const (c := η)) fun y _ => h y
    simpa using h1
  have shift := fun x hx x' hx' => mean_shift H.J_conn hgd hw (x := x) (x' := x') hx hx'
  -- the right end is impossible
  have hleft : ToLeft J ρ Ψ := by
    refine (H.ends hc).resolve_right fun hr => ?_
    have Hr := H.refl
    have hl' : ToLeft (Neg.neg ⁻¹' J) ρ (fun ζ => -(starRingEnd ℂ) (Ψ ζ)) := fun x hx => by
      obtain ⟨η, h1, h2⟩ := hr (-x) hx
      exact ⟨η, h1, fun ζ hζ h3 => by have := h2 ζ hζ h3; simp; linarith⟩
    obtain ⟨x, hx⟩ : J.Nonempty := by
      rcases hJ with ⟨h, h0, rfl⟩ | rfl | rfl
      · exact ⟨h / 2, by constructor <;> linarith⟩
      · exact ⟨1, one_pos (α := ℝ)⟩
      · exact ⟨-1, by simp⟩
    have hm := mpos x hx
    set m := ∫ y in (0 : ℝ)..2 * π, (g (x + y * I)).re with hmdef
    obtain ⟨x₁, hx₁, hcov⟩ := Hr.cover hl' (η := min (m / (4 * π)) ρ)
      (lt_min (by positivity) H.ρ_pos)
    -- a point of `J` to the right of `x` and of `-x₁`
    obtain ⟨x', hx', h1, h2⟩ : ∃ x' ∈ J, x ≤ x' ∧ -x₁ < x' := by
      have hmJ : max x (-x₁) ∈ J := by
        rcases max_choice x (-x₁) with h | h
        · rwa [h]
        · rwa [h]
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hJo _ hmJ
      refine ⟨max x (-x₁) + ε / 2, hb ?_, ?_, ?_⟩
      · rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
        linarith
      · linarith [le_max_left x (-x₁)]
      · linarith [le_max_right x (-x₁)]
    have h3 := mle x' hx' (m / (4 * π)) fun y => by
      obtain ⟨ζ, hζ, he⟩ := hcov (-(starRingEnd ℂ) (x' + y * I))
        (by simpa using hx') (by simp; linarith)
      have he' : Ψ ζ = x' + y * I := (starRingEnd ℂ).injective (neg_injective he)
      rw [← he', hgΨ ζ (vstrip_mono (min_le_right _ _) hζ)]
      exact (hζ.2.trans_le (min_le_left _ _)).le
    have h4 := shift x hx x' hx'
    have h5 : 2 * π * (m / (4 * π)) = m / 2 := by field_simp; ring
    rw [h5] at h3
    have h6 : 2 * π * x ≤ 2 * π * x' := by gcongr
    linarith
  have hJ0 : J ⊆ Ioi 0 := by
    rcases hJ with ⟨h, h0, rfl⟩ | rfl | rfl
    · exact Ioo_subset_Ioi_self
    · exact subset_rfl
    · exfalso
      obtain ⟨x₁, hx₁, hcov⟩ := H.cover hleft H.ρ_pos
      set x' : ℝ := x₁ - 1 - ρ - |∫ y in (0 : ℝ)..2 * π, (g (((-1 : ℝ) : ℂ) + y * I)).re| with hx'
      have ha := abs_nonneg (∫ y in (0 : ℝ)..2 * π, (g (((-1 : ℝ) : ℂ) + y * I)).re)
      have ha' := le_abs_self (∫ y in (0 : ℝ)..2 * π, (g (((-1 : ℝ) : ℂ) + y * I)).re)
      have h0 := H.ρ_pos
      have hx₁' : x₁ < 0 := hx₁
      have h1 : x' ∈ Iio (0 : ℝ) := by change x' < 0; linarith
      have h2 := shift x' h1 (-1) (by simp)
      have h3 := mpos x' h1
      have h4 : 2 * π * x' ≤ 1 * x' :=
        mul_le_mul_of_nonpos_right (by linarith [Real.pi_gt_three]) (le_of_lt h1)
      nlinarith [Real.pi_gt_three]
  refine ⟨hJ0, fun h' hh' hsub V hV hKV =>
    ⟨g, hh', hq.mono fun s hs => hsub hs, fun s hs => hqY s (hsub hs), fun η hη => ?_,
    hgc.mono fun s hs => hsub hs, fun s hs => hge s (hsub hs), fun s hs => ?_⟩⟩
  · obtain ⟨ρ', hρ', hfar⟩ := X.far hV hKV
    obtain ⟨x₁, hx₁, hcov⟩ := H.cover hleft (η := min (min ρ' η) ρ) (lt_min (lt_min hρ' hη) H.ρ_pos)
    refine ⟨x₁, hJ0 hx₁, fun s hs hsx => ?_⟩
    obtain ⟨ζ, hζ, rfl⟩ := hcov s (hsub hs) hsx
    have h1 := vstrip_mono (min_le_right _ _) hζ
    have h2 := vstrip_mono ((min_le_left _ _).trans (min_le_left _ _)) hζ
    have h3 := vstrip_mono ((min_le_left _ _).trans (min_le_right _ _)) hζ
    refine ⟨by rw [hΨ ζ h1]; exact hfar _ (one_lt_exp_of h1) (exp_lt_of h2), ?_⟩
    rw [hΘΨ ζ h1]; exact (exp_lt_of h3).le
  · have := hw s (hsub hs)
    push_cast; exact this

end MLC.Annul
