/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Gichev.Smooth
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Winding of loops with sinusoidal leading terms
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open Finset Filter Topology unitInterval Real

/-- A real-valued trace depending on a deformation parameter and an angle. -/
abbrev Signal := ℝ → ℝ → ℝ

/-- Only the limiting trace is prescribed. Common limiting zeros are allowed. -/
def Tone (F : Signal) (k : ℕ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry F) ∧
  (∀ᶠ s in 𝓝[>] (0 : ℝ), F s (((2 : ℕ) : ℝ) * π) = F s 0) ∧
  ∃ a α : ℝ, a ≠ 0 ∧ ∀ t, F 0 t = a * cos ((k : ℝ) * t - α)

/-- The complex trace with components `F` and `G` at parameter `s` over one full turn. -/
def tracePair (F G : Signal) (s : ℝ) (t : I) : ℂ :=
  ⟨F s (((2 : ℕ) : ℝ) * π * t), G s (((2 : ℕ) : ℝ) * π * t)⟩

variable {F G : Signal} {k l : ℕ}

private theorem tone_graph (hf : Tone F k) (hk : 0 < k) {t : ℝ} (ht : F 0 t = 0) :
    ∃ φ : ℝ → ℝ, ∀ᶠ w : ℝ × ℝ in 𝓝 (0, t), F w.1 w.2 = 0 → φ w.1 = w.2 := by
  let L := fderiv ℝ (Function.uncurry F) (0, t)
  have hd : HasStrictFDerivAt (Function.uncurry F) L (0, t) :=
    hf.1.hasStrictFDerivAt one_ne_zero
  have hi : (L.comp (.inr ℝ ℝ ℝ)).IsInvertible := by
    apply invertible_scalar
    have hu : HasDerivAt (fun x : ℝ => ((0 : ℝ), x)) (0, 1) t :=
      HasDerivAt.prodMk (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_id' t)
    have hv : HasDerivAt (F 0) (L (0, 1)) t := hd.hasFDerivAt.comp_hasDerivAt t hu
    obtain ⟨a, α, ha, he⟩ := hf.2.2
    rw [he] at ht
    have hcos := (mul_eq_zero.mp ht).resolve_left ha
    have hs : sin (k * t - α) ≠ 0 := by
      intro hz; have := sin_sq_add_cos_sq (k * t - α); simp [hz, hcos] at this
    rw [show F 0 = _ from funext he] at hv
    have hh := hv.unique ((((hasDerivAt_id' t).const_mul (k : ℝ)).sub_const α).cos.const_mul a)
    change L (0, 1) ≠ 0
    rw [hh]
    exact mul_ne_zero ha (mul_ne_zero (neg_ne_zero.mpr hs) (by positivity))
  have he := hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi
  refine ⟨hd.implicitFunctionOfProdDomain hi, ?_⟩
  rw [show Function.uncurry F (0, t) = 0 from ht] at he
  exact he.mono fun _ h => h.mp

private theorem initial_angles (hf : Tone F k) (hk : 0 < k) :
    ∃ B : Finset ℝ, B.card ≤ 2 * k + 1 ∧
      (∀ t ∈ B, F 0 t = 0) ∧ ∀ t ∈ Set.Icc (0 : ℝ) (2 * π), F 0 t = 0 → t ∈ B := by
  classical
  obtain ⟨a, c, ha, he⟩ := hf.2.2
  let b := -c / π - 1 / 2
  let θ (m : ℤ) := (c + (m + 1 / 2) * π) / (k : ℝ)
  let J := Finset.Icc ⌈b⌉ (⌈b⌉ + (2 * k : ℤ))
  have hk' : 0 < (k : ℝ) := by positivity
  refine ⟨J.image θ, card_image_le.trans ?_, ?_, ?_⟩
  · rw [show J = Finset.Icc ⌈b⌉ (⌈b⌉ + 2 * k) from rfl, Int.card_Icc]; omega
  · intro t ht
    obtain ⟨m, _, rfl⟩ := mem_image.mp ht
    rw [he, cos_eq_zero_iff.mpr (show ∃ j : ℤ, k * θ m - c = (2 * j + 1) * π / 2 from
      ⟨m, by unfold θ; rw [mul_div_cancel₀ _ hk'.ne']; ring⟩), mul_zero]
  · intro t ht hz
    rw [he, mul_eq_zero, or_iff_right ha, cos_eq_zero_iff] at hz
    obtain ⟨m, hm⟩ := hz
    have lo := mul_nonneg ht.1 hk'.le
    have hi := mul_le_mul_of_nonneg_right ht.2 hk'.le
    have hb : (m : ℝ) ≤ b + (2 * k : ℝ) := by
      unfold b
      rw [← sub_le_iff_le_add, le_sub_iff_add_le, le_div_iff₀ pi_pos]; nlinarith
    refine mem_image.mpr ⟨m, mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, ?_⟩, (div_eq_iff hk'.ne').mpr ?_⟩
    · unfold b; rw [sub_le_iff_le_add, div_le_iff₀ pi_pos]; nlinarith
    · have hhh := hb.trans (add_le_add_left (Int.le_ceil b) (2 * k : ℝ))
      exact_mod_cast hhh
    · linarith

private theorem trace_angles (hf : Tone F k) (hk : 0 < k) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∃ Z : Finset I, Z.card ≤ 2 * k + 1 ∧
      ∀ t : I, F s (2 * π * t) = 0 → t ∈ Z := by
  classical
  obtain ⟨B, hB, hz, hcover⟩ := initial_angles hf hk
  choose φ hφ using fun j : B => tone_graph hf hk (hz j.val j.property)
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) (2 * π),
      F s t = 0 → ∃ j, φ j s = t := by
    apply uniform_compact isCompact_Icc
    intro t ht
    by_cases h : F 0 t = 0
    · let j : B := ⟨t, hcover t ht h⟩
      exact (hφ j).mono fun _ hh h' => ⟨j, hh h'⟩
    · have h' : Function.uncurry F (0, t) ≠ 0 := h
      exact (hf.1.continuous.continuousAt.eventually_ne h').mono
        fun _ hh h'' => (hh h'').elim
  let e (t : I) := 2 * π * (t : ℝ)
  have hi : Function.Injective e := fun _ _ h =>
    Subtype.ext (mul_left_cancel₀ two_pi_pos.ne' h)
  filter_upwards [he] with s h
  refine ⟨univ.image (fun j => Function.invFun e (φ j s)),
    card_image_le.trans (by simpa using hB), fun t ht => ?_⟩
  have hh : e t ∈ Set.Icc (0 : ℝ) (2 * π) :=
    ⟨mul_nonneg two_pi_pos.le t.property.1,
     (mul_le_mul_of_nonneg_left t.property.2 two_pi_pos.le).trans (mul_one _).le⟩
  obtain ⟨j, hj⟩ := h (e t) hh ht
  exact mem_image.mpr ⟨j, mem_univ _, by rw [hj, Function.leftInverse_invFun hi t]⟩

theorem Tone.cont (hf : Tone F k) (s : ℝ) : Continuous (fun t : I => F s (2 * π * t)) :=
  hf.1.continuous.comp (show Continuous (fun t : I => (s, 2 * π * (t : ℝ))) by fun_prop)

theorem Tone.loop (hf : Tone F k) (hg : Tone G l) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), tracePair F G s 1 = tracePair F G s 0 := by
  filter_upwards [hf.2.1, hg.2.1] with s h1 h2
  norm_num at h1 h2
  simp [tracePair, h1, h2]

theorem joined_cont {X : Type} [TopologicalSpace X] {u v : X → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => (⟨u t, v t⟩ : ℂ)) := by
  refine ((Complex.continuous_ofReal.comp hu).add
    ((Complex.continuous_ofReal.comp hv).mul (continuous_const (y := Complex.I)))).congr ?_
  intro t
  apply Complex.ext <;> simp

theorem Tone.bound (hf : Tone F k) (hg : Tone G l) (hk : 0 < k) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ d : ℤ, Winds (tracePair F G s) d → d.natAbs ≤ k := by
  filter_upwards [(trace_angles hf hk).filter_mono nhdsWithin_le_nhds, hf.loop hg]
    with s hz hl
  obtain ⟨Z, hZ, hz⟩ := hz
  intro d hw
  have hc : Continuous (tracePair F G s) :=
    joined_cont (hf.cont s) (hg.cont s)
  let γ : Boundary := ⟨⟨tracePair F G s, hc⟩, hl, hw.1⟩
  have hb := γ.real_zeros Z (fun t _ => hz t)
  rw [hw.eq_degree γ] at hb
  omega

end ForgetDB.Harmonics.Signed.Gichev
end
