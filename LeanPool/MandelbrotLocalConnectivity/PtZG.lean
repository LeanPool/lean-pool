/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NoTwins
public import LeanPool.MandelbrotLocalConnectivity.PtS

/-! # Sizes of bushes and of their collars

Package B9 of `notes-review/PartB-blueprint.md`: the inputs for the fields `ρ_sib`, `nest`,
`ρ_nest`, `size` of `Re.Side` (MLC/ReB.lean), in terms of the bushes and of the covers `PX` of
their rings. `D X PX t` = `X` with the part of its ring below the height `t`.

* `collar_shift`: a closed collar is an island with a ring;
* `ball_in`: **`ball a (c diam X) ⊆ D X PX t` for `a ∈ X`** (Koebe);
* `in_ball`: **`D X PX t ⊆ closedBall a (L diam X)`**, if `X` is not small in its filled cover. -/

public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.Fl MLC.CanonProof
open MLC.Delay (Om)

noncomputable section
namespace MLC.Pt

/-! ## 1. Collars and disks -/

/-- a closed collar is an island with a ring -/
lemma collar_shift {K : Set ℂ} {ρ : ℂ → ℂ} {H t : ℝ} (C : Collar K ρ H) (t0 : 0 < t)
    (ht : t < H) :
    Collar (Dc K ρ t) (fun z => ρ (z + t * I)) (H - t) ∧
      ∀ s, 0 < s → s ≤ H - t → D (Dc K ρ t) (fun z => ρ (z + t * I)) s = D K ρ (t + s) :=
  by
  have im1 : ∀ z : ℂ, (z + t * I).im = z.im + t := fun z => by simp
  have hm : ∀ {z : ℂ}, z ∈ S (H - t) → z + t * I ∈ S H := fun {z} hz =>
    ⟨by rw [im1]; linarith [hz.1], by rw [im1]; linarith [hz.2]⟩
  have hD :
    ∀ s, 0 < s → s ≤ H - t → D (Dc K ρ t) (fun z => ρ (z + t * I)) s = D K ρ (t + s) :=
    fun s s0 hs => by
    ext x; constructor
    · rintro ((h | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
      · exact .inl h
      · exact .inr ⟨z, ⟨hz.1, by linarith [hz.2]⟩, rfl⟩
      · exact
          .inr
            ⟨z + t * I, ⟨by rw [im1]; linarith [hz.1], by rw [im1]; linarith [hz.2]⟩, rfl⟩
    · rintro (h | ⟨z, hz, rfl⟩)
      · exact .inl (.inl h)
      · by_cases h : z.im ≤ t
        · exact .inl (.inr ⟨z, ⟨hz.1, h⟩, rfl⟩)
        · exact .inr ⟨z - t * I, ⟨by simp; linarith, by simp; linarith [hz.2]⟩, by simp⟩
  refine
    ⟨⟨C.isCompact_Dc t0 ht, ?_, C.cont.comp (by fun_prop) fun z hz => hm hz, fun O hO ho =>
        ?_, fun z hz => ?_, fun z hz w hw e => ?_, fun z hz h => ?_, fun s s0 hs => ?_,
        fun O ho hO => ?_⟩,
      hD⟩
  · -- connected
    have h1 := C.isConnected_D t0 ht.le
    refine h1.subset_closure D_subset_Dc ?_
    rintro x (h | ⟨z, hz, rfl⟩)
    · exact subset_closure (.inl h)
    · rcases hz.2.lt_or_eq with h | h
      · exact subset_closure (.inr ⟨z, ⟨hz.1, h⟩, rfl⟩)
      · have hz' : z ∈ S H := ⟨hz.1, by rw [h]; exact ht⟩
        have h2 : Tendsto (fun s : ℝ => ρ (z - s * I)) (𝓝[>] 0) (𝓝 (ρ z)) :=
          by
          have h3 : Tendsto (fun s : ℝ => z - s * I) (𝓝 0) (𝓝 (z - (0 : ℝ) * I)) :=
            (by fun_prop : Continuous fun s : ℝ => z - s * I).tendsto 0
          rw [ofReal_zero, zero_mul, sub_zero] at h3
          exact
            (C.cont.continuousAt ((isOpen_S H).mem_nhds hz')).tendsto.comp
              (h3.mono_left nhdsWithin_le_nhds)
        refine mem_closure_of_tendsto h2 ?_
        filter_upwards [Ioo_mem_nhdsGT t0] with s hs
        exact .inr ⟨_, ⟨by simp; linarith [hs.2], by simp; linarith [hs.1]⟩, rfl⟩
  · have h1 : IsOpen ((fun z : ℂ => z + t * I) '' O) :=
      (Homeomorph.addRight ((t : ℂ) * I)).isOpenMap O ho
    have := C.opn _ (by rintro _ ⟨z, hz, rfl⟩; exact hm (hO hz)) h1
    rwa [image_image] at this
  · rw [show z + 1 + t * I = z + t * I + 1 by ring, C.period _ (hm hz)]
  · obtain ⟨k, hk⟩ := C.inj _ (hm hz) _ (hm hw) e
    exact ⟨k, by linear_combination hk⟩
  · have := (C.mem_Dc (hm hz) ht).1 h
    rw [im1] at this; linarith [show 0 < z.im from hz.1]
  · have := hD s s0 hs.le
    rw [D] at this; rw [this]; exact C.nhd _ (by linarith) (by linarith)
  · -- the low part
    have h1 : IsOpen (S H ∩ ρ ⁻¹' O) := C.cont.isOpen_inter_preimage (isOpen_S H) ho
    set g : ℝ × ℝ → ℂ := fun x => (x.1 : ℂ) + (x.2 : ℂ) * I with hg
    have gc : Continuous g := by fun_prop
    have h2 : Icc (0 : ℝ) 1 ×ˢ ({ t } : Set ℝ) ⊆ g ⁻¹' (S H ∩ ρ ⁻¹' O) :=
      by
      rintro ⟨x, y⟩ ⟨-, hy⟩
      rw [mem_singleton_iff] at hy; subst hy
      have h3 : g (x, y) ∈ S H := ⟨by simpa [hg] using t0, by simpa [hg] using ht⟩
      exact ⟨h3, hO (.inr ⟨_, ⟨h3.1, by simp [hg]⟩, rfl⟩)⟩
    obtain ⟨U, V, -, v1, u2, v2, huv⟩ :=
      generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ)) (b := 1)) isCompact_singleton
        (h1.preimage gc) h2
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 v1 t (v2 rfl)
    refine ⟨ε, ε0, fun z hz h => ?_⟩
    have h3 : (Int.fract z.re, z.im + t) ∈ U ×ˢ V :=
      ⟨u2 ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        hε (by rw [mem_ball, Real.dist_eq, add_sub_cancel_right, abs_of_pos hz.1]; exact h)⟩
    have h4 := (huv h3).2
    have h5 : g (Int.fract z.re, z.im + t) = z + t * I + ((-⌊z.re⌋ : ℤ) : ℂ) :=
      by
      apply Complex.ext
      · have := Int.self_sub_floor z.re
        simp [hg]; linarith
      · simp [hg]
    have h6 : ρ (g (Int.fract z.re, z.im + t)) = ρ (z + t * I) := by
      rw [h5,
        per_int (f := ρ) (c := 0) (fun z hz => by rw [C.period z hz, add_zero]) (hm hz)];
      ring
    change ρ _ ∈ O at h4
    rwa [h6] at h4

/-- **the collar contains a disk of comparable size** -/
theorem ball_in (t : ℝ) (t0 : 0 < t) :
    ∃ c₀ : ℝ,
      0 < c₀ ∧
        ∀ (K : Set ℂ) (ρ : ℂ → ℂ) (H : ℝ),
          Collar K ρ H →
            DifferentiableOn ℂ ρ (S H) → t < H → ∀ a ∈ K, ball a (c₀ * diam K) ⊆ D K ρ t :=
  by
  obtain ⟨L, L1, hL⟩ := biLip (rad t) (rad_mem t).1 (rad_mem t).2
  have L0 : 0 < L := by linarith
  refine ⟨1 / (8 * L), by positivity, fun K ρ H C hd ht a ha => ?_⟩
  obtain ⟨ψ, χ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := chart_D C hd t0 ht ha
  obtain ⟨d0, a1⟩ := hL ψ h1 h2
  have hq := koebe.quarter one_pos h1 h2
  rw [h8, one_mul] at hq
  have h11 : diam K ≤ 2 * L * ‖deriv ψ 0‖ :=
    diam_le_of_forall_dist_le (by positivity) fun x hx y hy =>
      by
      have b1 := (a1 (χ x) (χ y) (h10 x hx) (h10 y hy)).1
      rw [h7 x (.inl hx), h7 y (.inl hy)] at b1
      rw [dist_eq_norm]
      have b2 : ‖χ x - χ y‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [h10 x hx, h10 y hy, (rad_mem t).2])
      calc
        _ ≤ _ := b1
        _ ≤ L * ‖deriv ψ 0‖ * 2 := by gcongr
        _ = _ := by ring
  refine (ball_subset_ball ?_).trans (hq.trans (image_subset_iff.2 h3))
  calc
    1 / (8 * L) * diam K ≤ 1 / (8 * L) * (2 * L * ‖deriv ψ 0‖) := by gcongr
    _ = _ := by field_simp; ring

/-- **the collar is contained in a disk of comparable size**, after a univalent map `g` of a
larger collar in the unit disk -/
theorem in_ball (t t₁ κ : ℝ) (t0 : 0 < t) (ht : t < t₁) (κ0 : 0 < κ) : ∃ L : ℝ, 1 ≤ L ∧ ∀ (K : Set
    ℂ) (ρ : ℂ → ℂ) (H : ℝ), Collar K ρ H → DifferentiableOn ℂ ρ (S H) → t₁ < H → D K ρ t₁ ⊆ ball 0
    1 → κ ≤ diam K → ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (D K ρ t₁) → InjOn g (D K ρ t₁) →
    ∀ a ∈ K, ∀ x ∈ D K ρ t, ‖g x - g a‖ ≤ L * diam (g '' K) := by
  have s0 : 0 < t₁ - t := by linarith
  obtain ⟨L, L1, hL⟩ := biLip (rad (t₁ - t)) (rad_mem _).1 (rad_mem _).2
  have L0 : 0 < L := by linarith
  refine ⟨L ^ 3 * 4 / κ + 1, by have : 0 < L ^ 3 * 4 / κ := by positivity
                                linarith, fun K ρ H C hd hH hD hκ g hg hi a ha x hx => ?_⟩
  obtain ⟨C₂, hC₂⟩ := collar_shift C t0 (ht.trans hH)
  have hDe : D (Dc K ρ t) (fun z => ρ (z + t * I)) (t₁ - t) = D K ρ t₁ := by rw [hC₂ _ s0 (by
      linarith), add_sub_cancel]
  have hd₂ : DifferentiableOn ℂ (fun z => ρ (z + t * I)) (S (H - t)) := hd.comp (by fun_prop)
      fun z hz => ⟨by simp; linarith [show 0 < z.im from hz.1], by simp; linarith [show z.im < H -
      t from hz.2]⟩
  obtain ⟨ψ, χ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := chart_D C₂ hd₂ s0 (by linarith)
      (show a ∈ Dc K ρ t from .inl ha)
  rw [hDe] at h3 h4 h5 h7
  obtain ⟨d0, a1⟩ := hL ψ h1 h2
  obtain ⟨d0', a2⟩ := hL (fun z => g (ψ z)) (hg.comp h1 h3) fun x hx y hy e => h2 hx hy (hi (h3
      hx) (h3 hy) e)
  have hK : ∀ {x}, x ∈ K → x ∈ D K ρ t₁ := fun h => .inl h
  -- `K` is not small in the chart
  have dψ : ‖deriv ψ 0‖ ≤ 2 := by
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ)) (R :=
        1 / 2) (C := 1) (f := ψ) (by norm_num) (DifferentiableOn.diffContOnCl (h1.mono
        (by rw [closure_ball _ (by norm_num)]; exact closedBall_subset_ball (by norm_num))))
      fun z hz => (mem_ball1.1 (hD (h3 (sphere_subset_closedBall.trans (closedBall_subset_ball (by
          norm_num)) hz)))).le
    norm_num at this; exact this
  obtain ⟨y, hy, y', hy', hyy⟩ : ∃ y ∈ K, ∃ y' ∈ K, κ / 2 < ‖y - y'‖ := by
    by_contra! hcon
    have := diam_le_of_forall_dist_le (s := K) (C := κ / 2) (by positivity) fun y hy y' hy' => by
        rw [dist_eq_norm]; exact hcon y hy y' hy'
    linarith
  have b1 := (a1 (χ y) (χ y') (h10 y (.inl hy)) (h10 y' (.inl hy'))).1
  rw [h7 y (hK hy), h7 y' (hK hy')] at b1
  have b2 := (a2 (χ y) (χ y') (h10 y (.inl hy)) (h10 y' (.inl hy'))).2
  have xD : x ∈ D K ρ t₁ := D_mono ht.le hx
  have b3 := (a2 (χ x) (χ a) (h10 x (D_subset_Dc hx)) (h10 a (.inl ha))).1
  simp only [h7 y (hK hy), h7 y' (hK hy'), h7 x xD, h7 a (hK ha)] at b2 b3
  have hb : Bornology.IsBounded (g '' K) := (C.compact.image_of_continuousOn (hg.continuousOn.mono
      fun x hx => hK hx)).isBounded
  have b4 : ‖g y - g y'‖ ≤ diam (g '' K) := by
    rw [← dist_eq_norm]
    exact dist_le_diam_of_mem hb (mem_image_of_mem g hy) (mem_image_of_mem g hy')
  have b5 : ‖χ x - χ a‖ ≤ 1 := by rw [h9, sub_zero]; exact (mem_ball1.1 (h5 xD)).le
  set A := ‖deriv (fun z => g (ψ z)) 0‖ with hA
  set e := ‖χ y - χ y'‖ with he
  have e0 : κ ≤ 4 * L * e := by
    have : L * ‖deriv ψ 0‖ * e ≤ L * 2 * e := by gcongr
    linarith
  have c1 : A * κ ≤ 4 * L ^ 2 * diam (g '' K) := by
    calc A * κ ≤ A * (4 * L * e) := by gcongr
      _ = 4 * L * (A * e) := by ring
      _ ≤ 4 * L * (L * diam (g '' K)) := by exact mul_le_mul_of_nonneg_left (b2.trans
          (mul_le_mul_of_nonneg_left b4 L0.le)) (by positivity)
      _ = _ := by ring
  have c2 : A ≤ 4 * L ^ 2 * diam (g '' K) / κ := by rw [le_div_iff₀ κ0]; exact c1
  calc ‖g x - g a‖ ≤ L * A * ‖χ x - χ a‖ := b3
    _ ≤ L * A * 1 := by gcongr
    _ ≤ L * (4 * L ^ 2 * diam (g '' K) / κ) * 1 := by gcongr
    _ = L ^ 3 * 4 / κ * diam (g '' K) := by ring
    _ ≤ _ := by have := diam_nonneg (s := g '' K); nlinarith

end MLC.Pt
