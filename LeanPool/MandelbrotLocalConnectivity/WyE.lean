/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WzE
public import LeanPool.MandelbrotLocalConnectivity.Crossing

/-!
# The Wave Lemma, part E: separation in a strip

`η : S h → S h'` is a univalent map between strips with `η (z + d) = η z + 1` that takes the top
to the top. `V` is the image of the vertical line over a real point `m` at which `η` has a real
limit `m'`.

* `sides'`: the line has a left and a right side, if `η` has a limit at `m` along the line;
  `sides`: the same with the full limit. Both from `Wv.cut`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wy
open MLC.Funnel

/-- a univalent map of strips, top to top -/
structure Et (η : ℂ → ℂ) (h h' : ℝ) (d : ℕ) : Prop where
  h0 : 0 < h
  h0' : 0 < h'
  d0 : 0 < d
  hol : DifferentiableOn ℂ η (S h)
  inj : InjOn η (S h)
  maps : MapsTo η (S h) (S h')
  per : ∀ z ∈ S h, η (z + d) = η z + 1
  top : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S h, h - δ < z.im → h' - ε < (η z).im
  cov : ∃ ε > 0, ∀ w ∈ S h', h' - ε < w.im → w ∈ η '' S h
  low : ∃ ε > 0, ∃ δ > 0, ∀ z ∈ S h, z.im < δ → (η z).im ≤ h' - ε

namespace Et
variable {η : ℂ → ℂ} {h h' : ℝ} {d : ℕ} {m m' : ℝ}

/-- the image of the vertical line over `m` -/
def Vl (η : ℂ → ℂ) (h m : ℝ) : Set ℂ := (fun y : ℝ => η (m + y * I)) '' Ioo 0 h

lemma vl_mem {y : ℝ} (hy : y ∈ Ioo 0 h) : (m + y * I : ℂ) ∈ S h := by
  change 0 < (m + y * I : ℂ).im ∧ (m + y * I : ℂ).im < h
  simpa using hy

lemma vl_iff (E : Et η h h' d) {z : ℂ} (hz : z ∈ S h) : η z ∈ Vl η h m ↔ z.re = m := by
  constructor
  · rintro ⟨y, hy, e⟩
    rw [← E.inj (vl_mem hy) hz e]; simp
  · intro e
    exact ⟨z.im, hz, by simp only; rw [← e, re_add_im]⟩

/-- **The two sides of the line**, if `η` has a limit at `m` along the line only. -/
theorem sides' (E : Et η h h' d)
    (hm : Tendsto (fun y : ℝ => η (m + y * I)) (𝓝[>] 0) (𝓝 (m' : ℂ))) {x' y' : ℝ}
    (hx : x' < m') (hy : m' < y') :
    ∃ A : Set ℂ,
      IsOpen A ∧
        IsOpen ((S h' \ Vl η h m) \ A) ∧
          (∀ᶠ w in 𝓝[S h'] (x' : ℂ), w ∈ A) ∧
            (∀ᶠ w in 𝓝[S h'] (y' : ℂ), w ∈ (S h' \ Vl η h m) \ A) ∧
              (∀ z ∈ S h, z.re < m → η z ∈ A) ∧
                ∀ z ∈ S h, m < z.re → η z ∈ (S h' \ Vl η h m) \ A :=
  by
  have low : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo 0 h := Ioo_mem_nhdsGT E.h0
  have hd : (0 : ℝ) < d := by exact_mod_cast E.d0
  obtain ⟨A, B, X, a5, a6⟩ :=
    Sides.cut E.h0 (C := fun y : ℝ => η (m + y * I))
      (E.hol.continuousOn.comp (by fun_prop) fun y hy => vl_mem hy)
      (fun y hy => E.maps (vl_mem hy)) hm
      (Metric.tendsto_nhds.2 fun ε hε =>
        by
        obtain ⟨δ, h1, h2⟩ := E.top ε hε
        filter_upwards [Ioo_mem_nhdsLT
            (show max 0 (h - δ) < h from max_lt E.h0 (by linarith))] with
          y hy
        have h3 : y ∈ Ioo 0 h := ⟨(le_max_left _ _).trans_lt hy.1, hy.2⟩
        have h4 :=
          h2 _ (vl_mem (m := m) h3) (by simpa using (le_max_right _ _).trans_lt hy.1)
        rw [Real.dist_eq, abs_lt];
        constructor <;> linarith [(E.maps (vl_mem (m := m) h3)).2])
  have eB : (S h' \ Vl η h m) \ A = B := by
    rw [show S h' \ Vl η h m = A ∪ B from X.cover.symm, union_sdiff_left,
      X.disj.symm.sdiff_eq_left]
  have off : ∀ z ∈ S h, z.re ≠ m → η z ∈ S h' \ Vl η h m := fun z hz hne =>
    ⟨E.maps hz, by rintro ⟨y, hy, e⟩; exact hne (by rw [← E.inj (vl_mem hy) hz e]; simp)⟩
      -- the lines `Re z = m ∓ d` come to the real points `m' ∓ 1`
  have near :
    ∀ k : ℝ,
      (k = -1 ∨ k = 1) →
        Tendsto (fun y : ℝ => η ((m + k * d : ℝ) + y * I)) (𝓝[>] 0)
          (𝓝[S h'] ((m' + k : ℝ) : ℂ)) :=
    fun k hk =>
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, low.mono fun y hy => E.maps (vl_mem hy)⟩
    rw [ofReal_add m' k]; refine (hm.add_const (k : ℂ)).congr' (low.mono fun y hy => ?_)
    rcases hk with rfl | rfl
    · have := E.per _ (vl_mem (m := m + (-1) * d) hy)
      rw [show ((m + (-1) * d : ℝ) : ℂ) + y * I + d = m + y * I by push_cast; ring] at this
      rw [this]; push_cast; ring
    · have := E.per _ (vl_mem (m := m) hy)
      rw [ofReal_one, ← this]; push_cast; ring_nf
  have side :
    ∀ {T : Set ℂ},
      IsPreconnected (T ∩ S h) →
        (∀ z ∈ T, z.re ≠ m) →
          IsPreconnected (η '' (T ∩ S h)) ∧ η '' (T ∩ S h) ⊆ S h' \ Vl η h m :=
    fun hT hne =>
    ⟨hT.image _ (E.hol.continuousOn.mono inter_subset_right),
      by rintro _ ⟨z, hz, rfl⟩; exact off z hz.2 (hne z hz.1)⟩
  obtain ⟨l1, l2⟩ :=
    side (T := {z | z.re < m})
      ((convex_halfSpace_re_lt m).inter (CoverFacts.convex_S h)).isPreconnected fun z hz =>
      ne_of_lt hz
  obtain ⟨r1, r2⟩ :=
    side (T := {z | m < z.re})
      ((convex_halfSpace_re_gt m).inter (CoverFacts.convex_S h)).isPreconnected fun z hz =>
      ne_of_gt hz
  have hl :=
    X.stays_near (a5 (m' + -1) (by linarith)) l1 l2 (near (-1) (.inl rfl))
      (low.mono fun y hy => ⟨_, ⟨by simp [hd], vl_mem hy⟩, rfl⟩)
  have hr :=
    X.symm.stays_near (a6 (m' + 1) (by linarith)) r1 r2 (near 1 (.inr rfl))
      (low.mono fun y hy => ⟨_, ⟨by simp [hd], vl_mem hy⟩, rfl⟩)
  refine ⟨A, X.opnl, ?_⟩
  rw [eB]
  exact
    ⟨X.opnr, a5 x' hx, a6 y' hy, fun z hz hzm => hl ⟨z, ⟨hzm, hz⟩, rfl⟩, fun z hz hzm =>
      hr ⟨z, ⟨hzm, hz⟩, rfl⟩⟩

/-- **The two sides of the line.** -/
theorem sides (E : Et η h h' d) (hm : Tendsto η (𝓝[S h] (m : ℂ)) (𝓝 (m' : ℂ))) {x' y' : ℝ}
    (hx : x' < m') (hy : m' < y') :
    ∃ A : Set ℂ,
      IsOpen A ∧
        IsOpen ((S h' \ Vl η h m) \ A) ∧
          (∀ᶠ w in 𝓝[S h'] (x' : ℂ), w ∈ A) ∧
            (∀ᶠ w in 𝓝[S h'] (y' : ℂ), w ∈ (S h' \ Vl η h m) \ A) ∧
              (∀ z ∈ S h, z.re < m → η z ∈ A) ∧
                ∀ z ∈ S h, m < z.re → η z ∈ (S h' \ Vl η h m) \ A :=
  sides' E
    (hm.comp
      (tendsto_nhdsWithin_iff.2
        ⟨((by fun_prop : Continuous fun y : ℝ => (m + y * I : ℂ)).tendsto' 0 _
                (by simp)).mono_left
            nhdsWithin_le_nhds,
          (Ioo_mem_nhdsGT E.h0 : _ ∈ 𝓝[>] (0 : ℝ)) |> fun h =>
            Filter.mem_of_superset h fun _ hy => vl_mem hy⟩))
    hx hy

end Et

end MLC.Wy
