/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.RegularTilings.Isometries
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The isometries of the tiling `{p, q}`: symbols with ideal vertices

For `q = 0` the tiling `{p, q}` has no vertices in the space, and the isometries which preserve it
are found in another way than in `LeanPool.RegularTilings.Isometries`.

* For `3 ≤ p` finite, the centre of a face replaces the vertex: it is the point of the triangle the
  farthest from the edges. This is `exists_eq_act_of_centred` with `hyp_isCentred`.
* For `p = 0`, an isometry which preserves an edge acts on it by a translation or by a symmetry. The
  distance to the other edges tends to `0` at the two ends of the edge, so that the translation is
  trivial. This is `exists_eq_act_of_infinite`.

The remaining symbol `{2, 0}` is an exception: see `LeanPool.RegularTilings.Symmetries`.
-/

@[expose] public section

namespace LeanPool.RegularTilings

open Real Topology MirrorSystem

variable {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} {W : Type*} [Group W]
  (cs : CoxeterSystem (schlafliMatrix hp hq) W) {X : Type*} [MetricSpace X]
  {S : MirrorSystem (schlafliMatrix hp hq) X}

/-! ### The symbols `{p, ∞}`, `3 ≤ p` -/

/-- An isometry which preserves the tiling and sends a point of the base face into it preserves
the base face. -/
theorem image_baseFace_eq (hS : S.IsTame) [ProperSpace X] (hc : HasCells cs S)
    {φ : X ≃ᵢ X} (hφ : φ ∈ isometries cs S) {x : X} (hx : x ∈ baseFace cs S)
    (hx' : φ x ∈ baseFace cs S) : φ '' baseFace cs S = baseFace cs S := by
  have h1 : ∀ y ∈ baseFace cs S, connectedComponentIn (edgeSet cs S)ᶜ y = baseFace cs S :=
      fun y hy => by
    have h1 : S.act cs 1 '' baseFace cs S = baseFace cs S := image_baseFace cs S (one_mem _)
    exact (hS.face_eq cs hc.isPreconnected_baseFace 1 (h1.symm ▸ hy)).trans h1
  have hF : φ '' (edgeSet cs S)ᶜ = (edgeSet cs S)ᶜ := by
    rw [Set.image_compl_eq φ.bijective, hφ.1]
  have hxF : x ∈ (edgeSet cs S)ᶜ := fun h =>
    Set.disjoint_left.1 (hS.disjoint_edgeSet_baseFace cs) h hx
  rw [← h1 x hx]
  refine (φ.toHomeomorph.image_connectedComponentIn hxF).trans ?_
  change connectedComponentIn (φ '' _) (φ x) = _
  rw [hF, h1 _ hx', h1 x hx]

/-- The properties of the triangle with an ideal vertex (`q` infinite) and a centre `c` of the face
(`p` finite, `p ≥ 3`) used to determine the isometries of the tiling; `m` is the middle of
the edge. -/
structure IsCentred (S : MirrorSystem (schlafliMatrix hp hq) X) (c m : X) : Prop where
  /-- `c` is the centre of the face. -/
  centre : c ∈ S.chamber ∧ S.f 0 c = 0 ∧ S.f 1 c = 0 ∧ 0 < S.f 2 c
  /-- `m` is the middle of the edge. -/
  middle : m ∈ S.chamber ∧ S.f 0 m = 0 ∧ S.f 2 m = 0
  /-- The other points of the triangle are nearer to the edge than `c`. -/
  far : ∀ y ∈ S.chamber, y ≠ c → ∃ k ∈ S.chamber, S.f 2 k = 0 ∧ dist y k < dist c m
  /-- `m` is the point of the edge nearest to `c`. -/
  near : ∀ k ∈ S.chamber, S.f 2 k = 0 → dist c k ≤ dist c m → k = m
  /-- Two points at the same distances from `c` and `m` are equal or exchanged by `s₀`. -/
  refl : ∀ x y, dist x c = dist y c → dist x m = dist y m → y = x ∨ y = S.r 0 x

/-- **The isometries of the tiling, for `q` infinite and `p ≥ 3` finite.** An isometry which
preserves the tiling is given by an element of the Coxeter group. -/
theorem exists_eq_act_of_centred (hS : S.IsTame) [ProperSpace X] (hc : HasCells cs S) {c m : X}
    (hcm : IsCentred S c m) {φ : X ≃ᵢ X} (hφ : φ ∈ isometries cs S) : ∃ γ, φ = S.act cs γ := by
  obtain ⟨hcC, hc0, hc1, hc2⟩ := hcm.centre
  obtain ⟨hmC, hm0, hm2⟩ := hcm.middle
  obtain ⟨γ, y, hy, hγ⟩ := hS.exists_eq_act cs (φ c)
  refine exists_eq_act_of_inv_mul cs S (g := γ) ?_
  have hψ := mul_mem (act_mem_isometries cs S γ⁻¹) hφ
  have hψy : (S.act cs γ⁻¹ * φ) c = y := by
    rw [IsometryEquiv.mul_apply, ← hγ, ← S.act_mul_apply, inv_mul_cancel, map_one,
      IsometryEquiv.coe_one, id]
  generalize S.act cs γ⁻¹ * φ = ψ at hψ hψy
  -- `ψ` fixes `c`
  have hψc : ψ c = c := by
    by_contra hne
    obtain ⟨k, hk, hk2, hlt⟩ := hcm.far y hy (hψy ▸ hne)
    have hkS : k ∈ edgeSet cs S := (mem_edgeSet_iff cs hk).2 hk2
    rw [← hψ.1] at hkS
    obtain ⟨k', ⟨δ, z, hz, hz2, rfl⟩, rfl⟩ := hkS
    rw [← hψy, ψ.dist_eq] at hlt
    have h1 : dist z c ≤ dist (S.act cs δ z) c :=
      hS.dist_le_of_mem_closure cs (hc.join.chamber_subset hS.nonempty hcC) hz δ
    rw [dist_comm, dist_comm _ c] at h1
    have h2 := hcm.near z hz (hz2 2 rfl) (h1.trans hlt.le)
    subst h2
    exact (h1.trans_lt hlt).false
  -- `ψ` sends `m` to the middle of an edge of the base face
  have hcF := mem_baseFace cs hcC hc2
  have hF := image_baseFace_eq cs hS hc hψ hcF (hψc.symm ▸ hcF)
  have hψm : ψ m ∈ closure (baseFace cs S) := by
    rw [← hF]
    refine ψ.continuous.continuousOn.image_closure ⟨m, ?_, rfl⟩
    exact closure_mono (fun z hz => mem_baseFace cs (S.interior_subset hz) (hz 2))
      (hc.join.chamber_subset hS.nonempty hmC)
  obtain ⟨g, hg, z, hz, hgz⟩ := hS.closure_star_subset _ _ hψm
  have hz2 : S.f 2 z = 0 := by
    rw [← mem_edgeSet_iff cs hz, ← act_mem_edgeSet cs (g := g), hgz, ← hψ.1]
    exact ⟨m, (mem_edgeSet_iff cs hmC).2 hm2, rfl⟩
  have hgc : S.act cs g c = c := by
    refine S.act_eq_self_of_mem_parabolic _ (cs.parabolic_mono ?_ hg)
    rintro i (rfl | rfl)
    exacts [hc0, hc1]
  have hzm : z = m := by
    refine hcm.near z hz hz2 (le_of_eq ?_)
    rw [← (S.act cs g).dist_eq, hgc, hgz]
    nth_rewrite 1 [← hψc]
    exact ψ.dist_eq c m
  subst hzm
  refine exists_eq_act_of_inv_mul cs S (g := g) ?_
  have hfix : ∀ x, S.act cs g x = ψ x → (S.act cs g⁻¹ * ψ) x = x := fun x hx => by
    rw [IsometryEquiv.mul_apply, ← hx, ← S.act_mul_apply, inv_mul_cancel, map_one,
      IsometryEquiv.coe_one, id]
  have h1 := hfix z hgz
  have h2 := hfix c (hgc.trans hψc.symm)
  generalize S.act cs g⁻¹ * ψ = χ at h1 h2
  rcases eq_one_or_eq_r hS (i := 0) (φ := χ) fun x => hcm.refl x (χ x)
    (by nth_rewrite 2 [← h2]; exact (χ.dist_eq x c).symm)
    (by nth_rewrite 2 [← h1]; exact (χ.dist_eq x z).symm) with h | h
  · exact ⟨1, by rw [h, map_one]⟩
  · exact ⟨cs.simple 0, by rw [h, S.act_simple]⟩

/-- A criterion for a point to be the image of another by the reflection `s₀`. -/
theorem eq_r_zero (S : MirrorSystem (schlafliMatrix hp hq) X) {x y : X} (h0 : S.f 0 y = -S.f 0 x)
    (h1 : S.f 1 y = S.f 1 x + coeff p * S.f 0 x) (h2 : S.f 2 y = S.f 2 x) : y = S.r 0 x := by
  refine S.ext _ _ fun i => ?_
  rw [S.f_r, two_mul_cos hp hq]
  fin_cases i
  · refine h0.trans ?_
    change -S.f 0 x = S.f 0 x + -2 * S.f 0 x
    ring
  · simpa using h1
  · simpa using h2

/-- The centre `a + i t` of the face is the point of the triangle the farthest from the edge. -/
theorem far_aux {a t : ℝ} (ha0 : 0 < a) (hs : 0 < t) (hs2 : t ^ 2 = 1 - a ^ 2)
    {y : UpperHalfPlane} (h0 : 1 ≤ y.re ^ 2 + y.im ^ 2) (h1 : y.re ≤ a) (h2 : 0 ≤ y.re)
    (hne : ¬(y.re = a ∧ y.im = t)) : ∃ k : UpperHalfPlane, k.re = 0 ∧ 1 ≤ k.im ^ 2 ∧
      cosh (dist y k) < 1 / t := by
  have hyi := y.im_pos
  have hN : 0 < y.re ^ 2 + y.im ^ 2 := by linarith
  have hr := sqrt_pos.2 hN
  have hr2 := sq_sqrt hN.le
  have hlt : (y.re ^ 2 + y.im ^ 2) * t ^ 2 < y.im ^ 2 := by
    rw [hs2]
    by_contra! hle
    have h3 : y.re ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ h2 h1 2
    have h4 : y.re ^ 2 = a ^ 2 := by nlinarith
    have h5 : y.re = a := (pow_left_inj₀ h2 ha0.le two_ne_zero).1 h4
    rw [h4] at hle h0
    have h6 : y.im ^ 2 = t ^ 2 := by
      rw [hs2]
      refine le_antisymm (le_of_mul_le_mul_left ?_ (pow_pos ha0 2)) (by linarith)
      linear_combination hle
    exact hne ⟨h5, (pow_left_inj₀ hyi.le hs.le two_ne_zero).1 h6⟩
  refine ⟨⟨⟨0, √(y.re ^ 2 + y.im ^ 2)⟩, hr⟩, rfl, h0.trans_eq hr2.symm, ?_⟩
  rw [HalfPlane.cosh_dist_eq]
  change (y.re ^ 2 + y.im ^ 2 - 2 * y.re * 0 + (0 ^ 2 + √(y.re ^ 2 + y.im ^ 2) ^ 2)) /
    (2 * y.im * √(y.re ^ 2 + y.im ^ 2)) < _
  rw [hr2, div_lt_div_iff₀ (by positivity) hs]
  have h6 : √(y.re ^ 2 + y.im ^ 2) * t < y.im := by
    refine lt_of_pow_lt_pow_left₀ 2 hyi.le ?_
    rw [mul_pow, hr2]
    exact hlt
  have h7 := mul_lt_mul_of_pos_left h6 hr
  linear_combination 2 * h7 - 2 * t * hr2

theorem near_aux {t : ℝ} (hs : 0 < t) {c k : UpperHalfPlane} (hkr : k.re = 0)
    (hc : c.re ^ 2 + c.im ^ 2 = 1) (hci : c.im = t) (h : cosh (dist c k) ≤ 1 / t) :
    k.im = 1 := by
  have hki := k.im_pos
  rw [HalfPlane.cosh_dist_eq, hkr, hc, hci, div_le_div_iff₀ (by positivity) hs] at h
  have h6 : (k.im - 1) ^ 2 * t ≤ 0 := by linear_combination h
  have h7 : (k.im - 1) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_left h6 hs) (sq_nonneg _)
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h7)

theorem refl_aux {a t : ℝ} (ha0 : 0 < a) (hs : 0 < t) {c m x y : UpperHalfPlane}
    (hcr : c.re = a) (hci : c.im = t) (hc1 : a ^ 2 + t ^ 2 = 1) (hmr : m.re = 0) (hmi : m.im = 1)
    (hc : dist x c = dist y c) (hm : dist x m = dist y m) :
    x.re * y.im = y.re * x.im ∧
      (x.re ^ 2 + x.im ^ 2 + 1) * y.im = (y.re ^ 2 + y.im ^ 2 + 1) * x.im ∧
      ((y.re ^ 2 + y.im ^ 2 - 1) * x.im = (x.re ^ 2 + x.im ^ 2 - 1) * y.im ∨
        (y.re ^ 2 + y.im ^ 2 - 1) * x.im = -((x.re ^ 2 + x.im ^ 2 - 1) * y.im)) := by
  have hx := x.im_pos
  have hy := y.im_pos
  replace hc := congrArg cosh hc
  replace hm := congrArg cosh hm
  rw [HalfPlane.cosh_dist_eq, HalfPlane.cosh_dist_eq, div_eq_div_iff (by positivity)
    (by positivity), hcr, hci, hc1] at hc
  rw [HalfPlane.cosh_dist_eq, HalfPlane.cosh_dist_eq, hmr, hmi, div_eq_div_iff (by positivity)
    (by positivity)] at hm
  have hP : (x.re ^ 2 + x.im ^ 2 + 1) * y.im = (y.re ^ 2 + y.im ^ 2 + 1) * x.im := by
    linear_combination hm / 2
  have hR : x.re * y.im = y.re * x.im := by
    have h3 : 4 * t * a * (x.re * y.im) = 4 * t * a * (y.re * x.im) := by
      linear_combination 2 * t * hP - hc
    exact mul_left_cancel₀ (by positivity) h3
  refine ⟨hR, hP, sq_eq_sq_iff_eq_or_eq_neg.1 ?_⟩
  linear_combination -((x.re ^ 2 + x.im ^ 2 + 1) * y.im + (y.re ^ 2 + y.im ^ 2 + 1) * x.im) * hP
    + 4 * (x.re * y.im + y.re * x.im) * hR

/-- The triangle with one ideal vertex. -/
theorem hyp_isCentred (hq0 : q = 0) (hp0 : p ≠ 0) (hp3 : 3 ≤ p)
    (h : 4 < coeff p ^ 2 + coeff q ^ 2) : ∃ c m, IsCentred (hypMirrors hp hq h) c m := by
  have hb : coeff q / 2 = 1 := by rw [hq0, coeff_zero]; norm_num
  have ha0 : 0 < coeff p / 2 := by linarith [one_le_coeff (Or.inr hp3)]
  have ha1 : (coeff p / 2) ^ 2 < 1 := half_coeff_sq_lt hp0 hp
  have ht : hypT p q = coeff p / 2 := by
    have := hypT_sq h
    rw [hb] at this
    exact (pow_left_inj₀ (hypT_pos h).le ha0.le two_ne_zero).1 (by linarith)
  have hf0 : ∀ z, (hypMirrors hp hq h).f 0 z = (z.re ^ 2 + z.im ^ 2 - 1) / z.im :=
    fun z => HalfPlane.eqn_zero _ _ _ z
  have hf1 : ∀ z, (hypMirrors hp hq h).f 1 z = 2 * (coeff p / 2 - z.re) / z.im := fun z => by
    refine (HalfPlane.eqn_one _ _ _ z).trans ?_
    rw [ht, hb]
    ring
  have hf2 : ∀ z, (hypMirrors hp hq h).f 2 z = 2 * z.re / z.im :=
    fun z => HalfPlane.eqn_two _ _ _ z
  have hcoeff : coeff p = 2 * (coeff p / 2) := by ring
  generalize coeff p / 2 = a at *
  have hs : 0 < √(1 - a ^ 2) := sqrt_pos.2 (by linarith)
  have hs2 : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 := sq_sqrt (by linarith)
  generalize √(1 - a ^ 2) = t at *
  let c : UpperHalfPlane := ⟨⟨a, t⟩, hs⟩
  let m : UpperHalfPlane := ⟨⟨0, 1⟩, one_pos⟩
  have hcr : c.re = a := rfl
  have hci : c.im = t := rfl
  have hmr : m.re = 0 := rfl
  have hmi : m.im = 1 := rfl
  have hcC : (hypMirrors hp hq h).f 0 c = 0 ∧ (hypMirrors hp hq h).f 1 c = 0 ∧
      0 < (hypMirrors hp hq h).f 2 c := by
    rw [hf0, hf1, hf2, hcr, hci, hs2]
    exact ⟨by rw [add_sub_cancel, sub_self, zero_div], by rw [sub_self, mul_zero, zero_div],
      by positivity⟩
  have hmC : (hypMirrors hp hq h).f 0 m = 0 ∧ 0 < (hypMirrors hp hq h).f 1 m ∧
      (hypMirrors hp hq h).f 2 m = 0 := by
    rw [hf0, hf1, hf2, hmr, hmi]
    refine ⟨by norm_num, ?_, by norm_num⟩
    rw [sub_zero, div_one]
    positivity
  have hcm : cosh (dist c m) = 1 / t := by
    rw [HalfPlane.cosh_dist_eq, hcr, hci, hmr, hmi, hs2]
    field_simp
    ring
  have hcoord : ∀ y ∈ (hypMirrors hp hq h).chamber,
      1 ≤ y.re ^ 2 + y.im ^ 2 ∧ y.re ≤ a ∧ 0 ≤ y.re := fun y hy => by
    have h0 := hy 0
    have h1 := hy 1
    have h2 := hy 2
    rw [hf0, le_div_iff₀ y.im_pos] at h0
    rw [hf1, le_div_iff₀ y.im_pos] at h1
    rw [hf2, le_div_iff₀ y.im_pos] at h2
    exact ⟨by linarith, by linarith, by linarith⟩
  have hint : ∀ y : UpperHalfPlane, 1 ≤ y.re ^ 2 + y.im ^ 2 → y.re ≤ a → 0 ≤ y.re →
      y ∈ (hypMirrors hp hq h).chamber := fun y h0 h1 h2 k => by
    have hy := y.im_pos
    fin_cases k
    · refine (div_nonneg ?_ hy.le).trans_eq (hf0 y).symm
      linarith
    · refine (div_nonneg ?_ hy.le).trans_eq (hf1 y).symm
      linarith
    · refine (div_nonneg ?_ hy.le).trans_eq (hf2 y).symm
      linarith
  refine ⟨c, m, ⟨fun k => ?_, hcC⟩, ⟨fun k => ?_, hmC.1, hmC.2.2⟩, ?_, ?_, ?_⟩
  · fin_cases k
    exacts [hcC.1.ge, hcC.2.1.ge, hcC.2.2.le]
  · fin_cases k
    exacts [hmC.1.ge, hmC.2.1.le, hmC.2.2.ge]
  · intro y hy hne
    obtain ⟨h0, h1, h2⟩ := hcoord y hy
    obtain ⟨k, hkr, hki, hlt⟩ := far_aux ha0 hs hs2 h0 h1 h2 fun h =>
      hne (UpperHalfPlane.ext (Complex.ext h.1 h.2))
    refine ⟨k, hint k ?_ (hkr.trans_le ha0.le) hkr.ge, by rw [hf2, hkr, mul_zero, zero_div], ?_⟩
    · rw [hkr]
      linarith
    · rwa [← hcm, cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at hlt
  · intro k _ hk2 hle
    have hkr : k.re = 0 := by
      rw [hf2, div_eq_zero_iff, or_iff_left k.im_pos.ne'] at hk2
      linarith
    refine UpperHalfPlane.ext (Complex.ext hkr
      (near_aux hs (c := c) hkr (by rw [hcr, hci, hs2]; ring) hci ?_))
    rwa [← hcm, cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
  · intro x y hc hm
    have hx := x.im_pos
    have hy := y.im_pos
    obtain ⟨hR, hP, h3 | h3⟩ := refl_aux ha0 hs hcr hci (by rw [hs2]; ring) hmr hmi hc hm
    · left
      have h4 : x.im = y.im := by linarith
      rw [h4] at hR
      exact UpperHalfPlane.ext (Complex.ext (mul_right_cancel₀ hy.ne' hR).symm h4.symm)
    · right
      apply eq_r_zero
      · rw [hf0, hf0, ← neg_div, div_eq_div_iff hy.ne' hx.ne']
        linarith
      · rw [hf0, hf1, hf1, hcoeff, mul_div_assoc', ← add_div, div_eq_div_iff hy.ne' hx.ne']
        linear_combination -a * h3 - a * hP + 2 * hR
      · rw [hf2, hf2, div_eq_div_iff hy.ne' hx.ne']
        linear_combination -2 * hR

/-! ### The symbol `{∞, ∞}` -/

/-- An isometry of the line is `s ↦ c + s` or `s ↦ c - s`. -/
theorem isometry_real {g : ℝ → ℝ} (hg : ∀ s t, |g s - g t| = |s - t|) :
    ∃ c d : ℝ, (d = 1 ∨ d = -1) ∧ ∀ s, g s = c + d * s := by
  have hg2 : ∀ s t, (g s - g t) ^ 2 = (s - t) ^ 2 := fun s t => by rw [← sq_abs, hg, sq_abs]
  have h1 := hg2 1 0
  have hd : g 1 - g 0 = 1 ∨ g 1 - g 0 = -1 :=
    sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)
  refine ⟨g 0, g 1 - g 0, hd, fun s => ?_⟩
  have h2 := hg2 s 0
  have h3 := hg2 s 1
  rcases hd with h | h
  · have h4 : g 1 = g 0 + 1 := by linarith
    rw [h4] at h3 ⊢
    linear_combination (h2 - h3) / 2
  · have h4 : g 1 = g 0 - 1 := by linarith
    rw [h4] at h3 ⊢
    linear_combination (h3 - h2) / 2

/-- The point `i eˢ` of the imaginary axis. -/
noncomputable def axis (s : ℝ) : UpperHalfPlane := ⟨⟨0, exp s⟩, exp_pos s⟩

theorem axis_re (s : ℝ) : (axis s).re = 0 := rfl

theorem axis_im (s : ℝ) : (axis s).im = exp s := rfl

theorem eq_axis {z : UpperHalfPlane} (hz : z.re = 0) : z = axis (log z.im) :=
  UpperHalfPlane.ext (Complex.ext hz (exp_log z.im_pos).symm)

theorem dist_axis (s t : ℝ) : dist (axis s) (axis t) = |s - t| := by
  rw [UpperHalfPlane.dist_of_re_eq (z := axis s) (w := axis t) rfl, axis_im, axis_im, log_exp,
    log_exp, Real.dist_eq]

/-- Two points at the same distances from `i` and `e i` have the same height and are equal or
symmetric. -/
theorem axis_refl {x y : UpperHalfPlane} (h0 : dist x (axis 0) = dist y (axis 0))
    (h1 : dist x (axis 1) = dist y (axis 1)) : x.im = y.im ∧ (y.re = x.re ∨ y.re = -x.re) := by
  have hx := x.im_pos
  have hy := y.im_pos
  have he := exp_pos 1
  replace h0 := congrArg cosh h0
  replace h1 := congrArg cosh h1
  rw [HalfPlane.cosh_dist_eq, HalfPlane.cosh_dist_eq, axis_re, axis_im, exp_zero,
    div_eq_div_iff (by positivity) (by positivity)] at h0
  rw [HalfPlane.cosh_dist_eq, HalfPlane.cosh_dist_eq, axis_re, axis_im,
    div_eq_div_iff (by positivity) (by positivity)] at h1
  generalize hee : exp 1 = e at *
  have h1' := mul_left_cancel₀ he.ne' (show e * ((x.re ^ 2 + x.im ^ 2 + e ^ 2) * y.im) =
    e * ((y.re ^ 2 + y.im ^ 2 + e ^ 2) * x.im) by linear_combination h1 / 2)
  have hne : e ^ 2 - 1 ≠ 0 := by
    have : 1 < e := by rw [← hee]; exact one_lt_exp_iff.2 one_pos
    nlinarith
  have h3 : x.im = y.im := mul_left_cancel₀ hne (by linear_combination h0 / 2 - h1')
  rw [h3] at h1'
  exact ⟨h3, sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith [mul_right_cancel₀ hy.ne' h1'])⟩

/-- **The isometries of the tiling, for `p` and `q` infinite.** -/
theorem exists_eq_act_of_infinite (hq0 : q = 0) (hp0 : p = 0)
    (h : 4 < coeff p ^ 2 + coeff q ^ 2) {φ : UpperHalfPlane ≃ᵢ UpperHalfPlane}
    (hφ : φ ∈ isometries cs (hypMirrors hp hq h)) :
    ∃ γ, φ = (hypMirrors hp hq h).act cs γ := by
  have hS := hypMirrors_isTame hp hq h
  have hc := hyp_hasCells cs h
  have ha : coeff p / 2 = 1 := by rw [hp0, coeff_zero]; norm_num
  have hb : coeff q / 2 = 1 := by rw [hq0, coeff_zero]; norm_num
  have ht : hypT p q = 1 := by
    have := hypT_sq h
    rw [ha, hb] at this
    exact (pow_left_inj₀ (hypT_pos h).le zero_le_one two_ne_zero).1 (by linarith)
  have hf0 : ∀ z, (hypMirrors hp hq h).f 0 z = (z.re ^ 2 + z.im ^ 2 - 1) / z.im :=
    fun z => HalfPlane.eqn_zero _ _ _ z
  have hf1 : ∀ z, (hypMirrors hp hq h).f 1 z = 2 * (1 - z.re) / z.im := fun z => by
    refine (HalfPlane.eqn_one _ _ _ z).trans ?_
    rw [ht, ha, hb]
    ring
  have hf2 : ∀ z, (hypMirrors hp hq h).f 2 z = 2 * z.re / z.im :=
    fun z => HalfPlane.eqn_two _ _ _ z
  have hcq : coeff q = 2 := by linarith
  have hcp : coeff p = 2 := by linarith
  generalize hypMirrors hp hq h = S at *
  -- the base edge is the imaginary axis
  have hE : ∀ z : UpperHalfPlane, z ∈ baseEdge cs S ↔ z.re = 0 := by
    intro z
    have hz2 : S.f 2 z = 0 ↔ z.re = 0 := by
      rw [hf2, div_eq_zero_iff, or_iff_left z.im_pos.ne', mul_eq_zero, or_iff_right two_ne_zero]
    refine ⟨fun hz => hz2.1 hz.1, fun hz => ⟨hz2.2 hz, ?_⟩⟩
    have key : ∀ y : UpperHalfPlane, y.re = 0 → 1 ≤ y.im ^ 2 →
        y ∈ S.star cs {0, 2} := fun y hy hy1 => by
      have h1 : 0 < S.f 1 y := by
        rw [hf1, hy]
        have := y.im_pos
        positivity
      refine S.mem_star_of_mem_chamber _ (fun k => ?_) fun k hk => ?_
      · fin_cases k
        · refine (div_nonneg ?_ y.im_pos.le).trans_eq (hf0 y).symm
          rw [hy]
          linarith
        · exact h1.le
        · refine Eq.ge ((hf2 y).trans ?_)
          rw [hy, mul_zero, zero_div]
      · have : k = 1 := by revert hk; revert k; decide
        rwa [this]
    rcases le_total 1 (z.im ^ 2) with h1 | h1
    · exact key z hz h1
    · have hg := cs.simple_mem_parabolic (J := {0, 2}) (i := 0) (by simp)
      rw [← S.act_mem_star_iff _ hg, S.act_simple]
      have hz' : S.f 2 (S.r 0 z) = 0 := by
        rw [S.f_r, two_mul_cos hp hq, hz2.2 hz]
        simp
      have hr : (S.r 0 z).re = 0 := by
        rw [hf2, div_eq_zero_iff, or_iff_left (S.r 0 z).im_pos.ne'] at hz'
        linarith
      refine key _ hr ?_
      have h0 : 0 ≤ S.f 0 (S.r 0 z) := by
        rw [S.f_r, (schlafliMatrix hp hq).diagonal, Nat.cast_one, div_one, cos_pi, hf0, hz]
        have h3 : (0 ^ 2 + z.im ^ 2 - 1) / z.im ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) z.im_pos.le
        linarith
      rw [hf0, hr, le_div_iff₀ (S.r 0 z).im_pos] at h0
      linarith
  -- the points of the other edges are not near `i`, but they are near the far points of the axis
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hS.isOpen_star cs {0, 2}) (axis 0)
    ((hE _).2 rfl).2
  have hfar : ∀ k ∈ edgeSet cs S, k ∉ baseEdge cs S → ε ≤ dist k (axis 0) := fun k hk hk' => by
    by_contra! hlt
    exact hk' ((hS.edgeSet_inter_star cs).le ⟨hk, hball hlt⟩)
  have hr0 : ∀ s, S.r 0 (axis s) = axis (-s) := fun s => by
    symm
    have hu := exp_pos s
    apply eq_r_zero
    · rw [hf0, hf0, axis_re, axis_re, axis_im, axis_im, exp_neg]
      field_simp
      ring
    · rw [hf0, hf1, hf1, axis_re, axis_re, axis_im, axis_im, exp_neg, hcp]
      field_simp
      ring
    · rw [hf2, hf2, axis_re, axis_re, mul_zero, zero_div, zero_div]
  have hnear : ∃ R : ℝ, ∀ s, R < s → ∃ k ∈ edgeSet cs S, k ∉ baseEdge cs S ∧
      dist k (axis s) < ε := by
    have hC : 0 < cosh ε - 1 := sub_pos.2 (one_lt_cosh.2 hε.ne')
    refine ⟨max 0 (log (2 / (cosh ε - 1))), fun s hs => ?_⟩
    obtain ⟨h0, h1⟩ := max_lt_iff.1 hs
    rw [log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hC] at h1
    have hu1 : 1 < exp s := one_lt_exp_iff.2 h0
    have hu := exp_pos s
    let k : UpperHalfPlane := ⟨⟨2, exp s⟩, hu⟩
    have hkr : k.re = 2 := rfl
    have hki : k.im = exp s := rfl
    have hk : S.r 1 (axis s) = k := by
      refine S.ext _ _ fun i => ?_
      rw [S.f_r, two_mul_cos hp hq, hf1, axis_re, axis_im]
      fin_cases i
      · change S.f 0 (axis s) + coeff p * _ = S.f 0 k
        rw [hf0, hf0, axis_re, axis_im, hkr, hki, hcp]
        ring
      · change S.f 1 (axis s) + -2 * _ = S.f 1 k
        rw [hf1, hf1, axis_re, axis_im, hkr, hki]
        ring
      · change S.f 2 (axis s) + coeff q * _ = S.f 2 k
        rw [hf2, hf2, axis_re, axis_im, hkr, hki, hcq]
        ring
    refine ⟨k, ?_, fun hkE => two_ne_zero ((hkr.symm.trans ((hE k).1 hkE))), ?_⟩
    · rw [← hk, ← S.act_simple cs, act_mem_edgeSet]
      exact ((hS.edgeSet_inter_star cs).ge ((hE _).2 rfl)).1
    · have h5 : cosh (dist k (axis s)) < cosh ε := by
        rw [HalfPlane.cosh_dist_eq, axis_re, axis_im, hkr, hki, div_lt_iff₀ (by positivity)]
        have h6 := mul_lt_mul_of_pos_left hu1 (mul_pos hu hC)
        nlinarith
      rwa [cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hε] at h5
  have hE0 : S.r 0 '' baseEdge cs S = baseEdge cs S := by
    rw [← S.act_simple cs]
    exact image_baseEdge cs S (cs.simple_mem_parabolic (by simp))
  -- an isometry which preserves the axis and acts on it by a translation fixes its points
  have key : ∀ (ψ : UpperHalfPlane ≃ᵢ UpperHalfPlane) (c : ℝ), ψ ∈ isometries cs S →
      ψ '' baseEdge cs S = baseEdge cs S → (∀ s, ψ (axis s) = axis (c + s)) → c ≤ 0 := by
    intro ψ c hψ hψE hc
    by_contra! hpos
    obtain ⟨R, hR⟩ := hnear
    obtain ⟨n, hn⟩ := exists_nat_gt (R / c)
    have hiter : ∀ n : ℕ, ψ ^ n ∈ isometries cs S ∧ (ψ ^ n) '' baseEdge cs S = baseEdge cs S ∧
        (ψ ^ n) (axis 0) = axis (n * c) := by
      intro n
      induction n with
      | zero => simp [one_mem]
      | succ n ih =>
        obtain ⟨i1, i2, i3⟩ := ih
        rw [pow_succ']
        refine ⟨mul_mem hψ i1, ?_, ?_⟩
        · rw [IsometryEquiv.coe_mul, Set.image_comp, i2, hψE]
        · rw [IsometryEquiv.mul_apply, i3, hc]
          congr 1
          push_cast
          ring
    obtain ⟨i1, i2, i3⟩ := hiter n
    obtain ⟨k, hk, hk', hlt⟩ := hR (n * c) ((div_lt_iff₀ hpos).1 hn)
    rw [← i1.1] at hk
    obtain ⟨k, hk, rfl⟩ := hk
    rw [← i3, (ψ ^ n).dist_eq] at hlt
    exact (hfar k hk fun h => hk' (i2.le ⟨k, h, rfl⟩)).not_gt hlt
  have key2 : ∀ (ψ : UpperHalfPlane ≃ᵢ UpperHalfPlane) (c : ℝ), ψ ∈ isometries cs S →
      ψ '' baseEdge cs S = baseEdge cs S → (∀ s, ψ (axis s) = axis (c + s)) →
      ∃ γ, ψ = S.act cs γ := by
    intro ψ c hψ hψE hc
    have hinv : (ψ⁻¹ : UpperHalfPlane ≃ᵢ UpperHalfPlane) '' baseEdge cs S = baseEdge cs S := by
      conv_lhs => rw [← hψE]
      rw [← Set.image_comp, ← IsometryEquiv.coe_mul, inv_mul_cancel, IsometryEquiv.coe_one,
        Set.image_id]
    have hc0 : c = 0 := by
      refine le_antisymm (key ψ c hψ hψE hc) (neg_nonpos.1 (key ψ⁻¹ (-c)
        (inv_mem hψ) hinv fun s => ?_))
      have h1 := hc (-c + s)
      rw [add_neg_cancel_left] at h1
      rw [← h1, ← IsometryEquiv.mul_apply, inv_mul_cancel, IsometryEquiv.coe_one, id]
    have hfix : ∀ s, ψ (axis s) = axis s := fun s => by rw [hc, hc0, zero_add]
    have hx : ∀ x, ψ x = x ∨ ψ x = S.r 2 x := fun x => by
      obtain ⟨h1, h2 | h2⟩ := axis_refl (x := x) (y := ψ x)
        (by rw [← ψ.dist_eq x, hfix]) (by rw [← ψ.dist_eq x, hfix])
      · exact Or.inl (UpperHalfPlane.ext (Complex.ext h2 h1.symm))
      · right
        apply eq_r_two <;> simp only [hf0, hf1, hf2, h1, h2, hcq] <;> ring
    rcases eq_one_or_eq_r hS hx with h | h
    · exact ⟨1, by rw [h, map_one]⟩
    · exact ⟨cs.simple 2, by rw [h, S.act_simple]⟩
  obtain ⟨γ, hψ, hψE⟩ := exists_image_baseEdge_eq cs hS hc hφ
  refine exists_eq_act_of_inv_mul cs S (g := γ) ?_
  generalize S.act cs γ⁻¹ * φ = ψ at hψ hψE
  have hg : ∀ s, ψ (axis s) = axis (log (ψ (axis s)).im) := fun s =>
    eq_axis ((hE _).1 (hψE.le ⟨_, (hE _).2 rfl, rfl⟩))
  obtain ⟨c, d, hd, hcd⟩ := isometry_real (g := fun s => log (ψ (axis s)).im) fun s t => by
    rw [← dist_axis, ← hg, ← hg, ψ.dist_eq, dist_axis]
  rcases hd with rfl | rfl
  · exact key2 ψ c hψ hψE fun s => by rw [hg, hcd, one_mul]
  · obtain ⟨δ, hδ⟩ := key2 (ψ * S.r 0) c
      (mul_mem hψ (by rw [← S.act_simple cs]; exact act_mem_isometries cs S _))
      (by rw [IsometryEquiv.coe_mul, Set.image_comp, hE0, hψE])
      fun s => by rw [IsometryEquiv.mul_apply, hr0, hg, hcd, neg_one_mul, neg_neg]
    refine ⟨δ * cs.simple 0, IsometryEquiv.ext fun x => ?_⟩
    rw [map_mul, ← hδ, S.act_simple, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, r_r]

end LeanPool.RegularTilings
