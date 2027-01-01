/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.FullDifference
public import LeanPool.KalaiD5.Rigidity.AntipodalSectors

/-!
# Strictly antipodal pairs inside one base of a Cayley hull

`R` and `T` are polytopes with `T ≠ ∅`, and `ψ` is a functional with `ψ = a` on `R` and `ψ = b` on
`T`, `a ≠ b`. Put `P = conv (R ∪ T)`, `D_R = R - R`, `D_T = T - T` and `D = conv (D_R ∪ D_T)`.

* `isStrictlyAntipodal_convexHull_union_iff`: for `x, y ∈ R`,
  `(x, y)` is an ordered strictly antipodal pair of `P` iff `x - y ∈ V(D)` and `x - y ∉ D_T`.
  Forward, the functional `ℓ` of the pair is maximal on `D_R ∪ D_T` only at `x - y`, so the
  level-set argument (`mem_convexHull_level`) gives `D^ℓ = {x - y}`. Backward, a functional `ℓ`
  with `D^ℓ = {x - y}` (`IsFaceOf.exists_eq_argmax`) has strictly smaller width on `T` than on `R`,
  and `λ = ℓ + c ψ`, with the free height coefficient `c` putting `T` strictly between the two
  extremes, exposes `{x}` and, negated, `{y}` in `P`.
* `natCard_isStrictlyAntipodal_convexHull_union`:
  `(x, y) ↦ x - y` is a bijection from the ordered strictly antipodal pairs of `P` in `R × R` onto
  `V(D) \ D_T`. Injectivity is the uniqueness of the decomposition of a vertex of `D_R`
  (`PolytopeSet.eq_and_eq_of_mem_extremePoints_sub_self`); surjectivity uses
  `extremePoints_convexHull_subset`.
* `ncard_eq_two_mul_ncard_image_pair_neg`: a finite `S` with
  `-S = S` and `0 ∉ S` has `|S| = 2 |{{z, -z} : z ∈ S}|`, through a transversal of `z ↦ -z`
  (`exists_transversal_of_involutive`, `ncard_eq_two_mul_of_transversal`).

Everything holds in an arbitrary real vector space; nothing refers to dimension five.
-/

@[expose] public section

open Set Module
open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### The antipodal pair count -/

/-- A finite set `S` with `-S = S` and `0 ∉ S` has twice as many points as antipodal pairs
`{z, -z}`: `z ↦ {z, -z}` is injective on a transversal of
`z ↦ -z`, and its image is the set of all pairs. -/
theorem ncard_eq_two_mul_ncard_image_pair_neg {S : Set E} (hS : S.Finite)
    (hneg : ∀ z ∈ S, -z ∈ S) (h0 : (0 : E) ∉ S) :
    S.ncard = 2 * ((fun z : E ↦ ({z, -z} : Set E)) '' S).ncard := by
  -- `z ↦ -z` has no fixed point in `S`, since `-z = z` forces `2 • z = 0`
  have hfix : ∀ z ∈ S, -z ≠ z := fun z hz hzz ↦ by
    have h2 : (2 : ℝ) • z = 0 := by
      rw [two_smul]
      nth_rw 1 [← hzz]
      exact neg_add_cancel z
    exact h0 ((smul_eq_zero.1 h2).resolve_left two_ne_zero ▸ hz)
  obtain ⟨H, hHS, hH, hcov⟩ := exists_transversal_of_involutive (σ := (Neg.neg : E → E))
    neg_neg hneg hfix
  rw [ncard_eq_two_mul_of_transversal (σ := (Neg.neg : E → E)) neg_neg hS hHS hneg hH hcov]
  have himage : (fun z : E ↦ ({z, -z} : Set E)) '' S = (fun z : E ↦ ({z, -z} : Set E)) '' H := by
    refine Subset.antisymm ?_ (image_mono hHS)
    rintro _ ⟨z, hz, rfl⟩
    rcases hcov z hz with h | h
    · exact ⟨z, h, rfl⟩
    · exact ⟨-z, h, by simp only [neg_neg]; exact pair_comm _ _⟩
  rw [himage, InjOn.ncard_image]
  intro z hz z' hz' hzz'
  have hz'z : z' ∈ ({z, -z} : Set E) := by
    rw [show ({z, -z} : Set E) = {z', -z'} from hzz']
    exact mem_insert z' _
  rcases hz'z with h | h
  · exact h.symm
  · exact absurd (h ▸ hz') (hH z hz)

/-! ### The level-set step -/

/-- If `ℓ ≤ ℓ x` on `S`, with equality only at `x ∈ S`, then `{x}` is the face of `conv S` where
`ℓ` is maximal (the level-set argument, `mem_convexHull_level`). -/
private theorem argmax_convexHull_eq_singleton {S : Set E} {ℓ : Module.Dual ℝ E} {x : E}
    (hx : x ∈ S) (hle : ∀ s ∈ S, ℓ s ≤ ℓ x) (heq : ∀ s ∈ S, ℓ s = ℓ x → s = x) :
    {p ∈ convexHull ℝ S | ∀ q ∈ convexHull ℝ S, ℓ q ≤ ℓ p} = {x} := by
  have hbound : ∀ q ∈ convexHull ℝ S, ℓ q ≤ ℓ x := fun q hq ↦
    convexHull_min (show S ⊆ {z | ℓ z ≤ ℓ x} from hle) (convex_halfSpace_le ℓ.isLinear _) hq
  refine eq_singleton_iff_unique_mem.2 ⟨⟨subset_convexHull ℝ S hx, hbound⟩, fun p hp ↦ ?_⟩
  have hpx : ℓ p = ℓ x := le_antisymm (hbound p hp.1) (hp.2 x (subset_convexHull ℝ S hx))
  have hsub : {s ∈ S | ℓ s = ℓ x} ⊆ {x} := fun s hs ↦ heq s hs.1 hs.2
  simpa only [convexHull_singleton, mem_singleton_iff] using
    convexHull_mono hsub (mem_convexHull_level hle hp.1 hpx)

/-- The minimum form of `argmax_convexHull_eq_singleton`: if `ℓ y ≤ ℓ` on `S`, with equality only
at `y ∈ S`, then `{y}` is the face of `conv S` where `ℓ` is minimal. -/
private theorem argmin_convexHull_eq_singleton {S : Set E} {ℓ : Module.Dual ℝ E} {y : E}
    (hy : y ∈ S) (hle : ∀ s ∈ S, ℓ y ≤ ℓ s) (heq : ∀ s ∈ S, ℓ s = ℓ y → s = y) :
    {p ∈ convexHull ℝ S | ∀ q ∈ convexHull ℝ S, ℓ p ≤ ℓ q} = {y} := by
  have h := argmax_convexHull_eq_singleton (ℓ := -ℓ) hy
    (fun s hs ↦ by simpa only [LinearMap.neg_apply, neg_le_neg_iff] using hle s hs)
    (fun s hs hs' ↦ heq s hs (by simpa only [LinearMap.neg_apply, neg_inj] using hs'))
  simpa only [LinearMap.neg_apply, neg_le_neg_iff] using h

/-- The convex hull of the union of two polytopes is a polytope. -/
private theorem PolytopeSet.convexHull_union {A B : Set E} (hA : PolytopeSet A)
    (hB : PolytopeSet B) : PolytopeSet (convexHull ℝ (A ∪ B)) := by
  classical
  obtain ⟨SA, rfl⟩ := hA
  obtain ⟨SB, rfl⟩ := hB
  exact ⟨SA ∪ SB, by rw [convexHull_convexHull_union_left, convexHull_convexHull_union_right,
    Finset.coe_union]⟩

/-! ### Strictly antipodal pairs inside one base -/

section Cayley

variable {R T : Set E} {ψ : Module.Dual ℝ E} {a b : ℝ}

/-- Let `P^ℓ = {x}` and `P^(-ℓ) = {y}`. If points `u, v ∈ P` have `ℓ (x - y) ≤ ℓ (u - v)`, then
`u = x` and `v = y`: since `ℓ u ≤ ℓ x` and `ℓ y ≤ ℓ v`, both are equalities. -/
private theorem eq_and_eq_of_le_sub {P : Set E} {ℓ : Module.Dual ℝ E} {x y u v : E}
    (hx : {p ∈ P | ∀ q ∈ P, ℓ q ≤ ℓ p} = {x}) (hy : {p ∈ P | ∀ q ∈ P, ℓ p ≤ ℓ q} = {y})
    (hu : u ∈ P) (hv : v ∈ P) (h : ℓ (x - y) ≤ ℓ (u - v)) : u = x ∧ v = y := by
  have hxm : x ∈ {p ∈ P | ∀ q ∈ P, ℓ q ≤ ℓ p} := hx ▸ mem_singleton x
  have hym : y ∈ {p ∈ P | ∀ q ∈ P, ℓ p ≤ ℓ q} := hy ▸ mem_singleton y
  have hux := hxm.2 u hu
  have hvy := hym.2 v hv
  simp only [map_sub] at h
  refine ⟨?_, ?_⟩
  · have : u ∈ {p ∈ P | ∀ q ∈ P, ℓ q ≤ ℓ p} := ⟨hu, fun q hq ↦ (hxm.2 q hq).trans (by linarith)⟩
    rw [hx] at this
    exact this
  · have : v ∈ {p ∈ P | ∀ q ∈ P, ℓ p ≤ ℓ q} := ⟨hv, fun q hq ↦ (by linarith : ℓ v ≤ ℓ y).trans
      (hym.2 q hq)⟩
    rw [hy] at this
    exact this

/-- Part (a), "only if": the difference of an ordered strictly antipodal pair
of `P = conv (R ∪ T)` inside `R` is a vertex of `D = conv (D_R ∪ D_T)` outside `D_T`. -/
private theorem mem_extremePoints_of_isStrictlyAntipodal (hab : a ≠ b) (hψR : ∀ x ∈ R, ψ x = a)
    (hψT : ∀ x ∈ T, ψ x = b) {x y : E} (hx : x ∈ R) (hy : y ∈ R)
    (h : IsStrictlyAntipodal (convexHull ℝ (R ∪ T)) x y) :
    x - y ∈ extremePoints ℝ (convexHull ℝ ((R - R) ∪ (T - T))) ∧ x - y ∉ T - T := by
  obtain ⟨-, ℓ, hℓx, hℓy⟩ := h
  have hP : ∀ {u}, u ∈ R ∪ T → u ∈ convexHull ℝ (R ∪ T) := fun hu ↦ subset_convexHull ℝ _ hu
  have hRT : ∀ {u}, u ∈ R → u ∈ T → False := fun hu hu' ↦ hab ((hψR _ hu).symm.trans (hψT _ hu'))
  -- `ℓ ≤ ℓ (x - y)` on `D_R ∪ D_T`, with equality only at `x - y`
  have hle : ∀ s ∈ (R - R) ∪ (T - T), ℓ s ≤ ℓ (x - y) ∧ (ℓ s = ℓ (x - y) → s = x - y) := by
    have key : ∀ u v, u ∈ R ∪ T → v ∈ R ∪ T →
        ℓ (u - v) ≤ ℓ (x - y) ∧ (ℓ (u - v) = ℓ (x - y) → u = x ∧ v = y) := by
      intro u v hu hv
      refine ⟨le_of_not_gt fun hlt ↦ ?_, fun heq ↦ eq_and_eq_of_le_sub hℓx hℓy (hP hu) (hP hv)
        heq.ge⟩
      obtain ⟨rfl, rfl⟩ := eq_and_eq_of_le_sub hℓx hℓy (hP hu) (hP hv) hlt.le
      exact lt_irrefl _ hlt
    rintro s (⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, v, hv, rfl⟩)
    · obtain ⟨h₁, h₂⟩ := key u v (Or.inl hu) (Or.inl hv)
      exact ⟨h₁, fun h ↦ by obtain ⟨rfl, rfl⟩ := h₂ h; rfl⟩
    · obtain ⟨h₁, h₂⟩ := key u v (Or.inr hu) (Or.inr hv)
      exact ⟨h₁, fun h ↦ by obtain ⟨rfl, rfl⟩ := h₂ h; rfl⟩
  have hz : x - y ∈ (R - R) ∪ (T - T) := Or.inl (sub_mem_sub hx hy)
  refine ⟨?_, ?_⟩
  · have hface := argmax_convexHull_eq_singleton hz (fun s hs ↦ (hle s hs).1)
      fun s hs ↦ (hle s hs).2
    have hF := isFaceOf_argmax (convex_convexHull ℝ ((R - R) ∪ (T - T))) ℓ
    rw [hface] at hF
    exact isExtreme_singleton.1 hF.isExtreme
  · rintro ⟨u, hu, v, hv, huv⟩
    obtain ⟨hux, -⟩ := eq_and_eq_of_le_sub hℓx hℓy (hP (Or.inr hu)) (hP (Or.inr hv))
      (congrArg ℓ huv).ge
    exact hRT hx (hux ▸ hu)

/-- Part (a), "if": if `x - y` is a vertex of `D` outside `D_T`, then `(x, y)`
is an ordered strictly antipodal pair of `P`, with the functional `λ = ℓ + c ψ`, where
`D^ℓ = {x - y}` and the height coefficient `c` puts the whole base `T` strictly between the two
extremes. -/
private theorem isStrictlyAntipodal_of_mem_extremePoints (hR : PolytopeSet R) (hT : PolytopeSet T)
    (hTne : T.Nonempty) (hab : a ≠ b) (hψR : ∀ x ∈ R, ψ x = a) (hψT : ∀ x ∈ T, ψ x = b) {x y : E}
    (hx : x ∈ R) (hy : y ∈ R)
    (hz : x - y ∈ extremePoints ℝ (convexHull ℝ ((R - R) ∪ (T - T)))) (hzT : x - y ∉ T - T) :
    IsStrictlyAntipodal (convexHull ℝ (R ∪ T)) x y := by
  set D := convexHull ℝ ((R - R) ∪ (T - T))
  have hD : PolytopeSet D := PolytopeSet.convexHull_union (hR.sub hR) (hT.sub hT)
  obtain ⟨ℓ, hℓ⟩ := IsFaceOf.exists_eq_argmax hD ⟨convex_singleton _, isExtreme_singleton.2 hz⟩
    (singleton_nonempty _)
  have hzm : x - y ∈ {p ∈ D | ∀ q ∈ D, ℓ q ≤ ℓ p} := hℓ ▸ mem_singleton _
  -- `ℓ ≤ ℓ (x - y)` on `D`, with equality only at `x - y`
  have hmax : ∀ w ∈ D, ℓ w ≤ ℓ (x - y) := hzm.2
  have heq : ∀ w ∈ D, ℓ w = ℓ (x - y) → w = x - y := fun w hw hw' ↦ by
    have : w ∈ {p ∈ D | ∀ q ∈ D, ℓ q ≤ ℓ p} := ⟨hw, fun q hq ↦ hw' ▸ hmax q hq⟩
    rwa [← hℓ] at this
  have hRD : ∀ {u v}, u ∈ R → v ∈ R → u - v ∈ D := fun hu hv ↦
    subset_convexHull ℝ _ (Or.inl (sub_mem_sub hu hv))
  have hTD : ∀ {u v}, u ∈ T → v ∈ T → u - v ∈ D := fun hu hv ↦
    subset_convexHull ℝ _ (Or.inr (sub_mem_sub hu hv))
  -- `x` is the only maximizer of `ℓ` on `R`, `y` the only minimizer
  have hRx : ∀ u ∈ R, ℓ u ≤ ℓ x := fun u hu ↦ by
    have := hmax _ (hRD hu hy); simp only [map_sub] at this; linarith
  have hRx' : ∀ u ∈ R, ℓ u = ℓ x → u = x := fun u hu hu' ↦
    sub_left_injective (heq _ (hRD hu hy) (by simp only [map_sub, hu']))
  have hRy : ∀ v ∈ R, ℓ y ≤ ℓ v := fun v hv ↦ by
    have := hmax _ (hRD hx hv); simp only [map_sub] at this; linarith
  have hRy' : ∀ v ∈ R, ℓ v = ℓ y → v = y := fun v hv hv' ↦
    sub_right_injective (heq _ (hRD hx hv) (by simp only [map_sub, hv']))
  -- the width of `ℓ` on `T` is smaller than on `R`
  have hTlt : ∀ u ∈ T, ∀ v ∈ T, ℓ u - ℓ v < ℓ x - ℓ y := fun u hu v hv ↦ by
    have hne : u - v ≠ x - y := fun h ↦ hzT ⟨u, hu, v, hv, h⟩
    have := lt_of_le_of_ne (hmax _ (hTD hu hv)) fun h ↦ hne (heq _ (hTD hu hv) h)
    simpa only [map_sub] using this
  obtain ⟨u₀, hu₀, hu₀max⟩ := hT.argmax_nonempty hTne ℓ
  obtain ⟨v₀, hv₀, hv₀min⟩ := hT.argmax_nonempty hTne (-ℓ)
  simp only [LinearMap.neg_apply, neg_le_neg_iff] at hv₀min
  have hw := hTlt u₀ hu₀ v₀ hv₀
  -- the height coefficient: `c a - c b = σ`, the midpoint of `m₁ = ℓ u₀ - ℓ x < m₂ = ℓ v₀ - ℓ y`
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, 2 * σ = (ℓ u₀ - ℓ x) + (ℓ v₀ - ℓ y) :=
    ⟨_, mul_div_cancel₀ _ two_ne_zero⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c * a - c * b = σ :=
    ⟨σ / (a - b), by rw [← mul_sub]; exact div_mul_cancel₀ σ hab'⟩
  set lam : Module.Dual ℝ E := ℓ + c • ψ
  have hlamR : ∀ u ∈ R, lam u = ℓ u + c * a := fun u hu ↦ by
    simp only [lam, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hψR u hu]
  have hlamT : ∀ t ∈ T, lam t = ℓ t + c * b := fun t ht ↦ by
    simp only [lam, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hψT t ht]
  refine ⟨fun hxy ↦ hzT ⟨u₀, hu₀, u₀, hu₀, by simp [hxy]⟩, lam, ?_, ?_⟩
  · refine argmax_convexHull_eq_singleton (Or.inl hx) (fun s hs ↦ ?_) fun s hs hs' ↦ ?_
    · rcases hs with hs | hs
      · rw [hlamR s hs, hlamR x hx]; linarith [hRx s hs]
      · rw [hlamT s hs, hlamR x hx]; linarith [hu₀max s hs]
    · rcases hs with hs | hs
      · rw [hlamR s hs, hlamR x hx] at hs'; exact hRx' s hs (by linarith)
      · rw [hlamT s hs, hlamR x hx] at hs'; linarith [hu₀max s hs]
  · refine argmin_convexHull_eq_singleton (Or.inl hy) (fun s hs ↦ ?_) fun s hs hs' ↦ ?_
    · rcases hs with hs | hs
      · rw [hlamR s hs, hlamR y hy]; linarith [hRy s hs]
      · rw [hlamT s hs, hlamR y hy]; linarith [hv₀min s hs]
    · rcases hs with hs | hs
      · rw [hlamR s hs, hlamR y hy] at hs'; exact hRy' s hs (by linarith)
      · rw [hlamT s hs, hlamR y hy] at hs'; linarith [hv₀min s hs]

/-- Strictly antipodal pairs inside one base of a Cayley hull: let `R, T` be polytopes, `T ≠ ∅`,
and `ψ = a` on `R`, `ψ = b` on `T` with `a ≠ b`. For
`x, y ∈ R`, `(x, y)` is an ordered strictly antipodal pair of `P = conv (R ∪ T)` iff `x - y` is a
vertex of `D = conv ((R - R) ∪ (T - T))` and `x - y ∉ T - T`. -/
theorem isStrictlyAntipodal_convexHull_union_iff {R T : Set E} (hR : PolytopeSet R)
    (hT : PolytopeSet T) (hTne : T.Nonempty) {ψ : Module.Dual ℝ E} {a b : ℝ} (hab : a ≠ b)
    (hψR : ∀ x ∈ R, ψ x = a) (hψT : ∀ x ∈ T, ψ x = b) {x y : E} (hx : x ∈ R) (hy : y ∈ R) :
    IsStrictlyAntipodal (convexHull ℝ (R ∪ T)) x y ↔
      x - y ∈ extremePoints ℝ (convexHull ℝ ((R - R) ∪ (T - T))) ∧ x - y ∉ T - T :=
  ⟨mem_extremePoints_of_isStrictlyAntipodal hab hψR hψT hx hy,
    fun h ↦ isStrictlyAntipodal_of_mem_extremePoints hR hT hTne hab hψR hψT hx hy h.1 h.2⟩

/-- The count of strictly antipodal pairs inside one base: under the hypotheses of
`isStrictlyAntipodal_convexHull_union_iff`, `(x, y) ↦ x - y` is a
bijection from the ordered strictly antipodal pairs of `conv (R ∪ T)` in `R × R` onto
`V(D) \ (T - T)`, where `D = conv ((R - R) ∪ (T - T))`. Injectivity is the uniqueness of the
decomposition of a vertex of `R - R` (`PolytopeSet.eq_and_eq_of_mem_extremePoints_sub_self`). -/
theorem natCard_isStrictlyAntipodal_convexHull_union {R T : Set E} (hR : PolytopeSet R)
    (hT : PolytopeSet T) (hTne : T.Nonempty) {ψ : Module.Dual ℝ E} {a b : ℝ} (hab : a ≠ b)
    (hψR : ∀ x ∈ R, ψ x = a) (hψT : ∀ x ∈ T, ψ x = b) :
    Nat.card {p : E × E // p.1 ∈ R ∧ p.2 ∈ R ∧
        IsStrictlyAntipodal (convexHull ℝ (R ∪ T)) p.1 p.2} =
      (extremePoints ℝ (convexHull ℝ ((R - R) ∪ (T - T))) \ (T - T)).ncard := by
  set D := convexHull ℝ ((R - R) ∪ (T - T))
  have hiff := fun {x y : E} (hx : x ∈ R) (hy : y ∈ R) ↦
    isStrictlyAntipodal_convexHull_union_iff hR hT hTne hab hψR hψT hx hy
  let f : {p : E × E // p.1 ∈ R ∧ p.2 ∈ R ∧ IsStrictlyAntipodal (convexHull ℝ (R ∪ T)) p.1 p.2} →
      ↥(extremePoints ℝ D \ (T - T)) :=
    fun p ↦ ⟨p.val.1 - p.val.2, (hiff p.property.1 p.property.2.1).1 p.property.2.2⟩
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_eq_of_bijective f ⟨fun p q hpq ↦ ?_, fun z ↦ ?_⟩
  · have hpq' : p.val.1 - p.val.2 = q.val.1 - q.val.2 := congrArg Subtype.val hpq
    have hzD := (hiff p.property.1 p.property.2.1).1 p.property.2.2
    have hzR : p.val.1 - p.val.2 ∈ extremePoints ℝ (R - R) :=
      inter_extremePoints_subset_extremePoints_of_subset
        (fun w hw ↦ subset_convexHull ℝ _ (Or.inl hw)) ⟨sub_mem_sub p.property.1 p.property.2.1,
            hzD.1⟩
    obtain ⟨h₁, h₂⟩ := hR.eq_and_eq_of_mem_extremePoints_sub_self hzR p.property.1 p.property.2.1
        q.property.1
      q.property.2.1 rfl hpq'.symm
    exact Subtype.ext (Prod.ext h₁ h₂)
  · obtain ⟨z, hzD, hzT⟩ := z
    obtain ⟨x, hx, y, hy, rfl⟩ : z ∈ R - R :=
      (extremePoints_convexHull_subset hzD).resolve_right hzT
    exact ⟨⟨(x, y), hx, hy, (hiff hx hy).2 ⟨hzD, hzT⟩⟩, rfl⟩

end Cayley

end KalaiD5
