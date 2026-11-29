/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.SmoothedPolygons.Ch2.Mahler
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Boundary parameterization of the minimizer (§2.4)

The regularity of the multi-curve that parameterizes the boundary of a worst disk `K_min`
(Lemmas 2.4.2 and 2.4.3, Corollary 2.4.4), the star conditions and the curvature constraint for
a convex disk whose boundary is parameterized by a multi-curve (Lemmas 2.4.5 and 2.4.6), and the
balanced Reinhardt problem in circle representation (Problem 2.4.8). Multi-points, multi-curves
(Definition 2.4.1) and balanced pairs (Definition 2.4.7) are in `SmoothedPolygons.Ch2.MultiCurve`.

The proofs use the following auxiliary material, proved here: support lines of a centrally
symmetric convex disk and the unit tangent `bdyTangent` of a boundary with a regular `C¹`
parameterization; the differentiability of a boundary curve subject to an area constraint
(`bdy_hasDerivAt_of_det2_const`, the core of Lemma 2.4.2); the invariance of worst disks and
critical hexagons under orientation-preserving linear maps, used to apply Lemma 2.2.6 (stated in
circle representation); and the identification of a multi-point on the boundary of a worst disk
with the edge midpoints of a critical hexagon (`bdy_eq_hexMidpoint`). For Lemma 2.4.3: the local
equation of the hyperbolic arc of Remark 2.2.4 (`bdy_hyperbola_mem`), the resulting bound on the
turning of the tangent (`bdy_tangent_local`), the uniform bound by compactness
(`bdy_curvBound_le`), and the passage from local to global Lipschitz bounds.

Conventions. As in §2.4, a parameterization of the boundary traverses it counterclockwise (the
*positive orientation*); for a curve `γ` on the boundary of a centrally symmetric convex disk, this
is `det(γ, γ') > 0`. Curves are defined on `ℝ`; `deriv` is the derivative, and the second
derivative `deriv (deriv γ)` is used only almost everywhere (where it exists). Euclidean norms are
written out: `‖v‖² = v₀² + v₁²`.
-/

@[expose] public section

namespace SmoothedPolygons

open MeasureTheory Set Filter Topology Real

/-- `γ : ℝ → ℝ²` is a positively oriented regular `C¹` curve parameterizing the boundary of `K`
(§2.4): `γ` is `C¹` with nonvanishing derivative, its image is the boundary of `K`, and it turns
counterclockwise about the origin. -/
def IsPositiveBoundaryParam (K : Set (Fin 2 → ℝ)) (γ : ℝ → Fin 2 → ℝ) : Prop :=
  ContDiff ℝ 1 γ ∧ (∀ t, deriv γ t ≠ 0) ∧ range γ = frontier K ∧
    ∀ t, 0 < det2 (γ t) (deriv γ t)

/-- The boundary of `K` is parameterized by the `C¹` regular multi-curve `σ` (§2.4,
Lemmas 2.4.5 and 2.4.6): each `σ_j` is a positively oriented regular `C¹` parameterization of the
boundary of `K`, and `j ↦ σ_j(t)` is a multi-point for every `t`. -/
def IsBoundaryMultiCurve (K : Set (Fin 2 → ℝ)) (σ : ZMod 6 → ℝ → Fin 2 → ℝ) : Prop :=
  (∀ j, IsPositiveBoundaryParam K (σ j)) ∧ ∀ t, IsMultiPoint fun j ↦ σ j t

/-! ### Support lines of a convex disk -/

/-- A linear functional on the plane in coordinates: `f(v) = v₀ f(e₀) + v₁ f(e₁)`. -/
lemma bdy_dual_apply (f : StrongDual ℝ (Fin 2 → ℝ)) (v : Fin 2 → ℝ) :
    f v = v 0 * f (Pi.single 0 1) + v 1 * f (Pi.single 1 1) := by
  have hv : v = v 0 • (Pi.single 0 1 : Fin 2 → ℝ) + v 1 • (Pi.single 1 1 : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- A nonzero vector of the plane has positive squared norm. -/
lemma bdy_sq_pos {u : Fin 2 → ℝ} (hu : u ≠ 0) : 0 < u 0 ^ 2 + u 1 ^ 2 := by
  by_contra h
  apply hu
  have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  ext i; fin_cases i <;> simp [h0, h1]

/-- A centrally symmetric convex disk contains the origin. -/
lemma bdy_zero_mem {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) : (0 : Fin 2 → ℝ) ∈ K := by
  obtain ⟨hconv, -, ⟨y, hy⟩, hsymm⟩ := hK
  have hyK : y ∈ K := interior_subset hy
  have := hconv hyK (hsymm y hyK) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simpa using this

/-- **Tangent lines support `K`.** If `γ` is a positively oriented regular `C¹` parameterization of
the boundary of `K ∈ 𝔎_ccs`, then `K` lies to the left of each tangent line of `γ`:
`det(γ'(τ), x - γ(τ)) ≥ 0` for all `x ∈ K`. A support functional `f` at `γ(τ)` (Hahn–Banach)
satisfies `f(γ'(τ)) = 0`, since `f ∘ γ` is maximal at `τ`; so `f` is a multiple `c det(γ'(τ), ·)`,
and `c < 0` because `0 ∈ K` and `det(γ(τ), γ'(τ)) > 0`. -/
lemma bdy_det2_deriv_sub_nonneg {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K)
    {γ : ℝ → Fin 2 → ℝ} (hγ : IsPositiveBoundaryParam K γ) (τ : ℝ) {x : Fin 2 → ℝ}
    (hx : x ∈ K) : 0 ≤ det2 (deriv γ τ) (x - γ τ) := by
  have h0K := bdy_zero_mem hK
  obtain ⟨hconv, hcomp, hint, -⟩ := hK
  obtain ⟨hC1, hreg, hrange, horient⟩ := hγ
  have hfr : ∀ t, γ t ∈ frontier K := fun t ↦ hrange ▸ mem_range_self t
  have hγK : ∀ t, γ t ∈ K := fun t ↦ hcomp.isClosed.frontier_subset (hfr t)
  -- a support functional at `γ τ`
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior (hfr τ).2
  have hfK : ∀ y ∈ K, f y ≤ f (γ τ) := by
    have hsub : closure (interior K) ⊆ {y | f y ≤ f (γ τ)} :=
      closure_minimal (fun y hy ↦ (hf y hy).le) (isClosed_le f.continuous continuous_const)
    rwa [hconv.closure_interior_eq_closure_of_nonempty_interior hint,
      hcomp.isClosed.closure_eq] at hsub
  -- `f ∘ γ` is maximal at `τ`, so `f (γ' τ) = 0`
  have hdiff : Differentiable ℝ γ := hC1.differentiable (by norm_num)
  have hmax : IsLocalMax (fun t ↦ f (γ t)) τ :=
    Filter.Eventually.of_forall fun t ↦ hfK _ (hγK t)
  have hfu : f (deriv γ τ) = 0 :=
    IsLocalMax.hasDerivAt_eq_zero hmax (f.hasFDerivAt.comp_hasDerivAt τ (hdiff τ).hasDerivAt)
  set u := deriv γ τ with hu_def
  set p := γ τ with hp_def
  set a₀ := f (Pi.single 0 1)
  set a₁ := f (Pi.single 1 1)
  have hfu' := bdy_dual_apply f u
  rw [hfu] at hfu'
  -- `|u|² f = c det(u, ·)`
  have key : ∀ v, (u 0 ^ 2 + u 1 ^ 2) * f v = (a₁ * u 0 - a₀ * u 1) * det2 u v := by
    intro v
    rw [bdy_dual_apply f v]
    unfold det2
    linear_combination (-(u 0 * v 0 + u 1 * v 1)) * hfu'
  have hu2 := bdy_sq_pos (hreg τ)
  have hor := horient τ
  -- the sign of `c`
  have hc_le : (a₁ * u 0 - a₀ * u 1) * det2 p u ≤ 0 := by
    have h1 := key (-p)
    have h2 : f (-p) ≤ 0 := by
      have := hfK 0 h0K
      rw [map_zero] at this
      rw [map_neg]
      linarith
    have h3 : det2 u (-p) = det2 p u := by unfold det2; simp only [Pi.neg_apply]; ring
    rw [h3] at h1
    nlinarith
  have hc_ne : a₁ * u 0 - a₀ * u 1 ≠ 0 := by
    intro hc
    obtain ⟨y, hy⟩ := hint
    have h1 := key y
    have h2 := key p
    rw [hc, zero_mul] at h1 h2
    have := hf y hy
    have hy0 : f y = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · linarith
      · exact h
    have hp0 : f p = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · linarith
      · exact h
    linarith
  have hc_neg : a₁ * u 0 - a₀ * u 1 < 0 := by
    rcases lt_or_eq_of_le (nonpos_of_mul_nonpos_left hc_le hor) with h | h
    · exact h
    · exact absurd h hc_ne
  have h1 := key (x - p)
  have h2 : f (x - p) ≤ 0 := by rw [map_sub]; linarith [hfK x hx]
  by_contra hneg
  nlinarith [mul_pos_of_neg_of_neg hc_neg (not_le.1 hneg)]

/-- The derivative of `s ↦ det(u, g(s) - c)` is `det(u, g')`. -/
lemma bdy_hasDerivAt_det2 {g : ℝ → Fin 2 → ℝ} {g' : Fin 2 → ℝ} {t : ℝ} (u c : Fin 2 → ℝ)
    (h : HasDerivAt g g' t) : HasDerivAt (fun s ↦ det2 u (g s - c)) (det2 u g') t := by
  have h0 := hasDerivAt_pi.1 h 0
  have h1 := hasDerivAt_pi.1 h 1
  unfold det2
  simp only [Pi.sub_apply]
  exact ((h1.sub_const (c 1)).const_mul (u 0)).sub ((h0.sub_const (c 0)).const_mul (u 1))

/-- If the tangent line of `γ` at `τ` passes through `δ(τ)`, where `δ` is a differentiable curve
in `K`, then `δ` is tangent to that line at `τ`: `det(γ'(τ), δ'(τ)) = 0`. -/
lemma bdy_det2_deriv_eq_zero {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K)
    {γ : ℝ → Fin 2 → ℝ} (hγ : IsPositiveBoundaryParam K γ) {δ : ℝ → Fin 2 → ℝ}
    (hδ : Differentiable ℝ δ) (hδK : ∀ t, δ t ∈ K) {τ : ℝ}
    (h : det2 (deriv γ τ) (δ τ - γ τ) = 0) : det2 (deriv γ τ) (deriv δ τ) = 0 := by
  have hmin : IsLocalMin (fun t ↦ det2 (deriv γ τ) (δ t - γ τ)) τ := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    change det2 (deriv γ τ) (δ τ - γ τ) ≤ det2 (deriv γ τ) (δ t - γ τ)
    rw [h]
    exact bdy_det2_deriv_sub_nonneg hK hγ τ (hδK t)
  exact IsLocalMin.hasDerivAt_eq_zero hmin (bdy_hasDerivAt_det2 _ _ (hδ τ).hasDerivAt)

/-- Points of a boundary curve lie in `K`. -/
lemma bdy_mem {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {γ : ℝ → Fin 2 → ℝ}
    (hγ : IsPositiveBoundaryParam K γ) (t : ℝ) : γ t ∈ K :=
  hK.2.1.isClosed.frontier_subset (hγ.2.2.1 ▸ mem_range_self t)

/-- In a multi-point, `s_{j+1} = s_j + s_{j+2}`. -/
lemma bdy_mp_succ {s : ZMod 6 → Fin 2 → ℝ} (hs : IsMultiPoint s) (j : ZMod 6) :
    s (j + 1) = s j + s (j + 2) := by
  have h1 := (hs j).1
  have h2 := (hs (j + 1)).2.1
  rw [show j + 1 + 3 = j + 4 by ring] at h2
  rw [h2] at h1
  linear_combination - h1

/-- `det(w, ·)` and `det(·, w)` determine `w` against a basis: if `det(a, b) ≠ 0` and
`det(a, w) = det(b, w) = 0`, then `w = 0`. -/
lemma bdy_eq_zero_of_det2 {a b w : Fin 2 → ℝ} (hab : det2 a b ≠ 0) (ha : det2 a w = 0)
    (hb : det2 b w = 0) : w = 0 := by
  have h0 : det2 a b * w 0 = 0 := by
    unfold det2 at *; linear_combination (-a 0) * hb + (b 0) * ha
  have h1 : det2 a b * w 1 = 0 := by
    unfold det2 at *; linear_combination (-a 1) * hb + (b 1) * ha
  ext i; fin_cases i
  · exact (mul_eq_zero.1 h0).resolve_left hab
  · exact (mul_eq_zero.1 h1).resolve_left hab

/-- Two vectors parallel to a nonzero vector `u` are parallel. -/
lemma bdy_det2_eq_zero_of_parallel {u a w : Fin 2 → ℝ} (hu : u ≠ 0) (ha : det2 u a = 0)
    (hw : det2 u w = 0) : det2 a w = 0 := by
  have h0 : det2 a w * u 0 = 0 := by
    unfold det2 at *; linear_combination (a 0) * hw - (w 0) * ha
  have h1 : det2 a w * u 1 = 0 := by
    unfold det2 at *; linear_combination (a 1) * hw - (w 1) * ha
  have h : det2 a w * (u 0 ^ 2 + u 1 ^ 2) = 0 := by
    linear_combination (u 0) * h0 + (u 1) * h1
  exact (mul_eq_zero.1 h).resolve_right (bdy_sq_pos hu).ne'

/-- Coordinates in the basis `a, b` (Cramer's rule): `u = (det(a, u)/det(a, b)) b +
(det(u, b)/det(a, b)) a`. -/
lemma bdy_cramer {a b : Fin 2 → ℝ} (u : Fin 2 → ℝ) (hab : det2 a b ≠ 0) :
    u = (det2 a u / det2 a b) • b + (det2 u b / det2 a b) • a := by
  unfold det2 at *
  ext i
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- A centrally symmetric convex disk has the origin in its interior. -/
lemma bdy_zero_mem_interior {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) :
    (0 : Fin 2 → ℝ) ∈ interior K := by
  obtain ⟨hconv, -, ⟨y, hy⟩, hsymm⟩ := hK
  have hy' : -y ∈ interior K := by
    have h1 := (Homeomorph.neg (Fin 2 → ℝ)).preimage_interior K
    have h2 : y ∈ interior ((Homeomorph.neg (Fin 2 → ℝ)) ⁻¹' K) :=
      interior_mono (fun x hx ↦ hsymm x hx) hy
    rw [← h1] at h2
    exact h2
  have := hconv.interior hy hy' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simpa using this

/-- A support functional at a boundary point of `K ∈ 𝔎_ccs` (Hahn–Banach). -/
lemma bdy_exists_support {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {y : Fin 2 → ℝ}
    (hy : y ∈ frontier K) :
    ∃ f : StrongDual ℝ (Fin 2 → ℝ), (∀ z ∈ interior K, f z < f y) ∧ ∀ z ∈ K, f z ≤ f y := by
  obtain ⟨hconv, hcomp, hint, -⟩ := hK
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hy.2
  refine ⟨f, hf, ?_⟩
  have hsub : closure (interior K) ⊆ {z | f z ≤ f y} :=
    closure_minimal (fun z hz ↦ (hf z hz).le) (isClosed_le f.continuous continuous_const)
  rwa [hconv.closure_interior_eq_closure_of_nonempty_interior hint,
    hcomp.isClosed.closure_eq] at hsub

/-- A linear functional vanishing on `e ≠ 0` is a multiple of `det(e, ·)`:
`|e|² f(v) = c det(e, v)`. -/
lemma bdy_dual_eq_det2 (f : StrongDual ℝ (Fin 2 → ℝ)) {e : Fin 2 → ℝ} (he : f e = 0)
    (v : Fin 2 → ℝ) :
    (e 0 ^ 2 + e 1 ^ 2) * f v =
      (f (Pi.single 1 1) * e 0 - f (Pi.single 0 1) * e 1) * det2 e v := by
  have h := bdy_dual_apply f e
  rw [he] at h
  rw [bdy_dual_apply f v]
  unfold det2
  linear_combination (-(e 0 * v 0 + e 1 * v 1)) * h

/-- A point on the boundary line of a closed half-plane `{z | c ≤ det(w, z)}` containing `S` is not
an interior point of `S`. -/
lemma bdy_not_mem_interior {S : Set (Fin 2 → ℝ)} {w : Fin 2 → ℝ} (hw : w ≠ 0) {c : ℝ}
    (hS : ∀ z ∈ S, c ≤ det2 w z) {z₀ : Fin 2 → ℝ} (hz₀ : det2 w z₀ = c) : z₀ ∉ interior S := by
  intro hint
  set n : Fin 2 → ℝ := ![-(w 1), w 0]
  have hn : det2 w n = w 0 ^ 2 + w 1 ^ 2 := by simp [n, det2]; ring
  have hlim : Tendsto (fun ε : ℝ ↦ z₀ - ε • n) (𝓝[>] 0) (𝓝 z₀) := by
    have : Continuous (fun ε : ℝ ↦ z₀ - ε • n) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hεS, hε⟩ :=
    ((hlim.eventually (mem_interior_iff_mem_nhds.1 hint)).and self_mem_nhdsWithin).exists
  have h1 := hS _ hεS
  have h2 : det2 w (z₀ - ε • n) = c - ε * (w 0 ^ 2 + w 1 ^ 2) := by
    rw [← hz₀, ← hn]; simp only [det2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h3 := bdy_sq_pos hw
  have hε' : (0 : ℝ) < ε := hε
  nlinarith

/-- A ray from the origin leaves `K` at its boundary point: if `x ∈ ∂K` and `c > 1`, then
`c x ∉ K`. -/
lemma bdy_smul_not_mem {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {x : Fin 2 → ℝ}
    (hx : x ∈ frontier K) {c : ℝ} (hc : 1 < c) : c • x ∉ K := by
  intro hcx
  have h0 := bdy_zero_mem_interior hK
  have hc0 : 0 < c := by linarith
  have hmem : x ∈ openSegment ℝ (0 : Fin 2 → ℝ) (c • x) := by
    refine ⟨1 - c⁻¹, c⁻¹, by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ hc, inv_pos.2 hc0,
      by ring, ?_⟩
    rw [smul_zero, zero_add, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
  exact hx.2 (hK.1.openSegment_interior_closure_subset_interior h0 (subset_closure hcx) hmem)

/-- Two boundary points of `K` on the same ray from the origin coincide. -/
lemma bdy_eq_of_smul {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {x y : Fin 2 → ℝ}
    (hx : x ∈ frontier K) (hy : y ∈ frontier K) {r : ℝ} (hr : 0 < r) (h : y = r • x) :
    y = x := by
  have hclosed := hK.2.1.isClosed
  rcases lt_trichotomy r 1 with hr1 | rfl | hr1
  · exfalso
    have hx' : x = r⁻¹ • y := by rw [h, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    exact bdy_smul_not_mem hK hy (one_lt_inv₀ hr |>.2 hr1)
      (hx' ▸ hclosed.frontier_subset hx)
  · rw [h, one_smul]
  · exact absurd (h ▸ hclosed.frontier_subset hy) (bdy_smul_not_mem hK hx hr1)

/-- If a boundary point `y` of `K` lies strictly between two points `x, z` of `K`, a support
functional at `y` takes the same value at `x`, `y` and `z`. -/
lemma bdy_support_eq_of_openSegment {K : Set (Fin 2 → ℝ)} {f : StrongDual ℝ (Fin 2 → ℝ)}
    {x y z : Fin 2 → ℝ} (hf : ∀ w ∈ K, f w ≤ f y) (hx : x ∈ K) (hz : z ∈ K)
    (hy : y ∈ openSegment ℝ x z) : f x = f y ∧ f z = f y := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  have h1 := hf x hx
  have h2 := hf z hz
  simp only [map_add, map_smul, smul_eq_mul] at h1 h2 ⊢
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hxz : f x = f z := by
    rcases lt_trichotomy (f x) (f z) with h | h | h
    · nlinarith [mul_pos ha (sub_pos.2 h)]
    · exact h
    · nlinarith [mul_pos hb (sub_pos.2 h)]
  rw [← hxz]
  constructor <;> ring

/-- If a boundary point of `K` lies strictly between two points of `K`, the whole open segment
lies on the boundary. -/
lemma bdy_openSegment_subset_frontier {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K)
    {x y z : Fin 2 → ℝ} (hx : x ∈ K) (hz : z ∈ K) (hy : y ∈ openSegment ℝ x z)
    (hyf : y ∈ frontier K) : openSegment ℝ x z ⊆ frontier K := by
  obtain ⟨f, hfi, hfK⟩ := bdy_exists_support hK hyf
  obtain ⟨hfx, hfz⟩ := bdy_support_eq_of_openSegment hfK hx hz hy
  intro w hw
  have hwK : w ∈ K := hK.1.openSegment_subset hx hz hw
  refine ⟨subset_closure hwK, fun hwi ↦ ?_⟩
  have := hfi w hwi
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  simp only [map_add, map_smul, smul_eq_mul, hfx, hfz] at this
  rw [← add_mul, hab, one_mul] at this
  exact lt_irrefl _ this

/-! ### The unit tangent of the boundary -/

/-- If `det(u, w) = 0` with `u ≠ 0`, then `w` is a multiple of `u`:
`w = (⟨w, u⟩/|u|²) u`. -/
lemma bdy_eq_smul_of_det2_eq_zero {u w : Fin 2 → ℝ} (hu : u ≠ 0) (h : det2 w u = 0) :
    w = ((w 0 * u 0 + w 1 * u 1) / (u 0 ^ 2 + u 1 ^ 2)) • u := by
  have hu2 := (bdy_sq_pos hu).ne'
  unfold det2 at h
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination (u 1) * h
  · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination (-(u 0)) * h

/-- **Uniqueness of the support line.** If `γ` is a positively oriented regular `C¹`
parameterization of the boundary of `K ∈ 𝔎_ccs` and `K` lies to the left of the line through
`γ(a)` in the direction `w ≠ 0`, then `w` is a positive multiple of `γ'(a)`. -/
lemma bdy_support_unique {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {γ : ℝ → Fin 2 → ℝ}
    (hγ : IsPositiveBoundaryParam K γ) (a : ℝ) {w : Fin 2 → ℝ} (hw0 : w ≠ 0)
    (hw : ∀ z ∈ K, 0 ≤ det2 w (z - γ a)) : ∃ c : ℝ, 0 < c ∧ w = c • deriv γ a := by
  have hdiff : Differentiable ℝ γ := hγ.1.differentiable (by norm_num)
  have hmin : IsLocalMin (fun t ↦ det2 w (γ t - γ a)) a := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    change det2 w (γ a - γ a) ≤ det2 w (γ t - γ a)
    rw [sub_self]
    simpa [det2] using hw _ (bdy_mem hK hγ t)
  have hwu : det2 w (deriv γ a) = 0 :=
    IsLocalMin.hasDerivAt_eq_zero hmin (bdy_hasDerivAt_det2 _ _ (hdiff a).hasDerivAt)
  have hu := hγ.2.1 a
  set c := (w 0 * deriv γ a 0 + w 1 * deriv γ a 1) / (deriv γ a 0 ^ 2 + deriv γ a 1 ^ 2)
  have hwc : w = c • deriv γ a := bdy_eq_smul_of_det2_eq_zero hu hwu
  refine ⟨c, ?_, hwc⟩
  -- the sign: `0 ∈ K` lies to the left of the line
  have h0 := hw 0 (bdy_zero_mem hK)
  have hor := hγ.2.2.2 a
  have : det2 w (0 - γ a) = c * det2 (γ a) (deriv γ a) := by
    rw [hwc]; simp only [det2, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]; ring
  rw [this] at h0
  have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_left h0 hor
  rcases hc0.lt_or_eq with h | h
  · exact h
  · exact absurd (by rw [hwc, ← h, zero_smul]) hw0

open Classical in
/-- The unit (for the sup norm) tangent vector of the boundary of `K` at a point `x`, read off a
positively oriented parameterization `γ` of the boundary. -/
noncomputable def bdyTangent (γ : ℝ → Fin 2 → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if h : ∃ a, γ a = x then ‖deriv γ h.choose‖⁻¹ • deriv γ h.choose else 0

/-- The tangent `bdyTangent γ x` at a boundary point `x`: a unit vector, `K` lies to its left,
and it turns counterclockwise about the origin. -/
lemma bdy_tangent_spec {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {γ : ℝ → Fin 2 → ℝ}
    (hγ : IsPositiveBoundaryParam K γ) {x : Fin 2 → ℝ} (hx : x ∈ frontier K) :
    ‖bdyTangent γ x‖ = 1 ∧ (∀ z ∈ K, 0 ≤ det2 (bdyTangent γ x) (z - x)) ∧
      0 < det2 x (bdyTangent γ x) := by
  have hex : ∃ a, γ a = x := by rw [← mem_range, hγ.2.2.1]; exact hx
  have hU : bdyTangent γ x = ‖deriv γ hex.choose‖⁻¹ • deriv γ hex.choose := by
    rw [bdyTangent, dite_eq_left hex]
  have ha := hex.choose_spec
  set a := hex.choose
  have hu := hγ.2.1 a
  have hn : 0 < ‖deriv γ a‖ := norm_pos_iff.2 hu
  rw [hU]
  refine ⟨?_, fun z hz ↦ ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · have := bdy_det2_deriv_sub_nonneg hK hγ a hz
    rw [ha] at this
    have e : det2 (‖deriv γ a‖⁻¹ • deriv γ a) (z - x) =
        ‖deriv γ a‖⁻¹ * det2 (deriv γ a) (z - x) := by
      simp only [det2, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact mul_nonneg (inv_nonneg.2 hn.le) this
  · have := hγ.2.2.2 a
    rw [ha] at this
    have e : det2 x (‖deriv γ a‖⁻¹ • deriv γ a) = ‖deriv γ a‖⁻¹ * det2 x (deriv γ a) := by
      simp only [det2, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact mul_pos (inv_pos.2 hn) this

/-- The unit tangent at a boundary point is unique: it is the only unit vector `w` such that `K`
lies to the left of the line through `x` in the direction `w`. -/
lemma bdy_tangent_unique {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {γ : ℝ → Fin 2 → ℝ}
    (hγ : IsPositiveBoundaryParam K γ) {x : Fin 2 → ℝ} (hx : x ∈ frontier K)
    {w : Fin 2 → ℝ} (hw1 : ‖w‖ = 1) (hw : ∀ z ∈ K, 0 ≤ det2 w (z - x)) :
    w = bdyTangent γ x := by
  have hex : ∃ a, γ a = x := by rw [← mem_range, hγ.2.2.1]; exact hx
  have hU : bdyTangent γ x = ‖deriv γ hex.choose‖⁻¹ • deriv γ hex.choose := by
    rw [bdyTangent, dite_eq_left hex]
  have ha := hex.choose_spec
  set a := hex.choose
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw1
  obtain ⟨c, hc, hwc⟩ := bdy_support_unique hK hγ a hw0 (by rw [ha]; exact hw)
  have hn : 0 < ‖deriv γ a‖ := norm_pos_iff.2 (hγ.2.1 a)
  have hc' : c = ‖deriv γ a‖⁻¹ := by
    rw [hwc, norm_smul, Real.norm_of_nonneg hc.le] at hw1
    field_simp
    linarith
  rw [hU, hwc, hc']

/-- The unit tangent varies continuously along a continuous curve on the boundary: a limit of
support lines is a support line, and the support line at each boundary point is unique. -/
lemma bdy_continuous_tangent {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {γ : ℝ → Fin 2 → ℝ}
    (hγ : IsPositiveBoundaryParam K γ) {τ : ℝ → Fin 2 → ℝ} (hτ : Continuous τ)
    (hτK : ∀ t, τ t ∈ frontier K) : Continuous fun t ↦ bdyTangent γ (τ t) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  refine (isCompact_sphere (0 : Fin 2 → ℝ) 1).tendsto_nhds_of_unique_mapClusterPt
    (Filter.Eventually.of_forall fun t ↦ ?_) fun w hw hclus ↦ ?_
  · simpa using (bdy_tangent_spec hK hγ (hτK t)).1
  · rw [mem_sphere_zero_iff_norm] at hw
    refine bdy_tangent_unique hK hγ (hτK t₀) hw fun z hz ↦ ?_
    by_contra hneg
    push Not at hneg
    -- `(t, w') ↦ det(w', z - τ t)` is negative near `(t₀, w)`
    have hcont : Continuous fun p : ℝ × (Fin 2 → ℝ) ↦ det2 p.2 (z - τ p.1) := by
      unfold det2; fun_prop
    have hopen : {p : ℝ × (Fin 2 → ℝ) | det2 p.2 (z - τ p.1) < 0} ∈ 𝓝 (t₀, w) :=
      (isOpen_lt hcont continuous_const).mem_nhds hneg
    obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 hopen
    have hfreq := (mapClusterPt_iff_frequently.1 hclus) W hW
    obtain ⟨t, htW, htV⟩ := (hfreq.and_eventually hV).exists
    have h1 : det2 (bdyTangent γ (τ t)) (z - τ t) < 0 :=
      hVW (show (t, bdyTangent γ (τ t)) ∈ V ×ˢ W from ⟨htV, htW⟩)
    have h2 := (bdy_tangent_spec hK hγ (hτK t)).2.1 z hz
    linarith

/-! ### Differentiability of boundary curves with an area constraint -/

/-- `|det(a, b)| ≤ 2 ‖a‖ ‖b‖` for the sup norm. -/
lemma bdy_abs_det2_le (a b : Fin 2 → ℝ) : |det2 a b| ≤ 2 * ‖a‖ * ‖b‖ := by
  have ha0 : |a 0| ≤ ‖a‖ := by simpa using norm_le_pi_norm a 0
  have ha1 : |a 1| ≤ ‖a‖ := by simpa using norm_le_pi_norm a 1
  have hb0 : |b 0| ≤ ‖b‖ := by simpa using norm_le_pi_norm b 0
  have hb1 : |b 1| ≤ ‖b‖ := by simpa using norm_le_pi_norm b 1
  unfold det2
  calc |a 0 * b 1 - a 1 * b 0| ≤ |a 0 * b 1| + |a 1 * b 0| := abs_sub _ _
    _ = |a 0| * |b 1| + |a 1| * |b 0| := by rw [abs_mul, abs_mul]
    _ ≤ ‖a‖ * ‖b‖ + ‖a‖ * ‖b‖ :=
        add_le_add (mul_le_mul ha0 hb1 (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul ha1 hb0 (abs_nonneg _) (norm_nonneg _))
    _ = 2 * ‖a‖ * ‖b‖ := by ring

/-- `det` is jointly continuous. -/
lemma bdy_tendsto_det2 {α : Type*} {l : Filter α} {X Y : α → Fin 2 → ℝ} {x y : Fin 2 → ℝ}
    (hX : Tendsto X l (𝓝 x)) (hY : Tendsto Y l (𝓝 y)) :
    Tendsto (fun a ↦ det2 (X a) (Y a)) l (𝓝 (det2 x y)) := by
  have hX0 := tendsto_pi_nhds.1 hX 0
  have hX1 := tendsto_pi_nhds.1 hX 1
  have hY0 := tendsto_pi_nhds.1 hY 0
  have hY1 := tendsto_pi_nhds.1 hY 1
  exact (hX0.mul hY1).sub (hX1.mul hY0)

/-- `det` of continuous curves is continuous. -/
lemma bdy_continuous_det2 {X Y : ℝ → Fin 2 → ℝ} (hX : Continuous X) (hY : Continuous Y) :
    Continuous fun t ↦ det2 (X t) (Y t) :=
  continuous_iff_continuousAt.2 fun t ↦ bdy_tendsto_det2 (hX.tendsto t) (hY.tendsto t)

/-- **Differentiability of a boundary curve with an area constraint** (the proof of Lemma 2.4.2).
Let `γ` be a positively oriented regular `C¹` parameterization of the boundary of `K ∈ 𝔎_ccs`,
and `τ` a continuous curve on the boundary with `det(γ(t), τ(t))` constant. If
`det(γ(t), u(t)) ≠ 0`, where `u(t)` is the unit tangent of the boundary at `τ(t)`, then `τ` is
differentiable at `t` with `τ'(t) = s u(t)`, where `det(γ'(t), τ(t)) + det(γ(t), u(t)) s = 0`
(equation `eqn:sB`).

The chord `Δ = τ(t + h) - τ(t)` lies between the tangent lines at its two ends (both support
`K`), so `det(u(t), Δ) = o(|Δ|)`, as `u` is continuous; and differentiating the area relation,
`det(γ(t), Δ/h) → -det(γ'(t), τ(t))`. In the basis `u(t), γ(t)` this gives `Δ/h → s u(t)`. -/
lemma bdy_hasDerivAt_of_det2_const {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K)
    {γ : ℝ → Fin 2 → ℝ} (hγ : IsPositiveBoundaryParam K γ) {τ : ℝ → Fin 2 → ℝ}
    (hτ : Continuous τ) (hτK : ∀ t, τ t ∈ frontier K) {c : ℝ}
    (hc : ∀ t, det2 (γ t) (τ t) = c) {t : ℝ} (hb : det2 (γ t) (bdyTangent γ (τ t)) ≠ 0) :
    HasDerivAt τ ((-det2 (deriv γ t) (τ t) / det2 (γ t) (bdyTangent γ (τ t))) •
      bdyTangent γ (τ t)) t := by
  set u := bdyTangent γ (τ t) with hu_def
  set p := γ t with hp_def
  set D := det2 u p with hD_def
  have hDp : D = -det2 p u := by simp only [D, det2]; ring
  have hD : D ≠ 0 := by rw [hDp, neg_ne_zero]; exact hb
  have hDpos : 0 < |D| := abs_pos.2 hD
  have hdiff : Differentiable ℝ γ := hγ.1.differentiable (by norm_num)
  have hUc := bdy_continuous_tangent hK hγ hτ hτK
  have hu1 : ‖u‖ = 1 := (bdy_tangent_spec hK hγ (hτK t)).1
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set q : ℝ → Fin 2 → ℝ := fun h ↦ h⁻¹ • (τ (t + h) - τ t) with hq
  set A : ℝ → ℝ := fun h ↦ det2 u (q h) / D with hA
  set B : ℝ → ℝ := fun h ↦ det2 (q h) p / D with hB
  have hqAB : q = fun h ↦ A h • p + B h • u := funext fun h ↦ bdy_cramer (q h) hD
  -- `B` converges, by differentiating the area relation
  have hBeq : ∀ h, det2 (q h) p = det2 (h⁻¹ • (γ (t + h) - γ t)) (τ (t + h)) := by
    intro h
    have e1 := hc (t + h)
    have e2 := hc t
    simp only [q, det2, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e1 e2 ⊢
    linear_combination h⁻¹ * e2 - h⁻¹ * e1
  have hτlim : Tendsto (fun h ↦ τ (t + h)) (𝓝[≠] 0) (𝓝 (τ t)) := by
    have : Tendsto (fun h ↦ τ (t + h)) (𝓝 0) (𝓝 (τ (t + 0))) :=
      ((hτ.comp (continuous_const.add continuous_id)).tendsto 0)
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hBlim : Tendsto B (𝓝[≠] 0) (𝓝 (det2 (deriv γ t) (τ t) / D)) := by
    have : B = fun h ↦ det2 (h⁻¹ • (γ (t + h) - γ t)) (τ (t + h)) / D :=
      funext fun h ↦ by simp only [B, hBeq]
    rw [this]
    exact (bdy_tendsto_det2 (hdiff t).hasDerivAt.tendsto_slope_zero hτlim).div_const D
  -- the chord lies between the tangent lines at its ends
  set E : ℝ → ℝ := fun h ↦ 2 * ‖u - bdyTangent γ (τ (t + h))‖ with hE
  have hElim : Tendsto E (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun h ↦ bdyTangent γ (τ (t + h))) (𝓝 0) (𝓝 u) := by
      have := (hUc.comp ((continuous_const (y := t)).add continuous_id)).tendsto 0
      simpa [Function.comp_def, hu_def] using this
    have h2 : Tendsto (fun h ↦ 2 * ‖u - bdyTangent γ (τ (t + h))‖) (𝓝 0) (𝓝 (2 * ‖u - u‖)) :=
      (tendsto_const_nhds.sub h1).norm.const_mul 2
    simpa using h2.mono_left nhdsWithin_le_nhds
  have hdetq : ∀ h, |det2 u (q h)| ≤ E h * ‖q h‖ := by
    intro h
    set U' := bdyTangent γ (τ (t + h))
    have h1 : 0 ≤ det2 u (τ (t + h) - τ t) :=
      (bdy_tangent_spec hK hγ (hτK t)).2.1 _ (hK.2.1.isClosed.frontier_subset (hτK (t + h)))
    have h2 : 0 ≤ det2 U' (τ t - τ (t + h)) :=
      (bdy_tangent_spec hK hγ (hτK (t + h))).2.1 _ (hK.2.1.isClosed.frontier_subset (hτK t))
    have h3 : det2 u (τ (t + h) - τ t) ≤ det2 (u - U') (τ (t + h) - τ t) := by
      have : det2 (u - U') (τ (t + h) - τ t) =
          det2 u (τ (t + h) - τ t) + det2 U' (τ t - τ (t + h)) := by
        simp only [det2, Pi.sub_apply]; ring
      linarith
    have h4 := bdy_abs_det2_le (u - U') (τ (t + h) - τ t)
    have e1 : det2 u (q h) = h⁻¹ * det2 u (τ (t + h) - τ t) := by
      simp only [q, det2, Pi.smul_apply, smul_eq_mul]; ring
    have e2 : ‖q h‖ = |h⁻¹| * ‖τ (t + h) - τ t‖ := by
      simp only [q, norm_smul, Real.norm_eq_abs]
    rw [e1, e2, abs_mul, abs_of_nonneg h1]
    calc |h⁻¹| * det2 u (τ (t + h) - τ t)
        ≤ |h⁻¹| * (2 * ‖u - U'‖ * ‖τ (t + h) - τ t‖) :=
          mul_le_mul_of_nonneg_left (h3.trans ((le_abs_self _).trans h4)) (abs_nonneg _)
      _ = E h * (|h⁻¹| * ‖τ (t + h) - τ t‖) := by simp only [E, U']; ring
  -- hence `A → 0`
  have hpos : 0 < |D| / (2 * (‖p‖ + 1)) := div_pos hDpos (by positivity)
  have hAbound : ∀ᶠ h in 𝓝[≠] 0, ‖A h‖ ≤ 2 * E h * |B h| / |D| := by
    filter_upwards [hElim.eventually (gt_mem_nhds hpos)] with h hEh
    have hE0 : 0 ≤ E h := by simp only [E]; positivity
    have hqn : ‖q h‖ ≤ |A h| * ‖p‖ + |B h| := by
      rw [hqAB]
      calc ‖A h • p + B h • u‖ ≤ ‖A h • p‖ + ‖B h • u‖ := norm_add_le _ _
        _ = |A h| * ‖p‖ + |B h| := by rw [norm_smul, norm_smul, hu1, Real.norm_eq_abs,
            Real.norm_eq_abs, mul_one]
    have hAD : |A h| * |D| = |det2 u (q h)| := by
      simp only [A, abs_div]; field_simp
    have h1 : |A h| * |D| ≤ E h * (|A h| * ‖p‖ + |B h|) := by
      rw [hAD]; exact (hdetq h).trans (mul_le_mul_of_nonneg_left hqn hE0)
    have h2 : E h * ‖p‖ ≤ |D| / 2 := by
      have := hEh
      rw [lt_div_iff₀ (by positivity)] at this
      nlinarith [norm_nonneg p]
    rw [Real.norm_eq_abs, le_div_iff₀ hDpos]
    nlinarith [abs_nonneg (A h), abs_nonneg (B h)]
  have hAlim : Tendsto A (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' hAbound ?_
    have := ((hElim.const_mul 2).mul hBlim.abs).div_const |D|
    simpa [mul_assoc] using this
  -- conclusion
  rw [hqAB]
  have := (hAlim.smul_const p).add (hBlim.smul_const u)
  rw [zero_smul, zero_add] at this
  convert this using 2
  rw [hDp, div_neg, neg_div]

/-- The curve `τ` of `bdy_hasDerivAt_of_det2_const` is `C¹` when `det(γ, u) ≠ 0` everywhere. -/
lemma bdy_contDiff_of_det2_const {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K)
    {γ : ℝ → Fin 2 → ℝ} (hγ : IsPositiveBoundaryParam K γ) {τ : ℝ → Fin 2 → ℝ}
    (hτ : Continuous τ) (hτK : ∀ t, τ t ∈ frontier K) {c : ℝ}
    (hc : ∀ t, det2 (γ t) (τ t) = c) (hb : ∀ t, det2 (γ t) (bdyTangent γ (τ t)) ≠ 0) :
    ContDiff ℝ 1 τ ∧ ∀ t, deriv τ t = (-det2 (deriv γ t) (τ t) /
      det2 (γ t) (bdyTangent γ (τ t))) • bdyTangent γ (τ t) := by
  have hd := fun t ↦ bdy_hasDerivAt_of_det2_const hK hγ hτ hτK hc (hb t)
  have hderiv : ∀ t, deriv τ t = (-det2 (deriv γ t) (τ t) /
      det2 (γ t) (bdyTangent γ (τ t))) • bdyTangent γ (τ t) := fun t ↦ (hd t).deriv
  refine ⟨contDiff_one_iff_deriv.2 ⟨fun t ↦ (hd t).differentiableAt, ?_⟩, hderiv⟩
  rw [funext hderiv]
  have hUc := bdy_continuous_tangent hK hγ hτ hτK
  have hγc : Continuous γ := hγ.1.continuous
  have hγ'c : Continuous (deriv γ) := hγ.1.continuous_deriv le_rfl
  exact (((bdy_continuous_det2 hγ'c hτ).neg).div (bdy_continuous_det2 hγc hUc) hb).smul hUc

/-! ### Critical hexagons of a worst disk: multi-points up to scale -/

/-- Two sequences `x, y : ℤ/6ℤ → ℝ²` with `x_{k+1} = x_k + x_{k+2}` that agree at `0` and `1`
agree everywhere. -/
lemma bdy_seq_eq {x y : ZMod 6 → Fin 2 → ℝ} (hx : ∀ k, x (k + 1) = x k + x (k + 2))
    (hy : ∀ k, y (k + 1) = y k + y (k + 2)) (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    ∀ k, x k = y k := by
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3
  have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2; have hy3 := hy 3
  norm_num at hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3
  have e2 : x 2 = y 2 := by
    have := hx0; rw [h0, h1] at this; rw [hy0] at this; exact (add_left_cancel this).symm
  have e3 : x 3 = y 3 := by
    have := hx1; rw [h1, e2, hy1] at this; exact (add_left_cancel this).symm
  have e4 : x 4 = y 4 := by
    have := hx2; rw [e2, e3, hy2] at this; exact (add_left_cancel this).symm
  have e5 : x 5 = y 5 := by
    have := hx3; rw [e3, e4, hy3] at this; exact (add_left_cancel this).symm
  intro k
  fin_cases k
  · exact h0
  · exact h1
  · exact e2
  · exact e3
  · exact e4
  · exact e5

private lemma bdy_sixthRoot_eq (k : ZMod 6) (n : ℕ) (hn : k.val = n) :
    sixthRoot k = ![Real.cos (Real.pi * n / 3), Real.sin (Real.pi * n / 3)] := by
  rw [sixthRoot, hn]

/-- The sixth roots of unity form a multi-point. -/
lemma bdy_isMultiPoint_sixthRoot : IsMultiPoint sixthRoot := by
  have s0 : sixthRoot 0 = ![1, 0] := by rw [bdy_sixthRoot_eq 0 0 rfl]; simp
  have s1 : sixthRoot 1 = ![1 / 2, √3 / 2] := by rw [bdy_sixthRoot_eq 1 1 rfl]; simp
  have s2 : sixthRoot 2 = ![-(1 / 2), √3 / 2] := by
    rw [bdy_sixthRoot_eq 2 2 rfl]
    have : Real.pi * (2 : ℕ) / 3 = Real.pi - Real.pi / 3 := by push_cast; ring
    rw [this, Real.cos_pi_sub, Real.sin_pi_sub]; simp
  have s3 : sixthRoot 3 = ![-1, 0] := by
    rw [bdy_sixthRoot_eq 3 3 rfl]
    have : Real.pi * (3 : ℕ) / 3 = Real.pi := by push_cast; ring
    rw [this]; simp
  have s4 : sixthRoot 4 = ![-(1 / 2), -(√3 / 2)] := by
    rw [bdy_sixthRoot_eq 4 4 rfl]
    have : Real.pi * (4 : ℕ) / 3 = Real.pi / 3 + Real.pi := by push_cast; ring
    rw [this, Real.cos_add_pi, Real.sin_add_pi]; simp
  have s5 : sixthRoot 5 = ![1 / 2, -(√3 / 2)] := by
    rw [bdy_sixthRoot_eq 5 5 rfl]
    have : Real.pi * (5 : ℕ) / 3 = -(Real.pi / 3) + 2 * Real.pi := by push_cast; ring
    rw [this, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_neg, Real.sin_neg]; simp
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  intro j
  fin_cases j
  on_goal 1 => change sixthRoot 0 + sixthRoot 2 + sixthRoot 4 = 0 ∧ sixthRoot 3 = -sixthRoot 0 ∧
                    det2 (sixthRoot 0) (sixthRoot 1) = √3 / 2
  on_goal 2 => change sixthRoot 1 + sixthRoot 3 + sixthRoot 5 = 0 ∧ sixthRoot 4 = -sixthRoot 1 ∧
                    det2 (sixthRoot 1) (sixthRoot 2) = √3 / 2
  on_goal 3 => change sixthRoot 2 + sixthRoot 4 + sixthRoot 0 = 0 ∧ sixthRoot 5 = -sixthRoot 2 ∧
                    det2 (sixthRoot 2) (sixthRoot 3) = √3 / 2
  on_goal 4 => change sixthRoot 3 + sixthRoot 5 + sixthRoot 1 = 0 ∧ sixthRoot 0 = -sixthRoot 3 ∧
                    det2 (sixthRoot 3) (sixthRoot 4) = √3 / 2
  on_goal 5 => change sixthRoot 4 + sixthRoot 0 + sixthRoot 2 = 0 ∧ sixthRoot 1 = -sixthRoot 4 ∧
                    det2 (sixthRoot 4) (sixthRoot 5) = √3 / 2
  on_goal 6 => change sixthRoot 5 + sixthRoot 1 + sixthRoot 3 = 0 ∧ sixthRoot 2 = -sixthRoot 5 ∧
                    det2 (sixthRoot 5) (sixthRoot 0) = √3 / 2
  all_goals
    simp only [s0, s1, s2, s3, s4, s5, det2]
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;> norm_num
    · ext i; fin_cases i <;> simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [h3]

/-- The edge midpoints of a centrally symmetric hexagon: `m_{j+3} = -m_j`. -/
lemma bdy_hexMidpoint_add_three {v : ZMod 6 → Fin 2 → ℝ} (hv : IsCSHexagon v) (j : ZMod 6) :
    hexMidpoint v (j + 3) = -hexMidpoint v j := by
  have h1 := (hv j).1
  have h2 := (hv (j + 1)).1
  rw [show j + 1 + 3 = j + 3 + 1 by ring] at h2
  simp only [hexMidpoint, midpoint_eq_smul_add, h1, h2]
  rw [← neg_add, smul_neg]

/-- The edge midpoints of a centrally symmetric hexagon: `m_{j+1} = m_j + m_{j+2}`. -/
lemma bdy_hexMidpoint_succ {v : ZMod 6 → Fin 2 → ℝ} (hv : IsCSHexagon v) (j : ZMod 6) :
    hexMidpoint v (j + 1) = hexMidpoint v j + hexMidpoint v (j + 2) := by
  have h1 := (hv j).1
  simp only [hexMidpoint, midpoint_eq_smul_add]
  rw [show j + 2 + 1 = j + 3 by ring, h1, show j + 1 + 1 = j + 2 by ring, ← smul_add]
  congr 1
  abel

/-- The edge midpoints of a centrally symmetric hexagon turn counterclockwise:
`det(m_j, m_{j+1}) > 0`. -/
lemma bdy_det2_hexMidpoint_pos {v : ZMod 6 → Fin 2 → ℝ} (hv : IsCSHexagon v) (j : ZMod 6) :
    0 < det2 (hexMidpoint v j) (hexMidpoint v (j + 1)) := by
  have h01 := (hv j).2.1
  have h12 := (hv (j + 1)).2.1
  have h23 := (hv (j + 2)).2.1
  have e3 := (hv j).1
  rw [show j + 1 + 1 = j + 2 by ring] at h12
  rw [show j + 2 + 1 = j + 3 by ring, e3] at h23
  simp only [hexMidpoint, midpoint_eq_smul_add, show j + 1 + 1 = j + 2 by ring]
  simp only [det2, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, invOf_eq_inv]
    at h01 h12 h23 ⊢
  nlinarith

/-! ### Linear normalization -/

/-- The linear map sending `m₀ ↦ s₀` and `m₁ ↦ s₁` (for bases `m₀, m₁` and `s₀, s₁`). -/
noncomputable def bdyLinMap (m₀ m₁ s₀ s₁ : Fin 2 → ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := (det2 x m₁ / det2 m₀ m₁) • s₀ + (det2 m₀ x / det2 m₀ m₁) • s₁
  map_add' x y := by
    ext i; simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  map_smul' c x := by
    ext i; simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma bdy_linMap_apply (m₀ m₁ s₀ s₁ x : Fin 2 → ℝ) :
    bdyLinMap m₀ m₁ s₀ s₁ x = (det2 x m₁ / det2 m₀ m₁) • s₀ + (det2 m₀ x / det2 m₀ m₁) • s₁ :=
  rfl

lemma bdy_linMap_left {m₀ m₁ : Fin 2 → ℝ} (hm : det2 m₀ m₁ ≠ 0) (s₀ s₁ : Fin 2 → ℝ) :
    bdyLinMap m₀ m₁ s₀ s₁ m₀ = s₀ := by
  rw [bdy_linMap_apply, div_self hm]
  have : det2 m₀ m₀ = 0 := by unfold det2; ring
  rw [this, zero_div, zero_smul, add_zero, one_smul]

lemma bdy_linMap_right {m₀ m₁ : Fin 2 → ℝ} (hm : det2 m₀ m₁ ≠ 0) (s₀ s₁ : Fin 2 → ℝ) :
    bdyLinMap m₀ m₁ s₀ s₁ m₁ = s₁ := by
  rw [bdy_linMap_apply, div_self hm]
  have : det2 m₁ m₁ = 0 := by unfold det2; ring
  rw [this, zero_div, zero_smul, zero_add, one_smul]

lemma bdy_linMap_comp {m₀ m₁ s₀ s₁ : Fin 2 → ℝ} (hm : det2 m₀ m₁ ≠ 0) (hs : det2 s₀ s₁ ≠ 0)
    (y : Fin 2 → ℝ) : bdyLinMap m₀ m₁ s₀ s₁ (bdyLinMap s₀ s₁ m₀ m₁ y) = y := by
  rw [bdy_linMap_apply s₀ s₁ m₀ m₁ y, map_add, map_smul, map_smul, bdy_linMap_left hm,
    bdy_linMap_right hm, add_comm]
  exact (bdy_cramer y hs).symm

/-- The normalization `A` with `A m₀ = s₀`, `A m₁ = s₁`, as a continuous linear equivalence. -/
noncomputable def bdyNormalize {m₀ m₁ s₀ s₁ : Fin 2 → ℝ} (hm : det2 m₀ m₁ ≠ 0)
    (hs : det2 s₀ s₁ ≠ 0) : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  (LinearEquiv.ofLinearMap (bdyLinMap m₀ m₁ s₀ s₁) (bdyLinMap s₀ s₁ m₀ m₁)
    (LinearMap.ext fun y ↦ bdy_linMap_comp hm hs y)
    (LinearMap.ext fun y ↦ bdy_linMap_comp hs hm y)).toContinuousLinearEquiv

lemma bdy_normalize_apply {m₀ m₁ s₀ s₁ : Fin 2 → ℝ} (hm : det2 m₀ m₁ ≠ 0)
    (hs : det2 s₀ s₁ ≠ 0) (x : Fin 2 → ℝ) :
    bdyNormalize hm hs x = bdyLinMap m₀ m₁ s₀ s₁ x := rfl

lemma bdy_normalize_zero {m₀ m₁ s₀ s₁ : Fin 2 → ℝ} (hm : det2 m₀ m₁ ≠ 0)
    (hs : det2 s₀ s₁ ≠ 0) : bdyNormalize hm hs m₀ = s₀ :=
  bdy_linMap_left hm s₀ s₁

lemma bdy_normalize_one {m₀ m₁ s₀ s₁ : Fin 2 → ℝ} (hm : det2 m₀ m₁ ≠ 0)
    (hs : det2 s₀ s₁ ≠ 0) : bdyNormalize hm hs m₁ = s₁ :=
  bdy_linMap_right hm s₀ s₁

lemma bdy_normalize_det2 {m₀ m₁ s₀ s₁ : Fin 2 → ℝ} (hm : det2 m₀ m₁ ≠ 0)
    (hs : det2 s₀ s₁ ≠ 0) (x y : Fin 2 → ℝ) :
    det2 (bdyNormalize hm hs x) (bdyNormalize hm hs y) =
      det2 s₀ s₁ / det2 m₀ m₁ * det2 x y := by
  simp only [bdy_normalize_apply, bdy_linMap_apply]
  have key : det2 x m₁ * det2 m₀ y - det2 m₀ x * det2 y m₁ = det2 m₀ m₁ * det2 x y := by
    unfold det2; ring
  have h2 : ∀ a b a' b' : ℝ, det2 (a • s₀ + b • s₁) (a' • s₀ + b' • s₁) =
      (a * b' - b * a') * det2 s₀ s₁ := by
    intro a b a' b'
    unfold det2; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h2]
  field_simp
  linear_combination key

/-! ### Invariance under orientation-preserving linear maps -/

section Invariance

variable (A : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) {δ : ℝ}

/-- The determinant of a linear map of the plane scaling `det` by `δ` is `δ`. -/
lemma bdy_linearMap_det (hA : ∀ x y, det2 (A x) (A y) = δ * det2 x y) :
    LinearMap.det (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = δ := by
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_two]
  have := hA (Pi.single 0 1) (Pi.single 1 1)
  simp only [det2, Pi.single_apply] at this
  norm_num at this
  have e : ∀ x, (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) x = A x := fun x ↦ rfl
  simp only [LinearMap.toMatrix'_apply, e]
  linarith

lemma bdy_volume_image (hA : ∀ x y, det2 (A x) (A y) = δ * det2 x y) (S : Set (Fin 2 → ℝ)) :
    volume (A '' S) = ENNReal.ofReal |δ| * volume S := by
  rw [MeasureTheory.Measure.addHaar_image_continuousLinearEquiv, bdy_linearMap_det A hA]

lemma bdy_symm_det2 (hδ : δ ≠ 0) (hA : ∀ x y, det2 (A x) (A y) = δ * det2 x y) (x y : Fin 2 → ℝ) :
    det2 (A.symm x) (A.symm y) = δ⁻¹ * det2 x y := by
  have := hA (A.symm x) (A.symm y)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at this
  rw [this]; field_simp

lemma bdy_isCCSDisk_image {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) : IsCCSDisk (A '' K) := by
  obtain ⟨hconv, hcomp, hint, hsymm⟩ := hK
  refine ⟨hconv.linear_image (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)), hcomp.image A.continuous, ?_,
    ?_⟩
  · have h := A.toHomeomorph.image_interior K
    simp only [ContinuousLinearEquiv.coe_toHomeomorph] at h
    rw [← h]; exact hint.image _
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hsymm x hx, map_neg A x⟩

lemma bdy_frontier_image (K : Set (Fin 2 → ℝ)) : frontier (A '' K) = A '' frontier K := by
  have h := A.toHomeomorph.image_frontier K
  simp only [ContinuousLinearEquiv.coe_toHomeomorph] at h
  exact h.symm

lemma bdy_hexMidpoint_comp (v : ZMod 6 → Fin 2 → ℝ) (j : ZMod 6) :
    hexMidpoint (fun k ↦ A (v k)) j = A (hexMidpoint v j) := by
  simp only [hexMidpoint, midpoint_eq_smul_add, map_smul, map_add]

lemma bdy_hexagonOf_comp (v : ZMod 6 → Fin 2 → ℝ) :
    hexagonOf (fun k ↦ A (v k)) = A '' hexagonOf v := by
  rw [hexagonOf, hexagonOf]
  have h : (A : (Fin 2 → ℝ) → (Fin 2 → ℝ)) '' convexHull ℝ (range v) =
      convexHull ℝ (A '' range v) :=
    LinearMap.image_convexHull (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (range v)
  rw [h, ← range_comp]
  rfl

lemma bdy_isCSHexagon_comp (hδ : 0 < δ) (hA : ∀ x y, det2 (A x) (A y) = δ * det2 x y)
    {v : ZMod 6 → Fin 2 → ℝ} (hv : IsCSHexagon v) : IsCSHexagon fun k ↦ A (v k) := by
  intro j
  obtain ⟨h1, h2, h3⟩ := hv j
  refine ⟨by simp [h1], by rw [hA]; positivity, ?_⟩
  rw [← map_sub, ← map_sub, hA]
  positivity

lemma bdy_isLeastAreaHexagon_image (hδ : 0 < δ) (hA : ∀ x y, det2 (A x) (A y) = δ * det2 x y)
    {K : Set (Fin 2 → ℝ)} {v : ZMod 6 → Fin 2 → ℝ} (hv : IsLeastAreaHexagon K v) :
    IsLeastAreaHexagon (A '' K) fun k ↦ A (v k) := by
  obtain ⟨hcs, hsub, hmin⟩ := hv
  refine ⟨bdy_isCSHexagon_comp A hδ hA hcs, ?_, fun w hw hKw ↦ ?_⟩
  · rw [bdy_hexagonOf_comp]; exact image_mono hsub
  · have hA' := bdy_symm_det2 A hδ.ne' hA
    have hw' := bdy_isCSHexagon_comp A.symm (inv_pos.2 hδ) hA' hw
    have hKw' : K ⊆ hexagonOf fun k ↦ A.symm (w k) := by
      rw [bdy_hexagonOf_comp]
      intro x hx
      exact ⟨A x, hKw ⟨x, hx, rfl⟩, A.symm_apply_apply x⟩
    have := hmin _ hw' hKw'
    rw [bdy_hexagonOf_comp, bdy_volume_image A hA]
    have e : hexagonOf w = A '' hexagonOf fun k ↦ A.symm (w k) := by
      rw [bdy_hexagonOf_comp, ← image_comp]
      simp
    rw [e, bdy_volume_image A hA]
    gcongr

lemma bdy_isConvexDisk_image {K : Set (Fin 2 → ℝ)} (hK : IsConvexDisk K) :
    IsConvexDisk (A '' K) := by
  obtain ⟨hconv, hcomp, hint⟩ := hK
  refine ⟨hconv.linear_image (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)), hcomp.image A.continuous, ?_⟩
  have h := A.toHomeomorph.image_interior K
  simp only [ContinuousLinearEquiv.coe_toHomeomorph] at h
  rw [← h]; exact hint.image _

/-- A lattice packing `K + L` gives the lattice packing `A K + A L` of the same density. -/
lemma bdy_latticePacking_image (hδ : 0 < δ) (hA : ∀ x y, det2 (A x) (A y) = δ * det2 x y)
    {K : Set (Fin 2 → ℝ)} (hK : IsConvexDisk K) {L : Submodule ℤ (Fin 2 → ℝ)}
    (hL : IsPlaneLattice L) (hKL : IsLatticePacking K L) :
    ∃ L', IsPlaneLattice L' ∧ IsLatticePacking (A '' K) L' ∧
      latticePackingDensity (A '' K) L' = latticePackingDensity K L := by
  have : DiscreteTopology L := hL.1
  have : IsZLattice ℝ L := ⟨hL.2⟩
  set L' := ZLattice.comap ℝ L A.symm.toLinearMap with hL'_def
  have hmem : ∀ x, x ∈ L' ↔ A.symm x ∈ L := fun x ↦ Iff.rfl
  have hL' : IsPlaneLattice L' := ⟨inferInstance, IsZLattice.span_top⟩
  have hpack : IsLatticePacking (A '' K) L' := by
    intro l hl l' hl' hne
    have e1 : ∀ m, (fun x ↦ x + m) '' (A '' K) = A '' ((fun x ↦ x + A.symm m) '' K) := by
      intro m
      rw [← image_comp, ← image_comp]
      congr 1
      ext x
      simp
    have hint : ∀ S, interior (A '' S) = A '' interior S := by
      intro S
      have h := A.toHomeomorph.image_interior S
      simp only [ContinuousLinearEquiv.coe_toHomeomorph] at h
      exact h.symm
    rw [e1, e1, hint, hint]
    exact (disjoint_image_iff A.injective).2
      (hKL _ ((hmem l).1 hl) _ ((hmem l').1 hl') fun h ↦ hne (A.symm.injective h))
  refine ⟨L', hL', hpack, ?_⟩
  rw [ch2_latticePackingDensity_eq (bdy_isConvexDisk_image A hK) hL' hpack,
    ch2_latticePackingDensity_eq hK hL hKL]
  have hvol : volume.real (A '' K) = δ * volume.real K := by
    rw [measureReal_def, measureReal_def, bdy_volume_image A hA, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos hδ]
  have hdet : latticeDet L' = δ * latticeDet L := by
    have hrank : Module.finrank ℤ L = 2 := by rw [ZLattice.rank ℝ L]; simp
    let b : Module.Basis (Fin 2) ℤ L := Module.finBasisOfFinrankEq ℤ L hrank
    let b' := b.ofZLatticeComap ℝ L A.symm.toLinearEquiv
    rw [latticeDet, latticeDet, ZLattice.covolume_eq_det L' b', ZLattice.covolume_eq_det L b,
      Matrix.det_fin_two, Matrix.det_fin_two]
    have hb' : ∀ i, (b' i : Fin 2 → ℝ) = A (b i) := fun i ↦ by
      rw [Module.Basis.ofZLatticeComap_apply]
      rfl
    simp only [Matrix.of_apply, Function.comp_apply, hb']
    have := hA (b 0) (b 1)
    simp only [det2] at this
    rw [this, abs_mul, abs_of_pos hδ]
  rw [hvol, hdet]
  have : latticeDet L ≠ 0 := by rw [latticeDet]; exact (ZLattice.covolume_pos L volume).ne'
  field_simp

end Invariance

/-! ### Reindexing hexagons -/

lemma bdy_isLeastAreaHexagon_shift {K : Set (Fin 2 → ℝ)} {v : ZMod 6 → Fin 2 → ℝ}
    (hv : IsLeastAreaHexagon K v) (k : ZMod 6) : IsLeastAreaHexagon K fun j ↦ v (j + k) := by
  have hrange : hexagonOf (fun j ↦ v (j + k)) = hexagonOf v := by
    rw [hexagonOf, hexagonOf]
    congr 1
    exact (Equiv.addRight k).surjective.range_comp v
  obtain ⟨hcs, hsub, hmin⟩ := hv
  refine ⟨fun j ↦ ?_, hrange ▸ hsub, fun w hw hKw ↦ hrange ▸ hmin w hw hKw⟩
  obtain ⟨h1, h2, h3⟩ := hcs (j + k)
  refine ⟨?_, ?_, ?_⟩
  · simpa [add_right_comm] using h1
  · simpa [add_right_comm] using h2
  · simpa [add_right_comm] using h3

lemma bdy_hexMidpoint_shift (v : ZMod 6 → Fin 2 → ℝ) (k j : ZMod 6) :
    hexMidpoint (fun i ↦ v (i + k)) j = hexMidpoint v (j + k) := by
  simp only [hexMidpoint, add_right_comm]

/-! ### The triangle `T₀` -/

/-- A point of the open edge `s₀* s₁*` of `T₀` is not an interior point of `T₀`. -/
lemma bdy_not_mem_interior_sixthTriangle {p : Fin 2 → ℝ}
    (hp : p ∈ openSegment ℝ (sixthRoot 0) (sixthRoot 1)) : p ∉ interior (sixthTriangle 0) := by
  have hpos : det2 (sixthRoot 0) (sixthRoot 1) = √3 / 2 := (bdy_isMultiPoint_sixthRoot 0).2.2
  set w := sixthRoot 0 - sixthRoot 1
  have hw : w ≠ 0 := by
    intro h
    have : sixthRoot 0 = sixthRoot 1 := sub_eq_zero.1 h
    have h' : det2 (sixthRoot 0) (sixthRoot 1) = 0 := by rw [this]; unfold det2; ring
    rw [hpos] at h'
    have : (0 : ℝ) < √3 / 2 := by positivity
    linarith
  have hlin : IsLinearMap ℝ (det2 w) :=
    ⟨fun x y ↦ by simp only [det2, Pi.add_apply]; ring,
      fun c x ↦ by simp only [det2, Pi.smul_apply, smul_eq_mul]; ring⟩
  have h3 : (0 : ℝ) < √3 / 2 := by positivity
  refine bdy_not_mem_interior hw (c := det2 w (sixthRoot 0)) (fun z hz ↦ ?_) ?_
  · have hsub : sixthTriangle 0 ⊆ {z | det2 w (sixthRoot 0) ≤ det2 w z} := by
      refine convexHull_min ?_ (convex_halfSpace_ge hlin _)
      intro z hz
      simp only [zero_add, mem_insert_iff, mem_singleton_iff] at hz
      simp only [mem_ofPred_eq]
      rcases hz with rfl | rfl | rfl
      · exact le_rfl
      · simp only [w, det2, Pi.sub_apply] at hpos ⊢; nlinarith [hpos]
      · simp only [w, det2, Pi.sub_apply, Pi.add_apply] at hpos ⊢; nlinarith [hpos]
    exact hsub hz
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
    simp only [w, det2, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    ring

section Invariance

variable (A : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) {δ : ℝ}

/-- The greatest lattice packing density is invariant under orientation-preserving linear maps. -/
lemma bdy_greatestLatticePackingDensity_image (hδ : 0 < δ)
    (hA : ∀ x y, det2 (A x) (A y) = δ * det2 x y) {K : Set (Fin 2 → ℝ)} (hK : IsConvexDisk K) :
    greatestLatticePackingDensity (A '' K) = greatestLatticePackingDensity K := by
  have hsub : ∀ (B : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) {ε : ℝ}, 0 < ε →
      (∀ x y, det2 (B x) (B y) = ε * det2 x y) → ∀ {K' : Set (Fin 2 → ℝ)}, IsConvexDisk K' →
      {d | ∃ L, IsPlaneLattice L ∧ IsLatticePacking K' L ∧ latticePackingDensity K' L = d} ⊆
        {d | ∃ L, IsPlaneLattice L ∧ IsLatticePacking (B '' K') L ∧
          latticePackingDensity (B '' K') L = d} := by
    rintro B ε hε hB K' hK' d ⟨L, hL, hKL, rfl⟩
    exact bdy_latticePacking_image B hε hB hK' hL hKL
  rw [greatestLatticePackingDensity, greatestLatticePackingDensity]
  congr 1
  apply Subset.antisymm
  · have := hsub A.symm (inv_pos.2 hδ) (bdy_symm_det2 A hδ.ne' hA) (bdy_isConvexDisk_image A hK)
    rwa [A.symm_image_image] at this
  · exact hsub A hδ hA hK

/-- The image of a worst disk under an orientation-preserving linear map is a worst disk. -/
lemma bdy_isWorstLatticeDisk_image (hδ : 0 < δ) (hA : ∀ x y, det2 (A x) (A y) = δ * det2 x y)
    {K : Set (Fin 2 → ℝ)} (hK : IsWorstLatticeDisk K) : IsWorstLatticeDisk (A '' K) := by
  obtain ⟨hK1, hK2⟩ := hK
  refine ⟨bdy_isCCSDisk_image A hK1, fun K' hK' ↦ ?_⟩
  rw [bdy_greatestLatticePackingDensity_image A hδ hA ⟨hK1.1, hK1.2.1, hK1.2.2.1⟩]
  exact hK2 K' hK'

end Invariance

/-- **No edge of an inscribed critical hexagon lies on the boundary** (the use of Lemma 2.2.6 in
the proof of Lemma 2.4.2). Let `K` have the worst greatest packing density and `v` be a critical
hexagon of `K`, with edge midpoints `m_j`. Then no point strictly between `m_j` and `m_{j+1}` lies
on the boundary of `K`. Normalize by the linear map `A` with `A m_j = s_j*` (circle
representation): a boundary point `A p` strictly between `s₀*` and `s₁*` is the midpoint of an edge
of a critical hexagon (Lemma 2.2.7), so by Lemma 2.2.6 it lies in the interior of `T₀`; but it lies
on the edge `s₀* s₁*` of `T₀`. -/
lemma bdy_not_mem_frontier_of_openSegment {K : Set (Fin 2 → ℝ)} (hK : IsWorstDisk K)
    {v : ZMod 6 → Fin 2 → ℝ} (hv : IsLeastAreaHexagon K v) (j : ZMod 6) {p : Fin 2 → ℝ}
    (hp : p ∈ openSegment ℝ (hexMidpoint v j) (hexMidpoint v (j + 1))) : p ∉ frontier K := by
  intro hpK
  set w := fun i ↦ v (i + j) with hw_def
  have hw := bdy_isLeastAreaHexagon_shift hv j
  have hwm : ∀ i, hexMidpoint w i = hexMidpoint v (i + j) := bdy_hexMidpoint_shift v j
  have hm0 : hexMidpoint w 0 = hexMidpoint v j := by rw [hwm, zero_add]
  have hm1 : hexMidpoint w 1 = hexMidpoint v (j + 1) := by rw [hwm, add_comm]
  have hcpos : 0 < det2 (hexMidpoint w 0) (hexMidpoint w 1) := by
    have := bdy_det2_hexMidpoint_pos hw.1 0; rwa [zero_add] at this
  have hc := hcpos.ne'
  have hs3 : det2 (sixthRoot 0) (sixthRoot 1) = √3 / 2 := (bdy_isMultiPoint_sixthRoot 0).2.2
  have hspos : 0 < det2 (sixthRoot 0) (sixthRoot 1) := by rw [hs3]; positivity
  have hs := hspos.ne'
  set A := bdyNormalize hc hs
  have hδ : 0 < det2 (sixthRoot 0) (sixthRoot 1) / det2 (hexMidpoint w 0) (hexMidpoint w 1) :=
    div_pos hspos hcpos
  have hA := bdy_normalize_det2 hc hs
  -- `A m_i = s_i*`
  have hAm : ∀ i, A (hexMidpoint w i) = sixthRoot i := by
    refine bdy_seq_eq (fun k ↦ ?_) (fun k ↦ bdy_mp_succ bdy_isMultiPoint_sixthRoot k)
      (bdy_normalize_zero hc hs) (bdy_normalize_one hc hs)
    rw [bdy_hexMidpoint_succ hw.1 k, map_add]
  -- the normalized disk is a worst disk with a critical hexagon in circle representation
  have hKL : IsWorstLatticeDisk (A '' K) :=
    bdy_isWorstLatticeDisk_image A hδ hA (ch2_isWorstLatticeDisk_iff_isWorstDisk.2 hK)
  have hK' : IsWorstDisk (A '' K) := ch2_isWorstLatticeDisk_iff_isWorstDisk.1 hKL
  have hstar : ∃ w', IsLeastAreaHexagon (A '' K) w' ∧ ∀ i, hexMidpoint w' i = sixthRoot i :=
    ⟨fun i ↦ A (w i), bdy_isLeastAreaHexagon_image A hδ hA hw,
      fun i ↦ by rw [bdy_hexMidpoint_comp, hAm]⟩
  -- `A p` is a boundary point strictly between `s₀*` and `s₁*`
  have hAp : A p ∈ openSegment ℝ (sixthRoot 0) (sixthRoot 1) := by
    rw [← hm0, ← hm1] at hp
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
    exact ⟨a, b, ha, hb, hab, by rw [map_add, map_smul, map_smul, hAm, hAm]⟩
  have hApK : A p ∈ frontier (A '' K) := by
    rw [bdy_frontier_image]; exact mem_image_of_mem A hpK
  -- `A p` is the midpoint of an edge of a critical hexagon (Lemma 2.2.7)
  obtain ⟨H, ⟨v', hv', -, k, hk⟩, -⟩ := (lemma2_2_7 hK').1 (A p) hApK
  have hv'' := bdy_isLeastAreaHexagon_shift hv' k
  have h0 : hexMidpoint (fun i ↦ v' (i + k)) 0 = A p := by
    rw [bdy_hexMidpoint_shift, zero_add, hk]
  have hne : sixthRoot 0 ≠ sixthRoot 1 := fun h ↦ hs (by rw [h]; unfold det2; ring)
  have hT : A p ∈ sixthTriangle 0 \ {sixthRoot 0, sixthRoot 1} := by
    refine ⟨?_, ?_⟩
    · have : segment ℝ (sixthRoot 0) (sixthRoot 1) ⊆ sixthTriangle 0 :=
        segment_subset_convexHull (by simp) (by simp)
      exact this (openSegment_subset_segment _ _ _ hAp)
    · simp only [mem_insert_iff, mem_singleton_iff, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [h] at hAp; exact hne (left_mem_openSegment_iff.1 hAp)
      · rw [h] at hAp; exact hne (right_mem_openSegment_iff.1 hAp)
  -- Lemma 2.2.6: `A p` lies in the interior of `T₀`
  have hint := lemma2_2_6 hKL hstar hv'' (h0 ▸ hT) 0
  rw [h0] at hint
  exact bdy_not_mem_interior_sixthTriangle hAp hint

/-! ### Multi-points on the boundary of a worst disk -/

/-- Points with equal `det(p, ·)` and `det(·, q)`, where `det(p, q) ≠ 0`, coincide. -/
lemma bdy_eq_of_det2_eq {p q x y : Fin 2 → ℝ} (hpq : det2 p q ≠ 0)
    (h1 : det2 p x = det2 p y) (h2 : det2 x q = det2 y q) : x = y := by
  refine sub_eq_zero.1 (bdy_eq_zero_of_det2 hpq ?_ ?_)
  · unfold det2 at *; simp only [Pi.sub_apply]; linarith
  · unfold det2 at *; simp only [Pi.sub_apply]; linarith

/-- On a line `det(p, ·) = const`, ordered by the coordinate `det(·, q)` (`det(p, q) ≠ 0`), a point
strictly between two others lies in the open segment between them. -/
lemma bdy_mem_openSegment {p q a x b : Fin 2 → ℝ} (hpq : det2 p q ≠ 0)
    (hx : det2 p x = det2 p a) (hb : det2 p b = det2 p a) (h1 : det2 a q < det2 x q)
    (h2 : det2 x q < det2 b q) : x ∈ openSegment ℝ a b := by
  have hden : 0 < det2 b q - det2 a q := by linarith
  set θ := (det2 x q - det2 a q) / (det2 b q - det2 a q) with hθ_def
  have hθ0 : 0 < θ := div_pos (by linarith) hden
  have hθ1 : θ < 1 := (div_lt_one hden).2 (by linarith)
  have hθ : θ * (det2 b q - det2 a q) = det2 x q - det2 a q := div_mul_cancel₀ _ hden.ne'
  refine ⟨1 - θ, θ, by linarith, hθ0, by ring, ?_⟩
  refine bdy_eq_of_det2_eq hpq ?_ ?_
  · simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hb ⊢
    linear_combination θ * hb - hx
  · simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hθ ⊢
    linear_combination hθ

/-- A boundary point strictly between two points of `K` on the line `det(p, ·) = h` makes this line
a support line; this is impossible if `K` has points on both sides of it. -/
lemma bdy_false_of_mem_openSegment {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K)
    {p a b y z₁ z₂ : Fin 2 → ℝ} {h : ℝ} (hp : p ≠ 0) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b)
    (hpa : det2 p a = h) (hpb : det2 p b = h) (hy : y ∈ openSegment ℝ a b)
    (hyK : y ∈ frontier K) (hz₁ : z₁ ∈ K) (hz₂ : z₂ ∈ K) (h₁ : det2 p z₁ < h)
    (h₂ : h < det2 p z₂) : False := by
  obtain ⟨f, hfi, hfK⟩ := bdy_exists_support hK hyK
  obtain ⟨hfa, hfb⟩ := bdy_support_eq_of_openSegment hfK ha hb hy
  -- `f` vanishes on `a - b`, a nonzero multiple of `p`
  have he : det2 (a - b) p = 0 := by unfold det2 at *; simp only [Pi.sub_apply]; linarith
  have hlam := bdy_eq_smul_of_det2_eq_zero hp he
  set c := ((a - b) 0 * p 0 + (a - b) 1 * p 1) / (p 0 ^ 2 + p 1 ^ 2)
  have hc0 : c ≠ 0 := fun h0 ↦ hab (sub_eq_zero.1 (by rw [hlam, h0, zero_smul]))
  have hfp : f p = 0 := by
    have : f (a - b) = 0 := by rw [map_sub, hfa, hfb, sub_self]
    rw [hlam, map_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hc0
  have key := bdy_dual_eq_det2 f hfp
  set κ := f (Pi.single 1 1) * p 0 - f (Pi.single 0 1) * p 1
  have hp2 := bdy_sq_pos hp
  have hy' : det2 p y = h := by
    obtain ⟨α, β, -, -, hαβ, rfl⟩ := hy
    simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpa hpb ⊢
    linear_combination α * hpa + β * hpb + h * hαβ
  have j : ∀ z ∈ K, κ * det2 p z ≤ κ * h := by
    intro z hz
    have e1 := key z
    have e2 := key y
    rw [hy'] at e2
    have := mul_le_mul_of_nonneg_left (hfK z hz) hp2.le
    linarith
  have j1 := j z₁ hz₁
  have j2 := j z₂ hz₂
  have hκ : κ = 0 := by nlinarith
  obtain ⟨z, hz⟩ := hK.2.2.1
  have e1 := key z
  have e2 := key y
  rw [hκ, zero_mul] at e1 e2
  have := hfi z hz
  have hfz : f z = 0 := (mul_eq_zero.1 e1).resolve_left hp2.ne'
  have hfy : f y = 0 := (mul_eq_zero.1 e2).resolve_left hp2.ne'
  linarith

/-- Two inscribed "trapezoids" at different heights are impossible: if `a₁ = a₂ + p` with
`a₁, a₂ ∈ ∂K` at height `det(p, a₁) = h₁ > 0`, and `b₁ = b₂ + p` with `b₁, b₂ ∈ K` at a greater
height `h₂`, then the chord of `K` at height `h₁` is longer than `|p|` (it contains a chord of the
trapezoid `-p, p, b₁, b₂`), so `a₁` or `a₂` lies strictly between two points of `K` on that
chord, which is impossible since `K` has points above and below it. -/
lemma bdy_false_of_two_levels {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K)
    {p a₁ a₂ b₁ b₂ : Fin 2 → ℝ} (hp : p ≠ 0) (hpK : p ∈ K) (hnpK : -p ∈ K)
    (ha₁ : a₁ ∈ frontier K) (ha₂ : a₂ ∈ frontier K) (ha : a₁ = a₂ + p) (hb₁ : b₁ ∈ K)
    (hb₂ : b₂ ∈ K) (hb : b₁ = b₂ + p) (h₁ : 0 < det2 p a₁) (h₁₂ : det2 p a₁ < det2 p b₁) :
    False := by
  have hpp : det2 p p = 0 := by unfold det2; ring
  set H₁ := det2 p a₁ with hH₁
  set H₂ := det2 p b₁ with hH₂
  have hH₂pos : 0 < H₂ := by linarith
  set l := H₁ / H₂ with hl
  have hl0 : 0 < l := div_pos h₁ hH₂pos
  have hl1 : l < 1 := (div_lt_one hH₂pos).2 h₁₂
  have hlH : l * H₂ = H₁ := div_mul_cancel₀ _ hH₂pos.ne'
  set x := (1 - l) • (-p) + l • b₂ with hx_def
  set z := (1 - l) • p + l • b₁ with hz_def
  have hx : x ∈ K := hK.1 hnpK hb₂ (by linarith) hl0.le (by ring)
  have hz : z ∈ K := hK.1 hpK hb₁ (by linarith) hl0.le (by ring)
  -- heights
  have hpb₂ : det2 p b₂ = H₂ := by
    rw [hH₂, hb]; unfold det2 at hpp ⊢; simp only [Pi.add_apply]; linarith
  have hpa₂ : det2 p a₂ = H₁ := by
    rw [hH₁, ha]; unfold det2 at hpp ⊢; simp only [Pi.add_apply]; linarith
  have hpx : det2 p x = H₁ := by
    rw [← hlH, ← hpb₂]; simp only [x, det2, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul]; ring
  have hpz : det2 p z = H₁ := by
    rw [← hlH, hH₂]; simp only [z, det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  -- the coordinate `ξ = det(·, b₁)` along the chord
  have hpq : det2 p b₁ ≠ 0 := hH₂pos.ne'
  have hξa : det2 a₁ b₁ = det2 a₂ b₁ + H₂ := by
    rw [hH₂, ha]; unfold det2; simp only [Pi.add_apply]; ring
  have hξb : det2 b₂ b₁ = -H₂ := by
    rw [hH₂, hb]; unfold det2; simp only [Pi.add_apply]; ring
  have hξz : det2 z b₁ = det2 x b₁ + (2 - l) * H₂ := by
    have hbb : det2 b₁ b₁ = 0 := by unfold det2; ring
    have e1 : det2 z b₁ = (1 - l) * det2 p b₁ + l * det2 b₁ b₁ := by
      simp only [z, det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e2 : det2 x b₁ = -(1 - l) * det2 p b₁ + l * det2 b₂ b₁ := by
      simp only [x, det2, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    rw [e1, e2, hbb, hξb, ← hH₂]; ring
  have h0K := bdy_zero_mem hK
  have h00 : det2 p 0 = 0 := by unfold det2; simp
  by_cases hc : det2 x b₁ < det2 a₂ b₁
  · -- `a₂` lies strictly between `x` and `a₁`
    have hmem := bdy_mem_openSegment hpq (a := x) (x := a₂) (b := a₁) (by rw [hpa₂, hpx])
      (by rw [hpx]) hc (by rw [hξa]; linarith)
    exact bdy_false_of_mem_openSegment hK hp hx (hK.2.1.isClosed.frontier_subset ha₁)
      (fun h ↦ by rw [h] at hc; rw [hξa] at hc; linarith) hpx rfl hmem ha₂ h0K hb₁
      (by rw [h00]; exact h₁) h₁₂
  · -- `a₁` lies strictly between `a₂` and `z`
    push Not at hc
    have hmem := bdy_mem_openSegment hpq (a := a₂) (x := a₁) (b := z) (by rw [hpa₂])
      (by rw [hpz, hpa₂]) (by rw [hξa]; linarith) (by rw [hξa, hξz]; nlinarith)
    exact bdy_false_of_mem_openSegment hK hp (hK.2.1.isClosed.frontier_subset ha₂) hz
      (fun h ↦ by rw [← h] at hξz; nlinarith) hpa₂ hpz hmem ha₁ h0K hb₁
      (by rw [h00]; exact h₁) h₁₂

/-- **A multi-point on the boundary of a worst disk is the set of edge midpoints of a critical
hexagon.** If `v` is a critical hexagon of `K` whose edge midpoints `m_j` lie on the boundary, and
`s` is a multi-point on the boundary with `s₀ = m₀`, then `s = m`. Both `s₁, s₂` and `m₁, m₂` are
chords of the boundary parallel to `p = s₀` with `s₁ - s₂ = m₁ - m₂ = p`: at different heights
this contradicts convexity (`bdy_false_of_two_levels`), and at the same height they overlap, which
puts a point strictly between `m₁` and `m₂` on the boundary, contrary to
`bdy_not_mem_frontier_of_openSegment`. -/
lemma bdy_eq_hexMidpoint {K : Set (Fin 2 → ℝ)} (hK : IsWorstDisk K)
    {v : ZMod 6 → Fin 2 → ℝ} (hv : IsLeastAreaHexagon K v)
    (hvK : ∀ j, hexMidpoint v j ∈ frontier K) {s : ZMod 6 → Fin 2 → ℝ} (hs : IsMultiPoint s)
    (hsK : ∀ j, s j ∈ frontier K) (h0 : s 0 = hexMidpoint v 0) :
    ∀ j, s j = hexMidpoint v j := by
  have hK' := hK.1
  have hmem : ∀ x ∈ frontier K, x ∈ K := fun x hx ↦ hK'.2.1.isClosed.frontier_subset hx
  set m := hexMidpoint v with hm_def
  set p := s 0 with hp_def
  have hs1 : s 1 = s 2 + p := by
    have := bdy_mp_succ hs 0; rw [zero_add, zero_add] at this; rw [this, add_comm]
  have hm1 : m 1 = m 2 + p := by
    have := bdy_hexMidpoint_succ hv.1 0; rw [zero_add, zero_add] at this
    change hexMidpoint v 1 = hexMidpoint v 2 + p
    rw [this, add_comm, h0]
  have hd : det2 p (s 1) = √3 / 2 := (hs 0).2.2
  have hcpos : 0 < det2 p (m 1) := by
    have := bdy_det2_hexMidpoint_pos hv.1 0; rw [zero_add] at this; rw [h0]; exact this
  have hp : p ≠ 0 := fun h ↦ by
    rw [h] at hd; simp only [det2, Pi.zero_apply, zero_mul, sub_zero] at hd
    have : (0 : ℝ) < √3 / 2 := by positivity
    linarith
  have hpK : p ∈ K := hmem _ (hsK 0)
  have hnpK : -p ∈ K := hK'.2.2.2 p hpK
  have hpp : det2 p p = 0 := by unfold det2; ring
  have key : s 1 = m 1 := by
    rcases lt_trichotomy (det2 p (s 1)) (det2 p (m 1)) with hlt | heq | hgt
    · exact (bdy_false_of_two_levels hK' hp hpK hnpK (hsK 1) (hsK 2) hs1 (hmem _ (hvK 1))
        (hmem _ (hvK 2)) hm1 (by rw [hd]; positivity) hlt).elim
    · -- the same height: `ξ = det(·, m₁)` orders the chord
      set c := det2 p (m 1) with hc_def
      have hpq : det2 p (m 1) ≠ 0 := hcpos.ne'
      have hls2 : det2 p (s 2) = c := by
        rw [← heq, hs1]; unfold det2 at hpp ⊢; simp only [Pi.add_apply]; linarith
      have hlm2 : det2 p (m 2) = c := by
        rw [hc_def, hm1]; unfold det2 at hpp ⊢; simp only [Pi.add_apply]; linarith
      have hξm1 : det2 (m 1) (m 1) = 0 := by unfold det2; ring
      have hξm2 : det2 (m 2) (m 1) = -c := by
        rw [hc_def, hm1]; unfold det2; simp only [Pi.add_apply]; ring
      have hξs1 : det2 (s 1) (m 1) = det2 (s 2) (m 1) + c := by
        rw [hc_def, hs1]; unfold det2; simp only [Pi.add_apply]; ring
      set z := (1 / 2 : ℝ) • m 1 + (1 / 2 : ℝ) • m 2 with hz_def
      have hz : z ∉ frontier K := by
        refine bdy_not_mem_frontier_of_openSegment hK hv 1 ?_
        exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      have hlz : det2 p z = c := by
        have e : det2 p z = (1 / 2) * det2 p (m 1) + (1 / 2) * det2 p (m 2) := by
          simp only [z, det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [e, hlm2, ← hc_def]; ring
      have hξz : det2 z (m 1) = -c / 2 := by
        have e : det2 z (m 1) = (1 / 2) * det2 (m 1) (m 1) + (1 / 2) * det2 (m 2) (m 1) := by
          simp only [z, det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [e, hξm1, hξm2]; ring
      rcases lt_trichotomy (det2 (s 2) (m 1)) (det2 (m 2) (m 1)) with h | h | h
      · -- `m₂` lies strictly between `s₂` and `m₁`
        exfalso
        have hm2 := bdy_mem_openSegment hpq (a := s 2) (x := m 2) (b := m 1)
          (by rw [hlm2, hls2]) (by rw [hls2]) h (by rw [hξm2, hξm1]; linarith)
        have hsub := bdy_openSegment_subset_frontier hK' (hmem _ (hsK 2)) (hmem _ (hvK 1)) hm2
          (hvK 2)
        exact hz (hsub (bdy_mem_openSegment hpq (by rw [hlz, hls2]) (by rw [hls2])
          (by rw [hξz]; linarith) (by rw [hξz, hξm1]; linarith)))
      · have h2 : s 2 = m 2 := bdy_eq_of_det2_eq hpq (by rw [hls2, hlm2]) h
        rw [hs1, hm1, h2]
      · -- `m₁` lies strictly between `m₂` and `s₁`
        exfalso
        have hm1' := bdy_mem_openSegment hpq (a := m 2) (x := m 1) (b := s 1)
          (by rw [hlm2]) (by rw [heq, hlm2]) (by rw [hξm2, hξm1]; linarith)
          (by rw [hξm1, hξs1]; linarith)
        have hsub := bdy_openSegment_subset_frontier hK' (hmem _ (hvK 2)) (hmem _ (hsK 1)) hm1'
          (hvK 1)
        exact hz (hsub (bdy_mem_openSegment hpq (by rw [hlz, hlm2]) (by rw [heq, hlm2])
          (by rw [hξz, hξm2]; linarith) (by rw [hξz, hξs1]; linarith)))
    · exact (bdy_false_of_two_levels hK' hp hpK hnpK (hvK 1) (hvK 2) hm1 (hmem _ (hsK 1))
        (hmem _ (hsK 2)) hs1 hcpos hgt).elim
  exact bdy_seq_eq (bdy_mp_succ hs) (bdy_hexMidpoint_succ hv.1) h0 key

/-- Polar form of a nonzero vector of the plane. -/
lemma bdy_polar {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : ℝ, x = ρ • ![Real.cos θ, Real.sin θ] := by
  set z : ℂ := ⟨x 0, x 1⟩
  have hz : z ≠ 0 := by
    intro h
    apply hx
    have h0 : x 0 = 0 := congrArg Complex.re h
    have h1 : x 1 = 0 := congrArg Complex.im h
    ext i; fin_cases i <;> simp [h0, h1]
  refine ⟨‖z‖, norm_pos_iff.2 hz, Complex.arg z, ?_⟩
  have h1 := Complex.norm_mul_cos_arg z
  have h2 := Complex.norm_mul_sin_arg z
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
    rw [h1]
  · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      smul_eq_mul]
    rw [h2]

/-- Two boundary points in the same direction from the origin coincide. -/
lemma bdy_eq_of_polar {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {x y u : Fin 2 → ℝ}
    (hx : x ∈ frontier K) (hy : y ∈ frontier K) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hxu : x = ρ • u) (hyu : y = r • u) : y = x := by
  refine bdy_eq_of_smul hK hx hy (div_pos hr hρ) ?_
  rw [hyu, hxu, smul_smul, div_mul_cancel₀ _ hρ.ne']

/-- A boundary point of a centrally symmetric convex disk is not the origin. -/
lemma bdy_ne_zero_of_mem_frontier {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {x : Fin 2 → ℝ}
    (hx : x ∈ frontier K) : x ≠ 0 := by
  rintro rfl
  exact hx.2 (bdy_zero_mem_interior hK)

/-- The second part of Lemma 2.2.7 in the form used here: the polar angle `φ_j(θ)` of the midpoint
`s_j` of the critical hexagon at the boundary point of angle `θ`, with `s_j = r (cos φ_j(θ),
sin φ_j(θ))`, `r > 0` real. -/
lemma bdy_lemma2_2_7_polar {K : Set (Fin 2 → ℝ)} (hK : IsWorstDisk K) :
    ∃ φ : ZMod 6 → ℝ → ℝ, φ 0 = id ∧
      (∀ j, Continuous (φ j) ∧ ∀ θ, φ j (θ + 2 * π) = φ j θ + 2 * π) ∧
      ∀ θ, ∃ v, IsLeastAreaHexagon K v ∧ ∀ j, hexMidpoint v j ∈ frontier K ∧
        ∃ r : ℝ, 0 < r ∧ hexMidpoint v j = r • ![Real.cos (φ j θ), Real.sin (φ j θ)] := by
  obtain ⟨φ, hφ0, hφ, hφv⟩ := (lemma2_2_7 hK).2
  refine ⟨φ, hφ0, fun j ↦ ⟨(hφ j).1, (hφ j).2.2⟩, fun θ ↦ ?_⟩
  obtain ⟨v, hv, hvm⟩ := hφv θ
  refine ⟨v, hv, fun j ↦ ⟨(hvm j).1, ?_⟩⟩
  obtain ⟨r, hr, hvj⟩ := (hvm j).2
  exact ⟨r, by exact_mod_cast hr, by simpa using hvj⟩

/-- **Every boundary point of a worst disk is the midpoint of edge `0` of a critical hexagon whose
edge midpoints all lie on the boundary** (Lemma 2.2.7). -/
lemma bdy_exists_hexagon {K : Set (Fin 2 → ℝ)} (hK : IsWorstDisk K) {x : Fin 2 → ℝ}
    (hx : x ∈ frontier K) :
    ∃ v, IsLeastAreaHexagon K v ∧ (∀ j, hexMidpoint v j ∈ frontier K) ∧ hexMidpoint v 0 = x := by
  obtain ⟨φ, hφ0, -, hφv⟩ := bdy_lemma2_2_7_polar hK
  obtain ⟨ρ, hρ, θ, hxθ⟩ := bdy_polar (bdy_ne_zero_of_mem_frontier hK.1 hx)
  obtain ⟨v, hv, hvm⟩ := hφv θ
  obtain ⟨hv0K, r, hr, hv0⟩ := hvm 0
  rw [hφ0, id] at hv0
  exact ⟨v, hv, fun j ↦ (hvm j).1, bdy_eq_of_polar hK.1 hx hv0K hρ hr hxθ hv0⟩

/-- **The curves `σ_j` cover the boundary.** For a multi-curve `σ` on the boundary of a worst disk
whose curve `σ₀` covers the boundary, each `σ_j` covers it: by Lemma 2.2.7, the midpoint `s_j`
of the critical hexagon at the boundary point of angle `θ` lies at the angle `φ_j(θ)`, and
`φ_j` takes every value modulo `2π`. -/
lemma bdy_range_eq {K : Set (Fin 2 → ℝ)} (hK : IsWorstDisk K) {σ : ZMod 6 → ℝ → Fin 2 → ℝ}
    (hσm : ∀ t, IsMultiPoint fun j ↦ σ j t) (hσK : ∀ j t, σ j t ∈ frontier K)
    (hσ₀ : range (σ 0) = frontier K) (j : ZMod 6) : range (σ j) = frontier K := by
  refine Subset.antisymm (range_subset_iff.2 (hσK j)) fun q hq ↦ ?_
  obtain ⟨φ, -, hφ, hφv⟩ := bdy_lemma2_2_7_polar hK
  obtain ⟨ρ, hρ, θq, hqθ⟩ := bdy_polar (bdy_ne_zero_of_mem_frontier hK.1 hq)
  obtain ⟨hc, hper⟩ := hφ j
  set y := toIcoMod two_pi_pos (φ j 0) θq with hy_def
  have hy := toIcoMod_mem_Ico two_pi_pos (φ j 0) θq
  have hper0 : φ j (2 * π) = φ j 0 + 2 * π := by have := hper 0; rwa [zero_add] at this
  obtain ⟨θ, -, hθ⟩ : y ∈ φ j '' Icc 0 (2 * π) :=
    intermediate_value_Icc two_pi_pos.le hc.continuousOn ⟨hy.1, by rw [hper0]; exact hy.2.le⟩
  obtain ⟨v, hv, hvm⟩ := hφv θ
  obtain ⟨hvjK, r, hr, hvj⟩ := hvm j
  have hcos : Real.cos y = Real.cos θq := by
    rw [hy_def, toIcoMod, zsmul_eq_mul]; exact Real.cos_sub_int_mul_two_pi θq _
  have hsin : Real.sin y = Real.sin θq := by
    rw [hy_def, toIcoMod, zsmul_eq_mul]; exact Real.sin_sub_int_mul_two_pi θq _
  rw [hθ, hcos, hsin] at hvj
  have hvq : hexMidpoint v j = q := bdy_eq_of_polar hK.1 hq hvjK hρ hr hqθ hvj
  obtain ⟨t, ht⟩ : hexMidpoint v 0 ∈ range (σ 0) := by rw [hσ₀]; exact (hvm 0).1
  have := bdy_eq_hexMidpoint hK hv (fun i ↦ (hvm i).1) (hσm t) (fun i ↦ hσK i t) ht
  exact ⟨t, (this j).trans hvq⟩

/-- `-x` lies on the boundary of a centrally symmetric disk when `x` does. -/
lemma bdy_neg_mem_frontier {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {x : Fin 2 → ℝ}
    (hx : x ∈ frontier K) : -x ∈ frontier K := by
  have hKn : (Homeomorph.neg (Fin 2 → ℝ)) ⁻¹' K = K := by
    ext y
    exact ⟨fun h ↦ by simpa using hK.2.2.2 _ h, fun h ↦ hK.2.2.2 y h⟩
  have h := (Homeomorph.neg (Fin 2 → ℝ)).preimage_frontier K
  rw [hKn] at h
  rw [← h] at hx
  simpa using hx

/-- The reflected curve `t ↦ -γ(t)` of a positively oriented boundary parameterization of a
centrally symmetric disk is again one. -/
lemma bdy_isPositiveBoundaryParam_neg {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K)
    {γ : ℝ → Fin 2 → ℝ} (hγ : IsPositiveBoundaryParam K γ) :
    IsPositiveBoundaryParam K fun t ↦ -γ t := by
  obtain ⟨hC, hreg, hrange, hor⟩ := hγ
  have hd : ∀ t, deriv (fun t ↦ -γ t) t = -deriv γ t := fun t ↦
    ((hC.differentiable (by norm_num) t).hasDerivAt.neg).deriv
  refine ⟨hC.neg, fun t ↦ by rw [hd]; exact neg_ne_zero.2 (hreg t), ?_, fun t ↦ ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      exact bdy_neg_mem_frontier hK (hrange ▸ mem_range_self t)
    · intro x hx
      obtain ⟨t, ht⟩ : -x ∈ range γ := by rw [hrange]; exact bdy_neg_mem_frontier hK hx
      exact ⟨t, by simp [ht]⟩
  · rw [hd]
    have := hor t
    simp only [det2, Pi.neg_apply] at this ⊢
    linarith

/-! ### Hyperbolic arcs and the curvature of the boundary -/

/-- **Local solutions of the hyperbola equation.** If `c ≠ 0`, then for every small `ξ` the equation
`c η + k ξ² + a ξ η + b η² = 0` has a solution `η` with `|η| ≤ M ξ²`, `M = 2|k|/|c| + 1`. -/
lemma bdy_hyperbola_local {c k a b : ℝ} (hc : c ≠ 0) :
    ∀ᶠ ξ in 𝓝 (0 : ℝ), ∃ η, |η| ≤ (2 * |k| / |c| + 1) * ξ ^ 2 ∧
      c * η + k * ξ ^ 2 + a * ξ * η + b * η ^ 2 = 0 := by
  set M := 2 * |k| / |c| + 1 with hM
  have hcpos : 0 < |c| := abs_pos.2 hc
  have hM0 : 0 ≤ M := by positivity
  have hcM : |c| * M = 2 * |k| + |c| := by rw [hM]; field_simp
  set D := |a| * M + |b| * M ^ 2 + 1 with hD
  have hD0 : 0 < D := by positivity
  have hδ : 0 < min 1 ((|k| + |c|) / D) := lt_min one_pos (div_pos (by positivity) hD0)
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with ξ hξ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hξ
  have hξ1 : |ξ| < 1 := lt_of_lt_of_le hξ (min_le_left _ _)
  have hξD : |ξ| * D < |k| + |c| := by
    have := lt_of_lt_of_le hξ (min_le_right _ _)
    rwa [lt_div_iff₀ hD0] at this
  set g : ℝ → ℝ := fun η ↦ c * η + k * ξ ^ 2 + a * ξ * η + b * η ^ 2 with hg
  have hgc : Continuous g := by simp only [hg]; fun_prop
  -- the remainder `a ξ η + b η²` is small for `|η| ≤ M ξ²`
  have hR : ∀ η, |η| ≤ M * ξ ^ 2 → |a * ξ * η + b * η ^ 2| ≤ |ξ| * D * ξ ^ 2 := by
    intro η hη
    have hξ2 : ξ ^ 2 = |ξ| ^ 2 := (sq_abs ξ).symm
    have h1 : |a * ξ * η| ≤ |a| * M * |ξ| ^ 3 := by
      rw [abs_mul, abs_mul]
      calc |a| * |ξ| * |η| ≤ |a| * |ξ| * (M * ξ ^ 2) := by gcongr
        _ = |a| * M * |ξ| ^ 3 := by rw [hξ2]; ring
    have h2 : |b * η ^ 2| ≤ |b| * M ^ 2 * |ξ| ^ 3 := by
      rw [abs_mul, abs_pow]
      have : |η| ^ 2 ≤ (M * ξ ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hη 2
      calc |b| * |η| ^ 2 ≤ |b| * (M * ξ ^ 2) ^ 2 := by gcongr
        _ = |b| * M ^ 2 * |ξ| ^ 4 := by rw [hξ2]; ring
        _ ≤ |b| * M ^ 2 * |ξ| ^ 3 := by
          have : |ξ| ^ 4 ≤ |ξ| ^ 3 := by
            have h0 := abs_nonneg ξ
            nlinarith [pow_le_pow_left₀ h0 hξ1.le 3, pow_nonneg h0 3]
          gcongr
    calc |a * ξ * η + b * η ^ 2| ≤ |a * ξ * η| + |b * η ^ 2| := abs_add_le _ _
      _ ≤ |a| * M * |ξ| ^ 3 + |b| * M ^ 2 * |ξ| ^ 3 := add_le_add h1 h2
      _ ≤ |ξ| * D * ξ ^ 2 := by
          rw [hD, hξ2]; nlinarith [pow_nonneg (abs_nonneg ξ) 3, abs_nonneg ξ]
  have hη : ∀ η, |η| ≤ M * ξ ^ 2 →
      |k * ξ ^ 2 + a * ξ * η + b * η ^ 2| ≤ (2 * |k| + |c|) * ξ ^ 2 := by
    intro η hη
    have := hR η hη
    have hk : |k * ξ ^ 2| = |k| * ξ ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg ξ)]
    have hξD' : |ξ| * D * ξ ^ 2 ≤ (|k| + |c|) * ξ ^ 2 :=
      mul_le_mul_of_nonneg_right hξD.le (sq_nonneg ξ)
    calc |k * ξ ^ 2 + a * ξ * η + b * η ^ 2| = |k * ξ ^ 2 + (a * ξ * η + b * η ^ 2)| := by ring_nf
      _ ≤ |k * ξ ^ 2| + |a * ξ * η + b * η ^ 2| := abs_add_le _ _
      _ ≤ (2 * |k| + |c|) * ξ ^ 2 := by rw [hk]; nlinarith [sq_nonneg ξ, abs_nonneg k]
  have hMx : 0 ≤ M * ξ ^ 2 := by positivity
  have hlo : |(-(M * ξ ^ 2))| ≤ M * ξ ^ 2 := by rw [abs_neg, abs_of_nonneg hMx]
  have hhi : |M * ξ ^ 2| ≤ M * ξ ^ 2 := by rw [abs_of_nonneg hMx]
  have e1 := hη _ hlo
  have e2 := hη _ hhi
  have hcMx : |c| * (M * ξ ^ 2) = (2 * |k| + |c|) * ξ ^ 2 := by rw [← mul_assoc, hcM]
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · -- `c < 0`: `g` goes from `≥ 0` to `≤ 0`
    have hcx : c * (M * ξ ^ 2) = -((2 * |k| + |c|) * ξ ^ 2) := by
      rw [← hcMx, abs_of_neg hneg]; ring
    have g1 : 0 ≤ g (-(M * ξ ^ 2)) := by
      have := (abs_le.1 e1).1
      simp only [g]
      linarith
    have g2 : g (M * ξ ^ 2) ≤ 0 := by
      have := (abs_le.1 e2).2
      simp only [g]
      linarith
    obtain ⟨η, hηI, hη0⟩ := intermediate_value_Icc' (by linarith) hgc.continuousOn ⟨g2, g1⟩
    exact ⟨η, abs_le.2 ⟨hηI.1, hηI.2⟩, hη0⟩
  · have hcx : c * (M * ξ ^ 2) = (2 * |k| + |c|) * ξ ^ 2 := by
      rw [← hcMx, abs_of_pos hpos]
    have g1 : g (-(M * ξ ^ 2)) ≤ 0 := by
      have := (abs_le.1 e1).2
      simp only [g]
      linarith
    have g2 : 0 ≤ g (M * ξ ^ 2) := by
      have := (abs_le.1 e2).1
      simp only [g]
      linarith
    obtain ⟨η, hηI, hη0⟩ := intermediate_value_Icc (by linarith) hgc.continuousOn ⟨g1, g2⟩
    exact ⟨η, abs_le.2 ⟨hηI.1, hηI.2⟩, hη0⟩

/-- The edges of a centrally symmetric hexagon support it: the hexagon lies to the left of each
directed edge. -/
lemma bdy_hexagon_left_of_edge {v : ZMod 6 → Fin 2 → ℝ} (hv : IsCSHexagon v) (j : ZMod 6) :
    ∀ z ∈ hexagonOf v, 0 ≤ det2 (v (j + 1) - v j) (z - v j) := by
  have h3 := (hv j).1
  have h4 := (hv (j + 1)).1
  have h5 := (hv (j + 2)).1
  have d01 := (hv j).2.1
  have L0 := (hv j).2.2
  have L5 := (hv (j + 5)).2.2
  rw [show j + 1 + 3 = j + 4 by ring] at h4
  rw [show j + 2 + 3 = j + 5 by ring] at h5
  rw [show j + 5 + 1 = j + 3 + 3 by ring, show j + 5 + 2 = j + 1 + 3 + 3 by ring] at L5
  have h6 : v (j + 3 + 3) = v j := by rw [(hv (j + 3)).1, h3, neg_neg]
  have h7 : v (j + 1 + 3 + 3) = v (j + 1) := by
    rw [(hv (j + 1 + 3)).1, (hv (j + 1)).1, neg_neg]
  rw [h6, h7, h5] at L5
  have hconv : Convex ℝ {z | 0 ≤ det2 (v (j + 1) - v j) (z - v j)} := by
    intro a ha b hb p q hp hq hpq
    simp only [mem_ofPred_eq] at ha hb ⊢
    have : det2 (v (j + 1) - v j) (p • a + q • b - v j) =
        p * det2 (v (j + 1) - v j) (a - v j) + q * det2 (v (j + 1) - v j) (b - v j) := by
      simp only [det2, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination ((v (j + 1) 0 - v j 0) * v j 1 - (v (j + 1) 1 - v j 1) * v j 0) * hpq
    rw [this]
    exact add_nonneg (mul_nonneg hp ha) (mul_nonneg hq hb)
  refine convexHull_min ?_ hconv
  rintro _ ⟨k, rfl⟩
  obtain ⟨i, rfl⟩ : ∃ i, k = j + i := ⟨k - j, by ring⟩
  simp only [mem_ofPred_eq]
  simp only [det2, Pi.sub_apply, Pi.neg_apply] at d01 L0 L5 ⊢
  have key : ∀ i : ZMod 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  rcases key i with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · change 0 ≤ (v (j + 1) 0 - v j 0) * (v (j + 1) 1 - v j 1) -
      (v (j + 1) 1 - v j 1) * (v (j + 1) 0 - v j 0)
    nlinarith
  · change 0 ≤ (v (j + 1) 0 - v j 0) * (v (j + 2) 1 - v j 1) -
      (v (j + 1) 1 - v j 1) * (v (j + 2) 0 - v j 0)
    nlinarith
  · change 0 ≤ (v (j + 1) 0 - v j 0) * (v (j + 3) 1 - v j 1) -
      (v (j + 1) 1 - v j 1) * (v (j + 3) 0 - v j 0)
    rw [h3]; simp only [Pi.neg_apply]; nlinarith
  · change 0 ≤ (v (j + 1) 0 - v j 0) * (v (j + 4) 1 - v j 1) -
      (v (j + 1) 1 - v j 1) * (v (j + 4) 0 - v j 0)
    rw [h4]; simp only [Pi.neg_apply]; nlinarith
  · change 0 ≤ (v (j + 1) 0 - v j 0) * (v (j + 5) 1 - v j 1) -
      (v (j + 1) 1 - v j 1) * (v (j + 5) 0 - v j 0)
    rw [h5]; simp only [Pi.neg_apply]; nlinarith

/-- At the vertex `v₀`, the edges `e₅ = v₀ - v₅` and `e₀ = v₁ - v₀` turn left, and the edges
`e₅` and `e₁ = v₂ - v₁` are not parallel: `det(e₅, e₀) > 0`, `det(e₅, e₁) > 0`. -/
lemma bdy_hexagon_turns {v : ZMod 6 → Fin 2 → ℝ} (hv : IsCSHexagon v) :
    0 < det2 (v 0 - v 5) (v 1 - v 0) ∧ 0 < det2 (v 0 - v 5) (v 2 - v 1) := by
  have L5 := (hv 5).2.2
  have L4 := (hv 4).2.2
  have e4 : v 4 = -v 1 := (hv 1).1
  have e5 : v 5 = -v 2 := (hv 2).1
  rw [show (5 : ZMod 6) + 1 = 0 from rfl, show (5 : ZMod 6) + 2 = 1 from rfl] at L5
  rw [show (4 : ZMod 6) + 1 = 5 from rfl, show (4 : ZMod 6) + 2 = 0 from rfl, e4, e5] at L4
  refine ⟨L5, ?_⟩
  rw [e5]
  simp only [det2, Pi.sub_apply, Pi.neg_apply] at L4 ⊢
  linarith

/-- The Euclidean unit vector `v/|v|` in the direction of `v`. -/
noncomputable def bdyEunit (v : Fin 2 → ℝ) : Fin 2 → ℝ := (√(v 0 ^ 2 + v 1 ^ 2))⁻¹ • v

lemma bdy_eunit_sq {v : Fin 2 → ℝ} (hv : v ≠ 0) : bdyEunit v 0 ^ 2 + bdyEunit v 1 ^ 2 = 1 := by
  have h := bdy_sq_pos hv
  have hs := Real.sq_sqrt h.le
  have hs0 : √(v 0 ^ 2 + v 1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  simp only [bdyEunit, Pi.smul_apply, smul_eq_mul]
  field_simp
  linarith

lemma bdy_eunit_ne_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) : bdyEunit v ≠ 0 := by
  intro h
  have := bdy_eunit_sq hv
  rw [h] at this
  simp at this

lemma bdy_eq_smul_eunit {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    v = √(v 0 ^ 2 + v 1 ^ 2) • bdyEunit v := by
  have hs0 : √(v 0 ^ 2 + v 1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (bdy_sq_pos hv)).ne'
  rw [bdyEunit, smul_smul, mul_inv_cancel₀ hs0, one_smul]

lemma bdy_eunit_smul (v : Fin 2 → ℝ) {c : ℝ} (hc : 0 < c) : bdyEunit (c • v) = bdyEunit v := by
  simp only [bdyEunit, Pi.smul_apply, smul_eq_mul, smul_smul]
  congr 1
  have : (c * v 0) ^ 2 + (c * v 1) ^ 2 = c ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  field_simp

lemma bdy_continuousAt_eunit {v : Fin 2 → ℝ} (hv : v ≠ 0) : ContinuousAt bdyEunit v := by
  have hs0 : √(v 0 ^ 2 + v 1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (bdy_sq_pos hv)).ne'
  unfold bdyEunit
  have h1 : ContinuousAt (fun w : Fin 2 → ℝ ↦ √(w 0 ^ 2 + w 1 ^ 2)) v := by fun_prop
  exact (h1.inv₀ hs0).smul continuousAt_id

/-- A component of a Euclidean unit vector is at most `1` in absolute value. -/
lemma bdy_abs_le_one_of_sq {u : Fin 2 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (i : Fin 2) :
    |u i| ≤ 1 := by
  fin_cases i
  · change |u 0| ≤ 1
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (u 1)])
  · change |u 1| ≤ 1
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (u 0)])

/-- **The edges of a critical hexagon are tangent to the boundary.** For a critical hexagon `v` of
`K` whose edge midpoints lie on the boundary, the edge `v_{j+1} - v_j` is a positive multiple of
the unit tangent at its midpoint. -/
lemma bdy_edge_eq_smul_tangent {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {γ : ℝ → Fin 2 → ℝ}
    (hγ : IsPositiveBoundaryParam K γ) {v : ZMod 6 → Fin 2 → ℝ} (hv : IsLeastAreaHexagon K v)
    (hvK : ∀ j, hexMidpoint v j ∈ frontier K) (j : ZMod 6) :
    ∃ c : ℝ, 0 < c ∧ v (j + 1) - v j = c • bdyTangent γ (hexMidpoint v j) := by
  set e := v (j + 1) - v j with he
  have hne : e ≠ 0 := by
    intro h
    have h' : v (j + 1) = v j := sub_eq_zero.1 h
    have := (hv.1 j).2.1
    rw [h'] at this
    simp [det2, mul_comm] at this
  have hn : 0 < ‖e‖ := norm_pos_iff.2 hne
  have hsupp : ∀ z ∈ K, 0 ≤ det2 (‖e‖⁻¹ • e) (z - hexMidpoint v j) := by
    intro z hz
    have h1 := bdy_hexagon_left_of_edge hv.1 j z (hv.2.1 hz)
    have hm : hexMidpoint v j = v j + (1 / 2 : ℝ) • e := by
      simp only [hexMidpoint, midpoint_eq_smul_add, he]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, invOf_eq_inv]
      ring
    rw [hm]
    have : det2 (‖e‖⁻¹ • e) (z - (v j + (1 / 2 : ℝ) • e)) = ‖e‖⁻¹ * det2 e (z - v j) := by
      simp only [det2, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [this]
    exact mul_nonneg (inv_nonneg.2 hn.le) h1
  have hunit : ‖‖e‖⁻¹ • e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have := bdy_tangent_unique hK hγ (hvK j) hunit hsupp
  refine ⟨‖e‖, hn, ?_⟩
  rw [← this, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

/-- The formula for the curvature bound `M` of the hyperbolic arc at the midpoint `x` of an edge:
in terms of the unit tangents `u` at `x` and `U₅, U₁` at the adjacent midpoints, and `m₅`. -/
noncomputable def bdyCurvBound (x m₅ u U₅ U₁ : Fin 2 → ℝ) : ℝ :=
  2 * |det2 U₅ u| ^ 2 * |det2 U₁ u| / (|det2 U₅ (x - m₅)| * |det2 U₅ U₁|) + 1

/-- **A hyperbolic arc in `K`** (Remark 2.2.4). Let `v` be a critical hexagon of `K` with edge
midpoints `m_j`, and `x = m₀`. Let `u, U₅, U₁` be Euclidean unit vectors along the edges `0, 5, 1`.
Then for all small `ξ` there is `η` with `|η| ≤ M ξ²` such that `x + ξ u + η n ∈ K`, where
`n = (-u₁, u₀)` and `M = bdyCurvBound x m₅ u U₅ U₁`: the hyperbola of Remark 2.2.4 is the graph
`η(ξ)` near `x`, with `|η| ≤ M ξ²`. -/
lemma bdy_hyperbola_mem {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {v : ZMod 6 → Fin 2 → ℝ}
    (hv : IsLeastAreaHexagon K v) {u U₅ U₁ : Fin 2 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 = 1)
    {l₀ l₅ l₁ : ℝ} (hl₀ : 0 < l₀) (hl₅ : 0 < l₅) (hl₁ : 0 < l₁)
    (he₀ : v 1 - v 0 = l₀ • u) (he₅ : v 0 - v 5 = l₅ • U₅) (he₁ : v 2 - v 1 = l₁ • U₁) :
    ∀ᶠ ξ in 𝓝 (0 : ℝ), ∃ η, |η| ≤ bdyCurvBound (hexMidpoint v 0) (hexMidpoint v 5) u U₅ U₁ * ξ ^ 2
      ∧ hexMidpoint v 0 + ξ • u + η • ![-u 1, u 0] ∈ K := by
  set x := hexMidpoint v 0 with hx_def
  set m₅ := hexMidpoint v 5 with hm₅_def
  set n : Fin 2 → ℝ := ![-u 1, u 0] with hn_def
  -- the vertices `v₀, v₁` and the midpoint `m₅`
  have hv0 : v 0 = x - (l₀ / 2) • u := by
    have : x = (1 / 2 : ℝ) • (v 0 + v 1) := by
      simp only [x, hexMidpoint, midpoint_eq_smul_add, invOf_eq_inv, zero_add]; norm_num
    rw [this, show v 1 = v 0 + l₀ • u by rw [← he₀]; abel]
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hv1 : v 1 = x + (l₀ / 2) • u := by
    rw [show v 1 = v 0 + l₀ • u by rw [← he₀]; abel, hv0]
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hm5 : det2 U₅ (x - m₅) = l₀ / 2 * det2 U₅ u := by
    have : m₅ = v 0 - (l₅ / 2) • U₅ := by
      have h5 : m₅ = (1 / 2 : ℝ) • (v 5 + v 0) := by
        simp only [m₅, hexMidpoint, midpoint_eq_smul_add, invOf_eq_inv]
        rw [show (5 : ZMod 6) + 1 = 0 from rfl]; norm_num
      rw [h5, show v 5 = v 0 - l₅ • U₅ by rw [← he₅]; abel]
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [this, hv0]
    simp only [det2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  -- the turns of the hexagon at `v₀`
  obtain ⟨t1, t2⟩ := bdy_hexagon_turns hv.1
  rw [he₅, he₀] at t1
  rw [he₅, he₁] at t2
  have hα₁ : 0 < det2 U₅ u := by
    have : det2 (l₅ • U₅) (l₀ • u) = l₅ * l₀ * det2 U₅ u := by
      simp only [det2, Pi.smul_apply, smul_eq_mul]; ring
    rw [this] at t1
    exact pos_of_mul_pos_right t1 (mul_pos hl₅ hl₀).le
  have hD : 0 < det2 U₅ U₁ := by
    have : det2 (l₅ • U₅) (l₁ • U₁) = l₅ * l₁ * det2 U₅ U₁ := by
      simp only [det2, Pi.smul_apply, smul_eq_mul]; ring
    rw [this] at t2
    exact pos_of_mul_pos_right t2 (mul_pos hl₅ hl₁).le
  -- the hyperbola of Remark 2.2.4 in the coordinates `x + ξ u + η n`
  obtain ⟨ε, hε, hrem⟩ := remark2_2_4 hK hv 0
  set c := l₀ / 2 * det2 U₅ U₁ with hc_def
  have hc : c ≠ 0 := (mul_pos (by linarith) hD).ne'
  have hF : ∀ ξ η : ℝ, hexHyperbolaFun v 0 (x + ξ • u + η • n) - hexHyperbolaFun v 0 x =
      l₅ * l₁ * (c * η + (det2 U₅ u * det2 U₁ u) * ξ ^ 2 +
        (det2 U₅ u * det2 U₁ n + det2 U₅ n * det2 U₁ u) * ξ * η +
        (det2 U₅ n * det2 U₁ n) * η ^ 2) := by
    intro ξ η
    simp only [hexHyperbolaFun, show (0 : ZMod 6) - 1 = 5 from rfl,
      show (0 : ZMod 6) + 2 = 2 from rfl, show (0 : ZMod 6) + 1 = 1 from rfl]
    rw [he₅, he₁, hv0, hv1, hc_def]
    simp only [n, det2, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (l₅ * l₁ * (l₀ / 2) * η * (U₅ 0 * U₁ 1 - U₅ 1 * U₁ 0)) * hu
  have hloc := bdy_hyperbola_local (k := det2 U₅ u * det2 U₁ u)
    (a := det2 U₅ u * det2 U₁ n + det2 U₅ n * det2 U₁ u) (b := det2 U₅ n * det2 U₁ n) hc
  have hM : 2 * |det2 U₅ u * det2 U₁ u| / |c| + 1 = bdyCurvBound x m₅ u U₅ U₁ := by
    rw [bdyCurvBound, hm5, hc_def, abs_mul, abs_mul, abs_mul, abs_of_pos hα₁, abs_of_pos hD,
      abs_of_pos (by linarith : (0 : ℝ) < l₀ / 2)]
    field_simp
  -- small `ξ`: the point is within `ε` of `x`
  set M := bdyCurvBound x m₅ u U₅ U₁
  have hsmall : ∀ᶠ ξ in 𝓝 (0 : ℝ), |ξ| < ε / 2 ∧ M * ξ ^ 2 < ε / 2 := by
    have h1 : Tendsto (fun ξ : ℝ ↦ |ξ|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ))
    have h2 : Tendsto (fun ξ : ℝ ↦ M * ξ ^ 2) (𝓝 0) (𝓝 0) := by
      have : Continuous (fun ξ : ℝ ↦ M * ξ ^ 2) := by fun_prop
      simpa using this.tendsto 0
    exact (h1.eventually (gt_mem_nhds (by linarith))).and
      (h2.eventually (gt_mem_nhds (by linarith)))
  have hu1 : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
    rw [Real.norm_eq_abs]; exact bdy_abs_le_one_of_sq hu i
  have hn1 : ‖n‖ ≤ 1 := by
    have hn : n 0 ^ 2 + n 1 ^ 2 = 1 := by simp only [n, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
      rw [Real.norm_eq_abs]; exact bdy_abs_le_one_of_sq hn i
  filter_upwards [hloc, hsmall] with ξ ⟨η, hη, heq⟩ ⟨hξ1, hξ2⟩
  rw [hM] at hη
  refine ⟨η, hη, hrem _ ?_ ?_⟩
  · rw [dist_eq_norm, show x + ξ • u + η • n - x = ξ • u + η • n by abel]
    calc ‖ξ • u + η • n‖ ≤ ‖ξ • u‖ + ‖η • n‖ := norm_add_le _ _
      _ = |ξ| * ‖u‖ + |η| * ‖n‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs]
      _ ≤ |ξ| * 1 + |η| * 1 := by gcongr
      _ < ε := by linarith
  · have := hF ξ η
    rw [heq, mul_zero, sub_eq_zero] at this
    exact this

/-- **Tangents squeezed by a hyperbolic arc** (the curvature bound in the proof of Lemma 2.4.3).
Let `u, w` be the unit tangents at boundary points `x, y` of a convex set `K` (`K` lies to the left
of the tangent lines), with `⟨w, u⟩ ≥ 0` and `X = ⟨y - x, u⟩ > 0`. If the point
`x + 2X u + η n` (`n = (-u₁, u₀)`) of the inner arc with `|η| ≤ M (2X)²` lies in `K`, then the
tangent turns by at most `|w - u| ≤ 16 M |y - x|`: the tangent line at `y` must pass between `x`
and that point. -/
lemma bdy_tangent_diff_le {K : Set (Fin 2 → ℝ)} {x y u w : Fin 2 → ℝ} {η M : ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hw : w 0 ^ 2 + w 1 ^ 2 = 1)
    (hux : ∀ z ∈ K, 0 ≤ det2 u (z - x)) (hwy : ∀ z ∈ K, 0 ≤ det2 w (z - y))
    (hx : x ∈ K) (hy : y ∈ K) (hwu : 0 ≤ w 0 * u 0 + w 1 * u 1)
    (hX : 0 < (y 0 - x 0) * u 0 + (y 1 - x 1) * u 1)
    (hp : x + (2 * ((y 0 - x 0) * u 0 + (y 1 - x 1) * u 1)) • u + η • ![-u 1, u 0] ∈ K)
    (hη : |η| ≤ M * (2 * ((y 0 - x 0) * u 0 + (y 1 - x 1) * u 1)) ^ 2) :
    ‖w - u‖ ≤ 16 * M * ‖y - x‖ := by
  set X := (y 0 - x 0) * u 0 + (y 1 - x 1) * u 1 with hX_def
  set a := w 0 * u 0 + w 1 * u 1 with ha_def
  set b := u 0 * w 1 - u 1 * w 0 with hb_def
  set Y := u 0 * (y 1 - x 1) - u 1 * (y 0 - x 0) with hY_def
  have hY : 0 ≤ Y := by
    have := hux y hy; simp only [det2, Pi.sub_apply] at this; exact this
  have h1 : 0 ≤ a * (η - Y) - b * X := by
    have := hwy _ hp
    simp only [det2, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    have e : w 0 * (x 1 + 2 * X * u 1 + η * u 0 - y 1) - w 1 * (x 0 + 2 * X * u 0 + η * -u 1 - y 0)
        = a * (η - Y) - b * X := by
      simp only [ha_def, hb_def, hY_def, hX_def]
      linear_combination (w 0 * (y 1 - x 1) - w 1 * (y 0 - x 0)) * hu
    linarith
  have h2 : 0 ≤ b * X - a * Y := by
    have := hwy x hx
    simp only [det2, Pi.sub_apply] at this
    have e : w 0 * (x 1 - y 1) - w 1 * (x 0 - y 0) = b * X - a * Y := by
      simp only [ha_def, hb_def, hY_def, hX_def]
      linear_combination (w 0 * (y 1 - x 1) - w 1 * (y 0 - x 0)) * hu
    linarith
  have hab : a ^ 2 + b ^ 2 = 1 := by
    simp only [ha_def, hb_def]
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * hu + hw
  have ha1 : a ≤ 1 := by
    have : a * a ≤ 1 := by nlinarith [sq_nonneg b]
    exact (abs_le.1 (abs_le_one_iff_mul_self_le_one.2 this)).2
  have hb0 : 0 ≤ b := by
    have : 0 ≤ b * X := by linarith [mul_nonneg hwu hY]
    exact (mul_nonneg_iff_of_pos_right hX).1 this
  have hb1 : b ≤ 1 := by
    have : b * b ≤ 1 := by nlinarith [sq_nonneg a]
    exact (abs_le.1 (abs_le_one_iff_mul_self_le_one.2 this)).2
  have haη : a * η ≤ |η| := by
    calc a * η ≤ |a * η| := le_abs_self _
      _ = |a| * |η| := abs_mul _ _
      _ ≤ 1 * |η| := by gcongr; exact abs_le.2 ⟨by linarith, ha1⟩
      _ = |η| := one_mul _
  have hbX : b * X ≤ |η| := by linarith [mul_nonneg hwu hY]
  have hX2 : 0 < (2 * X) ^ 2 := by positivity
  have hM0 : 0 ≤ M := (mul_nonneg_iff_of_pos_right hX2).1 ((abs_nonneg η).trans hη)
  have hb : b ≤ 4 * M * X := by
    have : b * X ≤ 4 * M * X * X := by
      calc b * X ≤ |η| := hbX
        _ ≤ M * (2 * X) ^ 2 := hη
        _ = 4 * M * X * X := by ring
    exact le_of_mul_le_mul_right this hX
  have h1a : 1 - a ≤ b := by
    have e1 : 1 - a ≤ b ^ 2 := by nlinarith [mul_nonneg hwu (sub_nonneg.2 ha1)]
    have e2 : b ^ 2 ≤ b := by nlinarith [mul_nonneg hb0 (sub_nonneg.2 hb1)]
    linarith
  -- the components of `w - u = (a - 1) u + b n`
  have hu0 := bdy_abs_le_one_of_sq hu 0
  have hu1 := bdy_abs_le_one_of_sq hu 1
  have hw0 : w 0 = a * u 0 - b * u 1 := by
    simp only [ha_def, hb_def]; linear_combination (-(w 0)) * hu
  have hw1 : w 1 = a * u 1 + b * u 0 := by
    simp only [ha_def, hb_def]; linear_combination (-(w 1)) * hu
  have hcomp : ∀ i, |(w - u) i| ≤ 2 * b := by
    intro i
    fin_cases i
    · change |w 0 - u 0| ≤ 2 * b
      rw [hw0, show a * u 0 - b * u 1 - u 0 = -((1 - a) * u 0) - b * u 1 by ring]
      calc |-((1 - a) * u 0) - b * u 1| ≤ |(1 - a) * u 0| + |b * u 1| := by
            rw [sub_eq_add_neg, ← neg_add]; rw [abs_neg]; exact abs_add_le _ _
        _ = (1 - a) * |u 0| + b * |u 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hb0]
        _ ≤ (1 - a) * 1 + b * 1 := by gcongr
        _ ≤ 2 * b := by linarith
    · change |w 1 - u 1| ≤ 2 * b
      rw [hw1, show a * u 1 + b * u 0 - u 1 = -((1 - a) * u 1) + b * u 0 by ring]
      calc |-((1 - a) * u 1) + b * u 0| ≤ |-((1 - a) * u 1)| + |b * u 0| := abs_add_le _ _
        _ = (1 - a) * |u 1| + b * |u 0| := by
            rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hb0]
        _ ≤ (1 - a) * 1 + b * 1 := by gcongr
        _ ≤ 2 * b := by linarith
  have hnorm : ‖w - u‖ ≤ 2 * b :=
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i ↦ by rw [Real.norm_eq_abs]; exact hcomp i
  have hXle : X ≤ 2 * ‖y - x‖ := by
    have e0 : |y 0 - x 0| ≤ ‖y - x‖ := by
      have := norm_le_pi_norm (y - x) 0; rwa [Real.norm_eq_abs, Pi.sub_apply] at this
    have e1 : |y 1 - x 1| ≤ ‖y - x‖ := by
      have := norm_le_pi_norm (y - x) 1; rwa [Real.norm_eq_abs, Pi.sub_apply] at this
    calc X ≤ |(y 0 - x 0) * u 0| + |(y 1 - x 1) * u 1| := by
          rw [hX_def]; exact (abs_add_le _ _).trans' (le_abs_self _)
      _ = |y 0 - x 0| * |u 0| + |y 1 - x 1| * |u 1| := by rw [abs_mul, abs_mul]
      _ ≤ ‖y - x‖ * 1 + ‖y - x‖ * 1 := by gcongr
      _ = 2 * ‖y - x‖ := by ring
  have := mul_le_mul_of_nonneg_left hXle hM0
  linarith

/-- If `e = c U` with `c > 0` and `U ≠ 0`, then `e` is a positive multiple of the unit vector
`U/|U|`. -/
lemma bdy_smul_eunit_of_smul {e U : Fin 2 → ℝ} {c : ℝ} (hc : 0 < c) (hU : U ≠ 0)
    (he : e = c • U) : ∃ l : ℝ, 0 < l ∧ e = l • bdyEunit U := by
  refine ⟨c * √(U 0 ^ 2 + U 1 ^ 2), mul_pos hc (Real.sqrt_pos.2 (bdy_sq_pos hU)), ?_⟩
  rw [he, mul_smul, ← bdy_eq_smul_eunit hU]

/-- The unit tangent `bdyTangent γ` at a point of a positively oriented parameterization `τ` is
the normalized derivative of `τ`. -/
lemma bdy_tangent_eq_deriv {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {γ τ : ℝ → Fin 2 → ℝ}
    (hγ : IsPositiveBoundaryParam K γ) (hτ : IsPositiveBoundaryParam K τ) (t : ℝ) :
    bdyTangent γ (τ t) = ‖deriv τ t‖⁻¹ • deriv τ t := by
  have hn : 0 < ‖deriv τ t‖ := norm_pos_iff.2 (hτ.2.1 t)
  refine (bdy_tangent_unique hK hγ (hτ.2.2.1 ▸ mem_range_self t) ?_ fun z hz ↦ ?_).symm
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · have := bdy_det2_deriv_sub_nonneg hK hτ t hz
    have e : det2 (‖deriv τ t‖⁻¹ • deriv τ t) (z - τ t) =
        ‖deriv τ t‖⁻¹ * det2 (deriv τ t) (z - τ t) := by
      simp only [det2, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; exact mul_nonneg (inv_nonneg.2 hn.le) this

/-- **Local curvature bound along a boundary curve** (proof of Lemma 2.4.3). Let `τ` be a positively
oriented regular `C¹` parameterization of the boundary of a worst disk, and `v` the critical
hexagon at `τ(t)` (Lemma 2.2.7). For small `h > 0` the unit tangent turns by at most
`|T(t + h) - T(t)| ≤ 16 M |τ(t + h) - τ(t)|`, where `M` bounds the curvature of the hyperbolic arc
of Remark 2.2.4 at `τ(t)`. -/
lemma bdy_tangent_local {K : Set (Fin 2 → ℝ)} (hK : IsWorstDisk K) {γ τ : ℝ → Fin 2 → ℝ}
    (hγ : IsPositiveBoundaryParam K γ) (hτ : IsPositiveBoundaryParam K τ) (t : ℝ) :
    ∃ v, IsLeastAreaHexagon K v ∧ (∀ j, hexMidpoint v j ∈ frontier K) ∧ hexMidpoint v 0 = τ t ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖bdyEunit (deriv τ (t + h)) - bdyEunit (deriv τ t)‖ ≤
        16 * bdyCurvBound (τ t) (hexMidpoint v 5) (bdyEunit (deriv τ t))
          (bdyEunit (bdyTangent γ (hexMidpoint v 5)))
          (bdyEunit (bdyTangent γ (hexMidpoint v 1))) * ‖τ (t + h) - τ t‖ := by
  have hK' := hK.1
  have hx : τ t ∈ frontier K := hτ.2.2.1 ▸ mem_range_self t
  obtain ⟨v, hv, hvK, hv0⟩ := bdy_exists_hexagon hK hx
  refine ⟨v, hv, hvK, hv0, ?_⟩
  have hτ' := hτ.2.1 t
  set u := bdyEunit (deriv τ t) with hu_def
  have hu := bdy_eunit_sq hτ'
  -- the edges `0, 5, 1` of the hexagon along the unit tangents
  have hUne : ∀ j, bdyTangent γ (hexMidpoint v j) ≠ 0 := fun j h ↦ by
    have := (bdy_tangent_spec hK' hγ (hvK j)).1; rw [h, norm_zero] at this; exact zero_ne_one this
  obtain ⟨c₀, hc₀, he₀⟩ := bdy_edge_eq_smul_tangent hK' hγ hv hvK 0
  obtain ⟨c₅, hc₅, he₅⟩ := bdy_edge_eq_smul_tangent hK' hγ hv hvK 5
  obtain ⟨c₁, hc₁, he₁⟩ := bdy_edge_eq_smul_tangent hK' hγ hv hvK 1
  rw [show (0 : ZMod 6) + 1 = 1 from rfl] at he₀
  rw [show (5 : ZMod 6) + 1 = 0 from rfl] at he₅
  rw [show (1 : ZMod 6) + 1 = 2 from rfl] at he₁
  have hn : 0 < ‖deriv τ t‖ := norm_pos_iff.2 hτ'
  rw [hv0, bdy_tangent_eq_deriv hK' hγ hτ t, smul_smul] at he₀
  obtain ⟨l₀, hl₀, he₀'⟩ := bdy_smul_eunit_of_smul (mul_pos hc₀ (inv_pos.2 hn)) hτ' he₀
  obtain ⟨l₅, hl₅, he₅'⟩ := bdy_smul_eunit_of_smul hc₅ (hUne 5) he₅
  obtain ⟨l₁, hl₁, he₁'⟩ := bdy_smul_eunit_of_smul hc₁ (hUne 1) he₁
  have hyper := bdy_hyperbola_mem hK' hv hu hl₀ hl₅ hl₁ he₀' he₅' he₁'
  rw [hv0] at hyper
  set M := bdyCurvBound (τ t) (hexMidpoint v 5) u (bdyEunit (bdyTangent γ (hexMidpoint v 5)))
    (bdyEunit (bdyTangent γ (hexMidpoint v 1)))
  -- `X(h) = ⟨τ(t + h) - τ(t), u⟩`
  set X : ℝ → ℝ := fun h ↦ (τ (t + h) 0 - τ t 0) * u 0 + (τ (t + h) 1 - τ t 1) * u 1 with hX_def
  have hτc : Continuous τ := hτ.1.continuous
  have hdiff : Differentiable ℝ τ := hτ.1.differentiable (by norm_num)
  have hXc : Continuous X := by simp only [hX_def]; fun_prop
  have hXlim : Tendsto (fun h ↦ 2 * X h) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h ↦ 2 * X h) (𝓝 0) (𝓝 (2 * X 0)) := ((continuous_const.mul hXc).tendsto 0)
    simp only [hX_def, add_zero, sub_self, zero_mul, add_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hXpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < X h := by
    have hs := (hdiff t).hasDerivAt.tendsto_slope_zero_right
    have hdot : Tendsto (fun h ↦ (h⁻¹ • (τ (t + h) - τ t)) 0 * u 0 +
        (h⁻¹ • (τ (t + h) - τ t)) 1 * u 1) (𝓝[>] 0)
        (𝓝 (deriv τ t 0 * u 0 + deriv τ t 1 * u 1)) :=
      ((tendsto_pi_nhds.1 hs 0).mul_const _).add ((tendsto_pi_nhds.1 hs 1).mul_const _)
    have hpos : 0 < deriv τ t 0 * u 0 + deriv τ t 1 * u 1 := by
      have := bdy_eq_smul_eunit hτ'
      have hsq := Real.sqrt_pos.2 (bdy_sq_pos hτ')
      have e : deriv τ t 0 * u 0 + deriv τ t 1 * u 1 =
          √(deriv τ t 0 ^ 2 + deriv τ t 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by
        conv_lhs => rw [this]
        simp only [Pi.smul_apply, smul_eq_mul, hu_def]; ring
      rw [e, hu, mul_one]; exact hsq
    filter_upwards [hdot.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with h hh h0
    have h0' : (0 : ℝ) < h := h0
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hh
    have : X h = h * (h⁻¹ * (τ (t + h) 0 - τ t 0) * u 0 + h⁻¹ * (τ (t + h) 1 - τ t 1) * u 1) := by
      simp only [hX_def]; field_simp
    rw [this]; exact mul_pos h0' hh
  have hwu : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      0 < bdyEunit (deriv τ (t + h)) 0 * u 0 + bdyEunit (deriv τ (t + h)) 1 * u 1 := by
    have hc : ContinuousAt (fun h ↦ bdyEunit (deriv τ (t + h))) 0 := by
      have h1 : ContinuousAt (fun h ↦ deriv τ (t + h)) 0 :=
        ((hτ.1.continuous_deriv le_rfl).comp (continuous_const.add continuous_id)).continuousAt
      have h2 : ContinuousAt bdyEunit (deriv τ (t + 0)) := by
        rw [add_zero]; exact bdy_continuousAt_eunit hτ'
      exact ContinuousAt.comp (g := bdyEunit) (f := fun h ↦ deriv τ (t + h)) h2 h1
    have hlim : Tendsto (fun h ↦ bdyEunit (deriv τ (t + h)) 0 * u 0 +
        bdyEunit (deriv τ (t + h)) 1 * u 1) (𝓝 0) (𝓝 (u 0 * u 0 + u 1 * u 1)) := by
      have := hc.tendsto
      simp only [add_zero] at this
      exact ((tendsto_pi_nhds.1 this 0).mul_const _).add ((tendsto_pi_nhds.1 this 1).mul_const _)
    have : (0 : ℝ) < u 0 * u 0 + u 1 * u 1 := by nlinarith
    exact (hlim.eventually (lt_mem_nhds this)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hXlim.eventually hyper, hXpos, hwu] with h ⟨η, hη, hp⟩ hXh hwh
  have hτ'' := hτ.2.1 (t + h)
  refine bdy_tangent_diff_le (K := K) hu (bdy_eunit_sq hτ'') (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    (bdy_mem hK' hτ t) (bdy_mem hK' hτ (t + h)) hwh.le hXh hp hη
  · have := bdy_det2_deriv_sub_nonneg hK' hτ t hz
    have e : det2 u (z - τ t) = (√(deriv τ t 0 ^ 2 + deriv τ t 1 ^ 2))⁻¹ *
        det2 (deriv τ t) (z - τ t) := by
      simp only [hu_def, bdyEunit, det2, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) this
  · have := bdy_det2_deriv_sub_nonneg hK' hτ (t + h) hz
    have e : det2 (bdyEunit (deriv τ (t + h))) (z - τ (t + h)) =
        (√(deriv τ (t + h) 0 ^ 2 + deriv τ (t + h) 1 ^ 2))⁻¹ *
          det2 (deriv τ (t + h)) (z - τ (t + h)) := by
      simp only [bdyEunit, det2, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) this

/-- If the support line of `K` through `x ∈ K` in the direction `w` contains `y ∈ K`, the midpoint
of `x` and `y` lies on the boundary. -/
lemma bdy_midpoint_mem_frontier {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {x y w : Fin 2 → ℝ}
    (hx : x ∈ K) (hy : y ∈ K) (hw : w ≠ 0) (hsupp : ∀ z ∈ K, 0 ≤ det2 w (z - x))
    (hxy : det2 w (y - x) = 0) : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ frontier K := by
  have hzK : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ K :=
    hK.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  refine ⟨subset_closure hzK, bdy_not_mem_interior hw (c := det2 w x) (fun z hz ↦ ?_) ?_⟩
  · have := hsupp z hz
    unfold det2 at this ⊢; simp only [Pi.sub_apply] at this; linarith
  · simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hxy ⊢
    linarith

/-- For a multi-point `s` on the boundary of a worst disk, `det(s₀, u₁) ≠ 0` for the unit tangent
`u₁` at `s₁`: otherwise the tangent line at `s₁` contains the edge `s₁ s₂` of the hexagon `h_K`,
contrary to Lemma 2.2.6 (see the proof of Lemma 2.4.2). -/
lemma bdy_det2_tangent_one_ne {K : Set (Fin 2 → ℝ)} (hK : IsWorstDisk K) {γ : ℝ → Fin 2 → ℝ}
    (hγ : IsPositiveBoundaryParam K γ) {s : ZMod 6 → Fin 2 → ℝ} (hs : IsMultiPoint s)
    (hsK : ∀ j, s j ∈ frontier K) : det2 (s 0) (bdyTangent γ (s 1)) ≠ 0 := by
  intro h
  have hK' := hK.1
  obtain ⟨v, hv, hvK, hv0⟩ := bdy_exists_hexagon hK (hsK 0)
  have hsv := bdy_eq_hexMidpoint hK hv hvK hs hsK hv0.symm
  have hmem : ∀ j, s j ∈ K := fun j ↦ hK'.2.1.isClosed.frontier_subset (hsK j)
  have hU := bdy_tangent_spec hK' hγ (hsK 1)
  have hUne : bdyTangent γ (s 1) ≠ 0 := fun h0 ↦ by
    have := hU.1; rw [h0, norm_zero] at this; exact zero_ne_one this
  have e1 : s 1 = s 0 + s 2 := by have := bdy_mp_succ hs 0; rwa [zero_add, zero_add] at this
  have e21 : s 2 - s 1 = -s 0 := by rw [e1]; abel
  have hmid := bdy_midpoint_mem_frontier hK' (hmem 1) (hmem 2) hUne hU.2.1 (by
    rw [e21]; simp only [det2, Pi.neg_apply] at h ⊢; linarith)
  refine bdy_not_mem_frontier_of_openSegment hK hv 1 ?_ hmid
  rw [show (1 : ZMod 6) + 1 = 2 from rfl, ← hsv, ← hsv]
  exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩

/-! ### Compactness -/

/-- The multi-points on the boundary of `K` together with unit (sup-norm) support directions at
their points: a compact set (`bdy_isCompact_G`). -/
def bdyG (K : Set (Fin 2 → ℝ)) : Set ((ZMod 6 → Fin 2 → ℝ) × (ZMod 6 → Fin 2 → ℝ)) :=
  {p | (∀ j, p.1 j ∈ frontier K) ∧ IsMultiPoint p.1 ∧
    ∀ j, ‖p.2 j‖ = 1 ∧ ∀ z ∈ K, 0 ≤ det2 (p.2 j) (z - p.1 j)}

lemma bdy_isCompact_G {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) : IsCompact (bdyG K) := by
  have hfr : IsCompact (frontier K) :=
    hK.2.1.of_isClosed_subset isClosed_frontier hK.2.1.isClosed.frontier_subset
  have hS : IsCompact ((univ.pi fun _ : ZMod 6 ↦ frontier K) ×ˢ
      (univ.pi fun _ : ZMod 6 ↦ Metric.sphere (0 : Fin 2 → ℝ) 1)) :=
    (isCompact_univ_pi fun _ ↦ hfr).prod (isCompact_univ_pi fun _ ↦ isCompact_sphere _ _)
  refine hS.of_isClosed_subset ?_ ?_
  · have c1 : ∀ j, Continuous fun p : (ZMod 6 → Fin 2 → ℝ) × (ZMod 6 → Fin 2 → ℝ) ↦ p.1 j :=
      fun j ↦ (continuous_apply j).comp continuous_fst
    have c2 : ∀ j, Continuous fun p : (ZMod 6 → Fin 2 → ℝ) × (ZMod 6 → Fin 2 → ℝ) ↦ p.2 j :=
      fun j ↦ (continuous_apply j).comp continuous_snd
    have cd : ∀ {X Y : (ZMod 6 → Fin 2 → ℝ) × (ZMod 6 → Fin 2 → ℝ) → Fin 2 → ℝ},
        Continuous X → Continuous Y → Continuous fun p ↦ det2 (X p) (Y p) := by
      intro X Y hX hY
      unfold det2
      exact ((continuous_apply 0).comp hX).mul ((continuous_apply 1).comp hY) |>.sub
        (((continuous_apply 1).comp hX).mul ((continuous_apply 0).comp hY))
    simp only [bdyG, IsMultiPoint, ofPred_and, ofPred_forall]
    refine (isClosed_iInter fun j ↦ isClosed_frontier.preimage (c1 j)).inter
      ((isClosed_iInter fun j ↦ (isClosed_eq (((c1 j).add (c1 (j + 2))).add (c1 (j + 4)))
        continuous_const).inter ((isClosed_eq (c1 (j + 3)) (c1 j).neg).inter
        (isClosed_eq (cd (c1 j) (c1 (j + 1))) continuous_const))).inter
      (isClosed_iInter fun j ↦ (isClosed_eq (c2 j).norm continuous_const).inter
        (isClosed_iInter fun z ↦ isClosed_iInter fun _ ↦
          isClosed_le continuous_const (cd (c2 j) (continuous_const.sub (c1 j))))))
  · rintro p ⟨h1, -, h3⟩
    exact ⟨fun j _ ↦ h1 j, fun j _ ↦ by simpa using (h3 j).1⟩

lemma bdy_mem_G {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {γ : ℝ → Fin 2 → ℝ}
    (hγ : IsPositiveBoundaryParam K γ) {s : ZMod 6 → Fin 2 → ℝ} (hs : IsMultiPoint s)
    (hsK : ∀ j, s j ∈ frontier K) : (s, fun j ↦ bdyTangent γ (s j)) ∈ bdyG K :=
  ⟨hsK, hs, fun j ↦ ⟨(bdy_tangent_spec hK hγ (hsK j)).1, (bdy_tangent_spec hK hγ (hsK j)).2.1⟩⟩

/-- A continuous function on `bdyG K` is bounded. -/
lemma bdy_G_bound {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K)
    {F : (ZMod 6 → Fin 2 → ℝ) × (ZMod 6 → Fin 2 → ℝ) → ℝ}
    (hF : ∀ p ∈ bdyG K, ContinuousAt F p) : ∃ C, ∀ p ∈ bdyG K, |F p| ≤ C := by
  obtain ⟨C, hC⟩ := (bdy_isCompact_G hK).exists_bound_of_continuousOn
    fun p hp ↦ (hF p hp).continuousWithinAt
  exact ⟨C, fun p hp ↦ by simpa using hC p hp⟩

/-- The nondegeneracy facts on `bdyG K` for a worst disk. -/
lemma bdy_G_nondeg {K : Set (Fin 2 → ℝ)} (hK : IsWorstDisk K) {γ : ℝ → Fin 2 → ℝ}
    (hγ : IsPositiveBoundaryParam K γ) {p : (ZMod 6 → Fin 2 → ℝ) × (ZMod 6 → Fin 2 → ℝ)}
    (hp : p ∈ bdyG K) :
    (∀ j, p.2 j ≠ 0) ∧ det2 (p.1 0) (p.2 1) ≠ 0 ∧ 0 < det2 (p.2 5) (p.2 1) ∧
      0 < det2 (p.2 5) (p.1 0 - p.1 5) := by
  have hK' := hK.1
  obtain ⟨hpK, hpm, hpU⟩ := hp
  have hU : ∀ j, p.2 j = bdyTangent γ (p.1 j) := fun j ↦
    bdy_tangent_unique hK' hγ (hpK j) (hpU j).1 (hpU j).2
  have hne : ∀ j, p.2 j ≠ 0 := fun j h ↦ by
    have := (hpU j).1; rw [h, norm_zero] at this; exact zero_ne_one this
  refine ⟨hne, by rw [hU]; exact bdy_det2_tangent_one_ne hK hγ hpm hpK, ?_⟩
  obtain ⟨v, hv, hvK, hv0⟩ := bdy_exists_hexagon hK (hpK 0)
  have hsv := bdy_eq_hexMidpoint hK hv hvK hpm hpK hv0.symm
  obtain ⟨c₀, hc₀, he₀⟩ := bdy_edge_eq_smul_tangent hK' hγ hv hvK 0
  obtain ⟨c₅, hc₅, he₅⟩ := bdy_edge_eq_smul_tangent hK' hγ hv hvK 5
  obtain ⟨c₁, hc₁, he₁⟩ := bdy_edge_eq_smul_tangent hK' hγ hv hvK 1
  rw [show (0 : ZMod 6) + 1 = 1 from rfl, ← hsv, ← hU] at he₀
  rw [show (5 : ZMod 6) + 1 = 0 from rfl, ← hsv, ← hU] at he₅
  rw [show (1 : ZMod 6) + 1 = 2 from rfl, ← hsv, ← hU] at he₁
  obtain ⟨t1, t2⟩ := bdy_hexagon_turns hv.1
  rw [he₅, he₀] at t1
  rw [he₅, he₁] at t2
  have hm : p.1 0 - p.1 5 = (1 / 2 : ℝ) • (v 1 - v 0) + (1 / 2 : ℝ) • (v 0 - v 5) := by
    rw [hsv, hsv]
    simp only [hexMidpoint, midpoint_eq_smul_add, show (5 : ZMod 6) + 1 = 0 from rfl,
      show (0 : ZMod 6) + 1 = 1 from rfl, invOf_eq_inv]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hm, he₀, he₅]
  constructor
  · have : det2 (c₅ • p.2 5) (c₁ • p.2 1) = c₅ * c₁ * det2 (p.2 5) (p.2 1) := by
      simp only [det2, Pi.smul_apply, smul_eq_mul]; ring
    rw [this] at t2
    exact pos_of_mul_pos_right t2 (mul_pos hc₅ hc₁).le
  · have : det2 (c₅ • p.2 5) (c₀ • p.2 0) = c₅ * c₀ * det2 (p.2 5) (p.2 0) := by
      simp only [det2, Pi.smul_apply, smul_eq_mul]; ring
    rw [this] at t1
    have h0 := pos_of_mul_pos_right t1 (mul_pos hc₅ hc₀).le
    have : det2 (p.2 5) ((1 / 2 : ℝ) • (c₀ • p.2 0) + (1 / 2 : ℝ) • (c₅ • p.2 5)) =
        c₀ / 2 * det2 (p.2 5) (p.2 0) := by
      simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this]
    exact mul_pos (by linarith) h0

lemma bdy_det2_eunit_left (a w : Fin 2 → ℝ) :
    det2 (bdyEunit a) w = (√(a 0 ^ 2 + a 1 ^ 2))⁻¹ * det2 a w := by
  simp only [bdyEunit, det2, Pi.smul_apply, smul_eq_mul]; ring

lemma bdy_det2_eunit_right (w a : Fin 2 → ℝ) :
    det2 w (bdyEunit a) = (√(a 0 ^ 2 + a 1 ^ 2))⁻¹ * det2 w a := by
  simp only [bdyEunit, det2, Pi.smul_apply, smul_eq_mul]; ring

/-- The curvature bound as a function on `bdyG K`. -/
noncomputable def bdyCurvBoundG (p : (ZMod 6 → Fin 2 → ℝ) × (ZMod 6 → Fin 2 → ℝ)) : ℝ :=
  bdyCurvBound (p.1 0) (p.1 5) (bdyEunit (p.2 0)) (bdyEunit (p.2 5)) (bdyEunit (p.2 1))

lemma bdy_continuousAt_curvBoundG {K : Set (Fin 2 → ℝ)} (hK : IsWorstDisk K)
    {γ : ℝ → Fin 2 → ℝ} (hγ : IsPositiveBoundaryParam K γ)
    {p : (ZMod 6 → Fin 2 → ℝ) × (ZMod 6 → Fin 2 → ℝ)} (hp : p ∈ bdyG K) :
    ContinuousAt bdyCurvBoundG p := by
  obtain ⟨hne, -, hD, hm⟩ := bdy_G_nondeg hK hγ hp
  have hE : ∀ j, ContinuousAt (fun q : (ZMod 6 → Fin 2 → ℝ) × (ZMod 6 → Fin 2 → ℝ) ↦
      bdyEunit (q.2 j)) p := fun j ↦
    ContinuousAt.comp (g := bdyEunit)
      (f := fun q : (ZMod 6 → Fin 2 → ℝ) × (ZMod 6 → Fin 2 → ℝ) ↦ q.2 j)
      (bdy_continuousAt_eunit (hne j)) ((continuous_apply j).comp continuous_snd).continuousAt
  have hS : ∀ j, ContinuousAt (fun q : (ZMod 6 → Fin 2 → ℝ) × (ZMod 6 → Fin 2 → ℝ) ↦
      q.1 j) p := fun j ↦ ((continuous_apply j).comp continuous_fst).continuousAt
  have d1 : det2 (bdyEunit (p.2 5)) (p.1 0 - p.1 5) ≠ 0 := by
    rw [bdy_det2_eunit_left]
    exact mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (bdy_sq_pos (hne 5))).ne') hm.ne'
  have d2 : det2 (bdyEunit (p.2 5)) (bdyEunit (p.2 1)) ≠ 0 := by
    rw [bdy_det2_eunit_left, bdy_det2_eunit_right]
    exact mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (bdy_sq_pos (hne 5))).ne')
      (mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (bdy_sq_pos (hne 1))).ne') hD.ne')
  have n1 := bdy_tendsto_det2 (hE 5) (hE 0)
  have n2 := bdy_tendsto_det2 (hE 1) (hE 0)
  have n3 := bdy_tendsto_det2 (hE 5) ((hS 0).sub (hS 5))
  have n4 := bdy_tendsto_det2 (hE 5) (hE 1)
  have hnum : ContinuousAt (fun q : (ZMod 6 → Fin 2 → ℝ) × (ZMod 6 → Fin 2 → ℝ) ↦
      2 * |det2 (bdyEunit (q.2 5)) (bdyEunit (q.2 0))| ^ 2 *
        |det2 (bdyEunit (q.2 1)) (bdyEunit (q.2 0))|) p :=
    (continuousAt_const.mul (n1.abs.pow 2)).mul n2.abs
  have hden : ContinuousAt (fun q : (ZMod 6 → Fin 2 → ℝ) × (ZMod 6 → Fin 2 → ℝ) ↦
      |det2 (bdyEunit (q.2 5)) (q.1 0 - q.1 5)| *
        |det2 (bdyEunit (q.2 5)) (bdyEunit (q.2 1))|) p := n3.abs.mul n4.abs
  exact (hnum.div hden (mul_ne_zero (abs_ne_zero.2 d1) (abs_ne_zero.2 d2))).add
    continuousAt_const

/-- **The uniform curvature bound** (the compactness step of the proof of Lemma 2.4.3): the
curvature bounds `M` of the hyperbolic arcs at the boundary points of a worst disk are bounded. The
bound is a continuous function of the multi-point and its tangents, on the compact set
`bdyG K`. -/
lemma bdy_curvBound_le {K : Set (Fin 2 → ℝ)} (hK : IsWorstDisk K) {γ : ℝ → Fin 2 → ℝ}
    (hγ : IsPositiveBoundaryParam K γ) :
    ∃ C, ∀ s, IsMultiPoint s → (∀ j, s j ∈ frontier K) →
      bdyCurvBound (s 0) (s 5) (bdyEunit (bdyTangent γ (s 0)))
        (bdyEunit (bdyTangent γ (s 5))) (bdyEunit (bdyTangent γ (s 1))) ≤ C := by
  obtain ⟨C, hC⟩ := bdy_G_bound hK.1 fun p hp ↦ bdy_continuousAt_curvBoundG hK hγ hp
  refine ⟨C, fun s hs hsK ↦ ?_⟩
  have h := hC _ (bdy_mem_G hK.1 hγ hs hsK)
  simp only [bdyCurvBoundG] at h
  exact (le_abs_self _).trans h

/-- **From local to global Lipschitz bounds.** A continuous curve with
`|f(t + h) - f(t)| ≤ L h` for all small `h > 0`, at every `t`, is `L`-Lipschitz. -/
lemma bdy_lipschitz_of_local {f : ℝ → Fin 2 → ℝ} (hf : Continuous f) {L : ℝ} (hL : 0 ≤ L)
    (hloc : ∀ t, ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖f (t + h) - f t‖ ≤ L * h) :
    LipschitzWith (Real.toNNReal L) f := by
  have key : ∀ a b, a ≤ b → ‖f b - f a‖ ≤ L * (b - a) := by
    intro a b hab
    set S := {s | ‖f s - f a‖ ≤ L * (s - a)} with hS_def
    have hS : IsClosed S := isClosed_le ((hf.sub continuous_const).norm)
      (continuous_const.mul (continuous_id.sub continuous_const))
    have hsub := IsClosed.Icc_subset_of_forall_mem_nhdsWithin (a := a) (b := b)
      (hS.inter isClosed_Icc) (by simp [S]) (fun x hx ↦ ?_)
    · exact hsub ⟨hab, le_rfl⟩
    · have h1 : Tendsto (fun y ↦ y - x) (𝓝[>] x) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact ((continuous_id.sub continuous_const).tendsto' x 0 (sub_self x)).mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact mem_Ioi.2 (sub_pos.2 hy)
      filter_upwards [h1.eventually (hloc x)] with y hy
      rw [add_sub_cancel] at hy
      change ‖f y - f a‖ ≤ L * (y - a)
      calc ‖f y - f a‖ ≤ ‖f y - f x‖ + ‖f x - f a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ L * (y - x) + L * (x - a) := add_le_add hy hx.1
        _ = L * (y - a) := by ring
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hL]
  rcases le_total x y with h | h
  · rw [← norm_neg, neg_sub, abs_of_nonpos (by linarith)]
    have := key x y h
    linarith
  · rw [abs_of_nonneg (by linarith)]
    exact key y x h

/-- A `C¹` curve with nonvanishing derivative on the boundary of `K ∈ 𝔎_ccs` turns about the origin
in one direction: `det(γ, γ') ≠ 0`, since the tangent line supports `K` and avoids the interior
point `0`. -/
lemma bdy_det2_deriv_ne {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {γ : ℝ → Fin 2 → ℝ}
    (hγc : ContDiff ℝ 1 γ) (hreg : ∀ t, deriv γ t ≠ 0) (hγK : ∀ t, γ t ∈ frontier K) (t : ℝ) :
    det2 (γ t) (deriv γ t) ≠ 0 := by
  intro h
  obtain ⟨f, hfi, hfK⟩ := bdy_exists_support hK (hγK t)
  have hdiff : Differentiable ℝ γ := hγc.differentiable (by norm_num)
  have hmax : IsLocalMax (fun s ↦ f (γ s)) t :=
    Filter.Eventually.of_forall fun s ↦ hfK _ (hK.2.1.isClosed.frontier_subset (hγK s))
  have hfu : f (deriv γ t) = 0 :=
    IsLocalMax.hasDerivAt_eq_zero hmax (f.hasFDerivAt.comp_hasDerivAt t (hdiff t).hasDerivAt)
  have hy := bdy_eq_smul_of_det2_eq_zero (hreg t) h
  have h0 := hfi 0 (bdy_zero_mem_interior hK)
  rw [map_zero, hy, map_smul, hfu, smul_zero] at h0
  exact lt_irrefl _ h0

/-- The sign of `det(γ, γ')` is constant. -/
lemma bdy_det2_deriv_sign {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {γ : ℝ → Fin 2 → ℝ}
    (hγc : ContDiff ℝ 1 γ) (hreg : ∀ t, deriv γ t ≠ 0) (hγK : ∀ t, γ t ∈ frontier K) :
    (∀ t, 0 < det2 (γ t) (deriv γ t)) ∨ ∀ t, det2 (γ t) (deriv γ t) < 0 := by
  have hne := bdy_det2_deriv_ne hK hγc hreg hγK
  have hg : Continuous fun t ↦ det2 (γ t) (deriv γ t) :=
    bdy_continuous_det2 hγc.continuous (hγc.continuous_deriv le_rfl)
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩⟩ := hcon
  have h₁' := lt_of_le_of_ne h₁ (hne t₁)
  have h₂' := lt_of_le_of_ne h₂ (Ne.symm (hne t₂))
  obtain ⟨c, -, hc⟩ := intermediate_value_uIcc hg.continuousOn
    (show (0 : ℝ) ∈ uIcc _ _ from Set.mem_uIcc.2 (Or.inl ⟨h₁'.le, h₂'.le⟩))
  exact hne c hc

/-- The product rule for `det(f, g)`. -/
lemma bdy_hasDerivAt_det2_curves {f g : ℝ → Fin 2 → ℝ} {f' g' : Fin 2 → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ det2 (f s) (g s)) (det2 f' (g t) + det2 (f t) g') t := by
  have f0 := hasDerivAt_pi.1 hf 0
  have f1 := hasDerivAt_pi.1 hf 1
  have g0 := hasDerivAt_pi.1 hg 0
  have g1 := hasDerivAt_pi.1 hg 1
  have := (f0.mul g1).sub (f1.mul g0)
  convert this using 1
  · ext s; simp only [det2, Pi.sub_apply, Pi.mul_apply]
  · simp only [det2]; ring

/-- Differentiating `σ_{j+3} = -σ_j`. -/
lemma bdy_deriv_add_three {σ : ZMod 6 → ℝ → Fin 2 → ℝ}
    (hd : ∀ j, Differentiable ℝ (σ j)) (hm : ∀ t, IsMultiPoint fun j ↦ σ j t) (j : ZMod 6)
    (t : ℝ) : deriv (σ (j + 3)) t = -deriv (σ j) t := by
  have : σ (j + 3) = fun τ ↦ -σ j τ := funext fun τ ↦ (hm τ j).2.1
  rw [this]
  exact (hd j t).hasDerivAt.neg.deriv

/-- Differentiating `σ_j + σ_{j+2} + σ_{j+4} = 0`. -/
lemma bdy_deriv_sum {σ : ZMod 6 → ℝ → Fin 2 → ℝ}
    (hd : ∀ j, Differentiable ℝ (σ j)) (hm : ∀ t, IsMultiPoint fun j ↦ σ j t) (j : ZMod 6)
    (t : ℝ) : deriv (σ j) t + deriv (σ (j + 2)) t + deriv (σ (j + 4)) t = 0 := by
  have h := ((hd j t).hasDerivAt.add (hd (j + 2) t).hasDerivAt).add (hd (j + 4) t).hasDerivAt
  have hz : σ j + σ (j + 2) + σ (j + 4) = fun _ ↦ 0 :=
    funext fun τ ↦ (hm τ j).1
  rw [hz] at h
  exact h.unique (hasDerivAt_const t 0)

/-! ### Regularity of multi-curves -/

/-- **Lemma 2.4.2** (Hales 2011; `lem:sigma2:c1`). Let `K = K_min ∈ 𝔎_ccs` be a centrally symmetric
convex disk that has the worst greatest packing density. Consider a `C⁰` multi-curve
parameterization `σ` of its boundary. If `t ↦ σ₀(t)` is a positively oriented `C¹` regular curve
parameterizing the boundary of `K`, then so is `σ_j(t)` for `j = 1, …, 5`.

Proof, as in the book. Since `σ₀` is a regular `C¹` parameterization, `K` has no corners: the
support line at each boundary point is unique (`bdy_support_unique`), and the unit tangent `u(t)`
of the boundary at `σ₂(t)` is continuous in `t` (`bdy_continuous_tangent`). We have
`det(σ₀(t), u(t)) ≠ 0` and `det(σ₀'(t), σ₂(t)) ≠ 0`: otherwise the tangent line at `σ₂(t)`, resp.
`σ₀(t)`, contains an edge of the hexagon `h_K(t)`, contrary to Lemma 2.2.6
(`bdy_not_mem_frontier_of_openSegment`). The speed `s₂ = -det(σ₀', σ₂)/det(σ₀, u)` of equation
`eqn:sB` is continuous and positive, and `σ₂' = s₂ u` (`bdy_contDiff_of_det2_const`). The same
argument applies to `σ₁` (with `det(σ₀, σ₁) = √3/2`), and `σ_{j+3} = -σ_j`.

Departure from the paper (a gap in the book's argument): the book defines `σTilde₂ = σ₂(t₀) + ∫
  u s₂`
and concludes `σ₂ = σTilde₂` from the facts that `σTilde₂` has the same tangent directions and
  satisfies the
same area relation, which does not show that `σTilde₂` stays on the boundary. Instead we prove
  directly
that the difference quotients of `σ₂` converge to `s₂(t) u(t)`: the chord from `σ₂(t)` to
`σ₂(t + h)` lies between the tangent lines at its ends, so its direction tends to `u(t)`, and the
area relation `det(σ₀, σ₂) = √3/2` fixes its length (`bdy_hasDerivAt_of_det2_const`).

Departure from the paper (a step the book leaves implicit): the book takes `σ_j(t)` to be the edge
midpoints of the critical hexagon at `σ₀(t)` (Lemma 2.2.7), while the statement allows any
continuous multi-curve on the boundary. We first show that a multi-point on the boundary through
`σ₀(t)` is that set of midpoints (`bdy_eq_hexMidpoint`, comparing the chords of `K` parallel to
`σ₀(t)`); this also gives that each `σ_j` covers the boundary (`bdy_range_eq`). Lemma 2.2.6 is
stated in circle representation; it is applied after the linear normalization `m_j ↦ s_j*`, which
preserves worst disks and critical hexagons (`bdy_isWorstLatticeDisk_image`,
`bdy_isLeastAreaHexagon_image`). -/
theorem lemma2_4_2 {K : Set (Fin 2 → ℝ)} (hK : IsWorstDisk K) {σ : ZMod 6 → ℝ → Fin 2 → ℝ}
    (hσc : ∀ j, Continuous (σ j)) (hσm : ∀ t, IsMultiPoint fun j ↦ σ j t)
    (hσK : ∀ j t, σ j t ∈ frontier K) (hσ₀ : IsPositiveBoundaryParam K (σ 0)) :
    ∀ j, IsPositiveBoundaryParam K (σ j) := by
  have hK' : IsCCSDisk K := hK.1
  have hmem : ∀ x ∈ frontier K, x ∈ K := fun x hx ↦ hK'.2.1.isClosed.frontier_subset hx
  -- the multi-point `σ(t)` is the set of edge midpoints of the critical hexagon at `σ₀(t)`
  have hcrit : ∀ t, ∃ v, IsLeastAreaHexagon K v ∧ ∀ j, σ j t = hexMidpoint v j := fun t ↦ by
    obtain ⟨v, hv, hvK, hv0⟩ := bdy_exists_hexagon hK (hσK 0 t)
    exact ⟨v, hv, bdy_eq_hexMidpoint hK hv hvK (hσm t) (fun j ↦ hσK j t) hv0.symm⟩
  -- no edge of the hexagon `h_K(t)` lies on the boundary (Lemma 2.2.6)
  have hedge : ∀ t j, (1 / 2 : ℝ) • σ j t + (1 / 2 : ℝ) • σ (j + 1) t ∉ frontier K := by
    intro t j
    obtain ⟨v, hv, hσv⟩ := hcrit t
    refine bdy_not_mem_frontier_of_openSegment hK hv j ?_
    rw [← hσv, ← hσv]
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  -- if the line through `x ∈ ∂K` in a support direction `w` contains `y ∈ K`, the midpoint of
  -- `x` and `y` lies on the boundary
  have hline : ∀ {x y w : Fin 2 → ℝ}, x ∈ K → y ∈ K → w ≠ 0 → (∀ z ∈ K, 0 ≤ det2 w (z - x)) →
      det2 w (y - x) = 0 → (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ frontier K :=
    fun hx hy hw hsupp hxy ↦ bdy_midpoint_mem_frontier hK' hx hy hw hsupp hxy
  -- multi-point relations
  have e1 : ∀ t, σ 1 t = σ 0 t + σ 2 t := fun t ↦ by
    have := bdy_mp_succ (hσm t) 0; rwa [zero_add, zero_add] at this
  have e5 : ∀ t, σ 5 t = -σ 2 t := fun t ↦ by
    have := (hσm t 2).2.1; rwa [show (2 : ZMod 6) + 3 = 5 from rfl] at this
  have e21 : ∀ t, σ 2 t - σ 1 t = -σ 0 t := fun t ↦ by rw [e1]; abel
  have hsupp0 : ∀ t z, z ∈ K → 0 ≤ det2 (deriv (σ 0) t) (z - σ 0 t) :=
    fun t z hz ↦ bdy_det2_deriv_sub_nonneg hK' hσ₀ t hz
  have hU := fun j t ↦ bdy_tangent_spec hK' hσ₀ (hσK j t)
  have hUne : ∀ j t, bdyTangent (σ 0) (σ j t) ≠ 0 := fun j t h ↦ by
    have := (hU j t).1; rw [h, norm_zero] at this; exact zero_ne_one this
  -- `det(σ₀(t), u(t)) ≠ 0` for the unit tangent `u(t)` at `σ₂(t)`: otherwise the tangent line at
  -- `σ₂(t)` contains the edge through `σ₂(t)` and `σ₁(t)`, contrary to Lemma 2.2.6
  have hb2 : ∀ t, det2 (σ 0 t) (bdyTangent (σ 0) (σ 2 t)) ≠ 0 := by
    intro t h
    apply hedge t 1
    have := hline (hmem _ (hσK 2 t)) (hmem _ (hσK 1 t)) (hUne 2 t) (hU 2 t).2.1 (by
      rw [e1]; simp only [det2, Pi.add_apply, Pi.sub_apply] at h ⊢; linarith)
    rw [show (1 : ZMod 6) + 1 = 2 from rfl, add_comm]
    exact this
  -- `det(σ₀'(t), σ₂(t)) ≠ 0`: otherwise the tangent line at `σ₀(t)` contains the edge through
  -- `σ₀(t)` and `σ₁(t)`
  have hc2 : ∀ t, det2 (deriv (σ 0) t) (σ 2 t) ≠ 0 := by
    intro t h
    apply hedge t 0
    have := hline (hmem _ (hσK 0 t)) (hmem _ (hσK 1 t)) (hσ₀.2.1 t) (hsupp0 t) (by
      rw [e1, add_sub_cancel_left]; exact h)
    rwa [zero_add]
  -- the same claims for `σ₁`
  have hb1 : ∀ t, det2 (σ 0 t) (bdyTangent (σ 0) (σ 1 t)) ≠ 0 := by
    intro t h
    apply hedge t 1
    have := hline (hmem _ (hσK 1 t)) (hmem _ (hσK 2 t)) (hUne 1 t) (hU 1 t).2.1 (by
      rw [e21 t]; simp only [det2, Pi.neg_apply] at h ⊢; linarith)
    rwa [show (1 : ZMod 6) + 1 = 2 from rfl]
  have hc1 : ∀ t, det2 (deriv (σ 0) t) (σ 1 t) ≠ 0 := by
    intro t h
    apply hedge t 5
    have := hline (hmem _ (hσK 0 t)) (hmem _ (hσK 5 t)) (hσ₀.2.1 t) (hsupp0 t) (by
      rw [e5]; rw [e1] at h; simp only [det2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at h ⊢
      linarith)
    rw [show (5 : ZMod 6) + 1 = 0 from rfl, add_comm]
    exact this
  -- the area relations `det(σ₀, σ₁) = det(σ₀, σ₂) = √3/2`
  have hdet1 : ∀ t, det2 (σ 0 t) (σ 1 t) = √3 / 2 := fun t ↦ (hσm t 0).2.2
  have hdet2 : ∀ t, det2 (σ 0 t) (σ 2 t) = √3 / 2 := fun t ↦ by
    rw [← hdet1 t, e1]; simp only [det2, Pi.add_apply]; ring
  -- `σ₁, σ₂` are `C¹`, with `σ_j' = s_j u_j` (equation `eqn:sB`)
  obtain ⟨hC2, hd2⟩ := bdy_contDiff_of_det2_const hK' hσ₀ (hσc 2) (hσK 2) hdet2 hb2
  obtain ⟨hC1, hd1⟩ := bdy_contDiff_of_det2_const hK' hσ₀ (hσc 1) (hσK 1) hdet1 hb1
  have hrange := bdy_range_eq hK hσm hσK hσ₀.2.2.1
  -- the speeds `s_j` are positive
  have hP2 : IsPositiveBoundaryParam K (σ 2) := by
    refine ⟨hC2, fun t ↦ ?_, hrange 2, fun t ↦ ?_⟩
    · rw [hd2 t]
      exact smul_ne_zero (div_ne_zero (neg_ne_zero.2 (hc2 t)) (hb2 t)) (hUne 2 t)
    · have hnum : 0 < det2 (deriv (σ 0) t) (σ 2 t) := by
        have := hsupp0 t _ (hmem _ (hσK 1 t))
        rw [e1, add_sub_cancel_left] at this
        exact lt_of_le_of_ne this (Ne.symm (hc2 t))
      have hden : det2 (σ 0 t) (bdyTangent (σ 0) (σ 2 t)) < 0 := by
        have := (hU 2 t).2.1 _ (hmem _ (hσK 1 t))
        rw [e1] at this
        have h' : det2 (σ 0 t) (bdyTangent (σ 0) (σ 2 t)) ≤ 0 := by
          simp only [det2, Pi.add_apply, Pi.sub_apply] at this ⊢; linarith
        exact lt_of_le_of_ne h' (hb2 t)
      rw [hd2 t]
      have hs : 0 < -det2 (deriv (σ 0) t) (σ 2 t) / det2 (σ 0 t) (bdyTangent (σ 0) (σ 2 t)) :=
        div_pos_of_neg_of_neg (by linarith) hden
      have e : det2 (σ 2 t) ((-det2 (deriv (σ 0) t) (σ 2 t) /
          det2 (σ 0 t) (bdyTangent (σ 0) (σ 2 t))) • bdyTangent (σ 0) (σ 2 t)) =
          (-det2 (deriv (σ 0) t) (σ 2 t) / det2 (σ 0 t) (bdyTangent (σ 0) (σ 2 t))) *
            det2 (σ 2 t) (bdyTangent (σ 0) (σ 2 t)) := by
        simp only [det2, Pi.smul_apply, smul_eq_mul]; ring
      rw [e]
      exact mul_pos hs (hU 2 t).2.2
  have hP1 : IsPositiveBoundaryParam K (σ 1) := by
    refine ⟨hC1, fun t ↦ ?_, hrange 1, fun t ↦ ?_⟩
    · rw [hd1 t]
      exact smul_ne_zero (div_ne_zero (neg_ne_zero.2 (hc1 t)) (hb1 t)) (hUne 1 t)
    · have hnum : det2 (deriv (σ 0) t) (σ 1 t) < 0 := by
        have := hsupp0 t _ (hmem _ (hσK 5 t))
        rw [e5] at this
        have h' : det2 (deriv (σ 0) t) (σ 1 t) ≤ 0 := by
          rw [e1]; simp only [det2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at this ⊢
          linarith
        exact lt_of_le_of_ne h' (hc1 t)
      have hden : 0 < det2 (σ 0 t) (bdyTangent (σ 0) (σ 1 t)) := by
        have := (hU 1 t).2.1 _ (hmem _ (hσK 2 t))
        rw [e21 t] at this
        have h' : 0 ≤ det2 (σ 0 t) (bdyTangent (σ 0) (σ 1 t)) := by
          simp only [det2, Pi.neg_apply] at this ⊢; linarith
        exact lt_of_le_of_ne h' (Ne.symm (hb1 t))
      rw [hd1 t]
      have hs : 0 < -det2 (deriv (σ 0) t) (σ 1 t) / det2 (σ 0 t) (bdyTangent (σ 0) (σ 1 t)) :=
        div_pos (by linarith) hden
      have e : det2 (σ 1 t) ((-det2 (deriv (σ 0) t) (σ 1 t) /
          det2 (σ 0 t) (bdyTangent (σ 0) (σ 1 t))) • bdyTangent (σ 0) (σ 1 t)) =
          (-det2 (deriv (σ 0) t) (σ 1 t) / det2 (σ 0 t) (bdyTangent (σ 0) (σ 1 t))) *
            det2 (σ 1 t) (bdyTangent (σ 0) (σ 1 t)) := by
        simp only [det2, Pi.smul_apply, smul_eq_mul]; ring
      rw [e]
      exact mul_pos hs (hU 1 t).2.2
  -- `σ_{j+3} = -σ_j`
  have hneg : ∀ j, IsPositiveBoundaryParam K (σ j) → IsPositiveBoundaryParam K (σ (j + 3)) := by
    intro j hj
    have : σ (j + 3) = fun t ↦ -σ j t := funext fun t ↦ (hσm t j).2.1
    rw [this]
    exact bdy_isPositiveBoundaryParam_neg hK' hj
  intro j
  fin_cases j
  · exact hσ₀
  · exact hP1
  · exact hP2
  · exact hneg 0 hσ₀
  · exact hneg 1 hP1
  · exact hneg 2 hP2

/-- `det(a, b)` of Lipschitz bounded curves is Lipschitz. -/
lemma bdy_lip_det2 {a b : ℝ → Fin 2 → ℝ} {La Lb A B : ℝ}
    (ha : ∀ x y, ‖a x - a y‖ ≤ La * |x - y|) (hb : ∀ x y, ‖b x - b y‖ ≤ Lb * |x - y|)
    (hA : ∀ x, ‖a x‖ ≤ A) (hB : ∀ x, ‖b x‖ ≤ B) (hLa : 0 ≤ La) :
    ∀ x y, |det2 (a x) (b x) - det2 (a y) (b y)| ≤ 2 * (La * B + A * Lb) * |x - y| := by
  intro x y
  have e : det2 (a x) (b x) - det2 (a y) (b y) =
      det2 (a x - a y) (b x) + det2 (a y) (b x - b y) := by
    simp only [det2, Pi.sub_apply]; ring
  rw [e]
  have h1 := bdy_abs_det2_le (a x - a y) (b x)
  have h2 := bdy_abs_det2_le (a y) (b x - b y)
  have h3 : ‖a x - a y‖ * ‖b x‖ ≤ La * |x - y| * B :=
    mul_le_mul (ha x y) (hB x) (norm_nonneg _) (mul_nonneg hLa (abs_nonneg _))
  have h4 : ‖a y‖ * ‖b x - b y‖ ≤ A * (Lb * |x - y|) :=
    mul_le_mul (hA y) (hb x y) (norm_nonneg _) ((norm_nonneg _).trans (hA y))
  calc |det2 (a x - a y) (b x) + det2 (a y) (b x - b y)|
      ≤ |det2 (a x - a y) (b x)| + |det2 (a y) (b x - b y)| := abs_add_le _ _
    _ ≤ 2 * ‖a x - a y‖ * ‖b x‖ + 2 * ‖a y‖ * ‖b x - b y‖ := add_le_add h1 h2
    _ ≤ 2 * (La * |x - y| * B) + 2 * (A * (Lb * |x - y|)) := by nlinarith
    _ = 2 * (La * B + A * Lb) * |x - y| := by ring

/-- `(n/d) T` is Lipschitz for Lipschitz bounded `n`, `d`, `T` with `|d| ≥ δ > 0`. -/
lemma bdy_lip_div_smul {n d : ℝ → ℝ} {T : ℝ → Fin 2 → ℝ} {Ln Ld LT N₀ δ : ℝ}
    (hn : ∀ x y, |n x - n y| ≤ Ln * |x - y|) (hd : ∀ x y, |d x - d y| ≤ Ld * |x - y|)
    (hT : ∀ x y, ‖T x - T y‖ ≤ LT * |x - y|) (hN : ∀ x, |n x| ≤ N₀) (hδ : 0 < δ)
    (hD : ∀ x, δ ≤ |d x|) (hT1 : ∀ x, ‖T x‖ ≤ 1) (hLn : 0 ≤ Ln) (hLd : 0 ≤ Ld) :
    ∀ x y, ‖(n x / d x) • T x - (n y / d y) • T y‖ ≤
      (Ln / δ + N₀ * Ld / δ ^ 2 + N₀ / δ * LT) * |x - y| := by
  intro x y
  have hdx : 0 < |d x| := hδ.trans_le (hD x)
  have hdy : 0 < |d y| := hδ.trans_le (hD y)
  have hN0 : 0 ≤ N₀ := (abs_nonneg _).trans (hN x)
  have hdx0 : d x ≠ 0 := abs_pos.1 hdx
  have hdy0 : d y ≠ 0 := abs_pos.1 hdy
  have hq : |n x / d x - n y / d y| ≤ (Ln / δ + N₀ * Ld / δ ^ 2) * |x - y| := by
    have e : n x / d x - n y / d y = (n x - n y) / d x + n y * (d y - d x) / (d x * d y) := by
      field_simp; ring
    rw [e]
    have h1 : |(n x - n y) / d x| ≤ Ln / δ * |x - y| := by
      rw [abs_div, div_le_iff₀ hdx]
      calc |n x - n y| ≤ Ln * |x - y| := hn x y
        _ = Ln / δ * |x - y| * δ := by field_simp
        _ ≤ Ln / δ * |x - y| * |d x| := by
          gcongr; exact hD x
    have h2 : |n y * (d y - d x) / (d x * d y)| ≤ N₀ * Ld / δ ^ 2 * |x - y| := by
      rw [abs_div, abs_mul, abs_mul, div_le_iff₀ (mul_pos hdx hdy)]
      have := hd y x
      rw [abs_sub_comm y x] at this
      calc |n y| * |d y - d x| ≤ N₀ * (Ld * |x - y|) :=
            mul_le_mul (hN y) this (abs_nonneg _) hN0
        _ = N₀ * Ld / δ ^ 2 * |x - y| * (δ * δ) := by field_simp
        _ ≤ N₀ * Ld / δ ^ 2 * |x - y| * (|d x| * |d y|) := by
          have : 0 ≤ N₀ * Ld / δ ^ 2 * |x - y| := by positivity
          gcongr
          · exact hD x
          · exact hD y
    calc _ ≤ |(n x - n y) / d x| + |n y * (d y - d x) / (d x * d y)| := abs_add_le _ _
      _ ≤ Ln / δ * |x - y| + N₀ * Ld / δ ^ 2 * |x - y| := add_le_add h1 h2
      _ = (Ln / δ + N₀ * Ld / δ ^ 2) * |x - y| := by ring
  have hρ : |n y / d y| ≤ N₀ / δ := by
    rw [abs_div, div_le_div_iff₀ hdy hδ]
    calc |n y| * δ ≤ N₀ * δ := by gcongr; exact hN y
      _ ≤ N₀ * |d y| := by gcongr; exact hD y
  have e : (n x / d x) • T x - (n y / d y) • T y =
      (n x / d x - n y / d y) • T x + (n y / d y) • (T x - T y) := by
    rw [sub_smul, smul_sub]; abel
  rw [e]
  calc ‖(n x / d x - n y / d y) • T x + (n y / d y) • (T x - T y)‖
      ≤ ‖(n x / d x - n y / d y) • T x‖ + ‖(n y / d y) • (T x - T y)‖ := norm_add_le _ _
    _ = |n x / d x - n y / d y| * ‖T x‖ + |n y / d y| * ‖T x - T y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (Ln / δ + N₀ * Ld / δ ^ 2) * |x - y| * 1 + N₀ / δ * (LT * |x - y|) := by
        gcongr
        · exact hT1 x
        · exact hT x y
    _ = (Ln / δ + N₀ * Ld / δ ^ 2 + N₀ / δ * LT) * |x - y| := by ring

/-- A Lipschitz bound in the form `‖f x - f y‖ ≤ L |x - y|`. -/
lemma bdy_lipschitzWith_of_le {f : ℝ → Fin 2 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x y, ‖f x - f y‖ ≤ L * |x - y|) : LipschitzWith (Real.toNNReal L) f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hL]; exact h x y

lemma bdy_le_of_lipschitzWith {f : ℝ → Fin 2 → ℝ} {C : NNReal} (h : LipschitzWith C f) :
    ∀ x y, ‖f x - f y‖ ≤ (C : ℝ) * |x - y| := fun x y ↦ by
  rw [← dist_eq_norm, ← Real.dist_eq]; exact h.dist_le_mul x y

/-- A vector with `v₀² + v₁² ≤ 1` has sup norm at most `1`. -/
lemma bdy_norm_le_one {v : Fin 2 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 = 1) : ‖v‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
    rw [Real.norm_eq_abs]; exact bdy_abs_le_one_of_sq hv i

/-- **Lemma 2.4.3 for a positively oriented `σ₀`.** -/
lemma bdy_lemma2_4_3_pos {K : Set (Fin 2 → ℝ)} (hK : IsWorstDisk K) {σ : ZMod 6 → ℝ → Fin 2 → ℝ}
    (hσ : ∀ j, ContDiff ℝ 1 (σ j)) (hσm : ∀ t, IsMultiPoint fun j ↦ σ j t)
    (hσK : ∀ j t, σ j t ∈ frontier K) (hσ₀ : IsPositiveBoundaryParam K (σ 0))
    (harc : ∀ t, deriv (σ 0) t 0 ^ 2 + deriv (σ 0) t 1 ^ 2 = 1) :
    ∀ j, ∃ C, LipschitzWith C (deriv (σ j)) := by
  have hK' := hK.1
  -- by Lemma 2.4.2 all `σ_j` are positively oriented regular `C¹` parameterizations
  have hP := lemma2_4_2 hK (fun j ↦ (hσ j).continuous) hσm hσK hσ₀
  have hdiff : ∀ j, Differentiable ℝ (σ j) := fun j ↦ (hσ j).differentiable (by norm_num)
  have hu : ∀ j t, bdyEunit (deriv (σ j) t) = bdyEunit (bdyTangent (σ 0) (σ j t)) := by
    intro j t
    rw [bdy_tangent_eq_deriv hK' hσ₀ (hP j) t,
      bdy_eunit_smul _ (inv_pos.2 (norm_pos_iff.2 ((hP j).2.1 t)))]
  -- the uniform curvature bound of the hyperbolic arcs (compactness)
  obtain ⟨C, hC⟩ := bdy_curvBound_le hK hσ₀
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  -- the local estimate of the turning of the tangent along each `σ_j`
  have hloc : ∀ j t, ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ‖bdyEunit (deriv (σ j) (t + h)) - bdyEunit (deriv (σ j) t)‖ ≤
        16 * C' * ‖σ j (t + h) - σ j t‖ := by
    intro j t
    obtain ⟨v, hv, hvK, hv0, hev⟩ := bdy_tangent_local hK hσ₀ (hP j) t
    obtain ⟨t', ht'⟩ : σ j t ∈ range (σ 0) := by rw [hσ₀.2.2.1]; exact hσK j t
    have hsv := bdy_eq_hexMidpoint hK hv hvK (hσm t') (fun k ↦ hσK k t') (by rw [ht', hv0])
    have hb := hC _ (hσm t') (fun k ↦ hσK k t')
    have hM : bdyCurvBound (σ j t) (hexMidpoint v 5) (bdyEunit (deriv (σ j) t))
        (bdyEunit (bdyTangent (σ 0) (hexMidpoint v 5)))
        (bdyEunit (bdyTangent (σ 0) (hexMidpoint v 1))) ≤ C' := by
      rw [hu, ← hsv 5, ← hsv 1, ← ht']
      exact hb.trans (le_max_left _ _)
    filter_upwards [hev] with h hh
    exact hh.trans (by gcongr)
  -- `σ₀'` is Lipschitz
  have hd0 : ∀ t, bdyEunit (deriv (σ 0) t) = deriv (σ 0) t := fun t ↦ by
    simp only [bdyEunit, harc t, Real.sqrt_one, inv_one, one_smul]
  have hσ0' : ∀ t, ‖deriv (σ 0) t‖ ≤ 1 := fun t ↦ bdy_norm_le_one (harc t)
  have hlip0 : LipschitzWith 1 (σ 0) :=
    lipschitzWith_of_nnNorm_deriv_le (hdiff 0) fun t ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]; exact hσ0' t
  have hL0 : LipschitzWith (Real.toNNReal (16 * C')) (deriv (σ 0)) := by
    refine bdy_lipschitz_of_local ((hσ 0).continuous_deriv le_rfl) (by positivity) fun t ↦ ?_
    filter_upwards [hloc 0 t, self_mem_nhdsWithin] with h hh hpos
    have hpos' : (0 : ℝ) < h := hpos
    rw [hd0, hd0] at hh
    have : ‖σ 0 (t + h) - σ 0 t‖ ≤ h := by
      have := hlip0.dist_le_mul (t + h) t
      rw [dist_eq_norm, Real.dist_eq, add_sub_cancel_left, abs_of_pos hpos'] at this
      simpa using this
    calc _ ≤ 16 * C' * ‖σ 0 (t + h) - σ 0 t‖ := hh
      _ ≤ 16 * C' * h := by gcongr
  have hL0' := bdy_le_of_lipschitzWith hL0
  rw [Real.coe_toNNReal _ (by positivity)] at hL0'
  -- bounds by compactness: `|σ_j| ≤ R` and `|det(σ₀, T₁)| ≥ δ`
  obtain ⟨R, hR⟩ : ∃ R, ∀ z ∈ K, ‖z‖ ≤ R := hK'.2.1.isBounded.exists_norm_le
  have hσR : ∀ k t, ‖σ k t‖ ≤ R := fun k t ↦ hR _ (bdy_mem hK' (hP k) t)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hσR 0 0)
  have hFc : ∀ p ∈ bdyG K, ContinuousAt
      (fun p : (ZMod 6 → Fin 2 → ℝ) × (ZMod 6 → Fin 2 → ℝ) ↦
        (det2 (p.1 0) (bdyEunit (p.2 1)))⁻¹) p := by
    intro p hp
    obtain ⟨hne, h1, -, -⟩ := bdy_G_nondeg hK hσ₀ hp
    have hE1 : ContinuousAt (fun q : (ZMod 6 → Fin 2 → ℝ) × (ZMod 6 → Fin 2 → ℝ) ↦
        bdyEunit (q.2 1)) p :=
      ContinuousAt.comp (g := bdyEunit)
        (f := fun q : (ZMod 6 → Fin 2 → ℝ) × (ZMod 6 → Fin 2 → ℝ) ↦ q.2 1)
        (bdy_continuousAt_eunit (hne 1)) ((continuous_apply 1).comp continuous_snd).continuousAt
    have hS0 : ContinuousAt (fun q : (ZMod 6 → Fin 2 → ℝ) × (ZMod 6 → Fin 2 → ℝ) ↦ q.1 0) p :=
      ((continuous_apply 0).comp continuous_fst).continuousAt
    have hd : det2 (p.1 0) (bdyEunit (p.2 1)) ≠ 0 := by
      rw [bdy_det2_eunit_right]
      exact mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (bdy_sq_pos (hne 1))).ne') h1
    exact (bdy_tendsto_det2 hS0 hE1).inv₀ hd
  obtain ⟨B, hB⟩ := bdy_G_bound hK' hFc
  set T : ℝ → Fin 2 → ℝ := fun t ↦ bdyEunit (deriv (σ 1) t) with hT_def
  set D : ℝ → ℝ := fun t ↦ det2 (σ 0 t) (T t) with hD_def
  set N : ℝ → ℝ := fun t ↦ -det2 (deriv (σ 0) t) (σ 1 t) with hN_def
  have hDne : ∀ t, D t ≠ 0 := fun t ↦ by
    change det2 (σ 0 t) (bdyEunit (deriv (σ 1) t)) ≠ 0
    rw [hu 1 t, bdy_det2_eunit_right]
    exact mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (bdy_sq_pos (fun h ↦ by
      have := (bdy_tangent_spec hK' hσ₀ (hσK 1 t)).1; rw [h, norm_zero] at this
      exact zero_ne_one this))).ne')
      (bdy_det2_tangent_one_ne hK hσ₀ (hσm t) (fun k ↦ hσK k t))
  have hDinv : ∀ t, |(D t)⁻¹| ≤ B := fun t ↦ by
    have := hB _ (bdy_mem_G hK' hσ₀ (hσm t) (fun k ↦ hσK k t))
    simp only [hD_def, hT_def, hu 1 t]
    exact this
  have hB0 : 0 < B := (abs_pos.2 (inv_ne_zero (hDne 0))).trans_le (hDinv 0)
  have hδ : ∀ t, B⁻¹ ≤ |D t| := fun t ↦ by
    have := hDinv t
    rw [abs_inv] at this
    exact inv_le_of_inv_le₀ (abs_pos.2 (hDne t)) this
  -- the speed of `σ₁` from the area relation `det(σ₀, σ₁) = √3/2`
  have harea : ∀ t, det2 (deriv (σ 0) t) (σ 1 t) + det2 (σ 0 t) (deriv (σ 1) t) = 0 := by
    intro t
    have hd := bdy_hasDerivAt_det2_curves (hdiff 0 t).hasDerivAt (hdiff 1 t).hasDerivAt
    have hconst : (fun s ↦ det2 (σ 0 s) (σ 1 s)) = fun _ ↦ √3 / 2 :=
      funext fun s ↦ (hσm s 0).2.2
    rw [hconst] at hd
    exact hd.unique (hasDerivAt_const t _)
  have hσ1' : ∀ t, deriv (σ 1) t = (N t / D t) • T t := by
    intro t
    have hne := (hP 1).2.1 t
    have h1 := bdy_eq_smul_eunit hne
    have h2 : √(deriv (σ 1) t 0 ^ 2 + deriv (σ 1) t 1 ^ 2) * D t = N t := by
      have := harea t
      conv at this => rw [h1]
      simp only [hD_def, hN_def, hT_def, det2, Pi.smul_apply, smul_eq_mul] at this ⊢
      linarith
    rw [← h2, mul_div_cancel_right₀ _ (hDne t)]
    exact h1
  -- bounds
  have hN : ∀ t, |N t| ≤ 2 * R := fun t ↦ by
    have := bdy_abs_det2_le (deriv (σ 0) t) (σ 1 t)
    simp only [hN_def, abs_neg]
    nlinarith [hσ0' t, hσR 1 t, norm_nonneg (deriv (σ 0) t), norm_nonneg (σ 1 t)]
  have hT1 : ∀ t, ‖T t‖ ≤ 1 := fun t ↦ bdy_norm_le_one (bdy_eunit_sq ((hP 1).2.1 t))
  set P := 2 * R * B with hP_def
  have hP0 : 0 ≤ P := by positivity
  have hσ1'b : ∀ t, ‖deriv (σ 1) t‖ ≤ P := fun t ↦ by
    rw [hσ1', norm_smul, Real.norm_eq_abs, abs_div]
    have h1 : |N t| / |D t| ≤ 2 * R * B := by
      rw [div_le_iff₀ (abs_pos.2 (hDne t))]
      have := hδ t
      calc |N t| ≤ 2 * R := hN t
        _ = 2 * R * B * B⁻¹ := by field_simp
        _ ≤ 2 * R * B * |D t| := by gcongr
    calc |N t| / |D t| * ‖T t‖ ≤ 2 * R * B * 1 :=
          mul_le_mul h1 (hT1 t) (norm_nonneg _) (by positivity)
      _ = P := by rw [mul_one]
  have hlip1 : LipschitzWith (Real.toNNReal P) (σ 1) :=
    lipschitzWith_of_nnNorm_deriv_le (hdiff 1) fun t ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hP0]; exact hσ1'b t
  have hl1 := bdy_le_of_lipschitzWith hlip1
  rw [Real.coe_toNNReal _ hP0] at hl1
  -- `T₁` is Lipschitz
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun t ↦
    ContinuousAt.comp (g := bdyEunit) (f := deriv (σ 1)) (bdy_continuousAt_eunit ((hP 1).2.1 t))
      ((hσ 1).continuous_deriv le_rfl).continuousAt
  have hLT : LipschitzWith (Real.toNNReal (16 * C' * P)) T := by
    refine bdy_lipschitz_of_local hTc (by positivity) fun t ↦ ?_
    filter_upwards [hloc 1 t, self_mem_nhdsWithin] with h hh hpos
    have hpos' : (0 : ℝ) < h := hpos
    have := hl1 (t + h) t
    rw [add_sub_cancel_left, abs_of_pos hpos'] at this
    calc ‖T (t + h) - T t‖ ≤ 16 * C' * ‖σ 1 (t + h) - σ 1 t‖ := hh
      _ ≤ 16 * C' * (P * h) := by gcongr
      _ = 16 * C' * P * h := by ring
  have hlT := bdy_le_of_lipschitzWith hLT
  rw [Real.coe_toNNReal _ (by positivity)] at hlT
  -- `N` and `D` are Lipschitz
  have hlN : ∀ x y, |N x - N y| ≤ 2 * (16 * C' * R + 1 * P) * |x - y| := fun x y ↦ by
    have := bdy_lip_det2 hL0' hl1 hσ0' (hσR 1) (by positivity) x y
    simp only [hN_def]
    rw [show - det2 (deriv (σ 0) x) (σ 1 x) - -det2 (deriv (σ 0) y) (σ 1 y) =
      -(det2 (deriv (σ 0) x) (σ 1 x) - det2 (deriv (σ 0) y) (σ 1 y)) by ring, abs_neg]
    exact this
  have hl0 := bdy_le_of_lipschitzWith hlip0
  simp only [NNReal.coe_one] at hl0
  have hlD : ∀ x y, |D x - D y| ≤ 2 * (1 * 1 + R * (16 * C' * P)) * |x - y| := fun x y ↦
    bdy_lip_det2 hl0 hlT (hσR 0) hT1 zero_le_one x y
  -- `σ₁' = (N/D) T₁` is Lipschitz
  have hL1 : ∃ C, LipschitzWith C (deriv (σ 1)) := by
    have key := bdy_lip_div_smul hlN hlD hlT hN (inv_pos.2 hB0) hδ hT1 (by positivity)
      (by positivity)
    set L := 2 * (16 * C' * R + 1 * P) / B⁻¹ + 2 * R * (2 * (1 * 1 + R * (16 * C' * P))) / B⁻¹ ^ 2
      + 2 * R / B⁻¹ * (16 * C' * P) with hL_def
    have hL : 0 ≤ L := by positivity
    refine ⟨_, bdy_lipschitzWith_of_le (f := deriv (σ 1)) hL fun x y ↦ ?_⟩
    rw [hσ1', hσ1']
    exact key x y
  obtain ⟨C₁, hL1⟩ := hL1
  -- the other curves: `σ₂ = σ₁ - σ₀`, `σ_{j+3} = -σ_j`
  have hd2 : ∀ t, deriv (σ 2) t = deriv (σ 1) t - deriv (σ 0) t := fun t ↦ by
    have : σ 2 = fun s ↦ σ 1 s - σ 0 s := funext fun s ↦ by
      have := bdy_mp_succ (hσm s) 0
      rw [zero_add, zero_add] at this
      change σ 2 s = σ 1 s - σ 0 s
      rw [this]; abel
    rw [this]
    exact ((hdiff 1 t).hasDerivAt.sub (hdiff 0 t).hasDerivAt).deriv
  have hL2 : LipschitzWith (C₁ + Real.toNNReal (16 * C')) (deriv (σ 2)) := by
    have := hL1.sub hL0
    convert this using 1
    funext t; exact hd2 t
  have hneg : ∀ j (C : NNReal), LipschitzWith C (deriv (σ j)) →
      LipschitzWith C (deriv (σ (j + 3))) := by
    intro j C hj
    have : deriv (σ (j + 3)) = fun t ↦ -deriv (σ j) t :=
      funext fun t ↦ bdy_deriv_add_three hdiff hσm j t
    rw [this]
    exact hj.neg
  intro j
  fin_cases j
  · exact ⟨_, hL0⟩
  · exact ⟨_, hL1⟩
  · exact ⟨_, hL2⟩
  · exact ⟨_, hneg 0 _ hL0⟩
  · exact ⟨_, hneg 1 _ hL1⟩
  · exact ⟨_, hneg 2 _ hL2⟩

/-- **Lemma 2.4.3** (Hales 2011, Lemmas 17 and 18; `lem:tangents-lipschitz`). Let `σ` be a `C¹`
multi-curve parameterization of the boundary of `K = K_min ∈ 𝔎_ccs`, giving worst greatest packing
density. Assume that the curve `σ₀` is parameterized according to arclength. Then the tangents
`σ_j'` are Lipschitz continuous for all `j`.

Proof, the book's (Hales 2011, Lemmas 17–18). If `σ₀` turns clockwise, reverse the time; so
let `σ₀` be positively oriented, and then all `σ_j` are, by Lemma 2.4.2.
* At each boundary point `x`, the arc of the hyperbola of Remark 2.2.4, whose asymptotes are the
  tangent lines at the neighbouring midpoints `s_{±1}` of the critical hexagon at `x`, lies in `K`
  near `x`. In the frame `(u, n)` of the unit tangent and normal at `x`, it is a graph
  `η(ξ)` with `|η| ≤ M(x) ξ²` (`bdy_hyperbola_local`, `bdy_hyperbola_mem`).
* The curvature bounds `M(x)` are bounded by some `κ`. This is the book's "continuity over the
  compact boundary", made precise: `M` is a continuous function of the multi-point at `x` and its
  unit tangents, on a compact set of such data (`bdy_curvBound_le`).
* The curve lies between its tangent line and the hyperbolic arc. Concretely, for `y = σ(t + h)`
  near `x = σ(t)`, the tangent line at `y` supports `K` and so passes between `x` and the arc point
  at `ξ = 2⟨y - x, u⟩`. This bounds the turning of the unit tangent by
  `|T(t + h) - T(t)| ≤ 16 κ |σ(t + h) - σ(t)|` (`bdy_tangent_diff_le`, `bdy_tangent_local`), which
  gives the Lipschitz continuity of `σ₀'` (`bdy_lipschitz_of_local`).
* For `j ≠ 0`, differentiating `det(σ₀, σ₁) = √3/2` gives the speed of `σ₁` as
  `-det(σ₀', σ₁)/det(σ₀, T₁)` (equation `eqn:sB`), a quotient of Lipschitz functions whose
  denominator is bounded away from `0` by compactness. The unit tangent `T₁` is Lipschitz by the
  same estimate along `σ₁`. Finally `σ₂ = σ₁ - σ₀` and `σ_{j+3} = -σ_j`.

The book sketches these steps (the TeX notes that the details of its final "now follows" are in
handwritten notes; E9). Filled in here: the uniform bound by compactness of the multi-points with
their tangents, the passage from local bounds to a global Lipschitz bound along `ℝ`, and, as the
statement does not fix the orientation of `σ₀`, the clockwise case by reversing time. Two
mechanical variants of the book's argument:
* the book places in `K`, at each point, an osculating circle of curvature `κ` obtained from the
  hyperbolic arcs, and uses it only through the constraint that the curve passes between the
  tangent line and a curve `|η| ≤ κ ξ²`; the proof uses the hyperbolic arcs themselves, which
  give this constraint directly;
* the book treats `j ≠ 0` at `j = 2`, "by evident symmetries", through the arclength
  reparameterization `σTilde₂` of `σ₂`; the proof makes the symmetric choice `j = 1` (then
  `σ₂ = σ₁ - σ₀`), with the book's formula for the speed of `σ₁`, and shows the unit tangent
  `T₁ = dσTilde₁/ds` Lipschitz in `t` by the estimate of the first part along `σ₁`, the chord
  `|σ₁(t + h) - σ₁(t)| ≤ P h` taking the place of the arclength `s(t + h) - s(t)`. -/
theorem lemma2_4_3 {K : Set (Fin 2 → ℝ)} (hK : IsWorstDisk K) {σ : ZMod 6 → ℝ → Fin 2 → ℝ}
    (hσ : ∀ j, ContDiff ℝ 1 (σ j)) (hσm : ∀ t, IsMultiPoint fun j ↦ σ j t)
    (hσK : ∀ j t, σ j t ∈ frontier K) (hσ₀ : range (σ 0) = frontier K)
    (harc : ∀ t, deriv (σ 0) t 0 ^ 2 + deriv (σ 0) t 1 ^ 2 = 1) :
    ∀ j, ∃ C, LipschitzWith C (deriv (σ j)) := by
  have hK' := hK.1
  have hreg : ∀ t, deriv (σ 0) t ≠ 0 := fun t h ↦ by
    have := harc t; rw [h] at this; simp at this
  -- `σ₀` turns about the origin in one direction; if it is negative, reverse the time
  rcases bdy_det2_deriv_sign hK' (hσ 0) hreg (hσK 0) with hpos | hneg
  · exact bdy_lemma2_4_3_pos hK hσ hσm hσK ⟨hσ 0, hreg, hσ₀, hpos⟩ harc
  · set σ' : ZMod 6 → ℝ → Fin 2 → ℝ := fun j t ↦ σ j (-t) with hσ'_def
    have hd' : ∀ j t, deriv (σ' j) t = -deriv (σ j) (-t) := fun j t ↦ by
      have h := (((hσ j).differentiable (by norm_num)) (-t)).hasDerivAt.scomp t
        (hasDerivAt_neg t)
      rw [neg_one_smul] at h
      exact h.deriv
    have hP' : IsPositiveBoundaryParam K (σ' 0) := by
      refine ⟨(hσ 0).comp contDiff_neg, fun t ↦ by rw [hd']; exact neg_ne_zero.2 (hreg _), ?_,
        fun t ↦ ?_⟩
      · rw [← hσ₀]
        exact neg_surjective.range_comp (σ 0)
      · rw [hd']
        have := hneg (-t)
        simp only [σ', det2, Pi.neg_apply] at this ⊢
        linarith
    have harc' : ∀ t, deriv (σ' 0) t 0 ^ 2 + deriv (σ' 0) t 1 ^ 2 = 1 := fun t ↦ by
      rw [hd']; simpa using harc (-t)
    have h' := bdy_lemma2_4_3_pos hK (σ := σ') (fun j ↦ (hσ j).comp contDiff_neg)
      (fun t ↦ hσm (-t)) (fun j t ↦ hσK j (-t)) hP' harc'
    intro j
    obtain ⟨C, hC⟩ := h' j
    refine ⟨C, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    have h := hC.dist_le_mul (-x) (-y)
    rw [hd', hd', neg_neg, neg_neg, dist_neg_neg, dist_neg_neg] at h
    exact h

/-- **Corollary 2.4.4** (`lem:multi-curve-c2`). Under the hypotheses of Lemma 2.4.3, the functions
`σ_j'(t)` are differentiable almost everywhere. -/
theorem corollary2_4_4 {K : Set (Fin 2 → ℝ)} (hK : IsWorstDisk K) {σ : ZMod 6 → ℝ → Fin 2 → ℝ}
    (hσ : ∀ j, ContDiff ℝ 1 (σ j)) (hσm : ∀ t, IsMultiPoint fun j ↦ σ j t)
    (hσK : ∀ j t, σ j t ∈ frontier K) (hσ₀ : range (σ 0) = frontier K)
    (harc : ∀ t, deriv (σ 0) t 0 ^ 2 + deriv (σ 0) t 1 ^ 2 = 1) :
    ∀ j, ∀ᵐ t, DifferentiableAt ℝ (deriv (σ j)) t := by
  intro j
  obtain ⟨C, hC⟩ := lemma2_4_3 hK hσ hσm hσK hσ₀ harc j
  exact LipschitzWith.ae_differentiableAt (μ := volume) hC

/-! ### Convexity of multi-curves -/

/-- `σ_j'(t)` does not point into the hexagon `h_K(t)` (first part of the proof of Lemma 2.4.5):
the tangent line at `s_j` supports `K`, which contains `h_K(t)` and so `s_{j+1}`, so `σ_j'(t)`
does not cross the edge `s_j s_{j+1}`: `det(σ_j', s_{j+1} - s_j) = det(σ_j', s_{j+2}) ≥ 0`. -/
private lemma bdy_not_into_hexagon {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K)
    {σ : ZMod 6 → ℝ → Fin 2 → ℝ} (hσ : IsBoundaryMultiCurve K σ) (j : ZMod 6) (t : ℝ) :
    0 ≤ det2 (deriv (σ j) t) (σ (j + 2) t) := by
  obtain ⟨hpar, hm⟩ := hσ
  have e1 : σ (j + 1) t = σ j t + σ (j + 2) t := bdy_mp_succ (hm t) j
  have h := bdy_det2_deriv_sub_nonneg hK (hpar j) t (bdy_mem hK (hpar (j + 1)) t)
  rwa [e1, add_sub_cancel_left] at h

/-- The closed star condition (first part of the proof of Lemma 2.4.5): `σ_j'(t)` lies in the
closed cone spanned by `s_{j+1} - s_j = s_{j+2}` and `s_{j+1}`. That `det(σ_j', s_{j+2}) ≥ 0` is
`bdy_not_into_hexagon`. Dually, `σ_j'(t)` does not point beyond the ray from `s_j` through
`s_j + s_{j+1}`, as that would force `σ_{j+1}'(t)` to point into `h_K(t)`: differentiating
`det(σ_j, σ_{j+1}) = √3/2` gives `det(s_{j+1}, σ_j') = det(s_j, σ_{j+1}') = det(σ_{j+1}', s_{j+3})`,
which is `≥ 0` by `bdy_not_into_hexagon` at `j + 1`. (Writing `σ_k' = α_k s_{k+2} + β_k s_{k+1}`,
the identity is `α_j = β_{j+1}`. The book has `σ_{j+2}'` here, an index slip; E10.) -/
private lemma bdy_cone_closed {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K)
    {σ : ZMod 6 → ℝ → Fin 2 → ℝ} (hσ : IsBoundaryMultiCurve K σ) (j : ZMod 6) (t : ℝ) :
    0 ≤ det2 (σ (j + 1) t) (deriv (σ j) t) ∧ 0 ≤ det2 (deriv (σ j) t) (σ (j + 2) t) := by
  refine ⟨?_, bdy_not_into_hexagon hK hσ j t⟩
  -- `σ_{j+1}'(t)` does not point into `h_K(t)`
  have hn := bdy_not_into_hexagon hK hσ (j + 1) t
  obtain ⟨hpar, hm⟩ := hσ
  have hd : ∀ i, Differentiable ℝ (σ i) := fun i ↦ (hpar i).1.differentiable (by norm_num)
  -- differentiate `det(σ_j, σ_{j+1}) = √3/2`
  have harea : det2 (deriv (σ j) t) (σ (j + 1) t) + det2 (σ j t) (deriv (σ (j + 1)) t) = 0 := by
    have h := bdy_hasDerivAt_det2_curves (hd j t).hasDerivAt (hd (j + 1) t).hasDerivAt
    have hconst : (fun τ ↦ det2 (σ j τ) (σ (j + 1) τ)) = fun _ ↦ √3 / 2 :=
      funext fun τ ↦ (hm τ j).2.2
    rw [hconst] at h
    exact h.unique (hasDerivAt_const t _)
  have e3 : σ (j + 1 + 2) t = -σ j t := by
    rw [show j + 1 + 2 = j + 3 by ring]; exact (hm t j).2.1
  rw [e3] at hn
  unfold det2 at harea hn ⊢
  simp only [Pi.neg_apply] at hn
  linarith

/-- The tangent `σ_k'(t)` does not point along the edge `s_k s_{k+1}` (second part of the proof
of Lemma 2.4.5). Otherwise the tangent line at `s_k` contains `s_{k+1}`, so it is also tangent to
`σ_{k+1}` there; then `σ_k'`, `σ_{k+1}'` and hence `σ_{k+2}' = σ_{k+1}' - σ_k'` are parallel to
`s_{k+2}`, and the closed cone at `k + 2` contains no nonzero vector in that direction. -/
private lemma bdy_det2_deriv_two_ne {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K)
    {σ : ZMod 6 → ℝ → Fin 2 → ℝ} (hσ : IsBoundaryMultiCurve K σ) (k : ZMod 6) (t : ℝ) :
    det2 (deriv (σ k) t) (σ (k + 2) t) ≠ 0 := by
  intro h
  have hcone := bdy_cone_closed hK hσ (k + 2) t
  obtain ⟨hpar, hm⟩ := hσ
  have hd : ∀ i, Differentiable ℝ (σ i) := fun i ↦ (hpar i).1.differentiable (by norm_num)
  have e1 : σ (k + 1) t = σ k t + σ (k + 2) t := bdy_mp_succ (hm t) k
  -- the tangent line at `s_k` passes through `s_{k+1}`, so it is tangent to `σ_{k+1}`
  have hv : det2 (deriv (σ k) t) (deriv (σ (k + 1)) t) = 0 := by
    refine bdy_det2_deriv_eq_zero hK (hpar k) (hd (k + 1))
      (fun τ ↦ bdy_mem hK (hpar (k + 1)) τ) ?_
    rw [e1, add_sub_cancel_left]
    exact h
  -- `σ_{k+2}' = σ_{k+1}' - σ_k'`
  have hsum := bdy_deriv_sum hd hm k t
  have h4 : deriv (σ (k + 4)) t = -deriv (σ (k + 1)) t := by
    have := bdy_deriv_add_three hd hm (k + 1) t
    rwa [show k + 1 + 3 = k + 4 by ring] at this
  rw [h4] at hsum
  have hw : deriv (σ (k + 2)) t = deriv (σ (k + 1)) t - deriv (σ k) t := by
    linear_combination hsum
  have huw : det2 (deriv (σ k) t) (deriv (σ (k + 2)) t) = 0 := by
    rw [hw]
    unfold det2 at hv ⊢
    simp only [Pi.sub_apply]
    linear_combination hv
  have hbw := bdy_det2_eq_zero_of_parallel ((hpar k).2.1 t) h huw
  -- the closed cone at `k + 2`
  have e3 : σ (k + 2 + 1) t = -σ k t := by
    rw [show k + 2 + 1 = k + 3 by ring]; exact (hm t k).2.1
  have e4 : σ (k + 2 + 2) t = -(σ k t + σ (k + 2) t) := by
    rw [show k + 2 + 2 = k + 1 + 3 by ring, ← e1]; exact (hm t (k + 1)).2.1
  rw [e3, e4] at hcone
  obtain ⟨hc1, hc2⟩ := hcone
  have haw : det2 (σ k t) (deriv (σ (k + 2)) t) = 0 := by
    unfold det2 at hc1 hc2 hbw ⊢
    simp only [Pi.neg_apply, Pi.add_apply] at hc1 hc2
    linarith
  have hab : det2 (σ k t) (σ (k + 2) t) ≠ 0 := by
    have := (hm t k).2.2
    simp only at this
    rw [e1] at this
    have h' : det2 (σ k t) (σ (k + 2) t) = √3 / 2 := by
      rw [← this]; unfold det2; simp only [Pi.add_apply]; ring
    rw [h']
    positivity
  exact (hpar (k + 2)).2.1 t (bdy_eq_zero_of_det2 hab haw hbw)

/-- **Lemma 2.4.5** (star conditions; `lem:star-conditions`). Let `K ∈ 𝔎_ccs` be a convex disk with
boundary parameterized by the `C¹` regular multi-curve `σ`. At a given time `t`, let
`j ↦ s_j = σ_j(t)` be a multi-point on the boundary of `K`. Then for each `j` and time `t`, the
tangent `σ_j'(t)` points into the open cone with apex `s_j` and bounding rays through `s_{j+1}` and
`s_j + s_{j+1}`: `σ_j'(t) = α (s_{j+1} - s_j) + β s_{j+1}` with `α, β > 0`.

Proof, as in the book. The hexagon `h_K(t)` lies in `K`, and `σ_j'(t)` cannot point into it: the
tangent line at `s_j` supports `K` (`bdy_not_into_hexagon`). Dually, it cannot point beyond the ray
from `s_j` through `s_j + s_{j+1}`, as that would force `σ_{j+1}'(t)` to point into `h_K(t)`
(`bdy_cone_closed`; differentiate `det(σ_j, σ_{j+1}) = √3/2`). The book writes `σ_{j+2}'(t)`
there; the index is corrected to `j + 1` (E10). If `σ_j'(t)` points along the edge `s_j s_{j+1}`,
then `σ_{j+1}'(t)` does too, and the closed cone at `j + 2` forces `σ_{j+2}'(t) = 0`
(`bdy_det2_deriv_two_ne`). If it points along `s_j (s_j + s_{j+1})`, then `σ_{j-1}'(t)` points
along `s_{j-1} s_j`, the first case for `j - 1`. -/
theorem lemma2_4_5 {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {σ : ZMod 6 → ℝ → Fin 2 → ℝ}
    (hσ : IsBoundaryMultiCurve K σ) (j : ZMod 6) (t : ℝ) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      deriv (σ j) t = α • (σ (j + 1) t - σ j t) + β • σ (j + 1) t := by
  -- the closed cone
  obtain ⟨hc1, hc2⟩ := bdy_cone_closed hK hσ j t
  -- `σ_j'(t)` does not point along the edge `s_j s_{j+1}`
  have hne2 := bdy_det2_deriv_two_ne hK hσ j t
  obtain ⟨hpar, hm⟩ := hσ
  have hd : ∀ i, Differentiable ℝ (σ i) := fun i ↦ (hpar i).1.differentiable (by norm_num)
  have e1 : σ (j + 1) t = σ j t + σ (j + 2) t := bdy_mp_succ (hm t) j
  -- `σ_j'(t)` does not point along the edge `s_j (s_j + s_{j+1})`: otherwise the tangent line at
  -- `s_j` passes through `s_{j-1} = s_{j+5}`, and `σ_{j-1}'(t)` points along `s_{j-1} s_j`
  have hne1 : det2 (σ (j + 1) t) (deriv (σ j) t) ≠ 0 := by
    intro h
    have e5 : σ (j + 5) t = -σ (j + 2) t := by
      have := (hm t (j + 2)).2.1
      rwa [show j + 2 + 3 = j + 5 by ring] at this
    have hv : det2 (deriv (σ j) t) (deriv (σ (j + 5)) t) = 0 := by
      refine bdy_det2_deriv_eq_zero hK (hpar j) (hd _) (fun τ ↦ bdy_mem hK (hpar (j + 5)) τ) ?_
      rw [e5]
      rw [e1] at h
      unfold det2 at h ⊢
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at h ⊢
      linarith
    have hu1 : det2 (deriv (σ j) t) (σ (j + 1) t) = 0 := by
      unfold det2 at h ⊢; linarith
    have hpar' := bdy_det2_eq_zero_of_parallel ((hpar j).2.1 t) hv hu1
    have h7 : j + 5 + 2 = j + 1 := by rw [add_assoc]; congr 1
    exact bdy_det2_deriv_two_ne hK ⟨hpar, hm⟩ (j + 5) t (by rwa [h7])
  -- write `σ_j'(t)` in the basis `s_{j+1}, s_{j+2}`
  have hD : det2 (σ (j + 1) t) (σ (j + 2) t) = √3 / 2 := by
    have := (hm t (j + 1)).2.2
    rwa [show j + 1 + 1 = j + 2 by ring] at this
  have hDpos : 0 < det2 (σ (j + 1) t) (σ (j + 2) t) := by rw [hD]; positivity
  refine ⟨det2 (σ (j + 1) t) (deriv (σ j) t) / det2 (σ (j + 1) t) (σ (j + 2) t),
    det2 (deriv (σ j) t) (σ (j + 2) t) / det2 (σ (j + 1) t) (σ (j + 2) t),
    div_pos (lt_of_le_of_ne hc1 (Ne.symm hne1)) hDpos,
    div_pos (lt_of_le_of_ne hc2 (Ne.symm hne2)) hDpos, ?_⟩
  have e12 : σ (j + 1) t - σ j t = σ (j + 2) t := by rw [e1]; abel
  rw [e12]
  exact bdy_cramer _ hDpos.ne'

/-- **Lemma 2.4.6** (curvature constraint; `lem:local-curvature-constrt`, equation
`eqn:local-convexity`). Consider a convex disk `K ∈ 𝔎_ccs` with boundary parameterized by a `C¹`
regular multi-curve `σ` with Lipschitz continuous derivative. Then almost everywhere
`det(σ_j'(t), σ_j''(t)) ≥ 0` for `j ∈ ℤ/6ℤ`.

The second derivatives exist almost everywhere by the Lipschitz assumption (Rademacher's
theorem), and the inequality holds wherever `σ_j''` exists.

Departure from the paper: the book deduces the inequality from Shifrin's Proposition 3.8 (a
simple closed regular plane curve is convex iff its signed curvature can be made nonnegative),
which is stated for smooth (`C^∞`) curves, whereas `σ_j` is only `C¹` with Lipschitz derivative,
so the cited theorem's hypotheses are not met. Instead we argue directly: each tangent line
supports `K` (`K` lies to its left, `bdy_det2_deriv_sub_nonneg`), so
`f(t) = det(σ_j'(t₀), σ_j(t) - σ_j(t₀)) ≥ 0` with `f(t₀) = f'(t₀) = 0`; hence
`det(σ_j'(t₀), σ_j''(t₀)) = f''(t₀) ≥ 0` wherever `σ_j''(t₀)` exists (if `f''(t₀) < 0`, the second
derivative test makes `t₀` a local maximum of `f ≥ 0 = f(t₀)`, so `f = 0` near `t₀` and
`f''(t₀) = 0`). -/
theorem lemma2_4_6 {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) {σ : ZMod 6 → ℝ → Fin 2 → ℝ}
    (hσ : IsBoundaryMultiCurve K σ) (hlip : ∀ j, ∃ C, LipschitzWith C (deriv (σ j)))
    (j : ZMod 6) : ∀ᵐ t, 0 ≤ det2 (deriv (σ j) t) (deriv (deriv (σ j)) t) := by
  obtain ⟨hpar, -⟩ := hσ
  -- the second derivative exists almost everywhere, by the Lipschitz assumption (Rademacher)
  obtain ⟨C, hC⟩ := hlip j
  filter_upwards [hC.ae_differentiableAt (μ := volume)] with t₀ hdd
  have hdiff : Differentiable ℝ (σ j) := (hpar j).1.differentiable (by norm_num)
  set u := deriv (σ j) t₀ with hu
  -- `f(t) = det(σ_j'(t₀), σ_j(t) - σ_j(t₀)) ≥ 0`, since the tangent line at `t₀` supports `K`
  set f : ℝ → ℝ := fun t ↦ det2 u (σ j t - σ j t₀) with hf
  have hf_nonneg : ∀ t, 0 ≤ f t :=
    fun t ↦ bdy_det2_deriv_sub_nonneg hK (hpar j) t₀ (bdy_mem hK (hpar j) t)
  have hf0 : f t₀ = 0 := by simp [f, det2]
  have hdf : deriv f = fun t ↦ det2 u (deriv (σ j) t) :=
    funext fun t ↦ (bdy_hasDerivAt_det2 u (σ j t₀) (hdiff t).hasDerivAt).deriv
  -- `f'(t₀) = 0`
  have hdf0 : deriv f t₀ = 0 := by
    rw [hdf]
    simp only [hu, det2]
    ring
  -- `f''(t₀) = det(σ_j'(t₀), σ_j''(t₀))`
  have hddf : deriv (deriv f) t₀ = det2 u (deriv (deriv (σ j)) t₀) := by
    rw [hdf]
    have := bdy_hasDerivAt_det2 u 0 hdd.hasDerivAt
    simp only [sub_zero] at this
    exact this.deriv
  by_contra hneg
  have hlt : deriv (deriv f) t₀ < 0 := by rw [hddf]; exact not_le.1 hneg
  -- by the second derivative test `t₀` would be a local maximum of `f ≥ 0 = f(t₀)`, so `f = 0`
  -- near `t₀`, and then `f''(t₀) = 0`
  have hmax : IsLocalMax f t₀ := isLocalMax_of_deriv_deriv_neg hlt hdf0
    (bdy_hasDerivAt_det2 u (σ j t₀) (hdiff t₀).hasDerivAt).continuousAt
  have hev : f =ᶠ[nhds t₀] fun _ ↦ (0 : ℝ) :=
    Filter.Eventually.mono hmax fun t ht ↦ le_antisymm (hf0 ▸ ht) (hf_nonneg t)
  have h0 := hev.deriv.deriv_eq
  simp only [deriv_const'] at h0
  linarith

/-! ### The balanced Reinhardt problem -/

/-- **Problem 2.4.8** (balanced Reinhardt problem in circle representation;
`pbm:reinhardt-reduction-2`). Describe those `K_min ∈ 𝔎_bal` in circle representation for which
`area(K_min) = inf {area(K) | K ∈ 𝔎_bal in circle representation}`. This predicate says that `K`
is such a minimizer: it is a balanced disk in circle representation whose area is at most that of
every balanced disk in circle representation. -/
def IsBalancedCircleMinimizer (K : Set (Fin 2 → ℝ)) : Prop :=
  (∃ σ tf, IsBalancedPair K σ tf ∧ IsCircleRepresentation σ) ∧
    ∀ K' σ' tf', IsBalancedPair K' σ' tf' → IsCircleRepresentation σ' → volume K ≤ volume K'

end SmoothedPolygons
