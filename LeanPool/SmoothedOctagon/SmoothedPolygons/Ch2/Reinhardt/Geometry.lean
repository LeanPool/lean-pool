/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.SmoothedPolygons.Ch2.Irreducible
public import LeanPool.SmoothedOctagon.Basic.Analysis.Convex.LatticePacking
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Hexagons and orientation in Reinhardt's plane geometry

Definitions and determinant identities for the polygon and area arguments in §2.2.
-/

@[expose] public section

namespace SmoothedPolygons

open MeasureTheory Set Matrix Real
open scoped Pointwise

/-! ### Determinants -/

lemma rein_det2_add_left (a b c : Fin 2 → ℝ) : det2 (a + b) c = det2 a c + det2 b c := by
  simp only [det2, Pi.add_apply]; ring

lemma rein_det2_add_right (a b c : Fin 2 → ℝ) : det2 a (b + c) = det2 a b + det2 a c := by
  simp only [det2, Pi.add_apply]; ring

lemma rein_det2_sub_left (a b c : Fin 2 → ℝ) : det2 (a - b) c = det2 a c - det2 b c := by
  simp only [det2, Pi.sub_apply]; ring

lemma rein_det2_sub_right (a b c : Fin 2 → ℝ) : det2 a (b - c) = det2 a b - det2 a c := by
  simp only [det2, Pi.sub_apply]; ring

lemma rein_det2_neg_left (a b : Fin 2 → ℝ) : det2 (-a) b = -det2 a b := by
  simp only [det2, Pi.neg_apply]; ring

lemma rein_det2_neg_right (a b : Fin 2 → ℝ) : det2 a (-b) = -det2 a b := by
  simp only [det2, Pi.neg_apply]; ring

lemma rein_det2_smul_left (r : ℝ) (a b : Fin 2 → ℝ) : det2 (r • a) b = r * det2 a b := by
  simp only [det2, Pi.smul_apply, smul_eq_mul]; ring

lemma rein_det2_smul_right (r : ℝ) (a b : Fin 2 → ℝ) : det2 a (r • b) = r * det2 a b := by
  simp only [det2, Pi.smul_apply, smul_eq_mul]; ring

lemma rein_det2_self (a : Fin 2 → ℝ) : det2 a a = 0 := by
  simp only [det2]; ring

lemma rein_det2_swap (a b : Fin 2 → ℝ) : det2 b a = -det2 a b := by
  simp only [det2]; ring

lemma rein_isLinearMap_det2 (p : Fin 2 → ℝ) : IsLinearMap ℝ (det2 p) :=
  ⟨rein_det2_add_right p, fun r x ↦ by rw [rein_det2_smul_right, smul_eq_mul]⟩

lemma rein_continuous_det2 : Continuous fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ det2 q.1 q.2 := by
  simp only [det2]; fun_prop

/-- Cramer's rule in the plane: `det(p, q) x = det(x, q) p + det(p, x) q`. -/
lemma rein_cramer (p q x : Fin 2 → ℝ) : det2 p q • x = det2 x q • p + det2 p x • q := by
  ext i; fin_cases i <;> simp [det2] <;> ring

/-! ### Centrally symmetric hexagons given by three vertices -/

lemma rein_zmod6_cases (k : ZMod 6) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  revert k; decide

/-- The centrally symmetric hexagon with vertices `a, b, c, -a, -b, -c`. -/
def reinHex3 (a b c : Fin 2 → ℝ) : ZMod 6 → Fin 2 → ℝ :=
  fun k ↦ (![a, b, c, -a, -b, -c] : Fin 6 → Fin 2 → ℝ) k

section hex3
variable (a b c : Fin 2 → ℝ)
@[simp] lemma rein_hex3_zero : reinHex3 a b c 0 = a := rfl
@[simp] lemma rein_hex3_one : reinHex3 a b c 1 = b := rfl
@[simp] lemma rein_hex3_two : reinHex3 a b c 2 = c := rfl
@[simp] lemma rein_hex3_three : reinHex3 a b c 3 = -a := rfl
@[simp] lemma rein_hex3_four : reinHex3 a b c 4 = -b := rfl
@[simp] lemma rein_hex3_five : reinHex3 a b c 5 = -c := rfl
end hex3

/-- The conditions on `a, b, c` that make `reinHex3 a b c` a convex hexagon. -/
structure rein_HexCond (a b c : Fin 2 → ℝ) : Prop where
  hA : 0 < det2 a b
  hB : 0 < det2 b c
  hC : 0 < det2 a c
  h0 : det2 a c < det2 a b + det2 b c
  h1 : det2 a b < det2 b c + det2 a c
  h2 : det2 b c < det2 a b + det2 a c

/-- `e` is an orientation-preserving linear automorphism multiplying areas by `d`. -/
structure rein_PosLin (e : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) (d : ℝ) : Prop where
  pos : 0 < d
  det : ∀ x y, det2 (e x) (e y) = d * det2 x y

lemma rein_PosLin.symm {e : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)} {d : ℝ} (he : rein_PosLin e d) :
    rein_PosLin e.symm d⁻¹ := by
  refine ⟨inv_pos.2 he.pos, fun x y ↦ ?_⟩
  have := he.det (e.symm x) (e.symm y)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at this
  rw [this, ← mul_assoc, inv_mul_cancel₀ he.pos.ne', one_mul]


/-- **Definition 2.2.3** (support line; `def:support`). For a convex disk `K`, a support line is a
line containing at least one point of `K` that does not separate any two points of `K`. The line
is `{x | a · x = c}` with `a ≠ 0`; it separates `x` and `y` when they lie strictly on opposite
sides, `(a · x - c)(a · y - c) < 0`. -/
def IsSupportLine (K ℓ : Set (Fin 2 → ℝ)) : Prop :=
  (∃ a : Fin 2 → ℝ, a ≠ 0 ∧ ∃ c : ℝ, ℓ = {x | a ⬝ᵥ x = c} ∧
    ∀ x ∈ K, ∀ y ∈ K, 0 ≤ (a ⬝ᵥ x - c) * (a ⬝ᵥ y - c)) ∧ (ℓ ∩ K).Nonempty

/-! ### Support lines -/

/-- A support line in normal form: `ℓ = {a · x = c}`, `a ≠ 0`, with `K` on the side `a · x ≤ c`. -/
lemma rein_supportLine_normal {K ℓ : Set (Fin 2 → ℝ)} (h : IsSupportLine K ℓ) :
    ∃ a : Fin 2 → ℝ, a ≠ 0 ∧ ∃ c, ℓ = {x | a ⬝ᵥ x = c} ∧ ∀ x ∈ K, a ⬝ᵥ x ≤ c := by
  obtain ⟨⟨a, ha, c, rfl, hsep⟩, -⟩ := h
  by_cases hpos : ∃ x ∈ K, c < a ⬝ᵥ x
  · obtain ⟨x, hx, hxc⟩ := hpos
    refine ⟨-a, neg_ne_zero.2 ha, -c, ?_, fun y hy ↦ ?_⟩
    · ext z
      simp only [vec2_dotProduct, Fin.isValue, mem_ofPred_eq, neg_dotProduct, neg_add_rev]
      constructor <;> intro h <;> linarith
    · have := hsep x hx y hy
      rw [neg_dotProduct]
      nlinarith
  · push Not at hpos
    exact ⟨a, ha, c, rfl, hpos⟩

lemma rein_isSupportLine_of {K : Set (Fin 2 → ℝ)} {a : Fin 2 → ℝ} (ha : a ≠ 0) {c : ℝ}
    (hK : ∀ x ∈ K, a ⬝ᵥ x ≤ c) {u : Fin 2 → ℝ} (hu : u ∈ K) (huc : a ⬝ᵥ u = c) :
    IsSupportLine K {x | a ⬝ᵥ x = c} := by
  refine ⟨⟨a, ha, c, rfl, fun x hx y hy ↦ ?_⟩, ⟨u, huc, hu⟩⟩
  have := hK x hx
  have := hK y hy
  nlinarith

/-- If a support line contains a point of the open segment between two points of `K`, it contains
these two points. -/
lemma rein_supportLine_openSegment {K ℓ : Set (Fin 2 → ℝ)} (h : IsSupportLine K ℓ)
    {x y z : Fin 2 → ℝ} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ ℓ) (hzs : z ∈ openSegment ℝ x y) :
    x ∈ ℓ ∧ y ∈ ℓ := by
  obtain ⟨a, -, c, rfl, hK⟩ := rein_supportLine_normal h
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hzs
  have h1 := hK x hx
  have h2 := hK y hy
  simp only [mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hz ⊢
  have e1 : s * (c - a ⬝ᵥ x) + t * (c - a ⬝ᵥ y) = 0 := by linear_combination c * hst - hz
  have p1 := mul_nonneg hs.le (sub_nonneg.2 h1)
  have p2 := mul_nonneg ht.le (sub_nonneg.2 h2)
  have q1 : s * (c - a ⬝ᵥ x) = 0 := by linarith
  have q2 : t * (c - a ⬝ᵥ y) = 0 := by linarith
  rcases mul_eq_zero.1 q1 with h | h
  · exact absurd h hs.ne'
  rcases mul_eq_zero.1 q2 with h' | h'
  · exact absurd h' ht.ne'
  constructor <;> linarith

/-- A support line contains the line through any two of its points. -/
lemma rein_supportLine_lineMap {K ℓ : Set (Fin 2 → ℝ)} (h : IsSupportLine K ℓ)
    {p q : Fin 2 → ℝ} (hp : p ∈ ℓ) (hq : q ∈ ℓ) (t : ℝ) : p + t • (q - p) ∈ ℓ := by
  obtain ⟨⟨a, -, c, rfl, -⟩, -⟩ := h
  simp only [mem_ofPred_eq, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul] at hp hq ⊢
  rw [hp, hq]; ring

/-- A point of `K` on a support line is a boundary point. -/
lemma rein_mem_frontier_of_supportLine {K ℓ : Set (Fin 2 → ℝ)} (hK : IsClosed K)
    (h : IsSupportLine K ℓ) {x : Fin 2 → ℝ} (hx : x ∈ K) (hxℓ : x ∈ ℓ) : x ∈ frontier K := by
  obtain ⟨a, ha, c, rfl, hKa⟩ := rein_supportLine_normal h
  rw [hK.frontier_eq]
  refine ⟨hx, fun hi ↦ ?_⟩
  have hc : Continuous fun t : ℝ ↦ x + t • a := by fun_prop
  have hev : ∀ᶠ t in nhds (0 : ℝ), x + t • a ∈ K :=
    hc.continuousAt.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.1 hi)
  obtain ⟨t, htK, ht⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ nhdsWithin 0 (Ioi 0))).exists
  have h1 := hKa _ htK
  simp only [mem_ofPred_eq] at hxℓ
  rw [dotProduct_add, dotProduct_smul, hxℓ, smul_eq_mul] at h1
  have h2 : 0 < a ⬝ᵥ a := by
    simp only [dotProduct, Fin.sum_univ_two]
    by_contra hneg
    apply ha
    ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  have : (0 : ℝ) < t := ht
  nlinarith

/-- `det(p, x)` as a dot product. -/
lemma rein_det2_eq_dotProduct (p x : Fin 2 → ℝ) : det2 p x = ![-p 1, p 0] ⬝ᵥ x := by
  simp [det2, dotProduct, Fin.sum_univ_two]; ring

/-- A line `{x | det(p, x) = c}`. -/
lemma rein_det2_line_eq (p : Fin 2 → ℝ) (c : ℝ) :
    {x : Fin 2 → ℝ | det2 p x = c} = {x | ![-p 1, p 0] ⬝ᵥ x = c} := by
  ext x; simp [rein_det2_eq_dotProduct]

lemma rein_ne_zero_of_det2 {p : Fin 2 → ℝ} (hp : p ≠ 0) : (![-p 1, p 0] : Fin 2 → ℝ) ≠ 0 := by
  intro h
  apply hp
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  ext i; fin_cases i <;> simp [h0, h1]

/-- A centrally symmetric convex disk contains the origin in its interior. -/
lemma rein_zero_mem_interior {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) :
    (0 : Fin 2 → ℝ) ∈ interior K := by
  obtain ⟨hconv, -, ⟨x, hx⟩, hsymm⟩ := hK
  have hneg : -interior K ⊆ interior K := by
    refine interior_maximal (fun y hy ↦ ?_) (isOpen_interior.neg)
    simpa using hsymm _ (interior_subset (Set.mem_neg.1 hy))
  have hx' : -x ∈ interior K := hneg (by simpa using hx)
  have := hconv.interior hx hx' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simpa [smul_neg] using this

/-- The open segment `(p, q)` in the coordinates `x = α p + β q`. -/
lemma rein_mem_openSegment_iff {p q x : Fin 2 → ℝ} (hpq : 0 < det2 p q) :
    x ∈ openSegment ℝ p q ↔
      det2 x q + det2 p x = det2 p q ∧ 0 < det2 x q ∧ 0 < det2 p x := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    have e1 : det2 (s • p + t • q) q = s * det2 p q := by
      simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e2 : det2 p (s • p + t • q) = t * det2 p q := by
      simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e1, e2]
    refine ⟨by rw [← add_mul, hst, one_mul], mul_pos hs hpq, mul_pos ht hpq⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨det2 x q / det2 p q, det2 p x / det2 p q, div_pos h2 hpq, div_pos h3 hpq,
      by rw [← add_div, h1, div_self hpq.ne'], ?_⟩
    have hcr := rein_cramer p q x
    ext i
    have hi := congrFun hcr i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi ⊢
    field_simp
    linarith

/-- If a support line of a centrally symmetric convex disk passes through `p` and `q`, with
`det(p, q) > 0`, then `K` lies in the half-plane `{α + β ≤ 1}` of the coordinates
`x = α p + β q`. -/
lemma rein_supportLine_side {K ℓ : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) (hℓ : IsSupportLine K ℓ)
    {p q : Fin 2 → ℝ} (hp : p ∈ ℓ) (hq : q ∈ ℓ) (hpq : 0 < det2 p q) :
    ∀ x ∈ K, det2 x q + det2 p x ≤ det2 p q := by
  obtain ⟨a, ha, c, rfl, hKa⟩ := rein_supportLine_normal hℓ
  simp only [mem_ofPred_eq] at hp hq
  have hc : 0 < c := by
    have h0 := rein_zero_mem_interior hK
    have := hKa 0 (interior_subset h0)
    rcases this.lt_or_eq with h | h
    · simpa using h
    · exfalso
      have hsl : IsSupportLine K {x | a ⬝ᵥ x = c} := hℓ
      exact (rein_mem_frontier_of_supportLine hK.2.1.isClosed hsl (interior_subset h0)
        (by simpa using h)).2 h0
  intro x hx
  have hcr := rein_cramer p q x
  have key : det2 p q * (a ⬝ᵥ x) = (det2 x q + det2 p x) * c := by
    have := congrArg (fun y ↦ a ⬝ᵥ y) hcr
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hp, hq] at this
    linarith
  have := hKa x hx
  nlinarith


/-! ### Changes of coordinates -/

/-- The linear map with `p ↦ p'`, `q ↦ q'` (when `det(p, q) ≠ 0`), by Cramer's rule. -/
noncomputable def reinFrameLin (p q p' q' : Fin 2 → ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := (det2 x q / det2 p q) • p' + (det2 p x / det2 p q) • q'
  map_add' x y := by ext i; simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  map_smul' r x := by
    ext i; simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma rein_frameLin_apply (p q p' q' x : Fin 2 → ℝ) :
    reinFrameLin p q p' q' x = (det2 x q / det2 p q) • p' + (det2 p x / det2 p q) • q' := rfl

lemma rein_frameLin_left {p q : Fin 2 → ℝ} (h : det2 p q ≠ 0) (p' q' : Fin 2 → ℝ) :
    reinFrameLin p q p' q' p = p' := by
  rw [rein_frameLin_apply, div_self h, rein_det2_self, zero_div, one_smul, zero_smul, add_zero]

lemma rein_frameLin_right {p q : Fin 2 → ℝ} (h : det2 p q ≠ 0) (p' q' : Fin 2 → ℝ) :
    reinFrameLin p q p' q' q = q' := by
  rw [rein_frameLin_apply, div_self h, rein_det2_self, zero_div, one_smul, zero_smul, zero_add]

lemma rein_frameLin_comp {p q p' q' : Fin 2 → ℝ} (h : det2 p q ≠ 0) (h' : det2 p' q' ≠ 0) :
    (reinFrameLin p' q' p q).comp (reinFrameLin p q p' q') = LinearMap.id := by
  apply LinearMap.ext
  intro x
  ext i
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [rein_frameLin_apply (p := p'), rein_frameLin_apply]
  have e1 : det2 ((det2 x q / det2 p q) • p' + (det2 p x / det2 p q) • q') q' =
      det2 x q / det2 p q * det2 p' q' := by
    simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e2 : det2 p' ((det2 x q / det2 p q) • p' + (det2 p x / det2 p q) • q') =
      det2 p x / det2 p q * det2 p' q' := by
    simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e1, e2]
  have hcr := congrFun (rein_cramer p q x) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcr ⊢
  field_simp
  linear_combination (-1 : ℝ) * hcr

/-- The linear automorphism of the plane with `p ↦ p'` and `q ↦ q'`. -/
noncomputable def reinFrame (p q p' q' : Fin 2 → ℝ) (h : det2 p q ≠ 0) (h' : det2 p' q' ≠ 0) :
    (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofLinearMap (reinFrameLin p q p' q') (reinFrameLin p' q' p q)
      (rein_frameLin_comp h' h) (rein_frameLin_comp h h'))

lemma rein_frame_apply {p q p' q' : Fin 2 → ℝ} (h : det2 p q ≠ 0) (h' : det2 p' q' ≠ 0)
    (x : Fin 2 → ℝ) : reinFrame p q p' q' h h' x = reinFrameLin p q p' q' x := rfl

/-- The dual basis `u, v` of two independent functionals `a, b`: `x = ⟨a, x⟩ u + ⟨b, x⟩ v`. -/
lemma tile_dual {a b : Fin 2 → ℝ} (hab : a 0 * b 1 - a 1 * b 0 ≠ 0) :
    ∃ u v : Fin 2 → ℝ, det2 u v = (a 0 * b 1 - a 1 * b 0)⁻¹ ∧
      (∀ x, det2 x v = (a 0 * b 1 - a 1 * b 0)⁻¹ * (a ⬝ᵥ x)) ∧
      (∀ x, det2 u x = (a 0 * b 1 - a 1 * b 0)⁻¹ * (b ⬝ᵥ x)) ∧
      (∀ x, x = (a ⬝ᵥ x) • u + (b ⬝ᵥ x) • v) ∧
      a ⬝ᵥ u = 1 ∧ b ⬝ᵥ u = 0 ∧ a ⬝ᵥ v = 0 ∧ b ⬝ᵥ v = 1 := by
  have hk : (a 0 * b 1 - a 1 * b 0) * (a 0 * b 1 - a 1 * b 0)⁻¹ = 1 := mul_inv_cancel₀ hab
  refine ⟨(a 0 * b 1 - a 1 * b 0)⁻¹ • ![b 1, -b 0], (a 0 * b 1 - a 1 * b 0)⁻¹ • ![-a 1, a 0],
    ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, ?_, ?_, ?_, ?_⟩
  · simp only [det2, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one]
    linear_combination (a 0 * b 1 - a 1 * b 0)⁻¹ * hk
  · simp only [det2, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one,
      PlaneLattice.dotProduct_two]
    ring
  · simp only [det2, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one,
      PlaneLattice.dotProduct_two]
    ring
  · ext i
    fin_cases i <;>
      simp only [PlaneLattice.dotProduct_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        cons_val_zero, cons_val_one, Fin.zero_eta, Fin.mk_one]
    · linear_combination (-x 0) * hk
    · linear_combination (-x 1) * hk
  all_goals
    simp only [PlaneLattice.dotProduct_two, Pi.smul_apply, smul_eq_mul, cons_val_zero,
      cons_val_one]
  · linear_combination hk
  · ring
  · ring
  · linear_combination hk

section

variable {e : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)}

lemma rein_image_symm_image (S : Set (Fin 2 → ℝ)) : e.symm '' (e '' S) = S := by
  rw [image_image]; simp

lemma rein_isCCSDisk_image {K : Set (Fin 2 → ℝ)} (hK : IsCCSDisk K) : IsCCSDisk (e '' K) := by
  obtain ⟨h1, h2, h3, h4⟩ := hK
  refine ⟨h1.linear_image (e : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)), h2.image e.continuous, ?_, ?_⟩
  · rw [show interior (e '' K) = e '' interior K from (e.toHomeomorph.image_interior K).symm]
    exact h3.image _
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, h4 x hx, by simp⟩

lemma rein_frontier_image (K : Set (Fin 2 → ℝ)) : frontier (e '' K) = e '' frontier K :=
  (e.toHomeomorph.image_frontier K).symm

lemma rein_interior_image (K : Set (Fin 2 → ℝ)) : interior (e '' K) = e '' interior K :=
  (e.toHomeomorph.image_interior K).symm

end


/-! ### Scaling -/

/-- The homothety `x ↦ c x`. -/
noncomputable def reinSc (c : ℝ) (hc : c ≠ 0) : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  (LinearEquiv.smulOfNeZero ℝ (Fin 2 → ℝ) c hc).toContinuousLinearEquiv

lemma rein_sc_apply (c : ℝ) (hc : c ≠ 0) (x : Fin 2 → ℝ) : reinSc c hc x = c • x := rfl

lemma rein_posLin_sc {c : ℝ} (hc : 0 < c) : rein_PosLin (reinSc c hc.ne') (c ^ 2) :=
  ⟨by positivity, fun x y ↦ by
    simp only [rein_sc_apply, det2, Pi.smul_apply, smul_eq_mul]; ring⟩

lemma rein_mem_sc_image {c : ℝ} (hc : c ≠ 0) {S : Set (Fin 2 → ℝ)} {z : Fin 2 → ℝ}
    (h : c⁻¹ • z ∈ S) : z ∈ reinSc c hc '' S :=
  ⟨c⁻¹ • z, h, by rw [rein_sc_apply, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩


/-! ### Determinants for a moving edge -/

section

variable {a b c : Fin 2 → ℝ} {D A1 A2 : ℝ}

/-- The affine coordinates `ξ, η` with respect to the apex `O` of the triangle cut off by the edge
`[a, b]` (the intersection of the lines of the edges `[-c, a]` and `[b, c]`) and the vertices
`a, b`: `z = O + ξ(z) (a - O) + η(z) (b - O)`. -/
lemma rein_rmk_rep (z : Fin 2 → ℝ) (hD : D ≠ 0) (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0)
    (eD : D = det2 b c + det2 a c - det2 a b) (eA1 : A1 = det2 a b - det2 b c + det2 a c)
    (eA2 : A2 = det2 a b + det2 b c - det2 a c) :
    z = (a + (A2 / D) • (a + c)) + (det2 (c - b) (z - b) / A2) • (a - (a + (A2 / D) • (a + c))) +
      (det2 (a + c) (z - a) / A1) • (b - (a + (A2 / D) • (a + c))) := by
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  simp only [det2, Pi.add_apply, Pi.sub_apply] at eD eA1 eA2 ⊢
  subst eD eA1 eA2
  fin_cases i <;> simp <;> ring

variable (x y : ℝ)

lemma rein_rmk_e1 (hD : D ≠ 0) (eD : D = det2 b c + det2 a c - det2 a b)
    (eA1 : A1 = det2 a b - det2 b c + det2 a c) (eA2 : A2 = det2 a b + det2 b c - det2 a c) :
    det2 (a + ((1 - x) * A2 / D) • (a + c)) (b + ((1 - y) * A1 / D) • (b - c)) * D =
      x * det2 a c * A2 + y * det2 b c * A1 - x * y * A1 * A2 := by
  simp only [det2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at eD eA1 eA2 ⊢
  field_simp
  subst eD eA1 eA2
  ring

lemma rein_rmk_eE0 (z : Fin 2 → ℝ) (hD : D ≠ 0) (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0)
    (eD : D = det2 b c + det2 a c - det2 a b)
    (eA1 : A1 = det2 a b - det2 b c + det2 a c) (eA2 : A2 = det2 a b + det2 b c - det2 a c) :
    det2 ((b + ((1 - y) * A1 / D) • (b - c)) - (a + ((1 - x) * A2 / D) • (a + c)))
      (z - (a + ((1 - x) * A2 / D) • (a + c))) * D =
      A1 * A2 * (y * (det2 (c - b) (z - b) / A2) + x * (det2 (a + c) (z - a) / A1) - x * y) := by
  simp only [det2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at eD eA1 eA2 ⊢
  field_simp
  subst eD eA1 eA2
  ring

lemma rein_rmk_eE1 (z : Fin 2 → ℝ) (hD : D ≠ 0) (eD : D = det2 b c + det2 a c - det2 a b)
    (eA1 : A1 = det2 a b - det2 b c + det2 a c) :
    det2 (c - (b + ((1 - y) * A1 / D) • (b - c))) (z - (b + ((1 - y) * A1 / D) • (b - c))) * D =
      (2 * det2 a c - y * A1) * det2 (c - b) (z - b) := by
  simp only [det2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at eD eA1 ⊢
  field_simp
  subst eD eA1
  ring

lemma rein_rmk_eE2 (z : Fin 2 → ℝ) (hD : D ≠ 0) (eD : D = det2 b c + det2 a c - det2 a b)
    (eA2 : A2 = det2 a b + det2 b c - det2 a c) :
    det2 (-(a + ((1 - x) * A2 / D) • (a + c)) - c) (z - c) * D =
      (2 * det2 b c - x * A2) * det2 (-a - c) (z - c) := by
  simp only [det2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at eD eA2 ⊢
  field_simp
  subst eD eA2
  ring

end

end SmoothedPolygons
