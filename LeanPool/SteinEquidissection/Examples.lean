/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Modified for Lean Pool. The port updates the imports and module layout for Lean 4.36. -/

module

public import LeanPool.SteinEquidissection.Square

/-!
# Sanity checks for the definitions

Three consequences which show that the hypotheses of the main theorems are neither vacuous nor
automatic.

* `isEquidissection_unitSquare_two`: the unit square has an equidissection into two triangles,
  obtained by cutting along a diagonal. Thus `IsEquidissection` is satisfiable for the balanced
  polygon of Monsky's theorem, and the conclusion `Even n` is sharp.
* `not_balancedPolygon_triangle`: a nondegenerate triangle is not a balanced polygon. Indeed it is
  an equidissection of itself into one triangle, so this is the case `n = 1` of Stein's
  conjecture. Thus `BalancedPolygon` is a genuine restriction.
* `valuation_add_self_lt`: the theta graph (two vertices joined by three edges) is loopless and
  trivalent, and every pair of vectors `a, b ∈ K²` defines a flow on it with labels
  `a, b, -(a + b)` and vertex areas `ω(a, b)` at both vertices. For this flow the cancellation
  theorem says that `ω(a, b) + ω(a, b)` has larger valuation than `ω(a, b)`, as it must since the
  residue characteristic is `2`.
-/

@[expose] public section

namespace SteinEquidissection

open Filter Topology

/-- The two triangles obtained by cutting the unit square along the diagonal from `(0, 0)` to
`(1, 1)`. -/
def sqT : Fin 2 → Fin 3 → ℝ × ℝ :=
  ![![(0, 0), (1, 0), (1, 1)], ![(0, 0), (1, 1), (0, 1)]]

theorem det3_sqT_zero : det3 (sqT 0) = 1 := by
  simp [det3, sqT, areaForm]

theorem det3_sqT_one : det3 (sqT 1) = 1 := by
  simp [det3, sqT, areaForm]

theorem mem_triangle_sqT_zero (p : ℝ × ℝ) :
    p ∈ triangle (sqT 0) ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 := by
  rw [mem_triangle_iff (by rw [det3_sqT_zero]; exact one_pos)]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp [sideFn, side, sqT, areaForm] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩ k
    fin_cases k <;> simp [sideFn, side, sqT, areaForm] <;> linarith

theorem mem_triangle_sqT_one (p : ℝ × ℝ) :
    p ∈ triangle (sqT 1) ↔ 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 := by
  rw [mem_triangle_iff (by rw [det3_sqT_one]; exact one_pos)]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp [sideFn, side, sqT, areaForm] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩ k
    fin_cases k <;> simp [sideFn, side, sqT, areaForm] <;> linarith

theorem interior_triangle_sqT_zero {p : ℝ × ℝ} (hp : p ∈ interior (triangle (sqT 0))) :
    p.2 < p.1 := by
  have h := rayGerm_of_mem_interior hp ((-1, 1) : ℝ × ℝ)
  obtain ⟨τ, hτ, hτ0⟩ := (Filter.Eventually.and h eventually_mem_nhdsWithin).exists
  rw [mem_triangle_sqT_zero] at hτ
  have hτ0' : (0 : ℝ) < τ := hτ0
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hτ
  linarith [hτ.2.1]

theorem interior_triangle_sqT_one {p : ℝ × ℝ} (hp : p ∈ interior (triangle (sqT 1))) :
    p.1 < p.2 := by
  have h := rayGerm_of_mem_interior hp ((1, -1) : ℝ × ℝ)
  obtain ⟨τ, hτ, hτ0⟩ := (Filter.Eventually.and h eventually_mem_nhdsWithin).exists
  rw [mem_triangle_sqT_one] at hτ
  have hτ0' : (0 : ℝ) < τ := hτ0
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hτ
  linarith [hτ.2.1]

/-- The unit square has an equidissection into two triangles. -/
theorem isEquidissection_unitSquare_two :
    IsEquidissection (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) sqT := by
  have harea : ∀ i, triangleArea (sqT i) = 1 / 2 := by
    intro i
    rw [triangleArea_eq]
    fin_cases i
    · change |det3 (sqT 0)| / 2 = 1 / 2
      rw [det3_sqT_zero, abs_one]
    · change |det3 (sqT 1)| / 2 = 1 / 2
      rw [det3_sqT_one, abs_one]
  refine ⟨fun i => by rw [harea]; norm_num, fun i j => by rw [harea, harea], ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro p hpi hpj
    have h2 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have h2' : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases h2 with rfl | rfl <;> rcases h2' with rfl | rfl
    · exact hij rfl
    · exact lt_asymm (interior_triangle_sqT_zero hpi) (interior_triangle_sqT_one hpj)
    · exact lt_asymm (interior_triangle_sqT_zero hpj) (interior_triangle_sqT_one hpi)
    · exact hij rfl
  · ext p
    simp only [Set.mem_iUnion, Fin.exists_fin_two, mem_triangle_sqT_zero, mem_triangle_sqT_one,
      mem_unitSquare]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨by linarith, h3, h1, by linarith⟩
      · exact ⟨h1, by linarith, by linarith, h3⟩
    · rintro ⟨h1, h2, h3, h4⟩
      rcases le_total p.2 p.1 with h | h
      · exact Or.inl ⟨h3, h, h2⟩
      · exact Or.inr ⟨h1, h, h4⟩

/-- A nondegenerate triangle is not a balanced polygon: it has an equidissection into one
triangle. -/
theorem not_balancedPolygon_triangle (t : Fin 3 → ℝ × ℝ) (ht : 0 < triangleArea t) :
    ¬ BalancedPolygon (triangle t) := by
  intro hP
  have h : Even 1 := stein_equidissection_proved hP (fun _ : Fin 1 => t)
    ⟨fun _ => ht, fun _ _ => rfl, fun i j hij => absurd (Subsingleton.elim i j) hij,
      Set.iUnion_const _⟩
  exact Nat.not_even_one h

/-! ### The theta graph -/

/-- The source map of the theta graph: every edge starts at the vertex `0`. -/
def thetaSrc : Fin 3 → Fin 2 := fun _ => 0

/-- The target map of the theta graph: every edge ends at the vertex `1`. -/
def thetaDst : Fin 3 → Fin 2 := fun _ => 1

/-- The labelling of the theta graph by three vectors, with opposite values on opposite darts. -/
def thetaFlow {A : Type*} [AddCommGroup A] (w : Fin 3 → A) (d : Fin 3 × Bool) : A :=
  if d.2 then -w d.1 else w d.1

theorem mem_dartsAt_theta_zero (d : Fin 3 × Bool) :
    d ∈ dartsAt thetaSrc thetaDst 0 ↔ d.2 = false := by
  rw [mem_dartsAt]
  obtain ⟨e, b⟩ := d
  cases b <;> simp [dartSrc, thetaSrc, thetaDst]

theorem mem_dartsAt_theta_one (d : Fin 3 × Bool) :
    d ∈ dartsAt thetaSrc thetaDst 1 ↔ d.2 = true := by
  rw [mem_dartsAt]
  obtain ⟨e, b⟩ := d
  cases b <;> simp [dartSrc, thetaSrc, thetaDst]

theorem isTrivalent_theta : IsTrivalent thetaSrc thetaDst := by
  refine ⟨fun e => by simp [thetaSrc, thetaDst], fun v => ?_⟩
  have hv : v = 0 ∨ v = 1 := by fin_cases v <;> simp
  rcases hv with rfl | rfl
  · have h : dartsAt thetaSrc thetaDst 0 =
        (Finset.univ : Finset (Fin 3)).image fun e => (e, false) := by
      ext ⟨e, b⟩
      rw [mem_dartsAt_theta_zero]
      simp
    rw [h, Finset.card_image_of_injective _ fun e e' hee' => by simpa using hee']
    simp
  · have h : dartsAt thetaSrc thetaDst 1 =
        (Finset.univ : Finset (Fin 3)).image fun e => (e, true) := by
      ext ⟨e, b⟩
      rw [mem_dartsAt_theta_one]
      simp
    rw [h, Finset.card_image_of_injective _ fun e e' hee' => by simpa using hee']
    simp

theorem isFlow_theta {A : Type*} [AddCommGroup A] (w : Fin 3 → A) (hw : w 0 + w 1 + w 2 = 0) :
    IsFlow thetaSrc thetaDst (thetaFlow w) := by
  refine ⟨fun e b => by cases b <;> simp [thetaFlow], fun v => ?_⟩
  rw [sum_dartsAt]
  have hv : v = 0 ∨ v = 1 := by fin_cases v <;> simp
  rcases hv with rfl | rfl
  · simpa [thetaSrc, thetaDst, thetaFlow, Fin.sum_univ_three] using hw
  · simp [thetaSrc, thetaDst, thetaFlow, Fin.sum_univ_three, hw]

open scoped Classical in
/-- The cancellation theorem for the theta graph: if `ω(a, b) ≠ 0`, then `ω(a, b) + ω(a, b)` has
strictly larger additive valuation than `ω(a, b)`. -/
theorem valuation_add_self_lt {K : Type*} [Field K] (O : ValuationSubring K)
    [IsDiscreteValuationRing O] [CharP (IsLocalRing.ResidueField O) 2] (a b : K × K)
    (hab : areaForm a b ≠ 0) :
    O.valuation (areaForm a b + areaForm a b) < O.valuation (areaForm a b) := by
  have hflow : IsFlow thetaSrc thetaDst (thetaFlow ![a, b, -(a + b)]) :=
    isFlow_theta _ (by simp)
  have hA : IsVertexArea thetaSrc thetaDst (thetaFlow ![a, b, -(a + b)])
      (fun _ => areaForm a b) := by
    intro v
    have hv : v = 0 ∨ v = 1 := by fin_cases v <;> simp
    rcases hv with rfl | rfl
    · refine ⟨(0, false), (mem_dartsAt_theta_zero _).2 rfl, (1, false),
        (mem_dartsAt_theta_zero _).2 rfl, by simp, ?_⟩
      simp [thetaFlow]
    · refine ⟨(0, true), (mem_dartsAt_theta_one _).2 rfl, (1, true),
        (mem_dartsAt_theta_one _).2 rfl, by simp, ?_⟩
      simp [thetaFlow, areaForm_neg_left, areaForm_neg_right]
  have key := flow_cancellation_dvr_proved O isTrivalent_theta hflow hA 0 hab fun _ => le_rfl
  have hsum : (∑ _v : Fin 2 with O.valuation (areaForm a b) = O.valuation (areaForm a b),
      areaForm a b) = areaForm a b + areaForm a b := by
    rw [Finset.filter_true_of_mem fun _ _ => rfl, Fin.sum_univ_two]
  rw [← hsum]
  exact key

end SteinEquidissection
