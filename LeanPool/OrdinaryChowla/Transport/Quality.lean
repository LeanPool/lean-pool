/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Linear.RationalMatrixSeparation
public import LeanPool.OrdinaryChowla.Progressions.Sampling.RationalSpanGrid
public import LeanPool.OrdinaryChowla.Transport.Matrix
public import LeanPool.OrdinaryChowla.Transport.Quotient
public import LeanPool.OrdinaryChowla.Transport.Rational

/-! # Pair bounds on realified polynomial trajectories

One integer bounds the scaled smooth coefficients and the (single)
rational denominator. Rational numerators may be arbitrarily large.
-/

@[expose] public section
noncomputable section

/-! ## Homogeneous coordinates on one realified quotient -/

section

open Module OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.Transport

section

variable {V κ : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis κ ℝ V) (w : κ → ℕ)

/-- Basis indices assigned weight one. -/
abbrev Active (w : κ → ℕ) := {i : κ // w i = 1}

/-- Read the coordinates at the active basis indices. -/
def extract : V →ₗ[ℝ] (Active w → ℝ) := LinearMap.pi (fun i => b.coord i.val)

lemma extract_apply (x : V) (i : Active w) :
    extract b w x i = b.repr x i.val := rfl

lemma extract_ker {x : V} (hx : x ∈ Submodule.span ℝ (b '' {i | 0 < w i})) :
    extract b w x = 0 ↔ x ∈ Submodule.span ℝ (b '' {i | 1 < w i}) := by
  classical
  rw [b.mem_span_image] at hx ⊢
  constructor
  · intro h i hi
    have hpos : 0 < w i := hx hi
    change 1 < w i
    by_contra! hn
    exact (Finsupp.mem_support_iff.mp hi) (congrFun h ⟨i, by omega⟩)
  · intro h
    funext i
    change b.repr x i.val = 0
    by_contra hi
    have hlt : 1 < w i.val := h (Finsupp.mem_support_iff.mpr hi)
    exact (ne_of_gt hlt) i.property

variable [Fintype κ]

/-- Combine the active basis vectors with the given coefficients. -/
def insertCoord : (Active w → ℝ) →ₗ[ℝ] V where
  toFun z := ∑ i, z i • b i.val
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, mul_smul]

lemma insertCoord_mem (z : Active w → ℝ) :
    insertCoord b w z ∈ Submodule.span ℝ (b '' {i | 0 < w i}) := by
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨i.val, show 0 < w i.val by rw [i.property]; decide, rfl⟩)

lemma extract_insertCoord (z : Active w → ℝ) : extract b w (insertCoord b w z) = z := by
  classical
  funext j
  change b.repr (∑ i, z i • b i.val) j.val = z j
  simp [map_sum, Finsupp.finsetSum_apply, Basis.repr_self,
    Finsupp.single_apply, Subtype.val_inj]

end

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s t k : ℕ} {F : NilpotentLieFiltration L s} {A : Target F} {e : Basis ι ℚ L} {H : ℕ}

/-- Rational data from which we construct a bounded chart. -/
structure Frame (A : Target F) (t k : ℕ) (e : Basis ι ℚ L) (H : ℕ) (κ : Type*) where
  /-- Rational basis used to choose quotient coordinates. -/
  basis : Basis κ ℚ L
  /-- Weight selecting the active vectors of the basis. -/
  weight : κ → ℕ
  height : ∀ i j, RationalHeightLE (e.repr (basis i) j) H
  upper : A.cut t (k + 1) k = Submodule.span ℚ (basis '' {i | 0 < weight i})
  lower : A.cut t k k = Submodule.span ℚ (basis '' {i | 1 < weight i})

lemma frame_exists [Finite ι] (A : Target F) (t k : ℕ)
    (hH : 1 ≤ H) (hF : ∀ j, Spanned e H (F.layer j))
    (hA : ∀ j, Spanned e H (A.space j)) :
    Nonempty (Frame A t k e H (Fin (finrank ℚ L))) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨b, w, hb, hu, hv⟩ := Spanned.flag ((hA k).sup (hF (index t (k + 1) k)))
    ((hA k).sup (hF (index t k k))) hH (A.down t k k)
  exact ⟨b, w, hb, hu, hv⟩

variable [Fintype κ] (B : Frame A t k e H κ)

/-- Quotient coordinates and their section obtained from the active basis vectors. -/
def Frame.chart : QuotientChart A.real t k (Active B.weight) where
  read := (extract (B.basis.baseChange ℝ) B.weight).restrictScalars ℚ
  write := (insertCoord (B.basis.baseChange ℝ) B.weight).restrictScalars ℚ
  ker x hx := by
    rw [A.real_cut, real_flag _ _ B.upper] at hx
    rw [A.real_cut, real_flag _ _ B.lower]
    exact extract_ker _ _ hx
  mem z := by
    rw [A.real_cut, real_flag _ _ B.upper]
    exact insertCoord_mem _ _ _
  split z := extract_insertCoord (B.basis.baseChange ℝ) B.weight z

lemma Frame.card [Fintype ι] : Fintype.card (Active B.weight) ≤ Fintype.card ι := by
  rw [← finrank_eq_card_basis e, finrank_eq_card_basis B.basis]
  exact Fintype.card_subtype_le _

end Chowla.Transport

end

/-! ## Coefficient and denominator growth under rectangular rational matrices -/

section

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Transport

variable {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ} {q d H : ℕ}

lemma grid_iff : x ∈ realDenominatorGrid q ↔ OnGrid q x := by
  constructor
  · rintro ⟨a, ha⟩ i
    exact ⟨a i, congrFun ha i⟩
  · intro h
    choose a ha using h
    exact ⟨a, funext ha⟩

lemma array_whole [Fintype ι] (a : ι → ℚ) (i : ι) :
    Whole ((arrayDenominator a : ℝ) * (a i : ℝ)) := by
  classical
  refine ⟨clearedArray a i, ?_⟩
  exact_mod_cast (clearedArray_cast a i)

/-- Smoothness bound after a coordinate change of bounded height. -/
def coordSmooth (d H : ℕ) (E : ℝ) := (d : ℝ) * H * E

/-- Common denominator bound after the coordinate change. -/
def coordGrid (d H q : ℕ) := H ^ (d * d) * q

section
variable [Fintype ι] (m : ι → κ → ℚ)
    (hm : ∀ i j, RationalHeightLE (m i j) H)
    (hr : ∀ j, y j = ∑ i, x i * (m i j : ℝ))
    (hd : Fintype.card ι ≤ d)

include hm hr hd in
theorem matrix_smooth {k : ℕ} {N E : ℝ} (hN : 0 ≤ N) (hE : 0 ≤ E)
    (hx : Smooth (fun _ => k) N E x) :
    Smooth (fun _ => k) N (coordSmooth d H E) y := by
  intro j
  rw [hr]
  calc
    _ ≤ (∑ i, |x i * (m i j : ℝ)|) * N ^ k :=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hN _)
    _ ≤ ∑ _ : ι, (H : ℝ) * E := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, mul_comm |x i|, mul_assoc]
      exact mul_le_mul (hm i j).abs_real_le (hx i)
        (mul_nonneg (abs_nonneg _) (pow_nonneg hN _)) (Nat.cast_nonneg _)
    _ = coordSmooth (Fintype.card ι) H E := by simp [coordSmooth, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Nat.cast_nonneg _)) hE

include hm hr hd in
theorem matrix_grid [Fintype κ] (hd' : Fintype.card κ ≤ d) (hH : 1 ≤ H)
    (hq : 0 < q) (hx : OnGrid q x) :
    ∃ r, 0 < r ∧ r ≤ coordGrid d H q ∧ OnGrid r y := by
  let a : ι × κ → ℚ := fun ij => m ij.1 ij.2
  refine ⟨arrayDenominator a * q, Nat.mul_pos (arrayDenominator_pos _) hq, ?_, ?_⟩
  · apply Nat.mul_le_mul_right
    apply (arrayDenominator_le a (H := H) (fun ij => (hm ij.1 ij.2).2)).trans
    rw [Fintype.card_prod]
    exact Nat.pow_le_pow_right hH (Nat.mul_le_mul hd hd')
  · intro j
    rw [hr, Finset.mul_sum, Nat.cast_mul]
    apply Whole.sum
    intro i _
    convert (hx i).mul (array_whole a (i, j)) using 1
    dsimp only [a]
    ring

end
end Chowla.Transport

end

/-! ## Effective homogeneous chart bounds in the original basis -/

section

open Module OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.Transport

/-- Height allowance for a basis and the rational systems giving the chart. -/
def chartHeight (d H : ℕ) := max H (rationalSolveHeight d H)

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s t k : ℕ} {F : NilpotentLieFiltration L s} {A : Target F}
    {e : Basis ι ℚ L} {H q : ℕ} {N E : ℝ}

/-- Real coordinates with respect to the scalar extension of the basis. -/
def realCoords (e : Basis ι ℚ L) (x : ℝ ⊗[ℚ] L) : ι → ℝ :=
  fun j => (e.baseChange ℝ).repr x j

namespace Frame

variable [Fintype ι] [Fintype κ] (B : Frame A t k e H κ)

lemma read_formula (x : ℝ ⊗[ℚ] L) (i : Active B.weight) :
    B.chart.read x i = ∑ j, realCoords e x j * (B.basis.repr (e j) i.val : ℝ) := by
  change (B.basis.baseChange ℝ).repr x i.val = _
  rw [← (B.basis.baseChange ℝ).sum_repr_mul_repr (e.baseChange ℝ)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul, Rat.smul_def, mul_one, mul_comm]
  rfl

omit [Fintype ι] in
lemma write_formula (z : Active B.weight → ℝ) (j : ι) :
    realCoords e (B.chart.write z) j = ∑ i, z i * (e.repr (B.basis i.val) j : ℝ) := by
  change (e.baseChange ℝ).repr (∑ i, z i • B.basis.baseChange ℝ i.val) j = _
  rw [map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.baseChange_apply,
    Basis.baseChange_repr_tmul, Rat.smul_def, mul_one]

omit [Fintype κ] in
lemma read_height [Finite κ] (hH : 1 ≤ H) (j : ι) (i : Active B.weight) :
    RationalHeightLE (B.basis.repr (e j) i.val) (chartHeight (Fintype.card ι) H) := by
  let _ := Fintype.ofFinite κ
  have h := inverse_basis_entries_height e B.basis hH B.height j i.val
  rw [← finrank_eq_card_basis B.basis, finrank_eq_card_basis e] at h
  exact h.mono (le_max_right _ _)

lemma read_smooth (hH : 1 ≤ H) (hN : 0 ≤ N) (hE : 0 ≤ E)
    {x : ℝ ⊗[ℚ] L} (hx : Smooth (fun _ => k) N E (realCoords e x)) :
    Smooth (fun _ => k) N
      (coordSmooth (Fintype.card ι) (chartHeight (Fintype.card ι) H) E) (B.chart.read x) :=
  matrix_smooth (fun j (i : Active B.weight) => B.basis.repr (e j) i.val) (B.read_height hH)
    (B.read_formula x) le_rfl hN hE hx

lemma read_grid (hH : 1 ≤ H) (hq : 0 < q)
    {x : ℝ ⊗[ℚ] L} (hx : OnGrid q (realCoords e x)) :
    ∃ r, 0 < r ∧ r ≤ coordGrid (Fintype.card ι) (chartHeight (Fintype.card ι) H) q ∧
      OnGrid r (B.chart.read x) :=
  matrix_grid (fun j (i : Active B.weight) => B.basis.repr (e j) i.val) (B.read_height hH)
    (B.read_formula x) le_rfl B.card (hH.trans (le_max_left _ _)) hq hx

lemma write_smooth (hN : 0 ≤ N) (hE : 0 ≤ E)
    {z : Active B.weight → ℝ} (hz : Smooth (fun _ => k) N E z) :
    Smooth (fun _ => k) N (coordSmooth (Fintype.card ι) H E)
      (realCoords e (B.chart.write z)) :=
  matrix_smooth (fun (i : Active B.weight) j => e.repr (B.basis i.val) j) (fun i => B.height i.val)
    (B.write_formula z) B.card hN hE hz

lemma write_grid (hH : 1 ≤ H) (hq : 0 < q) {z : Active B.weight → ℝ}
    (hz : OnGrid q z) :
    ∃ r, 0 < r ∧ r ≤ coordGrid (Fintype.card ι) H q ∧
      OnGrid r (realCoords e (B.chart.write z)) :=
  matrix_grid (fun (i : Active B.weight) j => e.repr (B.basis i.val) j) (fun i => B.height i.val)
    (B.write_formula z) B.card le_rfl hH hq hz

end Frame
end Chowla.Transport

end

open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.Transport

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s t k : ℕ} {F : NilpotentLieFiltration L s} {A : Target F}
    {e : Basis ι ℚ L} {H q D D' : ℕ} {N : ℝ}

/-- Every logarithmic coefficient obeys the smoothness bound at its degree. -/
def Slow (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (N : ℝ) (D : ℕ)
    (a : Orbit F.realification) : Prop :=
  ∀ α, Smooth (fun _ => deg α) N D (realCoords e (coefficients a.log α))

/-- All coordinates of the logarithmic coefficients are on the same denominator grid. -/
def Gridded (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (q : ℕ)
    (r : Orbit F.realification) : Prop :=
  ∀ α, OnGrid q (realCoords e (coefficients r.log α))

/-- A slow left factor paired with a right factor of bounded common denominator. -/
def Quality (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (N : ℝ) (D : ℕ) :
    Bound (Orbit F.realification) :=
  fun a r => Slow F e N D a ∧ ∃ q, 0 < q ∧ q ≤ D ∧ Gridded F e q r

variable {a r : Orbit F.realification}

lemma Slow.mono (h : Slow F e N D a) (hle : D ≤ D') : Slow F e N D' a :=
  fun α i => (h α i).trans (Nat.cast_le.mpr hle)

lemma Quality.mono (h : Quality F e N D a r) (hle : D ≤ D') :
    Quality F e N D' a r := by
  obtain ⟨hs, q, hq, hd, hg⟩ := h
  exact ⟨hs.mono hle, q, hq, hd.trans hle, hg⟩

lemma quality_one (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (N : ℝ)
    (h : 1 ≤ D) : Quality F e N D 1 1 := by
  have hx : (1 : Orbit F.realification).log = 0 := rfl
  refine ⟨?_, 1, Nat.zero_lt_one, h, ?_⟩
  · intro α i
    simp [hx, realCoords]
  · intro α i
    simp [hx, realCoords, Whole.zero]

lemma Slow.inv (h : Slow F e N D a) : Slow F e N D a⁻¹ := by
  have he : (a⁻¹).log = -a.log := rfl
  intro α i
  simpa only [he, realCoords, map_neg, Finsupp.neg_apply, abs_neg] using h α i

lemma Gridded.inv (h : Gridded F e q r) : Gridded F e q r⁻¹ := by
  have he : (r⁻¹).log = -r.log := rfl
  intro α i
  obtain ⟨z, hz⟩ := h α i
  refine ⟨-z, ?_⟩
  simp only [he, Int.cast_neg, hz, realCoords, map_neg, Finsupp.neg_apply, mul_neg]

/-- Joint allowance for smoothness and denominator growth in coordinates. -/
def coordCap (d H D : ℕ) := max (d * H * D) (coordGrid d H D)
/-- Coordinate cost of projecting through the chosen chart. -/
def projectionCap (d H D : ℕ) := coordCap d (chartHeight d H) D
/-- Coordinate allowance after projecting and lifting a single piece. -/
def pieceCap (d H D : ℕ) := coordCap d H (projectionCap d H D)

lemma smooth_le_cap (d H D : ℕ) : coordSmooth d H D ≤ (coordCap d H D : ℝ) := by
  unfold coordSmooth
  exact_mod_cast (le_max_left (d * H * D) (coordGrid d H D))

lemma grid_le_cap (d H : ℕ) (hd : q ≤ D) : coordGrid d H q ≤ coordCap d H D :=
  (Nat.mul_le_mul_left _ hd).trans (le_max_right _ _)

namespace Frame
variable [Fintype ι] [Fintype κ] (B : Frame A t k e H κ)

theorem project (hH : 1 ≤ H) (hN : 0 ≤ N) (h : Quality F e N D a r) :
    Smooth (fun _ => k) N (projectionCap (Fintype.card ι) H D) (B.chart.project a) ∧
    ∃ q, 0 < q ∧ q ≤ projectionCap (Fintype.card ι) H D ∧ OnGrid q (B.chart.project r) := by
  obtain ⟨ha, q, hq, hd, hr⟩ := h
  have hx := ha (monoIndex k)
  rw [deg_monoIndex] at hx
  have hs := B.read_smooth hH hN (Nat.cast_nonneg _) hx
  obtain ⟨m, hm, hmd, hg⟩ := B.read_grid hH hq (hr (monoIndex k))
  exact ⟨fun i => (hs i).trans (smooth_le_cap _ _ _), m, hm, hmd.trans (grid_le_cap _ _ hd), hg⟩

theorem embed (hH : 1 ≤ H) (hN : 0 ≤ N)
    {x y : Active B.weight → ℝ} (hx : Smooth (fun _ => k) N D x)
    (hq : 0 < q) (hd : q ≤ D) (hy : OnGrid q y) :
    Quality F e N (coordCap (Fintype.card ι) H D) (B.chart.embed x) (B.chart.embed y) := by
  obtain ⟨m, hm, hmd, hg⟩ := B.write_grid hH hq hy
  refine ⟨?_, m, hm, hmd.trans (grid_le_cap _ _ hd), ?_⟩
  · intro α i
    rw [B.chart.log_embed, coefficients_monomial]
    by_cases he : α = monoIndex k
    · rw [he, Finsupp.single_eq_same, deg_monoIndex]
      exact (B.write_smooth hN (Nat.cast_nonneg _) hx i).trans (smooth_le_cap _ _ _)
    · simp [Finsupp.single_eq_of_ne he, realCoords]
  · intro α i
    rw [B.chart.log_embed, coefficients_monomial]
    by_cases he : α = monoIndex k
    · rw [he, Finsupp.single_eq_same]
      exact hg i
    · simp [Finsupp.single_eq_of_ne he, realCoords, Whole.zero]

end Frame
end Chowla.Transport
