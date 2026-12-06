/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C180ProjectedJet.C180ReviewModel.ProjectedJet
public import LeanPool.C180ProjectedJet.C180Generic.Phases
public import LeanPool.C180ProjectedJet.C180Generic.Energy
public import LeanPool.C180ProjectedJet.C180Bank.Readout

/-! Exact original §4B readout for arbitrary signed finite support:
one physical phase dictionary; actual projected Haar and gradient
terms; exact zero / quarter quadratures; positive - gain self - calibration.
No claim is made that raw single - fiber eigenvalues supply these jets. -/

@[expose] public section

noncomputable section
open Finset AddMonoidAlgebra Complex Submodule
open scoped ComplexConjugate

namespace C180.Generic
open C180.Anchor
open C180.Bank hiding Lattice physical

open Classical in
theorem arbitrary_row_cube {d : ℕ} {S R : Finset (Lattice d)} {rows : Finset (Row d)}
    (s : signedLabels S) (bank : ValidBank S R rows) (h : S) (a : Lattice d)
    (j : (h.val, a) ∈ rows) (z : S → ℂ) (c : R → ℂ) :
    let g := bank.actual _ j
    let A := c ⟨a, g.2.1⟩
    let B := c ⟨a + h.val, g.2.2.1⟩
    cubeAvg (mask S R z c (selectedPlane h.val a)) - cubeAvg (mask S R z c (ray h.val)) -
      cubeAvg (mask S R z c (ray a)) - cubeAvg (mask S R z c (ray (a + h.val))) =
      ((12 * (z h * A * conj B).re : ℝ) : ℂ) := by
  intro g A B
  have h0 : h.val ≠ 0 := fun e => s.1 (e ▸ h.property)
  obtain ⟨p, m, _, hp, rep, inj⟩ := primitive_row_coordinates h0 g.2.2.2.1
  let n := m ⟨h.val, physical_on_ray h.val⟩
  let P := rayCoordinates h.val m z
  let L := planeLattice p a
  obtain ⟨p0, ph, pnh⟩ := rayCoordinates_target s h p m z rep
  have re : P.coeff (-n, 0) = conj (P.coeff (n, 0)) := pnh.trans (congrArg (fun x : ℂ => conj x)
    ph.symm)
  have hl : C180.Bank.physical L P = torusMultiplier (payloadLine h.val z) :=
    rayCoordinates_physical h.val p a m z rep
  have la : L (0, 1) = a := by simp [L, planeLattice]
  have lb : L (n, 1) = a + h.val := by
    change n • p + (1 : ℤ) • a = a + h.val
    rw [one_zsmul, show n • p = h.val from hp.symm, add_comm]
  have au : C180.Bank.physical L (tone (0, 1) A) = torusMultiplier (referenceTone ⟨a, g.2.1⟩ c)
    := by
    rw [physical_tone_map, la]
    rfl
  have bu : C180.Bank.physical L (tone (n, 1) B) = torusMultiplier (referenceTone ⟨a + h.val,
    g.2.2.1⟩ c) := by
    rw [physical_tone_map, lb]
    rfl
  rw [mask_selected_plane s bank h a j, mask_payload_line bank h,
    mask_reference_line s bank (⟨a, g.2.1⟩ : R), mask_reference_line s bank (⟨a + h.val,
      g.2.2.1⟩ : R)]
  unfold cubeAvg
  simp only [map_add]
  rw [←hl, ←au, ←bu, ←map_add, ←map_add]
  change ambientCube p a (P + tone (0, 1) A + tone (n, 1) B) - ambientCube p a P -
    ambientCube p a (tone (0, 1) A) - ambientCube p a (tone (n, 1) B) = _
  rw [actual_mixed_integral _ _ inj _ _ _ _ (rayCoordinates_degree _ _ _) p0 re, ph]

open Classical in
theorem arbitrary_projected_j3_residual {d : ℕ} {S R : Finset (Lattice d)}
    {rows : Finset (Row d)} (K : Fin d → Fin d → ℝ)
    (s : signedLabels S) (bank : ValidBank S R rows) (h : S) (a : Lattice d)
    (j : (h.val, a) ∈ rows) (z : S → ℂ) (c : R → ℂ) :
    let g := bank.actual _ j
    let A := c ⟨a, g.2.1⟩
    let B := c ⟨a + h.val, g.2.2.1⟩
    centeredJ3 K (mask S R z c (selectedPlane h.val a)) -
      centeredJ3 K (mask S R z c (ray h.val)) -
      centeredJ3 K (mask S R z c (ray a)) -
      centeredJ3 K (mask S R z c (ray (a + h.val))) =
      ((-2 * (z h * A * conj B).re : ℝ) : ℂ) := by
  intro g A B
  have e := arbitrary_row_cube s bank h a j z c
  dsimp only at e
  have eg : crossGradient K (mask S R z c (selectedPlane h.val a)) (mask S R z c (selectedPlane
    h.val a)) =
      crossGradient K (mask S R z c (ray h.val)) (mask S R z c (ray h.val)) +
      crossGradient K (mask S R z c (ray a)) (mask S R z c (ray a)) +
      crossGradient K (mask S R z c (ray (a + h.val))) (mask S R z c (ray (a + h.val))) := by
    rw [mask_selected_plane s bank h a j, mask_payload_line bank h,
      mask_reference_line s bank (⟨a, g.2.1⟩ : R), mask_reference_line s bank (⟨a + h.val,
        g.2.2.1⟩ : R)]
    exact row_gradient_additive K s bank h a j z c
  unfold centeredJ3
  rw [eg]
  push_cast at e ⊢
  linear_combination -e / 6

open Classical in
theorem arbitrary_reference_line_power {d : ℕ} {S R : Finset (Lattice d)} {rows : Finset (Row d)}
    (s : signedLabels S) (bank : ValidBank S R rows) (z : S → ℂ)
    (g : R → ℝ) (p : Lattice d → Bool) (r : R) :
    powerAvg (mask S R z (referenceCoeff p g) (ray r.val)) = ((2 * (g r) ^ 2 : ℝ) : ℂ) := by
  rw [mask_reference_line s bank r]
  unfold powerAvg referenceTone torusMultiplier
  rw [line_power _ _ (bank.refsNonzero r.val r.property)]
  rw [Complex.ofReal_inj]
  unfold referenceCoeff
  rw [Complex.normSq_mul]
  cases eq : p r.val <;> simp [pow_two]

open Classical in
theorem finite_mask_real {d : ℕ} {S R : Finset (Lattice d)} (z : S → ℂ) (c : R → ℂ)
    (E : Submodule ℝ (Space d)) (x : Torus (Fin d)) :
    (torusMultiplier (mask S R z c E) x).im = 0 := by
  classical
  simp only [mask, map_add, map_sum, ContinuousMap.add_apply, ContinuousMap.sum_apply,
    Complex.add_im]
  change Complex.imLm (∑ _ ∈ _, _) + Complex.imLm (∑ _ ∈ _, _) = 0
  rw [map_sum, map_sum]
  have all (r : Lattice d) (u : ℂ) : (torusMultiplier (tone r u) x).im = 0 := actual_tone_real r
    u x
  simp [all]

open Classical in
theorem signed_tone_has_zero_average {d : ℕ} {k : Lattice d} (k0 : k ≠ 0) (c : ℂ) :
    average (torusMultiplier (tone k c)) = 0 := by
  unfold torusMultiplier
  rw [physical_mean _ (fun _ _ e => e)]
  change (tone k c).coeff 0 = 0
  simp [tone, coeff_single, k0]

open Classical in
theorem masked_multiplier_has_exact_mean {d : ℕ} {S R : Finset (Lattice d)}
    {rows : Finset (Row d)} (s : signedLabels S) (bank : ValidBank S R rows)
    (z : S → ℂ) (c : R → ℂ) (E : Submodule ℝ (Space d)) (μ : ℝ) :
    average (torusMultiplier (single 0 (μ : ℂ) + mask S R z c E)) = (μ : ℂ) := by
  classical
  simp only [mask, map_add, map_sum]
  have a (h : S) : average (torusMultiplier (tone h.val (z h))) = 0 :=
    signed_tone_has_zero_average (fun e => s.1 (e ▸ h.property)) _
  have b (r : R) : average (torusMultiplier (tone r.val (c r))) = 0 :=
    signed_tone_has_zero_average (bank.refsNonzero r.val r.property) _
  have base : average (torusMultiplier (single 0 (μ : ℂ) : FourierPoly (Lattice d))) = (μ : ℂ)
    := by
    unfold torusMultiplier
    rw [physical_mean _ (fun _ _ e => e)]
    change (single (0 : Lattice d) (μ : ℂ)).coeff 0 = (μ : ℂ)
    simp [coeff_single]
  simp [base, a, b]

open Classical in
theorem actual_quadrature_jet_readout {d : ℕ} {S R : Finset (Lattice d)} {rows : Finset (Row d)}
    (K : Fin d → Fin d → ℝ) (s : signedLabels S) (bank : ValidBank S R rows) (h : S) (a :
      Lattice d)
    (j : (h.val, a) ∈ rows) (z : S → ℂ) (g : R → ℝ) (p : Lattice d → Bool) (q : Bool)
    (ha : p a = false) (hb : p (a + h.val) = q) :
    let c := referenceCoeff p g
    let geo := bank.actual _ j
    centeredJ3 K (mask S R z c (selectedPlane h.val a)) - centeredJ3 K (mask S R z c (ray h.val)) -
      centeredJ3 K (mask S R z c (ray a)) - centeredJ3 K (mask S R z c (ray (a + h.val))) =
      ((-2 * g ⟨a, geo.2.1⟩*g ⟨a + h.val, geo.2.2.1⟩*(if q then (z h).im else (z h).re) : ℝ) :
        ℂ) := by
  intro c geo
  rw [arbitrary_projected_j3_residual K s bank h a j z c, Complex.ofReal_inj]
  dsimp [c, referenceCoeff]
  rw [ha, hb]
  cases q <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

open Classical in
theorem each_observed_span_proper {d : ℕ} (hd : 3 ≤ d) (h a : Lattice d)
    {E : Submodule ℝ (Space d)} (he : E ∈ rowSpaces h a) : E < ⊤ := by
  have p := selected_plane_proper hd h a
  simp only [rowSpaces, mem_insert, mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact p
  · exact lt_of_le_of_lt (ray_le_plane h a) p
  · exact lt_of_le_of_lt (ray_le_from_point (anchor_in_plane h a)) p
  · exact lt_of_le_of_lt (ray_le_from_point (tag_in_plane h a)) p

open Classical in
theorem actual_projected_jet_bank_inverse {d : ℕ} (hd : 3 ≤ d)
    (K : Fin d → Fin d → ℝ) (S : Finset (Lattice d)) (s : signedLabels S) :
    ∃ (R : Finset (Lattice d)) (a : S → Bool → Lattice d) (p : Lattice d → Bool),
      R.card = 2 * S.card + 2 * maxRayMultiplicity S ∧
      (∀ h, a h false ≠ a h true) ∧
      (∀ h q E, E ∈ rowSpaces h.val (a h q) → E < ⊤) ∧
      ∀ (z w : S → ℂ) (g g' : R → ℝ), (∀ r, 0 < g r) → (∀ r, 0 < g' r) →
        (∀ r : R, powerAvg (mask S R z (referenceCoeff p g) (ray r.val)) =
          powerAvg (mask S R w (referenceCoeff p g') (ray r.val))) →
        (∀ h q E, E ∈ rowSpaces h.val (a h q) → centeredJ3 K (mask S R z (referenceCoeff p g) E)=
          centeredJ3 K (mask S R w (referenceCoeff p g') E)) →
        z = w ∧ g = g' := by
  obtain ⟨R, rows, a, p, bank, count, separate, cert⟩ := actual_two_quadrature_phase_dictionary
    hd S s.1
  refine ⟨R, a, p, count, separate, fun h q _ he => each_observed_span_proper hd h.val (a h q)
    he, ?_⟩
  intro z w g g' g0 g0' power third
  have eg : g = g' := by
    funext r
    have eq := power r
    rw [arbitrary_reference_line_power s bank z g, arbitrary_reference_line_power s bank w g',
      Complex.ofReal_inj] at eq
    nlinarith [g0 r, g0' r]
  subst g'
  have coord (h : S) (q : Bool) :
      (if q then (z h).im else (z h).re) = (if q then (w h).im else (w h).re) := by
    obtain ⟨j, ha, hb⟩ := cert h q
    let α := a h q
    let b := α + h.val
    let jg := bank.actual _ j
    have z_eq := actual_quadrature_jet_readout K s bank h α j z g p q ha hb
    have w_eq := actual_quadrature_jet_readout K s bank h α j w g p q ha hb
    dsimp only at z_eq w_eq
    rw [third h q _ (by simp [rowSpaces, α]), third h q _ (by simp [rowSpaces]),
      third h q _ (by simp [rowSpaces, α]), third h q _ (by simp [rowSpaces, α]),
      w_eq, Complex.ofReal_inj] at z_eq
    have coeff : (-2 : ℝ) * g ⟨α, jg.2.1⟩*g ⟨b, jg.2.2.1⟩ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (g0 _).ne') (g0 _).ne'
    exact mul_left_cancel₀ coeff z_eq.symm
  refine ⟨funext (fun h => Complex.ext ?_ ?_), rfl⟩
  · exact coord h false
  · exact coord h true

end C180.Generic
