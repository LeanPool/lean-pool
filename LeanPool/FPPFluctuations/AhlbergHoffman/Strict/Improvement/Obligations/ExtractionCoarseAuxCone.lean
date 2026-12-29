/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallStripAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarksOnPathAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxFrame

/-!
# Helpers for `extraction_coarse`: the cone matrices

`Emat s θ = D_s * M_θ` with `D_s = (1/(1-s²)) [[1,-s],[-s,1]]` (the `(A,B)` coordinates of the frame
coordinates) and
`M_θ = [[1,-θ],[-θ,1]]` (the generators `e - θ e'`, `e' - θ e` of a cone around the face cone
`cone(e, e')`). The matrices
do not depend on the road geometry, only on `s = g.s` and the cone margin `θ`; the road geometry
enters through the
closeness of its frame to the face endpoints (`frame_close`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The cone matrix `D_s M_θ`. -/
noncomputable def Emat (s θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 + s * θ) / (1 - s ^ 2), -(s + θ) / (1 - s ^ 2); -(s + θ) / (1 - s ^ 2), (1 + s * θ) / (1 -
    s ^ 2)]

/-- The inverse `M_θ⁻¹ D_s⁻¹` of the cone matrix. -/
noncomputable def Einvm (s θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 + θ * s) / (1 - θ ^ 2), (s + θ) / (1 - θ ^ 2); (θ + s) / (1 - θ ^ 2), (θ * s + 1) / (1 - θ
    ^ 2)]

/-- The closed cone (in `(A,B)` coordinates) of vectors with nonnegative `E_θ`-coordinates. -/
def coneAB (s θ : ℝ) : Set (Fin 2 → ℝ) := {v | ∀ r, 0 ≤ (Einvm s θ *ᵥ v) r}

/-- The compact family of the cone matrices with margin `θ ∈ [0, 1/2]`. -/
noncomputable def Efam (s : ℝ) : Set (Matrix (Fin 2) (Fin 2) ℝ) := Emat s '' Set.Icc 0 (1 / 2)

theorem Emat_mul_Einvm {s θ : ℝ} (hs : s ^ 2 ≠ 1) (hθ : θ ^ 2 ≠ 1) : Emat s θ * Einvm s θ = 1 := by
  have h1 : 1 - s ^ 2 ≠ 0 := sub_ne_zero.mpr hs.symm
  have h2 : 1 - θ ^ 2 ≠ 0 := sub_ne_zero.mpr hθ.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Emat, Einvm, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem Emat_inv {s θ : ℝ} (hs : s ^ 2 ≠ 1) (hθ : θ ^ 2 ≠ 1) : (Emat s θ)⁻¹ = Einvm s θ :=
  Matrix.inv_eq_right_inv (Emat_mul_Einvm hs hθ)

theorem continuous_Emat (s : ℝ) : Continuous (Emat s) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Emat, Fin.zero_eta, Fin.isValue, Fin.mk_one] <;>
    fun_prop

theorem isCompact_Efam (s : ℝ) : IsCompact (Efam s) :=
  isCompact_Icc.image (continuous_Emat s)

theorem det_Emat (s θ : ℝ) : (Emat s θ).det = (1 - θ ^ 2) / (1 - s ^ 2) := by
  by_cases h1 : 1 - s ^ 2 = 0
  · simp [Matrix.det_fin_two, Emat, h1]
  · rw [Matrix.det_fin_two]
    simp [Emat]
    field_simp
    ring

theorem det_ne_zero_of_mem_Efam {s : ℝ} (hs : s ^ 2 ≠ 1) : ∀ E ∈ Efam s, E.det ≠ 0 := by
  rintro E ⟨θ, hθ, rfl⟩
  rw [det_Emat]
  have h1 : 1 - s ^ 2 ≠ 0 := sub_ne_zero.mpr hs.symm
  have h2 : 1 - θ ^ 2 ≠ 0 := by
    have := hθ.2
    have := hθ.1
    nlinarith
  exact div_ne_zero h2 h1

theorem Emat_mem_Efam {s θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) : Emat s θ ∈ Efam s :=
  ⟨θ, ⟨h0, h1⟩, rfl⟩

theorem isClosed_coneAB (s θ : ℝ) : IsClosed (coneAB s θ) := by
  have : coneAB s θ = ⋂ r : Fin 2, {v : Fin 2 → ℝ | 0 ≤ (Einvm s θ *ᵥ v) r} := by
    ext v; simp [coneAB]
  rw [this]
  refine isClosed_iInter fun r => isClosed_le continuous_const ?_
  exact (continuous_apply r).comp (Continuous.matrix_mulVec continuous_const continuous_id)

theorem coneAB_smul (s θ : ℝ) : ∀ v ∈ coneAB s θ, ∀ t : ℝ, 0 ≤ t → t • v ∈ coneAB s θ := by
  intro v hv t ht r
  rw [Matrix.mulVec_smul]
  simpa using mul_nonneg ht (hv r)

/-- The matrix `E_θ⁻¹` applied to the `(A,B)` coordinates of a plane vector, in terms of its frame
coordinates.
-/
theorem Einvm_abCoord (g : RoadGeometry f) (θ : ℝ) (z : Plane) :
    Einvm (g.s : ℝ) θ *ᵥ abCoord g z =
      ![(g.frame z 0 + θ * g.frame z 1) / (1 - θ ^ 2), (θ * g.frame z 0 + g.frame z 1) / (1 - θ ^
        2)] := by
  have h1 := WallStripAux.one_sub_sq_ne_zero g
  by_cases h2 : 1 - θ ^ 2 = 0
  · ext i
    fin_cases i <;> simp [Einvm, abCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h2]
  · ext i
    fin_cases i <;> simp [Einvm, abCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp <;> ring

theorem Einvm_apply0 (s θ : ℝ) (v : Fin 2 → ℝ) :
    (Einvm s θ *ᵥ v) 0 = ((1 + θ * s) * v 0 + (s + θ) * v 1) / (1 - θ ^ 2) := by
  simp [Einvm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem Einvm_apply1 (s θ : ℝ) (v : Fin 2 → ℝ) :
    (Einvm s θ *ᵥ v) 1 = ((θ + s) * v 0 + (θ * s + 1) * v 1) / (1 - θ ^ 2) := by
  simp [Einvm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem Emat_apply0 (s θ : ℝ) (v : Fin 2 → ℝ) :
    (Emat s θ *ᵥ v) 0 = ((1 + s * θ) * v 0 - (s + θ) * v 1) / (1 - s ^ 2) := by
  simp [Emat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem Emat_apply1 (s θ : ℝ) (v : Fin 2 → ℝ) :
    (Emat s θ *ᵥ v) 1 = ((1 + s * θ) * v 1 - (s + θ) * v 0) / (1 - s ^ 2) := by
  simp [Emat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- `E_θ` and `E_θ⁻¹` cancel on vectors. -/
theorem Emat_mulVec_Einvm {s θ : ℝ} (hs : s ^ 2 ≠ 1) (hθ : θ ^ 2 ≠ 1) (v : Fin 2 → ℝ) :
    Emat s θ *ᵥ (Einvm s θ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Emat_mul_Einvm hs hθ, Matrix.one_mulVec]

/-- Vectors of the narrower cone have strictly positive coordinates in the wider one (if nonzero).
-/
theorem Einvm_hint {s θ θ' : ℝ} (hs0 : 0 ≤ s) (hs : s < 1 / 4) (hθ' : 0 < θ') (hθθ' : θ' < θ) (hθ :
  θ ≤ 1 / 2)
    (v : Fin 2 → ℝ) (hv : v ∈ coneAB s θ') (hv0 : v ≠ 0) :
    0 < (Einvm s θ *ᵥ v) 0 ∧ 0 < (Einvm s θ *ᵥ v) 1 := by
  have hs2 : s ^ 2 ≠ 1 := by nlinarith
  have hθ2 : θ ^ 2 ≠ 1 := by nlinarith
  have hθ'2 : θ' ^ 2 ≠ 1 := by nlinarith
  have hd : 0 < 1 - θ ^ 2 := by nlinarith
  have hd' : 0 < 1 - θ' ^ 2 := by nlinarith
  have w0 := hv 0
  have w1 := hv 1
  have hw : ¬ ((Einvm s θ' *ᵥ v) 0 = 0 ∧ (Einvm s θ' *ᵥ v) 1 = 0) := by
    rintro ⟨h0, h1⟩
    apply hv0
    have : Einvm s θ' *ᵥ v = 0 := by
      ext i; fin_cases i
      · exact h0
      · exact h1
    rw [← Emat_mulVec_Einvm hs2 hθ'2 v, this, Matrix.mulVec_zero]
  have key0 : (1 - θ ^ 2) * (Einvm s θ *ᵥ v) 0 =
      (1 - θ * θ') * (Einvm s θ' *ᵥ v) 0 + (θ - θ') * (Einvm s θ' *ᵥ v) 1 := by
    rw [Einvm_apply0, Einvm_apply0, Einvm_apply1]
    field_simp
    ring
  have key1 : (1 - θ ^ 2) * (Einvm s θ *ᵥ v) 1 =
      (θ - θ') * (Einvm s θ' *ᵥ v) 0 + (1 - θ * θ') * (Einvm s θ' *ᵥ v) 1 := by
    rw [Einvm_apply1, Einvm_apply0, Einvm_apply1]
    field_simp
    ring
  have c1 : 0 < 1 - θ * θ' := by nlinarith
  have c2 : 0 < θ - θ' := by linarith
  have hpos : 0 < (Einvm s θ' *ᵥ v) 0 + (Einvm s θ' *ᵥ v) 1 := by
    rcases w0.lt_or_eq with h | h
    · linarith
    · rcases w1.lt_or_eq with h' | h'
      · linarith
      · exact absurd ⟨h.symm, h'.symm⟩ hw
  have comb : ∀ a b : ℝ, 0 < a → 0 < b → 0 < a * (Einvm s θ' *ᵥ v) 0 + b * (Einvm s θ' *ᵥ v) 1 := by
    intro a b ha hb
    rcases w0.lt_or_eq with h | h
    · nlinarith [mul_pos ha h, mul_nonneg hb.le w1]
    · rcases w1.lt_or_eq with h' | h'
      · nlinarith [mul_pos hb h', mul_nonneg ha.le w0]
      · exact absurd ⟨h.symm, h'.symm⟩ hw
  constructor
  · have : 0 < (1 - θ ^ 2) * (Einvm s θ *ᵥ v) 0 := by
      rw [key0]
      exact comb _ _ c1 c2
    exact pos_of_mul_pos_right this hd.le
  · have : 0 < (1 - θ ^ 2) * (Einvm s θ *ᵥ v) 1 := by
      rw [key1]
      exact comb _ _ c2 c1
    exact pos_of_mul_pos_right this hd.le

/-- The entries of the rows of `E_θ⁻¹` have `ℓ¹` norm at most `3`. -/
theorem Einvm_bound {s θ : ℝ} (hs0 : 0 ≤ s) (hs : s < 1 / 4) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2)
    (v : Fin 2 → ℝ) (r : Fin 2) : |(Einvm s θ *ᵥ v) r| ≤ 3 * ‖v‖ := by
  have hd : 0 < 1 - θ ^ 2 := by nlinarith
  have h0 : |v 0| ≤ ‖v‖ := by simpa using norm_le_pi_norm v 0
  have h1 : |v 1| ≤ ‖v‖ := by simpa using norm_le_pi_norm v 1
  have hn : 0 ≤ ‖v‖ := norm_nonneg _
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 3 * (1 - θ ^ 2) →
      |(a * v 0 + b * v 1) / (1 - θ ^ 2)| ≤ 3 * ‖v‖ := by
    intro a b ha hb hab
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    calc |a * v 0 + b * v 1| ≤ |a * v 0| + |b * v 1| := abs_add_le _ _
      _ = a * |v 0| + b * |v 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * ‖v‖ + b * ‖v‖ := by gcongr
      _ = (a + b) * ‖v‖ := by ring
      _ ≤ 3 * (1 - θ ^ 2) * ‖v‖ := by gcongr
      _ = 3 * ‖v‖ * (1 - θ ^ 2) := by ring
  fin_cases r
  · change |(Einvm s θ *ᵥ v) 0| ≤ _
    rw [Einvm_apply0]
    exact key _ _ (by positivity) (by positivity) (by nlinarith)
  · change |(Einvm s θ *ᵥ v) 1| ≤ _
    rw [Einvm_apply1]
    exact key _ _ (by positivity) (by positivity) (by nlinarith)

/-- `E_θ` applied to a nonnegative vector is at most twice the coordinate sum, in the maximum norm.
-/
theorem Emat_bound {s θ : ℝ} (hs0 : 0 ≤ s) (hs : s < 1 / 4) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2)
    (w : Fin 2 → ℝ) (hw : ∀ r, 0 ≤ w r) : ‖Emat s θ *ᵥ w‖ ≤ 2 * (w 0 + w 1) := by
  have hd : 0 < 1 - s ^ 2 := by nlinarith
  have w0 := hw 0
  have w1 := hw 1
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ 2 * (1 - s ^ 2) → b ≤ 2 * (1 - s ^ 2) →
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |(a * x - b * y) / (1 - s ^ 2)| ≤ 2 * (x + y) := by
    intro a b ha hb hab1 hbb1 x y hx hy
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
    constructor <;> nlinarith [mul_nonneg ha hx, mul_nonneg hb hy, mul_nonneg hx hd.le,
      mul_nonneg hy hd.le]
  have hnn : 0 ≤ 2 * (w 0 + w 1) := by positivity
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |(Emat s θ *ᵥ w) 0| ≤ _
    rw [Emat_apply0]
    exact key _ _ (by positivity) (by positivity) (by nlinarith) (by nlinarith) _ _ w0 w1
  · change |(Emat s θ *ᵥ w) 1| ≤ _
    rw [Emat_apply1]
    exact key (1 + s * θ) (s + θ) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
      (w 1) (w 0) w1 w0 |>.trans (by linarith)

theorem pos_comb {α β C₁ C₂ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < α + β) (h₁ : 0 < C₁) (h₂ : 0 <
  C₂) :
    0 < α * C₁ + β * C₂ := by
  rcases hα.lt_or_eq with h | h
  · nlinarith [mul_pos h h₁, mul_nonneg hβ h₂.le]
  · have hb : 0 < β := by rw [← h] at hs; linarith
    nlinarith [mul_pos hb h₂, mul_nonneg hα h₁.le]

/-- A nonzero plane vector on which the supporting form equals the norm is a nonnegative combination
of the face
endpoints `e, e'` (in either order). -/
theorem contact_cone (e e' : Plane) (hee : (e = f.a ∧ e' = f.b) ∨ (e = f.b ∧ e' = f.a)) (z : Plane)
(hz : z ≠ 0)
    (hμ : μ.val z = f.h z) : ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧ z = α • e + β • e' := by
  have hne : μ.val z ≠ 0 := fun h => hz (μ.property z h)
  have hpos : 0 < μ.val z := lt_of_le_of_ne (apply_nonneg μ.val z) (Ne.symm hne)
  set c := μ.val z with hc
  have hx : (c⁻¹ • z) ∈ {x : Plane | μ.val x ≤ 1 ∧ f.h x = 1} := by
    refine ⟨?_, ?_⟩
    · rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hne]
    · rw [map_smul, smul_eq_mul, ← hμ, inv_mul_cancel₀ hne]
  rw [f.contact_eq] at hx
  obtain ⟨a', b', ha', hb', hab, hxe⟩ := hx
  have hzx : z = (c * a') • f.a + (c * b') • f.b := by
    have : z = c • (c⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    rw [this, ← hxe, smul_add, smul_smul, smul_smul]
  have hsum : 0 < c * a' + c * b' := by
    rw [← mul_add, hab, mul_one]; exact hpos
  rcases hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨c * a', c * b', by positivity, by positivity, hsum, hzx⟩
  · exact ⟨c * b', c * a', by positivity, by positivity, by linarith, by rw [hzx]; abel⟩

/-- The contact cone lies in the interior of the (plane) cone of vectors whose `(A,B)` coordinates
are in `coneAB s θ'`
when the frame of `g` is `ε`-close to the face endpoints `(e, e')`, `ε ≤ θ'/4`. -/
theorem contact_interior (g : RoadGeometry f) (e e' : Plane)
    (hee : (e = f.a ∧ e' = f.b) ∨ (e = f.b ∧ e' = f.a)) (θ' ε : ℝ) (hθ' : 0 < θ') (hθ'1 : θ' ≤ 1 /
    4)
    (hε : ε ≤ θ' / 4)
    (h1 : |g.frame e 0 - 1| ≤ ε ∧ |g.frame e 1| ≤ ε ∧ |g.frame e' 0| ≤ ε ∧ |g.frame e' 1 - 1| ≤ ε) :
    ∀ z : Plane, z ≠ 0 → μ.val z = f.h z →
      z ∈ interior {z : Plane | abCoord g z ∈ coneAB (g.s : ℝ) θ'} := by
  intro z hz hμ
  have hcont : Continuous (abCoord g) := by
    apply continuous_pi
    intro k
    fin_cases k <;>
      exact ((continuous_apply _ |>.comp g.frame.continuous).sub
        ((continuous_apply _ |>.comp g.frame.continuous).const_mul (g.s : ℝ))).div_const _
  let U : Set Plane := {z : Plane | ∀ r : Fin 2, 0 < (Einvm (g.s : ℝ) θ' *ᵥ abCoord g z) r}
  have hUopen : IsOpen U := by
    have : U = ⋂ r : Fin 2, {z : Plane | 0 < (Einvm (g.s : ℝ) θ' *ᵥ abCoord g z) r} := by
      ext z; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun r => isOpen_lt continuous_const ?_
    exact (continuous_apply r).comp (Continuous.matrix_mulVec continuous_const hcont)
  have hsub : U ⊆ {z : Plane | abCoord g z ∈ coneAB (g.s : ℝ) θ'} := by
    intro z hzU r
    exact (hzU r).le
  refine interior_maximal hsub hUopen ?_
  obtain ⟨α, β, hα, hβ, hαβ, hzeq⟩ := contact_cone e e' hee z hz hμ
  obtain ⟨ha0, ha1, hb0, hb1⟩ := h1
  rw [abs_le] at ha0 ha1 hb0 hb1
  have hd : 0 < 1 - θ' ^ 2 := by nlinarith
  have hF : ∀ i : Fin 2, g.frame z i = α * g.frame e i + β * g.frame e' i := by
    intro i
    rw [hzeq, map_add, map_smul, map_smul]
    simp
  intro r
  have hr := Einvm_abCoord g θ' z
  have hcoord : (Einvm (g.s : ℝ) θ' *ᵥ abCoord g z) r =
      ![(g.frame z 0 + θ' * g.frame z 1) / (1 - θ' ^ 2), (θ' * g.frame z 0 + g.frame z 1) / (1 - θ'
      ^ 2)] r := by
    rw [hr]
  rw [hcoord]
  fin_cases r
  · change 0 < (g.frame z 0 + θ' * g.frame z 1) / (1 - θ' ^ 2)
    apply div_pos _ hd
    have e1 : g.frame z 0 + θ' * g.frame z 1 =
        α * (g.frame e 0 + θ' * g.frame e 1) + β * (g.frame e' 0 + θ' * g.frame e' 1) := by
      rw [hF 0, hF 1]; ring
    rw [e1]
    apply pos_comb hα hβ hαβ
    · nlinarith [mul_nonneg hθ'.le (show 0 ≤ g.frame e 1 + ε by linarith)]
    · nlinarith [mul_nonneg hθ'.le (show 0 ≤ ε - (g.frame e' 1 - 1) by linarith)]
  · change 0 < (θ' * g.frame z 0 + g.frame z 1) / (1 - θ' ^ 2)
    apply div_pos _ hd
    have e1 : θ' * g.frame z 0 + g.frame z 1 =
        α * (θ' * g.frame e 0 + g.frame e 1) + β * (θ' * g.frame e' 0 + g.frame e' 1) := by
      rw [hF 0, hF 1]; ring
    rw [e1]
    apply pos_comb hα hβ hαβ
    · nlinarith [mul_nonneg hθ'.le (show 0 ≤ ε - (1 - g.frame e 0) by linarith)]
    · nlinarith [mul_nonneg hθ'.le (show 0 ≤ g.frame e' 0 + ε by linarith)]

/-- The endpoint of the comparison path in the cone coordinates: for `n` large, a lattice point `z`
within `1` of
`n N e` has `(A,B)` position with `E_θ⁻¹`-coordinates at most `3 N + 1` and `δ N + 1`,
  and first `(A,B)` coordinate at
least `N / 2 - 1`. -/
theorem endpoint_bound (g : RoadGeometry f) (e : Plane) (θ ε δ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hθδ : 16 * θ ≤ δ) (hε : ε ≤ 1 / 8) (hεδ : 16 * ε ≤ δ) (_hε0 : 0 ≤ ε)
    (h1 : |g.frame e 0 - 1| ≤ ε ∧ |g.frame e 1| ≤ ε) :
    ∃ N₁ : ℕ+, ∀ n : ℕ+, N₁ ≤ n → ∀ (N : ℕ) (z : ℤ × ℤ), ‖toPlane z - ((n : ℝ) * (N : ℝ)) • e‖ ≤ 1 →
      (N : ℝ) / 2 - 1 ≤ abPos g n z 0 ∧ (Einvm (g.s : ℝ) θ *ᵥ abPos g n z) 0 ≤ 3 * (N : ℝ) + 1 ∧
        (Einvm (g.s : ℝ) θ *ᵥ abPos g n z) 1 ≤ δ * (N : ℝ) + 1 := by
  have hs0 := WallStripAux.s_pos_real g
  have hs1 := WallStripAux.s_lt_real g
  have hδ : 0 ≤ δ := by linarith
  set Fn : ℝ := ‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ with hFn
  have hFn0 : 0 ≤ Fn := norm_nonneg _
  refine ⟨⟨⌈6 * Fn⌉₊ + 1, Nat.succ_pos _⟩, ?_⟩
  intro n hn N z hz
  have hnR : 6 * Fn ≤ (n : ℝ) := by
    have h1' : (⌈6 * Fn⌉₊ + 1 : ℕ) ≤ (n : ℕ) := hn
    have h2 := Nat.le_ceil (6 * Fn)
    have h3 : ((⌈6 * Fn⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1'
    push_cast at h3
    linarith
  have hn0 : (0 : ℝ) < n := by positivity
  set w : Plane := toPlane z - ((n : ℝ) * (N : ℝ)) • e with hw
  have hdec : abPos g n z = (N : ℝ) • abCoord g e + (1 / (n : ℝ)) • abCoord g w := by
    unfold abPos
    have : (1 / (n : ℝ)) • toPlane z = (N : ℝ) • e + (1 / (n : ℝ)) • w := by
      have h : toPlane z = w + ((n : ℝ) * (N : ℝ)) • e := by rw [hw]; abel
      rw [h, smul_add, smul_smul, add_comm]
      congr 2
      field_simp
    rw [this, WallStripAux.abCoord_add, WallStripAux.abCoord_smul, WallStripAux.abCoord_smul]
  have hwn : ‖g.frame w‖ ≤ Fn := by
    have := (g.frame : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm w
    calc ‖g.frame w‖ ≤ Fn * ‖w‖ := this
      _ ≤ Fn * 1 := by gcongr
      _ = Fn := mul_one _
  have hab : ‖abCoord g w‖ ≤ 2 * Fn := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro r
    rw [Real.norm_eq_abs]
    exact (WallStripAux.abCoord_apply_abs_le g w r).trans (by linarith)
  have herr : ∀ r : Fin 2, |(1 / (n : ℝ)) * (Einvm (g.s : ℝ) θ *ᵥ abCoord g w) r| ≤ 1 := by
    intro r
    rw [abs_mul, abs_of_pos (by positivity)]
    have h3 := Einvm_bound hs0.le hs1 hθ.le hθ1 (abCoord g w) r
    have : |(Einvm (g.s : ℝ) θ *ᵥ abCoord g w) r| ≤ n := by nlinarith
    calc 1 / (n : ℝ) * |(Einvm (g.s : ℝ) θ *ᵥ abCoord g w) r| ≤ 1 / (n : ℝ) * n := by gcongr
      _ = 1 := by field_simp
  have herr0 : |(1 / (n : ℝ)) * (abCoord g w) 0| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have h3 := WallStripAux.abCoord_apply_abs_le g w 0
    have : |(abCoord g w) 0| ≤ n := by nlinarith
    calc 1 / (n : ℝ) * |(abCoord g w) 0| ≤ 1 / (n : ℝ) * n := by gcongr
      _ = 1 := by field_simp
  obtain ⟨ha0, ha1⟩ := h1
  rw [abs_le] at ha0 ha1
  have hd : 0 < 1 - θ ^ 2 := by nlinarith
  have hsd : 0 < 1 - (g.s : ℝ) ^ 2 := by nlinarith
  have hE0 : (Einvm (g.s : ℝ) θ *ᵥ abCoord g e) 0 = (g.frame e 0 + θ * g.frame e 1) / (1 - θ ^ 2) :=
  by
    have := congrFun (Einvm_abCoord g θ e) 0
    simpa using this
  have hE1 : (Einvm (g.s : ℝ) θ *ᵥ abCoord g e) 1 = (θ * g.frame e 0 + g.frame e 1) / (1 - θ ^ 2) :=
  by
    have := congrFun (Einvm_abCoord g θ e) 1
    simpa using this
  have hmv : ∀ r : Fin 2, (Einvm (g.s : ℝ) θ *ᵥ abPos g n z) r =
      (N : ℝ) * (Einvm (g.s : ℝ) θ *ᵥ abCoord g e) r +
        (1 / (n : ℝ)) * (Einvm (g.s : ℝ) θ *ᵥ abCoord g w) r := by
    intro r
    rw [hdec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨?_, ?_, ?_⟩
  · rw [hdec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hab0 : (abCoord g e) 0 = (g.frame e 0 - (g.s : ℝ) * g.frame e 1) / (1 - (g.s : ℝ) ^ 2) :=
    by
      simp [abCoord]
    have hge : 1 / 2 ≤ (abCoord g e) 0 := by
      rw [hab0, le_div_iff₀ hsd]
      nlinarith [mul_nonneg hs0.le (show 0 ≤ g.frame e 1 + ε by linarith)]
    have := abs_le.1 herr0
    nlinarith [mul_le_mul_of_nonneg_left hge hN0]
  · rw [hmv 0, hE0]
    have hc : (g.frame e 0 + θ * g.frame e 1) / (1 - θ ^ 2) ≤ 3 := by
      rw [div_le_iff₀ hd]
      nlinarith [mul_nonneg hθ.le (show 0 ≤ ε - g.frame e 1 by linarith)]
    have := abs_le.1 (herr 0)
    nlinarith [mul_le_mul_of_nonneg_left hc hN0]
  · rw [hmv 1, hE1]
    have hc : (θ * g.frame e 0 + g.frame e 1) / (1 - θ ^ 2) ≤ δ := by
      rw [div_le_iff₀ hd]
      nlinarith [mul_nonneg hθ.le (show 0 ≤ ε - (g.frame e 0 - 1) by linarith)]
    have := abs_le.1 (herr 1)
    nlinarith [mul_le_mul_of_nonneg_left hc hN0]

end AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux
