/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.ConeBasics
public import LeanPool.C149.C003B.TensorVector
public import LeanPool.C149.C003B.Shorting

/-!
# Product input bounds for the endpoint channel

Rank-one tensor identities and positive regularization yield the product-cone trace bound.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker BigOperators

namespace C003B.ProductCone
open C003B.PositiveTrace C003B.TensorVector
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Literal rank-one operator on finite complex vectors. -/
def rankOne {n : Type*} (x : n → ℂ) : Matrix n n ℂ := Matrix.vecMulVec x (star x)

lemma rankOne_posSemidef {n : Type*} (x : n → ℂ) :
    (rankOne x).PosSemidef := Matrix.posSemidef_vecMulVec_self_star x

lemma trace_rankOne {n : Type*} [Fintype n] (x : n → ℂ) :
    Matrix.trace (rankOne x) = star x ⬝ᵥ x := by
  rw [rankOne, Matrix.trace_vecMulVec, dotProduct_comm]

lemma trace_rankOne_unit {n : Type*} [Fintype n]
    (x : EuclideanSpace ℂ n) (hx : ‖x‖ = 1) :
    Matrix.trace (rankOne (fun i => x i)) = 1 := by
  rw [trace_rankOne, euclidean_unit_dot x hx]

lemma rankOne_unit_le_identity {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℂ n) (hx : ‖x‖ = 1) :
    ((1 : Matrix n n ℂ) - rankOne (fun i => x i)).PosSemidef := by
  have h := C003B.ConeBasics.psd_le_trace_identity (rankOne_posSemidef (fun i => x i))
  simpa only [rTr, trace_rankOne_unit x hx, Complex.one_re, Complex.ofReal_one,
    one_smul] using h

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
lemma rankOne_tensor (x : ι → ℂ) (v : κ → ℂ) :
    rankOne (fun p : ι × κ => x p.1 * v p.2) = rankOne x ⊗ₖ rankOne v := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [rankOne, Matrix.vecMulVec_apply, Matrix.kronecker_apply, Pi.star_apply,
    star_mul]
  ring

/-- The actual system channel in the product formula. -/
def systemEndpoint (α : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  ((Fintype.card κ : ℂ)^2 - 1)⁻¹ • ((Fintype.card κ : ℂ) •
    (Matrix.trace α • (1 : Matrix κ κ ℂ)) - α)

omit [Fintype ι] [DecidableEq ι] in
lemma endpoint_product (x : ι → ℂ) (α : Matrix κ κ ℂ) :
    endpoint (rankOne x ⊗ₖ α) = rankOne x ⊗ₖ systemEndpoint α :=
  endpoint_kronecker _ _

lemma trace_one_le_identity {α : Matrix κ κ ℂ} (hα : α.PosSemidef)
    (ht : Matrix.trace α = 1) : ((1 : Matrix κ κ ℂ) - α).PosSemidef := by
  simpa only [rTr, ht, Complex.one_re, Complex.ofReal_one, one_smul] using
    C003B.ConeBasics.psd_le_trace_identity hα

/-- Density positivity genuinely gives the system floor (d-1)/(d²-1). -/
lemma systemEndpoint_density_floor {α : Matrix κ κ ℂ} (hα : α.PosSemidef)
    (ht : Matrix.trace α = 1) (hd : 2 ≤ Fintype.card κ) :
    (systemEndpoint α - (((Fintype.card κ : ℝ) - 1) / ((Fintype.card κ : ℝ)^2 - 1) : ℂ) •
      (1 : Matrix κ κ ℂ)).PosSemidef := by
  have h := (trace_one_le_identity hα ht).smul
    (C003B.ConeBasics.denominator_inverse_nonneg hd)
  convert h using 1
  simp only [systemEndpoint, ht, one_smul, Complex.ofReal_natCast, div_eq_mul_inv,
    smul_sub, smul_smul]
  module

/-- Subtracting any unit rank-one mass below the density floor leaves a PSD output. -/
lemma systemEndpoint_sub_unit_rankOne {α : Matrix κ κ ℂ} (hα : α.PosSemidef)
    (ht : Matrix.trace α = 1) (hd : 2 ≤ Fintype.card κ)
    (v : EuclideanSpace ℂ κ) (hv : ‖v‖ = 1) (c : ℝ) (hc : 0 ≤ c)
    (hcm : c ≤ ((Fintype.card κ : ℝ) - 1) / ((Fintype.card κ : ℝ) ^ 2 - 1)) :
    (systemEndpoint α - (c : ℂ) • rankOne (fun a => v a)).PosSemidef := by
  let m : ℝ := ((Fintype.card κ : ℝ) - 1) / ((Fintype.card κ : ℝ)^2 - 1)
  have hmc : 0 ≤ ((m : ℂ) - (c : ℂ)) := by
    simpa only [Complex.ofReal_sub] using Complex.zero_le_real.mpr (sub_nonneg.mpr hcm)
  have hcc : 0 ≤ (c : ℂ) := Complex.zero_le_real.mpr hc
  have h := ((systemEndpoint_density_floor hα ht hd).add
    (Matrix.PosSemidef.one.smul hmc)).add ((rankOne_unit_le_identity v hv).smul hcc)
  convert h using 1
  dsimp [m]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast,
    Complex.ofReal_pow, Complex.ofReal_one]
  module

/-- Conditional structural transfer from an actual rank-one channel minorant.
The premise is a matrix Loewner inequality; no cone-value bound is assumed. -/
theorem product_positive_trace_of_rankOne_minorant
    (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1) (α : Matrix κ κ ℂ)
    (hα : α.PosSemidef) (ht : Matrix.trace α = 1)
    (B : Matrix (ι × κ) (ι × κ) ℂ) (hd : 2 ≤ Fintype.card κ)
    (v : EuclideanSpace ℂ κ) (hv : ‖v‖ = 1) (c : ℝ) (hc : 0 ≤ c)
    (hcm : c ≤ ((Fintype.card κ : ℝ) - 1) / ((Fintype.card κ : ℝ) ^ 2 - 1))
    (hminor : (endpoint B - (c : ℂ) • rankOne
      (fun p : ι × κ => x p.1 * v p.2)).PosSemidef) :
    posTr (endpoint (rankOne (fun i => x i) ⊗ₖ α - B)) ≤ 1 - c := by
  let R := rankOne (fun p : ι × κ => x p.1 * v p.2)
  have hA : (endpoint (rankOne (fun i => x i) ⊗ₖ α) - (c : ℂ) • R).PosSemidef := by
    rw [endpoint_product]
    have h := (rankOne_posSemidef (fun i => x i)).kronecker
      (systemEndpoint_sub_unit_rankOne hα ht hd v hv c hc hcm)
    convert h using 1
    rw [show R = rankOne (fun i => x i) ⊗ₖ rankOne (fun a => v a) by
      exact rankOne_tensor _ _]
    ext ⟨i,a⟩ ⟨j,b⟩
    simp only [Matrix.kronecker_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hbound := posTr_psd_difference_le hA hminor
  have heq : (endpoint (rankOne (fun i => x i) ⊗ₖ α) - (c : ℂ) • R) -
      (endpoint B - (c : ℂ) • R) = endpoint (rankOne (fun i => x i) ⊗ₖ α - B) := by
    rw [endpoint_sub]
    module
  rw [heq, rTr_sub] at hbound
  have hAtrace : rTr (endpoint (rankOne (fun i => x i) ⊗ₖ α)) = 1 := by
    simp only [rTr, endpoint_trace hd, Matrix.trace_kronecker, trace_rankOne_unit x hx,
      ht, mul_one, Complex.one_re]
  have hRtrace : rTr ((c : ℂ) • R) = c := by
    simp only [rTr, R, rankOne_tensor, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_kronecker, trace_rankOne_unit x hx, trace_rankOne_unit v hv,
      mul_one, Complex.ofReal_re]
  rwa [hAtrace, hRtrace] at hbound


omit [DecidableEq κ] in
lemma density_floor_nonneg (hd : 2 ≤ Fintype.card κ) :
    0 ≤ ((Fintype.card κ : ℝ) - 1) / ((Fintype.card κ : ℝ)^2 - 1) := by
  have hd' : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hd
  exact div_nonneg (by linarith) (C003B.denominator_pos hd).le

/-- Lowering a proved rank-one minorant preserves its actual Loewner certificate. -/
lemma rankOne_minorant_mono {n : Type*}
    (M : Matrix n n ℂ) (w : n → ℂ) (s t : ℝ) (hst : s ≤ t)
    (h : (M - (t : ℂ) • rankOne w).PosSemidef) :
    (M - (s : ℂ) • rankOne w).PosSemidef := by
  have hc : (0 : ℂ) ≤ (t - s : ℝ) := Complex.zero_le_real.mpr (sub_nonneg.mpr hst)
  have hh := h.add ((rankOne_posSemidef w).smul hc)
  convert hh using 1
  rw [Complex.ofReal_sub]
  module

/-- The general product transfer uses the smaller of the actual witnessed mass
and the normalized density floor. -/
theorem product_positive_trace_of_witness
    (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1) (α : Matrix κ κ ℂ)
    (hα : α.PosSemidef) (ht : Matrix.trace α = 1)
    (B : Matrix (ι × κ) (ι × κ) ℂ) (hd : 2 ≤ Fintype.card κ)
    (c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (hwitness : ∃ v : EuclideanSpace ℂ κ, ‖v‖ = 1 ∧
      (endpoint B - (c₀ : ℂ) • rankOne
        (fun p : ι × κ => x p.1 * v p.2)).PosSemidef) :
    posTr (endpoint (rankOne (fun i => x i) ⊗ₖ α - B)) ≤
      1 - min (((Fintype.card κ : ℝ) - 1) / ((Fintype.card κ : ℝ)^2 - 1)) c₀ := by
  obtain ⟨v, hv, hminor⟩ := hwitness
  let m : ℝ := ((Fintype.card κ : ℝ) - 1) / ((Fintype.card κ : ℝ)^2 - 1)
  exact product_positive_trace_of_rankOne_minorant x hx α hα ht B hd v hv (min m c₀)
    (le_min (density_floor_nonneg hd) hc₀) (min_le_left _ _)
    (rankOne_minorant_mono (endpoint B) _ (min m c₀) c₀ (min_le_right _ _) hminor)

/-- Exact scalar guard for the last band, with all denominator signs explicit. -/
lemma last_band_shorting_le_floor (d h : ℝ) (hd : 2 ≤ d) (hh : 0 ≤ h)
    (hband : h ≤ d - 1) : d * h / ((d^2 - 1) * (h + 1)) ≤ (d - 1) / (d^2 - 1) := by
  have hq : 0 < d^2 - 1 := by nlinarith
  have hh1 : 0 < h + 1 := by linarith
  apply (div_le_div_iff₀ (mul_pos hq hh1) hq).mpr
  have hnum : d * h ≤ (d - 1) * (h + 1) := by nlinarith
  calc
    d * h * (d^2 - 1) ≤ ((d - 1) * (h + 1)) * (d^2 - 1) :=
      mul_le_mul_of_nonneg_right hnum hq.le
    _ = (d - 1) * ((d^2 - 1) * (h + 1)) := by ring

lemma shorting_mass_nonneg (d h : ℝ) (hd : 2 ≤ d) (hh : 0 ≤ h) :
    0 ≤ d * h / ((d^2 - 1) * (h + 1)) := by
  have hq : 0 < d^2 - 1 := by nlinarith
  have hh1 : 0 < h + 1 := by linarith
  exact div_nonneg (mul_nonneg (by linarith) hh) (mul_pos hq hh1).le

/-- Actual product-positive last-band transfer once a shorting witness is proved. -/
theorem product_positive_trace_last_band_of_witness
    (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1) (α : Matrix κ κ ℂ)
    (hα : α.PosSemidef) (ht : Matrix.trace α = 1)
    (B : Matrix (ι × κ) (ι × κ) ℂ) (hd : 2 ≤ Fintype.card κ)
    (h : ℝ) (hh : 0 ≤ h) (hband : h ≤ (Fintype.card κ : ℝ) - 1)
    (hwitness : ∃ v : EuclideanSpace ℂ κ, ‖v‖ = 1 ∧
      (endpoint B - ((Fintype.card κ : ℝ) * h /
        (((Fintype.card κ : ℝ) ^ 2 - 1) * (h + 1)) : ℂ) • rankOne
        (fun p : ι × κ => x p.1 * v p.2)).PosSemidef) :
    posTr (endpoint (rankOne (fun i => x i) ⊗ₖ α - B)) ≤
      1 - (Fintype.card κ : ℝ) * h / (((Fintype.card κ : ℝ)^2 - 1) * (h + 1)) := by
  have hd' : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hd
  have hle := last_band_shorting_le_floor (Fintype.card κ) h hd' hh hband
  simpa only [min_eq_right hle] using product_positive_trace_of_witness x hx α hα ht B hd
    ((Fintype.card κ : ℝ) * h / (((Fintype.card κ : ℝ)^2 - 1) * (h + 1)))
    (shorting_mass_nonneg _ _ hd' hh) (by
      simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_pow,
        Complex.ofReal_one] using hwitness)


lemma real_complex_smul {n : Type*} (c : ℝ) (M : Matrix n n ℂ) :
    (c : ℂ) • M = c • M := IsScalarTower.algebraMap_smul ℂ c M

omit [DecidableEq ι] [DecidableEq κ] in
lemma dimension_deficit_pos (hk : Fintype.card ι < (Fintype.card κ) ^ 2) :
    0 < (Fintype.card κ : ℝ)^2 - Fintype.card ι := by
  have hk' : (Fintype.card ι : ℝ) < (Fintype.card κ : ℝ)^2 := by exact_mod_cast hk
  linarith

/-- The actual positive-definite product cone bound, joined to proved channel shorting. -/
theorem product_positive_trace_posDef
    (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1) (α : Matrix κ κ ℂ)
    (hα : α.PosSemidef) (ht : Matrix.trace α = 1)
    (B : Matrix (ι × κ) (ι × κ) ℂ) (hB : B.PosDef)
    (hd : 2 ≤ Fintype.card κ) (hk : Fintype.card ι < (Fintype.card κ) ^ 2)
    (hmarginal : rankOne (fun i => x i) ≤ partialTrace B) :
    posTr (endpoint (rankOne (fun i => x i) ⊗ₖ α - B)) ≤
      1 - min (((Fintype.card κ : ℝ) - 1) / ((Fintype.card κ : ℝ)^2 - 1))
        ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ)^2 - Fintype.card ι) /
          (((Fintype.card κ : ℝ)^2 - 1) * ((Fintype.card κ : ℝ)^2 - Fintype.card ι + 1))) := by
  have hw := Shorting.definite_channel_shorting hB hd hk (fun i => x i)
    (by simpa only [WithLp.toLp_ofLp] using hx) hmarginal
  have hd' : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hd
  apply product_positive_trace_of_witness x hx α hα ht B hd _
    (shorting_mass_nonneg _ _ hd' (dimension_deficit_pos hk).le)
  simpa only [rankOne, real_complex_smul] using hw

/-- Every positive identity regularization is genuinely positive definite. -/
lemma regularize_posDef {n : Type*} [DecidableEq n]
    (B : Matrix n n ℂ) (hB : B.PosSemidef) (ε : ℝ) (hε : 0 < ε) :
    (B + ε • (1 : Matrix n n ℂ)).PosDef :=
  Matrix.PosDef.posSemidef_add hB (Matrix.PosDef.one.smul hε)

omit [Fintype ι] in
/-- Actual helper marginal admissibility survives identity regularization. -/
lemma regularize_marginal (B : Matrix (ι × κ) (ι × κ) ℂ) (ε : ℝ) (hε : 0 ≤ ε) :
    partialTrace B ≤ partialTrace (B + ε • (1 : Matrix (ι × κ) (ι × κ) ℂ)) := by
  have h := partialTrace_posSemidef (Matrix.PosSemidef.one.smul hε :
    (ε • (1 : Matrix (ι × κ) (ι × κ) ℂ)).PosSemidef)
  change (partialTrace (B + ε • (1 : Matrix (ι × κ) (ι × κ) ℂ)) - partialTrace B).PosSemidef
  rw [partialTrace_add, add_sub_cancel_left]
  exact h

omit [Fintype ι] in
/-- The actual endpoint is unital on the real identity regularizer. -/
lemma endpoint_regularize (B : Matrix (ι × κ) (ι × κ) ℂ)
    (hd : 2 ≤ Fintype.card κ) (ε : ℝ) :
    endpoint (B + ε • (1 : Matrix (ι × κ) (ι × κ) ℂ)) = endpoint B + ε • 1 := by
  rw [endpoint_add, ← real_complex_smul, endpoint_identity_smul hd, real_complex_smul]

omit [Fintype ι] in
lemma endpoint_difference_regularize (A B : Matrix (ι × κ) (ι × κ) ℂ)
    (hd : 2 ≤ Fintype.card κ) (ε : ℝ) :
    endpoint (A - (B + ε • (1 : Matrix (ι × κ) (ι × κ) ℂ))) = endpoint (A - B) - ε • 1 := by
  rw [endpoint_sub, endpoint_regularize B hd ε, endpoint_sub]
  abel

/-- The universal product-positive cone upper for all PSD B, including singular B.
It follows from all positive regularizers, without pseudoinverse continuity,
a compactness premise, orthogonality, or any trace bound on B. -/
theorem product_positive_trace_bound
    (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1) (α : Matrix κ κ ℂ)
    (hα : α.PosSemidef) (ht : Matrix.trace α = 1)
    (B : Matrix (ι × κ) (ι × κ) ℂ) (hB : B.PosSemidef)
    (hd : 2 ≤ Fintype.card κ) (hk : Fintype.card ι < (Fintype.card κ) ^ 2)
    (hmarginal : rankOne (fun i => x i) ≤ partialTrace B) :
    posTr (endpoint (rankOne (fun i => x i) ⊗ₖ α - B)) ≤
      1 - min (((Fintype.card κ : ℝ) - 1) / ((Fintype.card κ : ℝ)^2 - 1))
        ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ)^2 - Fintype.card ι) /
          (((Fintype.card κ : ℝ)^2 - 1) * ((Fintype.card κ : ℝ)^2 - Fintype.card ι + 1))) := by
  have hH := endpoint_isHermitian
    (((rankOne_posSemidef (fun i => x i)).kronecker hα).isHermitian.sub hB.isHermitian)
  apply (regularized_upper_iff hH _).1
  intro ε hε
  have hb := product_positive_trace_posDef x hx α hα ht
    (B + ε • (1 : Matrix (ι × κ) (ι × κ) ℂ)) (regularize_posDef B hB ε hε) hd hk
    (hmarginal.trans (regularize_marginal B ε hε.le))
  simpa only [endpoint_difference_regularize _ _ hd ε] using hb

/-- Exact final-band coefficient, with a concrete helper-dimension identity. -/
theorem product_positive_trace_last_band
    (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1) (α : Matrix κ κ ℂ)
    (hα : α.PosSemidef) (ht : Matrix.trace α = 1)
    (B : Matrix (ι × κ) (ι × κ) ℂ) (hB : B.PosSemidef)
    (hd : 2 ≤ Fintype.card κ) (h : ℕ) (hh : 1 ≤ h) (hband : h ≤ Fintype.card κ - 1)
    (hhelper : Fintype.card ι + h = (Fintype.card κ) ^ 2)
    (hmarginal : rankOne (fun i => x i) ≤ partialTrace B) :
    posTr (endpoint (rankOne (fun i => x i) ⊗ₖ α - B)) ≤
      1 - (Fintype.card κ : ℝ) * h / (((Fintype.card κ : ℝ)^2 - 1) * (h + 1)) := by
  have hk : Fintype.card ι < (Fintype.card κ)^2 := by omega
  have he : (Fintype.card κ : ℝ)^2 - Fintype.card ι = (h : ℝ) := by
    have hc : (Fintype.card ι : ℝ) + h = (Fintype.card κ : ℝ)^2 := by exact_mod_cast hhelper
    linarith
  have hd' : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hd
  have hband' : (h : ℝ) ≤ (Fintype.card κ : ℝ) - 1 := by
    have hb : h + 1 ≤ Fintype.card κ := by omega
    have hb' : (h : ℝ) + 1 ≤ Fintype.card κ := by exact_mod_cast hb
    linarith
  have hle := last_band_shorting_le_floor (Fintype.card κ) h hd'
    (Nat.cast_nonneg _) hband'
  simpa only [he, min_eq_right hle] using
    product_positive_trace_bound x hx α hα ht B hB hd hk hmarginal


omit [DecidableEq κ] in
/-- PSD real-trace normalization equals the source's complex trace normalization. -/
lemma trace_one_of_psd {α : Matrix κ κ ℂ} (hα : α.PosSemidef)
    (ht : rTr α = 1) : Matrix.trace α = 1 := by
  apply Complex.ext
  · exact ht
  · exact (Complex.nonneg_iff.mp hα.trace_nonneg).2.symm

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma partialTrace_product (x : ι → ℂ) (α : Matrix κ κ ℂ) (ht : Matrix.trace α = 1) :
    partialTrace (rankOne x ⊗ₖ α) = rankOne x := by
  rw [partialTrace_kronecker, ht, one_smul]

omit [DecidableEq ι] [DecidableEq κ] in
lemma trace_product (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1)
    (α : Matrix κ κ ℂ) (ht : Matrix.trace α = 1) :
    Matrix.trace (rankOne (fun i => x i) ⊗ₖ α) = 1 := by
  rw [Matrix.trace_kronecker, trace_rankOne_unit x hx, ht, mul_one]

/-- The universal theorem with the accepted real-trace API's normalization. -/
theorem product_positive_trace_bound_real_trace
    (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1) (α : Matrix κ κ ℂ)
    (hα : α.PosSemidef) (ht : rTr α = 1)
    (B : Matrix (ι × κ) (ι × κ) ℂ) (hB : B.PosSemidef)
    (hd : 2 ≤ Fintype.card κ) (hk : Fintype.card ι < (Fintype.card κ) ^ 2)
    (hmarginal : rankOne (fun i => x i) ≤ partialTrace B) :
    posTr (endpoint (rankOne (fun i => x i) ⊗ₖ α - B)) ≤
      1 - min (((Fintype.card κ : ℝ) - 1) / ((Fintype.card κ : ℝ)^2 - 1))
        ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ)^2 - Fintype.card ι) /
          (((Fintype.card κ : ℝ)^2 - 1) * ((Fintype.card κ : ℝ)^2 - Fintype.card ι + 1))) :=
  product_positive_trace_bound x hx α hα (trace_one_of_psd hα ht) B hB hd hk hmarginal

/-- The source's original A_R≤B_R constraint is exactly the product constraint. -/
theorem product_positive_trace_bound_of_marginal
    (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1) (α : Matrix κ κ ℂ)
    (hα : α.PosSemidef) (ht : Matrix.trace α = 1)
    (B : Matrix (ι × κ) (ι × κ) ℂ) (hB : B.PosSemidef)
    (hd : 2 ≤ Fintype.card κ) (hk : Fintype.card ι < (Fintype.card κ) ^ 2)
    (hmarginal : partialTrace (rankOne (fun i => x i) ⊗ₖ α) ≤ partialTrace B) :
    posTr (endpoint (rankOne (fun i => x i) ⊗ₖ α - B)) ≤
      1 - min (((Fintype.card κ : ℝ) - 1) / ((Fintype.card κ : ℝ)^2 - 1))
        ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ)^2 - Fintype.card ι) /
          (((Fintype.card κ : ℝ)^2 - 1) * ((Fintype.card κ : ℝ)^2 - Fintype.card ι + 1))) := by
  apply product_positive_trace_bound x hx α hα ht B hB hd hk
  simpa only [partialTrace_product _ _ ht] using hmarginal

/-- Every actual effect obeys the product-positive bound from the variational API. -/
theorem product_effect_bound
    (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1) (α : Matrix κ κ ℂ)
    (hα : α.PosSemidef) (ht : Matrix.trace α = 1)
    (B : Matrix (ι × κ) (ι × κ) ℂ) (hB : B.PosSemidef)
    (hd : 2 ≤ Fintype.card κ) (hk : Fintype.card ι < (Fintype.card κ) ^ 2)
    (hmarginal : rankOne (fun i => x i) ≤ partialTrace B)
    (P : Matrix (ι × κ) (ι × κ) ℂ) (hP : IsEffect P) :
    rTr (P * endpoint (rankOne (fun i => x i) ⊗ₖ α - B)) ≤
      1 - min (((Fintype.card κ : ℝ) - 1) / ((Fintype.card κ : ℝ)^2 - 1))
        ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ)^2 - Fintype.card ι) /
          (((Fintype.card κ : ℝ)^2 - 1) * ((Fintype.card κ : ℝ)^2 - Fintype.card ι + 1))) := by
  have hH := endpoint_isHermitian
    (((rankOne_posSemidef (fun i => x i)).kronecker hα).isHermitian.sub hB.isHermitian)
  exact (effect_trace_le_posTr hP hH).trans
    (product_positive_trace_bound x hx α hα ht B hB hd hk hmarginal)


end C003B.ProductCone
