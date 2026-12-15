/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41NoisyOutputOrder

/-!
# Capped exponential comparison for noisy outputs

A crossed physical floor caps the raw-rate exponential model and yields a uniform
order comparison for the prepared output.
-/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker Topology

namespace C149.DRE41.NoisyOutputOrder
open C149.DRE41.InputSandwich C149.DRE41.PhysicalWitness C149.DRE41.InputLog
variable {H J J₁ : Type*} [Fintype H] [DecidableEq H]
  [Fintype J] [DecidableEq J] [Fintype J₁] [DecidableEq J₁]

/-- Arbitrarily separated raw rates are capped by adding the physical floor. -/
theorem scalar_crossed_cap {T γ b : ℝ} (hT : 0 ≤ T) :
    Real.exp (-T*min γ b) ≤ Real.exp (-T*γ)+Real.exp (-T*b) ∧
    Real.exp (-T*γ)+Real.exp (-T*b) ≤ 2*Real.exp (-T*min γ b) := by
  by_cases hγb : γ ≤ b
  · rw [min_eq_left hγb]
    have he : Real.exp (-T*b) ≤ Real.exp (-T*γ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    constructor
    · linarith [Real.exp_pos (-T*b)]
    · linarith
  · rw [min_eq_right (le_of_not_ge hγb)]
    have he : Real.exp (-T*γ) ≤ Real.exp (-T*b) :=
      Real.exp_le_exp.mpr (by nlinarith)
    constructor
    · linarith [Real.exp_pos (-T*γ)]
    · linarith

omit [Fintype H] [DecidableEq H] in
private theorem frame_diagonal_mono (U : Matrix H J ℂ) {d e : J → ℝ}
    (h : ∀ j, d j ≤ e j) :
    U*Matrix.diagonal (fun j => (d j : ℂ))*Uᴴ ≤
      U*Matrix.diagonal (fun j => (e j : ℂ))*Uᴴ := by
  have hD : (Matrix.diagonal fun j => ((e j-d j : ℝ) : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j => (Complex.zero_le_real).mpr (sub_nonneg.mpr (h j))
  have hd : Matrix.diagonal (fun j => ((e j-d j : ℝ) : ℂ)) =
      Matrix.diagonal (fun j => (e j : ℂ))-Matrix.diagonal (fun j => (d j : ℂ)) := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.diagonal, hij]
  rw [hd] at hD
  change (U*Matrix.diagonal (fun j => (e j : ℂ))*Uᴴ-
    U*Matrix.diagonal (fun j => (d j : ℂ))*Uᴴ).PosSemidef
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using hD.mul_mul_conjTranspose_same U

/-- This exact order comparison includes empty and full active frames and every
unused orthogonal direction. There is no bound on raw gamma. -/
theorem model_floor_cap (U : Matrix H J ℂ) (hU : Uᴴ * U = 1)
    (γ : J → ℝ) {T b : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b) :
    diagonalModel U (Matrix.diagonal fun j => (Real.exp (-T*min (γ j) b) : ℂ)) ≤
      diagonalModel U (Matrix.diagonal fun j => (Real.exp (-T*γ j) : ℂ))+
        Real.exp (-T*b) • (1 : Matrix H H ℂ) ∧
    diagonalModel U (Matrix.diagonal fun j => (Real.exp (-T*γ j) : ℂ))+
        Real.exp (-T*b) • (1 : Matrix H H ℂ) ≤
      (2 : ℝ) • diagonalModel U
        (Matrix.diagonal fun j => (Real.exp (-T*min (γ j) b) : ℂ)) := by
  let δ := Real.exp (-T*b)
  have hδ : 0 ≤ δ := (Real.exp_pos _).le
  have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hR := complement_posSemidef U hU
  have he : diagonalModel U (Matrix.diagonal fun j => (Real.exp (-T*γ j) : ℂ))+
      δ • (1 : Matrix H H ℂ) =
      U*Matrix.diagonal (fun j => ((Real.exp (-T*γ j)+δ : ℝ) : ℂ))*Uᴴ+
        (1+δ) • complement U := by
    have hd : Matrix.diagonal (fun j => ((Real.exp (-T*γ j)+δ : ℝ) : ℂ)) =
      Matrix.diagonal (fun j => (Real.exp (-T*γ j) : ℂ))+δ • (1 : Matrix J J ℂ) := by
      ext i j
      by_cases hij : i=j <;> simp [Matrix.diagonal, hij]
    rw [hd]
    simp only [diagonalModel, complement, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    module
  rw [he]
  constructor
  · have hlow := frame_diagonal_mono U (fun j => (scalar_crossed_cap hT (γ:=γ j) (b:=b)).1)
    have hcomp : complement U ≤ (1+δ) • complement U := by
      simpa only [one_smul] using real_scalar_mono hR (by linarith : (1 : ℝ) ≤ 1+δ)
    exact add_le_add hlow hcomp
  · have hhi := frame_diagonal_mono U (fun j => (scalar_crossed_cap hT (γ:=γ j) (b:=b)).2)
    have hcomp : (1+δ) • complement U ≤ (2 : ℝ) • complement U :=
      real_scalar_mono hR (by linarith)
    have hd : Matrix.diagonal (fun j => ((2*Real.exp (-T*min (γ j) b) : ℝ) : ℂ)) =
      (2 : ℝ) • Matrix.diagonal (fun j => (Real.exp (-T*min (γ j) b) : ℂ)) := by
      ext i j
      by_cases hij : i=j <;> simp [Matrix.diagonal, hij]
    rw [hd] at hhi
    simpa only [diagonalModel, smul_add, Matrix.mul_smul, Matrix.smul_mul] using
      add_le_add hhi hcomp

/-- Any faithful witness sandwich passes to the capped exponential model with
fixed constants. The raw-rate cap is derived, never imposed on input rates. -/
theorem witness_floor_cap {A : Matrix H H ℂ} {U : Matrix H J ℂ}
    (hU : Uᴴ * U = 1) (γ : J → ℝ) {T b l u : ℝ}
    (hT : 0 ≤ T) (hb : 0 ≤ b) (hl : 0 < l) (hu : 0 < u)
    (hlo : l • diagonalModel U
      (Matrix.diagonal fun j => (Real.exp (-T * γ j) : ℂ)) ≤ A)
    (hhi : A ≤ u • diagonalModel U
      (Matrix.diagonal fun j => (Real.exp (-T * γ j) : ℂ))) :
    min l 1 • diagonalModel U
      (Matrix.diagonal fun j => (Real.exp (-T*min (γ j) b) : ℂ)) ≤
      A+Real.exp (-T*b) • (1 : Matrix H H ℂ) ∧
    A+Real.exp (-T*b) • (1 : Matrix H H ℂ) ≤
      (2*max u 1) • diagonalModel U
        (Matrix.diagonal fun j => (Real.exp (-T*min (γ j) b) : ℂ)) := by
  let D := diagonalModel U (Matrix.diagonal fun j => (Real.exp (-T*γ j) : ℂ))
  let F := Real.exp (-T*b) • (1 : Matrix H H ℂ)
  have hD : D.PosSemidef := (diagonalModel_posDef U hU _ (fun j => Real.exp_pos _)).posSemidef
  have hF : F.PosSemidef := Matrix.PosSemidef.one.smul (Real.exp_pos _).le
  have hm : 0 ≤ min l 1 := le_min hl.le (by norm_num)
  have hM : 0 ≤ max u 1 := (le_max_left u 1).trans' hu.le
  have hLo : min l 1 • (D+F) ≤ A+F := by
    simpa only [smul_add] using add_le_add
      ((real_scalar_mono hD (min_le_left l 1)).trans hlo)
      (by simpa only [one_smul] using real_scalar_mono hF (min_le_right l 1))
  have hHi : A+F ≤ max u 1 • (D+F) := by
    simpa only [smul_add] using add_le_add
      (hhi.trans (real_scalar_mono hD (le_max_left u 1)))
      (by simpa only [one_smul] using real_scalar_mono hF (le_max_right u 1))
  have hc := model_floor_cap U hU γ hT hb
  constructor
  · exact (real_scale_mono hm hc.1).trans hLo
  · simpa only [smul_smul, mul_comm (max u 1) 2] using
      hHi.trans (real_scale_mono hM hc.2)


/-- Directly normalize the reviewed actual source witness sandwich. -/
theorem physicalReference_model_sandwich {S τ : Matrix H H ℂ}
    {U₀ : Matrix H J ℂ} {U₁ : Matrix H J₁ ℂ}
    {d₀ : J → ℝ} {d₁ : J₁ → ℝ} {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hS : S.IsHermitian) (hSS : S * S = τ)
    (hτ : τ.PosDef) (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ) (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (hd₀ : ∀ j, 0 ≤ d₀ j ∧ d₀ j ≤ 1)
    (hd₁ : ∀ j, 0 ≤ d₁ j ∧ d₁ j ≤ m / 2) :
    lowerConstant m M • diagonalModel U₀ (Matrix.diagonal fun j => (d₀ j : ℂ)) ≤
      S*referenceEffect (S*U₀) (S*U₁) d₀ d₁*S ∧
    S*referenceEffect (S*U₀) (S*U₁) d₀ d₁*S ≤
      upperConstant m M • diagonalModel U₀ (Matrix.diagonal fun j => (d₀ j : ℂ)) := by
  have hs := physicalReference_sandwich hm hM hS hSS hτ hU₀ hU₁
    hcompat hfloor hceil hd₀ hd₁
  let Q := 2*(m/2)+2*(M/m)+1
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨?_, hs.2⟩
  have h0 : (m/2) • diagonalModel U₀ (Matrix.diagonal fun j => (d₀ j : ℂ)) ≤
      Q • (S*referenceEffect (S*U₀) (S*U₁) d₀ d₁*S) := hs.1
  have h := real_scale_mono (inv_nonneg.mpr hQ.le) h0
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hQ.ne', one_smul] at h
  change ((m/2)/Q) • diagonalModel U₀ (Matrix.diagonal fun j => (d₀ j : ℂ)) ≤ _
  simpa only [div_eq_mul_inv, mul_comm] using h

/-- The actual noisy output source witness is uniformly comparable to a fixed
capped-exponent model. The two preparation matrices may be noncommuting and
have arbitrary source-admissible PSD trace-one shapes. Active frames are
rectangular complex isometries with tau-weighted compatibility; all unused
helper directions remain in `diagonalModel`.

This finite-time statement assumes only the eventual scalar smallness required
by the already reviewed physical witness; positivity of all raw rates supplies
that smallness without any raw-rate cap. -/
theorem physical_capped_sandwich {V : Matrix (Fin 2) (Fin 2) ℂ}
    {S τ : Matrix H H ℂ} {U₀ : Matrix H J ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J → ℝ) (γ₁ : J₁ → ℝ) {α β κ K m M : ℝ}
    (hV : IsUnit V) (hα : 0 < α) (hβ : 0 < β) (_hαβ : α ≤ β)
    (hκ : 0 < κ) (hK : 0 < K) (hm : 0 < m) (hM : 0 < M)
    (hS : S.IsHermitian) (hSS : S * S = τ) (hτ : τ.PosDef)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1) (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ) (hceil : τ ≤ M • (1 : Matrix H H ℂ)) :
    ∃ L : ℝ, 0 < L ∧ ∃ U : ℝ, 0 < U ∧
      ∀ (T : ℝ) (σ₀ σ₁ : Matrix (Fin 2) (Fin 2) ℂ),
      0 ≤ T →
      (∀ j, 0 ≤ Real.exp (-T*γ₀ j) ∧ Real.exp (-T*γ₀ j) ≤ min 1 (m/2)) →
      (∀ j, 0 ≤ Real.exp (-T*γ₁ j) ∧ Real.exp (-T*γ₁ j) ≤ min 1 (m/2)) →
      Real.exp (-T*α) ≤ 1/2 → Real.exp (-T*β) ≤ 1/2 →
      σ₀.PosSemidef → σ₁.PosSemidef → trace σ₀=1 → trace σ₁=1 →
      (κ*Real.exp (-T*α)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ →
      (κ*Real.exp (-T*β)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ →
      ‖σ₀-purePreparation V 0‖ ≤ K*Real.exp (-T*α) →
      ‖σ₁-purePreparation V 1‖ ≤ K*Real.exp (-T*β) →
      let A₀ := S*referenceEffect (S*U₀) (S*U₁)
        (fun j => Real.exp (-T*γ₀ j)) (fun j => Real.exp (-T*γ₁ j))*S
      let A₁ := τ-A₀
      let B := frame V*blockState
        (diagonalModel U₀ (Matrix.diagonal fun j => (Real.exp (-T*min (γ₀ j) β) : ℂ)))
        (diagonalModel U₁ (Matrix.diagonal fun j => (Real.exp (-T*min (γ₁ j) α) : ℂ)))*
          (frame V)ᴴ
      L • B ≤ preparedOutput σ₀ σ₁ A₀ A₁ ∧ preparedOutput σ₀ σ₁ A₀ A₁ ≤ U • B := by
  obtain ⟨L₀, hL₀, U₀', hU₀', hcross⟩ :=
    uniform_crossedFloor hV hκ hK hm hM hfloor hceil
  have hconst := constants_pos hm hM.le
  let l := min (lowerConstant m M) 1
  let u := 2*max (upperConstant m M) 1
  have hl : 0 < l := lt_min hconst.1 (by norm_num)
  have hu : 0 < u := by dsimp [u]; positivity
  refine ⟨L₀*l, mul_pos hL₀ hl, U₀'*u, mul_pos hU₀' hu, ?_⟩
  intro T σ₀ σ₁ hT hd₀ hd₁ hαsmall hβsmall hσ₀ hσ₁ ht₀ ht₁ hf₀ hf₁ hn₀ hn₁
  let d₀ := fun j => Real.exp (-T*γ₀ j)
  let d₁ := fun j => Real.exp (-T*γ₁ j)
  let A₀ := S*referenceEffect (S*U₀) (S*U₁) d₀ d₁*S
  let A₁ := τ-A₀
  have hc' : U₁ᴴ*τ*U₀=0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hτ.isHermitian.eq, Matrix.conjTranspose_zero, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose hcompat
  have h₀ := physicalReference_model_sandwich hm hM.le hS hSS hτ hU₀ hU₁
    hcompat hfloor hceil (fun j => ⟨(hd₀ j).1, (hd₀ j).2.trans (min_le_left _ _)⟩)
      (fun j => ⟨(hd₁ j).1, (hd₁ j).2.trans (min_le_right _ _)⟩)
  have h₁' := physicalReference_model_sandwich hm hM.le hS hSS hτ hU₁ hU₀
    hc' hfloor hceil (fun j => ⟨(hd₁ j).1, (hd₁ j).2.trans (min_le_left _ _)⟩)
      (fun j => ⟨(hd₀ j).1, (hd₀ j).2.trans (min_le_right _ _)⟩)
  have hswap : A₁ = S*referenceEffect (S*U₁) (S*U₀) d₁ d₀*S :=
    physicalReference_swap hS hSS hτ hU₀ hU₁ d₀ d₁
  have h₁ : lowerConstant m M • diagonalModel U₁ (Matrix.diagonal fun j => (d₁ j : ℂ)) ≤ A₁ ∧
      A₁ ≤ upperConstant m M • diagonalModel U₁ (Matrix.diagonal fun j => (d₁ j : ℂ)) := by
    rw [hswap]; exact h₁'
  have hA₀ : A₀.PosSemidef := ((diagonalModel_posDef U₀ hU₀ d₀
    (fun j => Real.exp_pos _)).posSemidef.smul hconst.1.le).nonneg.trans h₀.1 |>.posSemidef
  have hA₁ : A₁.PosSemidef := ((diagonalModel_posDef U₁ hU₁ d₁
    (fun j => Real.exp_pos _)).posSemidef.smul hconst.1.le).nonneg.trans h₁.1 |>.posSemidef
  have hmarg : A₀+A₁=τ := by dsimp [A₁]; abel
  have hC := hcross A₀ A₁ σ₀ σ₁ (Real.exp (-T*α)) (Real.exp (-T*β))
    hA₀ hA₁ hmarg hσ₀ hσ₁ (Real.exp_pos _).le (Real.exp_pos _).le
    hαsmall hβsmall hf₀ hf₁ hn₀ hn₁
  have hcap₀ := witness_floor_cap hU₀ γ₀ hT hβ.le hconst.1 hconst.2 h₀.1 h₀.2
  have hcap₁ := witness_floor_cap hU₁ γ₁ hT hα.le hconst.1 hconst.2 h₁.1 h₁.2
  have hloB := block_mono hcap₀.1 hcap₁.1
  have hhiB := block_mono hcap₀.2 hcap₁.2
  rw [block_smul] at hloB hhiB
  have hlo := matrix_congruence_mono hloB (frame V)
  have hhi := matrix_congruence_mono hhiB (frame V)
  simp only [Matrix.mul_smul, Matrix.smul_mul] at hlo hhi
  constructor
  · simpa only [smul_smul] using (real_scale_mono hL₀.le hlo).trans hC.1
  · simpa only [smul_smul] using hC.2.trans (real_scale_mono hU₀'.le hhi)


/-- The literal block zero in (41.10), with arbitrary fixed raw rates. -/
def actualReference₀ (S : Matrix H H ℂ) (U₀ : Matrix H J ℂ) (U₁ : Matrix H J₁ ℂ)
    (γ₀ : J → ℝ) (γ₁ : J₁ → ℝ) (T : ℝ) : Matrix H H ℂ :=
  S*referenceEffect (S*U₀) (S*U₁)
    (fun j => Real.exp (-T*γ₀ j)) (fun j => Real.exp (-T*γ₁ j))*S

/-- The target has fixed active frames, crossed capped exponents, and identity
on every unused ordinary orthogonal direction. -/
def cappedOutputModel (V : Matrix (Fin 2) (Fin 2) ℂ)
    (U₀ : Matrix H J ℂ) (U₁ : Matrix H J₁ ℂ)
    (γ₀ : J → ℝ) (γ₁ : J₁ → ℝ) (α β T : ℝ) : Matrix (H ⊕ H) (H ⊕ H) ℂ :=
  frame V*blockState
    (diagonalModel U₀ (Matrix.diagonal fun j => (Real.exp (-T*min (γ₀ j) β) : ℂ)))
    (diagonalModel U₁ (Matrix.diagonal fun j => (Real.exp (-T*min (γ₁ j) α) : ℂ)))*
      (frame V)ᴴ

/-- Native physical output order for arbitrary source-admissible noisy
preparations. Positive raw rates discharge all witness-smallness conditions;
no bounded-rate assumption, depolarization, logarithmic identity or commutation
is used. The comparison constants are chosen before T. -/
theorem physical_capped_eventually {V : Matrix (Fin 2) (Fin 2) ℂ}
    {S τ : Matrix H H ℂ} {U₀ : Matrix H J ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J → ℝ) (γ₁ : J₁ → ℝ) (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j)
    (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {α β κ K m M : ℝ}
    (hV : IsUnit V) (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≤ β)
    (hκ : 0 < κ) (hK : 0 < K) (hm : 0 < m) (hM : 0 < M)
    (hS : S.IsHermitian) (hSS : S * S = τ) (hτ : τ.PosDef)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1) (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ) (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (hnoise : ∀ᶠ T : ℝ in atTop,
      (σ₀ T).PosSemidef ∧ (σ₁ T).PosSemidef ∧ trace (σ₀ T) = 1 ∧ trace (σ₁ T) = 1 ∧
      (κ * Real.exp (-T * α)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ T ∧
      (κ * Real.exp (-T * β)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ T ∧
      ‖σ₀ T - purePreparation V 0‖ ≤ K * Real.exp (-T * α) ∧
      ‖σ₁ T - purePreparation V 1‖ ≤ K * Real.exp (-T * β)) :
    ∃ L : ℝ, 0 < L ∧ ∃ U : ℝ, 0 < U ∧
      ∀ᶠ T : ℝ in atTop,
      let A₀ := actualReference₀ S U₀ U₁ γ₀ γ₁ T
      let A₁ := τ-A₀
      let B := cappedOutputModel V U₀ U₁ γ₀ γ₁ α β T
      L • B ≤ preparedOutput (σ₀ T) (σ₁ T) A₀ A₁ ∧
        preparedOutput (σ₀ T) (σ₁ T) A₀ A₁ ≤ U • B := by
  obtain ⟨L, hL, U, hU, hpoint⟩ := physical_capped_sandwich γ₀ γ₁ hV hα hβ hαβ
    hκ hK hm hM hS hSS hτ hU₀ hU₁ hcompat hfloor hceil
  refine ⟨L, hL, U, hU, ?_⟩
  have hsmall : 0 < min 1 (m/2) := lt_min (by norm_num) (by positivity)
  have hd₀ := eventually_exponential_small γ₀ hγ₀ hsmall
  have hd₁ := eventually_exponential_small γ₁ hγ₁ hsmall
  have ha := eventually_exponential_small (fun _ : Unit => α) (fun _ => hα)
    (show (0 : ℝ) < 1/2 by norm_num)
  have hb := eventually_exponential_small (fun _ : Unit => β) (fun _ => hβ)
    (show (0 : ℝ) < 1/2 by norm_num)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hd₀, hd₁, ha, hb, hnoise] with T hT hd₀ hd₁ ha hb hn
  exact hpoint T (σ₀ T) (σ₁ T) hT
    (fun j => ⟨(Real.exp_pos _).le, hd₀ j⟩)
    (fun j => ⟨(Real.exp_pos _).le, hd₁ j⟩) (ha ()) (hb ())
    hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2.1
    hn.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2


end C149.DRE41.NoisyOutputOrder
