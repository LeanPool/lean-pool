/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41NoisyPreparationOrder
public import LeanPool.C149.C149.CQPullback

/-!
# Crossed floors for noisy output

Compare the noisy output with the fixed qubit frame applied to the
helper blocks and crossed identity floors.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

namespace C149.DRE41.NoisyOutputOrder
variable {H J : Type*} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]

private def coordinateEquiv : (H ⊕ H) ≃ Fin 2 × H where
  toFun := coordinate
  invFun p := if p.1=0 then Sum.inl p.2 else Sum.inr p.2
  left_inv i := by cases i <;> simp [coordinate]
  right_inv p := by rcases p with ⟨i,x⟩; fin_cases i <;> simp [coordinate]

omit [DecidableEq H] in
private theorem lift_mul (σ ρ : Matrix (Fin 2) (Fin 2) ℂ) (A B : Matrix H H ℂ) :
    lift σ A*lift ρ B = lift (σ*ρ) (A*B) := by
  change (σ ⊗ₖ A).submatrix coordinateEquiv coordinateEquiv *
    (ρ ⊗ₖ B).submatrix coordinateEquiv coordinateEquiv = _
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]
  rfl

omit [Fintype H] [DecidableEq H] in
private theorem lift_star (σ : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix H H ℂ) :
    (lift σ A)ᴴ = lift σᴴ Aᴴ := by
  simp [lift, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

/-- The fixed qubit frame lifted to helper coordinates. -/
def frame (V : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (H ⊕ H) (H ⊕ H) ℂ := lift V 1

private theorem frame_congruence_lift (V σ : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix H H ℂ) : frame V*lift σ A*(frame V)ᴴ = lift (V*σ*Vᴴ) A := by
  simp only [frame, lift_star, Matrix.conjTranspose_one, lift_mul, Matrix.one_mul,
    Matrix.mul_one]

/-- The diagonal projector onto a qubit label. -/
def labelProjector (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun j => if j=i then 1 else 0

/-- The literal pure preparations given by the two columns of V. -/
def purePreparation (V : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ := V*labelProjector i*Vᴴ

theorem purePreparation_posSemidef (V : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    (purePreparation V i).PosSemidef := by
  exact (Matrix.PosSemidef.diagonal (fun j => by
    split_ifs <;> norm_num)).mul_mul_conjTranspose_same V

omit [Fintype H] [DecidableEq H] in
private theorem lift_one (A : Matrix H H ℂ) :
    lift (1 : Matrix (Fin 2) (Fin 2) ℂ) A = Matrix.fromBlocks A 0 0 A := by
  ext i j
  cases i <;> cases j <;> simp [lift, coordinate, Matrix.kroneckerMap_apply]

omit [Fintype H] [DecidableEq H] in
private theorem lift_labels (A B : Matrix H H ℂ) :
    lift (labelProjector 0) A+lift (labelProjector 1) B =
      C149.DRE41.PhysicalWitness.blockState A B := by
  ext i j
  cases i <;> cases j <;>
    simp [lift, coordinate, labelProjector, Matrix.kroneckerMap_apply,
      C149.DRE41.PhysicalWitness.blockState]

/-- The pure-output term is the actual fixed congruence in native (41.7). -/
theorem preparedOutput_pure (V : Matrix (Fin 2) (Fin 2) ℂ) (A B : Matrix H H ℂ) :
    preparedOutput (purePreparation V 0) (purePreparation V 1) A B =
      frame V*C149.DRE41.PhysicalWitness.blockState A B*(frame V)ᴴ := by
  rw [← lift_labels]
  simp only [Matrix.mul_add, Matrix.add_mul, frame_congruence_lift,
    preparedOutput, purePreparation]

omit [Fintype H] [DecidableEq H] in
theorem block_posSemidef {A B : Matrix H H ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (C149.DRE41.PhysicalWitness.blockState A B).PosSemidef := by
  rw [← lift_labels]
  exact (lift_posSemidef (Matrix.PosSemidef.diagonal (fun j => by
    split_ifs <;> norm_num)) hA).add
      (lift_posSemidef (Matrix.PosSemidef.diagonal (fun j => by
        split_ifs <;> norm_num)) hB)

omit [Fintype H] [DecidableEq H] in
theorem block_mono {A B C D : Matrix H H ℂ} (hAC : A ≤ C) (hBD : B ≤ D) :
    C149.DRE41.PhysicalWitness.blockState A B ≤
      C149.DRE41.PhysicalWitness.blockState C D := by
  have h := block_posSemidef hAC hBD
  change (C149.DRE41.PhysicalWitness.blockState C D-
    C149.DRE41.PhysicalWitness.blockState A B).PosSemidef
  convert h using 1
  ext i j
  cases i <;> cases j <;> simp [C149.DRE41.PhysicalWitness.blockState]

omit [Fintype H] [DecidableEq H] in
theorem block_smul (r : ℝ) (A B : Matrix H H ℂ) :
    C149.DRE41.PhysicalWitness.blockState (r • A) (r • B) =
      r • C149.DRE41.PhysicalWitness.blockState A B := by
  ext i j
  cases i <;> cases j <;> simp [C149.DRE41.PhysicalWitness.blockState]

/-- Explicit constants are fixed before reference eigenvalues or rates vary. -/
theorem qubitFrame_bounds (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : IsUnit V) :
    ∃ l : ℝ, 0 < l ∧ ∃ u : ℝ, 0 < u ∧
      l • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ V*Vᴴ ∧
      V*Vᴴ ≤ u • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hp : (V*Vᴴ).PosDef :=
    (Matrix.posSemidef_self_mul_conjTranspose V).posDef_iff_isUnit.mpr
      (hV.mul ((Matrix.isUnit_conjTranspose V).mpr hV))
  obtain ⟨l, hl, hlo⟩ := (CFC.exists_pos_algebraMap_le_iff (V*Vᴴ)
    hp.isHermitian.isSelfAdjoint).mpr (fun x hx => hp.isStrictlyPositive.spectrum_pos hx)
  refine ⟨l, hl, ‖V*Vᴴ‖+1, by positivity, ?_, ?_⟩
  · simpa only [Algebra.algebraMap_eq_smul_one] using hlo
  · have hh := hp.isHermitian.isSelfAdjoint.le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one] at hh
    exact hh.trans (real_scalar_mono Matrix.PosSemidef.one (by linarith))

/-- The pure frame plus identity-lifted noise is comparable to the same
fixed frame applied after adding the shared noise to both helper blocks. -/
theorem sharedNoise_comparable {V : Matrix (Fin 2) (Fin 2) ℂ} {l u : ℝ}
    (hl : 0 < l) (hu : 0 < u)
    (hlo : l • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ V * Vᴴ)
    (hhi : V * Vᴴ ≤ u • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    {A₀ A₁ Z : Matrix H H ℂ} (hA₀ : A₀.PosSemidef) (hA₁ : A₁.PosSemidef)
    (hZ : Z.PosSemidef) :
    Comparable
      (preparedOutput (purePreparation V 0) (purePreparation V 1) A₀ A₁+lift 1 Z)
      (frame V*C149.DRE41.PhysicalWitness.blockState (A₀+Z) (A₁+Z)*(frame V)ᴴ) := by
  have hP := (lift_posSemidef (purePreparation_posSemidef V 0) hA₀).add
    (lift_posSemidef (purePreparation_posSemidef V 1) hA₁)
  have hN : Comparable (lift (1 : Matrix (Fin 2) (Fin 2) ℂ) Z) (lift (V*Vᴴ) Z) := by
    refine ⟨l, hl, u, hu, ?_, ?_⟩
    · simpa only [lift_left_smul] using lift_left_mono hlo hZ
    · simpa only [lift_left_smul] using lift_left_mono hhi hZ
  have hc := comparable_add hP (lift_posSemidef Matrix.PosSemidef.one hZ)
    (comparable_refl _) hN
  have he : frame V*C149.DRE41.PhysicalWitness.blockState (A₀+Z) (A₁+Z)*(frame V)ᴴ =
      preparedOutput (purePreparation V 0) (purePreparation V 1) A₀ A₁+lift (V*Vᴴ) Z := by
    have hb : C149.DRE41.PhysicalWitness.blockState (A₀+Z) (A₁+Z) =
      C149.DRE41.PhysicalWitness.blockState A₀ A₁+lift 1 Z := by
      rw [lift_one]
      ext i j
      cases i <;> cases j <;> simp [C149.DRE41.PhysicalWitness.blockState]
    rw [hb, Matrix.mul_add, Matrix.add_mul, ← preparedOutput_pure,
      frame_congruence_lift, Matrix.mul_one]
  rwa [he]

omit [Fintype H] [DecidableEq H] in
/-- Exact marginal arithmetic gives the native crossed floor orientation. -/
theorem crossedFloor_blocks {A₀ A₁ τ : Matrix H H ℂ} {δ₀ δ₁ : ℝ}
    (hA₀ : A₀.PosSemidef) (hA₁ : A₁.PosSemidef)
    (hmarg : A₀ + A₁ = τ) (hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 ≤ δ₁)
    (hδ₀hi : δ₀ ≤ 1 / 2) (hδ₁hi : δ₁ ≤ 1 / 2) :
    (1/2 : ℝ) • C149.DRE41.PhysicalWitness.blockState
      (A₀+δ₁ • τ) (A₁+δ₀ • τ) ≤
      C149.DRE41.PhysicalWitness.blockState
        (A₀+(δ₀ • A₀+δ₁ • A₁)) (A₁+(δ₀ • A₀+δ₁ • A₁)) ∧
    C149.DRE41.PhysicalWitness.blockState
        (A₀+(δ₀ • A₀+δ₁ • A₁)) (A₁+(δ₀ • A₀+δ₁ • A₁)) ≤
      (2 : ℝ) • C149.DRE41.PhysicalWitness.blockState
        (A₀+δ₁ • τ) (A₁+δ₀ • τ) := by
  have low (A B : Matrix H H ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
      (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hth : t ≤ 1/2) :
      (1/2 : ℝ) • (A+t • (A+B)) ≤ A+(s • A+t • B) := by
    have hc := (hA.smul (by linarith : 0 ≤ 1/2+s-t/2)).add
      (hB.smul (by linarith : 0 ≤ t/2))
    change (A+(s • A+t • B)-(1/2 : ℝ) • (A+t • (A+B))).PosSemidef
    convert hc using 1
    module
  have high (A B : Matrix H H ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
      (s t : ℝ) (hs : s ≤ 1/2) (ht : 0 ≤ t) :
      A+(s • A+t • B) ≤ (2 : ℝ) • (A+t • (A+B)) := by
    have hc := (hA.smul (by linarith : 0 ≤ 1+2*t-s)).add (hB.smul ht)
    change ((2 : ℝ) • (A+t • (A+B))-(A+(s • A+t • B))).PosSemidef
    convert hc using 1
    module
  constructor
  · rw [← block_smul]
    apply block_mono
    · simpa only [hmarg] using low A₀ A₁ hA₀ hA₁ δ₀ δ₁ hδ₀ hδ₁ hδ₁hi
    · simpa only [add_comm A₁ A₀, hmarg, add_comm (δ₁ • A₁) (δ₀ • A₀)] using
        low A₁ A₀ hA₁ hA₀ δ₁ δ₀ hδ₁ hδ₀ hδ₀hi
  · rw [← block_smul]
    apply block_mono
    · simpa only [hmarg] using high A₀ A₁ hA₀ hA₁ δ₀ δ₁ hδ₀hi hδ₁
    · simpa only [add_comm A₁ A₀, hmarg, add_comm (δ₁ • A₁) (δ₀ • A₀)] using
        high A₁ A₀ hA₁ hA₀ δ₁ δ₀ hδ₁hi hδ₀


omit [Fintype H] in
/-- Fixed helper bounds replace helper floors by scalar identity floors. -/
theorem helperFloor_blocks {A₀ A₁ τ : Matrix H H ℂ} {δ₀ δ₁ m M : ℝ}
    (hA₀ : A₀.PosSemidef) (hA₁ : A₁.PosSemidef)
    (hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 ≤ δ₁)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ)
    (hceil : τ ≤ M • (1 : Matrix H H ℂ)) :
    min 1 m • C149.DRE41.PhysicalWitness.blockState
      (A₀+δ₁ • 1) (A₁+δ₀ • 1) ≤
      C149.DRE41.PhysicalWitness.blockState (A₀+δ₁ • τ) (A₁+δ₀ • τ) ∧
    C149.DRE41.PhysicalWitness.blockState (A₀+δ₁ • τ) (A₁+δ₀ • τ) ≤
      max 1 M • C149.DRE41.PhysicalWitness.blockState
        (A₀+δ₁ • 1) (A₁+δ₀ • 1) := by
  have low (A : Matrix H H ℂ) (hA : A.PosSemidef) (d : ℝ) (hd : 0 ≤ d) :
      min 1 m • (A+d • 1) ≤ A+d • τ := by
    have hs := real_scalar_mono hA (min_le_left 1 m)
    have hi := (real_scalar_mono Matrix.PosSemidef.one (min_le_right 1 m)).trans hfloor
    simpa only [smul_add, smul_smul, one_smul, mul_comm d (min 1 m)] using
      add_le_add hs (real_scale_mono hd hi)
  have high (A : Matrix H H ℂ) (hA : A.PosSemidef) (d : ℝ) (hd : 0 ≤ d) :
      A+d • τ ≤ max 1 M • (A+d • 1) := by
    have hs := real_scalar_mono hA (le_max_left 1 M)
    have hi := hceil.trans (real_scalar_mono Matrix.PosSemidef.one (le_max_right 1 M))
    simpa only [smul_add, smul_smul, one_smul, mul_comm d (max 1 M)] using
      add_le_add hs (real_scale_mono hd hi)
  constructor
  · rw [← block_smul]
    exact block_mono (low A₀ hA₀ δ₁ hδ₁) (low A₁ hA₁ δ₀ hδ₀)
  · rw [← block_smul]
    exact block_mono (high A₀ hA₀ δ₁ hδ₁) (high A₁ hA₁ δ₀ hδ₀)

private theorem sharedNoise_bounds {V : Matrix (Fin 2) (Fin 2) ℂ} {l u : ℝ}
    (hlo : l • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ V * Vᴴ)
    (hhi : V * Vᴴ ≤ u • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    {A₀ A₁ Z : Matrix H H ℂ} (hA₀ : A₀.PosSemidef) (hA₁ : A₁.PosSemidef)
    (hZ : Z.PosSemidef) :
    min 1 l • (preparedOutput (purePreparation V 0) (purePreparation V 1) A₀ A₁+lift 1 Z) ≤
      frame V*C149.DRE41.PhysicalWitness.blockState (A₀+Z) (A₁+Z)*(frame V)ᴴ ∧
    frame V*C149.DRE41.PhysicalWitness.blockState (A₀+Z) (A₁+Z)*(frame V)ᴴ ≤
      max 1 u • (preparedOutput (purePreparation V 0) (purePreparation V 1) A₀ A₁+lift 1 Z) := by
  have hP := (lift_posSemidef (purePreparation_posSemidef V 0) hA₀).add
    (lift_posSemidef (purePreparation_posSemidef V 1) hA₁)
  have hloN : l • lift (1 : Matrix (Fin 2) (Fin 2) ℂ) Z ≤ lift (V*Vᴴ) Z := by
    simpa only [lift_left_smul] using lift_left_mono hlo hZ
  have hhiN : lift (V*Vᴴ) Z ≤ u • lift (1 : Matrix (Fin 2) (Fin 2) ℂ) Z := by
    simpa only [lift_left_smul] using lift_left_mono hhi hZ
  have hN := lift_posSemidef Matrix.PosSemidef.one hZ
  have he : frame V*C149.DRE41.PhysicalWitness.blockState (A₀+Z) (A₁+Z)*(frame V)ᴴ =
      preparedOutput (purePreparation V 0) (purePreparation V 1) A₀ A₁+lift (V*Vᴴ) Z := by
    have hb : C149.DRE41.PhysicalWitness.blockState (A₀+Z) (A₁+Z) =
      C149.DRE41.PhysicalWitness.blockState A₀ A₁+lift 1 Z := by
      rw [lift_one]
      ext i j
      cases i <;> cases j <;> simp [C149.DRE41.PhysicalWitness.blockState]
    rw [hb, Matrix.mul_add, Matrix.add_mul, ← preparedOutput_pure,
      frame_congruence_lift, Matrix.mul_one]
  rw [he]
  constructor
  · have hpLo : min 1 l • preparedOutput (purePreparation V 0) (purePreparation V 1) A₀ A₁ ≤
        preparedOutput (purePreparation V 0) (purePreparation V 1) A₀ A₁ := by
      simpa only [one_smul, preparedOutput] using real_scalar_mono hP (min_le_left (1 : ℝ) l)
    have hnLo : min 1 l • lift (1 : Matrix (Fin 2) (Fin 2) ℂ) Z ≤ lift (V*Vᴴ) Z :=
      (real_scalar_mono hN (min_le_right (1 : ℝ) l)).trans hloN
    simpa only [smul_add] using add_le_add hpLo hnLo
  · have hpHi : preparedOutput (purePreparation V 0) (purePreparation V 1) A₀ A₁ ≤
        max 1 u • preparedOutput (purePreparation V 0) (purePreparation V 1) A₀ A₁ := by
      simpa only [one_smul, preparedOutput] using real_scalar_mono hP (le_max_left (1 : ℝ) u)
    have hnHi : lift (V*Vᴴ) Z ≤ max 1 u • lift (1 : Matrix (Fin 2) (Fin 2) ℂ) Z :=
      hhiN.trans (real_scalar_mono hN (le_max_right (1 : ℝ) u))
    simpa only [smul_add] using add_le_add hpHi hnHi

/-- The constants are independent of every actual reference block and its
smallest eigenvalues. The floors are crossed exactly as native (41.7). -/
theorem uniform_crossedFloor {V : Matrix (Fin 2) (Fin 2) ℂ} {τ : Matrix H H ℂ}
    {κ K m M : ℝ} (hV : IsUnit V) (hκ : 0 < κ) (hK : 0 < K)
    (hm : 0 < m) (hM : 0 < M)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ)
    (hceil : τ ≤ M • (1 : Matrix H H ℂ)) :
    ∃ L : ℝ, 0 < L ∧ ∃ U : ℝ, 0 < U ∧
      ∀ (A₀ A₁ : Matrix H H ℂ) (σ₀ σ₁ : Matrix (Fin 2) (Fin 2) ℂ) (δ₀ δ₁ : ℝ),
      A₀.PosSemidef → A₁.PosSemidef → A₀+A₁=τ →
      σ₀.PosSemidef → σ₁.PosSemidef →
      0 ≤ δ₀ → 0 ≤ δ₁ → δ₀ ≤ 1/2 → δ₁ ≤ 1/2 →
      (κ*δ₀) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ →
      (κ*δ₁) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ →
      ‖σ₀-purePreparation V 0‖ ≤ K*δ₀ →
      ‖σ₁-purePreparation V 1‖ ≤ K*δ₁ →
      L • (frame V*C149.DRE41.PhysicalWitness.blockState
        (A₀+δ₁ • 1) (A₁+δ₀ • 1)*(frame V)ᴴ) ≤ preparedOutput σ₀ σ₁ A₀ A₁ ∧
      preparedOutput σ₀ σ₁ A₀ A₁ ≤ U • (frame V*C149.DRE41.PhysicalWitness.blockState
        (A₀+δ₁ • 1) (A₁+δ₀ • 1)*(frame V)ᴴ) := by
  obtain ⟨l, hl, u, hu, hlo, hhi⟩ := qubitFrame_bounds V hV
  let p := κ/(κ+K+1)
  let q := 1+K
  let s := min 1 l
  let t := max 1 u
  let f := min 1 m
  let g := max 1 M
  have hp : 0 < p := by dsimp [p]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hs : 0 < s := lt_min (by norm_num) hl
  have ht : 0 < t := lt_max_of_lt_left (by norm_num)
  have hf : 0 < f := lt_min (by norm_num) hm
  have hg : 0 < g := lt_max_of_lt_right hM
  refine ⟨p*(f/2)/t, by positivity, 2*q*g/s, by positivity, ?_⟩
  intro A₀ A₁ σ₀ σ₁ δ₀ δ₁ hA₀ hA₁ hmarg hσ₀ hσ₁ hδ₀ hδ₁ hd₀ hd₁ hf₀ hf₁ hn₀ hn₁
  let R := frame V*C149.DRE41.PhysicalWitness.blockState
    (A₀+δ₁ • 1) (A₁+δ₀ • 1)*(frame V)ᴴ
  let F := frame V*C149.DRE41.PhysicalWitness.blockState
    (A₀+δ₁ • τ) (A₁+δ₀ • τ)*(frame V)ᴴ
  let D := frame V*C149.DRE41.PhysicalWitness.blockState
    (A₀+(δ₀ • A₀+δ₁ • A₁)) (A₁+(δ₀ • A₀+δ₁ • A₁))*(frame V)ᴴ
  let W := preparedOutput (purePreparation V 0) (purePreparation V 1) A₀ A₁+
    lift 1 (δ₀ • A₀+δ₁ • A₁)
  have hpq := preparedOutput_sandwich (purePreparation_posSemidef V 0)
    (purePreparation_posSemidef V 1) hσ₀ hσ₁ hA₀ hA₁ hδ₀ hδ₁ hκ hK hf₀ hf₁ hn₀ hn₁
  have hst := sharedNoise_bounds hlo hhi hA₀ hA₁
    ((hA₀.smul hδ₀).add (hA₁.smul hδ₁))
  have hcf := crossedFloor_blocks hA₀ hA₁ hmarg hδ₀ hδ₁ hd₀ hd₁
  have hfg := helperFloor_blocks hA₀ hA₁ hδ₀ hδ₁ hfloor hceil
  have hRF : f • R ≤ F := by
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using matrix_congruence_mono hfg.1 (frame V)
  have hFR : F ≤ g • R := by
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using matrix_congruence_mono hfg.2 (frame V)
  have hFD : (1/2 : ℝ) • F ≤ D := by
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using matrix_congruence_mono hcf.1 (frame V)
  have hDF : D ≤ (2 : ℝ) • F := by
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using matrix_congruence_mono hcf.2 (frame V)
  have hDW : D ≤ t • W := hst.2
  have hWD : s • W ≤ D := hst.1
  have hRD : (f/2) • R ≤ D := by
    simpa only [smul_smul, one_div, div_eq_mul_inv, mul_comm, one_mul] using
      (real_scale_mono (by norm_num : (0 : ℝ) ≤ 1/2) hRF).trans hFD
  have hDR : D ≤ (2*g) • R := by
    simpa only [smul_smul] using hDF.trans (real_scale_mono (by norm_num : (0 : ℝ) ≤ 2) hFR)
  constructor
  · have h := real_scale_mono (div_nonneg hp.le ht.le) (hRD.trans hDW)
    have he : (p/t)*t=p := div_mul_cancel₀ p ht.ne'
    have he' : (p/t)*(f/2)=p*(f/2)/t := by ring
    rw [smul_smul, smul_smul, he, he'] at h
    exact h.trans hpq.1
  · have h := real_scale_mono (div_nonneg hq.le hs.le) (hWD.trans hDR)
    have he : (q/s)*s=q := div_mul_cancel₀ q hs.ne'
    have he' : (q/s)*(2*g)=2*q*g/s := by ring
    rw [smul_smul, smul_smul, he, he'] at h
    exact hpq.2.trans h

/-- Pure source qubit columns, with the native overlap c. -/
def canonicalQubitFrame (c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, (c : ℂ); 0, (Real.sqrt (1-c^2) : ℂ)]

theorem canonicalQubitFrame_isUnit {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    IsUnit (canonicalQubitFrame c) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [isUnit_iff_ne_zero]
  have hs : 0 < Real.sqrt (1-c^2) := Real.sqrt_pos.mpr (by nlinarith)
  simpa [canonicalQubitFrame, Matrix.det_fin_two] using Complex.ofReal_ne_zero.mpr hs.ne'

omit [Fintype H] in
theorem canonical_frame_eq (c : ℝ) :
    frame (H:=H) (canonicalQubitFrame c) = C149.PhysicalHS.cqVectors c := by
  ext i j
  cases i <;> cases j <;>
    simp [frame, lift, canonicalQubitFrame, coordinate, Matrix.kroneckerMap_apply,
      C149.PhysicalHS.cqVectors, Matrix.one_apply, mul_ite]


end C149.DRE41.NoisyOutputOrder
