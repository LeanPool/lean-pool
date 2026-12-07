/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-! Private draft, initially written without compiler access. No sector theorem
is asserted by this file. The supervisor controls canonical adoption. -/

@[expose] public section

noncomputable section
open Matrix Finset

namespace C153.Cemetery

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Entrywise coercion of a real matrix to a complex matrix. -/
def complexify (A : Matrix α α ℝ) : Matrix α α ℂ := fun i j => (A i j : ℂ)

/-- The single-step matrix obtained by uniformizing the generator `G` at rate `Ω`. -/
def uniformized (G : Matrix α α ℝ) (Ω : ℝ) : Matrix α α ℝ :=
  1 + Ω⁻¹ • G

omit [Fintype α] [DecidableEq α] in
theorem exists_uniformization_rate [Finite α] (G : Matrix α α ℝ) :
    ∃ Ω : ℝ, 0 < Ω ∧ ∀ j, -G j j ≤ Ω := by
  let := Fintype.ofFinite α
  let Ω : ℝ := 1 + ∑ j : α, |G j j|
  have hsum : 0 ≤ ∑ j : α, |G j j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨Ω, by dsimp [Ω]; linarith, ?_⟩
  intro j
  have hj : |G j j| ≤ ∑ k : α, |G k k| :=
    Finset.single_le_sum (f := fun k : α => |G k k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hneg := neg_le_abs (G j j)
  dsimp [Ω]
  linarith

theorem uniformized_mem_colStochastic (G : Matrix α α ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ G i j)
    (hcol : ∀ j, ∑ i, G i j = 0)
    (Ω : ℝ) (hΩ : 0 < Ω) (hdiag : ∀ j, -G j j ≤ Ω) :
    uniformized G Ω ∈ Matrix.colStochastic ℝ α := by
  rw [Matrix.mem_colStochastic_iff_sum]
  constructor
  · intro i j
    by_cases hij : i = j
    · subst j
      have hs : 0 ≤ (Ω + G i i) / Ω :=
        div_nonneg (by linarith [hdiag i]) hΩ.le
      convert hs using 1
      simp only [uniformized, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, ite_true]
      field_simp [hΩ.ne']
    · simpa [uniformized, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, hij] using mul_nonneg (inv_nonneg.mpr hΩ.le) (hoff i j hij)
  · intro j
    simp [uniformized, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hcol]

/-- The stochastic power applied to the unnormalized all-ones vector. -/
def powOne (P : Matrix α α ℝ) (k : ℕ) : α → ℝ :=
  (P ^ k).mulVec (fun _ => 1)

theorem powOne_bounds (P : Matrix α α ℝ)
    (hP : P ∈ Matrix.colStochastic ℝ α) (k : ℕ) (i : α) :
    0 ≤ powOne P k i ∧ powOne P k i ≤ (Fintype.card α : ℝ) := by
  have hk := (Matrix.colStochastic ℝ α).pow_mem hP k
  constructor
  · exact Matrix.nonneg_mulVec_of_mem_colStochastic hk (fun _ => zero_le_one) i
  · change (∑ j, (P ^ k) i j * 1) ≤ (Fintype.card α : ℝ)
    calc
      _ ≤ ∑ _j : α, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        simpa using (Matrix.le_one_of_mem_colStochastic hk (i := j) (j := i))
      _ = _ := by simp

/-- A finite geometric resolvent; its zeroth term is the all-ones vector. -/
def finiteResolvent (P : Matrix α α ℝ) (r : ℝ) (K : ℕ) : α → ℝ :=
  ((∑ k ∈ Finset.range (K + 1), (r • P) ^ k) : Matrix α α ℝ).mulVec (fun _ => 1)

theorem finiteResolvent_eq_sum (P : Matrix α α ℝ) (r : ℝ) (K : ℕ) :
    finiteResolvent P r K =
      ∑ k ∈ Finset.range (K + 1), r ^ k • powOne P k := by
  simp [finiteResolvent, powOne, Matrix.sum_mulVec, smul_pow, Matrix.smul_mulVec]

theorem finiteResolvent_ge_one (P : Matrix α α ℝ)
    (hP : P ∈ Matrix.colStochastic ℝ α) (r : ℝ) (hr : 0 ≤ r)
    (K : ℕ) (i : α) : 1 ≤ finiteResolvent P r K i := by
  rw [finiteResolvent_eq_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hterm (k : ℕ) : 0 ≤ r ^ k * powOne P k i :=
    mul_nonneg (pow_nonneg hr k) (powOne_bounds P hP k i).1
  have h := Finset.single_le_sum (s := Finset.range (K + 1))
    (fun k _ => hterm k) (show 0 ∈ Finset.range (K + 1) by simp)
  simpa [powOne] using h

theorem finiteResolvent_telescope (P : Matrix α α ℝ) (r : ℝ) (K : ℕ) :
    finiteResolvent P r K - r • P.mulVec (finiteResolvent P r K) =
      (fun _ => 1) - r ^ (K + 1) • powOne P (K + 1) := by
  have h := congrArg (fun A : Matrix α α ℝ => A.mulVec (fun _ => 1))
    (mul_neg_geom_sum (r • P) (K + 1))
  simpa only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, smul_pow, finiteResolvent, powOne] using h

omit [DecidableEq α] in
theorem exists_truncation (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    ∃ K : ℕ, r ^ (K + 1) * (Fintype.card α : ℝ) < 1 := by
  let N : ℝ := Fintype.card α
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hNp : 0 < N + 1 := by linarith
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hNp) hr1
  have hKN : r ^ K * (N + 1) < 1 := (lt_div_iff₀ hNp).mp hK
  refine ⟨K, ?_⟩
  change r ^ (K + 1) * N < 1
  calc
    r ^ (K + 1) * N = (r ^ K * r) * N := by rw [pow_succ]
    _ ≤ r ^ K * N := mul_le_mul_of_nonneg_right
      (by nlinarith [pow_nonneg hr K]) hN
    _ ≤ r ^ K * (N + 1) := by nlinarith [pow_nonneg hr K]
    _ < 1 := hKN

/-- The resolvent residual `δπ - Gπ` of the weight vector `π`. -/
def residual (G : Matrix α α ℝ) (δ : ℝ) (π : α → ℝ) : α → ℝ :=
  fun i => δ * π i - G.mulVec π i

theorem residual_factor (G : Matrix α α ℝ) (δ Ω : ℝ)
    (hΩ : Ω ≠ 0) (hΩδ : Ω + δ ≠ 0) (π : α → ℝ) (i : α) :
    residual G δ π i = (Ω + δ) *
      (π i - (Ω / (Ω + δ)) * (uniformized G Ω).mulVec π i) := by
  simp only [residual, uniformized, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem finiteResolvent_residual_pos (G : Matrix α α ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ G i j)
    (hcol : ∀ j, ∑ i, G i j = 0)
    (δ Ω : ℝ) (hδ : 0 < δ) (hΩ : 0 < Ω)
    (hdiag : ∀ j, -G j j ≤ Ω)
    (K : ℕ)
    (hK : (Ω / (Ω + δ)) ^ (K + 1) * (Fintype.card α : ℝ) < 1)
    (i : α) :
    0 < residual G δ (finiteResolvent (uniformized G Ω) (Ω / (Ω + δ)) K) i := by
  let P := uniformized G Ω
  let r := Ω / (Ω + δ)
  have hsum : 0 < Ω + δ := add_pos hΩ hδ
  have hr : 0 ≤ r := (div_pos hΩ hsum).le
  have hP : P ∈ Matrix.colStochastic ℝ α :=
    uniformized_mem_colStochastic G hoff hcol Ω hΩ hdiag
  have ht := congrFun (finiteResolvent_telescope P r K) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ht
  rw [residual_factor G δ Ω hΩ.ne' hsum.ne']
  change 0 < (Ω + δ) * (finiteResolvent P r K i - r * P.mulVec (finiteResolvent P r K) i)
  rw [ht]
  apply mul_pos hsum
  have hu := (powOne_bounds P hP (K + 1) i).2
  have hmul := mul_le_mul_of_nonneg_left hu (pow_nonneg hr (K + 1))
  change r ^ (K + 1) * (Fintype.card α : ℝ) < 1 at hK
  linarith

omit [DecidableEq α] in
/-- Every finite conservative Metzler generator admits a positive supersolution
of `(δI-G)π>0`, even when the original generator is reducible. -/
theorem exists_positive_residual (G : Matrix α α ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ G i j)
    (hcol : ∀ j, ∑ i, G i j = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ π : α → ℝ, (∀ i, 0 < π i) ∧ ∀ i, 0 < residual G δ π i := by
  classical
  obtain ⟨Ω, hΩ, hdiag⟩ := exists_uniformization_rate G
  have hsum : 0 < Ω + δ := add_pos hΩ hδ
  have hr : 0 ≤ Ω / (Ω + δ) := (div_pos hΩ hsum).le
  have hr1 : Ω / (Ω + δ) < 1 := (div_lt_one hsum).mpr (by linarith)
  obtain ⟨K, hK⟩ := exists_truncation (α := α) (Ω / (Ω + δ)) hr hr1
  refine ⟨finiteResolvent (uniformized G Ω) (Ω / (Ω + δ)) K, ?_, ?_⟩
  · intro i
    have h := finiteResolvent_ge_one (uniformized G Ω)
      (uniformized_mem_colStochastic G hoff hcol Ω hΩ hdiag)
      (Ω / (Ω + δ)) hr K i
    linarith
  · exact finiteResolvent_residual_pos G hoff hcol δ Ω hδ hΩ hdiag K hK

/-- The original weights extended by weight one at the cemetery state. -/
def augmentedWeight (π : α → ℝ) : Option α → ℝ
  | none => 1
  | some i => π i

/-- The column-convention generator with an extra state, entered from each original state at
rate `δ` and left toward state `i` at rate `b i`. -/
def cemetery (G : Matrix α α ℝ) (δ : ℝ) (b : α → ℝ) :
    Matrix (Option α) (Option α) ℝ
  | none, none => -∑ i, b i
  | none, some _ => δ
  | some i, none => b i
  | some i, some j => G i j - if i = j then δ else 0

theorem cemetery_column_sum (G : Matrix α α ℝ)
    (hcol : ∀ j, ∑ i, G i j = 0) (δ : ℝ) (b : α → ℝ)
    (j : Option α) : ∑ i, cemetery G δ b i j = 0 := by
  cases j with
  | none => simp [Fintype.sum_option, cemetery]
  | some j => simp [Fintype.sum_option, cemetery, Finset.sum_sub_distrib, hcol]

theorem cemetery_offdiag_nonneg (G : Matrix α α ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ G i j) (δ : ℝ) (hδ : 0 ≤ δ)
    (b : α → ℝ) (hb : ∀ i, 0 ≤ b i)
    (i j : Option α) (hij : i ≠ j) : 0 ≤ cemetery G δ b i j := by
  cases i with
  | none => cases j with
    | none => exact (hij rfl).elim
    | some j => exact hδ
  | some i => cases j with
    | none => exact hb i
    | some j =>
      have hne : i ≠ j := fun h => hij (congrArg some h)
      simpa [cemetery, hne] using hoff i j hne

omit [DecidableEq α] in
theorem sum_residual (G : Matrix α α ℝ)
    (hcol : ∀ j, ∑ i, G i j = 0) (δ : ℝ) (π : α → ℝ) :
    (∑ i, residual G δ π i) = δ * ∑ i, π i := by
  have hG : (∑ i, G.mulVec π i) = 0 := by
    simp only [Matrix.mulVec_apply_eq_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]
  simp only [residual, Finset.sum_sub_distrib, ← Finset.mul_sum, hG, sub_zero]

theorem cemetery_stationary (G : Matrix α α ℝ)
    (hcol : ∀ j, ∑ i, G i j = 0) (δ : ℝ) (π : α → ℝ) :
    (cemetery G δ (residual G δ π)).mulVec (augmentedWeight π) = 0 := by
  funext i
  cases i with
  | none =>
      simp [Matrix.mulVec_apply_eq_sum, Fintype.sum_option, cemetery,
        augmentedWeight, ← Finset.mul_sum, sum_residual G hcol δ π]
  | some i =>
      simp [Matrix.mulVec_apply_eq_sum, Fintype.sum_option, cemetery,
        augmentedWeight, residual, sub_mul, Finset.sum_sub_distrib, ite_mul]

omit [Fintype α] [DecidableEq α] in
theorem augmentedWeight_pos (π : α → ℝ) (hπ : ∀ i, 0 < π i)
    (i : Option α) : 0 < augmentedWeight π i := by
  cases i with
  | none => exact zero_lt_one
  | some i => exact hπ i

omit [DecidableEq α] in
theorem cemetery_card : Fintype.card (Option α) = Fintype.card α + 1 := by simp

/-- The extension of a complex vector by zero at the cemetery state. -/
def extendZero (f : α → ℂ) : Option α → ℂ
  | none => 0
  | some i => f i

/-- Entrywise multiplication of a complex vector by the real weights `π`. -/
def weighted (π : α → ℝ) (f : α → ℂ) : α → ℂ := fun i => (π i : ℂ) * f i

theorem cemetery_mulVec_extend_some (G : Matrix α α ℝ) (δ : ℝ) (b : α → ℝ)
    (v : α → ℂ) (i : α) :
    (complexify (cemetery G δ b)).mulVec (extendZero v) (some i) =
      (complexify G).mulVec v i - (δ : ℂ) * v i := by
  have hcast (x y : α) : ((if x = y then δ else 0 : ℝ) : ℂ) =
      if x = y then (δ : ℂ) else 0 := by
    split_ifs <;> rfl
  simp [complexify, cemetery, extendZero, Matrix.mulVec_apply_eq_sum,
    Fintype.sum_option, sub_mul, Finset.sum_sub_distrib, hcast, ite_mul]

omit [Fintype α] [DecidableEq α] in
theorem weighted_extendZero (π : α → ℝ) (f : α → ℂ) :
    weighted (augmentedWeight π) (extendZero f) = extendZero (weighted π f) := by
  funext i
  cases i <;> simp [weighted, augmentedWeight, extendZero]

/-- The sum of squared entry norms weighted by `π`. -/
def weightedNorm (π : α → ℝ) (f : α → ℂ) : ℝ :=
  ∑ i, π i * Complex.normSq (f i)

omit [DecidableEq α] in
theorem weightedNorm_pos (π : α → ℝ) (hπ : ∀ i, 0 < π i)
    (f : α → ℂ) (hf : f ≠ 0) : 0 < weightedNorm π f := by
  have hex : ∃ i, f i ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (funext h)
  obtain ⟨i, hi⟩ := hex
  unfold weightedNorm
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hπ j).le (Complex.normSq_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos (hπ i) (Complex.normSq_pos.mpr hi)⟩

/-- Exact forward quadratic identity. It does not assert that the extended
weighted vector is an eigenvector of the full cemetery matrix. -/
theorem cemetery_rayleigh_forward (G : Matrix α α ℝ) (δ : ℝ) (b π : α → ℝ)
    (f : α → ℂ) (lam : ℂ)
    (heig : (complexify G).mulVec (weighted π f) = lam • weighted π f) :
    (∑ a : Option α, star (extendZero f a) *
      (complexify (cemetery G δ b)).mulVec
        (weighted (augmentedWeight π) (extendZero f)) a) =
      (lam - (δ : ℂ)) * (weightedNorm π f : ℂ) := by
  rw [weighted_extendZero, Fintype.sum_option]
  simp only [extendZero]
  simp_rw [cemetery_mulVec_extend_some, heig, Pi.smul_apply, smul_eq_mul, weighted]
  have hterm (i : α) :
      star (f i) * (lam * ((π i : ℂ) * f i) - (δ : ℂ) * ((π i : ℂ) * f i)) =
        (lam - (δ : ℂ)) * ((π i * Complex.normSq (f i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← Complex.mul_conj (f i)]
    change star (f i) * (lam * ((π i : ℂ) * f i) - (δ : ℂ) * ((π i : ℂ) * f i)) =
      (lam - (δ : ℂ)) * ((π i : ℂ) * (f i * star (f i)))
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  simp [weightedNorm]

/-- The vector obtained by dividing each entry of `v` by the corresponding weight. -/
def ratio (π : α → ℝ) (v : α → ℂ) : α → ℂ := fun i => v i / (π i : ℂ)

omit [Fintype α] [DecidableEq α] in
theorem weighted_ratio (π : α → ℝ) (hπ : ∀ i, 0 < π i) (v : α → ℂ) :
    weighted π (ratio π v) = v := by
  funext i
  have hi : (π i : ℂ) ≠ 0 := by exact_mod_cast (hπ i).ne'
  dsimp [weighted, ratio]
  field_simp [hi]

omit [Fintype α] [DecidableEq α] in
theorem ratio_ne_zero (π : α → ℝ) (hπ : ∀ i, 0 < π i)
    (v : α → ℂ) (hv : v ≠ 0) : ratio π v ≠ 0 := by
  intro hf
  have h := weighted_ratio π hπ v
  rw [hf] at h
  have hz : weighted π (0 : α → ℂ) = 0 := by ext i; simp [weighted]
  rw [hz] at h
  exact hv h.symm

theorem right_eigenpair_rayleigh (G : Matrix α α ℝ) (δ : ℝ)
    (b π : α → ℝ) (hπ : ∀ i, 0 < π i)
    (v : α → ℂ) (hv : v ≠ 0) (lam : ℂ)
    (heig : (complexify G).mulVec v = lam • v) :
    0 < weightedNorm π (ratio π v) ∧
      (∑ a : Option α, star (extendZero (ratio π v) a) *
        (complexify (cemetery G δ b)).mulVec
          (weighted (augmentedWeight π) (extendZero (ratio π v))) a) =
        (lam - (δ : ℂ)) * (weightedNorm π (ratio π v) : ℂ) := by
  constructor
  · exact weightedNorm_pos π hπ (ratio π v) (ratio_ne_zero π hπ v hv)
  · apply cemetery_rayleigh_forward G δ b π (ratio π v) lam
    simpa only [weighted_ratio π hπ v] using heig

/-- Optional backward form. The cemetery component of `Hᵀ F` contributes
zero because `F none=0`; no augmented eigenpair is asserted. -/
theorem cemetery_mulVec_transpose_extend_some (G : Matrix α α ℝ)
    (δ : ℝ) (b : α → ℝ) (f : α → ℂ) (i : α) :
    (complexify (cemetery G δ b)).transpose.mulVec (extendZero f) (some i) =
      (complexify G).transpose.mulVec f i - (δ : ℂ) * f i := by
  have hcast (x y : α) : ((if x = y then δ else 0 : ℝ) : ℂ) =
      if x = y then (δ : ℂ) else 0 := by
    split_ifs <;> rfl
  simp [complexify, cemetery, extendZero, Matrix.mulVec_apply_eq_sum,
    Matrix.transpose_apply, Fintype.sum_option, sub_mul,
    Finset.sum_sub_distrib, hcast, ite_mul]

theorem cemetery_rayleigh_backward (G : Matrix α α ℝ) (δ : ℝ) (b π : α → ℝ)
    (f : α → ℂ) (lam : ℂ)
    (heig : (complexify G).transpose.mulVec f = lam • f) :
    (∑ a : Option α, (augmentedWeight π a : ℂ) * star (extendZero f a) *
      (complexify (cemetery G δ b)).transpose.mulVec (extendZero f) a) =
      (lam - (δ : ℂ)) * (weightedNorm π f : ℂ) := by
  rw [Fintype.sum_option]
  simp only [extendZero, augmentedWeight]
  simp_rw [cemetery_mulVec_transpose_extend_some, heig, Pi.smul_apply, smul_eq_mul]
  have hterm (i : α) :
      (π i : ℂ) * star (f i) * (lam * f i - (δ : ℂ) * f i) =
        (lam - (δ : ℂ)) * ((π i * Complex.normSq (f i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← Complex.mul_conj (f i)]
    change (π i : ℂ) * star (f i) * (lam * f i - (δ : ℂ) * f i) =
      (lam - (δ : ℂ)) * ((π i : ℂ) * (f i * star (f i)))
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  simp [weightedNorm]


end C153.Cemetery
