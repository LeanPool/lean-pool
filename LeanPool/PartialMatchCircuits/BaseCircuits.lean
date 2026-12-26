/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.PartialMatchCircuits.Defs
public import LeanPool.PartialMatchCircuits.Preliminaries
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

/-!
# Base `PM1` Circuits on Query Slices

This module formalizes Section 2 of Le’s research note, supporting the strict exponent
comparison in Ye’s Question 12.28 (`arXiv:2612.05835v1`):

1. **Circuit structures & colored `τ`-volume**: `PM1Subcircuit`, `PM1Circuit`,
   `ColoredPM1Circuit`, and `tauVolume` (`Υ_{C, χ}(τ)`), together with conversion to
   `ExactZCircuit`.
2. **Query slices**: `QuerySlice N K` (`𝒴_{N, K}`), `sliceMat N K` (`P_{N, K}`), and
   trivial degree-1 circuits for `K = 0` and `K = N`.
3. **Lemma 2 (`exists_fv_circuit`)**: the Fredman–Volper 1-color `PAR` (hence `PM1`) circuit
   for `P_{N, K}` with explicit left/right degrees and `τ`-volume bound.
4. **Proposition 3 (`exists_mirror_triangle_circuit`)**: the `(A + 1)`-color mirror-triangle
   `PM1` circuit `C_tri` built from `E_look`, `T_+`, `T_-`, deterministic rarer-symbol routing,
   balanced-pair covering, and Hölder's inequality with weights `(1/12, 8)`.
-/

@[expose] public section

namespace Ye2612

/-! ## `PM1` Circuits and Colored `τ`-Volume -/

/-- A depth-2 linear subcircuit over `{-1, 0, +1}` with `m` middle gates. -/
structure PM1Subcircuit (X Y : Type*) [Fintype X] [Fintype Y] where
  /-- Number of intermediate gates in the factorization. -/
  m : ℕ
  /-- The matrix from input rows to intermediate gates. -/
  L : Matrix X (Fin m) ℤ
  /-- The matrix from intermediate gates to query columns. -/
  R : Matrix (Fin m) Y ℤ
  L_pm1 : ∀ x j, |L x j| ≤ 1
  R_pm1 : ∀ j y, |R j y| ≤ 1

/-- Left degree `deg_L(C, x) = nnz(L_{x, *})` of a `PM1` subcircuit. -/
def PM1Subcircuit.degL {X Y : Type*} [Fintype X] [Fintype Y]
    (C : PM1Subcircuit X Y) (x : X) : ℕ :=
  (Finset.univ.filter (fun j : Fin C.m => C.L x j ≠ 0)).card

/-- Right degree `deg_R(C, y) = nnz(R_{*, y})` of a `PM1` subcircuit. -/
def PM1Subcircuit.degR {X Y : Type*} [Fintype X] [Fintype Y]
    (C : PM1Subcircuit X Y) (y : Y) : ℕ :=
  (Finset.univ.filter (fun j : Fin C.m => C.R j y ≠ 0)).card

/-- Maximum left degree `deg_L(C)` of a `PM1` subcircuit. -/
def PM1Subcircuit.maxDegL {X Y : Type*} [Fintype X] [Fintype Y]
    (C : PM1Subcircuit X Y) : ℕ :=
  Finset.univ.sup C.degL

/-- Maximum right degree `deg_R(C)` of a `PM1` subcircuit. -/
def PM1Subcircuit.maxDegR {X Y : Type*} [Fintype X] [Fintype Y]
    (C : PM1Subcircuit X Y) : ℕ :=
  Finset.univ.sup C.degR

/-- Maximum degree `D(C) = max{deg_L(C), deg_R(C)}` of a `PM1` subcircuit. -/
def PM1Subcircuit.maxDeg {X Y : Type*} [Fintype X] [Fintype Y]
    (C : PM1Subcircuit X Y) : ℕ :=
  max C.maxDegL C.maxDegR

lemma PM1Subcircuit.degL_le_maxDegL {X Y : Type*} [Fintype X] [Fintype Y]
    (C : PM1Subcircuit X Y) (x : X) : C.degL x ≤ C.maxDegL :=
  Finset.le_sup (f := C.degL) (Finset.mem_univ x)

lemma PM1Subcircuit.degR_le_maxDegR {X Y : Type*} [Fintype X] [Fintype Y]
    (C : PM1Subcircuit X Y) (y : Y) : C.degR y ≤ C.maxDegR :=
  Finset.le_sup (f := C.degR) (Finset.mem_univ y)

lemma PM1Subcircuit.maxDegL_le {X Y : Type*} [Fintype X] [Fintype Y]
    (C : PM1Subcircuit X Y) {d : ℕ} (h : ∀ x, C.degL x ≤ d) : C.maxDegL ≤ d :=
  Finset.sup_le fun x _ => h x

lemma PM1Subcircuit.maxDegR_le {X Y : Type*} [Fintype X] [Fintype Y]
    (C : PM1Subcircuit X Y) {d : ℕ} (h : ∀ y, C.degR y ≤ d) : C.maxDegR ≤ d :=
  Finset.sup_le fun y _ => h y

/-- Construct a `PM1Subcircuit` from any finite middle-gate type `G` via `Fintype.equivFin`. -/
noncomputable def PM1Subcircuit.ofFintype {X Y G : Type*} [Fintype X] [Fintype Y] [Fintype G]
    (L : Matrix X G ℤ) (R : Matrix G Y ℤ)
    (hL : ∀ x g, |L x g| ≤ 1) (hR : ∀ g y, |R g y| ≤ 1) : PM1Subcircuit X Y where
  m := Fintype.card G
  L := Matrix.of fun x j => L x ((Fintype.equivFin G).symm j)
  R := Matrix.of fun j y => R ((Fintype.equivFin G).symm j) y
  L_pm1 := fun x j => hL x ((Fintype.equivFin G).symm j)
  R_pm1 := fun j y => hR ((Fintype.equivFin G).symm j) y

lemma PM1Subcircuit.ofFintype_mul {X Y G : Type*} [Fintype X] [Fintype Y] [Fintype G]
    (L : Matrix X G ℤ) (R : Matrix G Y ℤ)
    (hL : ∀ x g, |L x g| ≤ 1) (hR : ∀ g y, |R g y| ≤ 1) :
    (PM1Subcircuit.ofFintype L R hL hR).L * (PM1Subcircuit.ofFintype L R hL hR).R = L * R := by
  ext x y
  simp only [Matrix.mul_apply, PM1Subcircuit.ofFintype]
  exact Fintype.sum_equiv (Fintype.equivFin G).symm _ _ fun _ => rfl

lemma PM1Subcircuit.ofFintype_degL {X Y G : Type*} [Fintype X] [Fintype Y] [Fintype G]
    (L : Matrix X G ℤ) (R : Matrix G Y ℤ)
    (hL : ∀ x g, |L x g| ≤ 1) (hR : ∀ g y, |R g y| ≤ 1) (x : X) :
    (PM1Subcircuit.ofFintype L R hL hR).degL x =
      (Finset.univ.filter (fun g : G => L x g ≠ 0)).card := by
  classical
  unfold PM1Subcircuit.degL PM1Subcircuit.ofFintype
  dsimp only [Matrix.of_apply]
  refine Finset.card_bij (fun j _ => (Fintype.equivFin G).symm j) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro j₁ _ j₂ _ h; exact (Fintype.equivFin G).symm.injective h
  · intro g hg
    refine ⟨Fintype.equivFin G g,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hg).2⟩,
        by simp⟩

lemma PM1Subcircuit.ofFintype_degR {X Y G : Type*} [Fintype X] [Fintype Y] [Fintype G]
    (L : Matrix X G ℤ) (R : Matrix G Y ℤ)
    (hL : ∀ x g, |L x g| ≤ 1) (hR : ∀ g y, |R g y| ≤ 1) (y : Y) :
    (PM1Subcircuit.ofFintype L R hL hR).degR y =
      (Finset.univ.filter (fun g : G => R g y ≠ 0)).card := by
  classical
  unfold PM1Subcircuit.degR PM1Subcircuit.ofFintype
  dsimp only [Matrix.of_apply]
  refine Finset.card_bij (fun j _ => (Fintype.equivFin G).symm j) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro j₁ _ j₂ _ h; exact (Fintype.equivFin G).symm.injective h
  · intro g hg
    refine ⟨Fintype.equivFin G g,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hg).2⟩,
        by simp⟩

/-- A `PM1` depth-2 linear circuit computing an integer matrix `M`. -/
structure PM1Circuit {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ) where
  /-- The signed matrix factors of the circuit. -/
  sub : PM1Subcircuit X Y
  mul_eq : sub.L * sub.R = M

/-- Maximum number of nonzero entries in an input row of the left factor. -/
abbrev PM1Circuit.maxDegL {X Y : Type*} [Fintype X] [Fintype Y] {M : Matrix X Y ℤ}
    (C : PM1Circuit M) : ℕ := C.sub.maxDegL

/-- Maximum number of nonzero entries in a query column of the right factor. -/
abbrev PM1Circuit.maxDegR {X Y : Type*} [Fintype X] [Fintype Y] {M : Matrix X Y ℤ}
    (C : PM1Circuit M) : ℕ := C.sub.maxDegR

/-- The maximum of the largest input and query degrees. -/
abbrev PM1Circuit.maxDeg {X Y : Type*} [Fintype X] [Fintype Y] {M : Matrix X Y ℤ}
    (C : PM1Circuit M) : ℕ := C.sub.maxDeg

/-- Every `PM1` circuit for `P₁^{\otimes n}` is in particular an `EXACT_ℤ` circuit with the
exact same maximum degree. -/
def PM1Circuit.toExactZCircuit {n : ℕ} (C : PM1Circuit (partialMatchKron n)) : ExactZCircuit n :=
  ⟨⟨C.sub.m, C.sub.L, C.sub.R⟩, C.mul_eq⟩

lemma PM1Circuit.toExactZCircuit_maxDeg {n : ℕ} (C : PM1Circuit (partialMatchKron n)) :
    C.toExactZCircuit.maxDeg = C.maxDeg := rfl

/-- A colored `PM1` circuit computing `M`, presented directly by its color-class subcircuits. -/
structure ColoredPM1Circuit {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ) where
  /-- Number of parts in the colored circuit. -/
  numColors : ℕ
  /-- The signed factors corresponding to each color. -/
  parts : Fin numColors → PM1Subcircuit X Y
  sum_mul_eq : ∑ ζ : Fin numColors, (parts ζ).L * (parts ζ).R = M

/-- The set `𝒵_use` of color classes with both `deg_L ≥ 1` and `deg_R ≥ 1`. -/
def ColoredPM1Circuit.usedColors {X Y : Type*} [Fintype X] [Fintype Y] {M : Matrix X Y ℤ}
    (C : ColoredPM1Circuit M) : Finset (Fin C.numColors) :=
  Finset.univ.filter fun ζ => 1 ≤ (C.parts ζ).maxDegL ∧ 1 ≤ (C.parts ζ).maxDegR

/-- Colored `τ`-volume `Υ_{C, χ}(τ) = ∑_{ζ ∈ 𝒵_use} deg_L(C_ζ)^τ · deg_R(C_ζ)^{1 - τ}`. -/
noncomputable def ColoredPM1Circuit.tauVolume {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℤ} (C : ColoredPM1Circuit M) (τ : ℝ) : ℝ :=
  ∑ ζ ∈ C.usedColors, ((C.parts ζ).maxDegL : ℝ) ^ τ * ((C.parts ζ).maxDegR : ℝ) ^ (1 - τ)

/-- Dropping unused colors leaves the computed matrix unchanged, since a subcircuit with
`maxDegL = 0` or `maxDegR = 0` computes the zero matrix. -/
lemma ColoredPM1Circuit.sum_used_mul_eq {X Y : Type*} [Fintype X] [Fintype Y] {M : Matrix X Y ℤ}
    (C : ColoredPM1Circuit M) :
    ∑ ζ ∈ C.usedColors, (C.parts ζ).L * (C.parts ζ).R = M := by
  calc ∑ ζ ∈ C.usedColors, (C.parts ζ).L * (C.parts ζ).R
      = ∑ ζ : Fin C.numColors, (C.parts ζ).L * (C.parts ζ).R := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro ζ _ hnot
        rw [Finset.mem_filter] at hnot
        push Not at hnot
        have hor : (C.parts ζ).maxDegL = 0 ∨ (C.parts ζ).maxDegR = 0 := by
          by_cases hL : 1 ≤ (C.parts ζ).maxDegL
          · right; have := (hnot (Finset.mem_univ _)) hL; omega
          · left; omega
        ext x y
        simp only [Matrix.mul_apply, Matrix.zero_apply]
        apply Finset.sum_eq_zero
        intro j _
        rcases hor with hL0 | hR0
        · have hdeg : (C.parts ζ).degL x = 0 := Nat.eq_zero_of_le_zero (hL0 ▸ (C.parts
          ζ).degL_le_maxDegL x)
          have hzero : (C.parts ζ).L x j = 0 := by
            by_contra hne
            have hpos : 0 < (C.parts ζ).degL x :=
              Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
            omega
          simp [hzero]
        · have hdeg : (C.parts ζ).degR y = 0 := Nat.eq_zero_of_le_zero (hR0 ▸ (C.parts
          ζ).degR_le_maxDegR y)
          have hzero : (C.parts ζ).R j y = 0 := by
            by_contra hne
            have hpos : 0 < (C.parts ζ).degR y :=
              Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
            omega
          simp [hzero]
    _ = M := C.sum_mul_eq

/-- View a single `PM1` circuit as a 1-color `ColoredPM1Circuit`. -/
def ColoredPM1Circuit.ofSingle {X Y : Type*} [Fintype X] [Fintype Y] {M : Matrix X Y ℤ}
    (C : PM1Circuit M) : ColoredPM1Circuit M where
  numColors := 1
  parts := fun _ => C.sub
  sum_mul_eq := by simp [C.mul_eq]

lemma ColoredPM1Circuit.tauVolume_ofSingle_le {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℤ} (C : PM1Circuit M) {τ : ℝ} :
    (ColoredPM1Circuit.ofSingle C).tauVolume τ ≤
      (C.maxDegL : ℝ) ^ τ * (C.maxDegR : ℝ) ^ (1 - τ) := by
  unfold ColoredPM1Circuit.tauVolume ColoredPM1Circuit.usedColors ColoredPM1Circuit.ofSingle
  dsimp only
  by_cases h : 1 ≤ C.maxDegL ∧ 1 ≤ C.maxDegR
  · have hfilt : (Finset.univ.filter fun _ : Fin 1 => 1 ≤ C.maxDegL ∧ 1 ≤ C.maxDegR) = {0} := by
      ext i; fin_cases i; simp [h]
    rw [hfilt, Finset.sum_singleton]
  · have hfilt : (Finset.univ.filter fun _ : Fin 1 => 1 ≤ C.maxDegL ∧ 1 ≤ C.maxDegR) = ∅ := by
      ext i; fin_cases i; simp [h]
    rw [hfilt, Finset.sum_empty]
    positivity

/-! ## Query Slices `QuerySlice N K` and `sliceMat N K` -/

/-- Set `S(y) = {t ∈ Fin N : y_t ≠ *}` of specified coordinates of a wildcard query `y`. -/
def specSet {N : ℕ} (y : Query N) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N => y i ≠ qStar

/-- The `K`-specified query slice `𝒴_{N, K} = {y ∈ {0, 1, *}^N : |S(y)| = K}`. -/
abbrev QuerySlice (N K : ℕ) : Type :=
  {y : Query N // (specSet y).card = K}

/-- The slice submatrix `P_{N, K} = P₁^{\otimes N}[{0, 1}^N, 𝒴_{N, K}]`. -/
def sliceMat (N K : ℕ) : Matrix (BinStr N) (QuerySlice N K) ℤ :=
  Matrix.of fun x y => partialMatchKron N x y.1

/-- Coordinate characterization of `P₁^{\otimes n}`. -/
lemma partialMatchKron_eq_ite (n : ℕ) (x : BinStr n) (y : Query n) :
    partialMatchKron n x y =
      if ∀ i : Fin n, y i = qStar ∨ (x i).val = (y i).val then 1 else 0 := by
  unfold partialMatchKron P₁
  simp only [Matrix.of_apply]
  split_ifs with h
  · apply Finset.prod_eq_one
    intro i _
    rcases h i with hstar | heq
    · simp [hstar]
    · by_cases hs : y i = qStar <;> simp [hs, heq]
  · push Not at h
    obtain ⟨i, hne_star, hne_val⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hne_star, hne_val])

/-- Degree-1 `{0, 1}` circuit for the all-wildcards slice `K = 0`. -/
def sliceCircuitZero (N : ℕ) : PM1Circuit (sliceMat N 0) :=
  { sub :=
      { m := 1
        L := Matrix.of fun _ _ => 1
        R := Matrix.of fun _ _ => 1
        L_pm1 := fun _ _ => by norm_num
        R_pm1 := fun _ _ => by norm_num }
    mul_eq := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, mul_one, sliceMat, partialMatchKron_eq_ite]
      have hstar : ∀ i : Fin N, y.1 i = qStar := by
        intro i
        by_contra hne
        have hmem : i ∈ specSet y.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        have hpos : 0 < (specSet y.1).card := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      simp [hstar] }

lemma sliceCircuitZero_maxDeg (N : ℕ) : (sliceCircuitZero N).maxDeg ≤ 1 := by
  unfold PM1Circuit.maxDeg PM1Subcircuit.maxDeg
  refine max_le ?_ ?_
  · apply PM1Subcircuit.maxDegL_le
    intro x
    unfold PM1Subcircuit.degL
    calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (sliceCircuitZero
      N).sub.m)).card :=
          Finset.card_filter_le _ _
      _ = 1 := by rw [Finset.card_univ, Fintype.card_fin]; rfl
  · apply PM1Subcircuit.maxDegR_le
    intro y
    unfold PM1Subcircuit.degR
    calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (sliceCircuitZero
      N).sub.m)).card :=
          Finset.card_filter_le _ _
      _ = 1 := by rw [Finset.card_univ, Fintype.card_fin]; rfl

/-- Degree-1 `{0, 1}` circuit for the fully-specified slice `K = N` (`P_{N, N} = I_{2^N}`). -/
noncomputable def sliceCircuitFull (N : ℕ) : PM1Circuit (sliceMat N N) := by
  let L : Matrix (BinStr N) (BinStr N) ℤ := Matrix.of fun x σ => if x = σ then 1 else 0
  let R : Matrix (BinStr N) (QuerySlice N N) ℤ :=
    Matrix.of fun σ y => if ∀ i : Fin N, (σ i).val = (y.1 i).val then 1 else 0
  have hL : ∀ x σ, |L x σ| ≤ 1 := fun x σ => by dsimp [L]; split_ifs <;> norm_num
  have hR : ∀ σ y, |R σ y| ≤ 1 := fun σ y => by dsimp [R]; split_ifs <;> norm_num
  refine ⟨PM1Subcircuit.ofFintype L R hL hR, ?_⟩
  rw [PM1Subcircuit.ofFintype_mul]
  ext x y
  simp only [L, R, Matrix.mul_apply, Matrix.of_apply, sliceMat, partialMatchKron_eq_ite]
  have hsum : (∑ σ : BinStr N, (if x = σ then (1 : ℤ) else 0) *
      (if ∀ i : Fin N, (σ i).val = (y.1 i).val then 1 else 0)) =
      if ∀ i : Fin N, (x i).val = (y.1 i).val then 1 else 0 := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro σ _ hne; simp [Ne.symm hne]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hsum]
  have hnostar : ∀ i : Fin N, y.1 i ≠ qStar := by
    have hEq : specSet y.1 = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [y.2, Fintype.card_fin])
    intro i
    have hi : i ∈ specSet y.1 := hEq ▸ Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  simp [hnostar]

lemma sliceCircuitFull_maxDeg (N : ℕ) : (sliceCircuitFull N).maxDeg ≤ 1 := by
  classical
  unfold PM1Circuit.maxDeg PM1Subcircuit.maxDeg
  refine max_le ?_ ?_
  · apply PM1Subcircuit.maxDegL_le
    intro x
    unfold sliceCircuitFull
    rw [PM1Subcircuit.ofFintype_degL]
    have hsub : (Finset.univ.filter (fun σ : BinStr N => (if x = σ then (1 : ℤ) else 0) ≠ 0)) ⊆
      {x} := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      rw [Finset.mem_singleton]
      by_contra hne
      exact hσ.2 (by simp [Ne.symm hne])
    exact le_trans (Finset.card_le_card hsub) (by simp)
  · apply PM1Subcircuit.maxDegR_le
    intro y
    unfold sliceCircuitFull
    rw [PM1Subcircuit.ofFintype_degR]
    have hnostar : ∀ i : Fin N, y.1 i ≠ qStar := by
      have hEq : specSet y.1 = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [y.2, Fintype.card_fin])
      intro i
      have hi : i ∈ specSet y.1 := by rw [hEq]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    let σy : BinStr N := fun i => ⟨(y.1 i).val, by
      have hlt : (y.1 i).val < 3 := (y.1 i).isLt
      have hne : (y.1 i).val ≠ 2 := fun h => hnostar i (Fin.ext h)
      omega⟩
    have hsub : (Finset.univ.filter (fun σ : BinStr N =>
        (if ∀ i : Fin N, (σ i).val = (y.1 i).val then (1 : ℤ) else 0) ≠ 0)) ⊆ {σy} := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      rw [Finset.mem_singleton]
      have hall : ∀ i : Fin N, (σ i).val = (y.1 i).val := by
        by_contra hnot
        exact hσ.2 (by simp [hnot])
      ext i
      exact hall i
    exact le_trans (Finset.card_le_card hsub) (by simp)

/-! ## Lemma 2: Fredman–Volper `PAR` Circuit -/

/-- Number of `β`-subsets of `Fin N` containing a fixed `K`-subset `U` equals `C(N - K, β - K)`. -/
private lemma card_powersetCard_superset {N K β : ℕ} (U : Finset (Fin N)) (hU : U.card = K)
    (hKβ : K ≤ β) (_hβN : β ≤ N) :
    ((Finset.univ.powersetCard β).filter (fun B => U ⊆ B)).card = (N - K).choose (β - K) := by
  classical
  let comp : Finset (Fin N) := Finset.univ \ U
  have hcomp_card : comp.card = N - K := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hU]
  rw [← hcomp_card, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun B _ => B \ U) ?_ ?_ ?_
  · intro B hB
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hB
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨Finset.mem_univ x, hx.2⟩
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB.2, hB.1.2, hU]
  · intro B₁ hB₁ B₂ hB₂ heq
    rw [Finset.mem_filter] at hB₁ hB₂
    have h1 : B₁ = (B₁ \ U) ∪ U := (Finset.sdiff_union_of_subset hB₁.2).symm
    have h2 : B₂ = (B₂ \ U) ∪ U := (Finset.sdiff_union_of_subset hB₂.2).symm
    rw [h1, h2, heq]
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    have hdisj : Disjoint T U := by
      rw [Finset.disjoint_left]
      intro x hxT hxU
      exact (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxU
    refine ⟨T ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.subset_union_right⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hT.2, hU]; omega
    · exact Finset.union_sdiff_cancel_right hdisj

private lemma exists_fv_covering_family {N K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N - 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let β := min N (K + Nat.ceil (r * (N : ℝ)))
    ∃ (M : ℕ) (B_fam : Fin M → {B : Finset (Fin N) // B.card = β}),
      (∀ U : {U : Finset (Fin N) // U.card = K}, ∃ i : Fin M, U.1 ⊆ (B_fam i).1) ∧
      (N ≤ K + Nat.ceil (r * (N : ℝ)) → M ≤ 1) ∧
      (K + Nat.ceil (r * (N : ℝ)) < N →
        (M : ℝ) ≤ ((N : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (lamS ((K : ℝ) / N) r * (N : ℝ))) ∧
      (M : ℝ) ≤ ((N : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((1 + r - fvPsi r) * (N : ℝ)) := by
  classical
  have hN_pos : 0 < N := by omega
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  set β : ℕ := min N (K + Nat.ceil (r * (N : ℝ)))
  have hKβ : K ≤ β := le_min (by omega) (Nat.le_add_right K _)
  have hβN : β ≤ N := min_le_left _ _
  by_cases hfull : N ≤ K + Nat.ceil (r * (N : ℝ))
  · have hβ_eq : β = N := min_eq_left hfull
    refine ⟨1, fun _ => ⟨Finset.univ, by simp [hβ_eq]⟩,
      fun U => ⟨0, Finset.subset_univ _⟩, fun _ => le_rfl, fun hlt => absurd hfull
        (not_le.mpr hlt), ?_⟩
    have hpos_exp : 0 < (1 + r - fvPsi r) * (N : ℝ) :=
      mul_pos (one_add_sub_fvPsi_pos hr0 hr1) hN_posR
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 + r - fvPsi r) * (N : ℝ)) :=
      Real.one_le_rpow (by norm_num) hpos_exp.le
    have h2 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
    simp only [Nat.cast_one]
    nlinarith
  · push Not at hfull
    have hβ_eq : β = K + Nat.ceil (r * (N : ℝ)) := min_eq_right hfull.le
    have hβ_lt : β < N := hβ_eq ▸ hfull
    let α := {U : Finset (Fin N) // U.card = K}
    let βT := {B : Finset (Fin N) // B.card = β}
    have hcard_βT : Fintype.card βT = N.choose β := by
      simpa only [βT, Fintype.card_fin] using
        (Fintype.card_finset_len (α := Fin N) β)
    have hcard_α : Fintype.card α = N.choose K := by
      simpa only [α, Fintype.card_fin] using
        (Fintype.card_finset_len (α := Fin N) K)
    have hchoose_β_pos : 0 < N.choose β := Nat.choose_pos hβN
    have hchoose_K_pos : 0 < N.choose K := Nat.choose_pos (by omega)
    have hchoose_βK_pos : 0 < β.choose K := Nat.choose_pos hKβ
    have : Nonempty βT := Fintype.card_pos_iff.mp (hcard_βT ▸ hchoose_β_pos)
    set q : ℝ := (β.choose K : ℝ) / (N.choose K : ℝ)
    have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr hchoose_βK_pos) (Nat.cast_pos.mpr
      hchoose_K_pos)
    have hq_le1 : q ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr hchoose_K_pos)]
      exact_mod_cast Nat.choose_le_choose K hβN
    have hcov : ∀ U : α, q * (Fintype.card βT : ℝ) ≤
        ((Finset.univ.filter (fun B : βT => U.1 ⊆ B.1)).card : ℝ) := by
      intro U
      have hfilt_card : (Finset.univ.filter (fun B : βT => U.1 ⊆ B.1)).card =
          (N - K).choose (β - K) := by
        rw [← card_powersetCard_superset U.1 U.2 hKβ hβN]
        refine Finset.card_bij (fun B _ => B.1) ?_ ?_ ?_
        · intro B hB
          rw [Finset.mem_filter] at hB ⊢
          exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, B.2⟩, hB.2⟩
        · intro B₁ _ B₂ _ h; exact Subtype.ext h
        · intro B hB
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hB
          exact ⟨⟨B, hB.1.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB.2⟩, rfl⟩
      rw [hfilt_card, hcard_βT]
      have hmul_nat : N.choose β * β.choose K = N.choose K * (N - K).choose (β - K) :=
        Nat.choose_mul (n := N) hKβ
      have hmul_real : (N.choose β : ℝ) * (β.choose K : ℝ) =
          (N.choose K : ℝ) * ((N - K).choose (β - K) : ℝ) := by exact_mod_cast hmul_nat
      dsimp [q]
      have hNK_ne : (N.choose K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hchoose_K_pos).ne'
      have heq : (β.choose K : ℝ) / (N.choose K : ℝ) * (N.choose β : ℝ) =
          ((N - K).choose (β - K) : ℝ) := by
        field_simp [hNK_ne]
        linarith
      exact le_of_eq heq
    set M : ℕ := Nat.ceil ((N : ℝ) * q⁻¹)
    have hlog_lt : Real.log (Fintype.card α : ℝ) < q * (M : ℝ) := by
      have hle2N : (Fintype.card α : ℝ) ≤ (2 : ℝ) ^ N := by
        rw [hcard_α]
        exact_mod_cast Nat.choose_le_two_pow N K
      have hlog1 : Real.log (Fintype.card α : ℝ) ≤ (N : ℝ) * Real.log 2 := by
        calc Real.log (Fintype.card α : ℝ)
            ≤ Real.log ((2 : ℝ) ^ N) :=
              Real.log_le_log (Nat.cast_pos.mpr (hcard_α ▸ hchoose_K_pos)) hle2N
          _ = (N : ℝ) * Real.log 2 := Real.log_pow 2 N
      have hlog2 : (N : ℝ) * Real.log 2 < (N : ℝ) := by
        nlinarith [log_two_lt_one, hN_posR]
      have hceil : (N : ℝ) * q⁻¹ ≤ (M : ℝ) := Nat.le_ceil _
      have hqM : (N : ℝ) ≤ q * (M : ℝ) := by
        have := mul_le_mul_of_nonneg_left hceil hq_pos.le
        rwa [mul_comm (N : ℝ) q⁻¹, ← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul] at this
      linarith
    obtain ⟨B_fam, hB_fam⟩ := exists_cover_of_log_lt (fun (B : βT) (U : α) => U.1 ⊆ B.1)
      hq_pos hcov (hcard_α ▸ hchoose_K_pos) hlog_lt
    -- Bound M using Fact 1 (binomial-entropy bounds) and monotonicity of h2
    have hM_le_lam : (M : ℝ) ≤ ((N : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (lamS ((K : ℝ) / N) r * (N : ℝ))
      := by
      have hM_ceil : (M : ℝ) ≤ ((N : ℝ) + 1) * q⁻¹ := by
        have hlt := Nat.ceil_lt_add_one (mul_nonneg hN_posR.le (inv_nonneg.mpr hq_pos.le))
        have hqinv : 1 ≤ q⁻¹ := one_le_inv₀ hq_pos |>.mpr hq_le1
        linarith
      have hNK_ub : (N.choose K : ℝ) ≤ (2 : ℝ) ^ h2 N K := choose_le_two_rpow_h2 (by omega)
      have hβK_lb : (2 : ℝ) ^ h2 β K / ((β : ℝ) + 1) ≤ (β.choose K : ℝ) :=
        two_rpow_h2_div_le_choose hKβ
      have hqinv_le : q⁻¹ ≤ ((β : ℝ) + 1) * (2 : ℝ) ^ (h2 N K - h2 β K) := by
        dsimp [q]
        rw [inv_div, div_le_iff₀ (Nat.cast_pos.mpr hchoose_βK_pos)]
        have h1 := mul_le_mul_of_nonneg_left hβK_lb
          (mul_nonneg (by positivity : (0 : ℝ) ≤ (β : ℝ) + 1)
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (h2 N K - h2 β K)))
        have hsimp : ((β : ℝ) + 1) * (2 : ℝ) ^ (h2 N K - h2 β K) *
            ((2 : ℝ) ^ h2 β K / ((β : ℝ) + 1)) = (2 : ℝ) ^ h2 N K := by
          have hne : (β : ℝ) + 1 ≠ 0 := by positivity
          calc ((β : ℝ) + 1) * (2 : ℝ) ^ (h2 N K - h2 β K) * ((2 : ℝ) ^ h2 β K / ((β : ℝ) + 1))
              = (((β : ℝ) + 1) / ((β : ℝ) + 1)) * ((2 : ℝ) ^ (h2 N K - h2 β K) *
                (2 : ℝ) ^ h2 β K) := by ring
            _ = 1 * (2 : ℝ) ^ (h2 N K - h2 β K + h2 β K) := by
                rw [div_self hne, ← Real.rpow_add (by norm_num)]
            _ = (2 : ℝ) ^ h2 N K := by rw [one_mul, sub_add_cancel]
        linarith
      set s : ℝ := (K : ℝ) / N
      have hs_pos : 0 < s := div_pos (Nat.cast_pos.mpr (by omega)) hN_posR
      have hs_le1 : s ≤ 1 := by rw [div_le_one hN_posR]; exact_mod_cast (by omega : K ≤ N)
      have hβN_ge : s + r ≤ (β : ℝ) / N := by
        rw [hβ_eq, Nat.cast_add, add_div]
        have hceil_ge : r * (N : ℝ) ≤ (Nat.ceil (r * (N : ℝ)) : ℝ) := Nat.le_ceil _
        have : r ≤ (Nat.ceil (r * (N : ℝ)) : ℝ) / N := (le_div_iff₀ hN_posR).mpr hceil_ge
        linarith
      have hh2_N : h2 N K = (N : ℝ) * binEnt s := by
        have h1 : (N : ℝ) = (N : ℝ) * 1 := by ring
        have h2eq : (K : ℝ) = (N : ℝ) * s := by dsimp [s]; field_simp [hN_posR.ne']
        rw [h1, h2eq]
        simpa [binEnt] using h2_mul_pos (by norm_num) hs_pos.le hs_le1 hN_posR
      have hh2_β : h2 β K = (N : ℝ) * h2 ((β : ℝ) / N) s := by
        have h1 : (β : ℝ) = (N : ℝ) * ((β : ℝ) / N) := by field_simp [hN_posR.ne']
        have h2eq : (K : ℝ) = (N : ℝ) * s := by dsimp [s]; field_simp [hN_posR.ne']
        have hs_le_βN : s ≤ (β : ℝ) / N := by linarith
        conv_lhs => rw [h1, h2eq]
        exact h2_mul_pos (by positivity) hs_pos.le hs_le_βN hN_posR
      have hh2_mono : h2 (s + r) s ≤ h2 ((β : ℝ) / N) s :=
        monotoneOn_h2_left hs_pos (show s ≤ s + r by linarith) (show s ≤ (β : ℝ) / N
          by linarith) hβN_ge
      have hexp_le : h2 N K - h2 β K ≤ lamS s r * (N : ℝ) := by
        rw [hh2_N, hh2_β]
        unfold lamS
        nlinarith
      have hβ1_le : (β : ℝ) + 1 ≤ (N : ℝ) + 1 := by
        have : (β : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hβN
        linarith
      calc (M : ℝ) ≤ ((N : ℝ) + 1) * q⁻¹ := hM_ceil
        _ ≤ ((N : ℝ) + 1) * (((β : ℝ) + 1) * (2 : ℝ) ^ (h2 N K - h2 β K)) :=
            mul_le_mul_of_nonneg_left hqinv_le (by positivity)
        _ ≤ ((N : ℝ) + 1) * (((N : ℝ) + 1) * (2 : ℝ) ^ (lamS s r * (N : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul hβ1_le
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
              (Real.rpow_nonneg (by norm_num) _) (by positivity)
        _ = ((N : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (lamS s r * (N : ℝ)) := by ring
    have hsr_lt1 : (K : ℝ) / N + r < 1 := by
      have h1 : (K : ℝ) + r * (N : ℝ) ≤ (K : ℝ) + (Nat.ceil (r * (N : ℝ)) : ℝ) := by
        linarith [Nat.le_ceil (r * (N : ℝ))]
      have h2 : (K : ℝ) + (Nat.ceil (r * (N : ℝ)) : ℝ) < (N : ℝ) := by exact_mod_cast hfull
      rw [div_add' _ _ _ hN_posR.ne', div_lt_one hN_posR]
      linarith
    have hM_le_peak : (M : ℝ) ≤ ((N : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((1 + r - fvPsi r) * (N : ℝ)) := by
      have hpeak := lamS_le_peak (div_pos (Nat.cast_pos.mpr (by omega)) hN_posR) hr0 hsr_lt1
      calc (M : ℝ) ≤ ((N : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (lamS ((K : ℝ) / N) r * (N : ℝ)) := hM_le_lam
        _ ≤ ((N : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((1 + r - fvPsi r) * (N : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    exact ⟨M, B_fam, hB_fam, fun hle => absurd hle (not_le.mpr hfull), fun _ => hM_le_lam,
      hM_le_peak⟩

/-- **Lemma 2 (Fredman–Volper `PAR` circuit).** For `1 ≤ K ≤ N - 1` and `r ∈ (0, 1)`, there is
a `PAR` (hence `PM1`) circuit `C_FV` computing `P_{N, K}` with `deg_R ≤ 2 · 2^{r N}`,
`deg_L ≤ 1` if `K + ⌈r N⌉ ≥ N`, `deg_L ≤ (N + 1)² · 2^{λ_s(r) N}` if `K + ⌈r N⌉ < N`, and
`deg_L ≤ (N + 1)² · 2^{(1 + r - ψ(r)) N}` unconditionally. -/
theorem exists_fv_circuit {N K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N - 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : PM1Circuit (sliceMat N K),
      (C.maxDegR : ℝ) ≤ 2 * (2 : ℝ) ^ (r * (N : ℝ)) ∧
      (C.maxDegL : ℝ) ≤ ((N : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((1 + r - fvPsi r) * (N : ℝ)) ∧
      (K + Nat.ceil (r * (N : ℝ)) < N →
        (C.maxDegL : ℝ) ≤ ((N : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (lamS ((K : ℝ) / N) r * (N : ℝ))) ∧
      (N ≤ K + Nat.ceil (r * (N : ℝ)) → C.maxDegL ≤ 1) := by
  classical
  have hN_pos : 0 < N := by omega
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  set β : ℕ := min N (K + Nat.ceil (r * (N : ℝ)))
  have hKβ : K ≤ β := le_min (by omega) (Nat.le_add_right K _)
  have hβN : β ≤ N := min_le_left _ _
  -- Construct covering family `B_fam : Fin M → {B : Finset (Fin N) // B.card = β}`
  obtain ⟨M, B_fam, hB_cov, hM_full, hM_lam, hM_peak⟩ := exists_fv_covering_family hK1 hKN hr0 hr1
  -- Assign each query `y ∈ QuerySlice N K` an owner index `owner y : Fin M` with `S(y) ⊆ B_{owner
  -- y}`
  let owner : QuerySlice N K → Fin M := fun y =>
    Classical.choose (hB_cov ⟨specSet y.1, y.2⟩)
  have howner : ∀ y : QuerySlice N K, specSet y.1 ⊆ (B_fam (owner y)).1 := fun y =>
    Classical.choose_spec (hB_cov ⟨specSet y.1, y.2⟩)
  -- Middle gates: `G = Σ i : Fin M, ((B_fam i).1 → Fin 2)`
  let G := Σ i : Fin M, ((B_fam i).1 → Fin 2)
  let L : Matrix (BinStr N) G ℤ := Matrix.of fun x g =>
    if ∀ t : (B_fam g.1).1, x t.1 = g.2 t then 1 else 0
  let R : Matrix G (QuerySlice N K) ℤ := Matrix.of fun g y =>
    if g.1 = owner y ∧ ∀ t : (B_fam g.1).1, y.1 t.1 = qStar ∨ (g.2 t).val = (y.1 t.1).val
    then 1 else 0
  have hL_pm1 : ∀ x g, |L x g| ≤ 1 := fun x g => by dsimp [L]; split_ifs <;> norm_num
  have hR_pm1 : ∀ g y, |R g y| ≤ 1 := fun g y => by dsimp [R]; split_ifs <;> norm_num
  let sub := PM1Subcircuit.ofFintype L R hL_pm1 hR_pm1
  have hmul : sub.L * sub.R = sliceMat N K := by
    rw [PM1Subcircuit.ofFintype_mul]
    ext x y
    simp only [L, R, Matrix.mul_apply, Matrix.of_apply, sliceMat, partialMatchKron_eq_ite]
    let g0 : G := ⟨owner y, fun t => x t.1⟩
    rw [Finset.sum_eq_single g0]
    · have hL0 : (if ∀ t : (B_fam g0.1).1, x t.1 = g0.2 t then (1 : ℤ) else 0) = 1 :=
        ite_eq_left fun _ => rfl
      rw [hL0, one_mul]
      have hiff : (g0.1 = owner y ∧ ∀ t : (B_fam g0.1).1, y.1 t.1 = qStar ∨ (g0.2 t).val =
        (y.1 t.1).val) ↔
          (∀ i : Fin N, y.1 i = qStar ∨ (x i).val = (y.1 i).val) := by
        refine ⟨fun ⟨_, h⟩ i => ?_, fun h => ⟨rfl, fun t => h t.1⟩⟩
        by_cases hs : y.1 i = qStar
        · exact Or.inl hs
        · have hi : i ∈ (B_fam (owner y)).1 := howner y (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          hs⟩)
          exact h ⟨i, hi⟩
      by_cases h : ∀ i : Fin N, y.1 i = qStar ∨ (x i).val = (y.1 i).val
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
    · intro g _ hne
      by_cases h1 : g.1 = owner y
      · have h2 : ¬∀ t : (B_fam g.1).1, x t.1 = g.2 t := by
          intro hall
          apply hne
          rcases g with ⟨i, σ⟩
          dsimp only at h1 hall
          subst h1
          exact Sigma.ext rfl (heq_of_eq (funext fun t => (hall t).symm))
        rw [ite_eq_right h2, zero_mul]
      · have hR0 : (if g.1 = owner y ∧
            ∀ t : (B_fam g.1).1, y.1 t.1 = qStar ∨ (g.2 t).val = (y.1 t.1).val
            then (1 : ℤ) else 0) = 0 := ite_eq_right (fun hc => h1 hc.1)
        rw [hR0, mul_zero]
    · intro hg; exact absurd (Finset.mem_univ g0) hg
  let C : PM1Circuit (sliceMat N K) := ⟨sub, hmul⟩
  -- Left degree bound: `degL C x = M`
  have hdegL : C.maxDegL ≤ M := by
    apply PM1Subcircuit.maxDegL_le
    intro x
    change sub.degL x ≤ M
    rw [PM1Subcircuit.ofFintype_degL]
    have hcard_eq : (Finset.univ.filter (fun g : G => L x g ≠ 0)).card = M := by
      calc (Finset.univ.filter (fun g : G => L x g ≠ 0)).card
          = (Finset.univ : Finset (Fin M)).card := by
            refine Finset.card_bij (fun g _ => g.1) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro g₁ hg₁ g₂ hg₂ heq
              rw [Finset.mem_filter] at hg₁ hg₂
              have h1 : ∀ t, x t.1 = g₁.2 t := by
                by_contra hnot
                apply hg₁.2
                dsimp only [L]
                rw [Matrix.of_apply, ite_eq_right hnot]
              have h2 : ∀ t, x t.1 = g₂.2 t := by
                by_contra hnot
                apply hg₂.2
                dsimp only [L]
                rw [Matrix.of_apply, ite_eq_right hnot]
              rcases g₁ with ⟨i₁, σ₁⟩
              rcases g₂ with ⟨i₂, σ₂⟩
              dsimp only at heq h1 h2
              subst heq
              congr 1; ext t; rw [← h1 t, ← h2 t]
            · intro i _
              refine ⟨⟨i, fun t => x t.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              simp [L]
        _ = M := by simp
    omega
  -- Right degree bound: `degR C y ≤ 2^(β - K) ≤ 2 * 2^(r * N)`
  have hdegR : (C.maxDegR : ℝ) ≤ 2 * (2 : ℝ) ^ (r * (N : ℝ)) := by
    have hnat : C.maxDegR ≤ 2 ^ (β - K) := by
      apply PM1Subcircuit.maxDegR_le
      intro y
      change sub.degR y ≤ 2 ^ (β - K)
      rw [PM1Subcircuit.ofFintype_degR]
      let B := (B_fam (owner y)).1
      let W : Finset (Fin N) := B \ specSet y.1
      have hW_card : W.card = β - K := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (howner y), (B_fam (owner y)).2, y.2]
      have h2W : 2 ^ (β - K) = Fintype.card (W → Fin 2) := by
        simp [Fintype.card_fin, hW_card]
      rw [h2W]
      refine Finset.card_le_card_of_injOn (fun g => fun t : W =>
          if h : g.1 = owner y then g.2 ⟨t.1, h.symm ▸ (Finset.mem_sdiff.mp t.2).1⟩ else 0) ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro g₁ hg₁ g₂ hg₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at hg₁ hg₂
        have h1 : g₁.1 = owner y ∧ ∀ t : (B_fam g₁.1).1, y.1 t.1 = qStar ∨ (g₁.2 t).val =
          (y.1 t.1).val := by
          by_contra hnot
          apply hg₁.2
          dsimp only [R]
          rw [Matrix.of_apply, ite_eq_right hnot]
        have h2 : g₂.1 = owner y ∧ ∀ t : (B_fam g₂.1).1, y.1 t.1 = qStar ∨ (g₂.2 t).val =
          (y.1 t.1).val := by
          by_contra hnot
          apply hg₂.2
          dsimp only [R]
          rw [Matrix.of_apply, ite_eq_right hnot]
        rcases g₁ with ⟨i₁, σ₁⟩
        rcases g₂ with ⟨i₂, σ₂⟩
        dsimp only at h1 h2 heq
        rcases h1 with ⟨rfl, hσ₁⟩
        rcases h2 with ⟨rfl, hσ₂⟩
        simp only at heq
        congr 1
        ext t
        by_cases hstar : y.1 t.1 = qStar
        · have htW : t.1 ∈ W := Finset.mem_sdiff.mpr ⟨t.2, fun hm => (Finset.mem_filter.mp hm).2
          hstar⟩
          have := congr_fun heq ⟨t.1, htW⟩
          exact congr_arg Fin.val this
        · have h1v := (hσ₁ t).resolve_left hstar
          have h2v := (hσ₂ t).resolve_left hstar
          omega
    have hβK_le : ((β - K : ℕ) : ℝ) ≤ r * (N : ℝ) + 1 := by
      have h1 : β - K ≤ Nat.ceil (r * (N : ℝ)) := by
        have : β ≤ K + Nat.ceil (r * (N : ℝ)) := min_le_right _ _
        omega
      have h2 : (Nat.ceil (r * (N : ℝ)) : ℝ) < r * (N : ℝ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hr0.le hN_posR.le)
      have h1R : ((β - K : ℕ) : ℝ) ≤ (Nat.ceil (r * (N : ℝ)) : ℝ) := Nat.cast_le.mpr h1
      linarith
    calc (C.maxDegR : ℝ) ≤ ((2 ^ (β - K) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      _ = (2 : ℝ) ^ ((β - K : ℕ) : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ (r * (N : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβK_le
      _ = 2 * (2 : ℝ) ^ (r * (N : ℝ)) := by rw [Real.rpow_add (by norm_num), Real.rpow_one,
        mul_comm]
  refine ⟨C, hdegR, ?_, ?_, fun h => le_trans hdegL (hM_full h)⟩
  · exact le_trans (Nat.cast_le.mpr hdegL) hM_peak
  · intro hlt; exact le_trans (Nat.cast_le.mpr hdegL) (hM_lam hlt)

/-- `τ`-volume corollary of Lemma 2 for the 1-color Fredman–Volper circuit. -/
theorem exists_fv_colored_circuit {N K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N - 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ColoredPM1Circuit (sliceMat N K),
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        C.tauVolume τ ≤
          2 * ((N : ℝ) + 1) ^ 2 *
            (2 : ℝ) ^ ((τ * (1 + r - fvPsi r) + (1 - τ) * r) * (N : ℝ)) := by
  obtain ⟨C, hR, hL, _, _⟩ := exists_fv_circuit hK1 hKN hr0 hr1
  refine ⟨ColoredPM1Circuit.ofSingle C, fun τ hτ => ?_⟩
  have hτ0 : 0 ≤ τ := hτ.1
  have h1τ0 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  calc (ColoredPM1Circuit.ofSingle C).tauVolume τ
      ≤ (C.maxDegL : ℝ) ^ τ * (C.maxDegR : ℝ) ^ (1 - τ) :=
        ColoredPM1Circuit.tauVolume_ofSingle_le C
    _ ≤ (((N : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((1 + r - fvPsi r) * (N : ℝ))) ^ τ *
          (2 * (2 : ℝ) ^ (r * (N : ℝ))) ^ (1 - τ) := by
        exact mul_le_mul
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hL hτ0)
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hR h1τ0)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (by positivity) _)
    _ = (((N : ℝ) + 1) ^ 2) ^ τ * (2 : ℝ) ^ (1 - τ) *
          (2 : ℝ) ^ ((τ * (1 + r - fvPsi r) + (1 - τ) * r) * (N : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        have hexp : (1 + r - fvPsi r) * (N : ℝ) * τ + r * (N : ℝ) * (1 - τ) =
            (τ * (1 + r - fvPsi r) + (1 - τ) * r) * (N : ℝ) := by ring
        calc (((N : ℝ) + 1) ^ 2) ^ τ * (2 : ℝ) ^ ((1 + r - fvPsi r) * (N : ℝ) * τ) *
              ((2 : ℝ) ^ (1 - τ) * (2 : ℝ) ^ (r * (N : ℝ) * (1 - τ)))
            = (((N : ℝ) + 1) ^ 2) ^ τ * (2 : ℝ) ^ (1 - τ) *
                ((2 : ℝ) ^ ((1 + r - fvPsi r) * (N : ℝ) * τ) *
                 (2 : ℝ) ^ (r * (N : ℝ) * (1 - τ))) := by ring
          _ = (((N : ℝ) + 1) ^ 2) ^ τ * (2 : ℝ) ^ (1 - τ) *
                (2 : ℝ) ^ ((τ * (1 + r - fvPsi r) + (1 - τ) * r) * (N : ℝ)) := by
              rw [← Real.rpow_add (by norm_num), hexp]
    _ ≤ ((N : ℝ) + 1) ^ 2 * 2 *
          (2 : ℝ) ^ ((τ * (1 + r - fvPsi r) + (1 - τ) * r) * (N : ℝ)) := by
        have hN1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
        have hpow1 : (((N : ℝ) + 1) ^ 2) ^ τ ≤ ((N : ℝ) + 1) ^ 2 := by
          calc (((N : ℝ) + 1) ^ 2) ^ τ ≤ (((N : ℝ) + 1) ^ 2) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hN1 hτ.2
            _ = ((N : ℝ) + 1) ^ 2 := Real.rpow_one _
        have hpow2 : (2 : ℝ) ^ (1 - τ) ≤ 2 := by
          calc (2 : ℝ) ^ (1 - τ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hpow1 hpow2 (by positivity) (by positivity))
          (by positivity)
    _ = 2 * ((N : ℝ) + 1) ^ 2 *
          (2 : ℝ) ^ ((τ * (1 + r - fvPsi r) + (1 - τ) * r) * (N : ℝ)) := by ring

/-! ## Proposition 3: Mirror-Triangle `PM1` Circuit -/

/-- Covering exponent `κ(s) = h(c) - h(s, 2a) - h(1 - s, c - 2a)`. -/
noncomputable def kappa (a c s : ℝ) : ℝ :=
  binEnt c - h2 s (2 * a) - h2 (1 - s) (c - 2 * a)

/-- Mirror-triangle `τ`-volume exponent `H(s, τ)` from Proposition 3. -/
noncomputable def triExp (a b s τ : ℝ) : ℝ :=
  τ * (kappa a (1 - b) s + ((1 - b) / 2) * Real.logb 2 (13 / 12) + 2 * a * Real.logb 2 12) +
    (1 - τ) * (b - s + 2 * a + a * Real.logb 2 (9 / 8))

/-- Left factor of `E_look = (I₂, P₁)`. -/
private def eLookL : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 1]

/-- Right factor of `E_look = (I₂, P₁)`. -/
private def eLookR : Matrix (Fin 2) (Fin 3) ℤ := P₁

/-- Left factor of the signed triangle `T_+`. -/
private def tPlusL : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

/-- Right factor of the signed triangle `T_+`. -/
private def tPlusR : Matrix (Fin 2) (Fin 3) ℤ := !![1, -1, 0; 0, 1, 1]

/-- Left factor of the mirrored signed triangle `T_-`. -/
private def tMinusL : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 1]

/-- Right factor of the mirrored signed triangle `T_-`. -/
private def tMinusR : Matrix (Fin 2) (Fin 3) ℤ := !![-1, 1, 0; 1, 0, 1]

private lemma eLook_mul : eLookL * eLookR = P₁ := by decide
private lemma tPlus_mul : tPlusL * tPlusR = P₁ := by decide
private lemma tMinus_mul : tMinusL * tMinusR = P₁ := by decide

private lemma eLookL_pm1 (a b : Fin 2) : |eLookL a b| ≤ 1 := by fin_cases a <;> fin_cases b <;>
  decide
private lemma eLookR_pm1 (a : Fin 2) (b : Fin 3) : |eLookR a b| ≤ 1 := by fin_cases a <;>
  fin_cases b <;> decide
private lemma tPlusL_pm1 (a b : Fin 2) : |tPlusL a b| ≤ 1 := by fin_cases a <;> fin_cases b <;>
  decide
private lemma tPlusR_pm1 (a : Fin 2) (b : Fin 3) : |tPlusR a b| ≤ 1 := by fin_cases a <;>
  fin_cases b <;> decide
private lemma tMinusL_pm1 (a b : Fin 2) : |tMinusL a b| ≤ 1 := by fin_cases a <;> fin_cases b <;>
  decide
private lemma tMinusR_pm1 (a : Fin 2) (b : Fin 3) : |tMinusR a b| ≤ 1 := by fin_cases a <;>
  fin_cases b <;> decide

/-- Bit flip `x ↦ x ⊕ φ` on `BinStr k`. -/
private def flipX {k : ℕ} (φ x : BinStr k) : BinStr k := fun t => x t + φ t

/-- Bit flip `y ↦ y ⊕ φ` on `Query k` (preserving wildcards `*`). -/
private def flipQ (b : Fin 2) (q : Fin 3) : Fin 3 :=
  if q = qStar then qStar
  else if b = 0 then q
  else if q = qZero then qOne else qZero

private def flipY {k : ℕ} (φ : BinStr k) (y : Query k) : Query k :=
  fun t => flipQ (φ t) (y t)

private lemma P1_flip (b : Fin 2) (a : Fin 2) (q : Fin 3) :
    P₁ (a + b) (flipQ b q) = P₁ a q := by
  fin_cases b <;> fin_cases a <;> fin_cases q <;> decide

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp
private lemma fin3_cases (q : Fin 3) : q = qZero ∨ q = qOne ∨ q = qStar := by fin_cases q <;> simp
private lemma flipQ_ne_qStar (b : Fin 2) (q : Fin 3) : flipQ b q ≠ qStar ↔ q ≠ qStar := by
  fin_cases b <;> fin_cases q <;> decide
private lemma flipQ_eq_qOne_of_ne (b : Fin 2) (q : Fin 3) (hq : q ≠ qStar) (h0 : flipQ b q ≠
  qZero) :
    flipQ b q = qOne := by
  fin_cases b <;> fin_cases q <;> simp_all [flipQ, qZero, qOne, qStar]
private lemma flipQ_inj (q : Fin 3) (hq : q ≠ qStar) (b₁ b₂ : Fin 2)
    (h : flipQ b₁ q = qZero ↔ flipQ b₂ q = qZero) : b₁ = b₂ := by
  fin_cases q <;> fin_cases b₁ <;> fin_cases b₂ <;> simp_all [flipQ, qZero, qOne, qStar]
private lemma flipQ_mem_iff (b : Fin 2) (q : Fin 3) :
    q ≠ qStar ↔ (flipQ b q = qZero ∨ flipQ b q = qOne) := by
  fin_cases b <;> fin_cases q <;> decide
private lemma eLookL_inj (x a₁ a₂ : Fin 2) (h1 : eLookL x a₁ ≠ 0) (h2 : eLookL x a₂ ≠ 0) : a₁ = a₂
  := by
  fin_cases x <;> fin_cases a₁ <;> fin_cases a₂ <;> simp_all [eLookL]
private lemma tPlusR_forced_eq (q : Fin 3) (hq : q ≠ qOne) (a₁ a₂ : Fin 2)
    (h1 : tPlusR a₁ q ≠ 0) (h2 : tPlusR a₂ q ≠ 0) : a₁ = a₂ := by
  fin_cases q <;> fin_cases a₁ <;> fin_cases a₂ <;> simp_all [tPlusR, qOne]
private lemma tMinusR_forced_eq (q : Fin 3) (hq : q ≠ qZero) (a₁ a₂ : Fin 2)
    (h1 : tMinusR a₁ q ≠ 0) (h2 : tMinusR a₂ q ≠ 0) : a₁ = a₂ := by
  fin_cases q <;> fin_cases a₁ <;> fin_cases a₂ <;> simp_all [tMinusR, qZero]

private lemma partialMatchKron_flip {k : ℕ} (φ : BinStr k) (x : BinStr k) (y : Query k) :
    partialMatchKron k (flipX φ x) (flipY φ y) = partialMatchKron k x y := by
  unfold partialMatchKron flipX flipY
  simp only [Matrix.of_apply]
  exact Finset.prod_congr rfl fun t _ => P1_flip (φ t) (x t) (y t)

/-- Left factor of the Kronecker product `D_B^ε` (`ε = true` for `+`, `ε = false` for `-`). -/
private def dLeft {k : ℕ} (B : Finset (Fin k)) (ε : Bool) (x σ : BinStr k) : ℤ :=
  ∏ t : Fin k, (if t ∈ B then eLookL else if ε then tPlusL else tMinusL) (x t) (σ t)

/-- Right factor of the Kronecker product `D_B^ε`. -/
private def dRight {k : ℕ} (B : Finset (Fin k)) (ε : Bool) (σ : BinStr k) (y : Query k) : ℤ :=
  ∏ t : Fin k, (if t ∈ B then eLookR else if ε then tPlusR else tMinusR) (σ t) (y t)

private lemma dLeft_pm1 {k : ℕ} (B : Finset (Fin k)) (ε : Bool) (x σ : BinStr k) :
    |dLeft B ε x σ| ≤ 1 := by
  unfold dLeft
  refine Finset.prod_induction _ (fun z : ℤ => |z| ≤ 1)
    (fun a b ha hb => by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right ha (abs_nonneg b)).trans (by simpa using hb))
    (by norm_num) fun t _ => ?_
  split_ifs
  · exact eLookL_pm1 _ _
  · exact tPlusL_pm1 _ _
  · exact tMinusL_pm1 _ _

private lemma dRight_pm1 {k : ℕ} (B : Finset (Fin k)) (ε : Bool) (σ : BinStr k) (y : Query k) :
    |dRight B ε σ y| ≤ 1 := by
  unfold dRight
  refine Finset.prod_induction _ (fun z : ℤ => |z| ≤ 1)
    (fun a b ha hb => by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right ha (abs_nonneg b)).trans (by simpa using hb))
    (by norm_num) fun t _ => ?_
  split_ifs
  · exact eLookR_pm1 _ _
  · exact tPlusR_pm1 _ _
  · exact tMinusR_pm1 _ _

private lemma dLeft_mul_dRight {k : ℕ} (B : Finset (Fin k)) (ε : Bool)
    (x : BinStr k) (y : Query k) :
    ∑ σ : BinStr k, dLeft B ε x σ * dRight B ε σ y = partialMatchKron k x y := by
  unfold dLeft dRight partialMatchKron
  simp only [Matrix.of_apply, ← Finset.prod_mul_distrib]
  have hps : (∏ t : Fin k, ∑ s : Fin 2,
      (if t ∈ B then eLookL else if ε then tPlusL else tMinusL) (x t) s *
      (if t ∈ B then eLookR else if ε then tPlusR else tMinusR) s (y t)) =
      ∑ σ : BinStr k, ∏ t : Fin k,
      (if t ∈ B then eLookL else if ε then tPlusL else tMinusL) (x t) (σ t) *
      (if t ∈ B then eLookR else if ε then tPlusR else tMinusR) (σ t) (y t) :=
    Fintype.prod_sum (fun t s =>
      (if t ∈ B then eLookL else if ε then tPlusL else tMinusL) (x t) s *
      (if t ∈ B then eLookR else if ε then tPlusR else tMinusR) s (y t))
  rw [← hps]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs
  · exact congr_fun (congr_fun eLook_mul (x t)) (y t)
  · exact congr_fun (congr_fun tPlus_mul (x t)) (y t)
  · exact congr_fun (congr_fun tMinus_mul (x t)) (y t)

/-- Active-gate color `j_B(σ) = |{t ∉ B : σ_t = 0}|`. -/
private def gateColor {k : ℕ} (B : Finset (Fin k)) (σ : BinStr k) : ℕ :=
  (Finset.univ.filter fun t : Fin k => t ∉ B ∧ σ t = 0).card

/-- Predicate that a query `y_tilde` is balanced outside `B` with `A` zeros and `A` ones. -/
private def isBalanced {k : ℕ} (A : ℕ) (B : Finset (Fin k)) (y : Query k) : Prop :=
  (Finset.univ.filter fun t : Fin k => t ∉ B ∧ y t = qZero).card = A ∧
  (Finset.univ.filter fun t : Fin k => t ∉ B ∧ y t = qOne).card = A

private instance {k : ℕ} (A : ℕ) (B : Finset (Fin k)) (y : Query k) :
    Decidable (isBalanced A B y) := by
  unfold isBalanced; infer_instance

/-- For a balanced query `y`, any nonzero entry of `R_{D_B^ε}` has color `j ∈ [A, 2A]`. -/
private lemma dRight_ne_zero_color_bounds {k A : ℕ} {B : Finset (Fin k)} {ε : Bool}
    {σ : BinStr k} {y : Query k} (hbal : isBalanced A B y) (hne : dRight B ε σ y ≠ 0) :
    A ≤ gateColor B σ ∧ gateColor B σ ≤ 2 * A := by
  have hfac : ∀ t : Fin k,
      (if t ∈ B then eLookR else if ε then tPlusR else tMinusR) (σ t) (y t) ≠ 0 :=
    fun t => fun hz => hne (Finset.prod_eq_zero (Finset.mem_univ t) hz)
  let Z0 := Finset.univ.filter fun t : Fin k => t ∉ B ∧ y t = qZero
  let Z1 := Finset.univ.filter fun t : Fin k => t ∉ B ∧ y t = qOne
  let G0 := Finset.univ.filter fun t : Fin k => t ∉ B ∧ σ t = 0
  have hdisj : Disjoint Z0 Z1 := by
    rw [Finset.disjoint_left]
    intro t ht0 ht1
    have h0 := (Finset.mem_filter.mp ht0).2.2
    have h1 := (Finset.mem_filter.mp ht1).2.2
    rw [h0] at h1; exact absurd h1 (by decide)
  cases ε
  · -- ε = false (T_-)
    have hsub1 : Z1 ⊆ G0 := by
      intro t ht
      obtain ⟨_, htB, hy1⟩ := Finset.mem_filter.mp ht
      have hf := hfac t
      simp only [htB, ite_false, Bool.false_eq_true, hy1] at hf
      have hσ0 : σ t = 0 := by
        rcases fin2_cases (σ t) with h | h
        · exact h
        · rw [h] at hf; exact absurd (by decide : tMinusR 1 qOne = 0) hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, htB, hσ0⟩
    have hsub2 : G0 ⊆ Z0 ∪ Z1 := by
      intro t ht
      obtain ⟨_, htB, hσ0⟩ := Finset.mem_filter.mp ht
      have hf := hfac t
      simp only [htB, ite_false, Bool.false_eq_true, hσ0] at hf
      have hy : y t = qZero ∨ y t = qOne := by
        rcases fin3_cases (y t) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · rw [h] at hf; exact absurd (by decide : tMinusR 0 qStar = 0) hf
      rcases hy with hy0 | hy1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htB, hy0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htB, hy1⟩)
    constructor
    · calc A = Z1.card := hbal.2.symm
        _ ≤ G0.card := Finset.card_le_card hsub1
    · calc G0.card ≤ (Z0 ∪ Z1).card := Finset.card_le_card hsub2
        _ = Z0.card + Z1.card := Finset.card_union_of_disjoint hdisj
        _ = 2 * A := by rw [hbal.1, hbal.2]; omega
  · -- ε = true (T_+)
    have hsub1 : Z0 ⊆ G0 := by
      intro t ht
      obtain ⟨_, htB, hy0⟩ := Finset.mem_filter.mp ht
      have hf := hfac t
      simp only [htB, ite_false, ite_true, hy0] at hf
      have hσ0 : σ t = 0 := by
        rcases fin2_cases (σ t) with h | h
        · exact h
        · rw [h] at hf; exact absurd (by decide : tPlusR 1 qZero = 0) hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, htB, hσ0⟩
    have hsub2 : G0 ⊆ Z0 ∪ Z1 := by
      intro t ht
      obtain ⟨_, htB, hσ0⟩ := Finset.mem_filter.mp ht
      have hf := hfac t
      simp only [htB, ite_false, ite_true, hσ0] at hf
      have hy : y t = qZero ∨ y t = qOne := by
        rcases fin3_cases (y t) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · rw [h] at hf; exact absurd (by decide : tPlusR 0 qStar = 0) hf
      rcases hy with hy0 | hy1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htB, hy0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htB, hy1⟩)
    constructor
    · calc A = Z0.card := hbal.1.symm
        _ ≤ G0.card := Finset.card_le_card hsub1
    · calc G0.card ≤ (Z0 ∪ Z1).card := Finset.card_le_card hsub2
        _ = Z0.card + Z1.card := Finset.card_union_of_disjoint hdisj
        _ = 2 * A := by rw [hbal.1, hbal.2]; omega

/-- Right-degree bound for a single color `j = A + u` of `D_B^ε` on a balanced query `y` with
`S` specified coordinates and `|B| = B_sz`. -/
private lemma card_dRight_color_le {k A B_sz S u : ℕ} {B : Finset (Fin k)} (hB : B.card = B_sz)
    (ε : Bool) {y : Query k} (hyS : (specSet y).card = S) (hbal : isBalanced A B y) :
    (Finset.univ.filter fun σ : BinStr k => gateColor B σ = A + u ∧ dRight B ε σ y ≠ 0).card ≤
      2 ^ (B_sz - (S - 2 * A)) * A.choose u := by
  classical
  -- Count wildcards inside B
  let W_B : Finset (Fin k) := B.filter fun t => y t = qStar
  let Z0 : Finset (Fin k) := Finset.univ.filter fun t : Fin k => t ∉ B ∧ y t = qZero
  let Z1 : Finset (Fin k) := Finset.univ.filter fun t : Fin k => t ∉ B ∧ y t = qOne
  have hS_out : (specSet y \ B).card = 2 * A := by
    have heq : specSet y \ B = Z0 ∪ Z1 := by
      ext t
      simp only [Finset.mem_sdiff, specSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Z0, Z1]
      constructor
      · rintro ⟨hne, htB⟩
        rcases fin3_cases (y t) with h | h | h
        · exact Or.inl ⟨htB, h⟩
        · exact Or.inr ⟨htB, h⟩
        · exact absurd h hne
      · rintro (⟨htB, h0⟩ | ⟨htB, h1⟩)
        · exact ⟨by rw [h0]; decide, htB⟩
        · exact ⟨by rw [h1]; decide, htB⟩
    have hdisj : Disjoint Z0 Z1 := by
      rw [Finset.disjoint_left]; intro t h0 h1
      have e0 := (Finset.mem_filter.mp h0).2.2
      have e1 := (Finset.mem_filter.mp h1).2.2
      rw [e0] at e1; exact absurd e1 (by decide)
    rw [heq, Finset.card_union_of_disjoint hdisj, hbal.1, hbal.2]; omega
  have hS_in : (specSet y ∩ B).card = S - 2 * A := by
    have h := Finset.card_sdiff_add_card_inter (specSet y) B
    rw [hS_out, hyS] at h; omega
  have hWB_card : W_B.card = B_sz - (S - 2 * A) := by
    have heq : W_B = B \ (specSet y ∩ B) := by
      ext t; simp [W_B, specSet]
    rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right, hB, hS_in]
  let Opt : Finset (Fin k) := if ε then Z1 else Z0
  let Forc : Finset (Fin k) := if ε then Z0 else Z1
  have hOpt_card : Opt.card = A := by cases ε <;> dsimp [Opt, Z0, Z1] <;> [exact hbal.1;
    exact hbal.2]
  have hForc_card : Forc.card = A := by cases ε <;> dsimp [Forc, Z0, Z1] <;> [exact hbal.2;
    exact hbal.1]
  have hDisjOF : Disjoint Forc Opt := by
    rw [Finset.disjoint_left]; intro t h1 h2
    cases ε <;> simp only [Forc, Opt, ite_true, ite_false, Bool.false_eq_true, Z0, Z1,
      Finset.mem_filter] at h1 h2
    · have e1 := h1.2.2; have e2 := h2.2.2; rw [e1] at e2; exact absurd e2 (by decide)
    · have e1 := h1.2.2; have e2 := h2.2.2; rw [e1] at e2; exact absurd e2 (by decide)
  -- Map `σ` injectively into `(W_B → Fin 2) × (Opt.powersetCard u)`
  have htarget_card :
      Fintype.card ((W_B → Fin 2) × {T : Finset (Fin k) // T ∈ Opt.powersetCard u}) =
        2 ^ (B_sz - (S - 2 * A)) * A.choose u := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hWB_card,
      Fintype.card_coe, Finset.card_powersetCard, hOpt_card]
  rw [← htarget_card]
  have hmem_pow : ∀ σ : BinStr k,
      gateColor B σ = A + u → dRight B ε σ y ≠ 0 →
      (Opt.filter fun t => σ t = 0) ∈ Opt.powersetCard u := by
    intro σ hcol hne
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    have hfac : ∀ t : Fin k,
        (if t ∈ B then eLookR else if ε then tPlusR else tMinusR) (σ t) (y t) ≠ 0 :=
      fun t hz => hne (Finset.prod_eq_zero (Finset.mem_univ t) hz)
    let G0 := Finset.univ.filter fun t : Fin k => t ∉ B ∧ σ t = 0
    have hG0_eq : G0 = Forc ∪ (Opt.filter fun t => σ t = 0) := by
      ext t
      simp only [G0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      cases ε <;> simp only [Forc, Opt, ite_true, ite_false, Bool.false_eq_true, Z0, Z1,
        Finset.mem_filter, Finset.mem_univ, true_and]
      · constructor
        · rintro ⟨htB, hσ0⟩
          have hf := hfac t
          simp only [htB, ite_false, Bool.false_eq_true, hσ0] at hf
          rcases fin3_cases (y t) with h | h | h
          · exact Or.inr ⟨⟨htB, h⟩, hσ0⟩
          · exact Or.inl ⟨htB, h⟩
          · rw [h] at hf; exact absurd (by decide : tMinusR 0 qStar = 0) hf
        · rintro (⟨htB, hy1⟩ | ⟨⟨htB, _⟩, hσ0⟩)
          · have hf := hfac t
            simp only [htB, ite_false, Bool.false_eq_true, hy1] at hf
            rcases fin2_cases (σ t) with h | h
            · exact ⟨htB, h⟩
            · rw [h] at hf; exact absurd (by decide : tMinusR 1 qOne = 0) hf
          · exact ⟨htB, hσ0⟩
      · constructor
        · rintro ⟨htB, hσ0⟩
          have hf := hfac t
          simp only [htB, ite_false, ite_true, hσ0] at hf
          rcases fin3_cases (y t) with h | h | h
          · exact Or.inl ⟨htB, h⟩
          · exact Or.inr ⟨⟨htB, h⟩, hσ0⟩
          · rw [h] at hf; exact absurd (by decide : tPlusR 0 qStar = 0) hf
        · rintro (⟨htB, hy0⟩ | ⟨⟨htB, _⟩, hσ0⟩)
          · have hf := hfac t
            simp only [htB, ite_false, ite_true, hy0] at hf
            rcases fin2_cases (σ t) with h | h
            · exact ⟨htB, h⟩
            · rw [h] at hf; exact absurd (by decide : tPlusR 1 qZero = 0) hf
          · exact ⟨htB, hσ0⟩
    have hcard_G0 : G0.card = A + u := hcol
    rw [hG0_eq, Finset.card_union_of_disjoint (Disjoint.mono_right (Finset.filter_subset _ _)
      hDisjOF),
      hForc_card] at hcard_G0
    omega
  have hne_or : (Finset.univ.filter fun σ : BinStr k =>
      gateColor B σ = A + u ∧ dRight B ε σ y ≠ 0) = ∅ ∨
      (Opt.powersetCard u).Nonempty := by
    by_cases he : (Finset.univ.filter fun σ : BinStr k =>
        gateColor B σ = A + u ∧ dRight B ε σ y ≠ 0).Nonempty
    · obtain ⟨σ, hσ⟩ := he
      rw [Finset.mem_filter] at hσ
      exact Or.inr ⟨_, hmem_pow σ hσ.2.1 hσ.2.2⟩
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp he)
  rcases hne_or with hempty | ⟨T0, hT0⟩
  · rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  refine Finset.card_le_card_of_injOn
    (fun σ => (fun t : W_B => σ t.1,
      if h : (Opt.filter fun t => σ t = 0) ∈ Opt.powersetCard u
      then ⟨Opt.filter fun t => σ t = 0, h⟩
      else ⟨T0, hT0⟩)) ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hσ₁ hσ₂
    have hm1 := hmem_pow σ₁ hσ₁.2.1 hσ₁.2.2
    have hm2 := hmem_pow σ₂ hσ₂.2.1 hσ₂.2.2
    simp only [hm1, hm2, dite_true, Prod.mk.injEq, Subtype.mk.injEq] at heq
    rcases heq with ⟨heqW, heqOpt⟩
    have hfac1 : ∀ t : Fin k,
        (if t ∈ B then eLookR else if ε then tPlusR else tMinusR) (σ₁ t) (y t) ≠ 0 :=
      fun t hz => hσ₁.2.2 (Finset.prod_eq_zero (Finset.mem_univ t) hz)
    have hfac2 : ∀ t : Fin k,
        (if t ∈ B then eLookR else if ε then tPlusR else tMinusR) (σ₂ t) (y t) ≠ 0 :=
      fun t hz => hσ₂.2.2 (Finset.prod_eq_zero (Finset.mem_univ t) hz)
    ext t
    by_cases htB : t ∈ B
    · by_cases hstar : y t = qStar
      · have htW : t ∈ W_B := Finset.mem_filter.mpr ⟨htB, hstar⟩
        exact congr_arg Fin.val (congr_fun heqW ⟨t, htW⟩)
      · have f1 := hfac1 t; have f2 := hfac2 t
        simp only [htB, ite_true, eLookR, P₁, Matrix.of_apply, hstar, ite_false] at f1 f2
        have h1 : (σ₁ t).val = (y t).val := by by_contra hne; exact f1 (by simp [hne])
        have h2 : (σ₂ t).val = (y t).val := by by_contra hne; exact f2 (by simp [hne])
        omega
    · by_cases htOpt : t ∈ Opt
      · have hiff : σ₁ t = 0 ↔ σ₂ t = 0 := by
          have hmem1 : t ∈ Opt.filter (fun s => σ₁ s = 0) ↔ t ∈ Opt.filter (fun s => σ₂ s = 0) := by
            rw [heqOpt]
          simpa [htOpt] using hmem1
        rcases fin2_cases (σ₁ t) with h1 | h1 <;> rcases fin2_cases (σ₂ t) with h2 | h2 <;>
          simp_all
      · have f1 := hfac1 t; have f2 := hfac2 t
        simp only [htB, ite_false] at f1 f2
        cases ε
        · simp only [Bool.false_eq_true, ite_false] at f1 f2
          simp only [Opt, Bool.false_eq_true, ite_false, Z0, Finset.mem_filter, Finset.mem_univ,
            true_and, htB, not_false_eq_true, true_and] at htOpt
          exact congr_arg Fin.val (tMinusR_forced_eq (y t) htOpt (σ₁ t) (σ₂ t) f1 f2)
        · simp only [ite_true] at f1 f2
          simp only [Opt, ite_true, Z1, Finset.mem_filter, Finset.mem_univ,
            true_and, htB, not_false_eq_true, true_and] at htOpt
          exact congr_arg Fin.val (tPlusR_forced_eq (y t) htOpt (σ₁ t) (σ₂ t) f1 f2)

/-- Left-degree bound for a single color `j` of `D_B^ε` on a string `x`:
if `ε = true` (resp. `false`), count is `C(z, j)` (resp. `C(C_sz - z, j)`), where
`z = |{t ∉ B : x_t = 0}|`. -/
private lemma card_dLeft_color_le {k j : ℕ} {B : Finset (Fin k)} (ε : Bool) (x : BinStr k) :
    (Finset.univ.filter fun σ : BinStr k => gateColor B σ = j ∧ dLeft B ε x σ ≠ 0).card ≤
      (Finset.univ.filter fun t : Fin k => t ∉ B ∧ x t = if ε then 0 else 1).card.choose j := by
  classical
  let Target : Finset (Fin k) := Finset.univ.filter fun t : Fin k => t ∉ B ∧ x t = if ε then 0
    else 1
  conv_rhs => rw [← Finset.card_powersetCard, ← Fintype.card_coe]
  have hmem_pow : ∀ σ : BinStr k, gateColor B σ = j → dLeft B ε x σ ≠ 0 →
      (Finset.univ.filter fun t : Fin k => t ∉ B ∧ σ t = 0) ∈ Target.powersetCard j := by
    intro σ hcol hne
    rw [Finset.mem_powersetCard]
    refine ⟨?_, hcol⟩
    intro t ht
    obtain ⟨_, htB, hσ0⟩ := Finset.mem_filter.mp ht
    have hfac : (if t ∈ B then eLookL else if ε then tPlusL else tMinusL) (x t) (σ t) ≠ 0 :=
      fun hz => hne (Finset.prod_eq_zero (Finset.mem_univ t) hz)
    simp only [htB, ite_false, hσ0] at hfac
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, htB, ?_⟩
    cases ε
    · simp only [Bool.false_eq_true, ite_false] at hfac ⊢
      rcases fin2_cases (x t) with hx | hx
      · rw [hx] at hfac; exact absurd (by decide : tMinusL 0 0 = 0) hfac
      · exact hx
    · simp only [ite_true] at hfac ⊢
      rcases fin2_cases (x t) with hx | hx
      · exact hx
      · rw [hx] at hfac; exact absurd (by decide : tPlusL 1 0 = 0) hfac
  -- Inject `σ` into `Target.powersetCard j` via `{t ∉ B : σ_t = 0}`
  have hne_or : (Finset.univ.filter fun σ : BinStr k =>
      gateColor B σ = j ∧ dLeft B ε x σ ≠ 0) = ∅ ∨
      (Target.powersetCard j).Nonempty := by
    by_cases he : (Finset.univ.filter fun σ : BinStr k =>
        gateColor B σ = j ∧ dLeft B ε x σ ≠ 0).Nonempty
    · obtain ⟨σ, hσ⟩ := he
      rw [Finset.mem_filter] at hσ
      exact Or.inr ⟨_, hmem_pow σ hσ.2.1 hσ.2.2⟩
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp he)
  rcases hne_or with hempty | ⟨T0, hT0⟩
  · rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  refine Finset.card_le_card_of_injOn
    (fun σ =>
      if h : (Finset.univ.filter fun t : Fin k => t ∉ B ∧ σ t = 0) ∈ Target.powersetCard j
      then ⟨Finset.univ.filter fun t : Fin k => t ∉ B ∧ σ t = 0, h⟩
      else ⟨T0, hT0⟩) ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hσ₁ hσ₂
    have hm1 := hmem_pow σ₁ hσ₁.2.1 hσ₁.2.2
    have hm2 := hmem_pow σ₂ hσ₂.2.1 hσ₂.2.2
    simp only [hm1, hm2, dite_true, Subtype.mk.injEq] at heq
    ext t
    by_cases htB : t ∈ B
    · have f1 : eLookL (x t) (σ₁ t) ≠ 0 := by
        have h := fun hz => hσ₁.2.2 (Finset.prod_eq_zero (Finset.mem_univ t) hz)
        simpa [htB] using h
      have f2 : eLookL (x t) (σ₂ t) ≠ 0 := by
        have h := fun hz => hσ₂.2.2 (Finset.prod_eq_zero (Finset.mem_univ t) hz)
        simpa [htB] using h
      exact congr_arg Fin.val (eLookL_inj (x t) (σ₁ t) (σ₂ t) f1 f2)
    · have hiff : σ₁ t = 0 ↔ σ₂ t = 0 := by
        have hmem := Finset.ext_iff.mp heq t
        simpa [htB] using hmem
      rcases fin2_cases (σ₁ t) with h1 | h1 <;> rcases fin2_cases (σ₂ t) with h2 | h2 <;> simp_all

/-- Exact count of balanced `(B, φ)` pairs for a fixed query `y ∈ QuerySlice k S`. -/
private lemma card_balanced_pairs {k A B_sz C_sz S : ℕ} (hBC : B_sz + C_sz = k)
    (h2AC : 2 * A ≤ C_sz) (y : QuerySlice k S) :
    ((Finset.univ.powersetCard B_sz ×ˢ (Finset.univ : Finset (BinStr k))).filter
      fun p => isBalanced A p.1 (flipY p.2 y.1)).card =
      S.choose (2 * A) * (k - S).choose (C_sz - 2 * A) * (2 * A).choose A * 2 ^ (k - 2 * A) := by
  classical
  -- Group by `B ∈ powersetCard B_sz`
  rw [Finset.card_filter, Finset.sum_product]
  have hinner : ∀ B ∈ Finset.univ.powersetCard B_sz,
      (∑ φ : BinStr k, if isBalanced A B (flipY φ y.1) then 1 else 0) =
        if (specSet y.1 \ B).card = 2 * A then (2 * A).choose A * 2 ^ (k - 2 * A) else 0 := by
    intro B hB
    rw [← Finset.card_filter]
    set U : Finset (Fin k) := specSet y.1 \ B
    by_cases hU : U.card = 2 * A
    · rw [ite_eq_left hU]
      -- Count `φ : BinStr k` with `|{t ∈ U : flipQ (φ t) (y t) = qZero}| = A`
      have hiff : ∀ φ : BinStr k, isBalanced A B (flipY φ y.1) ↔
          (U.filter fun t => flipQ (φ t) (y.1 t) = qZero).card = A := by
        intro φ
        have hZ0 : (Finset.univ.filter fun t : Fin k => t ∉ B ∧ flipY φ y.1 t = qZero) =
            U.filter fun t => flipQ (φ t) (y.1 t) = qZero := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [U, flipY]
          simp only [Finset.mem_sdiff, specSet, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨htB, h0⟩
            refine ⟨⟨?_, htB⟩, h0⟩
            exact (flipQ_ne_qStar _ _).mp (by rw [h0]; decide)
          · rintro ⟨⟨_, htB⟩, h0⟩; exact ⟨htB, h0⟩
        have hZ1 : (Finset.univ.filter fun t : Fin k => t ∉ B ∧ flipY φ y.1 t = qOne) =
            U.filter fun t => flipQ (φ t) (y.1 t) ≠ qZero := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [U, flipY]
          simp only [Finset.mem_sdiff, specSet, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨htB, h1⟩
            refine ⟨⟨?_, htB⟩, by rw [h1]; decide⟩
            exact (flipQ_ne_qStar _ _).mp (by rw [h1]; decide)
          · rintro ⟨⟨hne, htB⟩, hne0⟩
            exact ⟨htB, flipQ_eq_qOne_of_ne (φ t) (y.1 t) hne hne0⟩
        have hsumU : (U.filter fun t => flipQ (φ t) (y.1 t) = qZero).card +
            (U.filter fun t => flipQ (φ t) (y.1 t) ≠ qZero).card = 2 * A := by
          rw [← hU]
          have hdisj : Disjoint (U.filter fun t => flipQ (φ t) (y.1 t) = qZero)
              (U.filter fun t => flipQ (φ t) (y.1 t) ≠ qZero) := by
            rw [Finset.disjoint_left]; intro t h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1; ext t; by_cases h : flipQ (φ t) (y.1 t) = qZero <;> simp [h]
        unfold isBalanced
        rw [hZ0, hZ1]
        omega
      simp_rw [hiff]
      -- Biject `{φ | |{t ∈ U : flipQ (φ t) (y t) = 0}| = A}` with `(U.powersetCard A) ×
      -- (Uᶜ → Fin 2)`
      have hcard_rhs :
          Fintype.card ({T : Finset (Fin k) // T ∈ U.powersetCard A} ×
            ((Finset.univ \ U : Finset (Fin k)) → Fin 2)) =
            (2 * A).choose A * 2 ^ (k - 2 * A) := by
        rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard, hU,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hU]
      rw [← hcard_rhs]
      refine Finset.card_bij
        (fun φ hφ => (⟨U.filter fun t => flipQ (φ t) (y.1 t) = qZero,
            Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp hφ).2⟩⟩,
          fun t => φ t.1)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro φ₁ _ φ₂ _ heq
        simp only [Prod.mk.injEq, Subtype.mk.injEq] at heq
        ext t
        by_cases htU : t ∈ U
        · have hne : y.1 t ≠ qStar := (Finset.mem_filter.mp (Finset.mem_sdiff.mp htU).1).2
          have hiff0 : flipQ (φ₁ t) (y.1 t) = qZero ↔ flipQ (φ₂ t) (y.1 t) = qZero := by
            have := Finset.ext_iff.mp heq.1 t
            simpa [htU] using this
          exact congr_arg Fin.val (flipQ_inj (y.1 t) hne (φ₁ t) (φ₂ t) hiff0)
        · have htc : t ∈ (Finset.univ \ U : Finset (Fin k)) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htU⟩
          exact congr_arg Fin.val (congr_fun heq.2 ⟨t, htc⟩)
      · rintro ⟨⟨T, hT⟩, ψ⟩ _
        rw [Finset.mem_powersetCard] at hT
        let φ : BinStr k := fun t =>
          if htU : t ∈ U then
            if (y.1 t = qZero ∧ t ∈ T) ∨ (y.1 t = qOne ∧ t ∉ T) then 0 else 1
          else ψ ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htU⟩⟩
        have hfilt : (U.filter fun t => flipQ (φ t) (y.1 t) = qZero) = T := by
          ext t
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨htU, h0⟩
            have hne : y.1 t ≠ qStar := (Finset.mem_filter.mp (Finset.mem_sdiff.mp htU).1).2
            dsimp only [φ] at h0; rw [dite_eq_left htU] at h0
            rcases fin3_cases (y.1 t) with hq | hq | hq
            · rw [hq] at h0; by_cases htT : t ∈ T <;> simp_all [flipQ, qZero, qOne, qStar]
            · rw [hq] at h0; by_cases htT : t ∈ T <;> simp_all [flipQ, qZero, qOne, qStar]
            · exact absurd hq hne
          · intro htT
            have htU : t ∈ U := hT.1 htT
            have hne : y.1 t ≠ qStar := (Finset.mem_filter.mp (Finset.mem_sdiff.mp htU).1).2
            refine ⟨htU, ?_⟩
            dsimp only [φ]; rw [dite_eq_left htU]
            rcases fin3_cases (y.1 t) with hq | hq | hq
            · rw [hq]; simp [htT, flipQ, qZero, qOne, qStar]
            · rw [hq]; simp [htT, flipQ, qZero, qOne, qStar]
            · exact absurd hq hne
        refine ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hfilt, hT.2]⟩, ?_⟩
        ext : 1
        · exact Subtype.ext hfilt
        · ext ⟨t, ht⟩
          have htU : t ∉ U := (Finset.mem_sdiff.mp ht).2
          simp [φ, htU]
    · rw [ite_eq_right hU]
      apply Finset.card_eq_zero.mpr
      rw [Finset.filter_eq_empty_iff]
      intro φ _ hbal
      apply hU
      have hdisj : Disjoint (Finset.univ.filter fun t : Fin k => t ∉ B ∧ flipY φ y.1 t = qZero)
          (Finset.univ.filter fun t : Fin k => t ∉ B ∧ flipY φ y.1 t = qOne) := by
        rw [Finset.disjoint_left]; intro t h0 h1
        have e0 := (Finset.mem_filter.mp h0).2.2
        have e1 := (Finset.mem_filter.mp h1).2.2
        rw [e0] at e1; exact absurd e1 (by decide)
      have heq : U = (Finset.univ.filter fun t : Fin k => t ∉ B ∧ flipY φ y.1 t = qZero) ∪
          (Finset.univ.filter fun t : Fin k => t ∉ B ∧ flipY φ y.1 t = qOne) := by
        ext t
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [U, flipY]
        simp only [Finset.mem_sdiff, specSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have hfm := flipQ_mem_iff (φ t) (y.1 t)
        tauto
      rw [heq, Finset.card_union_of_disjoint hdisj, hbal.1, hbal.2]; omega
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, mul_assoc (S.choose (2 * A) * (k - S).choose (C_sz - 2 * A))]
  congr 1
  -- Count `B ∈ powersetCard B_sz` with `|(specSet y) \ B| = 2A`
  -- Biject with `(specSet y).powersetCard (2A) × (Finset.univ \ specSet y).powersetCard
  -- (C_sz - 2A)` via `B ↦ (Bᶜ ∩ S, Bᶜ \ S)`
  have hcomp_card : (Finset.univ \ specSet y.1 : Finset (Fin k)).card = k - S := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, y.2]
  have hcard_prod : ((specSet y.1).powersetCard (2 * A) ×ˢ
      (Finset.univ \ specSet y.1).powersetCard (C_sz - 2 * A)).card =
      S.choose (2 * A) * (k - S).choose (C_sz - 2 * A) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, y.2, hcomp_card]
  rw [← hcard_prod]
  refine Finset.card_bij (fun B _ => (specSet y.1 \ B, (Finset.univ \ specSet y.1) \ B)) ?_ ?_ ?_
  · intro B hB
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hB
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
    have hBc_card : (Finset.univ \ B).card = C_sz := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hB.1.2]; omega
    have hdisj : Disjoint (specSet y.1 \ B) ((Finset.univ \ specSet y.1) \ B) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_sdiff.mp h1).1
    have hunion : (specSet y.1 \ B) ∪ ((Finset.univ \ specSet y.1) \ B) = Finset.univ \ B := by
      ext t; by_cases ht : t ∈ specSet y.1 <;> simp [ht]
    have hcard2 : ((Finset.univ \ specSet y.1) \ B).card = C_sz - 2 * A := by
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, hBc_card, hB.2] at this; omega
    exact ⟨⟨Finset.sdiff_subset, hB.2⟩, ⟨Finset.sdiff_subset, hcard2⟩⟩
  · intro B₁ _ B₂ _ heq
    simp only [Prod.mk.injEq] at heq
    have hc1 : Finset.univ \ B₁ = (specSet y.1 \ B₁) ∪ ((Finset.univ \ specSet y.1) \ B₁) := by
      ext t; by_cases ht : t ∈ specSet y.1 <;> simp [ht]
    have hc2 : Finset.univ \ B₂ = (specSet y.1 \ B₂) ∪ ((Finset.univ \ specSet y.1) \ B₂) := by
      ext t; by_cases ht : t ∈ specSet y.1 <;> simp [ht]
    have hceq : Finset.univ \ B₁ = Finset.univ \ B₂ := by rw [hc1, hc2, heq.1, heq.2]
    ext t
    have hmem : t ∉ B₁ ↔ t ∉ B₂ := by simpa using Finset.ext_iff.mp hceq t
    exact not_iff_not.mp hmem
  · rintro ⟨U₁, U₂⟩ hU
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hU
    have hdisj : Disjoint U₁ U₂ := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact (Finset.mem_sdiff.mp (hU.2.1 h2)).2 (hU.1.1 h1)
    let B : Finset (Fin k) := Finset.univ \ (U₁ ∪ U₂)
    have hB_card : B.card = B_sz := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hdisj, hU.1.2, hU.2.2]
      omega
    have h1 : specSet y.1 \ B = U₁ := by
      ext t
      simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_union]
      constructor
      · rintro ⟨htS, ht1 | ht2⟩
        · exact ht1
        · exact absurd htS (Finset.mem_sdiff.mp (hU.2.1 ht2)).2
      · intro ht1; exact ⟨hU.1.1 ht1, Or.inl ht1⟩
    have h2 : (Finset.univ \ specSet y.1) \ B = U₂ := by
      ext t
      simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_union]
      constructor
      · rintro ⟨htS, ht1 | ht2⟩
        · exact absurd (hU.1.1 ht1) htS
        · exact ht2
      · intro ht2; exact ⟨(Finset.mem_sdiff.mp (hU.2.1 ht2)).2, Or.inr ht2⟩
    refine ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB_card⟩,
      by rw [h1, hU.1.2]⟩, by simp [h1, h2]⟩

private lemma rpow_twelve_gt_eight {τ : ℝ} (hτ : (57 : ℝ) / 125 ≤ τ) :
    (8 : ℝ) ^ (1 - τ) ≤ (12 : ℝ) ^ τ := by
  have h125 : (8 : ℝ) ^ (68 : ℕ) < (12 : ℝ) ^ (57 : ℕ) := by norm_num
  have hroot : (8 : ℝ) ^ ((68 : ℝ) / 125) ≤ (12 : ℝ) ^ ((57 : ℝ) / 125) := by
    have hpow : ((8 : ℝ) ^ ((68 : ℝ) / 125)) ^ (125 : ℕ) ≤ ((12 : ℝ) ^ ((57 : ℝ) / 125)) ^
      (125 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have h1 : (68 : ℝ) / 125 * (125 : ℕ) = (68 : ℕ) := by norm_num
      have h2 : (57 : ℝ) / 125 * (125 : ℕ) = (57 : ℕ) := by norm_num
      rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast]
      exact h125.le
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by norm_num) _) (by norm_num : 125 ≠ 0)
    linarith
  calc (8 : ℝ) ^ (1 - τ) ≤ (8 : ℝ) ^ ((68 : ℝ) / 125) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ (12 : ℝ) ^ ((57 : ℝ) / 125) := hroot
    _ ≤ (12 : ℝ) ^ τ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hτ

private lemma p_bal_lower_bound
    {a c : ℝ} (ha0 : 0 < a) (hc0 : 0 < c) (hc1 : c < 1)
    {k S A C_sz : ℕ} (hk : 1 ≤ k) (hSk : S ≤ k) (hA_pos : 1 ≤ A)
    (hC_le : C_sz ≤ k) (h2AC : 2 * A ≤ C_sz) (h2A_S : 2 * A ≤ S) (hC2A_kS : C_sz - 2 * A ≤ k - S)
    (hA : (A : ℝ) = a * (k : ℝ)) (hC_szR : (C_sz : ℝ) = c * (k : ℝ))
    (h2a_s : 2 * a < (S : ℝ) / (k : ℝ))
    (hc2a_1s : c - 2 * a < 1 - (S : ℝ) / (k : ℝ)) :
    ((k : ℝ) + 1)⁻¹ ^ 3 * (2 : ℝ) ^ (-kappa a c ((S : ℝ) / (k : ℝ)) * (k : ℝ)) ≤
      ((S.choose (2 * A) : ℝ) * ((k - S).choose (C_sz - 2 * A) : ℝ) / (k.choose C_sz : ℝ)) *
        (((2 * A).choose A : ℝ) / (2 : ℝ) ^ (2 * A)) := by
  set s : ℝ := (S : ℝ) / (k : ℝ)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hb1 : (2 : ℝ) ^ h2 S ((2 * A : ℕ) : ℝ) / ((k : ℝ) + 1) ≤ (S.choose (2 * A) : ℝ) := by
    calc (2 : ℝ) ^ h2 S ((2 * A : ℕ) : ℝ) / ((k : ℝ) + 1)
        ≤ (2 : ℝ) ^ h2 S ((2 * A : ℕ) : ℝ) / ((S : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by
            exact_mod_cast Nat.add_le_add_right hSk 1)
      _ ≤ (S.choose (2 * A) : ℝ) := two_rpow_h2_div_le_choose h2A_S
  have hb2 : (2 : ℝ) ^ h2 ((k - S : ℕ) : ℝ) ((C_sz - 2 * A : ℕ) : ℝ) / ((k : ℝ) + 1) ≤
      ((k - S).choose (C_sz - 2 * A) : ℝ) := by
    calc (2 : ℝ) ^ h2 ((k - S : ℕ) : ℝ) ((C_sz - 2 * A : ℕ) : ℝ) / ((k : ℝ) + 1)
        ≤ (2 : ℝ) ^ h2 ((k - S : ℕ) : ℝ) ((C_sz - 2 * A : ℕ) : ℝ) / (((k - S : ℕ) : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by
            exact_mod_cast Nat.add_le_add_right (Nat.sub_le k S) 1)
      _ ≤ ((k - S).choose (C_sz - 2 * A) : ℝ) := two_rpow_h2_div_le_choose hC2A_kS
  have hb3 : (k.choose C_sz : ℝ) ≤ (2 : ℝ) ^ h2 k C_sz := choose_le_two_rpow_h2 hC_le
  have hb4 : (1 : ℝ) / ((k : ℝ) + 1) ≤ ((2 * A).choose A : ℝ) / (2 : ℝ) ^ (2 * A) := by
    have hlb := two_rpow_h2_div_le_choose (u := 2 * A) (v := A) (by omega)
    have hh2A : h2 ((2 * A : ℕ) : ℝ) A = ((2 * A : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact h2_double (Nat.cast_pos.mpr (by omega))
    rw [hh2A, Real.rpow_natCast] at hlb
    have h2Ak : ((2 * A : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have : 2 * A ≤ k := le_trans h2A_S hSk
      exact_mod_cast Nat.add_le_add_right this 1
    have hdiv : (2 : ℝ) ^ (2 * A) / ((k : ℝ) + 1) ≤ ((2 * A).choose A : ℝ) :=
      le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h2Ak) hlb
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hdiv
    linarith
  have hh2_k : h2 k C_sz = (k : ℝ) * binEnt c := by
    have h1k : (k : ℝ) = (k : ℝ) * 1 := by ring
    rw [h1k, hC_szR, mul_comm c (k : ℝ)]
    simpa [binEnt] using h2_mul_pos (by norm_num) hc0.le hc1.le hk_pos
  have hh2_S : h2 S ((2 * A : ℕ) : ℝ) = (k : ℝ) * h2 s (2 * a) := by
    have hSe : (S : ℝ) = (k : ℝ) * s := by dsimp [s]; field_simp [hk_pos.ne']
    have h2Ae : ((2 * A : ℕ) : ℝ) = (k : ℝ) * (2 * a) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hA]; ring
    rw [hSe, h2Ae]
    exact h2_mul_pos (by positivity) (by linarith) h2a_s.le hk_pos
  have hh2_kS : h2 ((k - S : ℕ) : ℝ) ((C_sz - 2 * A : ℕ) : ℝ) = (k : ℝ) * h2 (1 - s) (c - 2 * a)
    := by
    have hkSe : ((k - S : ℕ) : ℝ) = (k : ℝ) * (1 - s) := by
      rw [Nat.cast_sub hSk]; dsimp [s]; field_simp [hk_pos.ne']
    have hCe : ((C_sz - 2 * A : ℕ) : ℝ) = (k : ℝ) * (c - 2 * a) := by
      rw [Nat.cast_sub h2AC, hC_szR, Nat.cast_mul, Nat.cast_ofNat, hA]; ring
    have hc2a_nn : 0 ≤ c - 2 * a := by
      have : (0 : ℝ) ≤ ((C_sz - 2 * A : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [hCe] at this
      exact nonneg_of_mul_nonneg_right this hk_pos
    rw [hkSe, hCe]
    exact h2_mul_pos (by linarith) hc2a_nn hc2a_1s.le hk_pos
  have hpow_comb :
      (2 : ℝ) ^ (-kappa a c s * (k : ℝ)) =
        (2 : ℝ) ^ h2 S ((2 * A : ℕ) : ℝ) * (2 : ℝ) ^ h2 ((k - S : ℕ) : ℝ) ((C_sz - 2 * A : ℕ) : ℝ) /
          (2 : ℝ) ^ h2 k C_sz := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_sub (by norm_num), hh2_S, hh2_kS, hh2_k]
    congr 1; unfold kappa; ring
  have hprod12 : (2 : ℝ) ^ h2 S ((2 * A : ℕ) : ℝ) * (2 : ℝ) ^ h2 ((k - S : ℕ) : ℝ)
    ((C_sz - 2 * A : ℕ) : ℝ) /
      ((k : ℝ) + 1) ^ 2 ≤ (S.choose (2 * A) : ℝ) * ((k - S).choose (C_sz - 2 * A) : ℝ) := by
    calc (2 : ℝ) ^ h2 S ((2 * A : ℕ) : ℝ) * (2 : ℝ) ^ h2 ((k - S : ℕ) : ℝ) ((C_sz - 2 * A : ℕ) :
      ℝ) /
          ((k : ℝ) + 1) ^ 2
        = ((2 : ℝ) ^ h2 S ((2 * A : ℕ) : ℝ) / ((k : ℝ) + 1)) *
          ((2 : ℝ) ^ h2 ((k - S : ℕ) : ℝ) ((C_sz - 2 * A : ℕ) : ℝ) / ((k : ℝ) + 1)) := by
            field_simp
      _ ≤ (S.choose (2 * A) : ℝ) * ((k - S).choose (C_sz - 2 * A) : ℝ) :=
          mul_le_mul hb1 hb2 (by positivity) (by positivity)
  have hdiv3 : (2 : ℝ) ^ (-kappa a c s * (k : ℝ)) / ((k : ℝ) + 1) ^ 2 ≤
      (S.choose (2 * A) : ℝ) * ((k - S).choose (C_sz - 2 * A) : ℝ) / (k.choose C_sz : ℝ) := by
    rw [hpow_comb]
    have hck_pos : (0 : ℝ) < (k.choose C_sz : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hC_le)
    calc (2 : ℝ) ^ h2 S ((2 * A : ℕ) : ℝ) * (2 : ℝ) ^ h2 ((k - S : ℕ) : ℝ) ((C_sz - 2 * A : ℕ) :
      ℝ) /
          (2 : ℝ) ^ h2 k C_sz / ((k : ℝ) + 1) ^ 2
        = ((2 : ℝ) ^ h2 S ((2 * A : ℕ) : ℝ) * (2 : ℝ) ^ h2 ((k - S : ℕ) : ℝ) ((C_sz - 2 * A : ℕ) :
          ℝ) /
            ((k : ℝ) + 1) ^ 2) / (2 : ℝ) ^ h2 k C_sz := by ring
      _ ≤ ((S.choose (2 * A) : ℝ) * ((k - S).choose (C_sz - 2 * A) : ℝ)) / (k.choose C_sz : ℝ) :=
          div_le_div₀ (by positivity) hprod12 hck_pos hb3
  calc ((k : ℝ) + 1)⁻¹ ^ 3 * (2 : ℝ) ^ (-kappa a c s * (k : ℝ))
      = ((2 : ℝ) ^ (-kappa a c s * (k : ℝ)) / ((k : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
          field_simp
    _ ≤ ((S.choose (2 * A) : ℝ) * ((k - S).choose (C_sz - 2 * A) : ℝ) / (k.choose C_sz : ℝ)) *
        (((2 * A).choose A : ℝ) / (2 : ℝ) ^ (2 * A)) :=
        mul_le_mul hdiv3 hb4 (by positivity) (by positivity)

private lemma holder_binom_bound {A C_half : ℕ} (h2A_Ch : 2 * A ≤ C_half)
    {τ : ℝ} (hτ : τ ∈ Set.Icc ((57 : ℝ) / 125) 1) :
    ∑ u : Fin (A + 1), (C_half.choose (A + u.val) : ℝ) ^ τ * (A.choose u.val : ℝ) ^ (1 - τ) ≤
      (12 : ℝ) ^ (2 * τ * (A : ℝ)) *
        ((13 : ℝ) / 12) ^ (τ * (C_half : ℝ)) *
        ((9 : ℝ) / 8) ^ ((1 - τ) * (A : ℝ)) := by
  have hτ0 : 0 ≤ τ := le_trans (by norm_num) hτ.1
  have h12_ge_8 : (8 : ℝ) ^ (1 - τ) ≤ (12 : ℝ) ^ τ := rpow_twelve_gt_eight hτ.1
  have hstep1 :
      ∑ u : Fin (A + 1), (C_half.choose (A + u.val) : ℝ) ^ τ * (A.choose u.val : ℝ) ^ (1 - τ) ≤
        (12 : ℝ) ^ (2 * τ * (A : ℝ)) * (8 : ℝ) ^ (-(1 - τ) * (A : ℝ)) *
          ∑ u : Fin (A + 1),
            ((C_half.choose (A + u.val) : ℝ) * ((1 : ℝ) / 12) ^ (A + u.val)) ^ τ *
              ((A.choose u.val : ℝ) * (8 : ℝ) ^ u.val) ^ (1 - τ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have hfactor :
        ((C_half.choose (A + u.val) : ℝ) * ((1 : ℝ) / 12) ^ (A + u.val)) ^ τ *
          ((A.choose u.val : ℝ) * (8 : ℝ) ^ u.val) ^ (1 - τ) =
        (12 : ℝ) ^ (-τ * ((A + u.val : ℕ) : ℝ)) * (8 : ℝ) ^ ((1 - τ) * (u.val : ℝ)) *
          ((C_half.choose (A + u.val) : ℝ) ^ τ * (A.choose u.val : ℝ) ^ (1 - τ)) := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
        Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
        ← Real.rpow_natCast ((1 : ℝ) / 12), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (8 : ℝ), ← Real.rpow_mul (by norm_num)]
      have hinv12 : ((1 : ℝ) / 12) ^ (((A + u.val : ℕ) : ℝ) * τ) =
          (12 : ℝ) ^ (-τ * ((A + u.val : ℕ) : ℝ)) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1; ring
      rw [hinv12, mul_comm (u.val : ℝ) (1 - τ)]
      ring
    rw [hfactor, ← mul_assoc]
    have hweight_ge1 : 1 ≤ (12 : ℝ) ^ (2 * τ * (A : ℝ)) * (8 : ℝ) ^ (-(1 - τ) * (A : ℝ)) *
        ((12 : ℝ) ^ (-τ * ((A + u.val : ℕ) : ℝ)) * (8 : ℝ) ^ ((1 - τ) * (u.val : ℝ))) := by
      have hcomb : (12 : ℝ) ^ (2 * τ * (A : ℝ)) * (8 : ℝ) ^ (-(1 - τ) * (A : ℝ)) *
          ((12 : ℝ) ^ (-τ * ((A + u.val : ℕ) : ℝ)) * (8 : ℝ) ^ ((1 - τ) * (u.val : ℝ))) =
          ((12 : ℝ) ^ τ / (8 : ℝ) ^ (1 - τ)) ^ (A - u.val) := by
        have huA : u.val ≤ A := Nat.lt_succ_iff.mp u.isLt
        rw [div_pow, ← Real.rpow_natCast ((12 : ℝ) ^ τ), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((8 : ℝ) ^ (1 - τ)), ← Real.rpow_mul (by norm_num),
          div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
        calc (12 : ℝ) ^ (2 * τ * (A : ℝ)) * (8 : ℝ) ^ (-(1 - τ) * (A : ℝ)) *
              ((12 : ℝ) ^ (-τ * ((A + u.val : ℕ) : ℝ)) * (8 : ℝ) ^ ((1 - τ) * (u.val : ℝ)))
            = ((12 : ℝ) ^ (2 * τ * (A : ℝ)) * (12 : ℝ) ^ (-τ * ((A + u.val : ℕ) : ℝ))) *
              ((8 : ℝ) ^ (-(1 - τ) * (A : ℝ)) * (8 : ℝ) ^ ((1 - τ) * (u.val : ℝ))) := by ring
          _ = (12 : ℝ) ^ (τ * ((A - u.val : ℕ) : ℝ)) *
              (8 : ℝ) ^ (-((1 - τ) * ((A - u.val : ℕ) : ℝ))) := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
                Nat.cast_add, Nat.cast_sub huA]
              congr 2 <;> ring
      rw [hcomb]
      exact one_le_pow₀ ((one_le_div (by positivity)).mpr h12_ge_8)
    calc (C_half.choose (A + u.val) : ℝ) ^ τ * (A.choose u.val : ℝ) ^ (1 - τ)
        = 1 * ((C_half.choose (A + u.val) : ℝ) ^ τ * (A.choose u.val : ℝ) ^ (1 - τ)) :=
          (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hweight_ge1 (by positivity)
  have hsum1 : ∑ u : Fin (A + 1), (C_half.choose (A + u.val) : ℝ) * ((1 : ℝ) / 12) ^ (A + u.val) ≤
      ((13 : ℝ) / 12) ^ C_half := by
    have hbin : ∑ j ∈ Finset.range (C_half + 1), (C_half.choose j : ℝ) * ((1 : ℝ) / 12) ^ j =
        ((13 : ℝ) / 12) ^ C_half := by
      have h := add_pow ((1 : ℝ) / 12) 1 C_half
      have h13 : (1 : ℝ) / 12 + 1 = 13 / 12 := by norm_num
      rw [h13] at h
      rw [h]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [← hbin]
    have hinj : Function.Injective (fun u : Fin (A + 1) => A + u.val) := fun _ _ h =>
      Fin.ext (Nat.add_left_cancel h)
    have hmap : ∑ u : Fin (A + 1), (C_half.choose (A + u.val) : ℝ) * ((1 : ℝ) / 12) ^ (A + u.val) =
        ∑ j ∈ Finset.univ.image (fun u : Fin (A + 1) => A + u.val),
          (C_half.choose j : ℝ) * ((1 : ℝ) / 12) ^ j := by
      rw [Finset.sum_image (fun u₁ _ u₂ _ h => hinj h)]
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity)
    intro j hj
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_range]
    have : u.val ≤ A := Nat.lt_succ_iff.mp u.isLt
    omega
  have hsum2 : ∑ u : Fin (A + 1), (A.choose u.val : ℝ) * (8 : ℝ) ^ u.val = (9 : ℝ) ^ A := by
    have h := add_pow (8 : ℝ) 1 A
    have h9 : (8 : ℝ) + 1 = 9 := by norm_num
    rw [h9] at h
    rw [h, Fin.sum_univ_eq_sum_range (fun j => (A.choose j : ℝ) * (8 : ℝ) ^ j)]
    refine Finset.sum_congr rfl fun j _ => by ring
  calc ∑ u : Fin (A + 1), (C_half.choose (A + u.val) : ℝ) ^ τ * (A.choose u.val : ℝ) ^ (1 - τ)
      ≤ (12 : ℝ) ^ (2 * τ * (A : ℝ)) * (8 : ℝ) ^ (-(1 - τ) * (A : ℝ)) *
          ((∑ u : Fin (A + 1), (C_half.choose (A + u.val) : ℝ) * ((1 : ℝ) / 12) ^ (A + u.val)) ^ τ *
            (∑ u : Fin (A + 1), (A.choose u.val : ℝ) * (8 : ℝ) ^ u.val) ^ (1 - τ)) := by
        refine le_trans hstep1 (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact finset_sum_rpow_mul_rpow_le Finset.univ hτ0 hτ.2
          (fun u _ => by positivity) (fun u _ => by positivity)
    _ ≤ (12 : ℝ) ^ (2 * τ * (A : ℝ)) * (8 : ℝ) ^ (-(1 - τ) * (A : ℝ)) *
          ((((13 : ℝ) / 12) ^ C_half) ^ τ * ((9 : ℝ) ^ A) ^ (1 - τ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hsum2]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (Finset.sum_nonneg fun u _ => by positivity) hsum1 hτ0)
          (by positivity)
    _ = (12 : ℝ) ^ (2 * τ * (A : ℝ)) *
          ((13 : ℝ) / 12) ^ (τ * (C_half : ℝ)) *
          ((9 : ℝ) / 8) ^ ((1 - τ) * (A : ℝ)) := by
        rw [← Real.rpow_natCast ((13 : ℝ) / 12), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (9 : ℝ), ← Real.rpow_mul (by norm_num),
          Real.div_rpow (by norm_num : (0 : ℝ) ≤ 9) (by norm_num : (0 : ℝ) ≤ 8),
          div_eq_mul_inv ((9 : ℝ) ^ ((1 - τ) * (A : ℝ))),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8),
          mul_comm (C_half : ℝ) τ, mul_comm (A : ℝ) (1 - τ)]
        have hneg : -(1 - τ) * (A : ℝ) = -((1 - τ) * (A : ℝ)) := by ring
        rw [hneg]; ring

private noncomputable def mirrorTrianglePart {k S A B_sz M : ℕ}
    (fam : Fin M → {B : Finset (Fin k) // B.card = B_sz} × BinStr k)
    (owner : QuerySlice k S → Fin M)
    (sgn : Fin M → BinStr k → Bool) (u : Fin (A + 1)) :
    PM1Subcircuit (BinStr k) (QuerySlice k S) :=
  let G := Fin M × Bool × BinStr k
  PM1Subcircuit.ofFintype
    (Matrix.of fun x (g : G) =>
      if gateColor (fam g.1).1.1 g.2.2 = A + u.val ∧ g.2.1 = sgn g.1 x then
        dLeft (fam g.1).1.1 g.2.1 (flipX (fam g.1).2 x) g.2.2
      else 0)
    (Matrix.of fun (g : G) y =>
      if gateColor (fam g.1).1.1 g.2.2 = A + u.val ∧ g.1 = owner y then
        dRight (fam g.1).1.1 g.2.1 g.2.2 (flipY (fam g.1).2 y.1)
      else 0)
    (fun x g => by
      dsimp only [Matrix.of_apply]
      split_ifs
      · exact dLeft_pm1 _ _ _ _
      · norm_num)
    (fun g y => by
      dsimp only [Matrix.of_apply]
      split_ifs
      · exact dRight_pm1 _ _ _ _
      · norm_num)

private lemma mirrorTrianglePart_sum {k S A B_sz M : ℕ}
    (fam : Fin M → {B : Finset (Fin k) // B.card = B_sz} × BinStr k)
    (owner : QuerySlice k S → Fin M)
    (sgn : Fin M → BinStr k → Bool)
    (howner : ∀ y, isBalanced A (fam (owner y)).1.1 (flipY (fam (owner y)).2 y.1)) :
    ∑ u : Fin (A + 1), (mirrorTrianglePart (A := A) fam owner sgn u).L *
      (mirrorTrianglePart (A := A) fam owner sgn u).R = sliceMat k S := by
  classical
  let part := mirrorTrianglePart (A := A) fam owner sgn
  change ∑ u, (part u).L * (part u).R = _
  ext x y
  rw [Matrix.sum_apply]
  have hterm : ∀ u : Fin (A + 1),
      ((part u).L * (part u).R) x y =
        ∑ σ ∈ Finset.univ.filter (fun σ : BinStr k => gateColor (fam (owner y)).1.1 σ = A +
          u.val),
          dLeft (fam (owner y)).1.1 (sgn (owner y) x) (flipX (fam (owner y)).2 x) σ *
            dRight (fam (owner y)).1.1 (sgn (owner y) x) σ (flipY (fam (owner y)).2 y.1) := by
    intro u
    let G := Fin M × Bool × BinStr k
    let L : Matrix (BinStr k) G ℤ := Matrix.of fun x g =>
      if gateColor (fam g.1).1.1 g.2.2 = A + u.val ∧ g.2.1 = sgn g.1 x then
        dLeft (fam g.1).1.1 g.2.1 (flipX (fam g.1).2 x) g.2.2 else 0
    let R : Matrix G (QuerySlice k S) ℤ := Matrix.of fun g y =>
      if gateColor (fam g.1).1.1 g.2.2 = A + u.val ∧ g.1 = owner y then
        dRight (fam g.1).1.1 g.2.1 g.2.2 (flipY (fam g.1).2 y.1) else 0
    have hL : ∀ x g, |L x g| ≤ 1 := by
      intro x g
      dsimp [L]
      split_ifs
      · exact dLeft_pm1 _ _ _ _
      · norm_num
    have hR : ∀ g y, |R g y| ≤ 1 := by
      intro g y
      dsimp [R]
      split_ifs
      · exact dRight_pm1 _ _ _ _
      · norm_num
    change ((PM1Subcircuit.ofFintype L R hL hR).L *
      (PM1Subcircuit.ofFintype L R hL hR).R) x y = _
    rw [PM1Subcircuit.ofFintype_mul L R hL hR]
    simp only [Matrix.mul_apply, L, R, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (owner y)]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single (sgn (owner y) x)]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hc : gateColor (fam (owner y)).1.1 σ = A + u.val <;> simp [hc]
      · intro ε _ hne; apply Finset.sum_eq_zero; intro σ _; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hne
      rw [Fintype.sum_prod_type]
      apply Finset.sum_eq_zero; intro ε _
      apply Finset.sum_eq_zero; intro σ _
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  -- Recombine the `A + 1` disjoint color classes into all `σ : BinStr k`
  have hrecomb :
      ∑ u : Fin (A + 1),
        ∑ σ ∈ Finset.univ.filter (fun σ : BinStr k => gateColor (fam (owner y)).1.1 σ = A +
          u.val),
          dLeft (fam (owner y)).1.1 (sgn (owner y) x) (flipX (fam (owner y)).2 x) σ *
            dRight (fam (owner y)).1.1 (sgn (owner y) x) σ (flipY (fam (owner y)).2 y.1) =
      ∑ σ : BinStr k,
        dLeft (fam (owner y)).1.1 (sgn (owner y) x) (flipX (fam (owner y)).2 x) σ *
          dRight (fam (owner y)).1.1 (sgn (owner y) x) σ (flipY (fam (owner y)).2 y.1) := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
      by_cases hR0 : dRight (fam (owner y)).1.1 (sgn (owner y) x) σ (flipY (fam
        (owner y)).2 y.1) = 0
      · simp [hR0]
      · exfalso
        have hb := dRight_ne_zero_color_bounds (howner y) hR0
        apply hnot
        refine Finset.mem_biUnion.mpr ⟨⟨gateColor (fam (owner y)).1.1 σ - A, by omega⟩,
          Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hne (Fin.ext (by omega))
  rw [hrecomb, dLeft_mul_dRight, partialMatchKron_flip]
  rfl

private lemma mirrorTrianglePart_maxDegL {k S A B_sz M C_half : ℕ}
    (fam : Fin M → {B : Finset (Fin k) // B.card = B_sz} × BinStr k)
    (owner : QuerySlice k S → Fin M)
    (hBC : B_sz + 2 * C_half = k) :
    let sgn : Fin M → BinStr k → Bool := fun i x =>
      decide ((Finset.univ.filter fun t : Fin k =>
        t ∉ (fam i).1.1 ∧ flipX (fam i).2 x t = 0).card ≤ C_half)
    ∀ u : Fin (A + 1), (mirrorTrianglePart (A := A) fam owner sgn u).maxDegL ≤
      M * C_half.choose (A + u.val) := by
  classical
  let sgn : Fin M → BinStr k → Bool := fun i x =>
    decide ((Finset.univ.filter fun t : Fin k => t ∉ (fam i).1.1 ∧ flipX (fam i).2 x t = 0).card ≤
      C_half)
  let G := Fin M × Bool × BinStr k
  let part := mirrorTrianglePart (A := A) fam owner sgn
  change ∀ u, (part u).maxDegL ≤ _
  intro u
  apply PM1Subcircuit.maxDegL_le
  intro x
  dsimp only [part, mirrorTrianglePart]
  rw [PM1Subcircuit.ofFintype_degL, Finset.card_filter]
  have hsplit : (∑ g : G,
      if (Matrix.of fun x (g : G) =>
        if gateColor (fam g.1).1.1 g.2.2 = A + u.val ∧ g.2.1 = sgn g.1 x then
          dLeft (fam g.1).1.1 g.2.1 (flipX (fam g.1).2 x) g.2.2
        else 0) x g ≠ 0 then 1 else 0) =
      ∑ i : Fin M, (Finset.univ.filter fun σ : BinStr k =>
        gateColor (fam i).1.1 σ = A + u.val ∧
          dLeft (fam i).1.1 (sgn i x) (flipX (fam i).2 x) σ ≠ 0).card := by
    have hcongr : (∑ g : G,
        if (Matrix.of fun x (g : G) =>
          if gateColor (fam g.1).1.1 g.2.2 = A + u.val ∧ g.2.1 = sgn g.1 x then
            dLeft (fam g.1).1.1 g.2.1 (flipX (fam g.1).2 x) g.2.2
          else 0) x g ≠ 0 then 1 else 0) =
        ∑ g : G,
        if (if gateColor (fam g.1).1.1 g.2.2 = A + u.val ∧ g.2.1 = sgn g.1 x then
          dLeft (fam g.1).1.1 g.2.1 (flipX (fam g.1).2 x) g.2.2
        else 0) ≠ 0 then 1 else 0 := by
      refine Finset.sum_congr rfl fun g _ => by simp only [Matrix.of_apply]; split_ifs <;> rfl
    rw [hcongr, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (sgn i x)]
    · rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h1 : gateColor (fam i).1.1 σ = A + u.val <;> simp [h1]
    · intro ε _ hne
      apply Finset.sum_eq_zero; intro σ _; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsplit]
  calc ∑ i : Fin M, (Finset.univ.filter fun σ : BinStr k =>
          gateColor (fam i).1.1 σ = A + u.val ∧
            dLeft (fam i).1.1 (sgn i x) (flipX (fam i).2 x) σ ≠ 0).card
      ≤ ∑ _i : Fin M, C_half.choose (A + u.val) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hle := card_dLeft_color_le (j := A + u.val) (B := (fam i).1.1) (sgn i x) (flipX
          (fam i).2 x)
        have hcard_le : (Finset.univ.filter fun t : Fin k =>
            t ∉ (fam i).1.1 ∧ flipX (fam i).2 x t = if sgn i x then 0 else 1).card ≤ C_half := by
          by_cases hs : (Finset.univ.filter fun t : Fin k =>
              t ∉ (fam i).1.1 ∧ flipX (fam i).2 x t = 0).card ≤ C_half
          · have hsgn : sgn i x = true := decide_eq_true hs
            simpa [hsgn] using hs
          · have hsgn : sgn i x = false := decide_eq_false hs
            simp only [hsgn, Bool.false_eq_true, ite_false]
            have hdisj : Disjoint
                (Finset.univ.filter fun t : Fin k => t ∉ (fam i).1.1 ∧ flipX (fam i).2 x t = 0)
                (Finset.univ.filter fun t : Fin k => t ∉ (fam i).1.1 ∧ flipX (fam i).2 x t = 1)
                  := by
              rw [Finset.disjoint_left]; intro t h0 h1
              have e0 := (Finset.mem_filter.mp h0).2.2
              have e1 := (Finset.mem_filter.mp h1).2.2
              rw [e0] at e1; exact absurd e1 (by decide)
            have hunion :
                (Finset.univ.filter fun t : Fin k => t ∉ (fam i).1.1 ∧ flipX (fam i).2 x t = 0) ∪
                (Finset.univ.filter fun t : Fin k => t ∉ (fam i).1.1 ∧ flipX (fam i).2 x t = 1) =
                Finset.univ \ (fam i).1.1 := by
              ext t
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_sdiff]
              rcases fin2_cases (flipX (fam i).2 x t) with h | h <;> simp [h]
            have htot := Finset.card_union_of_disjoint hdisj
            rw [hunion, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
              (fam i).1.2] at htot
            omega
        exact le_trans hle (Nat.choose_le_choose _ hcard_le)
    _ = M * C_half.choose (A + u.val) := by simp [Finset.sum_const]

private lemma mirrorTrianglePart_maxDegR {k S A B_sz M : ℕ}
    (fam : Fin M → {B : Finset (Fin k) // B.card = B_sz} × BinStr k)
    (owner : QuerySlice k S → Fin M)
    (sgn : Fin M → BinStr k → Bool)
    (howner : ∀ y, isBalanced A (fam (owner y)).1.1 (flipY (fam (owner y)).2 y.1)) :
    ∀ u : Fin (A + 1), (mirrorTrianglePart (A := A) fam owner sgn u).maxDegR ≤
      2 * 2 ^ (B_sz - (S - 2 * A)) * A.choose u.val := by
  classical
  let G := Fin M × Bool × BinStr k
  let part := mirrorTrianglePart (A := A) fam owner sgn
  intro u
  apply PM1Subcircuit.maxDegR_le
  intro y
  dsimp only [part, mirrorTrianglePart]
  rw [PM1Subcircuit.ofFintype_degR, Finset.card_filter]
  have hsplit : (∑ g : G,
      if (Matrix.of fun (g : G) y =>
        if gateColor (fam g.1).1.1 g.2.2 = A + u.val ∧ g.1 = owner y then
          dRight (fam g.1).1.1 g.2.1 g.2.2 (flipY (fam g.1).2 y.1)
        else 0) g y ≠ 0 then 1 else 0) =
      ∑ ε : Bool, (Finset.univ.filter fun σ : BinStr k =>
        gateColor (fam (owner y)).1.1 σ = A + u.val ∧
          dRight (fam (owner y)).1.1 ε σ (flipY (fam (owner y)).2 y.1) ≠ 0).card := by
    have hcongr : (∑ g : G,
        if (Matrix.of fun (g : G) y =>
          if gateColor (fam g.1).1.1 g.2.2 = A + u.val ∧ g.1 = owner y then
            dRight (fam g.1).1.1 g.2.1 g.2.2 (flipY (fam g.1).2 y.1)
          else 0) g y ≠ 0 then 1 else 0) =
        ∑ g : G,
        if (if gateColor (fam g.1).1.1 g.2.2 = A + u.val ∧ g.1 = owner y then
          dRight (fam g.1).1.1 g.2.1 g.2.2 (flipY (fam g.1).2 y.1)
        else 0) ≠ 0 then 1 else 0 := by
      refine Finset.sum_congr rfl fun g _ => by simp only [Matrix.of_apply]; split_ifs <;> rfl
    rw [hcongr, Fintype.sum_prod_type, Finset.sum_eq_single (owner y)]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h1 : gateColor (fam (owner y)).1.1 σ = A + u.val <;> simp [h1]
    · intro i _ hne
      rw [Fintype.sum_prod_type]
      apply Finset.sum_eq_zero; intro ε _
      apply Finset.sum_eq_zero; intro σ _
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsplit]
  have hyflipS : (specSet (flipY (fam (owner y)).2 y.1)).card = S := by
    have heq : specSet (flipY (fam (owner y)).2 y.1) = specSet y.1 := by
      ext t
      simp [specSet, flipY, flipQ_ne_qStar]
    rw [heq, y.2]
  calc ∑ ε : Bool, (Finset.univ.filter fun σ : BinStr k =>
          gateColor (fam (owner y)).1.1 σ = A + u.val ∧
            dRight (fam (owner y)).1.1 ε σ (flipY (fam (owner y)).2 y.1) ≠ 0).card
      ≤ ∑ _ε : Bool, 2 ^ (B_sz - (S - 2 * A)) * A.choose u.val :=
        Finset.sum_le_sum fun ε _ =>
          card_dRight_color_le (fam (owner y)).1.2 ε hyflipS (howner y)
    _ = 2 * 2 ^ (B_sz - (S - 2 * A)) * A.choose u.val := by
        simp [Finset.sum_const, mul_assoc]

private lemma mirrorTriangle_volume {a b τ : ℝ} {k S A B_sz C_half M : ℕ}
    (part : Fin (A + 1) → PM1Subcircuit (BinStr k) (QuerySlice k S))
    (hsum_eq : ∑ u, (part u).L * (part u).R = sliceMat k S)
    (hk_pos : (0 : ℝ) < k) (h2A_S : 2 * A ≤ S) (h2A_Ch : 2 * A ≤ C_half)
    (hA : (A : ℝ) = a * (k : ℝ)) (hB : (B_sz : ℝ) = b * (k : ℝ))
    (hCh : (C_half : ℝ) = ((1 - b) / 2) * (k : ℝ))
    (hc2a_1s : (1 - b) - 2 * a < 1 - (S : ℝ) / (k : ℝ))
    (hM_ub : (M : ℝ) ≤ 2 * ((k : ℝ) + 1) ^ 4 *
      (2 : ℝ) ^ (kappa a (1 - b) ((S : ℝ) / (k : ℝ)) * (k : ℝ)))
    (hdegL_u : ∀ u, (part u).maxDegL ≤ M * C_half.choose (A + u.val))
    (hdegR_u : ∀ u, (part u).maxDegR ≤ 2 * 2 ^ (B_sz - (S - 2 * A)) * A.choose u.val)
    (hτ : τ ∈ Set.Icc ((57 : ℝ) / 125) 1) :
    (⟨A + 1, part, hsum_eq⟩ : ColoredPM1Circuit (sliceMat k S)).tauVolume τ ≤
      2 * ((k : ℝ) + 1) ^ 4 *
        (2 : ℝ) ^ (triExp a b ((S : ℝ) / (k : ℝ)) τ * (k : ℝ)) := by
  classical
  let C_tri : ColoredPM1Circuit (sliceMat k S) := ⟨A + 1, part, hsum_eq⟩
  set c : ℝ := 1 - b
  set s : ℝ := (S : ℝ) / (k : ℝ)
  have hτ0 : 0 ≤ τ := le_trans (by norm_num) hτ.1
  have h1τ0 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  set R_fac : ℝ := 2 * (2 : ℝ) ^ (B_sz - (S - 2 * A))
  have hR_fac_eq : R_fac = 2 * (2 : ℝ) ^ ((b - s + 2 * a) * (k : ℝ)) := by
    have hS2A_le_B : S - 2 * A ≤ B_sz := by
      have hR : ((S - 2 * A : ℕ) : ℝ) < (B_sz : ℝ) := by
        rw [Nat.cast_sub h2A_S, hB, Nat.cast_mul, Nat.cast_ofNat, hA]
        have hSkR : (S : ℝ) = s * (k : ℝ) := by dsimp [s]; field_simp [hk_pos.ne']
        nlinarith [hc2a_1s]
      exact_mod_cast hR.le
    have hexp : ((B_sz - (S - 2 * A) : ℕ) : ℝ) = (b - s + 2 * a) * (k : ℝ) := by
      rw [Nat.cast_sub hS2A_le_B, Nat.cast_sub h2A_S, hB, Nat.cast_mul, Nat.cast_ofNat, hA]
      have hSkR : (S : ℝ) = s * (k : ℝ) := by dsimp [s]; field_simp [hk_pos.ne']
      linarith
    dsimp [R_fac]
    rw [← Real.rpow_natCast, hexp]
  have hvol1 : C_tri.tauVolume τ ≤
      (M : ℝ) ^ τ * R_fac ^ (1 - τ) *
        ∑ u : Fin (A + 1), (C_half.choose (A + u.val) : ℝ) ^ τ * (A.choose u.val : ℝ) ^ (1 - τ)
          := by
    unfold ColoredPM1Circuit.tauVolume
    calc ∑ u ∈ C_tri.usedColors, ((part u).maxDegL : ℝ) ^ τ * ((part u).maxDegR : ℝ) ^ (1 - τ)
        ≤ ∑ u : Fin (A + 1), ((part u).maxDegL : ℝ) ^ τ * ((part u).maxDegR : ℝ) ^ (1 - τ) :=
          Finset.sum_le_univ_sum_of_nonneg fun u => by positivity
      _ ≤ ∑ u : Fin (A + 1),
            ((M : ℝ) * (C_half.choose (A + u.val) : ℝ)) ^ τ *
              (R_fac * (A.choose u.val : ℝ)) ^ (1 - τ) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hL : ((part u).maxDegL : ℝ) ≤ (M : ℝ) * (C_half.choose (A + u.val) : ℝ) := by
            exact_mod_cast hdegL_u u
          have hR : ((part u).maxDegR : ℝ) ≤ R_fac * (A.choose u.val : ℝ) := by
            have h := hdegR_u u
            have hcast : ((part u).maxDegR : ℝ) ≤ ((2 * 2 ^ (B_sz - (S - 2 * A)) * A.choose u.val
              : ℕ) : ℝ) :=
              Nat.cast_le.mpr h
            push_cast at hcast
            dsimp [R_fac]; linarith
          exact mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hL hτ0)
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hR h1τ0) (by positivity) (by positivity)
      _ = (M : ℝ) ^ τ * R_fac ^ (1 - τ) *
            ∑ u : Fin (A + 1), (C_half.choose (A + u.val) : ℝ) ^ τ * (A.choose u.val : ℝ) ^
              (1 - τ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
          ring
  -- Apply Hölder with weights `(1/12)` and `8`
  have hholder := holder_binom_bound h2A_Ch hτ
  -- Combine prefactors and exponents
  have hpre : (M : ℝ) ^ τ * R_fac ^ (1 - τ) ≤
      2 * ((k : ℝ) + 1) ^ 4 *
        (2 : ℝ) ^ ((τ * kappa a c s + (1 - τ) * (b - s + 2 * a)) * (k : ℝ)) := by
    rw [hR_fac_eq]
    calc (M : ℝ) ^ τ * (2 * (2 : ℝ) ^ ((b - s + 2 * a) * (k : ℝ))) ^ (1 - τ)
        ≤ (2 * ((k : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (kappa a c s * (k : ℝ))) ^ τ *
            (2 * (2 : ℝ) ^ ((b - s + 2 * a) * (k : ℝ))) ^ (1 - τ) := by
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hM_ub hτ0)
            (by positivity)
      _ = (2 : ℝ) ^ τ * (2 : ℝ) ^ (1 - τ) * (((k : ℝ) + 1) ^ 4) ^ τ *
            ((2 : ℝ) ^ (kappa a c s * (k : ℝ) * τ) * (2 : ℝ) ^ ((b - s + 2 * a) * (k : ℝ) *
              (1 - τ))) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
          ring
      _ = 2 * (((k : ℝ) + 1) ^ 4) ^ τ *
            (2 : ℝ) ^ ((τ * kappa a c s + (1 - τ) * (b - s + 2 * a)) * (k : ℝ)) := by
          rw [← Real.rpow_add (by norm_num), add_sub_cancel, Real.rpow_one,
            ← Real.rpow_add (by norm_num)]
          congr 2; ring
      _ ≤ 2 * ((k : ℝ) + 1) ^ 4 *
            (2 : ℝ) ^ ((τ * kappa a c s + (1 - τ) * (b - s + 2 * a)) * (k : ℝ)) := by
          have hk4 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 := by
            have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
            exact one_le_pow₀ this
          have hpow : (((k : ℝ) + 1) ^ 4) ^ τ ≤ ((k : ℝ) + 1) ^ 4 := by
            calc (((k : ℝ) + 1) ^ 4) ^ τ ≤ (((k : ℝ) + 1) ^ 4) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hk4 hτ.2
              _ = ((k : ℝ) + 1) ^ 4 := Real.rpow_one _
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num))
            (by positivity)
  have hlog_holder :
      (12 : ℝ) ^ (2 * τ * (A : ℝ)) *
        ((13 : ℝ) / 12) ^ (τ * (C_half : ℝ)) *
        ((9 : ℝ) / 8) ^ ((1 - τ) * (A : ℝ)) =
      (2 : ℝ) ^ ((τ * ((c / 2) * Real.logb 2 (13 / 12) + 2 * a * Real.logb 2 12) +
        (1 - τ) * (a * Real.logb 2 (9 / 8))) * (k : ℝ)) := by
    have h12 : (12 : ℝ) = (2 : ℝ) ^ Real.logb 2 12 :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm
    have h13 : (13 : ℝ) / 12 = (2 : ℝ) ^ Real.logb 2 (13 / 12) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm
    have h9 : (9 : ℝ) / 8 = (2 : ℝ) ^ Real.logb 2 (9 / 8) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm
    have f1 : (12 : ℝ) ^ (2 * τ * (A : ℝ)) = (2 : ℝ) ^ (Real.logb 2 12 * (2 * τ * (A : ℝ))) := by
      conv_lhs => rw [h12]
      rw [← Real.rpow_mul (by norm_num)]
    have f2 : ((13 : ℝ) / 12) ^ (τ * (C_half : ℝ)) = (2 : ℝ) ^ (Real.logb 2 (13 / 12) * (τ *
      (C_half : ℝ))) := by
      conv_lhs => rw [h13]
      rw [← Real.rpow_mul (by norm_num)]
    have f3 : ((9 : ℝ) / 8) ^ ((1 - τ) * (A : ℝ)) = (2 : ℝ) ^ (Real.logb 2 (9 / 8) * ((1 - τ) *
      (A : ℝ))) := by
      conv_lhs => rw [h9]
      rw [← Real.rpow_mul (by norm_num)]
    rw [f1, f2, f3, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), hA, hCh]
    congr 1; dsimp [c]; ring
  calc C_tri.tauVolume τ
      ≤ (M : ℝ) ^ τ * R_fac ^ (1 - τ) *
          ∑ u : Fin (A + 1), (C_half.choose (A + u.val) : ℝ) ^ τ * (A.choose u.val : ℝ) ^ (1 - τ)
            := hvol1
    _ ≤ (2 * ((k : ℝ) + 1) ^ 4 *
          (2 : ℝ) ^ ((τ * kappa a c s + (1 - τ) * (b - s + 2 * a)) * (k : ℝ))) *
          ((12 : ℝ) ^ (2 * τ * (A : ℝ)) *
            ((13 : ℝ) / 12) ^ (τ * (C_half : ℝ)) *
            ((9 : ℝ) / 8) ^ ((1 - τ) * (A : ℝ))) :=
        mul_le_mul hpre hholder (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 2 * ((k : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (triExp a b s τ * (k : ℝ)) := by
        rw [hlog_holder, mul_assoc, ← Real.rpow_add (by norm_num)]
        congr 2; unfold triExp; dsimp [c]; ring

/-- **Proposition 3 (Mirror-triangle `PM1` circuit).** For parameters `(a, b, c = 1 - b)` with
`4a ≤ c`, block length `k` with positive integer `A = ak`, `B_sz = bk`, `C_half = (c/2)k`,
and `s = S/k` satisfying `2a < s` and `c - 2a < 1 - s`, there is an `(A + 1)`-color `PM1`
circuit `C_tri` computing `P_{k, S}` whose `τ`-volume satisfies
`Υ_{C_tri}(τ) ≤ 2 (k + 1)⁴ · 2^{H(s, τ) k}` for every `τ ∈ [57/125, 1]`. -/
theorem exists_mirror_triangle_circuit
    {a b : ℝ} (ha0 : 0 < a) (_hb0 : 0 < b) (_hb1 : b < 1) (h4ac : 4 * a ≤ 1 - b)
    {k S A B_sz C_half : ℕ} (hk : 1 ≤ k) (hSk : S ≤ k)
    (hA_pos : 1 ≤ A) (hB_pos : 1 ≤ B_sz) (hCh_pos : 1 ≤ C_half)
    (hA : (A : ℝ) = a * (k : ℝ)) (hB : (B_sz : ℝ) = b * (k : ℝ))
    (hCh : (C_half : ℝ) = ((1 - b) / 2) * (k : ℝ))
    (h2a_s : 2 * a < (S : ℝ) / (k : ℝ))
    (hc2a_1s : (1 - b) - 2 * a < 1 - (S : ℝ) / (k : ℝ)) :
    ∃ C : ColoredPM1Circuit (sliceMat k S),
      ∀ τ ∈ Set.Icc ((57 : ℝ) / 125) 1,
        C.tauVolume τ ≤
          2 * ((k : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (triExp a b ((S : ℝ) / (k : ℝ)) τ * (k : ℝ)) := by
  classical
  set c : ℝ := 1 - b
  set s : ℝ := (S : ℝ) / (k : ℝ)
  set C_sz : ℕ := 2 * C_half
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hC_szR : (C_sz : ℝ) = c * (k : ℝ) := by
    dsimp [C_sz, c]; rw [Nat.cast_mul, Nat.cast_ofNat, hCh]; ring
  have hBC : B_sz + C_sz = k := by
    have hR : ((B_sz + C_sz : ℕ) : ℝ) = (k : ℝ) := by
      rw [Nat.cast_add, hB, hC_szR]; dsimp [c]; ring
    exact_mod_cast hR
  have h4AC : 4 * A ≤ C_sz := by
    have hR : ((4 * A : ℕ) : ℝ) ≤ (C_sz : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hA, hC_szR]; nlinarith
    exact_mod_cast hR
  have h2AC : 2 * A ≤ C_sz := by omega
  have h2A_Ch : 2 * A ≤ C_half := by omega
  have h2A_S : 2 * A ≤ S := by
    have hR : ((2 * A : ℕ) : ℝ) < (S : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hA]
      have := (lt_div_iff₀ hk_pos).mp h2a_s
      linarith
    exact_mod_cast hR.le
  have hC2A_kS : C_sz - 2 * A ≤ k - S := by
    have hR : ((C_sz - 2 * A : ℕ) : ℝ) < ((k - S : ℕ) : ℝ) := by
      rw [Nat.cast_sub h2AC, Nat.cast_sub hSk, hC_szR, Nat.cast_mul, Nat.cast_ofNat, hA]
      have h1 : (1 - s) * (k : ℝ) = (k : ℝ) - (S : ℝ) := by dsimp [s]; field_simp [hk_pos.ne']
      nlinarith
    exact_mod_cast hR.le
  -- Step 1: Balanced pair probability `p_bal` and covering family `(B_i, φ_i)` of size `M`
  let Pair := {B : Finset (Fin k) // B.card = B_sz} × BinStr k
  have hcard_Pair : Fintype.card Pair = k.choose C_sz * 2 ^ k := by
    rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    have heq : (Finset.univ.filter fun B : Finset (Fin k) => B.card = B_sz) =
        Finset.univ.powersetCard B_sz := by
      ext B; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hsym : k.choose B_sz = k.choose C_sz := by
      have : k - B_sz = C_sz := by omega
      rw [← this, Nat.choose_symm (by omega)]
    rw [hsym]
  have hPair_pos : 0 < Fintype.card Pair := by
    rw [hcard_Pair]
    exact mul_pos (Nat.choose_pos (by omega)) (by positivity)
  have : Nonempty Pair := Fintype.card_pos_iff.mp hPair_pos
  set p_bal : ℝ :=
    ((S.choose (2 * A) : ℝ) * ((k - S).choose (C_sz - 2 * A) : ℝ) / (k.choose C_sz : ℝ)) *
      (((2 * A).choose A : ℝ) / (2 : ℝ) ^ (2 * A))
  have hp_bal_pos : 0 < p_bal := by
    have h1 : 0 < S.choose (2 * A) := Nat.choose_pos h2A_S
    have h2 : 0 < (k - S).choose (C_sz - 2 * A) := Nat.choose_pos hC2A_kS
    have h3 : 0 < k.choose C_sz := Nat.choose_pos (by omega)
    have h4 : 0 < (2 * A).choose A := Nat.choose_pos (by omega)
    dsimp [p_bal]; positivity
  -- Lower bound `p_bal ≥ (k + 1)⁻³ * 2^(-κ(s) * k)`
  have hp_bal_lb : ((k : ℝ) + 1)⁻¹ ^ 3 * (2 : ℝ) ^ (-kappa a c s * (k : ℝ)) ≤ p_bal :=
    p_bal_lower_bound ha0 (by linarith) (by linarith) hk hSk hA_pos (by omega) h2AC h2A_S hC2A_kS
      hA hC_szR h2a_s hc2a_1s
  -- Apply probabilistic covering to `QuerySlice k S`
  have hcov : ∀ y : QuerySlice k S,
      p_bal * (Fintype.card Pair : ℝ) ≤
        ((Finset.univ.filter fun p : Pair => isBalanced A p.1.1 (flipY p.2 y.1)).card : ℝ) := by
    intro y
    have hfilt : (Finset.univ.filter fun p : Pair => isBalanced A p.1.1 (flipY p.2 y.1)).card =
        ((Finset.univ.powersetCard B_sz ×ˢ (Finset.univ : Finset (BinStr k))).filter
          fun p => isBalanced A p.1 (flipY p.2 y.1)).card := by
      refine Finset.card_bij (fun p _ => (p.1.1, p.2)) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, p.1.2⟩,
          Finset.mem_univ _⟩, hp.2⟩
      · intro p₁ _ p₂ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Subtype.ext heq.1) heq.2
      · rintro ⟨B, φ⟩ h
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at h
        exact ⟨(⟨B, h.1.1.2⟩, φ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, rfl⟩
    rw [hfilt, card_balanced_pairs hBC h2AC y, hcard_Pair]
    apply le_of_eq
    dsimp [p_bal]
    have hck_ne : (k.choose C_sz : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
    have hpow_eq : (2 : ℝ) ^ k = (2 : ℝ) ^ (2 * A) * (2 : ℝ) ^ (k - 2 * A) := by
      rw [← pow_add, Nat.add_sub_of_le (le_trans h2A_S hSk)]
    push_cast
    rw [hpow_eq]
    have h2A_ne : (2 : ℝ) ^ (2 * A) ≠ 0 := by positivity
    field_simp [hck_ne, h2A_ne]
  have hSlice_pos : 0 < Fintype.card (QuerySlice k S) := by
    have hne : Nonempty (QuerySlice k S) := by
      let y0 : Query k := fun i => if i.val < S then qZero else qStar
      have hcard0 : (specSet y0).card = S := by
        have heq : specSet y0 = Finset.univ.filter fun i : Fin k => i.val < S := by
          ext i
          simp only [specSet, y0, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h <;> simp [h, qZero, qStar]
        rw [heq]
        calc (Finset.univ.filter fun i : Fin k => i.val < S).card
            = (Finset.univ : Finset (Fin S)).card := by
              refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
              · intro j _
                exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hSk⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
          _ = S := by simp
      exact ⟨⟨y0, hcard0⟩⟩
    exact Fintype.card_pos_iff.mpr hne
  set M : ℕ := Nat.ceil (2 * (k : ℝ) * p_bal⁻¹)
  have hlog_lt : Real.log (Fintype.card (QuerySlice k S) : ℝ) < p_bal * (M : ℝ) := by
    have hle3k : (Fintype.card (QuerySlice k S) : ℝ) ≤ (3 : ℝ) ^ k := by
      have hnat : Fintype.card (QuerySlice k S) ≤ Fintype.card (Query k) :=
        Fintype.card_subtype_le _
      have hq : Fintype.card (Query k) = 3 ^ k := by simp [Fintype.card_fin]
      exact_mod_cast hq ▸ hnat
    have hlog1 : Real.log (Fintype.card (QuerySlice k S) : ℝ) ≤ (k : ℝ) * Real.log 3 := by
      calc Real.log (Fintype.card (QuerySlice k S) : ℝ)
          ≤ Real.log ((3 : ℝ) ^ k) := Real.log_le_log (Nat.cast_pos.mpr hSlice_pos) hle3k
        _ = (k : ℝ) * Real.log 3 := Real.log_pow 3 k
    have hlog2 : (k : ℝ) * Real.log 3 < 2 * (k : ℝ) := by nlinarith [log_three_lt_two, hk_pos]
    have hceil : 2 * (k : ℝ) * p_bal⁻¹ ≤ (M : ℝ) := Nat.le_ceil _
    have hpM : 2 * (k : ℝ) ≤ p_bal * (M : ℝ) := by
      have := mul_le_mul_of_nonneg_left hceil hp_bal_pos.le
      rwa [mul_comm (2 * (k : ℝ)) p_bal⁻¹, ← mul_assoc, mul_inv_cancel₀ hp_bal_pos.ne', one_mul]
        at this
    linarith
  obtain ⟨fam, hfam⟩ := exists_cover_of_log_lt
    (fun (p : Pair) (y : QuerySlice k S) => isBalanced A p.1.1 (flipY p.2 y.1))
    hp_bal_pos hcov hSlice_pos hlog_lt
  have hp_bal_le1 : p_bal ≤ 1 := by
    obtain ⟨y0⟩ := Fintype.card_pos_iff.mp hSlice_pos
    have h1 := hcov y0
    have h2 : ((Finset.univ.filter fun p : Pair => isBalanced A p.1.1 (flipY p.2 y0.1)).card : ℝ) ≤
        (Fintype.card Pair : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    have hP : (0 : ℝ) < Fintype.card Pair := Nat.cast_pos.mpr hPair_pos
    nlinarith
  have hM_ub : (M : ℝ) ≤ 2 * ((k : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (kappa a c s * (k : ℝ)) := by
    have hlt := Nat.ceil_lt_add_one (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
      (inv_nonneg.mpr hp_bal_pos.le))
    have hpinv1 : 1 ≤ p_bal⁻¹ := (one_le_inv₀ hp_bal_pos).mpr hp_bal_le1
    have hpinv_ub : p_bal⁻¹ ≤ ((k : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (kappa a c s * (k : ℝ)) := by
      have hinv := inv_anti₀ (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ ^ 3 * (2 : ℝ) ^
        (-kappa a c s * (k : ℝ))) hp_bal_lb
      have hrhs : (((k : ℝ) + 1)⁻¹ ^ 3 * (2 : ℝ) ^ (-kappa a c s * (k : ℝ)))⁻¹ =
          ((k : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (kappa a c s * (k : ℝ)) := by
        rw [mul_inv, inv_pow, inv_inv, ← Real.rpow_neg (by norm_num), neg_mul, neg_neg]
      rw [hrhs] at hinv
      exact hinv
    calc (M : ℝ) ≤ 2 * (k : ℝ) * p_bal⁻¹ + 1 := hlt.le
      _ ≤ (2 * (k : ℝ) + 1) * p_bal⁻¹ := by nlinarith
      _ ≤ (2 * ((k : ℝ) + 1)) * (((k : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (kappa a c s * (k : ℝ))) :=
          mul_le_mul (by linarith) hpinv_ub (by positivity) (by positivity)
      _ = 2 * ((k : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (kappa a c s * (k : ℝ)) := by ring
  -- Step 2: Owner index `owner y` and deterministic rarer-symbol sign `sgn i x`
  let owner : QuerySlice k S → Fin M := fun y => Classical.choose (hfam y)
  have howner : ∀ y : QuerySlice k S, isBalanced A (fam (owner y)).1.1 (flipY (fam
    (owner y)).2 y.1) :=
    fun y => Classical.choose_spec (hfam y)
  let sgn : Fin M → BinStr k → Bool := fun i x =>
    decide ((Finset.univ.filter fun t : Fin k => t ∉ (fam i).1.1 ∧ flipX (fam i).2 x t = 0).card ≤
      C_half)
  -- Step 3: Build the `(A + 1)`-color circuit `C_tri` directly by color `u : Fin (A + 1)`
  -- (`j = A + u`)
  let part := mirrorTrianglePart (A := A) fam owner sgn
  have hsum_eq := mirrorTrianglePart_sum fam owner sgn howner
  let C_tri : ColoredPM1Circuit (sliceMat k S) := ⟨A + 1, part, hsum_eq⟩
  -- Step 4: Per-color left and right degree bounds
  have hdegL_u := mirrorTrianglePart_maxDegL (A := A) fam owner hBC
  have hdegR_u := mirrorTrianglePart_maxDegR fam owner sgn howner
  exact ⟨C_tri, fun _ hτ =>
    mirrorTriangle_volume part hsum_eq hk_pos h2A_S h2A_Ch hA hB hCh hc2a_1s hM_ub hdegL_u
      hdegR_u hτ⟩

end Ye2612

end
