/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.BoundaryComplement

/-!
# Unitary transport of the direct-sum boundary model

Conjugating the helper preserves the common marginal and the limiting entropy ratio.
-/

@[expose] public section

noncomputable section
open Matrix Unitary Filter
open scoped MatrixOrder ComplexOrder Topology

namespace C149.BoundaryComplementTransport
open C149.PhysicalHS C149.BoundaryComplement C003B.QuantumEntropy

variable {r : Type*} [Fintype r] [DecidableEq r]
local notation "K" => C149.BoundaryComplement.H r

/-- Apply the same helper unitary to both classical blocks. -/
def helperUnitary (U : unitary (Matrix K K ℂ)) :
    unitary (Matrix (Q K) (Q K) ℂ) :=
  ⟨fromBlocks (U : Matrix K K ℂ) 0 0 (U : Matrix K K ℂ), by
    rw [Unitary.mem_iff]
    constructor
    · change (fromBlocks (U : Matrix K K ℂ) 0 0 (U : Matrix K K ℂ))ᴴ *
        fromBlocks (U : Matrix K K ℂ) 0 0 (U : Matrix K K ℂ) = 1
      rw [fromBlocks_conjTranspose,fromBlocks_multiply]
      have hU : (U : Matrix K K ℂ)ᴴ * U = 1 := coe_star_mul_self U
      simpa only [conjTranspose_zero,mul_zero,zero_mul,add_zero,zero_add,hU]
        using (fromBlocks_one (l:=K) (m:=K) (α:=ℂ))
    · change fromBlocks (U : Matrix K K ℂ) 0 0 (U : Matrix K K ℂ) *
        (fromBlocks (U : Matrix K K ℂ) 0 0 (U : Matrix K K ℂ))ᴴ = 1
      rw [fromBlocks_conjTranspose,fromBlocks_multiply]
      have hU : (U : Matrix K K ℂ) * Uᴴ = 1 := coe_mul_star_self U
      simpa only [conjTranspose_zero,mul_zero,zero_mul,add_zero,zero_add,hU]
        using (fromBlocks_one (l:=K) (m:=K) (α:=ℂ))⟩

/-- Conjugate a helper matrix by its change-of-basis unitary. -/
def rotate (U : unitary (Matrix K K ℂ)) (A : Matrix K K ℂ) : Matrix K K ℂ :=
  conjStarAlgAut ℂ _ U A

lemma rotate_add (U : unitary (Matrix K K ℂ)) (A B : Matrix K K ℂ) :
    rotate U (A+B) = rotate U A+rotate U B := map_add _ _ _

lemma rotate_reference (U : unitary (Matrix K K ℂ))
    (A B : Matrix K K ℂ) :
    reference (rotate U A) (rotate U B) =
      conjStarAlgAut ℂ _ (helperUnitary U) (reference A B) := by
  rw [conjStarAlgAut_apply]
  change fromBlocks (rotate U A) 0 0 (rotate U B) =
    fromBlocks (U : Matrix K K ℂ) 0 0 U *
      fromBlocks A 0 0 B *
      (fromBlocks (U : Matrix K K ℂ) 0 0 U)ᴴ
  simp only [fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,
    mul_zero,zero_mul,add_zero,zero_add]
  rfl

lemma cqVectors_commute (U : unitary (Matrix K K ℂ)) (c : ℝ) :
    cqVectors (k:=K) c * (helperUnitary U : Matrix _ _ ℂ) =
      (helperUnitary U : Matrix _ _ ℂ) * cqVectors (k:=K) c := by
  simp [cqVectors,helperUnitary,fromBlocks_multiply]

lemma rotate_output (U : unitary (Matrix K K ℂ))
    (A B : Matrix K K ℂ) (c : ℝ) :
    let Z := cqVectors (k:=K) c
    Z*reference (rotate U A) (rotate U B)*Zᴴ =
      conjStarAlgAut ℂ _ (helperUnitary U) (Z*reference A B*Zᴴ) := by
  intro Z
  rw [rotate_reference,conjStarAlgAut_apply,conjStarAlgAut_apply]
  have hC := cqVectors_commute U c
  have hCH : (helperUnitary U : Matrix _ _ ℂ)ᴴ * Zᴴ =
      Zᴴ * (helperUnitary U : Matrix _ _ ℂ)ᴴ := by
    simpa only [conjTranspose_mul] using congrArg Matrix.conjTranspose hC
  calc
    Z * ((helperUnitary U : Matrix _ _ ℂ)*reference A B*
      (helperUnitary U : Matrix _ _ ℂ)ᴴ) * Zᴴ =
        (Z*(helperUnitary U : Matrix _ _ ℂ))*reference A B*
          ((helperUnitary U : Matrix _ _ ℂ)ᴴ*Zᴴ) := by simp only [Matrix.mul_assoc]
    _ = ((helperUnitary U : Matrix _ _ ℂ)*Z)*reference A B*
          (Zᴴ*(helperUnitary U : Matrix _ _ ℂ)ᴴ) := by rw [hC,hCH]
    _ = (helperUnitary U : Matrix _ _ ℂ)*(Z*reference A B*Zᴴ)*
          (helperUnitary U : Matrix _ _ ℂ)ᴴ := by simp only [Matrix.mul_assoc]

/-- Interpolate between a matrix and a common regularizer. -/
def mix {n : Type*}
    (ε : ℝ) (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  (1-ε) • A+ε • B

private lemma conjugate_mix {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (ε : ℝ) (A B : Matrix n n ℂ) :
    mix ε (conjStarAlgAut ℂ _ U A) (conjStarAlgAut ℂ _ U B) =
      conjStarAlgAut ℂ _ U (mix ε A B) := by
  simp [mix,map_add]

private lemma entropy_mix_invariant {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (ε : ℝ)
    {A B C : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    quantumRelEntropy
        (mix ε (conjStarAlgAut ℂ _ U A) (conjStarAlgAut ℂ _ U C))
        (mix ε (conjStarAlgAut ℂ _ U B) (conjStarAlgAut ℂ _ U C)) =
      quantumRelEntropy (mix ε A C) (mix ε B C) := by
  rw [conjugate_mix,conjugate_mix]
  exact quantumRelEntropy_unitary_invariant U
    ((hA.smul (by rfl : IsSelfAdjoint (1-ε))).add
      (hC.smul (by rfl : IsSelfAdjoint ε)))
    ((hB.smul (by rfl : IsSelfAdjoint (1-ε))).add
      (hC.smul (by rfl : IsSelfAdjoint ε)))

omit [Fintype r] [DecidableEq r] in
private lemma reference_isHermitian
    {A B : Matrix K K ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (reference A B).IsHermitian := by
  change (reference A B)ᴴ=reference A B
  rw [reference,fromBlocks_conjTranspose,hA,hB,conjTranspose_zero]

theorem rotated_direct_sum_ratio
    (U : unitary (Matrix K K ℂ)) (c t u v : ℝ)
    (hc : 0 < c) (hc1 : c < 1)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hs : u ^ 2 + v ^ 2 = 1) (E : Matrix r r ℂ) (hE : E.PosDef)
    (htrace : (trace (marginal t u v E)).re = 1) :
    let A := rotate U (upperBlock t u v E)
    let B := rotate U (lowerBlock t u v E)
    let C := rotate U (signalBlock t u v E)
    let τ := rotate U (marginal t u v E)
    let R := reference C C
    let S := reference A B
    let Z := cqVectors (k:=K) c
    A.PosSemidef ∧ B.PosSemidef ∧ C.PosDef ∧
    A+B=τ ∧ C+C=τ ∧ (trace τ).re=1 ∧
    Tendsto (fun ε : ℝ =>
      quantumRelEntropy (mix ε (Z*R*Zᴴ) (Z*R*Zᴴ))
        (mix ε (Z*S*Zᴴ) (Z*R*Zᴴ)) /
      quantumRelEntropy (mix ε R R) (mix ε S R))
      (𝓝[Set.Ioi 0] 0)
      (𝓝 ((1-c^2)/(1-c^2*(v^2-u^2)^2))) := by
  intro A B C τ R S Z
  let A₀ := upperBlock t u v E
  let B₀ := lowerBlock t u v E
  let C₀ := signalBlock t u v E
  let τ₀ := marginal t u v E
  let R₀ := reference C₀ C₀
  let S₀ := reference A₀ B₀
  let V := helperUnitary U
  have hA₀ : A₀.PosSemidef := upper_psd t u v ht E hE
  have hB₀ : B₀.PosSemidef := lower_psd t u v ht E hE
  have hC₀ : C₀.PosDef := signal_pd t u v ht hu hv E hE
  have hR₀ : R₀.IsHermitian := reference_isHermitian hC₀.isHermitian hC₀.isHermitian
  have hS₀ : S₀.IsHermitian := reference_isHermitian hA₀.isHermitian hB₀.isHermitian
  have hZR₀ : (Z*R₀*Zᴴ).IsHermitian :=
    isHermitian_mul_mul_conjTranspose Z hR₀
  have hZS₀ : (Z*S₀*Zᴴ).IsHermitian :=
    isHermitian_mul_mul_conjTranspose Z hS₀
  have hR : R = conjStarAlgAut ℂ _ V R₀ := rotate_reference U C₀ C₀
  have hS : S = conjStarAlgAut ℂ _ V S₀ := rotate_reference U A₀ B₀
  have hZR : Z*R*Zᴴ = conjStarAlgAut ℂ _ V (Z*R₀*Zᴴ) :=
    rotate_output U C₀ C₀ c
  have hZS : Z*S*Zᴴ = conjStarAlgAut ℂ _ V (Z*S₀*Zᴴ) :=
    rotate_output U A₀ B₀ c
  have hratio₀ := (direct_sum_boundary_ratio c t u v hc hc1 ht hu hv hs E hE htrace).2.2.2.2.2.2
  have hratio₀' : Tendsto (fun ε : ℝ =>
      quantumRelEntropy (mix ε (Z*R₀*Zᴴ) (Z*R₀*Zᴴ))
        (mix ε (Z*S₀*Zᴴ) (Z*R₀*Zᴴ)) /
      quantumRelEntropy (mix ε R₀ R₀) (mix ε S₀ R₀))
      (𝓝[Set.Ioi 0] 0)
      (𝓝 ((1-c^2)/(1-c^2*(v^2-u^2)^2))) := by
    simpa only [mix,R₀,S₀,Z] using hratio₀
  have hratio : Tendsto (fun ε : ℝ =>
      quantumRelEntropy (mix ε (Z*R*Zᴴ) (Z*R*Zᴴ))
        (mix ε (Z*S*Zᴴ) (Z*R*Zᴴ)) /
      quantumRelEntropy (mix ε R R) (mix ε S R))
      (𝓝[Set.Ioi 0] 0)
      (𝓝 ((1-c^2)/(1-c^2*(v^2-u^2)^2))) := by
    have heq : (fun ε : ℝ =>
      quantumRelEntropy (mix ε (Z*R*Zᴴ) (Z*R*Zᴴ))
        (mix ε (Z*S*Zᴴ) (Z*R*Zᴴ)) /
      quantumRelEntropy (mix ε R R) (mix ε S R)) =
      (fun ε : ℝ =>
      quantumRelEntropy (mix ε (Z*R₀*Zᴴ) (Z*R₀*Zᴴ))
        (mix ε (Z*S₀*Zᴴ) (Z*R₀*Zᴴ)) /
      quantumRelEntropy (mix ε R₀ R₀) (mix ε S₀ R₀)) := by
      funext ε
      rw [hZR,hZS,hR,hS,
        entropy_mix_invariant V ε hZR₀ hZS₀ hZR₀,
        entropy_mix_invariant V ε hR₀ hS₀ hR₀]
    rw [heq]
    exact hratio₀'
  have htraceτ : (trace τ).re=1 := by
    have hu : (U : Matrix K K ℂ)ᴴ * U=1 := coe_star_mul_self U
    have heq : τ = (U : Matrix K K ℂ)*τ₀*Uᴴ := by
      rfl
    rw [heq,Matrix.trace_mul_cycle,hu,Matrix.one_mul]
    exact htrace
  refine ⟨?_,?_,?_,?_,?_,htraceτ,hratio⟩
  · simpa [A,rotate,conjStarAlgAut_apply,star_eq_conjTranspose] using
      hA₀.mul_mul_conjTranspose_same (U : Matrix K K ℂ)
  · simpa [B,rotate,conjStarAlgAut_apply,star_eq_conjTranspose] using
      hB₀.mul_mul_conjTranspose_same (U : Matrix K K ℂ)
  · simpa [C,rotate,conjStarAlgAut_apply,star_eq_conjTranspose] using
      hC₀.mul_mul_conjTranspose_same
        (B := (U : Matrix K K ℂ))
        (Matrix.vecMul_injective_of_isUnit Unitary.isUnit_coe)
  · change rotate U A₀+rotate U B₀=rotate U τ₀
    rw [← rotate_add,(common_marginal t u v E).1]
  · change rotate U C₀+rotate U C₀=rotate U τ₀
    rw [← rotate_add,(common_marginal t u v E).2]


end C149.BoundaryComplementTransport
