/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45PhysicalPacket

/-! DRE45 G5/G6: the opposite zero-mode space as an exact kernel projection.
No arbitrary comparison matrices are pinched or assumed to commute. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.DRE45KernelPacket

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- The positive-packet spectral equation forces the reverse singular equation,
including every zero and repeated singular mode. -/
theorem reverse_singular_equation
    (R : Matrix I J ℂ) (X : Matrix I I ℂ) (sigma : I → ℝ)
    (Y : Matrix J I ℂ)
    (hX : Xᴴ * X = 1)
    (hEig : (R * Rᴴ) * X = X * diagonal (fun i => (sigma i : ℂ) ^ 2))
    (hXY : Xᴴ * R * Y = diagonal (fun i => (sigma i : ℂ)))
    (hYY : Yᴴ * Y = diagonal (fun i => if sigma i = 0 then (0 : ℂ) else 1)) :
    Rᴴ*X=Y*diagonal (fun i => (sigma i : ℂ)) := by
  let D : Matrix I I ℂ := diagonal (fun i => (sigma i : ℂ))
  have hD : Dᴴ=D := by
    ext i j
    by_cases h:i=j
    · subst j; simp [D,conjTranspose_apply]
    · simp [D,conjTranspose_apply,h,Ne.symm h]
  have hHH : (Rᴴ*X)ᴴ*(Rᴴ*X)=D*D := by
    simp only [conjTranspose_mul,conjTranspose_conjTranspose]
    calc
      Xᴴ*R*(Rᴴ*X) = Xᴴ*((R*Rᴴ)*X) := by simp only [Matrix.mul_assoc]
      _ = Xᴴ*(X*diagonal (fun i => (sigma i : ℂ)^2)) := by rw [hEig]
      _ = D*D := by rw [← Matrix.mul_assoc,hX,Matrix.one_mul]; simp [D,pow_two]
  have hHY : (Rᴴ*X)ᴴ*Y=D := by simpa [conjTranspose_mul,Matrix.mul_assoc,D] using hXY
  have hYH : Yᴴ*(Rᴴ*X)=D := by
    have hh:=congrArg Matrix.conjTranspose hHY
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,hD] using hh
  have hDYYD : D*(Yᴴ*Y)*D=D*D := by
    rw [hYY]
    simp only [D,diagonal_mul_diagonal]
    congr 1; funext i; by_cases h:sigma i=0 <;> simp [h]
  let H := Rᴴ*X
  have hz : (H-Y*D)ᴴ*(H-Y*D)=0 := by
    simp only [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
      conjTranspose_mul,hD]
    change Hᴴ*H - D*Yᴴ*H - (Hᴴ*(Y*D) - D*Yᴴ*(Y*D)) = 0
    rw [show Hᴴ*H=D*D from hHH]
    rw [Matrix.mul_assoc D Yᴴ H, show Yᴴ*H=D from hYH]
    rw [← Matrix.mul_assoc Hᴴ Y D, show Hᴴ*Y=D from hHY]
    rw [show D*Yᴴ*(Y*D)=D*(Yᴴ*Y)*D by simp only [Matrix.mul_assoc],hDYYD]
    abel
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hz)

/-- The unused opposite-side coordinates form an actual orthogonal kernel
projection, without choosing a completed zero-side basis. -/
theorem opposite_kernel_projection
    (R : Matrix I J ℂ) (X : Matrix.unitaryGroup I ℂ) (sigma : I → ℝ)
    (Y : Matrix J I ℂ)
    (hYY : Yᴴ * Y = diagonal (fun i => if sigma i = 0 then (0 : ℂ) else 1))
    (hRev : Rᴴ * (X : Matrix I I ℂ) = Y * diagonal (fun i => (sigma i : ℂ))) :
    R=(X : Matrix I I ℂ)*diagonal (fun i => (sigma i : ℂ))*Yᴴ ∧
    (1-Y*Yᴴ : Matrix J J ℂ).IsHermitian ∧
    (1-Y*Yᴴ)*(1-Y*Yᴴ)=1-Y*Yᴴ ∧
    (1-Y*Yᴴ : Matrix J J ℂ).PosSemidef ∧
    R*(1-Y*Yᴴ)=0 ∧ Yᴴ*(1-Y*Yᴴ)=0 := by
  let P : Matrix I I ℂ := diagonal (fun i => if sigma i=0 then (0 : ℂ) else 1)
  have hPH : Pᴴ=P := by
    ext i j
    by_cases h:i=j
    · subst j; simp [P,conjTranspose_apply]
    · simp [P,conjTranspose_apply,h,Ne.symm h]
  have hPP : P*P=P := by
    simp only [P,diagonal_mul_diagonal]
    congr 1; funext i; split_ifs <;> simp
  have hYP : Y*P=Y := by
    have hz : (Y*(1-P))ᴴ*(Y*(1-P))=0 := by
      rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Yᴴ Y (1-P),hYY]
      change (1-P)ᴴ*(P*(1-P))=0
      rw [Matrix.mul_sub,Matrix.mul_one,hPP,sub_self,Matrix.mul_zero]
    have hz' := Matrix.conjTranspose_mul_self_eq_zero.mp hz
    exact (sub_eq_zero.mp (by simpa only [Matrix.mul_sub,Matrix.mul_one] using hz')).symm
  have hProjH : (Y*Yᴴ).IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose Y).isHermitian
  have hProjId : (Y*Yᴴ)*(Y*Yᴴ)=Y*Yᴴ := by
    calc
      (Y*Yᴴ)*(Y*Yᴴ)=Y*(Yᴴ*Y)*Yᴴ := by simp only [Matrix.mul_assoc]
      _ = Y*P*Yᴴ := by rw [hYY]
      _ = Y*Yᴴ := by rw [hYP]
  have hK := C003B.BlockGap.complement_projection_posSemidef hProjH hProjId
  have hKH : (1-Y*Yᴴ : Matrix J J ℂ).IsHermitian := Matrix.isHermitian_one.sub hProjH
  have hKI : (1-Y*Yᴴ)*(1-Y*Yᴴ)=1-Y*Yᴴ := by
    noncomm_ring [hProjId]
  have hD : (diagonal (fun i => (sigma i : ℂ)))ᴴ=diagonal (fun i => (sigma i : ℂ)) := by
    ext i j
    by_cases h:i=j
    · subst j; simp [conjTranspose_apply]
    · simp [conjTranspose_apply,h,Ne.symm h]
  have hstar : (X : Matrix I I ℂ)ᴴ*R=diagonal (fun i => (sigma i : ℂ))*Yᴴ := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,hD] using
      congrArg Matrix.conjTranspose hRev
  have hXX : (X : Matrix I I ℂ)*(X : Matrix I I ℂ)ᴴ=1 := Unitary.coe_mul_star_self X
  have hR : R=(X : Matrix I I ℂ)*diagonal (fun i => (sigma i : ℂ))*Yᴴ := by
    calc
      R = ((X : Matrix I I ℂ)*(X : Matrix I I ℂ)ᴴ)*R := by rw [hXX,Matrix.one_mul]
      _ = (X : Matrix I I ℂ) * diagonal (fun i => (sigma i : ℂ)) * Yᴴ := by
        rw [Matrix.mul_assoc, hstar, ← Matrix.mul_assoc]
  have hYK : Yᴴ*(1-Y*Yᴴ)=0 := by
    have hPYo : P*Yᴴ=Yᴴ := by
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hPH] using
        congrArg Matrix.conjTranspose hYP
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hYY,hPYo,sub_self]
  refine ⟨hR,hKH,hKI,hK,?_,hYK⟩
  rw [hR,Matrix.mul_assoc, hYK,Matrix.mul_zero]

/-- Full rectangular spectral packet plus its exact opposite-kernel projection.
No rank equality, nonzero-overlap, distinct-spectrum, or nonempty-index
assumption occurs. This strengthens the earlier positive-only packet. -/
theorem actual_rectangular_kernel_packet (R : Matrix I J ℂ) :
    ∃ X : Matrix.unitaryGroup I ℂ, ∃ sigma : I → ℝ, ∃ Y : Matrix J I ℂ,
      (∀ i, 0 ≤ sigma i) ∧
      (R*Rᴴ)*(X : Matrix I I ℂ)=(X : Matrix I I ℂ)*diagonal (fun i => (sigma i : ℂ)^2) ∧
      R*Y=(X : Matrix I I ℂ)*diagonal (fun i => (sigma i : ℂ)) ∧
      (X : Matrix I I ℂ)ᴴ*R*Y=diagonal (fun i => (sigma i : ℂ)) ∧
      Yᴴ*Y=diagonal (fun i => if sigma i=0 then (0 : ℂ) else 1) ∧
      Rᴴ*(X : Matrix I I ℂ)=Y*diagonal (fun i => (sigma i : ℂ)) ∧
      R=(X : Matrix I I ℂ)*diagonal (fun i => (sigma i : ℂ))*Yᴴ ∧
      (1-Y*Yᴴ : Matrix J J ℂ).IsHermitian ∧
      (1-Y*Yᴴ)*(1-Y*Yᴴ)=1-Y*Yᴴ ∧
      (1-Y*Yᴴ : Matrix J J ℂ).PosSemidef ∧
      R*(1-Y*Yᴴ)=0 ∧ Yᴴ*(1-Y*Yᴴ)=0 := by
  let hP : (R*Rᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose R
  let hH : (R*Rᴴ).IsHermitian := hP.isHermitian
  let X : Matrix.unitaryGroup I ℂ := hH.eigenvectorUnitary
  let sigma : I → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
  have hs (i : I) : 0 ≤ sigma i := Real.sqrt_nonneg _
  have hX : (X : Matrix I I ℂ)ᴴ*X=1 := Unitary.coe_star_mul_self X
  have hSpec : R*Rᴴ=(X : Matrix I I ℂ)*diagonal (fun i => (hH.eigenvalues i : ℂ))*Xᴴ := by
    simpa [X, Function.comp_def, star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using
      hH.spectral_theorem
  have hDiag : diagonal (fun i => (hH.eigenvalues i : ℂ))=diagonal (fun i => (sigma i : ℂ)^2) := by
    ext i j
    by_cases hij:i=j
    · subst j
      simp only [diagonal_apply,↓reduceIte]
      exact_mod_cast (Real.sq_sqrt (hP.eigenvalues_nonneg i)).symm
    · simp [hij]
  have hEig : (R*Rᴴ)*(X : Matrix I I ℂ)=(X : Matrix I I ℂ)*diagonal (fun i => (sigma i : ℂ)^2) := by
    rw [hSpec,Matrix.mul_assoc, hX,Matrix.mul_one,hDiag]
  obtain ⟨Y,hRY,hXY,hYY⟩ := C149.DRE45PositivePacket.positive_crossGram_packet
    R (X : Matrix I I ℂ) sigma hX hs hEig
  have hRev := reverse_singular_equation R (X : Matrix I I ℂ) sigma Y hX hEig hXY hYY
  have hK := opposite_kernel_projection R X sigma Y hYY hRev
  exact ⟨X,sigma,Y,hs,hEig,hRY,hXY,hYY,hRev,hK⟩

end C149.DRE45KernelPacket
