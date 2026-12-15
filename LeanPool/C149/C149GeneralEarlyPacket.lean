/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45TracePacket
public import LeanPool.C149.C149GeneralEarlyMassCap

/-! DRE45 G3--G5/C1--C4: extract actual positive singular pairs from
arbitrary complex tau-orthogonal partial frames. No comparison matrix is
restricted or pinched; the packet depends only on tau,U,W. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.GeneralEarlyPacket

variable {k I J : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Extract the selected column of a matrix as a matrix indexed by `Unit` on the right. -/
def column {a b : Type*} (A : Matrix a b ℂ) (i : b) : Matrix a Unit ℂ :=
  A.submatrix id (fun _ => i)

/-- The actual rectangular spectral packet has source-faithful physical
positive pairs. Every positive mode has sigma<1, real positive masses,
weighted cross zero, an actual orthonormal pair frame and both C4 caps.
There is no assumption on comparison C0,C1, since this geometric result
holds before choosing any full-coherent PSD comparison. Empty frame sides,
tied singular values and zero modes are retained in the outer packet. -/
theorem actual_physical_same_packet
    (tau : Matrix k k ℂ) (U : Matrix k I ℂ) (W : Matrix k J ℂ)
    (p q scale : ℝ) (hTau : tau.IsHermitian)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) (hUW : Uᴴ * tau * W = 0)
    (hp : 0 < p) (hq : 0 < q) (hscale : 0 < scale) (hsum : p + q = 1)
    (hlo : (q * scale) • (1 : Matrix k k ℂ) ≤ tau)
    (hhi : tau ≤ (p * scale) • (1 : Matrix k k ℂ)) :
    ∃ X : Matrix.unitaryGroup I ℂ, ∃ sigma : I → ℝ, ∃ Y : Matrix J I ℂ,
      (∀ i, 0 ≤ sigma i) ∧
      ((Uᴴ*W)*(Uᴴ*W)ᴴ)*(X : Matrix I I ℂ)=
        (X : Matrix I I ℂ)*diagonal (fun i => (sigma i : ℂ)^2) ∧
      (Uᴴ*W)*Y = (X : Matrix I I ℂ)*diagonal (fun i => (sigma i : ℂ)) ∧
      (X : Matrix I I ℂ)ᴴ*(Uᴴ*W)*Y = diagonal (fun i => (sigma i : ℂ)) ∧
      Yᴴ*Y = diagonal (fun i => if sigma i=0 then (0 : ℂ) else 1) ∧
      (Uᴴ*W)ᴴ*(X : Matrix I I ℂ)=Y*diagonal (fun i => (sigma i : ℂ)) ∧
      Uᴴ*W=(X : Matrix I I ℂ)*diagonal (fun i => (sigma i : ℂ))*Yᴴ ∧
      (1-Y*Yᴴ : Matrix J J ℂ).IsHermitian ∧
      (1-Y*Yᴴ)*(1-Y*Yᴴ)=1-Y*Yᴴ ∧
      (1-Y*Yᴴ : Matrix J J ℂ).PosSemidef ∧
      (Uᴴ*W)*(1-Y*Yᴴ)=0 ∧ Yᴴ*(1-Y*Yᴴ)=0 ∧
      ∀ i, 0 < sigma i →
        let u := column (U*(X : Matrix I I ℂ)) i
        let v := column (W*Y) i
        let t0 := ((uᴴ*tau*u) () ()).re
        let t1 := ((vᴴ*tau*v) () ()).re
        let z := 1-(sigma i)^2
        let omega := (t0+t1)/z
        let x := t0/omega
        let y := t1/omega
        uᴴ*u=1 ∧ vᴴ*v=1 ∧
        uᴴ*v = (sigma i : ℂ) • (1 : Matrix Unit Unit ℂ) ∧
        uᴴ*tau*v=0 ∧ sigma i < 1 ∧
        uᴴ*tau*u = (t0 : ℂ) • (1 : Matrix Unit Unit ℂ) ∧
        vᴴ*tau*v = (t1 : ℂ) • (1 : Matrix Unit Unit ℂ) ∧
        0<t0 ∧ 0<t1 ∧ 0<omega ∧
        (C149.DRE45NormalizedPair.pairOrthoFrame u v (sigma i))ᴴ *
          C149.DRE45NormalizedPair.pairOrthoFrame u v (sigma i) = 1 ∧
        x+y=z ∧ p*q ≤ x*y/z ∧ p*q*z ≤ x*y ∧
        4*p*q ≤ z ∧ z ≤ 1 ∧
        x ≤ (z+Real.sqrt (z*(z-4*p*q)))/2 ∧
        y ≤ (z+Real.sqrt (z*(z-4*p*q)))/2 := by
  obtain ⟨X,sigma,Y,hs,hEig,hRY,hXY,hYY,hRev,hR,hKH,hKI,hKP,hRK,hYK⟩ :=
    C149.DRE45KernelPacket.actual_rectangular_kernel_packet (Uᴴ*W)
  refine ⟨X,sigma,Y,hs,hEig,hRY,hXY,hYY,hRev,hR,hKH,hKI,hKP,hRK,hYK,?_⟩
  intro i hi
  dsimp only
  let u := column (U*(X : Matrix I I ℂ)) i
  let v := column (W*Y) i
  obtain ⟨hu,hv,huv,hw,hlt,ha,hb,hf⟩ :=
    C149.DRE45PhysicalPacket.positive_mode_geometry tau U W X sigma Y i (q*scale)
      hTau hU hW hUW (mul_pos hq hscale) hlo (hs i) hi hXY hYY
  have hcap := C149.GeneralEarlyMassCap.weighted_pair_C3_C4 tau u v
    (sigma i) ((uᴴ*tau*u) () ()).re ((vᴴ*tau*v) () ()).re
    ((((uᴴ*tau*u) () ()).re+((vᴴ*tau*v) () ()).re)/(1-(sigma i)^2))
    (((uᴴ*tau*u) () ()).re /
      ((((uᴴ*tau*u) () ()).re+((vᴴ*tau*v) () ()).re)/(1-(sigma i)^2)))
    (((vᴴ*tau*v) () ()).re /
      ((((uᴴ*tau*u) () ()).re+((vᴴ*tau*v) () ()).re)/(1-(sigma i)^2)))
    p q scale hTau hu hv huv hw ha hb (hs i) hlt hp hq hscale hsum hlo hhi rfl rfl rfl
  exact ⟨hu,hv,huv,hw,hlt,ha,hb,hcap.1,hcap.2.1,hcap.2.2.1,hf,hcap.2.2.2⟩

end C149.GeneralEarlyPacket
