/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.NativeFrame
public import LeanPool.C179Clock.C179Ax.ConstantExtraction

/-! # Intrinsic Rows

Support for the physical clock synchronization theorem. -/

public section
namespace C179Ax.IntrinsicRows
open Cardinal Set
variable {C E F I : Type} [Field C] [Field E] [Field F] [CharZero C] [Algebra C E]
  [Algebra E F] [Algebra C F] [IsScalarTower C E F] [Algebra.EssFiniteType C E] [Fintype I]
local notation "j" => algebraMap E F

/-- Low transcendence degree of the actual finitely generated log/exp field
forces a nonzero constant-weight relation against every test derivation.
No transcendence basis, coordinate field, coordinate frame or internal
differential structure on E is supplied. -/
theorem low_rank (d : Derivation C F F)
    (constants : ∀ z:F,d z=0 → ∃ k:C,z=algebraMap C F k)
    (x y : I→E) (units : ∀ i,y i≠0)
    (ode : ∀ i,d (j (y i))=j (y i)*d (j (x i)))
    (moving : ∃ e:E,d (j e)≠0)
    (low : Algebra.trdeg C E < ((Fintype.card I+1:ℕ):Cardinal)) :
    ∃ c:I→C,(∃ i,c i≠0) ∧ ∀ D:Derivation C E E,
      ∑ i,algebraMap C E (c i)*(D (y i)/y i-D (x i))=0 := by
  classical
  have : FaithfulSMul C E := (faithfulSMul_iff_algebraMap_injective C E).mpr (algebraMap C
    E).injective
  obtain ⟨T,basis⟩ := C179Ax.BasisChoice.any_basis C E
  have cardLT : #T<((Fintype.card I+1:ℕ):Cardinal) := basis.1.cardinalMk_le_trdeg.trans_lt low
  have : Finite T := Cardinal.lt_aleph0_iff_finite.mp (cardLT.trans Cardinal.natCast_lt_aleph0)
  let _ : Fintype T := Fintype.ofFinite T
  have cap : Fintype.card T≤Fintype.card I := by
    have : Fintype.card T<Fintype.card I+1 := by simpa using cardLT
    omega
  obtain ⟨p,_,comm,ambient,internal⟩ := C179Ax.NativeFrame.frame (F:=F) basis
  let v (t:T) := d (j (t:E))
  have expand (a:E) : d (j a)=∑ t,v t*j (p t a) := ambient (d.compAlgebraMap E) a
  exact C179Ax.ConstantExtraction.from_axes d constants p v comm expand
    (fun D=>⟨fun s=>D (s:E),internal D⟩) moving cap x y units ode
end C179Ax.IntrinsicRows
