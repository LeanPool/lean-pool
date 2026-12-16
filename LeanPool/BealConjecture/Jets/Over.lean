/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Residue

/-! # Over in the Jets development -/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open NumberField
open scoped TensorProduct

variable (K : Type) [Field K] [NumberField K] (A : Type) [CommRing A]

/-- Extension of coefficients by the ring of integers of K. -/
def Over := A ⊗[ℤ] 𝓞 K
deriving CommRing

namespace Over

variable {K A}

/-- The l for the local jet construction, given by `algebraMap A (A ⊗[ℤ] 𝓞 K)`. -/
def l : A →+* Over K A := algebraMap A (A ⊗[ℤ] 𝓞 K)
/-- The r for the local jet construction, given by
  `Algebra.TensorProduct.includeRight.toRingHom`. -/
def r : 𝓞 K →+* Over K A := Algebra.TensorProduct.includeRight.toRingHom

/-- The ix for the local jet construction, given by `Fin (Module.finrank ℚ K)`. -/
abbrev Ix (K : Type) [Field K] [NumberField K] := Fin (Module.finrank ℚ K)

/-- The basis for the local jet construction, given by `(Module.finBasis ℤ (𝓞 K)).reindex
  (finCongr (RingOfIntegers.rank K))`. -/
def basis (K : Type) [Field K] [NumberField K] : Module.Basis (Ix K) ℤ (𝓞 K) :=
  (Module.finBasis ℤ (𝓞 K)).reindex (finCongr (RingOfIntegers.rank K))

/-- The equivalence for the local jet construction, given by `((basis K).baseChange
  A).equivFun.toAddEquiv`. -/
def equiv : Over K A ≃+ (Ix K → A) :=
  ((basis K).baseChange A).equivFun.toAddEquiv

/-- The projection for the local jet construction, given by `(Pi.evalAddMonoidHom (fun _ => A)
  i).comp equiv.toAddMonoidHom`. -/
@[expose] def proj (i : Ix K) : Over K A →+ A :=
  (Pi.evalAddMonoidHom (fun _ => A) i).comp equiv.toAddMonoidHom

instance [Finite A] : Finite (Over K A) := Finite.of_equiv _ equiv.symm.toEquiv

lemma proj_r (i : Ix K) (z : 𝓞 K) :
    proj i (r z) = ((basis K).equivFun z i : A) := by
  change ((basis K).baseChange A).repr (1 ⊗ₜ[ℤ] z) i = _
  rw [Module.Basis.baseChange_repr_tmul, zsmul_eq_mul, mul_one]
  rfl

lemma proj_l_mul (i : Ix K) (a : A) (x : Over K A) :
    proj i (l a * x) = a * proj i x := by
  unfold Over at x
  change ((basis K).baseChange A).repr (algebraMap A _ a * x) i = _
  rw [← Algebra.smul_def, map_smul]
  rfl

lemma sum (x : Over K A) :
    ∑ i, l (proj i x) * r (basis K i) = x := by
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (((basis K).baseChange A).sum_repr x)
  rw [Module.Basis.baseChange_apply]
  exact (Algebra.smul_def (proj i x) ((1 : A) ⊗ₜ[ℤ] basis K i)).symm

lemma proj_mul_left (i : Ix K) (x y : Over K A) :
    proj i (x * y) = ∑ j, proj j y * proj i (x * r (basis K j)) := by
  conv_lhs => rw [← sum y, Finset.mul_sum, map_sum]
  simp_rw [mul_left_comm x, proj_l_mul]

section

omit [NumberField K]
variable {B : Type} [CommRing B] (f : A →+* B) (g : 𝓞 K →+* B)

/-- Lift a pair of ring homomorphisms. -/
def lift : Over K A →+* B :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom (fun _ _ => Commute.all ..)).toRingHom

private lemma lift_tmul (x : A) (z : 𝓞 K) :
    lift f g (x ⊗ₜ[ℤ] z) = f x * g z :=
  Algebra.TensorProduct.lift_tmul ..

lemma lift_l (x : A) : lift f g (l x) = f x := by
  change lift f g (x ⊗ₜ[ℤ] 1) = _
  rw [lift_tmul, map_one, mul_one]

lemma lift_r (x : 𝓞 K) : lift f g (r x) = g x := by
  change lift f g (1 ⊗ₜ[ℤ] x) = _
  rw [lift_tmul, map_one, one_mul]

end

variable {n : ℕ}

/-- The literal for the local jet construction, given by `ModO.lift r (by rw [← map_natCast l,
  hn, map_zero])`. -/
def literal (hn : (n : A) = 0) : ModO K n →+* Over K A :=
  ModO.lift r (by rw [← map_natCast l, hn, map_zero])

omit [NumberField K] in
lemma literal_modO (hn : (n : A) = 0) (x : 𝓞 K) :
    literal hn (modO n x) = r x :=
  ModO.lift_modO ..

lemma literal_proj (hn : (n : A) = 0) (f : ZMod n →+* A) (x : ModO K n) (i : Ix K) :
    proj i (literal hn x) = f (ModO.equiv (basis K) n x i) := by
  obtain ⟨x,rfl⟩ := modO_surjective x
  rw [literal_modO, proj_r, ModO.equiv_modO, map_intCast]

end Over
end OAI.NumberTheory.Beal.Jets
