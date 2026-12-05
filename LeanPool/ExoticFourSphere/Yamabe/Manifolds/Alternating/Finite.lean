/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Alternating.Forms
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finite-dimensionality of Alternating
-/

namespace ExoticFourSphere

public section

noncomputable section


namespace Yamabe.Manifolds.Alternating

variable {E F G U V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {m n : ℕ}

lemma expand {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (f : (Fin n → E) →ₘₗ[ℝ] V) (x : Fin n → E) :
    f x = ∑ j : Fin n → ι, (∏ i, (b.coord (j i)) (x i)) • f (fun i => b (j i)) := by
  calc
    _ = f (fun i => ∑ k, b.coord k (x i) • b k) :=
      congrArg f (funext fun i => (b.sum_repr (x i)).symm)
    _ = _ := by
      rw [f.map_sum (fun i k => b.coord k (x i) • b k)]
      exact Finset.sum_congr rfl (fun _ _ => f.map_smul_univ ..)

lemma continuous_multilinear [FiniteDimensional ℝ E]
    (f : (Fin n → E) →ₘₗ[ℝ] V) : Continuous f := by
  let b := Module.finBasis ℝ E
  rw [funext (expand b f)]
  exact continuous_finsetSum _ fun j _ => (continuous_finsetProd _ fun i _ =>
    (b.coord (j i)).continuous_of_finiteDimensional.comp (continuous_apply i)).smul continuous_const

lemma expand_alt {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (a : Alternating E V n) (x : Fin n → E) :
    a x = ∑ j : Fin n → ι, (∏ i, (b.coord (j i)) (x i)) • a (fun i => b (j i)) :=
  expand _ a.toMultilinearMap _

variable [FiniteDimensional ℝ E]

/-- The equiv alg linear equivalence `Alternating E V n ≃ₗ[ℝ] (E [⋀^Fin n]→ₗ[ℝ] V)`. -/
@[expose] def equivAlg : Alternating E V n ≃ₗ[ℝ] (E [⋀^Fin n]→ₗ[ℝ] V) where
  toFun a := a.toAlternatingMap
  invFun f := { f with cont := continuous_multilinear f.toMultilinearMap }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma equivAlg_apply (a : Alternating E V n) : equivAlg a = a.toAlternatingMap := rfl

@[simp] lemma equivAlg_symm_apply (f : E [⋀^Fin n]→ₗ[ℝ] V) (x : Fin n → E) :
    equivAlg.symm f x = f x := rfl

instance [FiniteDimensional ℝ V] : FiniteDimensional ℝ (Alternating E V n) := by
  let b := Module.finBasis ℝ E
  let L : Alternating E V n →ₗ[ℝ] (Fin n → Fin (Module.finrank ℝ E)) → V :=
    { toFun := fun a j => a (fun i => b (j i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective L
  intro a c h
  ext x
  rw [expand_alt b a x, expand_alt b c x]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (congrFun h j)

end Yamabe.Manifolds.Alternating

end

end

end ExoticFourSphere
