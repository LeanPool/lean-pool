/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import LeanPool.Gichev.Extension.CxTemplate

/-!
# Linear independence by evaluation at coordinate vectors
-/

@[expose] public section

noncomputable section
namespace Extremal.Cx
open MvPolynomial Finset Module Filter Topology
open ForgetDB.Harmonics.Signed.Gichev.Higher

variable {ι J : Type} [Fintype ι] [Finite J]

/-- Real points with coordinate squares summing to one. -/
abbrev Points (ι : Type) [Fintype ι] := {x : ι → ℝ // ∑ i, (x i) ^ 2 = 1}
/-- Restrict the real-valued evaluation of a polynomial to the unit sphere. -/
def restrict (p : Poly ι) (x : Points ι) := val p x.val

omit [Fintype ι] [Finite J] in
lemma vary_val (p : J → Poly ι) (e : Option J ≃ ι) (d : J → ℕ) (t : ℝ) (j : J) (x : ι → ℝ) :
    val (vary p e d t j) x = val (p j) x + t * val (template e d j) x := by
  simp [val, vary, Complex.mul_re]

/-- Evaluation on the coordinate vectors omitting e(none) is the identity
matrix for the chosen directions. Independence holds already on the sphere. -/
theorem generic_independent {d : J → ℕ} (p : J → Poly ι) (e : Option J ≃ ι)
    (hd : ∀ j, 0 < d j) :
    ∀ᶠ t : ℝ in cofinite, LinearIndependent ℝ (fun j => restrict (vary p e d t j)) := by
  classical
  let := Fintype.ofFinite J
  let x (i : J) : Points ι := ⟨Pi.single (e (some i)) 1, by simp [Pi.single_apply]⟩
  have he (i j : J) : restrict (template e d j) (x i) = if j = i then 1 else 0 := by
    unfold restrict template val
    rw [eval_wave]
    by_cases h : j = i
    · subst j;simp [x]
    simp [x, h, zero_pow (hd j).ne']
  let T : Module.End ℝ (J → ℝ) :=
    { toFun := fun v i => -∑ j, v j * restrict (p j) (x i)
      map_add' := by intros;funext i;simp [add_mul, sum_add_distrib, add_comm]
      map_smul' := by intros;funext i;simp [mul_sum, mul_assoc] }
  have avoid : ∀ᶠ t in cofinite, ¬T.HasEigenvalue t :=
    eventually_cofinite.mpr (by simpa using T.finite_hasEigenvalue)
  filter_upwards [avoid] with t ht
  apply Fintype.linearIndependent_iff.mpr
  intro v hv
  by_contra hn
  apply ht
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun hh => hn (fun i => congrFun hh i)⟩
  funext i
  have hz := congrFun hv (x i)
  have he' (j) : restrict (vary p e d t j) (x i) =
      restrict (p j) (x i) + t * (if j = i then 1 else 0) := by
    rw [←he i j];exact vary_val ..
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul, he', mul_add, sum_add_distrib] at hz
  change -(∑ j, v j * restrict (p j) (x i)) = t * v i
  apply neg_eq_of_add_eq_zero_right
  simpa [mul_comm t] using hz

end Extremal.Cx
end
