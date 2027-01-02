/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import LeanPool.Gichev.Final.ArticleFinal

/-!
# Reduction of homogeneous polynomials on a complex quadric
-/

@[expose] public section

noncomputable section
namespace Extremal.Cx
open MvPolynomial Finset Module Filter Topology
open ForgetDB.Harmonics.Signed.Gichev.Higher

variable {ι : Type} [Finite ι] {r : ℕ}

/-- The space of complex homogeneous polynomials of degree `r`. -/
abbrev H (ι : Type) (r : ℕ) := homogeneousSubmodule ι ℂ r

instance finite_H (ι : Type) [Finite ι] (r : ℕ) : FiniteDimensional ℂ (H ι r) := by
  classical
  let b : Module.Basis (Sym ι r) ℂ (H ι r) := by
    unfold H
    rw [homogeneousSubmodule_eq_finsupp_supported]
    exact (basisRestrictSupport ℂ {w : ι →₀ ℕ | w.degree = r}).reindex
      (Sym.equivNatSum ι r).symm
  exact Module.Finite.of_basis b

/-- Evaluation at `z` as a linear functional on forms of degree `r`. -/
def atPoint (r : ℕ) (z : ι → ℂ) : Dual ℂ (H ι r) :=
  (aeval (R := ℂ) z).toLinearMap.comp (H ι r).subtype

omit [Finite ι] in
lemma atPoint_eq (r : ℕ) (z : ι → ℂ) (p : H ι r) : atPoint r z p = eval z p.val := by
  change aeval z p.val = _
  rw [aeval_eq_eval]

/-- Every form of degree r + 1 agrees on S with a multiple of the
distinguished coordinate, the quotient being a form of degree r. -/
def Reduction (k : ι) (S : Set (ι → ℂ)) (r : ℕ) : Prop :=
  ∀ p : H ι (r + 1), ∃ q : H ι r, ∀ z ∈ S, atPoint (r + 1) z p = z k * atPoint r z q

/-- Linear combinations of reductions of basis elements extend to every
form outside the spectrum of one fixed operator. -/
theorem cofinite_reduction {k : ι} {S : ℂ → Set (ι → ℂ)}
    (h : ∀ p : H ι (r + 1), ∃ a : H ι (r + 1), ∀ t : ℂ, ∃ b : H ι r, ∀ z ∈ S t,
      atPoint (r + 1) z a + t * atPoint (r + 1) z p = z k * atPoint r z b) :
    ∀ᶠ t in cofinite, Reduction k (S t) r := by
  let e := Module.finBasis ℂ (H ι (r + 1))
  choose a ha using fun i => h (e i)
  let A : Module.End ℂ (H ι (r + 1)) := e.constr ℂ a
  have avoid : ∀ᶠ t in cofinite, ¬(-A).HasEigenvalue t :=
    eventually_cofinite.mpr (by simpa using (-A).finite_hasEigenvalue)
  filter_upwards [avoid] with t ht
  let T := A + t • (LinearMap.id : Module.End ℂ (H ι (r + 1)))
  have sur : Function.Surjective T := by
    apply LinearMap.injective_iff_surjective.mp
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    by_contra hn
    apply ht
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := w)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hn⟩
    change -(A w) = t • w
    exact neg_eq_of_add_eq_zero_right hw
  choose b hb using fun i => ha i t
  let B := e.constr ℂ b
  intro p
  obtain ⟨w, rfl⟩ := sur p
  refine ⟨B w, fun z hz => ?_⟩
  have E : (atPoint (r + 1) z).comp T = z k • (atPoint r z).comp B := by
    apply e.ext
    intro i
    simpa [T, A, B] using hb i z hz
  exact LinearMap.congr_fun E w

variable {S : Set (ι → ℂ)} {k : ι}

omit [Finite ι] in
/-- A common zero in the hyperplane at infinity is necessarily zero. -/
lemma Reduction.nonzero (h : Reduction k S r) {z : ι → ℂ} (hz : z ∈ S) (hne : z ≠ 0) :
    z k ≠ 0 := by
  intro he
  apply hne
  funext i
  obtain ⟨q, hq⟩ := h ⟨X i ^ (r + 1), isHomogeneous_X_pow _ _⟩
  have hh : z i ^ (r + 1) = 0 := by simpa [atPoint_eq, he] using hq z hz
  exact eq_zero_of_pow_eq_zero hh

/-- Normalize a complex vector by dividing each coordinate by its `k`-th coordinate. -/
def normal (k : ι) (z : ι → ℂ) : ι → ℂ := fun i => z i / z k

/-- The projective coordinates of a nonzero solution are eigenvalues
of the duals of the multiplication maps in degree r. -/
theorem Reduction.projective (h : Reduction k S r) :
    (normal k '' (S \ {0})).Finite := by
  let e := Module.finBasis ℂ (H ι r)
  have he (i : ι) (j) : ((e j).val * X i).IsHomogeneous (r + 1) :=
    IsHomogeneous.mul (e j).property (isHomogeneous_X ℂ i)
  choose q hq using fun i j => h ⟨_, he i j⟩
  let A (i) := e.constr ℂ (q i)
  apply (Set.Finite.pi' (fun i => Module.End.finite_hasEigenvalue (A i).dualMap)).subset
  rintro _ ⟨z, ⟨hz, hn⟩, rfl⟩ i
  have hk := h.nonzero hz hn
  change Module.End.HasEigenvalue (A i).dualMap (normal k z i)
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := atPoint r z)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · apply e.ext
    intro j
    change atPoint r z (A i (e j)) = z i / z k * atPoint r z (e j)
    simp only [A, e.constr_basis, div_mul_eq_mul_div, eq_div_iff hk]
    have ha := hq i j z hz
    simp only [atPoint_eq, map_mul, eval_X] at ha
    rw [atPoint_eq, atPoint_eq, mul_comm _ (z k), ←ha, mul_comm]
  intro hl
  have he := LinearMap.congr_fun hl ⟨X k ^ r, isHomogeneous_X_pow _ _⟩
  simp [atPoint_eq, hk] at he

omit [Finite ι] in
/-- Each projective point has at most two lifts to the complex quadric. -/
theorem Reduction.quadric [Fintype ι] (h : Reduction k S r) :
    {z ∈ S | ∑ i, (z i) ^ 2 = 1}.Finite := by
  let U := {z ∈ S | ∑ i, (z i) ^ 2 = 1}
  have sub : U ⊆ S \ {0} := by
    rintro z ⟨hz, hu⟩
    refine ⟨hz, ?_⟩
    rintro (rfl : z = 0)
    simp at hu
  apply Set.Finite.of_finite_fibers (normal k) (h.projective.subset (Set.image_mono sub))
  rintro _ ⟨x, hx, rfl⟩
  apply (Set.toFinite ({x, -x} : Set (ι → ℂ))).subset
  rintro y ⟨hy, hxy⟩
  have hxk := h.nonzero hx.1 (sub hx).2
  have hyk := h.nonzero hy.1 (sub hy).2
  have e : normal k y = normal k x := hxy
  let c := y k / x k
  have eq : y = c • x := by
    funext i
    have hh := (div_eq_div_iff hyk hxk).mp (congrFun e i)
    rw [Pi.smul_apply, smul_eq_mul, show c = _ from rfl, div_mul_eq_mul_div, eq_div_iff hxk,
      hh, mul_comm]
  have hc := hy.2
  rw [eq] at hc
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ←mul_sum, hx.2, mul_one] at hc
  rcases sq_eq_one_iff.mp hc with a|a <;> simp [eq, a]

end Extremal.Cx
end
