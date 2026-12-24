/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.BondGraphs.Dirac
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bond graph junctions and Kirchhoff networks as Dirac structures

The power-conserving elements of a bond graph are its junctions (`0` and `1`), its
transformers (`TF`) and its gyrators (`GY`). On a finite set of bonds `ι`, flows and efforts are
vectors of `EuclideanSpace ℝ ι`, and the power carried by a configuration is `∑ i, f i * e i`
(`power_euclidean`). With every bond oriented the same way (towards the junction or away from
it), the junction laws read as follows, for an orientation vector `σ` (entries `±1`, or the
moduli of a transformer):

* a `0`-junction has a common effort and balancing flows: `⟪σ, f⟫ = 0` and `e ∈ ℝ ∙ σ`
  (`zeroJunction`);
* a `1`-junction has a common flow and balancing efforts: `f ∈ ℝ ∙ σ` and `⟪σ, e⟫ = 0`
  (`oneJunction`); a transformer of modulus `m` on two bonds is the `1`-junction along
  `(1, m)` (`transformer`);
* the effort-graph model of a gyrator relates efforts to flows by a skew-adjoint map
  (`isDirac_gyrator`, using `effortGraph`).

We prove that each of these is a Dirac structure, hence conserves power. More generally, for a
linear map `A : E → F` between finite-dimensional inner product spaces (for an electrical
network, the incidence map of its graph), the *Kirchhoff network* `A f = 0`, `e ∈ range A†`
(current law and voltage law) is a Dirac structure (`isDirac_kirchhoffNetwork`), and it
satisfies Tellegen's theorem across two configurations (`inner_eq_zero_of_mem_kirchhoffNetwork`).
The network proofs use Mathlib's identity between the orthogonal of the kernel and the range
of the adjoint. The junctions and transformer follow §2.2.1 of van der Schaft and Jeltsema,
*Port-Hamiltonian Systems Theory: An Introductory Overview* (2014).
-/

@[expose] public section

noncomputable section

namespace LeanPool.BondGraphs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Junctions

/-- The `0`-junction with orientation `σ`: flows balance (`⟪σ, f⟫ = 0`) and efforts are a
common effort carried along `σ`. -/
def zeroJunction (σ : E) : Submodule ℝ (E × E) :=
  ((ℝ ∙ σ)ᗮ).prod (ℝ ∙ σ)

/-- The `1`-junction with orientation `σ`: flows are a common flow carried along `σ`, and
efforts balance (`⟪σ, e⟫ = 0`). -/
def oneJunction (σ : E) : Submodule ℝ (E × E) :=
  (ℝ ∙ σ).prod (ℝ ∙ σ)ᗮ

theorem mem_zeroJunction {σ : E} {x : E × E} :
    x ∈ zeroJunction σ ↔ inner ℝ σ x.1 = 0 ∧ ∃ c : ℝ, c • σ = x.2 := by
  rw [zeroJunction, Submodule.mem_prod, Submodule.mem_orthogonal_singleton_iff_inner_right,
    Submodule.mem_span_singleton]

theorem mem_oneJunction {σ : E} {x : E × E} :
    x ∈ oneJunction σ ↔ (∃ c : ℝ, c • σ = x.1) ∧ inner ℝ σ x.2 = 0 := by
  rw [oneJunction, Submodule.mem_prod, Submodule.mem_orthogonal_singleton_iff_inner_right,
    Submodule.mem_span_singleton]

/-- The effort graph used to model a gyrator. Its Dirac condition is skew-adjointness of `J`.
For a nonzero coupling `β`, the two-port relation in §2.2.1, (2.11), of van der Schaft and
Jeltsema has this form with `J (f₁, f₂) = (-f₂ / β, f₁ / β)`. At `β = 0` that relation fixes
both flows at zero and leaves the efforts free. -/
def gyrator (J : E →ₗ[ℝ] E) : Submodule ℝ (E × E) :=
  effortGraph J

/-- A gyrator with a skew-adjoint map is a Dirac structure. -/
theorem isDirac_gyrator {J : E →ₗ[ℝ] E} (hJ : IsSkew J) : IsDirac (gyrator J) :=
  (isDirac_effortGraph_iff J).2 hJ

/-- A `0`-junction is a Dirac structure. -/
theorem isDirac_zeroJunction (σ : E) : IsDirac (zeroJunction σ) := by
  have : CompleteSpace (ℝ ∙ σ) := FiniteDimensional.completeSpace ℝ _
  unfold IsDirac zeroJunction
  rw [orth_prod, Submodule.orthogonal_orthogonal]

/-- A `1`-junction is a Dirac structure. -/
theorem isDirac_oneJunction (σ : E) : IsDirac (oneJunction σ) := by
  have : CompleteSpace (ℝ ∙ σ) := FiniteDimensional.completeSpace ℝ _
  unfold IsDirac oneJunction
  rw [orth_prod, Submodule.orthogonal_orthogonal]

/-- The power orthogonal of a `0`-junction is itself. -/
theorem orth_zeroJunction (σ : E) : orth (zeroJunction σ) = zeroJunction σ :=
  isDirac_zeroJunction σ

/-- The power orthogonal of a `1`-junction is itself. -/
theorem orth_oneJunction (σ : E) : orth (oneJunction σ) = oneJunction σ :=
  isDirac_oneJunction σ

end Junctions

section Euclidean

variable {ι : Type*} [Fintype ι]

/-- The power of a configuration of flows and efforts on a finite set of bonds is the sum over
the bonds of flow times effort. -/
theorem power_euclidean (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    power x = ∑ i, x.1.ofLp i * x.2.ofLp i := by
  rw [power, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply, TrivialStar.star_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem inner_toLp_euclidean (s : ι → ℝ) (v : EuclideanSpace ℝ ι) :
    inner ℝ (WithLp.toLp 2 s : EuclideanSpace ℝ ι) v = ∑ i, s i * v.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, dotProduct]
  simp only [Pi.star_apply, TrivialStar.star_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Power conservation on bonds.** In a Dirac structure on a finite set of bonds, the sum over
the bonds of flow times effort vanishes. -/
theorem IsDirac.sum_mul_eq_zero {D : Submodule ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hD : IsDirac D) {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx : x ∈ D) :
    ∑ i, x.1.ofLp i * x.2.ofLp i = 0 := by
  rw [← power_euclidean]
  exact hD.power_eq_zero hx

/-- A `0`-junction on bonds with signs `s`: the signed flows sum to zero and every effort is the
common effort times its sign. -/
theorem mem_zeroJunction_toLp {s : ι → ℝ} {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    x ∈ zeroJunction (WithLp.toLp 2 s : EuclideanSpace ℝ ι) ↔
      ∑ i, s i * x.1.ofLp i = 0 ∧ ∃ c : ℝ, ∀ i, x.2.ofLp i = c * s i := by
  rw [mem_zeroJunction, inner_toLp_euclidean]
  refine and_congr_right fun _ => exists_congr fun c => ?_
  constructor
  · rintro h i
    rw [← h]
    simp
  · intro h
    ext i
    simp [h i]

/-- A `1`-junction on bonds with signs `s`: every flow is the common flow times its sign, and the
signed efforts sum to zero. -/
theorem mem_oneJunction_toLp {s : ι → ℝ} {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    x ∈ oneJunction (WithLp.toLp 2 s : EuclideanSpace ℝ ι) ↔
      (∃ c : ℝ, ∀ i, x.1.ofLp i = c * s i) ∧ ∑ i, s i * x.2.ofLp i = 0 := by
  rw [mem_oneJunction, inner_toLp_euclidean]
  refine and_congr_left fun _ => exists_congr fun c => ?_
  constructor
  · rintro h i
    rw [← h]
    simp
  · intro h
    ext i
    simp [h i]

/-- A transformer of modulus `m` between two bonds: `f₂ = m f₁` and `e₁ + m e₂ = 0`, with both
bonds oriented towards the transformer. It is the `1`-junction along `(1, m)`. -/
def transformer (m : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  oneJunction (WithLp.toLp 2 ![1, m] : EuclideanSpace ℝ (Fin 2))

theorem mem_transformer {m : ℝ} {x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} :
    x ∈ transformer m ↔
      x.1.ofLp 1 = m * x.1.ofLp 0 ∧ x.2.ofLp 0 + m * x.2.ofLp 1 = 0 := by
  rw [transformer, mem_oneJunction_toLp, Fin.sum_univ_two]
  simp_rw [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    mul_one, one_mul]
  constructor
  · rintro ⟨⟨c, h0, h1⟩, h⟩
    refine ⟨?_, h⟩
    rw [h0, h1]
    ring
  · rintro ⟨h1, h⟩
    refine ⟨⟨x.1.ofLp 0, rfl, ?_⟩, h⟩
    rw [h1]
    ring

/-- A transformer is a Dirac structure. -/
theorem isDirac_transformer (m : ℝ) : IsDirac (transformer m) :=
  isDirac_oneJunction _

/-- **Power conservation in a transformer**: `f₁ e₁ + f₂ e₂ = 0`. -/
theorem transformer_power {m : ℝ} {x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ transformer m) : x.1.ofLp 0 * x.2.ofLp 0 + x.1.ofLp 1 * x.2.ofLp 1 = 0 := by
  have h := (isDirac_transformer m).sum_mul_eq_zero hx
  rwa [Fin.sum_univ_two] at h

end Euclidean

section Network

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The kernel of a linear map is the orthogonal of the range of its adjoint. -/
theorem ker_eq_orthogonal_range_adjoint (A : E →ₗ[ℝ] F) :
    LinearMap.ker A = (LinearMap.range (LinearMap.adjoint A))ᗮ := by
  rw [LinearMap.orthogonal_range, LinearMap.adjoint_adjoint]

/-- The Kirchhoff network of a linear map `A : E → F`: flows satisfy the current law `A f = 0`
and efforts satisfy the voltage law `e = A† p` for some potential `p`. -/
def kirchhoffNetwork (A : E →ₗ[ℝ] F) : Submodule ℝ (E × E) :=
  (LinearMap.ker A).prod (LinearMap.range (LinearMap.adjoint A))

theorem mem_kirchhoffNetwork {A : E →ₗ[ℝ] F} {x : E × E} :
    x ∈ kirchhoffNetwork A ↔ A x.1 = 0 ∧ ∃ p, LinearMap.adjoint A p = x.2 := by
  rw [kirchhoffNetwork, Submodule.mem_prod, LinearMap.mem_ker, LinearMap.mem_range]

private theorem kirchhoffNetwork_eq_kirchhoff (A : E →ₗ[ℝ] F) :
    kirchhoffNetwork A = kirchhoff (LinearMap.ker A) := by
  rw [kirchhoffNetwork, kirchhoff, LinearMap.orthogonal_ker]

/-- **Kirchhoff's laws define a Dirac structure.** -/
theorem isDirac_kirchhoffNetwork (A : E →ₗ[ℝ] F) : IsDirac (kirchhoffNetwork A) := by
  rw [kirchhoffNetwork_eq_kirchhoff]
  exact isDirac_kirchhoff _

/-- **Tellegen's theorem.** Flows of one configuration of a Kirchhoff network and efforts of
another are orthogonal. -/
theorem inner_eq_zero_of_mem_kirchhoffNetwork {A : E →ₗ[ℝ] F} {x y : E × E}
    (hx : x ∈ kirchhoffNetwork A) (hy : y ∈ kirchhoffNetwork A) : inner ℝ x.1 y.2 = 0 := by
  rw [kirchhoffNetwork_eq_kirchhoff] at hx hy
  exact inner_eq_zero_of_mem_kirchhoff hx hy

end Network

end LeanPool.BondGraphs
