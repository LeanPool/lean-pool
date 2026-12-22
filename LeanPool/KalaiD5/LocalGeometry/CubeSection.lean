/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Basic.Real.Basic

/-!
# The cube-section map: rank and kernel

For a family `v : ι → E` indexed by a finite type, `M_v` is mathlib's
`Fintype.linearCombination ℝ v : (ι → ℝ) →ₗ[ℝ] E`, used directly. We define

* `CubeSection.evalMap v : Module.Dual ℝ E →ₗ[ℝ] (ι → ℝ)`, `φ ↦ (φ (v i))ᵢ` (`ev_v`);
* `CubeSection.depSpace v`, the dependency space `K_v = ker M_v`;
* `CubeSection.rowSpace v`, the row space `L_v = im ev_v`;
* `CubeSection.coordSet v`, the coordinate set `J_v = {i | eᵢ ∈ L_v}`;
* `cubeSection v = L_v ∩ [-1, 1]^ι`.

A *Gale map* gets no definition: it is a linear map `Γ` with `LinearMap.ker Γ = rowSpace v`.

Conventions: the index set is a `Fintype ι` rather than `[q]`,
and an orthogonal complement `S^⊥` is written as membership through the dot product `⬝ᵥ`
(`mem_rowSpace_iff`, `mem_depSpace_iff`). The quotient-map example of (c) is mathlib's
`Submodule.ker_mkQ`. Declarations do not assume what they do not use: only `depSpace` and the
lemmas through `M_v` need `[Fintype ι]`, only the dimension counts need `[FiniteDimensional ℝ E]`,
and spanning (`hv`) is a hypothesis only in (a) and in the certificate of (c).

No polytope appears in this file.
-/

@[expose] public section

open Module

namespace KalaiD5

namespace CubeSection

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} (v : ι → E)

/-- The evaluation map `ev_v : E^* → ℝ^ι`, `φ ↦ (φ (v i))ᵢ`. -/
noncomputable def evalMap : Module.Dual ℝ E →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi fun i ↦ Module.Dual.eval ℝ E (v i)

/-- The dependency space `K_v = ker M_v` of linear dependencies of `v`. -/
noncomputable def depSpace [Fintype ι] : Submodule ℝ (ι → ℝ) :=
  LinearMap.ker (Fintype.linearCombination ℝ v)

/-- The row space `L_v = im ev_v`. -/
noncomputable def rowSpace : Submodule ℝ (ι → ℝ) :=
  LinearMap.range (evalMap v)

/-- The coordinate set `J_v = {i | eᵢ ∈ L_v}`. -/
noncomputable def coordSet [DecidableEq ι] : Set ι :=
  {i | Pi.single i 1 ∈ rowSpace v}

end CubeSection

/-- The cube section `L_v ∩ [-1, 1]^ι`. -/
noncomputable def cubeSection {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} (v : ι → E) :
    Set (ι → ℝ) :=
  (CubeSection.rowSpace v : Set (ι → ℝ)) ∩ Set.Icc (-1) 1

namespace CubeSection

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} [Fintype ι] {v : ι → E}

omit [Fintype ι] in
/-- The `i`-th coordinate of `ev_v φ` is `φ (v i)`. -/
@[simp]
theorem evalMap_apply (φ : Module.Dual ℝ E) (i : ι) : evalMap v φ i = φ (v i) := rfl

/-- `λ ∈ K_v` iff `M_v λ = 0`. -/
theorem mem_depSpace {l : ι → ℝ} : l ∈ depSpace v ↔ Fintype.linearCombination ℝ v l = 0 :=
  Iff.rfl

omit [Fintype ι] in
/-- `z ∈ L_v` iff `z = ev_v φ` for some `φ ∈ E^*`. -/
theorem mem_rowSpace {z : ι → ℝ} : z ∈ rowSpace v ↔ ∃ φ : Module.Dual ℝ E, evalMap v φ = z :=
  Iff.rfl

/-! ### (a) The pairing, surjectivity, injectivity and dimensions -/

variable (v) in
/-- Part (a): `⟨ev_v φ, λ⟩ = φ (M_v λ)`. -/
theorem evalMap_dotProduct (φ : Module.Dual ℝ E) (l : ι → ℝ) :
    evalMap v φ ⬝ᵥ l = φ (Fintype.linearCombination ℝ v l) := by
  simp [dotProduct, Fintype.linearCombination_apply, map_sum, mul_comm]

/-- Part (a): if `v` spans `E`, then `M_v` is surjective. -/
theorem linearCombination_surjective (hv : Submodule.span ℝ (Set.range v) = ⊤) :
    Function.Surjective (Fintype.linearCombination ℝ v) := by
  rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hv]

omit [Fintype ι] in
/-- Part (a): if `v` spans `E`, then `ev_v` is injective. -/
theorem evalMap_injective (hv : Submodule.span ℝ (Set.range v) = ⊤) :
    Function.Injective (evalMap v) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  refine LinearMap.ext_on_range hv fun i ↦ ?_
  simpa using congrFun hφ i

omit [Fintype ι] in
/-- Part (a): if `v` spans `E`, then `dim L_v = dim E`. -/
theorem finrank_rowSpace [FiniteDimensional ℝ E] (hv : Submodule.span ℝ (Set.range v) = ⊤) :
    finrank ℝ (rowSpace v) = finrank ℝ E := by
  rw [rowSpace, LinearMap.finrank_range_of_inj (evalMap_injective hv), Subspace.dual_finrank_eq]

/-- Part (a): if `v` spans `E`, then `dim K_v + dim E = |ι|`. -/
theorem finrank_depSpace_add [FiniteDimensional ℝ E] (hv : Submodule.span ℝ (Set.range v) = ⊤) :
    finrank ℝ (depSpace v) + finrank ℝ E = Fintype.card ι := by
  have h := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination ℝ v)
  rw [LinearMap.range_eq_top.2 (linearCombination_surjective hv), finrank_top,
    finrank_fintype_fun_eq_card] at h
  rw [depSpace]
  omega

/-- Part (a): if `v` spans `E`, then `dim E ≤ |ι|`. -/
theorem finrank_le_card [FiniteDimensional ℝ E] (hv : Submodule.span ℝ (Set.range v) = ⊤) :
    finrank ℝ E ≤ Fintype.card ι := by
  have := finrank_depSpace_add hv
  omega

/-! ### (b) `L_v = K_v^⊥` and `K_v = L_v^⊥` -/

/-- Part (b): `K_v = L_v^⊥`. -/
theorem mem_depSpace_iff {l : ι → ℝ} :
    l ∈ depSpace v ↔ ∀ z ∈ rowSpace v, z ⬝ᵥ l = 0 := by
  constructor
  · rintro hl _ ⟨φ, rfl⟩
    rw [evalMap_dotProduct, mem_depSpace.1 hl, map_zero]
  · intro h
    rw [mem_depSpace, ← Module.forall_dual_apply_eq_zero_iff ℝ]
    intro φ
    rw [← evalMap_dotProduct]
    exact h _ ⟨φ, rfl⟩

/-- Part (b): `L_v = K_v^⊥`. -/
theorem mem_rowSpace_iff {z : ι → ℝ} :
    z ∈ rowSpace v ↔ ∀ l ∈ depSpace v, l ⬝ᵥ z = 0 := by
  classical
  constructor
  · rintro ⟨φ, rfl⟩ l hl
    rw [dotProduct_comm, evalMap_dotProduct, mem_depSpace.1 hl, map_zero]
  · intro h
    -- The functional `⟨z, ·⟩` annihilates `K_v = ker M_v`, so it factors through `M_v`.
    have hmem : dotProductEquiv ℝ ι z ∈
        (LinearMap.ker (Fintype.linearCombination ℝ v)).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro l hl
      simpa [dotProduct_comm] using h l hl
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
    obtain ⟨φ, hφ⟩ := hmem
    refine ⟨φ, funext fun i ↦ ?_⟩
    have := LinearMap.congr_fun hφ (Pi.single i 1)
    simpa [Fintype.linearCombination_apply_single] using this

/-! ### (c) Gale maps -/

/-- Part (c): `z ↦ (λ ↦ ⟨z, λ⟩) ∈ K_v^*` is a Gale map. -/
theorem ker_dualMap_comp_dotProductEquiv [DecidableEq ι] :
    LinearMap.ker ((depSpace v).subtype.dualMap ∘ₗ (dotProductEquiv ℝ ι).toLinearMap) =
      rowSpace v := by
  ext z
  rw [mem_rowSpace_iff, LinearMap.mem_ker]
  constructor
  · intro h l hl
    rw [dotProduct_comm]
    simpa using LinearMap.congr_fun h ⟨l, hl⟩
  · intro h
    ext ⟨l, hl⟩
    simpa [dotProduct_comm] using h l hl

/-- Part (c), the certificate: a matrix whose rows are dependencies of `v`
and whose rank is `|ι| - dim E` is a Gale map for a spanning `v`. -/
theorem ker_mulVecLin_eq_rowSpace [FiniteDimensional ℝ E] {κ : Type*} [Finite κ]
    (Γ : Matrix κ ι ℝ) (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hrows : ∀ k, Fintype.linearCombination ℝ v (Γ k) = 0)
    (hrank : Γ.rank + finrank ℝ E = Fintype.card ι) :
    LinearMap.ker Γ.mulVecLin = rowSpace v := by
  let := Fintype.ofFinite κ
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨φ, rfl⟩
    rw [LinearMap.mem_ker]
    funext k
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct_comm, evalMap_dotProduct, hrows k,
      map_zero, Pi.zero_apply]
  · have h := LinearMap.finrank_range_add_finrank_ker Γ.mulVecLin
    rw [finrank_fintype_fun_eq_card] at h
    rw [Matrix.rank] at hrank
    rw [finrank_rowSpace hv]
    omega

/-! ### (d) The coordinate set -/

section coordSet

variable [DecidableEq ι] {i : ι}

/-- Part (d), (i) ↔ (ii): `i ∈ J_v` iff every dependency vanishes at `i`. -/
theorem mem_coordSet_iff_forall_depSpace :
    i ∈ coordSet v ↔ ∀ l ∈ depSpace v, l i = 0 := by
  simp [coordSet, mem_rowSpace_iff, dotProduct_single]

omit [Fintype ι] in
/-- Part (d), (i) ↔ (iii): `i ∈ J_v` iff the `i`-th column of a Gale map
vanishes. -/
theorem mem_coordSet_iff_map_single_eq_zero {W : Type*} [AddCommGroup W] [Module ℝ W]
    (Γ : (ι → ℝ) →ₗ[ℝ] W) (hΓ : LinearMap.ker Γ = rowSpace v) :
    i ∈ coordSet v ↔ Γ (Pi.single i 1) = 0 := by
  rw [← LinearMap.mem_ker, hΓ]
  rfl

omit [Fintype ι] in
/-- Part (d), (i) ↔ (iv): `i ∈ J_v` iff some `φᵢ ∈ E^*` satisfies
`φᵢ (v j) = δᵢⱼ` for all `j`. -/
theorem mem_coordSet_iff_exists_dual :
    i ∈ coordSet v ↔ ∃ φ : Module.Dual ℝ E, ∀ j, φ (v j) = (Pi.single i 1 : ι → ℝ) j := by
  simp only [coordSet, Set.mem_ofPred_eq, mem_rowSpace, funext_iff, evalMap_apply]

end coordSet

end CubeSection

end KalaiD5
