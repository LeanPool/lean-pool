/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/AlgebraicTopology/SimplicialComplex/FaceVector/Basic.lean`.
Modified for Lean Pool: module paths; only the declarations used by `SteffenPolyhedron`
are kept. -/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Tactic.Ring

/-!
# Face counts and Euler characteristics

The combinatorial Euler characteristic equals the alternating sum of face counts when the number
of faces is finite and their dimensions are bounded.
-/

public section

/-! ### 1. Face counts, Euler characteristics, `f`- and `h`-polynomials, and Eulerian spheres -/

namespace PreAbstractSimplicialComplex

section Definitions

variable {ι : Type*}

private theorem mem_faces_iff {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    σ ∈ K.faces ↔ σ ∈ K := Iff.rfl

/-- The `k`-dimensional face count `f_k(K)` of `K` (taking value `0` when infinite). -/
noncomputable def faceCount (K : PreAbstractSimplicialComplex ι) (k : ℕ) : ℕ :=
  Set.ncard {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1}

/-- Definitional equation for `PreAbstractSimplicialComplex.faceCount`. -/
theorem faceCount_def (K : PreAbstractSimplicialComplex ι) (k : ℕ) :
    K.faceCount k = Set.ncard {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1} := by rfl

/-- For `K` with finitely many faces, `f_k(K)` counts `(k + 1)`-vertex faces in `hK.toFinset`. -/
theorem faceCount_eq_card_filter {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (k : ℕ) : K.faceCount k = (hK.toFinset.filter fun σ ↦ σ.card = k + 1).card := by
  have heq : {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1} =
      ((hK.toFinset.filter fun σ ↦ σ.card = k + 1) : Set (Finset ι)) := by
    ext σ; simp [Set.Finite.mem_toFinset, mem_faces_iff]
  rw [faceCount_def, heq, Set.ncard_coe_finset]

/-- Combinatorial Euler characteristic `χ(K) = ∑ᶠ σ : Face K, (-1)^(|σ| + 1)` of `K`. -/
noncomputable def eulerChar (K : PreAbstractSimplicialComplex ι) : ℤ :=
  ∑ᶠ σ : TauCeti.SetLike.Face K, (-1 : ℤ) ^ (σ.val.card + 1)

/-- Definitional equation for `PreAbstractSimplicialComplex.eulerChar`. -/
theorem eulerChar_def (K : PreAbstractSimplicialComplex ι) :
    K.eulerChar = ∑ᶠ σ : TauCeti.SetLike.Face K, (-1 : ℤ) ^ (σ.val.card + 1) := by rfl

/-- For `K` with finitely many faces, `χ(K)` is the sum of `(-1)^(|σ| + 1)` over `hK.toFinset`. -/
theorem eulerChar_eq_sum_toFinset {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) :
    K.eulerChar = ∑ σ ∈ hK.toFinset, (-1 : ℤ) ^ (σ.card + 1) := by
  have : Finite (TauCeti.SetLike.Face K) := hK
  let := Fintype.ofFinite (TauCeti.SetLike.Face K)
  rw [eulerChar_def, finsum_eq_sum_of_fintype]
  exact Finset.sum_bij (fun (σ : TauCeti.SetLike.Face K) _ ↦ σ.val)
    (fun σ _ ↦ hK.mem_toFinset.mpr σ.property) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun σ hσ ↦ ⟨⟨σ, hK.mem_toFinset.mp hσ⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

end Definitions

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- The `k`-dimensional face count `f_k(K)` of an abstract simplicial complex `K`. -/
noncomputable def faceCount (K : AbstractSimplicialComplex ι) (k : ℕ) : ℕ :=
  K.toPreAbstractSimplicialComplex.faceCount k

/-- Definitional equation for `AbstractSimplicialComplex.faceCount`. -/
theorem faceCount_def (K : AbstractSimplicialComplex ι) (k : ℕ) :
    K.faceCount k = K.toPreAbstractSimplicialComplex.faceCount k := by rfl

/-- The combinatorial Euler characteristic `χ(K)` of an abstract simplicial complex `K`. -/
noncomputable def eulerChar (K : AbstractSimplicialComplex ι) : ℤ :=
  K.toPreAbstractSimplicialComplex.eulerChar

/-- Definitional equation for `AbstractSimplicialComplex.eulerChar`. -/
theorem eulerChar_def (K : AbstractSimplicialComplex ι) :
    K.eulerChar = K.toPreAbstractSimplicialComplex.eulerChar := by rfl

end AbstractSimplicialComplex

/-! ### 2. Alternating expansion by dimension -/

namespace PreAbstractSimplicialComplex

section StandardAndBounded

variable {ι : Type*}

/-- Alternating expansion `χ(K) = ∑_{k = 0}^{d - 1} (-1)^k f_k(K)` when bounded by `d`. -/
theorem eulerChar_eq_sum_faceCount {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) :
    K.eulerChar = ∑ k ∈ Finset.range d, (-1 : ℤ) ^ k * (K.faceCount k : ℤ) := by
  rw [eulerChar_eq_sum_toFinset hK,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.range d) (g := fun σ : Finset ι ↦ σ.card - 1)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilt : (hK.toFinset.filter fun σ ↦ σ.card - 1 = k) =
        hK.toFinset.filter fun σ ↦ σ.card = k + 1 :=
      Finset.filter_congr fun σ hσ ↦ by
        have := Finset.card_pos.mpr (K.isRelLowerSet_faces (hK.mem_toFinset.mp hσ)).1; omega
    have hconst : ∀ σ ∈ hK.toFinset.filter (fun σ ↦ σ.card = k + 1),
        (-1 : ℤ) ^ (σ.card + 1) = (-1 : ℤ) ^ k := fun σ hσ ↦ by
      rw [(Finset.mem_filter.mp hσ).2, pow_succ, pow_succ]; ring
    rw [hfilt, Finset.sum_congr rfl hconst, Finset.sum_const,
      faceCount_eq_card_filter hK k, nsmul_eq_mul, mul_comm]
  · intro σ hσ
    have hσK : σ ∈ K := hK.mem_toFinset.mp hσ
    have := Finset.card_pos.mpr (K.isRelLowerSet_faces hσK).1
    have := hd σ hσK
    exact Finset.mem_range.mpr (by omega)

end StandardAndBounded

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- Bounded-dimension alternating face-count formula for an abstract simplicial complex `K`. -/
theorem eulerChar_eq_sum_faceCount {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) :
    K.eulerChar = ∑ k ∈ Finset.range d, (-1 : ℤ) ^ k * (K.faceCount k : ℤ) := by
  rw [eulerChar_def]; exact PreAbstractSimplicialComplex.eulerChar_eq_sum_faceCount hK hd

end AbstractSimplicialComplex
