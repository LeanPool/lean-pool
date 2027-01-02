/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Realization

/-! # A real orthonormal harmonic basis for the shared Gaussian experiment -/

@[expose] public section
noncomputable section
open Real Finset MvPolynomial
namespace ForgetDB.Harmonics.Angular.Cartesian

/-- The extra index is the zonal mode. The two Boolean indices choose
cosine and sine, in that order. -/
abbrev Index (n : ℕ) := Option (Fin n × Bool)

variable {n : ℕ}

/-- Group the real coordinates into a zonal coefficient and cosine-sine pairs. -/
def asExpansion (v : Index n → ℝ) : Expansion n :=
  ⟨v none, fun i => ⟨v (some (i, true)), v (some (i, false))⟩⟩

/-- Read the zonal and Fourier coefficients of an expansion as a single coordinate vector. -/
def coordinates (F : Expansion n) : Index n → ℝ
  | none => F.zonal
  | some (i, true) => (F.modes i).a
  | some (i, false) => (F.modes i).b

theorem coordinates_inverse (F : Expansion n) : asExpansion (coordinates F) = F := rfl

/-- Values of all degree-n basis functions at height `h` and azimuth `t`. -/
def basisValue (h t : ℝ) : Index n → ℝ
  | none => (base n 0).eval h
  | some (i, true) => amplitude 1 h i * cos ((↑(i.val + 1 : ℕ) : ℝ) * t)
  | some (i, false) => amplitude 1 h i * sin ((↑(i.val + 1 : ℕ) : ℝ) * t)

theorem synthesis (v : Index n → ℝ) (h t : ℝ) :
    (asExpansion v).value h t = ∑ j, v j * basisValue h t j := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, Expansion.value, harmonic, wave]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [mode, asExpansion, basisValue]
  ring

theorem parseval (v w : Index n → ℝ) :
    inner (asExpansion v).value (asExpansion w).value = ∑ j, v j * w j := by
  rw [Expansion.inner_value, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [asExpansion, dot, Fintype.sum_bool]

/-- The coordinate vector that selects one angular basis function. -/
def unitVector (j : Index n) : Index n → ℝ := fun k => if k = j then 1 else 0

/-- A solid harmonic realizing the basis function indexed by `j` on the unit sphere. -/
def basisForm (j : Index n) : R :=
  Classical.choose (realize (asExpansion (unitVector j)))

theorem basis_harmonic (j : Index n) : Signed.Harmonic n (basisForm j) :=
  (Classical.choose_spec (realize (asExpansion (unitVector j)))).1

theorem basis_value (j : Index n) {h : ℝ} (hh : h ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    eval (point h t) (basisForm j) = (asExpansion (unitVector j)).value h t :=
  (Classical.choose_spec (realize (asExpansion (unitVector j)))).2 h hh t

theorem basis_ortho (i j : Index n) :
    Signed.average (basisForm i * basisForm j) = if i = j then 1 else 0 := by
  have he : Signed.average (basisForm i * basisForm j) =
      inner (asExpansion (unitVector i)).value (asExpansion (unitVector j)).value := by
    apply chart_average ((basis_harmonic i).1.mul (basis_harmonic j).1)
    intro h hh t
    rw [map_mul, basis_value i hh, basis_value j hh]
  rw [he, parseval]
  simp [unitVector, eq_comm]

theorem basis_sum (v : Index n → ℝ) {h : ℝ} (hh : h ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    eval (point h t) (∑ j, v j • basisForm j) = (asExpansion v).value h t := by
  rw [map_sum, synthesis]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_eq_C_mul, map_mul, eval_C, basis_value i hh, synthesis]
  simp [unitVector, ite_mul]

theorem basis_span {p : R} (hp : Signed.Harmonic n p) :
    ∃ v : Index n → ℝ, p = ∑ j, v j • basisForm j := by
  obtain ⟨F, he⟩ := expand hp.1 hp.2
  refine ⟨coordinates F, ext_sphere hp.1 (IsHomogeneous.sum _ _ _ ?_) ?_⟩
  · intro j _
    rw [smul_eq_C_mul]
    exact (basis_harmonic j).1.C_mul _
  · intro h hh t
    rw [he h hh t, basis_sum _ hh, coordinates_inverse]

/-- A numbering of the zonal mode and the n cosine-sine pairs by `2 * n + 1` indices. -/
def numbering (n : ℕ) : Law.Modes n ≃ Index n :=
  Fintype.equivOfCardEq (by simp [Law.Modes, Index, mul_comm])

/-- An inhabitant for every degree, including zero, in the exact type
used to sample two independent real Gaussian coefficient vectors. -/
def basis (n : ℕ) : Law.Basis n where
  mode i := basisForm (numbering n i)
  harmonic i := basis_harmonic _
  ortho i j := by simp [basis_ortho]
  spans p hp := by
    obtain ⟨v, hv⟩ := basis_span hp
    exact ⟨v ∘ numbering n, hv.trans ((numbering n).sum_comp (fun j => v j • basisForm j)).symm⟩

theorem basis_nonempty (n : ℕ) : Nonempty (Law.Basis n) := ⟨basis n⟩

theorem sample_value (x : Law.Sample n) (i : Bool)
    {h : ℝ} (hh : h ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    eval (point h t) (Law.expansion (basis n).mode x i) =
      (asExpansion (fun j => x (i, (numbering n).symm j))).value h t := by
  rw [← basis_sum _ hh, ← (numbering n).sum_comp (fun j => x (i,
    (numbering n).symm j) • basisForm j)]
  simp [Law.expansion, basis]

end ForgetDB.Harmonics.Angular.Cartesian
