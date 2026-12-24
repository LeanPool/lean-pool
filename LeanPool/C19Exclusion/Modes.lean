/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Exclusion.Directions
public import LeanPool.LatticeDiracDerivation.LorentzSpin
public import LeanPool.LatticeDiracDerivation.PositiveFrequencyCurrentBridge

/-! # Full words and the two-dimensional positive sector -/

@[expose] public section

noncomputable section

namespace C19Bell.Whole
open LeanDirac C19Heisenberg C19Pauli C19Born
open Creation (electron)

/-- Two corner indices with complex entries. -/
abbrev Table := CubicalCorner → CubicalCorner → ℂ
/-- Ordinary ordered product of two words. -/
def product (a b : CubicalCell8) : Table := fun i j => a i * b j
/-- Interchange the two indices. -/
def swap (t : Table) : Table := fun i j => t j i

private theorem inject_zero (copy : Bool) (p : CubicalCell4) (z : embed copy p = 0) :
    p = 0 := by
  have hz : embed copy 0 = 0 := by simpa using! embed_linear copy 0 0 p p
  have inj : Function.Injective (embed copy) := by
    cases copy
    · exact cubical_dirac_embed_minus_injective
    · exact cubical_dirac_embed_plus_injective
  exact inj (z.trans hz.symm)

theorem nonzero (copy : Bool) (k : LatticeMomentum) {u : UniformCell2} (hu : u ≠ 0) :
    electron copy k u ≠ 0 := by
  intro z
  have e := inject_zero copy (spinor k u) z
  apply hu
  have hp : 0 < positiveFrequencyScale chi0 (shellEnergy k) := by
    have := shell_pos k
    unfold positiveFrequencyScale chi0
    positivity
  unfold spinor canonicalSpectralMomentumReadout at e
  rw [canonical_spectral_readout_positive_phase _ _ _ _ _ (shell_pos _).ne'] at e
  funext j
  have r : (positiveFrequencyScale chi0 (shellEnergy k) : ℂ) * u j = 0 := by
    fin_cases j
    · exact congrFun e 0
    · exact congrFun e 1
  exact (mul_eq_zero.mp r).resolve_left (Complex.ofReal_ne_zero.mpr hp.ne')

theorem unsigned (a b : CubicalCell8) : swap (product a b) = product b a := by
  funext i j
  exact mul_comm _ _

theorem nonalternating {a b : CubicalCell8} (ha : a ≠ 0) (hb : b ≠ 0) :
    swap (product a b) ≠ -product a b := by
  intro eq
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hb
  have diag : a i * b i = 0 := Exchange.self_neg_zero (congrFun (congrFun eq i) i)
  have zero : b i = 0 := (mul_eq_zero.mp diag).resolve_left hi
  have off : a j * b i = -(a i * b j) := congrFun (congrFun eq i) j
  rw [zero,mul_zero,eq_comm,neg_eq_zero] at off
  exact mul_ne_zero hi hj off

theorem full_pair (c d : Bool) (k l : LatticeMomentum) {u v : UniformCell2}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    let a := electron c k u
    let b := electron d l v
    swap (product a b) = product b a ∧ swap (product a b) ≠ -product a b :=
  ⟨unsigned _ _,nonalternating (nonzero c k hu) (nonzero d l hv)⟩

/-- Signed flip on the first index. -/
def first (k : Fin 3) (t : Table) : Table := fun i j =>
  cubicalGamma k (fun a => t a j) i
/-- Signed flip on the second index. -/
def second (k : Fin 3) (t : Table) : Table := fun i j =>
  cubicalGamma k (t i) j

/-- Independent actions commute even on arbitrary 8 by 8 tables.
Reversing two distinct directions on one word really does give a minus. -/
theorem corners (i j : Fin 3) (ne : i ≠ j) (t : Table) :
    first i (second j t) = second j (first i t) ∧
    first i (first j t) = -first j (first i t) := by
  constructor
  · funext a b
    simp only [first,second,cubicalGamma]
    ring
  · funext a b
    exact congrFun (cubical_gamma_anticommute i j ne (fun k => t k b)) a

theorem turns (i j : Fin 3) (a b : CubicalCell8) :
    product (cubicalContinuousTurn (2*Real.pi) i a) b = -product a b ∧
    product (cubicalContinuousTurn (2*Real.pi) i a)
      (cubicalContinuousTurn (2*Real.pi) j b) = product a b := by
  rw [cubical_continuous_turn_two_pi,cubical_continuous_turn_two_pi]
  constructor <;> funext x y <;> simp [product]

/-- If whole words have arrived in reversed order up to phases,
the comparison with the swapped product measures only their product. -/
theorem arrived (a b : CubicalCell8) (s t : ℂ) :
    product (fun i => s*b i) (fun i => t*a i) =
      fun i j => (s*t) * swap (product a b) i j := by
  funext i j
  simp only [product,swap]
  ring

theorem minus_iff {a b : CubicalCell8} (ha : a ≠ 0) (hb : b ≠ 0) (s t : ℂ) :
    product (fun i => s*b i) (fun i => t*a i) = -swap (product a b) ↔ s*t = -1 := by
  rw [arrived]
  constructor
  · intro e
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hb
    apply mul_right_cancel₀ (show a i*b j ≠ 0 from mul_ne_zero hi hj)
    rw [neg_one_mul]
    exact congrFun (congrFun e j) i
  · intro e
    funext i j
    simp [e]

end C19Bell.Whole

namespace C19Bell.SpinDimension
open LeanDirac C19Heisenberg C19Pauli C19Born
open Creation (electron)
open Complex (I)

/-- Momentum scaled by the C19 continuum speed. -/
def p (k : LatticeMomentum) (i : Fin 3) := c19ContinuumSpeed * k i

/-- The positive spectral equation in standard coordinates. -/
def shell4 (k : LatticeMomentum) (z : CubicalCell4) : Prop :=
  cubicalStandardHamiltonian chi0 (p k 0) (p k 1) (p k 2) z =
    fun j => (shellEnergy k : ℂ) * z j

/-- The positive spectral equation on all eight corners. -/
def shell8 (k : LatticeMomentum) (z : CubicalCell8) : Prop :=
  cubicalNativeHamiltonian chi0 (p k 0) (p k 1) (p k 2) z =
    fun j => (shellEnergy k : ℂ) * z j

private theorem pos (k : LatticeMomentum) : 0 < shellEnergy k + chi0 :=
  add_pos (shell_pos k) (by unfold chi0; norm_num)

private theorem form (k : LatticeMomentum) (u : UniformCell2) :
    spinor k u = normalizedPositiveFrequencyEmbedding chi0 (shellEnergy k)
      (p k 0) (p k 1) (p k 2) u :=
  canonical_spectral_readout_positive_phase _ _ _ _ _ (shell_pos k).ne' _

private theorem forward (k : LatticeMomentum) (u : UniformCell2) : shell4 k (spinor k u) := by
  rw [form]
  exact normalized_positive_frequency_is_energy_eigenstate _ _ _ _ _
    (pos k).ne' (shell_square k) u

/-- The bottom equations determine both remaining components.
No restriction on a four-component candidate other than its eigenvalue. -/
private theorem determined {k : LatticeMomentum} {z w : CubicalCell4}
    (a : shell4 k z) (b : shell4 k w) (h0 : z 0 = w 0) (h1 : z 1 = w 1) : z = w := by
  have nz : (shellEnergy k : ℂ) + chi0 ≠ 0 := by exact_mod_cast (pos k).ne'
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · have l := congrFun a 2
    have r := congrFun b 2
    simp only [cubicalStandardHamiltonian,cubicalStandardBeta,cubicalStandardSpatial,
      cubicalStandardAlphaX,cubicalStandardAlphaY,cubicalStandardAlphaZ,h0,h1] at l r
    apply mul_left_cancel₀ nz
    change _ * z 2 = _ * w 2
    linear_combination r - l
  · have l := congrFun a 3
    have r := congrFun b 3
    simp only [cubicalStandardHamiltonian,cubicalStandardBeta,cubicalStandardSpatial,
      cubicalStandardAlphaX,cubicalStandardAlphaY,cubicalStandardAlphaZ,h0,h1] at l r
    apply mul_left_cancel₀ nz
    change _ * z 3 = _ * w 3
    linear_combination r - l

theorem complete (k : LatticeMomentum) (z : CubicalCell4) :
    shell4 k z ↔ ∃ u, spinor k u = z := by
  refine ⟨fun e => ?_,by rintro ⟨u,rfl⟩; exact forward _ _⟩
  let s : ℂ := positiveFrequencyScale chi0 (shellEnergy k)
  have hs : s ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have := shell_pos k
    unfold positiveFrequencyScale chi0
    positivity
  let u : UniformCell2 := ![z 0 / s,z 1 / s]
  refine ⟨u,determined (forward k u) e ?_ ?_⟩
  · rw [form]
    exact mul_div_cancel₀ _ hs
  · rw [form]
    exact mul_div_cancel₀ _ hs

private theorem embedInj (b : Bool) : Function.Injective (embed b) := by
  cases b
  · exact cubical_dirac_embed_minus_injective
  · exact cubical_dirac_embed_plus_injective

private theorem combo (k : LatticeMomentum) (a b : ℂ) (u v : UniformCell2) :
    spinor k (fun j => a*u j + b*v j) = fun j => a*spinor k u j + b*spinor k v j := by
  rw [form,form,form]
  funext j
  fin_cases j <;> simp [normalizedPositiveFrequencyEmbedding,positivePauliSpatial] <;> ring

/-- Linear inclusion of the specified Dirac copy. -/
def copyMap (b : Bool) : CubicalCell4 →ₗ[ℂ] CubicalCell8 where
  toFun := embed b
  map_add' u v := by simpa using! embed_linear b 1 1 u v
  map_smul' t u := by simpa using! embed_linear b t 0 u u

/-- Positive-frequency embedding in one copy. -/
def mode (b : Bool) (k : LatticeMomentum) : UniformCell2 →ₗ[ℂ] CubicalCell8 where
  toFun := electron b k
  map_add' u v := by
    unfold electron
    simpa using! (congrArg (embed b) (combo k 1 1 u v)).trans
      (embed_linear b 1 1 _ _)
  map_smul' t u := by
    unfold electron
    simpa using! (congrArg (embed b) (combo k t 0 u u)).trans
      (embed_linear b t 0 _ _)

/-- Image of the positive-frequency embedding. -/
def sector (b : Bool) (k : LatticeMomentum) := LinearMap.range (mode b k)
/-- Image of the four-component inclusion. -/
def copySpace (b : Bool) := LinearMap.range (copyMap b)

private theorem bridge (b : Bool) (k : LatticeMomentum) (z : CubicalCell4) :
    shell8 k (embed b z) ↔ shell4 k z := by
  have e : cubicalNativeHamiltonian chi0 (p k 0) (p k 1) (p k 2) (embed b z) =
      embed b (cubicalStandardHamiltonian chi0 (p k 0) (p k 1) (p k 2) z) := by
    cases b
    · exact cubical_hamiltonian_intertwines_minus _ _ _ _ _
    · exact cubical_hamiltonian_intertwines_plus _ _ _ _ _
  have s : embed b (fun j => (shellEnergy k : ℂ) * z j) =
      fun j => (shellEnergy k : ℂ) * embed b z j := by
    simpa using! embed_linear b (shellEnergy k) 0 z z
  unfold shell8 shell4
  rw [e,← s,(embedInj b).eq_iff]

/-- The range really exhausts the positive eigenvectors in this copy. -/
theorem characterize (b : Bool) (k : LatticeMomentum) (x : CubicalCell8) :
    x ∈ sector b k ↔ x ∈ copySpace b ∧ shell8 k x := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨⟨spinor k u,rfl⟩,(bridge b k _).2 (forward _ _)⟩
  · rintro ⟨⟨z,rfl⟩,e⟩
    obtain ⟨u,rfl⟩ := (complete k z).mp ((bridge b k z).mp e)
    exact ⟨u,rfl⟩

theorem dimension (b : Bool) (k : LatticeMomentum) :
    Module.finrank ℂ (sector b k) = 2 := by
  have inj : Function.Injective (mode b k) := by
    intro u v e
    by_contra ne
    apply Whole.nonzero b k (sub_ne_zero.mpr ne)
    change mode b k (u-v) = 0
    rw [map_sub,e,sub_self]
  rw [sector,LinearMap.finrank_range_of_inj inj]
  simp [UniformCell2]

theorem opposite (b : Bool) (k : LatticeMomentum) {u : UniformCell2} (hu : u ≠ 0) :
    LinearIndependent ℂ ![electron b k u,electron b k (SpinTest.partner u)] := by
  rw [Fintype.linearIndependent_iff]
  intro c rel i
  rw [Fin.sum_univ_two] at rel
  let v := SpinTest.partner u
  change c 0 • mode b k u + c 1 • mode b k v = 0 at rel
  rw [← map_smul,← map_smul,← map_add] at rel
  have z : c 0 • u + c 1 • v = 0 := by
    by_contra nz
    exact Whole.nonzero b k nz rel
  have hz : Exchange.det u v ≠ 0 := by
    rw [(SpinTest.determinant u).2]
    exact Complex.ofReal_ne_zero.mpr (Angles.size_pos hu).ne'
  have p : c 0 * u 0 + c 1 * v 0 = 0 := congrFun z 0
  have q : c 0 * u 1 + c 1 * v 1 = 0 := congrFun z 1
  apply mul_right_cancel₀ hz
  rw [zero_mul,Exchange.det]
  fin_cases i
  · change c 0 * _ = _
    linear_combination v 1 * p - v 0 * q
  · change c 1 * _ = _
    linear_combination u 0 * q - u 1 * p

end C19Bell.SpinDimension
