/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113PauliBasis
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.Fin.Rev

/-! Physical tensor support and reflection in the concrete spin matrix algebra. -/

@[expose] public section

namespace C113

open scoped BigOperators

/-- Computational-basis configurations on a set of physical sites. -/
abbrev LocalSpinConfig {n : ℕ} (S : Set (Fin n)) := S → ZMod 2

/-- Outside the physical support, the identity spin factors require agreement
of the two computational-basis configurations. -/
def spinExteriorMatch {n : ℕ} (S : Set (Fin n)) (u v : SpinConfig n) : Prop :=
  ∀ s, s ∉ S → u s = v s

private noncomputable def spinZeroExtend {n : ℕ} (S : Set (Fin n)) (v : LocalSpinConfig S) :
    SpinConfig n := fun s ↦ by
  classical
  exact if h : s ∈ S then v ⟨s, h⟩ else 0

/-- Physical tensor embedding of a local spin matrix, with identity factors
on all sites outside its support. -/
noncomputable def spinLocalLift {n : ℕ} (S : Set (Fin n)) :
    Matrix (LocalSpinConfig S) (LocalSpinConfig S) ℂ →ₗ[ℂ]
      Matrix (SpinConfig n) (SpinConfig n) ℂ := by
  classical
  exact
    { toFun := fun A u v ↦ if spinExteriorMatch S u v then A (fun s ↦ u s) (fun s ↦ v s) else 0
      map_add' := fun A B ↦ by
        ext u v
        change (if spinExteriorMatch S u v then (A + B) (fun s ↦ u s) (fun s ↦ v s) else 0) =
          (if spinExteriorMatch S u v then A (fun s ↦ u s) (fun s ↦ v s) else 0) +
          (if spinExteriorMatch S u v then B (fun s ↦ u s) (fun s ↦ v s) else 0)
        by_cases h : spinExteriorMatch S u v <;> simp [h]
      map_smul' := fun a A ↦ by
        ext u v
        change (if spinExteriorMatch S u v then (a • A) (fun s ↦ u s) (fun s ↦ v s) else 0) =
          a * (if spinExteriorMatch S u v then A (fun s ↦ u s) (fun s ↦ v s) else 0)
        by_cases h : spinExteriorMatch S u v <;> simp [h] }

@[simp] theorem spinLocalLift_apply {n : ℕ} (S : Set (Fin n))
    (A : Matrix (LocalSpinConfig S) (LocalSpinConfig S) ℂ) (u v : SpinConfig n) :
    spinLocalLift S A u v =
      (by
        classical
        exact if spinExteriorMatch S u v then A (fun s ↦ u s) (fun s ↦ v s) else 0) := rfl

/-- The physical support subspace on S. -/
noncomputable def spinLocalSubspace {n : ℕ} (S : Set (Fin n)) :
    Submodule ℂ (Matrix (SpinConfig n) (SpinConfig n) ℂ) :=
  LinearMap.range (spinLocalLift S)

/-- A Pauli label is supported where its local tensor factors can differ from the identity. -/
def spinLabelSupported {n : ℕ} (S : Set (Fin n)) (p : PauliLabel n) : Prop :=
  ∀ s, s ∉ S → p.1 s = 0 ∧ p.2 s = 0

theorem pauliWord_mem_spinLocalSubspace {n : ℕ} {S : Set (Fin n)} {p : PauliLabel n}
    (hp : spinLabelSupported S p) :
    pauliWordMatrix p.1 p.2 ∈ spinLocalSubspace S := by
  classical
  let A : Matrix (LocalSpinConfig S) (LocalSpinConfig S) ℂ :=
    fun u v ↦ pauliWordMatrix p.1 p.2 (spinZeroExtend S u) (spinZeroExtend S v)
  refine ⟨A, ?_⟩
  ext u v
  rw [spinLocalLift_apply]
  by_cases hExt : spinExteriorMatch S u v
  · have heq : (spinZeroExtend S (fun s ↦ u s) = p.1 + spinZeroExtend S (fun s ↦ v s)) ↔
        u = p.1 + v := by
      constructor
      · intro h
        funext s
        by_cases hs : s ∈ S
        · simpa [spinZeroExtend, hs] using congrFun h s
        · simpa [(hp s hs).1] using hExt s hs
      · intro h
        funext s
        by_cases hs : s ∈ S
        · simpa [spinZeroExtend, hs] using congrFun h s
        · simp [spinZeroExtend, hs, (hp s hs).1]
    have hdot : spinDot p.2 (spinZeroExtend S (fun s ↦ v s)) = spinDot p.2 v := by
      unfold spinDot
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : s ∈ S
      · simp [spinZeroExtend, hs]
      · simp [(hp s hs).2]
    simp [hExt, A, pauliWordMatrix, heq, hdot]
  · have hne : u ≠ p.1 + v := by
      intro he
      apply hExt
      intro s hs
      simpa [(hp s hs).1] using congrFun he s
    simp [hExt, pauliWordMatrix, hne]

private theorem spinLocalLift_flip {n : ℕ} {S : Set (Fin n)}
    (A : Matrix (LocalSpinConfig S) (LocalSpinConfig S) ℂ)
    {i : Fin n} (hi : i ∉ S) (x v : SpinConfig n) :
    spinLocalLift S A (x + spinFlip i v) (spinFlip i v) =
      spinLocalLift S A (x + v) v := by
  classical
  have hExt : spinExteriorMatch S (x + spinFlip i v) (spinFlip i v) ↔
      spinExteriorMatch S (x + v) v := by
    simp only [spinExteriorMatch, Pi.add_apply, add_eq_right]
  have hU : (fun s : S ↦ (x + spinFlip i v) s) = (fun s : S ↦ (x + v) s) := by
    funext s
    have hs : s.val ≠ i := fun h ↦ hi (h ▸ s.prop)
    simp [spinBit, hs]
  have hV : (fun s : S ↦ (spinFlip i v) s) = (fun s : S ↦ v s) := by
    funext s
    have hs : s.val ≠ i := fun h ↦ hi (h ▸ s.prop)
    simp [spinBit, hs]
  simp only [spinLocalLift_apply, hExt, hU, hV]

private theorem pauliRawCoord_spinLocalLift_eq_zero {n : ℕ} {S : Set (Fin n)}
    (A : Matrix (LocalSpinConfig S) (LocalSpinConfig S) ℂ)
    {p : PauliLabel n} (hp : ¬ spinLabelSupported S p) :
    pauliRawCoord p (spinLocalLift S A) = 0 := by
  classical
  unfold spinLabelSupported at hp
  push Not at hp
  obtain ⟨i, hi, hbit⟩ := hp
  rw [pauliRawCoord_apply]
  by_cases hx : p.1 i = 0
  · have hz : p.2 i ≠ 0 := hbit hx
    apply spinFlip_sum_eq_zero i
    intro v
    rw [spinLocalLift_flip A hi, spinFlip_apply, spinDot_add_right, spinDot_spinBit,
      zmodTwo_eq_one_of_ne_zero hz, binarySign_add, binarySign_one, mul_neg_one, neg_mul]
  · apply Finset.sum_eq_zero
    intro v _
    have hExt : ¬ spinExteriorMatch S (p.1 + v) v := by
      intro he
      apply hx
      exact add_eq_right.mp (he i hi)
    simp [hExt]

/-- Physical tensor locality is exactly vanishing of all Pauli coefficients
with a nonidentity factor outside the specified set of sites. -/
theorem spin_mem_local_iff_pauliCoord {n : ℕ} (S : Set (Fin n))
    (M : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    M ∈ spinLocalSubspace S ↔ ∀ p, ¬ spinLabelSupported S p → (pauliBasis n).repr M p = 0 := by
  constructor
  · rintro ⟨A, rfl⟩ p hp
    have h := pauliRawCoord_spinLocalLift_eq_zero A hp
    rw [pauliRawCoord_eq_card_mul_repr] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  · intro h
    rw [← (pauliBasis n).sum_repr M]
    apply Submodule.sum_mem
    intro p _
    by_cases hp : spinLabelSupported S p
    · exact Submodule.smul_mem _ _ (pauliBasis_apply n p ▸ pauliWord_mem_spinLocalSubspace hp)
    · simp [h p hp]

/-- The physical interval with zero-based site indices in the half-open range. -/
def spinInterval (n a b : ℕ) : Set (Fin n) :=
  {s | a ≤ s.val ∧ s.val < b}

theorem spinLabelSupported_jw_interval_iff (n : ℕ) (Q : Finset (Fin (2 * n))) (a b : ℕ) :
    spinLabelSupported (spinInterval n a b) (jwWordLabel n Q) ↔
      JWSupportedOn (jwNaturalIndices n Q) a b := by
  constructor
  · intro h s hs
    have hN : s < n := by
      have hu : JWSupportedOn (jwNaturalIndices n Q) 0 n := by
        apply (jw_supportedOn_iff _).mpr
        refine ⟨?_, fun _ hcontra ↦ False.elim (Nat.not_lt_zero _ hcontra)⟩
        intro r hr
        obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hr
        exact r.isLt
      exact (hu s hs).2
    by_contra hh
    have hz := h ⟨s, hN⟩ hh
    apply hs
    rw [← jwWordLabel_apply n Q ⟨s, hN⟩, hz.1, hz.2]
    rfl
  · intro h s hs
    have hz : jwPauliLabel (jwNaturalIndices n Q) s.val = 0 := by
      by_contra hn
      exact hs (h s.val hn)
    rw [← jwWordLabel_apply] at hz
    exact ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩

/-- Local matrices have exactly the allowed Jordan–Wigner coordinates from
Appendix A.2. The equivalence applies to arbitrary complex spin matrices. -/
theorem spin_mem_interval_iff_jwCoord {n : ℕ} (a b : ℕ)
    (M : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    M ∈ spinLocalSubspace (spinInterval n a b) ↔
      ∀ Q, ¬ JWSupportedOn (jwNaturalIndices n Q) a b → (jwMonomialBasis n).repr M Q = 0 := by
  rw [spin_mem_local_iff_pauliCoord]
  constructor
  · intro h Q hQ
    apply (pauliCoord_eq_zero_iff_jwCoord_eq_zero n Q M).mp
    exact h _ (mt (spinLabelSupported_jw_interval_iff n Q a b).mp hQ)
  · intro h p hp
    obtain ⟨Q, rfl⟩ := (jw_wordLabel_bijective n).surjective p
    apply (pauliCoord_eq_zero_iff_jwCoord_eq_zero n Q M).mpr
    exact h Q (mt (spinLabelSupported_jw_interval_iff n Q a b).mpr hp)

/-- Pauli width tail of an arbitrary complex spin matrix vanishes exactly when
each Jordan–Wigner coordinate with a larger physical hull vanishes. -/
def spinForbiddenTailZero {n : ℕ} (k : ℕ)
    (M : Matrix (SpinConfig n) (SpinConfig n) ℂ) : Prop :=
  ∀ Q, ¬ JWFitsWidth (jwNaturalIndices n Q) k → (jwMonomialBasis n).repr M Q = 0

/-- Pauli-string width is the length of its physical interval hull. -/
def spinLabelFitsWidth {n : ℕ} (k : ℕ) (p : PauliLabel n) : Prop :=
  ∃ a, spinLabelSupported (spinInterval n a (a + k)) p

theorem spinLabelFitsWidth_jw_iff (n k : ℕ) (Q : Finset (Fin (2 * n))) :
    spinLabelFitsWidth k (jwWordLabel n Q) ↔ JWFitsWidth (jwNaturalIndices n Q) k := by
  unfold spinLabelFitsWidth JWFitsWidth
  exact exists_congr (fun a ↦ spinLabelSupported_jw_interval_iff n Q a (a + k))

theorem spinForbiddenTailZero_iff_pauli {n : ℕ} (k : ℕ)
    (M : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    spinForbiddenTailZero k M ↔
      ∀ p, ¬ spinLabelFitsWidth k p → (pauliBasis n).repr M p = 0 := by
  constructor
  · intro h p hp
    obtain ⟨Q, rfl⟩ := (jw_wordLabel_bijective n).surjective p
    apply (pauliCoord_eq_zero_iff_jwCoord_eq_zero n Q M).mpr
    exact h Q (mt (spinLabelFitsWidth_jw_iff n k Q).mpr hp)
  · intro h Q hQ
    apply (pauliCoord_eq_zero_iff_jwCoord_eq_zero n Q M).mp
    exact h _ (mt (spinLabelFitsWidth_jw_iff n k Q).mp hQ)

/-- Projection onto the physical Pauli strings whose interval hull exceeds
the width bound. Rescaling each Pauli word by its Jordan–Wigner phase does
not change this projection. -/
noncomputable def spinForbiddenProjection {n : ℕ} (k : ℕ)
    (M : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ := by
  classical
  exact (pauliBasis n).repr.symm ((pauliBasis n).repr M |>.filter
    (fun p ↦ ¬ spinLabelFitsWidth k p))

theorem spinForbiddenProjection_eq_zero_iff {n : ℕ} (k : ℕ)
    (M : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    spinForbiddenProjection k M = 0 ↔ spinForbiddenTailZero k M := by
  classical
  rw [spinForbiddenTailZero_iff_pauli]
  have hrepr : (pauliBasis n).repr (spinForbiddenProjection k M) =
      ((pauliBasis n).repr M).filter (fun p ↦ ¬ spinLabelFitsWidth k p) := by
    simp only [spinForbiddenProjection, LinearEquiv.apply_symm_apply]
  constructor
  · intro h p hp
    rw [h, map_zero] at hrepr
    have hcoord := congrArg (fun r : PauliLabel n →₀ ℂ ↦ r p) hrepr.symm
    simpa only [Finsupp.filter_apply, ite_eq_left hp, Finsupp.zero_apply] using hcoord
  · intro h
    apply (pauliBasis n).repr.injective
    rw [hrepr, map_zero]
    ext p
    by_cases hp : spinLabelFitsWidth k p
    · simp [hp]
    · simp [hp, h p hp]

/-- Any width-k label on an n-site chain, k ≤ n, fits an interval fully
contained in the chain. -/
theorem spinLabelFitsWidth_iff_bounded {n k : ℕ} (hk : k ≤ n) (p : PauliLabel n) :
    spinLabelFitsWidth k p ↔ ∃ a, a + k ≤ n ∧ spinLabelSupported (spinInterval n a (a + k)) p := by
  constructor
  · rintro ⟨a, ha⟩
    by_cases hb : a + k ≤ n
    · exact ⟨a, hb, ha⟩
    · refine ⟨n - k, by omega, fun s hs ↦ ?_⟩
      apply ha s
      intro hmem
      change a ≤ s.val ∧ s.val < a + k at hmem
      apply hs
      change n - k ≤ s.val ∧ s.val < n - k + k
      have hslt := s.isLt
      omega
  · rintro ⟨a, _, ha⟩
    exact ⟨a, ha⟩

/-- The empty ordered Majorana product is the only trace coordinate. -/
theorem spin_trace_eq_zero_iff_empty_jwCoord {n : ℕ}
    (M : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    M.trace = 0 ↔ (jwMonomialBasis n).repr M ∅ = 0 := by
  have hp : jwWordLabel n ∅ = 0 := by simp [jwWordLabel]
  have hraw : pauliRawCoord (0 : PauliLabel n) M = M.trace := by
    simp [Matrix.trace]
  rw [← hraw, pauliRawCoord_eq_card_mul_repr, mul_eq_zero]
  have hc : (Fintype.card (SpinConfig n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [hc, false_or, ← hp]
  exact pauliCoord_eq_zero_iff_jwCoord_eq_zero n ∅ M

end C113

end
