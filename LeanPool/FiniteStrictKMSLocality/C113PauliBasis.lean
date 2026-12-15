/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113SpinMatrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn
public import Mathlib.Order.Hom.PowersetCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The concrete Pauli and Jordan–Wigner bases of the full spin matrix algebra. -/

@[expose] public section

namespace C113

open scoped BigOperators

/-- The binary vector supported at exactly one specified spin site. -/
def spinBit {n : ℕ} (i : Fin n) : SpinConfig n :=
  fun s ↦ if s = i then 1 else 0

@[simp] theorem spinDot_spinBit {n : ℕ} (z : SpinConfig n) (i : Fin n) :
    spinDot z (spinBit i) = z i := by
  unfold spinDot
  rw [Finset.sum_eq_single i]
  · simp [spinBit]
  · intro s _ h
    simp [spinBit, h]
  · simp

private theorem spinConfig_add_self {n : ℕ} (x : SpinConfig n) : x + x = 0 := by
  funext s
  exact CharTwo.add_self_eq_zero (x s)

/-- Flipping one computational-basis spin gives a bijection of all configurations. -/
def spinFlip {n : ℕ} (i : Fin n) : SpinConfig n ≃ SpinConfig n where
  toFun v := v + spinBit i
  invFun v := v + spinBit i
  left_inv v := by
    change v + spinBit i + spinBit i = v
    rw [add_assoc, spinConfig_add_self, add_zero]
  right_inv v := by
    change v + spinBit i + spinBit i = v
    rw [add_assoc, spinConfig_add_self, add_zero]

@[simp] theorem spinFlip_apply {n : ℕ} (i : Fin n) (v : SpinConfig n) :
    spinFlip i v = v + spinBit i := rfl

/-- A finite sum changes sign under a spin flip only if it vanishes. -/
theorem spinFlip_sum_eq_zero {n : ℕ} (i : Fin n) (f : SpinConfig n → ℂ)
    (h : ∀ v, f (spinFlip i v) = -f v) :
    ∑ v, f v = 0 := by
  have hs := (spinFlip i).sum_comp f
  rw [show (fun v ↦ f (spinFlip i v)) = (fun v ↦ -f v) from funext h, Finset.sum_neg_distrib] at hs
  exact neg_eq_self.mp hs

theorem zmodTwo_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact (h rfl).elim
  · rfl

theorem spin_character_sum {n : ℕ} (z : SpinConfig n) :
    (∑ v, binarySign (spinDot z v)) = if z = 0 then (Fintype.card (SpinConfig n) : ℂ) else 0 := by
  split_ifs with hz
  · simp [hz]
  · push Not at hz
    have hsite : ∃ s, z s ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    obtain ⟨s, hs⟩ := hsite
    apply spinFlip_sum_eq_zero s
    intro v
    rw [spinFlip_apply, spinDot_add_right, spinDot_spinBit, zmodTwo_eq_one_of_ne_zero hs,
      binarySign_add, binarySign_one, mul_neg_one]

/-- The Pauli string label with separate X and Z binary exponents. -/
abbrev PauliLabel (n : ℕ) := SpinConfig n × SpinConfig n

/-- The unnormalized Pauli coordinate extracted from an arbitrary spin matrix. -/
noncomputable def pauliRawCoord {n : ℕ} (p : PauliLabel n) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ →ₗ[ℂ] ℂ where
  toFun M := ∑ v, binarySign (spinDot p.2 v) * M (p.1 + v) v
  map_add' M N := by
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [RingHom.id_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
    congr 1
    funext v
    ring

@[simp] theorem pauliRawCoord_apply {n : ℕ} (p : PauliLabel n)
    (M : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    pauliRawCoord p M = ∑ v, binarySign (spinDot p.2 v) * M (p.1 + v) v := rfl

theorem pauliRawCoord_word {n : ℕ} (p q : PauliLabel n) :
    pauliRawCoord p (pauliWordMatrix q.1 q.2) =
      if p = q then (Fintype.card (SpinConfig n) : ℂ) else 0 := by
  by_cases hx : p.1 = q.1
  · have hn : p.2 + q.2 = 0 ↔ p = q := by
      constructor
      · intro h
        apply Prod.ext hx
        funext s
        apply CharTwo.add_eq_zero.mp
        exact congrFun h s
      · intro h
        rw [h, spinConfig_add_self]
    simp only [pauliRawCoord_apply, pauliWordMatrix, hx, eq_self, ite_true,
      ← binarySign_add, ← spinDot_add_left, spin_character_sum, hn]
  · have hn : p ≠ q := fun h ↦ hx (congrArg Prod.fst h)
    simp [pauliWordMatrix, hx, hn]

private theorem spinDimension_ne_zero (n : ℕ) :
    (Fintype.card (SpinConfig n) : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

theorem pauliWords_independent (n : ℕ) :
    LinearIndependent ℂ (fun p : PauliLabel n ↦ pauliWordMatrix p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have hz := congrArg (pauliRawCoord p) hc
  simp only [map_sum, map_smul, map_zero, pauliRawCoord_word, smul_eq_mul] at hz
  have he : (∑ q : PauliLabel n, c q * (if p = q then
      (Fintype.card (SpinConfig n) : ℂ) else 0)) = c p * (Fintype.card (SpinConfig n) : ℂ) := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      simp [Ne.symm hq]
    · simp
  rw [he] at hz
  exact (mul_eq_zero.mp hz).resolve_right (spinDimension_ne_zero n)

/-- A Pauli basis for all matrices on the physical spin tensor product. -/
noncomputable def pauliBasis (n : ℕ) :
    Module.Basis (PauliLabel n) ℂ (Matrix (SpinConfig n) (SpinConfig n) ℂ) :=
  Module.Basis.mk (pauliWords_independent n)
    ((pauliWords_independent n).span_eq_top_of_card_eq_finrank'
      (by simp [Module.finrank_matrix])).ge

@[simp] theorem pauliBasis_apply (n : ℕ) (p : PauliLabel n) :
    pauliBasis n p = pauliWordMatrix p.1 p.2 := Module.Basis.mk_apply _ _ _

theorem pauliRawCoord_eq_card_mul_repr {n : ℕ} (p : PauliLabel n)
    (M : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    pauliRawCoord p M = (Fintype.card (SpinConfig n) : ℂ) * (pauliBasis n).repr M p := by
  have h : pauliRawCoord p = (Fintype.card (SpinConfig n) : ℂ) • (pauliBasis n).coord p := by
    apply (pauliBasis n).ext
    intro q
    simp only [pauliBasis_apply n q, pauliRawCoord_word, LinearMap.smul_apply, smul_eq_mul]
    rw [← pauliBasis_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp_all [eq_comm]
  rw [h]
  rfl

/-- Increasing products of the concrete Majoranas, from degree zero to the full chain. -/
noncomputable def jwMonomial (n : ℕ) (Q : Finset (Fin (2 * n))) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  ((Q.sort (· ≤ ·)).map (jwMajoranaMatrix n)).prod

/-- Physical Pauli labels of an occupied set of Majorana indices. -/
def jwWordLabel (n : ℕ) (Q : Finset (Fin (2 * n))) : PauliLabel n :=
  (∑ r ∈ Q, jwMajoranaX r, ∑ r ∈ Q, jwMajoranaZ r)

/-- Natural-number indexing of the occupied Majorana coordinates. -/
def jwNaturalIndices (n : ℕ) (Q : Finset (Fin (2 * n))) : Finset ℕ :=
  Q.map ⟨Fin.val, Fin.val_injective⟩

theorem jwWordLabel_apply (n : ℕ) (Q : Finset (Fin (2 * n))) (s : Fin n) :
    ((jwWordLabel n Q).1 s, (jwWordLabel n Q).2 s) =
      jwPauliLabel (jwNaturalIndices n Q) s.val := by
  simp only [jwWordLabel, Finset.sum_apply, jwNaturalIndices, jwPauliLabel, Finset.sum_map]
  rfl

theorem jw_wordLabel_injective (n : ℕ) : Function.Injective (jwWordLabel n) := by
  intro Q R h
  have he : jwNaturalIndices n Q = jwNaturalIndices n R := by
    apply jw_labels_injective_on_lt
    · intro r hr
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hr
      exact r.isLt
    · intro r hr
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hr
      exact r.isLt
    · intro s hs
      rw [← jwWordLabel_apply n Q ⟨s, hs⟩, ← jwWordLabel_apply n R ⟨s, hs⟩, h]
  exact Finset.map_injective _ he

/-- The occupation-set labels biject onto the full physical spin Pauli basis. -/
theorem jw_wordLabel_bijective (n : ℕ) : Function.Bijective (jwWordLabel n) := by
  refine ⟨jw_wordLabel_injective n, ?_⟩
  apply (Fintype.bijective_iff_injective_and_card _)
    |>.mpr ⟨jw_wordLabel_injective n, ?_⟩ |>.surjective
  simp [ZMod.card, pow_add, two_mul]

/-- Ordered products of distinct Majoranas are phase multiples of the
concrete Pauli word with sum of the individual site labels. -/
theorem jw_listProd_eq_phase_word (n : ℕ) (L : List (Fin (2 * n))) (hL : L.Nodup) :
    ∃ z : ℂ, z ≠ 0 ∧
      (L.map (jwMajoranaMatrix n)).prod =
        z • pauliWordMatrix (jwWordLabel n L.toFinset).1 (jwWordLabel n L.toFinset).2 := by
  induction L with
  | nil => exact ⟨1, one_ne_zero, by simp [jwWordLabel]⟩
  | cons r L ih =>
    obtain ⟨c, hc, he⟩ := ih (List.nodup_cons.mp hL).2
    have hn : r ∉ L.toFinset := by simpa using (List.nodup_cons.mp hL).1
    let z := jwMajoranaPhase r * c *
      binarySign (spinDot (jwMajoranaZ r) (jwWordLabel n L.toFinset).1)
    have hp : jwMajoranaPhase r ≠ 0 := by
      unfold jwMajoranaPhase
      split <;> simp [Complex.I_ne_zero]
    refine ⟨z, mul_ne_zero (mul_ne_zero hp hc) (binarySign_ne_zero _), ?_⟩
    simp only [List.map_cons, List.prod_cons, he, jwMajoranaMatrix, List.toFinset_cons,
      jwWordLabel, Finset.sum_insert hn, smul_mul_assoc, mul_smul_comm, pauliWordMatrix_mul,
      smul_smul, z]
    congr 1
    ring

theorem jwMonomial_eq_phase_word (n : ℕ) (Q : Finset (Fin (2 * n))) :
    ∃ z : ℂ, z ≠ 0 ∧
      jwMonomial n Q = z • pauliWordMatrix (jwWordLabel n Q).1 (jwWordLabel n Q).2 := by
  obtain ⟨z, hn, he⟩ := jw_listProd_eq_phase_word n (Q.sort (· ≤ ·)) (Q.sort_nodup _)
  exact ⟨z, hn, by simpa [jwMonomial] using he⟩

/-- The increasing tuple attached to a fixed-cardinality set gives the same
ordered Majorana product as sorting the occupied Finset. -/
theorem jw_orderedProd_eq_jwMonomial (n p : ℕ) (s : Set.powersetCard (Fin (2 * n)) p) :
    (List.ofFn (fun i : Fin p ↦
      jwMajoranaMatrix n (Set.powersetCard.ofFinEmbEquiv.symm s i))).prod =
      jwMonomial n s.val := by
  unfold jwMonomial
  congr 1
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  have hlen : (s.val.sort (· ≤ ·)).length = p :=
    (Finset.length_sort (· ≤ ·)).trans (Set.powersetCard.card_eq s)
  rw [List.ofFn_congr hlen.symm, ← List.ofFn_getElem_eq_map]
  congr 1

theorem jwMonomials_independent (n : ℕ) :
    LinearIndependent ℂ (jwMonomial n) := by
  choose z hz hprod using jwMonomial_eq_phase_word n
  have hli := (pauliWords_independent n).comp (jwWordLabel n) (jw_wordLabel_injective n)
  have hli' := hli.units_smul (fun Q ↦ Units.mk0 (z Q) (hz Q))
  convert hli' using 1
  funext Q
  exact hprod Q

/-- The ordered Jordan–Wigner monomials form a basis of the full spin matrix
algebra, with a unique empty-set identity coordinate. -/
noncomputable def jwMonomialBasis (n : ℕ) :
    Module.Basis (Finset (Fin (2 * n))) ℂ (Matrix (SpinConfig n) (SpinConfig n) ℂ) :=
  Module.Basis.mk (jwMonomials_independent n)
    ((jwMonomials_independent n).span_eq_top_of_card_eq_finrank'
      ((Fintype.card_congr (Equiv.ofBijective _ (jw_wordLabel_bijective n))).trans
        (by rw [Module.finrank_matrix, Fintype.card_prod, Module.finrank_self, mul_one]))).ge

@[simp] theorem jwMonomialBasis_apply (n : ℕ) (Q : Finset (Fin (2 * n))) :
    jwMonomialBasis n Q = jwMonomial n Q := Module.Basis.mk_apply _ _ _

theorem pauliCoord_eq_phase_jwCoord (n : ℕ) (Q : Finset (Fin (2 * n))) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ M : Matrix (SpinConfig n) (SpinConfig n) ℂ,
      (pauliBasis n).repr M (jwWordLabel n Q) = z * (jwMonomialBasis n).repr M Q := by
  obtain ⟨z, hz, hprod⟩ := jwMonomial_eq_phase_word n Q
  refine ⟨z, hz, ?_⟩
  have hc : (pauliBasis n).coord (jwWordLabel n Q) = z • (jwMonomialBasis n).coord Q := by
    apply (jwMonomialBasis n).ext
    intro R
    obtain ⟨w, _, hw⟩ := jwMonomial_eq_phase_word n R
    simp only [LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases h : R = Q
    · subst R
      rw [Finsupp.single_eq_same, mul_one, jwMonomialBasis_apply, hprod, ← pauliBasis_apply]
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
        Finsupp.single_eq_same, mul_one]
    · have hlabel : jwWordLabel n Q ≠ jwWordLabel n R :=
        fun e ↦ h (jw_wordLabel_injective n e.symm)
      rw [Finsupp.single_eq_of_ne (Ne.symm h), mul_zero, jwMonomialBasis_apply,
        hw, ← pauliBasis_apply]
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hlabel, mul_zero]
  intro M
  exact LinearMap.congr_fun hc M

theorem pauliCoord_eq_zero_iff_jwCoord_eq_zero (n : ℕ) (Q : Finset (Fin (2 * n)))
    (M : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    (pauliBasis n).repr M (jwWordLabel n Q) = 0 ↔ (jwMonomialBasis n).repr M Q = 0 := by
  obtain ⟨z, hz, h⟩ := pauliCoord_eq_phase_jwCoord n Q
  rw [h, mul_eq_zero]
  simp [hz]

end C113

end
