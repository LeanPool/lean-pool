/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113JWGauge
public import LeanPool.FiniteStrictKMSLocality.C113SpinMatrix

/-! The physical open Ising Hamiltonian and its Majorana realization. -/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Operator
open NormedSpace

noncomputable section

namespace C113
namespace JW

/-- A complex operator on the physical spin configurations. -/
abbrev SpinMatrix (n : ℕ) := Matrix (SpinConfig n) (SpinConfig n) ℂ

/-- The spin configuration supported at a single specified site. -/
def siteBit {n : ℕ} (s : Fin n) : SpinConfig n :=
  fun t => if t = s then 1 else 0

/-- The physical Pauli X operator at one site. -/
def siteX {n : ℕ} (s : Fin n) : SpinMatrix n :=
  pauliWordMatrix (siteBit s) 0

/-- The physical Pauli Z operator at one site. -/
def siteZ {n : ℕ} (s : Fin n) : SpinMatrix n :=
  pauliWordMatrix 0 (siteBit s)

/-- The zero-based even Majorana index at a physical site. -/
def evenMode {n : ℕ} (s : Fin n) : Fin (2 * n) :=
  ⟨2 * s.val, by omega⟩

/-- The zero-based odd Majorana index at a physical site. -/
def oddMode {n : ℕ} (s : Fin n) : Fin (2 * n) :=
  ⟨2 * s.val + 1, by omega⟩

private theorem evenModeSite {n : ℕ} (s : Fin n) : jwMajoranaSite (evenMode s) = s := by
  apply Fin.ext
  change (2 * s.val) / 2 = s.val
  omega

private theorem oddModeSite {n : ℕ} (s : Fin n) : jwMajoranaSite (oddMode s) = s := by
  apply Fin.ext
  change (2 * s.val + 1) / 2 = s.val
  omega

private theorem evenModeX {n : ℕ} (s : Fin n) : jwMajoranaX (evenMode s) = siteBit s := by
  funext t
  rw [jwMajoranaX_apply, evenModeSite]
  rfl

private theorem oddModeX {n : ℕ} (s : Fin n) : jwMajoranaX (oddMode s) = siteBit s := by
  funext t
  rw [jwMajoranaX_apply, oddModeSite]
  rfl

private theorem evenModePhase {n : ℕ} (s : Fin n) : jwMajoranaPhase (evenMode s) = 1 := by
  unfold jwMajoranaPhase
  change (if (2 * s.val) % 2 = 1 then Complex.I else 1) = 1
  rw [ite_eq_right (by omega)]

private theorem oddModePhase {n : ℕ} (s : Fin n) : jwMajoranaPhase (oddMode s) = Complex.I := by
  unfold jwMajoranaPhase
  change (if (2 * s.val + 1) % 2 = 1 then Complex.I else 1) = Complex.I
  rw [ite_eq_left (by omega)]

private theorem spinAddSelf {n : ℕ} (x : SpinConfig n) : x + x = 0 :=
  funext fun i => CharTwo.add_self_eq_zero (x i)

/-- The adjacent Majorana pair at one site equals the field term in (11). -/
theorem field_pair {n : ℕ} (s : Fin n) :
    Complex.I • (jwMajoranaMatrix n (evenMode s) * jwMajoranaMatrix n (oddMode s)) =
      -siteZ s := by
  have hZ : jwMajoranaZ (evenMode s) + jwMajoranaZ (oddMode s) = siteBit s := by
    funext t
    simp only [Pi.add_apply, jwMajoranaZ_apply, siteBit, evenMode, oddMode]
    by_cases e : t = s
    · subst t
      have hn : ¬ 2 * s.val + 1 ≤ 2 * s.val := by omega
      simp [hn]
    · have hn : t.val ≠ s.val := by exact fun h => e (Fin.ext h)
      have hh : (2 * t.val + 1 ≤ 2 * s.val) ↔ (2 * t.val + 1 ≤ 2 * s.val + 1) := by omega
      simp only [hh, e, ite_false]
      split <;> simp [CharTwo.add_self_eq_zero]
  have hs : jwMajoranaZ (evenMode s) s = 0 := by
    rw [jwMajoranaZ_apply]
    exact ite_eq_right (by change ¬ 2 * s.val + 1 ≤ 2 * s.val; omega)
  unfold jwMajoranaMatrix siteZ
  rw [evenModePhase, oddModePhase, one_smul, mul_smul_comm, pauliWordMatrix_mul,
    spinDot_jwMajorana, oddModeSite, hs, binarySign_zero, one_smul, evenModeX, oddModeX,
    spinAddSelf, hZ, smul_smul, Complex.I_mul_I, neg_one_smul]

/-- The adjacent Majorana pair across sites equals the bond term in (11). -/
theorem bond_pair {n : ℕ} (s : Fin n) :
    Complex.I • (jwMajoranaMatrix (n + 1) (oddMode s.castSucc) *
      jwMajoranaMatrix (n + 1) (evenMode s.succ)) =
      -(siteX s.castSucc * siteX s.succ) := by
  have hZ : jwMajoranaZ (oddMode s.castSucc) = jwMajoranaZ (evenMode s.succ) := by
    funext t
    simp only [jwMajoranaZ_apply, oddMode, evenMode, Fin.val_castSucc, Fin.val_succ]
    have h : (2 * t.val + 1 ≤ 2 * s.val + 1) ↔
        (2 * t.val + 1 ≤ 2 * (s.val + 1)) := by omega
    simp only [h]
  have hs : jwMajoranaZ (oddMode s.castSucc) s.succ = 0 := by
    rw [jwMajoranaZ_apply]
    exact ite_eq_right (by change ¬ 2 * (s.val + 1) + 1 ≤ 2 * s.val + 1; omega)
  unfold jwMajoranaMatrix siteX
  rw [oddModePhase, evenModePhase, one_smul, smul_mul_assoc, pauliWordMatrix_mul,
    spinDot_jwMajorana, evenModeSite, hs, binarySign_zero, one_smul, oddModeX, evenModeX,
    hZ, spinAddSelf, smul_smul, Complex.I_mul_I, neg_one_smul, pauliWordMatrix_mul,
    spinDot_zero_left, binarySign_zero, one_smul, add_zero]

/-- Physical open transverse-field Ising Hamiltonian from equation (11). -/
def physicalHamiltonian {n : ℕ} (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) : SpinMatrix (n + 1) :=
  -(∑ s, (h s : ℂ) • siteZ s) - ∑ s, (J s : ℂ) • (siteX s.castSucc * siteX s.succ)

private theorem shiftHermitian {n : ℕ} (x : SpinConfig n) : (pauliWordMatrix x 0).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro u v
  have symm (a b : SpinConfig n) (h : a = x + b) : b = x + a := by
    rw [h, ← add_assoc, spinAddSelf, zero_add]
  by_cases h : u = x + v
  · unfold pauliWordMatrix
    rw [ite_eq_left (symm u v h), ite_eq_left h, spinDot_zero_left, spinDot_zero_left,
      binarySign_zero, star_one]
  · have hv : v ≠ x + u := fun h' => h (symm v u h')
    unfold pauliWordMatrix
    rw [ite_eq_right hv, ite_eq_right h, star_zero]

theorem siteX_hermitian {n : ℕ} (s : Fin n) : (siteX s).IsHermitian :=
  shiftHermitian _

theorem siteZ_hermitian {n : ℕ} (s : Fin n) : (siteZ s).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro u v
  by_cases h : u = v
  · subst v
    simp only [siteZ, pauliWordMatrix, zero_add, eq_self, ite_true, binarySign]
    split <;> simp
  · simp [siteZ, pauliWordMatrix, h, Ne.symm h]

theorem siteX_mul_siteX_hermitian {n : ℕ} (s t : Fin n) : (siteX s * siteX t).IsHermitian := by
  unfold siteX
  rw [pauliWordMatrix_mul, spinDot_zero_left, binarySign_zero, one_smul, add_zero]
  exact shiftHermitian _

private theorem hermitianWeightedSum {ι : Type*} {n : ℕ} [Fintype ι]
    (a : ι → ℝ) (F : ι → SpinMatrix n) (h : ∀ i, (F i).IsHermitian) :
    (∑ i, (a i : ℂ) • F i).IsHermitian := by
  change star (∑ i, (a i : ℂ) • F i) = _
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [star_smul, show star (a i : ℂ) = (a i : ℂ) from Complex.conj_ofReal _, (h i).star_eq]

theorem physicalHamiltonian_hermitian {n : ℕ} (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) :
    (physicalHamiltonian h J).IsHermitian :=
  (hermitianWeightedSum h siteZ siteZ_hermitian).neg.sub
    (hermitianWeightedSum J (fun s => siteX s.castSucc * siteX s.succ)
      (fun s => siteX_mul_siteX_hermitian s.castSucc s.succ))

/-- The Majorana edge corresponding to a site field. -/
def evenEdge {n : ℕ} (s : Fin (n + 1)) : Fin (2 * n + 1) :=
  ⟨2 * s.val, by omega⟩

/-- The Majorana edge corresponding to a bond. -/
def oddEdge {n : ℕ} (s : Fin n) : Fin (2 * n + 1) :=
  ⟨2 * s.val + 1, by omega⟩

/-- The alternating bijection from field and bond positions to Majorana edges. -/
def edgeEquiv (n : ℕ) : Fin (n + 1) ⊕ Fin n ≃ Fin (2 * n + 1) :=
  Equiv.ofBijective (Sum.elim evenEdge oddEdge) <| by
    constructor
    · intro x y h
      rcases x with a | a <;> rcases y with b | b
      · have h' : 2 * a.val = 2 * b.val := congrArg Fin.val h
        exact congrArg Sum.inl (Fin.ext (by omega))
      · have h' : 2 * a.val = 2 * b.val + 1 := congrArg Fin.val h
        omega
      · have h' : 2 * a.val + 1 = 2 * b.val := congrArg Fin.val h
        omega
      · have h' : 2 * a.val + 1 = 2 * b.val + 1 := congrArg Fin.val h
        exact congrArg Sum.inr (Fin.ext (by omega))
    · intro r
      by_cases h : r.val % 2 = 0
      · let s : Fin (n + 1) := ⟨r.val / 2, by omega⟩
        exact ⟨Sum.inl s, Fin.ext (by change 2 * (r.val / 2) = r.val; omega)⟩
      · let s : Fin n := ⟨r.val / 2, by omega⟩
        exact ⟨Sum.inr s, Fin.ext (by change 2 * (r.val / 2) + 1 = r.val; omega)⟩

/-- Alternating fields and bonds in the zero-based Majorana edge ordering. -/
def physicalGamma {n : ℕ} (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (r : Fin (2 * n + 1)) : ℝ :=
  Sum.elim h J ((edgeEquiv n).symm r)

theorem physicalGamma_pos {n : ℕ} {h : Fin (n + 1) → ℝ} {J : Fin n → ℝ}
    (hh : ∀ s, 0 < h s) (hJ : ∀ s, 0 < J s) : ∀ r, 0 < physicalGamma h J r := by
  intro r
  unfold physicalGamma
  rcases (edgeEquiv n).symm r with s | s
  · exact hh s
  · exact hJ s

/-- Zero-based reindexing of the physical CAR chain for the one-more-vertex edge model. -/
def physicalMajorana (n : ℕ) (r : Fin (2 * n + 1 + 1)) : SpinMatrix (n + 1) :=
  jwMajoranaMatrix (n + 1) (Fin.cast (by omega) r)

theorem physicalMajorana_car (n : ℕ) : MajoranaCAR (physicalMajorana n) where
  square _ := jwMajoranaMatrix_sq _
  anti _ _ h := jwMajoranaMatrix_anticommute fun e => h (Fin.ext (congrArg Fin.val e))

private theorem physicalGamma_even {n : ℕ} (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ)
    (s : Fin (n + 1)) : physicalGamma h J (evenEdge s) = h s := by
  change Sum.elim h J ((edgeEquiv n).symm ((edgeEquiv n) (Sum.inl s))) = h s
  rw [Equiv.symm_apply_apply]
  rfl

private theorem physicalGamma_odd {n : ℕ} (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ)
    (s : Fin n) : physicalGamma h J (oddEdge s) = J s := by
  change Sum.elim h J ((edgeEquiv n).symm ((edgeEquiv n) (Sum.inr s))) = J s
  rw [Equiv.symm_apply_apply]
  rfl

/-- The actual Pauli Hamiltonian (11) equals its entire Majorana expression (A.1). -/
theorem physicalHamiltonian_eq_quadratic {n : ℕ} (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) :
    physicalHamiltonian h J = quadraticHamiltonian (physicalMajorana n) (physicalGamma h J) := by
  let term (r : Fin (2 * n + 1)) :=
    (Complex.I * (physicalGamma h J r : ℂ)) •
      (physicalMajorana n r.castSucc * physicalMajorana n r.succ)
  change _ = ∑ r, term r
  have ht : (∑ r, term r) = ∑ s, term (edgeEquiv n s) :=
    (Fintype.sum_equiv (edgeEquiv n) (fun s => term (edgeEquiv n s)) term fun _ => rfl).symm
  rw [ht, Fintype.sum_sum_type]
  have hField (s : Fin (n + 1)) :
      term (edgeEquiv n (Sum.inl s)) = -((h s : ℂ) • siteZ s) := by
    change (Complex.I * (physicalGamma h J (evenEdge s) : ℂ)) •
      (jwMajoranaMatrix (n + 1) (evenMode s) * jwMajoranaMatrix (n + 1) (oddMode s)) = _
    rw [physicalGamma_even, mul_comm Complex.I, ← smul_smul, field_pair, smul_neg]
  have hBond (s : Fin n) :
      term (edgeEquiv n (Sum.inr s)) = -((J s : ℂ) • (siteX s.castSucc * siteX s.succ)) := by
    change (Complex.I * (physicalGamma h J (oddEdge s) : ℂ)) •
      (jwMajoranaMatrix (n + 1) (oddMode s.castSucc) *
        jwMajoranaMatrix (n + 1) (evenMode s.succ)) = _
    rw [physicalGamma_odd, mul_comm Complex.I, ← smul_smul, bond_pair, smul_neg]
  simp_rw [hField, hBond, Finset.sum_neg_distrib]
  exact sub_eq_add_neg _ _

/-- Thermal conjugation of physical Ising Majoranas by the actual Hamiltonian. -/
theorem physical_gibbs_conjugation {n : ℕ} (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ) (β : ℝ)
    (j : Fin (2 * n + 1 + 1)) :
    let K := (-(β : ℂ) / 2) • physicalHamiltonian h J
    exp K * physicalMajorana n j * exp (-K) =
      ∑ i, exp (skewJacobi (physicalGamma h J) β) i j • physicalMajorana n i := by
  rw [physicalHamiltonian_eq_quadratic]
  exact (physicalMajorana_car n).gibbs_conjugation _ _ _

/-- Source-normalized conjugation, using a real Gibbs scalar and the actual matrix inverse. -/
theorem physical_gibbs_conjugation_inv {n : ℕ} (h : Fin (n + 1) → ℝ) (J : Fin n → ℝ)
    (β : ℝ) (j : Fin (2 * n + 1 + 1)) :
    let M := exp ((-β / 2 : ℝ) • physicalHamiltonian h J)
    M * physicalMajorana n j * M⁻¹ =
      ∑ i, exp (skewJacobi (physicalGamma h J) β) i j • physicalMajorana n i := by
  dsimp only
  rw [← Matrix.exp_neg]
  have hcast : ((-β / 2 : ℝ) • physicalHamiltonian h J) =
      (-(β : ℂ) / 2) • physicalHamiltonian h J := by
    ext u v
    rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    norm_num
  rw [hcast]
  exact physical_gibbs_conjugation h J β j

end JW
end C113
