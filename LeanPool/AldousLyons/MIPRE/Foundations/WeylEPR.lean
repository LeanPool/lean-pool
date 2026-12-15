/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.Foundations.Weyl
public import LeanPool.AldousLyons.MIPRE.Foundations.StateDistance
public import LeanPool.AldousLyons.MIPRE.Foundations.PVM

/-!
# The maximally entangled state of the Weyl system

`|EPR_q⟩^{⊗ n}` on two copies of `(C^q)^{⊗ n}`, normalized, and the one property the Pauli basis
test uses it for: **the two parties' Weyl operators act identically on it.**

That property is the reason the expansion stage of the appendix works at all. Its expanded state
adjoins `|EPR_q⟩^{⊗ M}` to each player, and the sign `(-1)^γ` that the strategy's own observables
carry is cancelled against one the *ancilla* observables carry; for that the ancilla halves must
be tied together, and `stateVec_epr_wX`/`stateVec_epr_wZ` is the tie.

## The general fact, and why the Weyl case is clean

For any operator, `(M ⊗ Id)|EPR⟩ = (Id ⊗ Mᵗ)|EPR⟩` (`stateVec_epr`) --- the maximally entangled
state transports an operator to the other factor at the cost of a transpose. Generalized Paulis
over a field of characteristic two are *real symmetric* matrices, so the transpose is the
identity map on them and the cost vanishes. Over `F_p` for odd `p` it would not: `τ^Z(b)` has
entries `ω^{tr(bj)}`, whose transpose is `τ^Z(b)` but whose conjugate is `τ^Z(-b)`, and the
bookkeeping reappears. This is the second dividend of the characteristic-two restriction, after
the operators being involutions.
-/

@[expose] public section

noncomputable section

namespace MIPRE.Weyl

open Finset Matrix MIPRE
open scoped Kronecker

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The state -/

/-- The normalizing scalar `1/√N` of the maximally entangled state, `N = q^n`. -/
def eprScale : ℝ := (Real.sqrt (Fintype.card (n → F)))⁻¹

/-- **The normalized maximally entangled state** on two copies of `(C^q)^{⊗ n}`. -/
def epr : (n → F) × (n → F) → ℂ :=
  fun p => if p.1 = p.2 then ((eprScale (F := F) (n := n) : ℝ) : ℂ) else 0

omit [Field F] [Algebra (ZMod 2) F] in
@[simp] theorem epr_same (a : n → F) :
    epr (a, a) = ((eprScale (F := F) (n := n) : ℝ) : ℂ) := ite_eq_left rfl

omit [Field F] [Algebra (ZMod 2) F] in
theorem epr_ne {a b : n → F} (h : a ≠ b) : epr (F := F) (n := n) (a, b) = 0 := ite_eq_right h

omit [Field F] [Algebra (ZMod 2) F] in
/-- **The maximally entangled state is symmetric under exchanging the two halves.** -/
@[simp] theorem swapVec_epr : swapVec (epr (F := F) (n := n)) = epr := by
  funext p
  obtain ⟨a, b⟩ := p
  change epr (F := F) (n := n) (b, a) = epr (a, b)
  by_cases h : a = b
  · rw [h]
  · rw [epr_ne (Ne.symm h), epr_ne h]

omit [DecidableEq F] [Algebra (ZMod 2) F] in
omit [DecidableEq F] in
theorem eprScale_sq : (eprScale (F := F) (n := n)) ^ 2 = (Fintype.card (n → F) : ℝ)⁻¹ := by
  classical
  have hpos : (0 : ℝ) < Fintype.card (n → F) := by
    exact_mod_cast Fintype.card_pos (α := n → F)
  rw [eprScale, inv_pow, Real.sq_sqrt hpos.le]

omit [Algebra (ZMod 2) F] in
/-- The state is a unit vector. -/
theorem epr_unit : star (epr (F := F) (n := n)) ⬝ᵥ epr = 1 := by
  classical
  have hcard : (Fintype.card (n → F) : ℂ) ≠ 0 := card_ne_zero
  rw [dotProduct]
  have hterm : ∀ p : (n → F) × (n → F),
      star (epr (F := F) (n := n)) p * epr p
        = if p.1 = p.2 then ((eprScale (F := F) (n := n) ^ 2 : ℝ) : ℂ) else 0 := by
    intro p
    rw [Pi.star_apply, epr]
    by_cases h : p.1 = p.2
    · rw [ite_eq_left h, ite_eq_left h, RCLike.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, sq]
    · rw [ite_eq_right h, ite_eq_right h, star_zero, mul_zero]
  rw [Finset.sum_congr rfl fun p (_ : p ∈ univ) => hterm p, eprScale_sq, ← Finset.sum_filter]
  have hdiag : {p ∈ (univ : Finset ((n → F) × (n → F))) | p.1 = p.2}
      = (univ : Finset (n → F)).diag := by
    ext p
    simp [Finset.mem_diag]
  rw [hdiag, Finset.sum_const, Finset.diag_card, Finset.card_univ, nsmul_eq_mul]
  push_cast
  rw [mul_inv_cancel₀ hcard]

/-! ## Transport to the other factor -/

omit [Field F] [Algebra (ZMod 2) F] in
theorem stateVec_entry (ψ : (n → F) × (n → F) → ℂ) (M : Matrix (n → F) (n → F) ℂ)
    (a b : n → F) :
    ((M ⊗ₖ (1 : Matrix (n → F) (n → F) ℂ)) *ᵥ ψ) (a, b) = ∑ k, M a k * ψ (k, b) := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply,
    Finset.sum_ite_eq, mul_comm]

omit [Field F] [Algebra (ZMod 2) F] in
/-- **The maximally entangled state transports an operator to the other factor**, at the cost of
a transpose: `(M ⊗ Id)|EPR⟩ = (Id ⊗ Mᵗ)|EPR⟩`. -/
theorem stateVec_epr (M : Matrix (n → F) (n → F) ℂ) :
    stateVec (epr (F := F) (n := n)) M = stateVecB epr Mᵀ := by
  classical
  change WithLp.toLp 2 _ = WithLp.toLp 2 _
  congr 1
  funext p
  obtain ⟨a, b⟩ := p
  rw [stateVec_entry, stateVecB_entry,
    Finset.sum_eq_single b (fun k _ hk => by rw [epr_ne hk, mul_zero])
      fun hmem => absurd (Finset.mem_univ b) hmem,
    Finset.sum_eq_single a (fun l _ hl => by rw [epr_ne (Ne.symm hl), mul_zero])
      fun hmem => absurd (Finset.mem_univ a) hmem,
    Matrix.transpose_apply, epr_same, epr_same]

/-! ## The Weyl operators are symmetric

So the transpose in `stateVec_epr` costs nothing: the two parties' operators act identically on
the state. -/

omit [Fintype F] [DecidableEq n] in
omit [DecidableEq n] in
omit [Fintype F] in
@[simp] theorem wX_transpose [Finite F] (a : n → F) : (wX a)ᵀ = wX a := by
  let : Fintype F := Fintype.ofFinite F
  classical
  ext j i
  rw [Matrix.transpose_apply, wX_apply, wX_apply]
  by_cases h : j = i + a
  · rw [ite_eq_left h, ite_eq_left (by rw [h, add_add_cancel_vec])]
  · rw [ite_eq_right h, ite_eq_right fun hh : i = j + a => h (by rw [hh, add_add_cancel_vec])]

omit [Fintype F] [DecidableEq n] in
omit [DecidableEq n] in
omit [Fintype F] in
@[simp] theorem wZ_transpose [Finite F] (b : n → F) : (wZ b)ᵀ = wZ b := by
  let : Fintype F := Fintype.ofFinite F
  classical
  ext j i
  rw [Matrix.transpose_apply, wZ_apply, wZ_apply]
  by_cases h : j = i
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- **The two parties' `X`-type operators act identically on the maximally entangled state.** -/
theorem stateVec_epr_wX (a : n → F) :
    stateVec (epr (F := F) (n := n)) (wX a) = stateVecB epr (wX a) := by
  rw [stateVec_epr, wX_transpose]

/-- **The two parties' `Z`-type operators act identically on the maximally entangled state.** -/
theorem stateVec_epr_wZ (b : n → F) :
    stateVec (epr (F := F) (n := n)) (wZ b) = stateVecB epr (wZ b) := by
  rw [stateVec_epr, wZ_transpose]

/-- The same for the spectral projectors of either family, which are built from the operators by
a real Fourier average and are therefore symmetric too. -/
theorem stateVec_epr_proj {w : (n → F) → Matrix (n → F) (n → F) ℂ}
    (hw : ∀ a, (w a)ᵀ = w a) (e : n → F) :
    stateVec (epr (F := F) (n := n)) (proj w e) = stateVecB epr (proj w e) := by
  rw [stateVec_epr]
  congr 1
  rw [proj_def, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [Matrix.transpose_smul, hw a]

/-! ## The syndrome projectors

`syn w v a` collects the spectral projectors along a level set of the pairing. Two facts the
expansion stage needs: it is a projective measurement, and it transports across the maximally
entangled state like each projector does. -/

variable {w : (n → F) → Matrix (n → F) (n → F) ℂ}

/-- **A coarse-grained eigenbasis measurement is a projective measurement**, indexed by the values
of the label. Orthogonality of the spectral projectors makes each element idempotent, and the level
sets partition the index group. -/
theorem isPVM_synOf {C : Type*} [Fintype C] [DecidableEq C] (hw : IsWeylFamily w)
    (φ : (n → F) → C) : IsPVM (synOf w φ) where
  isSelfAdjoint a := by
    rw [synOf, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun e _ => proj_conjTranspose hw e
  idem a := by
    rw [synOf, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single e (fun e' _ he' => ?_) fun hmem => absurd he hmem]
    · rw [proj_mul_proj hw, ite_eq_left rfl]
    · rw [proj_mul_proj hw, ite_eq_right fun hh => he' hh.symm]
  sum_eq_one := by
    rw [show (∑ a : C, synOf w φ a)
        = ∑ a : C, ∑ e ∈ univ.filter fun e => φ e = a, proj w e from rfl,
      Finset.sum_fiberwise (univ : Finset (n → F)) φ (proj w)]
    exact sum_proj hw

/-- **The syndrome projectors form a projective measurement**, indexed by the value of the
pairing. -/
theorem isPVM_syn (hw : IsWeylFamily w) (v : n → F) : IsPVM (syn w v) := by
  rw [syn_eq_synOf]; exact isPVM_synOf hw _

/-- **Coarse-grained eigenbasis projectors transport across the maximally entangled state**,
exactly: each spectral projector does (`stateVec_epr_proj`) and the level-set projector is a sum of
them. -/
theorem stateVec_epr_synOf {C : Type*} [DecidableEq C] (hw : ∀ a, (w a)ᵀ = w a)
    (φ : (n → F) → C) (o : C) :
    stateVec (epr (F := F) (n := n)) (synOf w φ o) = stateVecB epr (synOf w φ o) := by
  rw [synOf, stateVec_sum, stateVecB_sum]
  exact Finset.sum_congr rfl fun e _ => stateVec_epr_proj hw e

/-- **The syndrome projectors transport across the maximally entangled state**, exactly. -/
theorem stateVec_epr_syn (hw : ∀ a, (w a)ᵀ = w a) (v : n → F) (a : F) :
    stateVec (epr (F := F) (n := n)) (syn w v a) = stateVecB epr (syn w v a) := by
  rw [syn_eq_synOf]; exact stateVec_epr_synOf hw _ a

end MIPRE.Weyl

end

end
