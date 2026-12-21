/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200GlobalBlocks
public import LeanPool.ConservedThermalRegister.C200WB

/-! # Native probability of an actual Reed–Solomon decoding failure -/

@[expose] public section

namespace C200.Coding
open C200.Entropy.Pulse C200.Physical U3 Finset Polynomial
open scoped ENNReal
noncomputable section

/-- Concatenate the native binary command for every chosen block codeword;
the unused suffix is filled by zeros and is never treated as a fresh report. -/
def placed {n L : ℕ} (b : ℕ) (g : Fin n → G L) : Fin (n * L + b) → Bool :=
  Fin.append ((blockEquiv Bool n L).symm (fun i => (Entropy.Pulse.addressEquiv L).symm (g i)))
    (fun _ => false)

/-- The block read at the i-th extent of the sent command is exactly its selected center. -/
theorem placed_address {n L : ℕ} (b : ℕ) (g : Fin n → G L) (i : Fin n) :
    addr (placed b g ∘ segment (n * L + b) (L * i.val) L (block_fits L b i)) = g i :=
  by
  let bits := fun i => (Entropy.Pulse.addressEquiv L).symm (g i)
  have h : (placed b g ∘ segment (n * L + b) (L * i.val) L (block_fits L b i)) = bits i :=
    by
    funext j
    have idx :
      segment (n * L + b) (L * i.val) L (block_fits L b i) j =
        (finProdFinEquiv (i, j)).castAdd b :=
      by apply Fin.ext; simp [segment, finProdFinEquiv, add_comm]
    simp only [Function.comp_apply, idx, placed, Fin.append_left]
    exact congrFun (congrFun ((blockEquiv Bool n L).apply_symm_apply bits) i) j
  rw [h]; exact (Entropy.Pulse.addressEquiv L).apply_symm_apply _

/-- Observable symbol decision from a K-tuple of exported native cyclic addresses. -/
def readSymbol {F : Type*} [Zero F] {n L b k m : ℕ} (c : Fin m → G L)
    (A : Side L k → Finset (G L)) (back : Fin m → F) (i : Fin n)
    (y : Fin (k + 1) → G (n * L + b)) : F :=
  let H := vectorWindow k ((n * L + b) ^ 2) (weightAt L L) (weightAt L (L - 1))
  ((hardIndex c A H (exportWindow (L * i.val) L (block_fits L b i) y)).map back).getD 0

/-- Fitted message polynomial using only observable reports, finite hard
decisions and the previously verified executed dense linear solver. -/
def readPolynomial {F : Type*} [Field F] [DecidableEq F] {n L b k m : ℕ} (k₀ t : ℕ)
    (nodes : Fin n → F) (c : Fin m → G L) (A : Side L k → Finset (G L)) (back : Fin m → F)
    (y : Fin (k + 1) → G (n * L + b)) : F[X] :=
  let z := Resource.wbSolve k₀ t nodes (fun i => readSymbol c A back i y)
  Resource.poly (Resource.numeratorCoeffs z) /
    (X ^ t + Resource.poly (Resource.locatorCoeffs z))

open Classical in
/-- On the original thermal specimen, the computed global polynomial is wrong
only on the single global carry escape or when more than t raw block certificates
fail. This is the actual observation-to-codeword decoder, not idealized iid
hard symbols. The premise is only a PER-WORD BLOCK raw-risk bound (as already
checked for the constructed book); it contains no outer-code success assumption. -/
theorem native_wb_error {F : Type*} [Field F] [DecidableEq F] {R k L n b m : ℕ}
    (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j) (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (nodes : Fin n → F) (inj : Function.Injective nodes) (k₀ t : ℕ) (radius : k₀ + 2 * t ≤ n)
    (c : Fin m → G L) (A : Side L k → Finset (G L)) (sym : F → Fin m) (back : Fin m → F)
    (hbck : Function.LeftInverse back sym) (msg : F[X]) (hmsg : msg.natDegree < k₀) (p : ℝ≥0∞)
    (hp : p ≤ 1) :
    let d := n * L + b
    let H := vectorWindow k (d ^ 2) (weightAt L L) (weightAt L (L - 1))
    (∀ a : F,
        (∑ y,
            if rawBad c A H (sym a) y then directLaw R (k + 1) L u T (shared blank read) y
            else 0) ≤
          p) →
      let cmd := placed b (fun i => c (sym (msg.eval (nodes i))))
      (∑' x : Fin d → Fin R → ℤ,
          if readPolynomial k₀ t nodes c A back (exportCharge blank read cmd x) ≠ msg then
            thermalGrid R d u T x
          else 0) ≤
        (∑' x : Fin d → Fin R → ℤ, if escaped x then thermalGrid R d u T x else 0) +
          2 ^ n * p ^ (t + 1) :=
  by
  intro d H risk cmd
  let W := thermalGrid R d u T
  let Y := fun x => exportCharge blank read cmd x
  let B := fun i : Fin n => fun v : Bundle L k =>
    decide (rawBad c A H (sym (msg.eval (nodes i))) v)
  let flags := fun (x : Fin d → Fin R → ℤ) (i : Fin n) =>
    B i (windowNoise (L * i.val) L (block_fits L b i) blank read x)
  have good (x : Fin d → Fin R → ℤ) (esc : ¬escaped x) (count : nflags (flags x) < t + 1) :
    readPolynomial k₀ t nodes c A back (Y x) = msg :=
    by
    let S := univ.filter (fun i => flags x i = true)
    have card : S.card ≤ t := Nat.le_of_lt_succ count
    apply Resource.wb_recovers nodes _ inj msg hmsg S card _ radius
    intro i hi
    have noflag :
      ¬rawBad c A H (sym (msg.eval (nodes i)))
          (windowNoise (L * i.val) L (block_fits L b i) blank read x) :=
      by simpa [S, flags, B] using hi
    have hh :=
      observed_good (L * i.val) L (block_fits L b i) blank read cmd x esc c A
        (sym (msg.eval (nodes i))) (placed_address b _ i) noflag
    change (((hardIndex c A H _).map back).getD 0) = _
    rw [hh]; simpa using hbck (msg.eval (nodes i))
  have badbound :=
    native_threshold n L b u T hT blank read B p hp
      (fun i => by simpa [B] using risk (msg.eval (nodes i))) (t + 1)
  have point (x : Fin d → Fin R → ℤ) :
    (if readPolynomial k₀ t nodes c A back (Y x) ≠ msg then W x else 0) ≤
      (if escaped x then W x else 0) + (if t + 1 ≤ nflags (flags x) then W x else 0) :=
    by
    by_cases e : escaped x
    · simp only [e, ↓reduceIte]; split <;> simp
    · by_cases f : t + 1 ≤ nflags (flags x)
      · simp only [e, f, ↓reduceIte, zero_add]; split <;> simp
      · simp [e, f, good x e (lt_of_not_ge f)]
  calc
    _ ≤
        ∑' x,
          ((if escaped x then W x else 0) + (if t + 1 ≤ nflags (flags x) then W x else 0)) :=
      tsum_le_tsum point
    _ ≤ _ := by rw [tsum_add]; exact add_le_add le_rfl badbound

end
end C200.Coding
