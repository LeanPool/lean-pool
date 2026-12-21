/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.RowEnergy
public import LeanPool.OrdinaryChowla.Entropy.RowGeometry
public import Mathlib.Data.Fintype.Sum

/-! # Finite prime-row experiments

The sample space carries arbitrary real nonnegative probabilities. The
residue moduli can be any pairwise coprime integers at most twice the scale.
Word entries use natural number indices. A finite word can be extended by
zero outside its indexing interval. Only indices of the form `n / q i`
for `n < N` are read in the block calculations.
-/

@[expose] public section
noncomputable section

/-! ## Prime-row responses and conditional words -/

section

open Finset

namespace Chowla.Entropy.Row

section Response

variable {M M' : Type*} {N q r : ℕ} {K T : ℝ}
  {b : M → Fin q} {a : M → ℕ → ℂ} {b' : M' → Fin r} {a' : M' → ℕ → ℂ}

/-- Row contribution, including the divisibility multiplier. -/
def response (b : M → Fin q) (a : M → ℕ → ℂ) (y : M) (x : Fin N) : ℂ :=
  (spike (b y) x : ℂ) * a y (x.val / q)

lemma norm_response_le (ha : ∀ y k, ‖a y k‖ ≤ K) (y : M) (x : Fin N) :
    ‖response b a y x‖ ≤ spike (b y) x * K := by
  rw [response, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (spike_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (ha _ _) (spike_nonneg ..)

lemma response_test_le (hN : 0 < N) (hq : q ≤ 2 * N) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (ha : ∀ y k, ‖a y k‖ ≤ K) (y : M) {Z : Fin N → ℂ} (hZ : ∀ x, ‖Z x‖ ≤ T) :
    ‖pair (response b a y) Z‖ ≤ 3 * (K * T) := by
  refine (norm_pair_le _ _).trans ?_
  refine le_trans (b := avg (uniformLaw _) (fun x : Fin N => spike (b y) x * (K * T))) ?_ ?_
  · refine avg_mono uniformLaw_nonneg fun x => ?_
    rw [← mul_assoc]
    exact mul_le_mul (norm_response_le ha y x) (hZ x) (norm_nonneg _)
      (mul_nonneg (spike_nonneg ..) hK)
  · rw [avg_mul]
    exact mul_le_mul_of_nonneg_right (spike_mean_le hN hq _) (mul_nonneg hK hT)

lemma response_pair_le (ha : ∀ y k, ‖a y k‖ ≤ K) (ha' : ∀ y k, ‖a' y k‖ ≤ K)
    (y : M) (z : M') :
    ‖pair (N := N) (response b a y) (response b' a' z)‖ ≤ K ^ 2 * overlap N (b y) (b' z) := by
  refine (norm_pair_le _ _).trans ?_
  rw [overlap, ← mul_avg]
  refine avg_mono uniformLaw_nonneg fun x => ?_
  have h := norm_response_le (b := b) ha y x
  refine (mul_le_mul h (norm_response_le (b := b') ha' z x)
    (norm_nonneg _) ((norm_nonneg _).trans h)).trans_eq ?_
  ring

end Response

section Kernel

variable {M : Type*} [Fintype M] [DecidableEq M]
  {N q : ℕ} {K : ℝ} {u : M → ℝ} {b : M → Fin q} {d : Fin q → M} {a : M → ℕ → ℂ}

lemma aux_spike (hq : 0 < q) (hd : ∀ t, b (d t) = t) (u : M → ℝ) (x : Fin N) :
    avg (replaceLaw u b d (uniformLaw _)) (fun y => spike (b y) x) = 1 := by
  rw [avg_replaceLaw hd _ _ (fun t => spike t x)]
  exact uniform_spike hq x

lemma aux_response_le (hq : 0 < q) (hd : ∀ t, b (d t) = t)
    (hu : ∀ y, 0 ≤ u y) (ha : ∀ y k, ‖a y k‖ ≤ K) (x : Fin N) :
    ‖cav (replaceLaw u b d (uniformLaw _)) (fun y => response b a y x)‖ ≤ K := by
  have h := replaceLaw_nonneg (b := b) (d := d) hu uniformLaw_nonneg
  refine ((norm_cav_le_avg h _).trans (avg_mono h (fun y => norm_response_le ha y x))).trans_eq ?_
  rw [avg_mul, aux_spike hq hd, one_mul]

/-- Conditional mean on the requested residue, with the zero word on a
null residue. Here `u` is the conditional distribution of the message. -/
lemma aux_response_eq (hq : 0 < q) (u : M → ℝ)
    (ha₀ : ∀ t k, a (d t) k = 0) (x : Fin N) :
    cav (replaceLaw u b d (uniformLaw _)) (fun y => response b a y x) =
      cav u (fun y => if (b y).val = x.val % q then a y (x.val / q) else 0) /
        (atom u b ⟨x.val % q, Nat.mod_lt _ hq⟩ : ℂ) := by
  let t : Fin q := ⟨x.val % q, Nat.mod_lt _ hq⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  change _ = _ / (atom u b t : ℂ)
  rw [div_eq_mul_inv, ← cav_mul]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : (b y).val = x.val % q
  · have ht : b y = t := Fin.ext hy
    dsimp only
    rw [response, spike, ite_eq_left hy.symm, ite_eq_left hy]
    unfold replaceLaw fiberDensity
    rw [ht]
    by_cases hm : atom u b t = 0
    · by_cases hy' : y = d t
      · simp [hm, hy', ha₀]
      simp [hm, hy']
    rw [ite_eq_right hm, uniformLaw, Fintype.card_fin, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_inv]
    have hq'' : ((q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq'
    field_simp
  · simp [response, spike, hy, Ne.symm hy]

end Kernel

section Conditional

variable {Ω R M : Type*} [Fintype Ω] [DecidableEq R] {N q : ℕ}

/-- Weights for the fibre of the common label intersected with a residue event. -/
def conditionalWeights (p : Ω → ℝ) (G : Ω → R) (b : Ω → Fin q) (x : Ω) (n : Fin N) (y : Ω) :
    ℝ := if G y = G x ∧ (b y).val = n.val % q then p y else 0

/-- Conditional word on the requested residue. Division by zero gives zero. -/
def conditionalWord (p : Ω → ℝ) (G : Ω → R) (b : Ω → Fin q) (a : Ω → ℕ → ℂ)
    (x : Ω) (n : Fin N) : ℂ :=
  cav (conditionalWeights p G b x n) (fun y => a y (n.val / q)) /
    ((∑ y, conditionalWeights p G b x n y : ℝ) : ℂ)

variable [Fintype M] [DecidableEq M]

lemma cav_prob_eq_div (p : Ω → ℝ) (G : Ω → R) (Y : Ω → M) (x : Ω) (f : M → ℂ) :
    cav (prob p G Y x) f =
      cav (fun y => if G y = G x then p y else 0) (fun y => f (Y y)) / (mass p G x : ℂ) := by
  simp only [cav, prob, cond, fiber, sum_filter, div_eq_mul_inv, Complex.ofReal_mul,
    Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : G y = G x
  · simp [hy, mul_ite, apply_ite Complex.ofReal, ite_mul]
    ring
  simp [hy]

/-- The computed conditional row is the auxiliary mean on every fibre,
including null fibres and null residue events. -/
lemma aux_response_conditional {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    (G : Ω → R) (Y : Ω → M) {b : M → Fin q} {d : Fin q → M} {a : M → ℕ → ℂ}
    (hq : 0 < q) (ha₀ : ∀ t k, a (d t) k = 0) (x : Ω) (n : Fin N) :
    cav (replaceLaw (prob p G Y x) b d (uniformLaw _)) (fun y => response b a y n) =
      conditionalWord p G (b ∘ Y) (a ∘ Y) x n := by
  let w := conditionalWeights p G (b ∘ Y) x n
  let t : Fin q := ⟨n.val % q, Nat.mod_lt _ hq⟩
  have hden : prob p G (b ∘ Y) x t = (∑ y, w y) / mass p G x := by
    unfold prob cond
    congr 1
    rw [fiber, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : G y = G x <;> simp [hy, w, conditionalWeights, Fin.ext_iff, t]
  have hnum : cav (fun y => if G y = G x then p y else 0)
      (fun y => if (b (Y y)).val = n.val % q then a (Y y) (n.val / q) else 0) =
      cav w (fun y => a (Y y) (n.val / q)) := by
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : G y = G x <;> by_cases ht : (b (Y y)).val = n.val % q <;>
      simp [hy, ht, w, conditionalWeights]
  rw [aux_response_eq hq _ ha₀, atom_prob, hden, cav_prob_eq_div, hnum, Complex.ofReal_div]
  rcases (mass_nonneg (G := G) hp x).eq_or_lt with hx | hx
  · have hw : ∑ y, w y = 0 := by
      refine le_antisymm (le_trans ?_ hx.ge) (sum_nonneg fun y _ => ite_nonneg (hp y) le_rfl)
      rw [mass, fiber, sum_filter]
      refine sum_le_sum fun y _ => ?_
      by_cases hy : G y = G x <;> by_cases ht : (b (Y y)).val = n.val % q <;>
        simp [w, conditionalWeights, hy, ht, hp y]
    change _ = cav w (fun y => a (Y y) (n.val / q)) / ((∑ y, w y : ℝ) : ℂ)
    simp [hw]
  rw [div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr hx.ne')]
  rfl

end Conditional
end Chowla.Entropy.Row

end

open Finset

namespace Chowla.Entropy.Row

/-- Prime rows on a block, with weight, entropy and word bounds. -/
structure Family (Ω I : Type*) where
  /-- Length of the observed row. -/
  N : ℕ
  /-- Scale controlling the row moduli. -/
  P : ℕ
  /-- Modulus assigned to each row. -/
  q : I → ℕ
  /-- Probability law on the original samples. -/
  p : Ω → ℝ
  /-- Weight assigned to each row. -/
  w : I → ℝ
  /-- Residue of each row at a given sample. -/
  b : ∀ i, Ω → Fin (q i)
  /-- Complex word attached to each row and sample. -/
  a : I → Ω → ℕ → ℂ
  /-- Uniform bound on the norm of a word entry. -/
  K : ℝ
  /-- Entropy bound for each joint residue and word. -/
  D : ℝ
  /-- Upper bound on row weights relative to the uniform law. -/
  W : ℝ
  /-- Allowed relative excess over uniform mass for a residue tuple. -/
  χ : ℝ

namespace Family

variable {Ω I R : Type*} (F : Family Ω I)

/-- The single-row word in the actual experiment. -/
def row (i : I) (x : Ω) (n : Fin F.N) : ℂ := response (F.b i) (F.a i) x n

/-- The observed alphabet plus a zero-word message for each residue. -/
abbrev Msg (i : I) := Set.range (joint (F.b i) (F.a i)) ⊕ Fin (F.q i)

/-- Encoding of the residue and the entire word. -/
def message (i : I) (x : Ω) : F.Msg i :=
  Sum.inl (Set.rangeFactorization (joint (F.b i) (F.a i)) x)

/-- Read the residue, including for the fallback word. -/
def read (i : I) : F.Msg i → Fin (F.q i) := Sum.elim (fun z => z.val.1) id

/-- Read the word, with zeros on the extra messages. -/
def word (i : I) : F.Msg i → ℕ → ℂ := Sum.elim (fun z => z.val.2) (fun _ _ => 0)

/-- Row including the divisibility multiplier, as a function of the message. -/
def value (i : I) : F.Msg i → Fin F.N → ℂ := response (F.read i) (F.word i)

/-- Divisibility multiplier, as a function of the message. -/
def mark (i : I) : F.Msg i → Fin F.N → ℂ := response (F.read i) (fun _ _ => 1)

variable [Fintype I]

/-- Error parameter with the number of rows and the actual overlap cap. -/
def ε : ℝ := rowError (Fintype.card I) (overlapCap F.N F.P) F.D F.χ

/-- Mixture of rows. -/
def B (x : Ω) (n : Fin F.N) : ℂ := cav F.w fun i => F.row i x n

/-- Mixture of normalized divisibility indicators, viewed as a complex word. -/
def ν (x : Ω) (n : Fin F.N) : ℂ := cav F.w fun i => (spike (F.b i x) n : ℂ)

variable [Fintype Ω] [DecidableEq R]

/-- Row evaluated by conditional expectation, zero on null events. -/
def CRow (G : Ω → R) (i : I) (x : Ω) (n : Fin F.N) : ℂ :=
  conditionalWord F.p G (F.b i) (F.a i) x n

/-- Mixture of the conditional rows. -/
def C (G : Ω → R) (x : Ω) (n : Fin F.N) : ℂ := cav F.w fun i => F.CRow G i x n

variable [DecidableEq I]

/-- Off-diagonal term in the row-pair identity. -/
def off : ℂ :=
  cav F.w fun j => cav F.w fun i => cav F.p fun x =>
    if i = j then 0 else pair (F.row i x) (F.row j x)

/-- The finite-message model of this experiment. -/
def model : Model Ω I F.Msg (fun i => Fin (F.q i)) where
  p := F.p
  w := F.w
  Y := F.message
  b := F.read
  d := fun _ => Sum.inr
  L := rowOverlap F.N F.q
  m := Fintype.card I
  A := overlapCap F.N F.P
  D := F.D
  χ := F.χ
  C := F.W

open scoped Classical in
/-- Input assumptions. Only the upper half of the residue density bound is used. -/
structure Hyp : Prop where
  geo : Geometry F.N F.P F.q
  hp : ∀ x, 0 ≤ F.p x
  hp1 : ∑ x, F.p x = 1
  hw : ∀ i, 0 ≤ F.w i
  hw1 : ∑ i, F.w i = 1
  hwW : ∀ i, F.w i ≤ F.W / Fintype.card I
  hD : 1 ≤ F.D
  hχ : 0 ≤ F.χ
  hW : 0 ≤ F.W
  hK : 0 ≤ F.K
  he : F.ε ≤ 1
  ha : ∀ i x k, ‖F.a i x k‖ ≤ F.K
  hY : ∀ i, entropy F.p (joint (F.b i) (F.a i)) ≤ F.D
  hc : ∀ b, atom F.p (fun x i => F.b i x) b ≤ (1 + F.χ) / Fintype.card (∀ i, Fin (F.q i))

omit [Fintype Ω] in
lemma observed_values : F.model.observed F.value = F.B := rfl

omit [Fintype Ω] in
lemma observed_marks : F.model.observed F.mark = F.ν := by
  funext x n
  refine cav_congr fun i => ?_
  change response (F.read i) (fun _ _ => 1) (F.message i x) n = (spike (F.b i x) n : ℂ)
  rw [response, mul_one]
  rfl

lemma offDiag_eq : F.model.offDiag F.value = F.off := rfl

variable {F}

namespace Hyp

open scoped Classical in
lemma model_hyp (h : F.Hyp) : F.model.Hyp := by
  have hI : Nonempty I := by
    by_contra! h₀
    have h₁ := h.hw1
    simp [sum_of_isEmpty] at h₁
  have hm : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  refine ⟨h.hp, h.hp1, h.hw, h.hw1, h.hwW, hm, one_le_overlapCap .., h.hD, h.hχ,
    h.hW, h.he, ?_, h.hc, (fun _ _ => rfl), rowOverlap_diag F.N F.q, rowOverlap_symm F.N F.q,
    rowOverlap_nonneg F.N F.q, h.geo.bound, h.geo.mean⟩
  intro i
  refine le_trans (le_of_eq ?_) (h.hY i)
  apply entropy_congr
  intro x y
  change F.message i x = F.message i y ↔ _
  simp [message]

lemma word_bound (h : F.Hyp) (i : I) (y : F.Msg i) (k : ℕ) : ‖F.word i y k‖ ≤ F.K := by
  cases y with
  | inl z =>
    obtain ⟨x, hx⟩ := z.property
    change ‖z.val.2 k‖ ≤ _
    rw [← hx]
    exact h.ha i x k
  | inr _ => simpa [word] using h.hK

open scoped Classical in
lemma conditional_values (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) :
    F.model.meanRow G F.value i x = F.CRow G i x := by
  funext n
  exact aux_response_conditional h.hp G (F.message i) (b := F.read i) (d := Sum.inr)
    (a := F.word i) (h.geo.hq i) (fun _ _ => rfl) x n

open scoped Classical in
lemma predicted_values (h : F.Hyp) (G : Ω → R) :
    F.model.predicted G F.value = F.C G := by
  funext x n
  exact cav_congr fun i => congrFun (h.conditional_values G i x) n

lemma conditional_bound (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) (n : Fin F.N) :
    ‖F.CRow G i x n‖ ≤ F.K := by
  classical
  rw [← h.conditional_values]
  exact aux_response_le (h.geo.hq i) (b := F.read i) (d := Sum.inr)
    (fun _ => rfl) (prob_nonneg (A := F.message i) (G := G) h.hp x) (h.word_bound i) n

open scoped Classical in
lemma predicted_marks (h : F.Hyp) (G : Ω → R) :
    F.model.predicted G F.mark = fun _ _ => 1 := by
  funext x n
  refine (cav_congr (g := fun _ => 1) fun i => ?_).trans (cav_const h.hw1 _)
  change cav (replaceLaw (prob F.p G (F.message i) x) (F.read i) Sum.inr (uniformLaw _))
    (fun y => response (F.read i) (fun _ _ => 1) y n) = 1
  simp only [response, mul_one, cav_ofReal]
  rw [aux_spike (h.geo.hq i) (fun _ => rfl), Complex.ofReal_one]

lemma distinct_bound (h : F.Hyp) (i j : I) (z : F.Msg i × F.Msg j) :
    ‖Model.distinctPair F.value i j z‖ ≤ F.K ^ 2 * F.model.K i j z := by
  change ‖if i = j then (0 : ℂ) else pair (F.value i z.1) (F.value j z.2)‖ ≤
    F.K ^ 2 * rowOverlap F.N F.q i j (F.read i z.1) (F.read j z.2)
  by_cases hij : i = j
  · simp [rowOverlap, hij]
  simp only [rowOverlap, ite_eq_right hij]
  exact response_pair_le (b := F.read i) (b' := F.read j) (h.word_bound i)
    (h.word_bound j) z.1 z.2

end Hyp
end Family
end Chowla.Entropy.Row
