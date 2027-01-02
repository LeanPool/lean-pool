/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Interpolation
import Mathlib.Tactic.LinearCombination

/-! # Divided differences of homogeneous ternary forms

The two rows exist simultaneously for every center. Their coefficients
vary continuously, including at a singular center. The construction
works over both the real and the complex field. -/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Division
open MvPolynomial

/-- Polynomials in three variables over the normed field `K`. -/
abbrev Poly (K : Type) [NormedField K] := MvPolynomial (Fin 3) K

variable {K : Type} [NormedField K] {T : Type} [TopologicalSpace T]

/-- A finite sum of fixed polynomials with continuous scalar coefficients. -/
inductive Family : (T → Poly K) → Prop
  | fixed (p : Poly K) : Family (fun _ => p)
  | add {a b} (ha : Family a) (hb : Family b) : Family (fun t => a t + b t)
  | scale {a} (c : T → K) (hc : Continuous c) (ha : Family a) : Family (fun t => C (c t) * a t)

namespace Family
variable {a b : T → Poly K}

theorem right (ha : Family a) (p : Poly K) : Family (fun t => a t * p) := by
  induction ha with
  | fixed q => exact fixed _
  | add _ _ u v => simp only [add_mul]; exact u.add v
  | scale c hc _ u => simp only [mul_assoc]; exact u.scale c hc

theorem mul (ha : Family a) (hb : Family b) : Family (fun t => a t * b t) := by
  induction hb with
  | fixed q => exact ha.right q
  | add _ _ u v => simp only [mul_add]; exact u.add v
  | scale c hc _ u => simp only [mul_left_comm (a _) (C _)]; exact u.scale c hc

theorem sub (ha : Family a) (hb : Family b) : Family (fun t => a t - b t) := by
  simpa only [map_neg, map_one, neg_one_mul, sub_eq_add_neg] using
    ha.add (hb.scale (fun _ => -1) continuous_const)

theorem compose {S : Type} [TopologicalSpace S] (ha : Family a) {p : S → T}
    (hp : Continuous p) : Family (fun s => a (p s)) := by
  induction ha with
  | fixed q => exact fixed _
  | add _ _ u v => exact u.add v
  | scale c hc _ u => exact u.scale (c ∘ p) (hc.comp hp)

theorem image {E : Type} [NormedAddCommGroup E] [NormedSpace K E]
    (ha : Family a) (L : Poly K →ₗ[K] E) : Continuous (fun t => L (a t)) := by
  induction ha with
  | fixed q => exact continuous_const
  | add _ _ u v => simp only [map_add]; exact u.add v
  | scale c hc _ u => simp only [← smul_eq_C_mul, map_smul]; exact hc.smul u

end Family

/-- The homogeneous coordinates `(p₁, p₂, 1)` of an affine point over `K`. -/
def pt (p : K × K) : Fin 3 → K := ![p.1, p.2, 1]

theorem continuous_pt : Continuous (@pt K _) := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [pt] <;> fun_prop

/-- A decomposition of `f` into its value times `Z^n` and two translated coordinate terms with
continuously varying homogeneous coefficients. -/
def Express (n : ℕ) (f : Poly K) : Prop :=
  ∃ a b : K × K → Poly K, Family a ∧ Family b ∧
    (∀ p, (a p).IsHomogeneous (n - 1)) ∧ (∀ p, (b p).IsHomogeneous (n - 1)) ∧
    (n = 0 → ∀ p, a p = 0 ∧ b p = 0) ∧
    ∀ p, f = a p * (X 0 - C p.1 * X 2) + b p * (X 1 - C p.2 * X 2) +
      C (eval (pt p) f) * X 2 ^ n

variable {n : ℕ} {f g : Poly K}

theorem Express.zero (n : ℕ) : Express n (0 : Poly K) :=
  ⟨fun _ => 0, fun _ => 0, .fixed _, .fixed _, fun _ => isHomogeneous_zero _ _ _,
    fun _ => isHomogeneous_zero _ _ _, by simp, by simp⟩

theorem Express.const (c : K) : Express 0 (C c : Poly K) :=
  ⟨fun _ => 0, fun _ => 0, .fixed _, .fixed _, fun _ => isHomogeneous_zero _ _ _,
    fun _ => isHomogeneous_zero _ _ _, by simp, by simp⟩

theorem Express.add (hf : Express n f) (hg : Express n g) : Express n (f + g) := by
  obtain ⟨a, b, ha, hb, h₁, h₂, h₃, h₄⟩ := hf
  obtain ⟨c, d, hc, hd, h₅, h₆, h₇, h₈⟩ := hg
  refine ⟨fun p => a p + c p, fun p => b p + d p, ha.add hc, hb.add hd,
    fun p => (h₁ p).add (h₅ p), fun p => (h₂ p).add (h₆ p), ?_, ?_⟩
  · intro hn p
    simp [(h₃ hn p).1, (h₃ hn p).2, (h₇ hn p).1, (h₇ hn p).2]
  · intro p
    rw [map_add, map_add]
    linear_combination h₄ p + h₈ p

theorem Express.mul_X (hf : Express n f) (i : Fin 3) : Express (n + 1) (f * X i) := by
  obtain ⟨a, b, ha, hb, h₁, h₂, h₃, h₄⟩ := hf
  let r (j : Fin 3) (p : K × K) : Poly K :=
    if i = j then C (eval (pt p) f) * X 2 ^ n else 0
  have hr (j : Fin 3) : Family (r j) := by
    by_cases hij : i = j
    · simp only [r, hij, ↓reduceIte]
      exact (Family.fixed _).scale _ ((MvPolynomial.continuous_eval f).comp continuous_pt)
    · simp only [r, hij, ↓reduceIte]
      exact .fixed _
  have hr' (j : Fin 3) (p : K × K) : (r j p).IsHomogeneous n := by
    dsimp only [r]
    split
    · simpa only [zero_add, one_mul] using
        (isHomogeneous_C (Fin 3) (eval (pt p) f)).mul ((isHomogeneous_X K 2).pow n)
    · exact isHomogeneous_zero _ _ _
  have step (q : Poly K) (hq : q.IsHomogeneous (n - 1)) (h : n = 0 → q = 0) :
      (q * X i).IsHomogeneous n := by
    by_cases hn : n = 0
    · rw [h hn, zero_mul]
      exact isHomogeneous_zero _ _ _
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hq.mul (isHomogeneous_X K i)
  refine ⟨fun p => a p * X i + r 0 p, fun p => b p * X i + r 1 p,
    (ha.right _).add (hr _), (hb.right _).add (hr _),
    fun p => (step _ (h₁ p) fun hn => (h₃ hn p).1).add (hr' 0 p),
    fun p => (step _ (h₂ p) fun hn => (h₃ hn p).2).add (hr' 1 p), by simp, ?_⟩
  intro p
  rw [map_mul, eval_X, map_mul, pow_succ]
  have h := h₄ p
  unfold pt at h
  fin_cases i <;> simp [pt, r] <;> linear_combination (X _) * h

theorem express_monomial (d : Fin 3 →₀ ℕ) (c : K) :
    Express d.degree (monomial d c) := by
  induction d using Finsupp.induction with
  | zero => rw [map_zero, ← C_apply]; exact Express.const _
  | single_add i b d _ hb h =>
    clear hb
    rw [map_add, Finsupp.degree_single, monomial_single_add, mul_comm, Nat.add_comm]
    induction b with
    | zero => simpa using h
    | succ b ih =>
      rw [pow_succ, ← mul_assoc, ← Nat.add_assoc]
      exact ih.mul_X i

theorem express (hf : f.IsHomogeneous n) : Express n f := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => exact Express.zero _
  | add p q _ _ hp hq => exact hp.add hq
  | monomial d c hd =>
    have he : d.degree = n := by rw [Finsupp.degree_eq_weight_one]; exact hd
    rw [← he]
    exact express_monomial _ _

end ForgetDB.Harmonics.Signed.Division
