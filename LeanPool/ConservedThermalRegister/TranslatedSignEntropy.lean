/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # A binary-chain certificate for the translated characters in C200, Appendix C

On the canonical binary dry word, read bits from deepest to shallowest. Each phased
translated character has a real part of the form ±a where a depends only on bits
already exposed. This finite entropy estimate does not assume independence of bits
under the digit law. All entropies below are in nats. -/

@[expose] public section

namespace C200.Entropy

/-- An elementary quadratic lower bound for the relative entropy integrand on [0,2]. -/
theorem square_le_nine_klTerm {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 2) :
    (x - 1) ^ 2 ≤ 9 * (x * Real.log x - x + 1) := by
  rcases hx.eq_or_lt with h | hx'
  · subst x; norm_num
  let y := Real.sqrt x
  have hy : 0 < y := Real.sqrt_pos.2 hx'
  have hy2 : y ^ 2 = x := Real.sq_sqrt hx
  have hyB : y ≤ 2 := by nlinarith [sq_nonneg (y - 2)]
  have hlog := Real.one_sub_inv_le_log_of_pos hy
  change 1 - y⁻¹ ≤ Real.log (Real.sqrt x) at hlog
  rw [Real.log_sqrt hx] at hlog
  have hp := mul_le_mul_of_nonneg_left hlog hx
  have hcancel : x * y⁻¹ = y := by
    rw [← hy2]; field_simp
  have hlow : (y - 1) ^ 2 ≤ x * Real.log x - x + 1 := by
    rw [mul_sub, mul_one, hcancel] at hp
    nlinarith
  have hplus : (y + 1) ^ 2 ≤ 9 := by nlinarith [mul_nonneg (sub_nonneg.mpr hyB) (show 0 ≤ y + 4 by
    linarith)]
  have hfac : (x - 1) ^ 2 = (y - 1) ^ 2 * (y + 1) ^ 2 := by rw [← hy2]; ring
  rw [hfac]
  nlinarith [mul_le_mul_of_nonneg_left hplus (sq_nonneg (y - 1))]

/-- The entropy loss, in nats, relative to the uniform bit for a split of masses p and 1-p. -/
noncomputable def bitDeficit (p : ℝ) : ℝ :=
  p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p))

/-- A binary split's squared sign bias costs entropy, including deterministic endpoints. -/
theorem bias_sq_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (2 * p - 1) ^ 2 ≤ 9 * bitDeficit p := by
  have h₁ := square_le_nine_klTerm (x := 2 * p) (by linarith) (by linarith)
  have h₂ := square_le_nine_klTerm (x := 2 * (1 - p)) (by linarith) (by linarith)
  unfold bitDeficit
  nlinarith

/-- A finite fixed-depth binary law. The amplitude at a node is known *before*
revealing the next bit; the increment is +a on the left and -a on the right. -/
inductive SplitTree : ℕ → Type
  | nil : SplitTree 0
  | step {n : ℕ} (p a : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : a ^ 2 ≤ 1)
      (left right : SplitTree n) : SplitTree (n + 1)

/-- Expected signed predictable statistic under the actual, possibly dependent, bit law. -/
noncomputable def SplitTree.score : {n : ℕ} → SplitTree n → ℝ
  | _, .nil => 0
  | _, .step p a _ _ _ l r => (2 * p - 1) * a + p * l.score + (1 - p) * r.score

/-- Sum of conditional entropy deficits, i.e. KL to the fair binary product in nats. -/
noncomputable def SplitTree.loss : {n : ℕ} → SplitTree n → ℝ
  | _, .nil => 0
  | _, .step p _ _ _ _ l r => bitDeficit p + p * l.loss + (1 - p) * r.loss

/-- Linearized entropy bound; holds for every real multiplier without moment estimates. -/
theorem SplitTree.mul_score_le {n : ℕ} (t : SplitTree n) (s : ℝ) :
    s * t.score ≤ t.loss + n * (9 * s ^ 2 / 4) := by
  induction t with
  | nil => simp [score, loss]
  | @step k p a hp hp1 ha l r hl hr =>
    simp only [score, loss, Nat.cast_add, Nat.cast_one]
    have hb := bias_sq_le hp hp1
    have h₀ := sq_nonneg (2 * (2 * p - 1) - 9 * s * a)
    have h₁ := mul_le_mul_of_nonneg_left ha (sq_nonneg s)
    have h₂ := mul_le_mul_of_nonneg_left hl hp
    have h₃ := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hp1)
    nlinarith

/-- A net expected signed signal of M on n sites costs at least M²/(9n) nats.
The equivalent multiplicative form also covers the empty word. -/
theorem SplitTree.score_sq_le {n : ℕ} (t : SplitTree n) :
    t.score ^ 2 ≤ 9 * n * t.loss := by
  cases n with
  | zero => cases t; simp [score, loss]
  | succ k =>
    let N : ℝ := (k : ℝ) + 1
    have hN : 0 < N := by dsimp [N]; positivity
    have h := t.mul_score_le (2 * t.score / (9 * N))
    rw [Nat.cast_succ] at h ⊢
    change (2 * t.score / (9 * N)) * t.score ≤ t.loss + N * (9 * (2 * t.score / (9 * N)) ^ 2 / 4)
      at h
    change t.score ^ 2 ≤ 9 * N * t.loss
    field_simp [ne_of_gt hN] at h
    nlinarith

end C200.Entropy

namespace C200.Entropy

/-- Binary words ordered from the deepest (first exposed) dry bit to the shallowest. -/
def Word : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Word n

/-- Sum over all binary words of a fixed depth, including the unique empty word. -/
def wordSum : (n : ℕ) → (Word n → ℝ) → ℝ
  | 0, f => f ()
  | n + 1, f => wordSum n (fun w => f (false, w)) + wordSum n (fun w => f (true, w))

private theorem wordSum_add (n : ℕ) (f g : Word n → ℝ) :
    wordSum n (fun w => f w + g w) = wordSum n f + wordSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [wordSum]
    rw [ih (fun w => f (false, w)) (fun w => g (false, w)),
        ih (fun w => f (true, w)) (fun w => g (true, w))]
    ring

private theorem wordSum_smul (n : ℕ) (a : ℝ) (f : Word n → ℝ) :
    wordSum n (fun w => a * f w) = a * wordSum n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [wordSum]
    rw [ih (fun w => f (false, w)), ih (fun w => f (true, w))]
    ring

/-- The probability of a particular path, with a zero branch permitted. -/
noncomputable def SplitTree.mass : {n : ℕ} → SplitTree n → Word n → ℝ
  | _, .nil, _ => 1
  | _, .step p _ _ _ _ l _, (false, w) => p * l.mass w
  | _, .step p _ _ _ _ _ r, (true, w) => (1 - p) * r.mass w

/-- The signed sum accumulated along a particular path. -/
noncomputable def SplitTree.payoff : {n : ℕ} → SplitTree n → Word n → ℝ
  | _, .nil, _ => 0
  | _, .step _ a _ _ _ l _, (false, w) => a + l.payoff w
  | _, .step _ a _ _ _ _ r, (true, w) => -a + r.payoff w

/-- Total probability is one for every tree, not an assumed normalization. -/
theorem SplitTree.mass_one {n : ℕ} (t : SplitTree n) : wordSum n t.mass = 1 := by
  induction t with
  | nil => rfl
  | step p a hp hp1 ha l r hl hr =>
    simp only [wordSum, mass, wordSum_smul, hl, hr]
    ring

private theorem logmul_ent (p x : ℝ) :
    (p * x) * Real.log (p * x) = p * (x * Real.log x) + (p * Real.log p) * x := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.log_mul hp hx]
  ring

private theorem bitDeficit_eq (p : ℝ) : bitDeficit p =
    Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p) := by
  have h₁ := logmul_ent 2 p
  have h₂ := logmul_ent 2 (1 - p)
  unfold bitDeficit
  linarith only [h₁, h₂]

/-- The recursive loss is an actual entropy gap: fair n-bit entropy minus
Shannon entropy of the entire distribution on its leaves, expressed in nats. -/
theorem SplitTree.loss_eq_shannon {n : ℕ} (t : SplitTree n) :
    t.loss = n * Real.log 2 + wordSum n (fun w => t.mass w * Real.log (t.mass w)) := by
  induction t with
  | nil => simp [loss, wordSum, mass]
  | step p a hp hp1 ha l r hl hr =>
    simp only [loss, wordSum, mass, Nat.cast_succ, logmul_ent, wordSum_add, wordSum_smul,
      mass_one, hl, hr, bitDeficit_eq]
    ring

/-- The recursive score is the ordinary expectation of the pathwise signed statistic. -/
theorem SplitTree.score_eq_expectation {n : ℕ} (t : SplitTree n) :
    t.score = wordSum n (fun w => t.mass w * t.payoff w) := by
  induction t with
  | nil => simp [score, wordSum, mass, payoff]
  | @step k p a hp hp1 ha l r hl hr =>
    simp only [score, wordSum, mass, payoff, hl, hr]
    have pl : ∀ w, p * l.mass w * (a + l.payoff w) =
        (p * a) * l.mass w + p * (l.mass w * l.payoff w) := fun w => by ring
    have pr : ∀ w, (1 - p) * r.mass w * (-a + r.payoff w) =
        ((1 - p) * (-a)) * r.mass w + (1 - p) * (r.mass w * r.payoff w) := fun w => by ring
    simp_rw [pl, pr, wordSum_add, wordSum_smul, mass_one]
    ring

/-- Finite entropy certificate in the original leaf probability distribution and expected
statistic. -/
theorem SplitTree.shannon_witness {n : ℕ} (t : SplitTree n) :
    (wordSum n (fun w => t.mass w * t.payoff w)) ^ 2 ≤
    9 * n * (n * Real.log 2 + wordSum n (fun w => t.mass w * Real.log (t.mass w))) := by
  rw [← t.score_eq_expectation, ← t.loss_eq_shannon]
  exact t.score_sq_le

end C200.Entropy

namespace C200.Entropy

/-- A predictable real sign test specified without any choice of probability distribution. -/
inductive SignTest : ℕ → Type
  | nil : SignTest 0
  | node {n : ℕ} (a : ℝ) (ha : a ^ 2 ≤ 1) (left right : SignTest n) : SignTest (n + 1)

/-- Evaluate the test on an actual canonical bit word. -/
noncomputable def SignTest.eval : {n : ℕ} → SignTest n → Word n → ℝ
  | _, .nil, _ => 0
  | _, .node a _ l _, (false, w) => a + l.eval w
  | _, .node a _ _ r, (true, w) => -a + r.eval w

private theorem wordSum_nonneg (n : ℕ) (f : Word n → ℝ) (hf : ∀ w, 0 ≤ f w) :
    0 ≤ wordSum n f := by
  induction n with
  | zero => exact hf ()
  | succ k ih => exact add_nonneg (ih _ (fun w => hf (false, w))) (ih _ (fun w => hf (true, w)))

private theorem atom_le_sum (n : ℕ) (f : Word n → ℝ) (hf : ∀ w, 0 ≤ f w) (w : Word n) :
    f w ≤ wordSum n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rcases w with ⟨b, w⟩
    cases b
    · exact le_add_of_le_of_nonneg (ih _ (fun v => hf (false, v)) w)
        (wordSum_nonneg _ _ (fun v => hf (true, v)))
    · exact le_add_of_nonneg_of_le (wordSum_nonneg _ _ (fun v => hf (false, v)))
        (ih _ (fun v => hf (true, v)) w)

/-- Point law used only to define conditionals on branches of probability zero. -/
private def defaultMass : (n : ℕ) → Word n → ℝ
  | 0, _ => 1
  | n + 1, (false, w) => defaultMass n w
  | _ + 1, (true, _) => 0

private theorem default_nonneg : ∀ (n : ℕ) (w : Word n), 0 ≤ defaultMass n w
  | 0, _ => zero_le_one
  | n + 1, (false, w) => default_nonneg n w
  | _ + 1, (true, _) => le_rfl

private theorem wordSum_zero (n : ℕ) : wordSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [wordSum, ih]

private theorem sum_default (n : ℕ) : wordSum n (defaultMass n) = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [wordSum, defaultMass, wordSum_zero, ih]

/-- Disintegrate a nonnegative finite mass, handling zero without a support assumption. -/
private theorem split_mass {n : ℕ} (f : Word n → ℝ) (hf : ∀ w, 0 ≤ f w) :
    ∃ q : Word n → ℝ, (∀ w, 0 ≤ q w) ∧ wordSum n q = 1 ∧
      ∀ w, wordSum n f * q w = f w := by
  let m := wordSum n f
  by_cases hm : m = 0
  · refine ⟨defaultMass n, default_nonneg n, sum_default n, ?_⟩
    intro w
    have h := atom_le_sum n f hf w
    change f w ≤ m at h
    change m * _ = _
    rw [hm, zero_mul]
    linarith [hf w]
  · have hp : 0 < m := lt_of_le_of_ne (wordSum_nonneg n f hf) (Ne.symm hm)
    refine ⟨fun w => m⁻¹ * f w, fun w => mul_nonneg (inv_nonneg.mpr hp.le) (hf w), ?_, ?_⟩
    · rw [wordSum_smul]
      exact inv_mul_cancel₀ hm
    · intro w
      change m * (m⁻¹ * f w) = f w
      rw [← mul_assoc, mul_inv_cancel₀ hm, one_mul]

/-- Any law on the actual binary word and any bounded predictable sign test admit
a split-tree realization with exactly the given leaf masses and payoffs. -/
theorem SignTest.realize {n : ℕ} (g : SignTest n) (P : Word n → ℝ)
    (nonneg : ∀ w, 0 ≤ P w) (one : wordSum n P = 1) :
    ∃ t : SplitTree n, (∀ w, t.mass w = P w) ∧ ∀ w, t.payoff w = g.eval w := by
  induction g with
  | nil =>
    refine ⟨.nil, ?_, ?_⟩
    · intro w; cases w; exact one.symm
    · intro w; rfl
  | @node k a ha l r hl hr =>
    let P₀ := fun w : Word k => P (false, w)
    let P₁ := fun w : Word k => P (true, w)
    let p := wordSum k P₀
    have hp : 0 ≤ p := wordSum_nonneg k P₀ (fun w => nonneg (false, w))
    have hq : 0 ≤ wordSum k P₁ := wordSum_nonneg k P₁ (fun w => nonneg (true, w))
    change p + wordSum k P₁ = 1 at one
    have h1 : p ≤ 1 := by linarith
    have hb : 1 - p = wordSum k P₁ := by linarith
    obtain ⟨q₀, h₀, e₀, m₀⟩ := split_mass P₀ (fun w => nonneg (false, w))
    obtain ⟨q₁, h₁, e₁, m₁⟩ := split_mass P₁ (fun w => nonneg (true, w))
    obtain ⟨T₀, M₀, A₀⟩ := hl q₀ h₀ e₀
    obtain ⟨T₁, M₁, A₁⟩ := hr q₁ h₁ e₁
    refine ⟨.step p a hp h1 ha T₀ T₁, ?_, ?_⟩
    · rintro ⟨b, w⟩; cases b
      · change p * T₀.mass w = P₀ w; rw [M₀]; exact m₀ w
      · change (1 - p) * T₁.mass w = P₁ w; rw [M₁, hb]; exact m₁ w
    · rintro ⟨b, w⟩; cases b
      · change a + T₀.payoff w = a + l.eval w; rw [A₀]
      · change -a + T₁.payoff w = -a + r.eval w; rw [A₁]

/-- Haar comparison without moment counting: entropy of an arbitrary correlated binary
word is reduced by the squared expectation of every predictable sign test, divided by 9n. -/
theorem SignTest.entropy_witness {n : ℕ} (g : SignTest n) (P : Word n → ℝ)
    (nonneg : ∀ w, 0 ≤ P w) (one : wordSum n P = 1) :
    (wordSum n (fun w => P w * g.eval w)) ^ 2 ≤
      9 * n * (n * Real.log 2 + wordSum n (fun w => P w * Real.log (P w))) := by
  obtain ⟨t, h, h'⟩ := g.realize P nonneg one
  simpa only [h, h'] using t.shannon_witness

end C200.Entropy
