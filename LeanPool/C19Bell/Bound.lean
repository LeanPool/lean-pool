/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bell.Locality

/-! # CHSH for separated records and one common average -/

@[expose] public section

noncomputable section

namespace C19Bell
open LeanEinstein.Stage1 C19Born

/-- CHSH sum with the last setting pair subtracted. -/
def score (E : Bool → Bool → ℝ) : ℝ :=
  E false false + E false true + E true false - E true true

theorem four_numbers {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    |a*c + a*d + b*c - b*d| ≤ 2 := by
  have aux : |c+d| + |c-d| ≤ 2 := by
    obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
    obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  rw [show a*c + a*d + b*c - b*d = a*(c+d) + b*(c-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha)
    (mul_le_of_le_one_left (abs_nonneg _) hb)).trans aux

/-- No change to either starting layer anywhere in the other lab's past.
The two past regions may overlap and the source may correlate them arbitrarily. -/
structure Trial (n : ℕ) (A B : Set Site) where
  /-- Initial field for the pair of settings. -/
  first : Bool → Bool → C19Born.Field
  /-- Second starting layer for the same pair of settings. -/
  second : Bool → Bool → C19Born.Field
  left : ∀ a b x, x ∈ A → ∀ y, Past n x y →
    cell (first a b) y = cell (first a false) y ∧
    cell (second a b) y = cell (second a false) y
  right : ∀ a b x, x ∈ B → ∀ y, Past n x y →
    cell (first a b) y = cell (first false b) y ∧
    cell (second a b) y = cell (second false b) y

/-- Outputs in [-1,1] include binary signs, fractional responses and zero for a tie. -/
abbrev Meter (n : ℕ) (zone : Set Site) :=
  Bool → Trace n zone → {r : ℝ // |r| ≤ 1}

variable {n : ℕ} {A B : Set Site}

/-- Concrete sufficient condition. The left choice can change both initial layers
inside A, and likewise for B. The source outside the labs can be arbitrary. -/
def Trial.ofRegions (p q : Bool → Bool → C19Born.Field)
    (apart : ∀ x ∈ A, ∀ y ∈ B, ∃ j, x j + (n : ℤ) < y j)
    (onlyB : ∀ a b y, y ∉ B →
      cell (p a b) y = cell (p a false) y ∧ cell (q a b) y = cell (q a false) y)
    (onlyA : ∀ a b x, x ∉ A →
      cell (p a b) x = cell (p false b) x ∧ cell (q a b) x = cell (q false b) x) :
    Trial n A B where
  first := p
  second := q
  left a b x hx y path := by
    apply onlyB
    intro hy
    obtain ⟨j, hj⟩ := apart x hx y hy
    exact (not_lt_of_ge (axis_bound path j).2) hj
  right a b y hy x path := by
    apply onlyA
    intro hx
    obtain ⟨j, hj⟩ := apart x hx y hy
    have := (axis_bound path j).1
    omega

/-- Evolve the two starting layers for the chosen settings. -/
def Trial.history (t : Trial n A B) (h : ℝ) (a b : Bool) :=
  run h (t.first a b) (t.second a b)

theorem Trial.free_history (t : Trial n A B) (h : ℝ) (a b : Bool) :
    FreelyEvolves h (t.history h a b) := free _ _ _

theorem Trial.separated (t : Trial n A B) (h : ℝ) (a b : Bool) :
    traceAt n A (t.history h a b) = traceAt n A (t.history h a false) ∧
    traceAt n B (t.history h a b) = traceAt n B (t.history h false b) := by
  constructor
  · apply trace_eq (t.free_history h a b) (t.free_history h a false)
    intro x hx y hy
    simpa only [history, run, InfiniteDynamics.evolve] using t.left a b x hx y hy
  · apply trace_eq (t.free_history h a b) (t.free_history h false b)
    intro x hx y hy
    simpa only [history, run, InfiniteDynamics.evolve] using t.right a b x hx y hy

/-- Both readings are taken from one and the same free history per setting pair. -/
def product (h : ℝ) (t : Trial n A B) (L : Meter n A) (R : Meter n B)
    (a b : Bool) : ℝ :=
  let f := t.history h a b
  (L a (traceAt n A f)).val * (R b (traceAt n B f)).val

theorem trial_bound (h : ℝ) (t : Trial n A B) (L : Meter n A) (R : Meter n B) :
    |score (product h t L R)| ≤ 2 := by
  have reduce (a b : Bool) : product h t L R a b =
      (L a (traceAt n A (t.history h a false))).val *
      (R b (traceAt n B (t.history h false b))).val := by
    unfold product
    dsimp only
    rw [(t.separated h a b).1, (t.separated h a b).2]
  simp only [score, reduce]
  exact four_numbers (L false (traceAt n A (t.history h false false))).property
    (L true (traceAt n A (t.history h true false))).property
    (R false (traceAt n B (t.history h false false))).property
    (R true (traceAt n B (t.history h false true))).property

variable {ι : Type} [Fintype ι]

/-- A finite average of joint readings. -/
def correlations (h : ℝ) (t : ι → Trial n A B) (L : Meter n A) (R : Meter n B)
    (w : ι → ℝ) (a b : Bool) := ∑ i, w i * product h (t i) L R a b

/-- One normalized set of weights for all four choices, with no postselection. -/
theorem native_bound (h : ℝ) (t : ι → Trial n A B) (L : Meter n A) (R : Meter n B)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) :
    |score (correlations h t L R w)| ≤ 2 := by
  have eq : score (correlations h t L R w) =
      ∑ i, w i * score (product h (t i) L R) := by
    simp only [score, correlations, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (trial_bound h (t i) L R) (hw i)
    _ = 2 := by rw [← Finset.sum_mul, total, one_mul]

end C19Bell

namespace C19Bell
open LeanEinstein.Stage1 C19Born C19Born.Angles
open LeanDirac (UniformCell2)

variable {n : ℕ} {A B : Set Site}

/-- The upper bound is sharp, even with identical settings-independent records.
This is a control on the bound and makes no claim about a spin detector. -/
theorem sharp (n : ℕ) (A B : Set Site) (h : ℝ) (p q : C19Born.Field) :
    ∃ (t : Trial n A B) (L : Meter n A) (R : Meter n B),
      (∀ a b, FreelyEvolves h (t.history h a b)) ∧ score (product h t L R) = 2 := by
  let t : Trial n A B := ⟨fun _ _ => p, fun _ _ => q,
    fun _ _ _ _ _ _ => ⟨rfl,rfl⟩, fun _ _ _ _ _ _ => ⟨rfl,rfl⟩⟩
  refine ⟨t, fun _ _ => ⟨1, by norm_num⟩, fun _ _ => ⟨1, by norm_num⟩, t.free_history h, ?_⟩
  norm_num [score, product]

/-- A common expectation need only be linear on bounded readings, positive
and normalized. It need not sample finitely many configurations. -/
structure Average (Ω : Type) where
  /-- Common expectation of a real reading on the preparation space. -/
  eval : (Ω → ℝ) → ℝ
  const : ∀ c, eval (fun _ => c) = c
  add : ∀ f g, (∃ M, ∀ i, |f i| ≤ M) → (∃ M, ∀ i, |g i| ≤ M) →
    eval (fun i => f i + g i) = eval f + eval g
  mono : ∀ f g, (∃ M, ∀ i, |f i| ≤ M) → (∃ M, ∀ i, |g i| ≤ M) →
    (∀ i, f i ≤ g i) → eval f ≤ eval g

variable {Ω : Type}

/-- Every finite preparation with normalized nonnegative weights is admissible. -/
def weighted [Fintype Ω] (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (one : ∑ i, w i = 1) :
    Average Ω where
  eval f := ∑ i, w i * f i
  const c := by rw [← Finset.sum_mul, one, one_mul]
  add f g _ _ := by simp only [mul_add, Finset.sum_add_distrib]
  mono f g _ _ le := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (hw i)

private theorem sum_bounded (f g : Ω → ℝ)
    (hf : ∃ M, ∀ i, |f i| ≤ M) (hg : ∃ M, ∀ i, |g i| ≤ M) :
    ∃ M, ∀ i, |f i + g i| ≤ M := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b, fun i => (abs_add_le _ _).trans (add_le_add (ha i) (hb i))⟩

/-- One expectation applies even when shared initial data have arbitrarily
many possible values. Add the fourth term back to avoid any signed weights. -/
theorem memory_bound (h : ℝ) (t : Ω → Trial n A B)
    (L : Ω → Meter n A) (R : Ω → Meter n B)
    (μ : Average Ω) :
    |score (fun a b => μ.eval (fun i => product h (t i) (L i) (R i) a b))| ≤ 2 := by
  let f := fun a b (i : Ω) => product h (t i) (L i) (R i) a b
  let s := fun i => score (product h (t i) (L i) (R i))
  have hb (a b) : ∃ M, ∀ i, |f a b i| ≤ M := by
    refine ⟨1, fun i => ?_⟩
    let u := (t i).history h a b
    change |(L i a (traceAt n A u)).val * (R i b (traceAt n B u)).val| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (L i a (traceAt n A u)).property).trans
      (R i b (traceAt n B u)).property
  have per_trial (i : Ω) : |s i| ≤ 2 := trial_bound h (t i) (L i) (R i)
  have hs : ∃ M, ∀ i, |s i| ≤ M := ⟨2, per_trial⟩
  have hc (c : ℝ) : ∃ M, ∀ _ : Ω, |c| ≤ M := ⟨|c|, fun _ => le_rfl⟩
  have bound : |μ.eval s| ≤ 2 := by
    apply abs_le.mpr
    constructor
    · rw [← μ.const (-2)]
      exact μ.mono _ _ (hc _) hs fun i => (abs_le.mp (per_trial i)).1
    · rw [← μ.const 2]
      exact μ.mono _ _ hs (hc _) fun i => (abs_le.mp (per_trial i)).2
  have e : (fun i => s i + f true true i) =
      fun i => f false false i + f false true i + f true false i := by
    funext i
    simp only [s, f, score, sub_add_cancel]
  have he := congrArg μ.eval e
  rw [μ.add _ _ hs (hb true true),
      μ.add _ _ (sum_bounded _ _ (hb false false) (hb false true)) (hb true false),
      μ.add _ _ (hb false false) (hb false true)] at he
  change |μ.eval (f false false) + μ.eval (f false true) + μ.eval (f true false) -
    μ.eval (f true true)| ≤ 2
  rw [← he, add_sub_cancel_right]
  exact bound

/-- The original bound for fixed meters. -/
theorem common_bound (h : ℝ) (t : Ω → Trial n A B) (L : Meter n A) (R : Meter n B)
    (μ : Average Ω) :
    |score (fun a b => μ.eval (fun i => product h (t i) L R a b))| ≤ 2 :=
  memory_bound h t (fun _ => L) (fun _ => R) μ

end C19Bell
