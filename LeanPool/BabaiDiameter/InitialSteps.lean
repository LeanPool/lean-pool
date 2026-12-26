/-
Copyright (c) 2026 Matija Bucić. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matija Bucić
-/
module

public import LeanPool.BabaiDiameter.Support
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Turning a pointwise lower bound into an accurate symmetric law

Every row contains half the uniform law. Removing that common part
leaves a nonnegative measure of mass one half. A test bounded by one
therefore gives a residual test bounded by one half after one step.
-/

@[expose] public section

namespace BabaiDiameter

namespace Sixteen
open WordBall LowDegree Law Law.Prob Finset

/--
The existence condition `∃ p : Prob V, p.Supported S W ∧ ∀ x y : Tuple V k, 1 / (2 *
(Fintype.card (Tuple V k) : ℝ)) ≤ p.imageMass x y`.
-/
def Mix {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Equiv.Perm V)) (W k : ℕ) : Prop :=
  ∃ p : Prob V, p.Supported S W ∧ ∀ x y : Tuple V k,
    1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ p.imageMass x y

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {W k : ℕ}

theorem half_test (p : Prob V) (hn : k ≤ Fintype.card V)
    (hp : ∀ x y : Tuple V k,
      1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ p.imageMass x y)
    (x : Tuple V k) (f : Tuple V k → ℝ) (hf : ∀ y, |f y| ≤ 1) :
    |p.E (fun g => f (onTuple k g x)) - (unif V).E (fun g => f (onTuple k g x)) / 2| ≤
      1 / 2 := by
  let M : ℝ := Fintype.card (Tuple V k)
  let c := 1 / (2 * M)
  have hM : 0 < M := by
    unfold M
    rw [label_card]
    exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)
  have hc : (∑ _y : Tuple V k, c) = 1 / 2 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    change M * (1 / (2 * M)) = 1 / 2
    field_simp
  have htot : ∑ y, p.imageMass x y = 1 := by
    have h := p.E_image x (fun _ => 1)
    simp only [E_const, mul_one] at h
    exact h.symm
  have hu : (unif V).E (fun g => f (onTuple k g x)) / 2 = ∑ y, c * f y := by
    rw [E_unif, sum_div]
    refine sum_congr rfl fun y _ => ?_
    change M⁻¹ * f y / 2 = (1 / (2 * M)) * f y
    ring
  rw [E_image, hu, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y, (p.imageMass x y - c) := by
      refine sum_le_sum fun y _ => ?_
      have hnn : 0 ≤ p.imageMass x y - c := sub_nonneg.mpr (hp x y)
      rw [← sub_mul, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (hf y)
    _ = _ := by rw [sum_sub_distrib, htot, hc]; norm_num

theorem two_steps (p : Prob V) (hn : k ≤ Fintype.card V)
    (hp : ∀ x y : Tuple V k, 1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ p.imageMass x y) :
    (p.thenP p).Err k (1 / 2) := by
  have he : p.Err k 1 := by
    intro x f hf
    have hr := abs_le.mp (half_test p hn hp x f hf)
    have hu := abs_le.mp ((unif V).abs_E_le (fun g => f (onTuple k g x)) (fun _ => hf _))
    exact abs_le.mpr ⟨by linarith only [hr.1, hu.2], by linarith only [hr.2, hu.1]⟩
  intro x f hf
  let c := (∑ y, (Fintype.card (Tuple V k) : ℝ)⁻¹ * f y) / 2
  let F (y : Tuple V k) := p.E (fun g => f (onTuple k g y))
  have hF (y) : |F y - c| ≤ 1 / 2 := by
    have h := half_test p hn hp y f hf
    rw [E_unif] at h
    exact h
  have hh := he.scaled (by norm_num : (0 : ℝ) ≤ 1 / 2) x (fun y => F y - c) hF
  rw [E_sub, E_sub, E_const, E_const, sub_sub_sub_cancel_right, one_mul] at hh
  rw [← unif_thenP p, E_thenP, E_thenP]
  simp only [onTuple_mul]
  exact hh

/-- The argument gives the stated radius without using the large-n
assumption of the surrounding induction. -/
theorem bootstrap_mix (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V)) (hk : 6 ≤ k)
    (hn : k ≤ Fintype.card V) (h : Mix S W k) : Ready S (100 * k * W) k := by
  have _ := hL
  obtain ⟨p, hp, hentry⟩ := h
  obtain ⟨σ, herr, hσ, hinv⟩ := Law.Prob.amplify hs (two_steps p hn hentry)
    (by norm_num) (hp.thenP hp) (25 * k) (by omega)
  rw [show 2 * (25 * k) * (W + W) = 100 * k * W by ring] at hσ
  refine ⟨σ, hσ, hinv, (accurate_iff σ k).mpr ?_⟩
  intro x f hf
  calc
    _ ≤ (1 / 2 : ℝ) ^ (25 * k) := herr x f hf
    _ ≤ Real.exp (-1 / 2) ^ (25 * k) :=
      pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) (Real.add_one_le_exp (-1 / 2))) _
    _ ≤ Real.exp (-10 * k) := by
      rw [← Real.exp_natCast_mul, Real.exp_le_exp, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [Nat.cast_nonneg (α := ℝ) k]
    _ ≤ 2 * Real.exp (-10 * k) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)

end Sixteen

end BabaiDiameter

namespace BabaiDiameter

-- SmallFinish.lean
section

/-! The small-support input from Proposition 3. -/
namespace Sixteen
open WordBall Finset
universe u

/-- The uniform condition on small support bound used in the sixteen argument. -/
def SmallSupportBound (n₀ M : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V)),
    (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ Fintype.card V → n₀ ≤ Fintype.card V →
    ∀ W : ℕ, 1 ≤ W → ∀ a ∈ ball S W, a ≠ 1 →
      100 * (univ.filter (fun v => a v ≠ v)).card ≤ 51 * Fintype.card V →
      ∀ g ∈ alternatingGroup V, g ∈ ball S (W * (Fintype.card V) ^ M)

variable {n₀ M : ℕ} {H : ℝ}

end Sixteen

end

-- InitialLaw.lean
section

/-!
# From six points to the first accurate law

We use the one-point increase of Proposition 5 as an explicit input.
At every step the original exponent lower bound still applies. Finding a
small-support word early is an alternative to completing the iteration.
-/
namespace Sixteen
open WordBall Law LowDegree
universe u

/-- Proposition 5 in logarithmic notation. NoSmall S (2*W) tests B_(4W). -/
def OneMorePoint (n₀ M : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V)),
    (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ Fintype.card V → n₀ ≤ Fintype.card V →
    ∀ W k : ℕ, 1 ≤ W → 6 ≤ k → (k : ℝ) ≤ Real.log (Fintype.card V) ^ 3 →
      (k : ℝ) + M * Real.log (Fintype.card V) ≤ exponent S W →
      Mix S W k → NoSmall S (2 * W) →
      Mix S ⌊(W : ℝ) * Real.log (Fintype.card V) ^ 300⌋₊ (k + 1)

variable {n₀ M : ℕ} {H : ℝ}
    {V : Type u} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {R : ℕ}

end Sixteen

end

end BabaiDiameter

namespace BabaiDiameter

/-!
# A short random word mixing six labels

Choose one short word for each pair of tuples and sample uniformly among
the distinct permutations so obtained. If there are N tuples, every
transition has probability at least 1/N². For the first N steps a common
lower bound on the entries increases by at least 1/(2N²) at each step.
-/

namespace Sixteen
open WordBall LowDegree Law Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {k : ℕ}

/-- The sets reachable from a fixed tuple stabilize within N steps. -/
theorem short_path (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V k) (g : Equiv.Perm V)
    (hg : g ∈ Subgroup.closure (S : Set (Equiv.Perm V))) :
    ∃ b ∈ ball S (Fintype.card (Tuple V k)), onTuple k b x = onTuple k g x := by
  let N := Fintype.card (Tuple V k)
  let C (r : ℕ) := (ball S r).image fun b => onTuple k b x
  have hx (r : ℕ) : x ∈ C r := mem_image.mpr ⟨1, one_mem S r, onTuple_one k x⟩
  have hfix : ∃ r < N, C (r + 1) ⊆ C r := by
    by_contra! h
    have hcard (r : ℕ) (hr : r ≤ N) : r < (C r).card := by
      induction r with
      | zero => exact card_pos.mpr ⟨x, hx 0⟩
      | succ r ih =>
        have hlt : (C r).card < (C (r + 1)).card :=
          card_lt_card ⟨image_mono _ (ball_mono (Nat.le_succ _)), h r hr⟩
        exact lt_of_le_of_lt (ih (Nat.le_of_succ_le hr)) hlt
    exact (hcard N le_rfl).not_ge (card_le_univ _)
  obtain ⟨r, hr, hstable⟩ := hfix
  have hstep (a : Equiv.Perm V) (ha : a ∈ S) (z : Tuple V k) (hz : z ∈ C r) :
      onTuple k a z ∈ C r := by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
    have ha' : a ∈ ball S 1 := mem_ball.mpr ⟨[a], by simp [ha]⟩
    apply hstable
    refine mem_image.mpr ⟨a * b,?_, onTuple_mul _ _ _ _⟩
    rw [Nat.add_comm]
    exact WordBall.mul_mem ha' hb
  have hreach : ∀ z, z ∈ C r ↔ onTuple k g z ∈ C r := by
    refine Subgroup.closure_induction
      (p := fun a _ => ∀ z, z ∈ C r ↔ onTuple k a z ∈ C r) ?_ ?_ ?_ ?_ hg
    · intro a ha z
      refine ⟨hstep a ha z, fun hz => ?_⟩
      simpa only [← onTuple_mul, inv_mul_cancel, onTuple_one] using hstep a⁻¹ (hs a ha) _ hz
    · intro z
      rw [onTuple_one]
    · intro a b _ _ h₁ h₂ z
      rw [onTuple_mul]
      exact (h₂ z).trans (h₁ _)
    · intro a _ h₁ z
      simpa only [← onTuple_mul, mul_inv_cancel, onTuple_one] using (h₁ (onTuple k a⁻¹ z)).symm
  obtain ⟨b, hb, he⟩ := mem_image.mp ((hreach x).mp (hx r))
  exact ⟨b, ball_mono hr.le hb, he⟩

theorem nine_reach (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : 9 ≤ Fintype.card V) (h : Nine S)
    (hk : k ≤ 9) (x y : Tuple V k) :
    ∃ b ∈ ball S (Fintype.card (Tuple V k)), onTuple k b x = y := by
  obtain ⟨z⟩ : Nonempty (Tuple V 9) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hn)
  let i : Fin k ↪ Fin 9 := Fin.castLEEmb hk
  obtain ⟨a, ha⟩ := ExtendTuples.extend (i.trans z) x
  obtain ⟨b, hb⟩ := ExtendTuples.extend (i.trans z) y
  obtain ⟨g, hg, he⟩ := h (onTuple 9 a z) (onTuple 9 b z)
  obtain ⟨c, hc, he'⟩ := short_path hs x g hg
  refine ⟨c, hc, he'.trans (Function.Embedding.ext fun j => ?_)⟩
  change g (x j) = y j
  rw [← ha j,← hb j]
  exact he (i j)

theorem pair_law (R : ℕ) [Nonempty (Tuple V k)]
    (ht : ∀ x y : Tuple V k, ∃ b ∈ ball S R, onTuple k b x = y) :
    ∃ q : Prob V, q.Supported S R ∧ ∀ x y : Tuple V k,
      1 / (Fintype.card (Tuple V k) : ℝ) ^ 2 ≤ q.imageMass x y := by
  choose f hmem hact using ht
  let B := (univ : Finset (Tuple V k × Tuple V k)).image fun z => f z.1 z.2
  have hf (x y : Tuple V k) : f x y ∈ B := mem_image.mpr ⟨(x, y), mem_univ _, rfl⟩
  have hc : 0 < B.card := by
    obtain ⟨x⟩ : Nonempty (Tuple V k) := inferInstance
    exact card_pos.mpr ⟨_, hf x x⟩
  have hu : B.card ≤ Fintype.card (Tuple V k) ^ 2 := by
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_prod, pow_two]
  let q : Prob V :=
    { w := fun g => if g ∈ B then (B.card : ℝ)⁻¹ else 0
      nonneg := fun g => by split <;> positivity
      total := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
          mul_inv_cancel₀ (by positivity)] }
  refine ⟨q,?_,?_⟩
  · intro g hg
    have hg' : g ∈ B := by by_contra h; simp [q, h] at hg
    obtain ⟨z, _, rfl⟩ := mem_image.mp hg'
    exact hmem _ _
  · intro x y
    unfold Prob.imageMass
    refine le_trans ?_ (single_le_sum (f := fun g => if onTuple k g x = y then q.w g else 0)
      (fun g _ => ite_nonneg (q.nonneg g) le_rfl) (mem_univ (f x y)))
    rw [ite_eq_left (hact x y)]
    change _ ≤ if f x y ∈ B then (B.card : ℝ)⁻¹ else 0
    rw [ite_eq_left (hf x y),← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hu)

lemma row_sum (p : Prob V) (x : Tuple V k) :
    ∑ y, p.imageMass x y = 1 := by
  simpa only [Prob.E_const, mul_one] using (p.E_image x (fun _ => 1)).symm

lemma row_product (p q : Prob V) (x y : Tuple V k) :
    (p.thenP q.reverse).imageMass x y = ∑ z, p.imageMass x z * q.imageMass y z := by
  have h (z : Tuple V k) :
      q.reverse.E (fun g => if onTuple k g z = y then (1 : ℝ) else 0) = q.imageMass y z :=
    (Ten.image_indicator q.reverse z y).symm.trans (Ten.reverse_image q z y)
  rw [Ten.image_indicator, Prob.E_thenP]
  simp only [onTuple_mul, h]
  exact p.E_image x (q.imageMass y)

theorem increase {X : Type*} [Fintype X] [Nonempty X]
    (p q : X → ℝ) (hp : ∑ z, p z = 1) (hq : ∑ z, q z = 1)
    (j : ℕ) (hj : j ≤ Fintype.card X)
    (hp' : ∀ z, (j : ℝ) / (2 * (Fintype.card X : ℝ) ^ 2) ≤ p z)
    (hq' : ∀ z, 1 / (Fintype.card X : ℝ) ^ 2 ≤ q z) :
    ((j : ℝ) + 1) / (2 * (Fintype.card X : ℝ) ^ 2) ≤ ∑ z, p z * q z := by
  let N := (Fintype.card X : ℝ)
  let a := (j : ℝ) / (2 * N ^ 2)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hle : (j : ℝ) ≤ N := Nat.cast_le.mpr hj
  have hhalf : 1 / 2 ≤ 1 - N * a := by
    unfold a
    field_simp
    linarith only [hle]
  calc
    _ = (1 / 2) * (1 / N ^ 2) + a := by unfold a N; ring
    _ ≤ (1 - N * a) * (1 / N ^ 2) + a :=
      add_le_add (mul_le_mul_of_nonneg_right hhalf (by positivity)) le_rfl
    _ = ∑ z, ((p z - a) * (1 / N ^ 2) + a * q z) := by
      rw [sum_add_distrib,← sum_mul,← mul_sum, sum_sub_distrib, hp, hq,
        sum_const, card_univ, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun z _ => ?_
      have h := mul_le_mul_of_nonneg_left (hq' z) (sub_nonneg.mpr (hp' z))
      exact (add_le_add h (le_refl (a * q z))).trans_eq (by unfold a N; ring)

theorem repeat_law [Nonempty (Tuple V k)] (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    {R : ℕ} (q : Prob V) (hsupp : q.Supported S R)
    (hq : ∀ x y : Tuple V k, 1 / (Fintype.card (Tuple V k) : ℝ) ^ 2 ≤ q.imageMass x y)
    (j : ℕ) (hj : j ≤ Fintype.card (Tuple V k)) :
    ∃ p : Prob V, p.Supported S (j * R) ∧ ∀ x y : Tuple V k,
      (j : ℝ) / (2 * (Fintype.card (Tuple V k) : ℝ) ^ 2) ≤ p.imageMass x y := by
  induction j with
  | zero =>
    refine ⟨StepBridge.ident V,?_,?_⟩
    · intro g hg
      have h : g = 1 := by by_contra h; simp [StepBridge.ident, h] at hg
      rw [h]
      exact one_mem _ _
    · intro x y
      rw [Nat.cast_zero, zero_div]
      exact Ten.image_nonneg _ x y
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    obtain ⟨p, hp, hp'⟩ := ih hj'
    rw [Nat.succ_mul]
    refine ⟨p.thenP q.reverse, hp.thenP (hsupp.reverse hs), fun x y => ?_⟩
    rw [row_product, Nat.cast_succ]
    exact increase _ _ (row_sum p x) (row_sum q y) j hj' (hp' x) (hq y)

theorem six_mix (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : 9 ≤ Fintype.card V) :
    Nine S → ∃ p : Prob V, p.Supported S ((Fintype.card V) ^ 30) ∧ ∀ x y : Tuple V 6,
      1 / (2 * (Fintype.card (Tuple V 6) : ℝ)) ≤ p.imageMass x y := by
  intro h
  let N := Fintype.card (Tuple V 6)
  let : Nonempty (Tuple V 6) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  have hN : N ≤ (Fintype.card V) ^ 6 := by
    have hu := Fintype.card_le_of_injective (fun x : Tuple V 6 => (x : Fin 6 → V))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    rwa [Fintype.card_fun, Fintype.card_fin] at hu
  obtain ⟨q, hq, hq'⟩ := pair_law N (nine_reach hs hn h (by decide : 6 ≤ 9))
  obtain ⟨p, hp, hp'⟩ := repeat_law hs q hq hq' N le_rfl
  have hr : N * N ≤ (Fintype.card V) ^ 30 := by
    refine (Nat.mul_le_mul hN hN).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨p, fun g hg => ball_mono hr (hp g hg), fun x y => ?_⟩
  refine le_of_eq_of_le ?_ (hp' x y)
  have hn' : 0 < (Fintype.card (Tuple V 6) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold N
  field_simp

end Sixteen

end BabaiDiameter

namespace BabaiDiameter

-- CommDefs.lean
section

/-! The intersection, adjacent pairs, and isolated points used in Proposition 3. -/
namespace Three
open Finset Equiv
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The comm given by `a * b * a⁻¹ * b⁻¹`. -/
def comm (a b : Perm V) := a * b * a⁻¹ * b⁻¹

/-- The near given by `{a x, a⁻¹ x}`. -/
def near (a : Perm V) (x : V) : Finset V := {a x, a⁻¹ x}

/--
The filtered set `(a.supportFinset ∩ b.supportFinset).filter fun x =>
Disjoint (near a x) b.supportFinset ∧
Disjoint (near b x) a.supportFinset` used by `Three`.
-/
def iso (a b : Perm V) : Finset V :=
  (a.supportFinset ∩ b.supportFinset).filter fun x =>
    Disjoint (near a x) b.supportFinset ∧ Disjoint (near b x) a.supportFinset

/-- The filtered set `a.supportFinset.filter fun x => x ∈ N ∧ a x ∈ N` used by `Three`. -/
def hits (a : Perm V) (N : Finset V) := a.supportFinset.filter fun x => x ∈ N ∧ a x ∈ N

end Three

end

-- CommSupport.lean
section

/-!
# Counting the support of the cube of a commutator

We count the overlap with each image separately. The three disjoint sets
of points in the isolated cycles can then all be removed.
-/
namespace Three
open Finset Equiv
variable {V : Type*} {a b : Perm V} {x : V}

lemma ainv (a : Perm V) (x : V) : a (a⁻¹ x) = x := a.apply_symm_apply x

lemma inva (a : Perm V) (x : V) : a⁻¹ (a x) = x := a.symm_apply_apply x

variable [Fintype V] [DecidableEq V]

lemma inv_fix (h : x ∉ a.supportFinset) : a⁻¹ x = x := by
  apply a.injective
  rw [ainv, Perm.notMem_supportFinset_iff.mp h]

lemma inv_mem (h : x ∈ a.supportFinset) : a⁻¹ x ∈ a.supportFinset := by
  rw [← Perm.apply_mem_supportFinset (f:=a), ainv]
  exact h

theorem support_cover (a b : Perm V) :
    let I := a.supportFinset ∩ b.supportFinset
    (comm a b).supportFinset ⊆ I ∪ I.image a ∪ I.image b := by
  intro I x hx
  have hm := Perm.mem_supportFinset_iff.mp hx
  change a (b (a⁻¹ (b⁻¹ x))) ≠ x at hm
  by_cases ha : x ∈ a.supportFinset
  · by_cases hb : x ∈ b.supportFinset
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_inter.mpr ⟨ha, hb⟩))))
    · have h' : a⁻¹ x ∈ b.supportFinset := by
        by_contra hn
        exact hm (by rw [inv_fix hb, Perm.notMem_supportFinset_iff.mp hn, ainv])
      exact mem_union.mpr (.inl (mem_union.mpr (.inr
        (mem_image.mpr ⟨_, mem_inter.mpr ⟨inv_mem ha, h'⟩, ainv _ _⟩))))
  · have h' : b⁻¹ x ∈ a.supportFinset := by
      by_contra hn
      exact hm (by rw [inv_fix hn, ainv, Perm.notMem_supportFinset_iff.mp ha])
    have hb : x ∈ b.supportFinset := by
      by_contra hn
      rw [inv_fix hn] at h'
      exact ha h'
    exact mem_union.mpr (.inr
      (mem_image.mpr ⟨_, mem_inter.mpr ⟨h', inv_mem hb⟩, ainv _ _⟩))

lemma hits_le (a b : Perm V) :
    let I := a.supportFinset ∩ b.supportFinset
    (hits a b.supportFinset).card ≤ (I ∩ I.image a).card := by
  intro I
  rw [← card_image_of_injective (hits a b.supportFinset) a.injective]
  apply card_le_card
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  obtain ⟨ha, hb, hb'⟩ := mem_filter.mp hx
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨Perm.apply_mem_supportFinset.mpr ha, hb'⟩,
    mem_image.mpr ⟨x, mem_inter.mpr ⟨ha, hb⟩, rfl⟩⟩

lemma cover_bound (a b : Perm V) :
    let I := a.supportFinset ∩ b.supportFinset
    (comm a b).supportFinset.card + (hits a b.supportFinset).card + (hits b a.supportFinset).card ≤
      3 * I.card := by
  intro I
  have ha := hits_le a b
  have hb := hits_le b a
  dsimp only at ha hb
  rw [inter_comm b.supportFinset a.supportFinset] at hb
  have h₁ := card_union_add_card_inter I (I.image a)
  have h₂ := card_union_add_card_inter (I ∪ I.image a) (I.image b)
  rw [card_image_of_injective I a.injective] at h₁
  rw [card_image_of_injective I b.injective] at h₂
  have hb' : (hits b a.supportFinset).card ≤ ((I ∪ I.image a) ∩ I.image b).card :=
    hb.trans (card_le_card (inter_subset_inter (subset_union_left) (Subset.refl _)))
  have hs := card_le_card (support_cover a b)
  change (hits a b.supportFinset).card ≤ (I ∩ I.image a).card at ha
  change (comm a b).supportFinset.card ≤ (I ∪ I.image a ∪ I.image b).card at hs
  omega

lemma iso_conditions (h : x ∈ iso a b) :
    x ∈ a.supportFinset ∧ x ∈ b.supportFinset ∧ a x ∉ b.supportFinset ∧ a⁻¹ x ∉ b.supportFinset ∧
      b x ∉ a.supportFinset ∧ b⁻¹ x ∉ a.supportFinset := by
  obtain ⟨hi, h₁, h₂⟩ := mem_filter.mp h
  obtain ⟨ha, hb⟩ := mem_inter.mp hi
  exact ⟨ha, hb, disjoint_left.mp h₁ (by simp [near]), disjoint_left.mp h₁ (by simp [near]),
    disjoint_left.mp h₂ (by simp [near]), disjoint_left.mp h₂ (by simp [near])⟩

theorem isolated_cycle (h : x ∈ iso a b) :
    comm a b x = a x ∧ comm a b (a x) = b x ∧ comm a b (b x) = x := by
  obtain ⟨_, _, ha, ha', hb, hb'⟩ := iso_conditions h
  simp only [comm, Perm.mul_apply]
  refine ⟨?_,?_,?_⟩
  · rw [inv_fix hb', ainv]
  · rw [inv_fix ha, inva, Perm.notMem_supportFinset_iff.mp hb]
  · rw [inva, Perm.notMem_supportFinset_iff.mp ha', ainv]

/-- The triples given by `iso a b ∪ (iso a b).image a ∪ (iso a b).image b`. -/
def triples (a b : Perm V) :=
  iso a b ∪ (iso a b).image a ∪ (iso a b).image b

lemma triples_card (a b : Perm V) : (triples a b).card = 3 * (iso a b).card := by
  have h₁ : Disjoint (iso a b) ((iso a b).image a) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy'
    exact (iso_conditions hx).2.2.1 (iso_conditions hy).2.1
  have h₂ : Disjoint (iso a b ∪ (iso a b).image a) ((iso a b).image b) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy'
    apply (iso_conditions hx).2.2.2.2.1
    rcases mem_union.mp hy with h | h
    · exact (iso_conditions h).1
    · obtain ⟨z, hz, he⟩ := mem_image.mp h
      rw [← he]
      exact Perm.apply_mem_supportFinset.mpr (iso_conditions hz).1
  rw [triples, card_union_of_disjoint h₂, card_union_of_disjoint h₁,
    card_image_of_injective _ a.injective, card_image_of_injective _ b.injective]
  omega

lemma triples_move (a b : Perm V) : triples a b ⊆ (comm a b).supportFinset := by
  intro y hy
  rw [Perm.mem_supportFinset_iff]
  rcases mem_union.mp hy with h | h
  · rcases mem_union.mp h with h | h
    · rw [(isolated_cycle h).1]
      exact Perm.mem_supportFinset_iff.mp (iso_conditions h).1
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      rw [(isolated_cycle hx).2.1]
      intro he
      apply (iso_conditions hx).2.2.1
      rw [← he]
      exact Perm.apply_mem_supportFinset.mpr (iso_conditions hx).2.1
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    rw [(isolated_cycle hx).2.2]
    exact (Perm.mem_supportFinset_iff.mp (iso_conditions hx).2.1).symm

lemma triples_fixed (a b : Perm V) :
    Disjoint ((comm a b) ^ 3).supportFinset (triples a b) := by
  refine disjoint_right.mpr fun y hy => Perm.notMem_supportFinset_iff.mpr ?_
  rw [pow_succ, pow_two, Perm.mul_apply, Perm.mul_apply]
  rcases mem_union.mp hy with h | h
  · rcases mem_union.mp h with h | h
    · obtain ⟨h₁, h₂, h₃⟩ := isolated_cycle h
      rw [h₁, h₂, h₃]
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      obtain ⟨h₁, h₂, h₃⟩ := isolated_cycle hx
      rw [h₂, h₃, h₁]
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    obtain ⟨h₁, h₂, h₃⟩ := isolated_cycle hx
    rw [h₃, h₁, h₂]

theorem cube_bound (a b : Perm V) :
    ((comm a b) ^ 3).supportFinset.card + (hits a b.supportFinset).card +
      (hits b a.supportFinset).card +
      3 * (iso a b).card ≤ 3 * (a.supportFinset ∩ b.supportFinset).card := by
  have h := card_le_card
    (union_subset (Perm.supportFinset_pow_subset (comm a b) 3) (triples_move a b))
  rw [card_union_of_disjoint (triples_fixed a b), triples_card] at h
  have hb := cover_bound a b
  dsimp only at hb
  omega

theorem single_cycle (a b : Perm V) (h : (a.supportFinset ∩ b.supportFinset).card = 1) :
    (comm a b).IsThreeCycle := by
  obtain ⟨x, hx⟩ := card_eq_one.mp h
  have hi : x ∈ a.supportFinset ∩ b.supportFinset := by rw [hx]; simp
  obtain ⟨ha, hb⟩ := mem_inter.mp hi
  have only (y : V) (hya : y ∈ a.supportFinset) (hyb : y ∈ b.supportFinset) : y = x :=
    mem_singleton.mp
      (hx ▸ (show y ∈ a.supportFinset ∩ b.supportFinset from mem_inter.mpr ⟨hya, hyb⟩))
  have hix : x ∈ iso a b := by
    refine mem_filter.mpr ⟨hi, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
    · intro y hy h'
      rcases mem_insert.mp hy with rfl | hy'
      · exact Perm.mem_supportFinset_iff.mp ha (only _ (Perm.apply_mem_supportFinset.mpr ha) h')
      · obtain rfl := mem_singleton.mp hy'
        have h₀ : x ∈ a⁻¹.supportFinset := by rwa [Perm.supportFinset_inv]
        exact Perm.mem_supportFinset_iff.mp h₀ (only _ (inv_mem ha) h')
    · intro y hy h'
      rcases mem_insert.mp hy with rfl | hy'
      · exact Perm.mem_supportFinset_iff.mp hb (only _ h' (Perm.apply_mem_supportFinset.mpr hb))
      · obtain rfl := mem_singleton.mp hy'
        have h₀ : x ∈ b⁻¹.supportFinset := by rwa [Perm.supportFinset_inv]
        exact Perm.mem_supportFinset_iff.mp h₀ (only _ h' (inv_mem hb))
  apply card_supportFinset_eq_three_iff.mp
  have ht := card_le_card (triples_move a b)
  rw [triples_card] at ht
  have hp := card_pos.mpr (show (iso a b).Nonempty from ⟨x, hix⟩)
  have hc := cover_bound a b
  dsimp only at hc
  omega

end Three

end

-- Pin.lean
section

/-! Four prescribed images suffice to force a 2-cycle of the commutator.
The cube therefore remains nontrivial. -/
namespace Three
open Finset Equiv
variable {V : Type*} {a b : Perm V} {x y : V}

lemma flip_cube (hne : x ≠ y) (h : a x = y) (h' : a y = x) : a ^ 3 ≠ 1 := by
  intro he
  have hh := congrArg (fun c : Perm V => c x) he
  change (a ^ 3) x = x at hh
  rw [pow_succ, pow_two, Perm.mul_apply, Perm.mul_apply, h, h', h] at hh
  exact hne hh.symm

lemma inv_image {p : Perm V} {u v : V} (hp : p u = v) : p⁻¹ v = u := by
  rw [← hp]
  exact p.symm_apply_apply u

lemma conj_image {p : Perm V} {u v : V} (hx : p u = x)
    (ha : a u = v) (hy : p v = y) : (p * a * p⁻¹) x = y := by
  change p (a (p⁻¹ x)) = y
  rw [inv_image hx, ha, hy]

lemma comm_image {p q r : V}
    (hb : b p = x) (ha : a q = p) (hb' : b q = r) (ha' : a r = y) :
    comm a b x = y := by
  change a (b (a⁻¹ (b⁻¹ x))) = y
  rw [inv_image hb, inv_image ha, hb', ha']

variable [DecidableEq V]

lemma four_le (u v s t : V) : ({u, v, s, t} : Finset V).card ≤ 4 := by
  have h₁ := card_insert_le u ({v, s, t} : Finset V)
  have h₂ := card_insert_le v ({s, t} : Finset V)
  have h₃ := card_insert_le s ({t} : Finset V)
  rw [card_singleton] at h₃
  omega

omit [DecidableEq V] in
lemma pin_long {p u : V} (hap : a p = x) (hax : a x = y)
    (hau : a u = u) (hxp : x ≠ p) (hyp : y ≠ p) (hxy : x ≠ y)
    (hxu : x ≠ u) (hyu : y ≠ u) :
    ∃ (A : Finset V) (g : Perm V), A.card ≤ 4 ∧
      ∀ h : Perm V, (∀ z ∈ A, h z = g z) → (comm a (h * a * h⁻¹)) ^ 3 ≠ 1 := by
  classical
  refine ⟨{p, x, y, u}, swap p u, four_le _ _ _ _,?_⟩
  intro h hh
  have hp : h p = u := (hh p (by simp)).trans (swap_apply_left _ _)
  have hu : h u = p := (hh u (by simp)).trans (swap_apply_right _ _)
  have hx : h x = x := (hh x (by simp)).trans (swap_apply_of_ne_of_ne hxp hxu)
  have hy : h y = y := (hh y (by simp)).trans (swap_apply_of_ne_of_ne hyp hyu)
  have hbu := conj_image hp hap hx
  have hbx := conj_image hx hax hy
  have hbp := conj_image hu hau hu
  exact flip_cube hxy (comm_image hbu hau hbu hax) (comm_image hbx hap hbp hap)

omit [DecidableEq V] in
lemma pin_pairs {u v p q : V} (hau : a u = x) (hax : a x = u)
    (hay : a y = v) (hap : a p = p) (haq : a q = q)
    (hux : u ≠ x) (huy : u ≠ y) (huv : u ≠ v) (hxy : x ≠ y)
    (hxv : x ≠ v) (hyv : y ≠ v) (hpu : p ≠ u) (hpx : p ≠ x) (hpy : p ≠ y)
    (hqu : q ≠ u) (hqx : q ≠ x) (hqy : q ≠ y) (hqp : q ≠ p) :
    ∃ (A : Finset V) (g : Perm V), A.card ≤ 4 ∧
      ∀ h : Perm V, (∀ z ∈ A, h z = g z) → (comm a (h * a * h⁻¹)) ^ 3 ≠ 1 := by
  classical
  let g : Perm V := swap q v * swap p u * swap u x * swap x y
  refine ⟨{u, x, p, q}, g, four_le _ _ _ _,?_⟩
  intro h hh
  have hu : h u = x := by
    rw [hh u (by simp)]
    simp only [g, Perm.mul_apply, swap_apply_of_ne_of_ne hux huy, swap_apply_left,
      swap_apply_of_ne_of_ne hpx.symm hux.symm, swap_apply_of_ne_of_ne hqx.symm hxv]
  have hx : h x = y := by
    rw [hh x (by simp)]
    simp only [g, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne huy.symm hxy.symm,
      swap_apply_of_ne_of_ne hpy.symm huy.symm, swap_apply_of_ne_of_ne hqy.symm hyv]
  have hp : h p = u := by
    rw [hh p (by simp)]
    simp only [g, Perm.mul_apply, swap_apply_of_ne_of_ne hpx hpy, swap_apply_of_ne_of_ne hpu hpx,
      swap_apply_left, swap_apply_of_ne_of_ne hqu.symm huv]
  have hq : h q = v := by
    rw [hh q (by simp)]
    simp only [g, Perm.mul_apply, swap_apply_of_ne_of_ne hqx hqy, swap_apply_of_ne_of_ne hqu hqx,
      swap_apply_of_ne_of_ne hqp hqu, swap_apply_left]
  have hbu := conj_image hp hap hp
  have hbv := conj_image hq haq hq
  have hbx := conj_image hu hau hx
  have hby := conj_image hx hax hu
  exact flip_cube huv (comm_image hbu hax hbx hay) (comm_image hbv hay hby hax)

lemma outside_ne [Fintype V] {u x : V} (hu : u ∉ a.supportFinset)
    (hx : x ∈ a.supportFinset) : u ≠ x := by
  intro he
  exact hu (he.symm ▸ hx)

theorem pin_nontrivial [Fintype V] (a : Perm V) (hm : 4 < a.supportFinset.card)
    (hn : 100 * a.supportFinset.card ≤ 51 * Fintype.card V) :
    ∃ (A : Finset V) (g : Perm V), A.card ≤ 4 ∧
      ∀ h : Perm V, (∀ x ∈ A, h x = g x) → (comm a (h * a * h⁻¹)) ^ 3 ≠ 1 := by
  have hc : 1 < (univ \ a.supportFinset).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp hc
  have hp' := (mem_sdiff.mp hp).2
  have hq' := (mem_sdiff.mp hq).2
  have hap := Perm.notMem_supportFinset_iff.mp hp'
  have haq := Perm.notMem_supportFinset_iff.mp hq'
  by_cases hinv : ∀ z, a (a z) = z
  · obtain ⟨u, hu⟩ := card_pos.mp (show 0 < a.supportFinset.card by omega)
    have hx := Perm.apply_mem_supportFinset.mpr hu
    have hex : 0 < (a.supportFinset \ {u, a u}).card := by
      rw [card_sdiff]
      have ht : (({u, a u} : Finset V) ∩ a.supportFinset).card ≤ ({u, a u} : Finset V).card :=
        card_le_card inter_subset_left
      have hz := card_insert_le u ({a u} : Finset V)
      rw [card_singleton] at hz
      omega
    obtain ⟨y, hy⟩ := card_pos.mp hex
    obtain ⟨hy', hd⟩ := mem_sdiff.mp hy
    have huy : u ≠ y := fun h => hd (by simp [h])
    have hxy : a u ≠ y := fun h => hd (by simp [h])
    have huv : u ≠ a y := by
      intro h
      exact hxy ((congrArg a h).trans (hinv y))
    exact pin_pairs (a:=a) (x:=a u) (v:=a y) rfl (hinv u) rfl hap haq
      (Perm.mem_supportFinset_iff.mp hu).symm huy huv hxy
      (fun h => huy (a.injective h)) (Perm.mem_supportFinset_iff.mp hy').symm
      (outside_ne hp' hu) (outside_ne hp' hx) (outside_ne hp' hy')
      (outside_ne hq' hu) (outside_ne hq' hx) (outside_ne hq' hy') hpq.symm
  · push Not at hinv
    obtain ⟨z, hz⟩ := hinv
    have hxz : a z ≠ z := fun e => hz (by rw [e, e])
    have hxy : a z ≠ a (a z) := fun e => hxz (a.injective e).symm
    have hx := Perm.mem_supportFinset_iff.mpr hxy.symm
    exact pin_long (a:=a) (p:=z) (y:=a (a z)) rfl rfl hap hxz hz hxy (outside_ne hp' hx).symm
      (outside_ne hp' (Perm.apply_mem_supportFinset.mpr hx)).symm

end Three

end

-- ConjSupport.lean
section

/-!
# Changing coordinates by a conjugating word

The second overlap count uses forward images. The isolation criterion
uses both forward images and preimages of the neighbors.
-/
namespace Three
open Finset Equiv WordBall
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem mem_conj (a h : Perm V) (x : V) :
    x ∈ (h * a * h⁻¹).supportFinset ↔ h⁻¹ x ∈ a.supportFinset := by
  rw [Perm.mem_supportFinset_iff, Perm.mem_supportFinset_iff, Perm.mul_apply, Perm.mul_apply]
  have he : h (a (h⁻¹ x)) = x ↔ a (h⁻¹ x) = h⁻¹ x := by
    constructor
    · intro e
      exact h.injective (e.trans (h.apply_symm_apply x).symm)
    · intro e
      rw [e]
      exact h.apply_symm_apply x
  exact not_congr he

theorem hits_conj (a h : Perm V) :
    (hits (h * a * h⁻¹) a.supportFinset).card =
      (a.supportFinset.filter
        (fun x => h x ∈ a.supportFinset ∧ h (a x) ∈ a.supportFinset)).card := by
  let U := a.supportFinset.filter (fun x => h x ∈ a.supportFinset ∧ h (a x) ∈ a.supportFinset)
  have he : hits (h * a * h⁻¹) a.supportFinset = U.image h := by
    ext x
    obtain ⟨z, rfl⟩ := h.surjective x
    rw [h.injective.mem_finset_image]
    have hh : h⁻¹ (h z) = z := h.symm_apply_apply z
    unfold hits U
    rw [mem_filter, mem_filter, mem_conj, Perm.mul_apply, Perm.mul_apply, hh]
  rw [he, card_image_of_injective _ h.injective]

theorem iso_of (a h : Perm V) (x z : V)
    (hx : x ∈ a.supportFinset) (hz : z ∈ a.supportFinset) (he : h⁻¹ x = z)
    (h₁ : ∀ y ∈ near a x, h⁻¹ y ∉ a.supportFinset)
    (h₂ : ∀ y ∈ near a z, h y ∉ a.supportFinset) : x ∈ iso a (h * a * h⁻¹) := by
  refine mem_filter.mpr ⟨mem_inter.mpr ⟨hx, (mem_conj a h x).mpr (he.symm ▸ hz)⟩,
    disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  · intro y hy hy'
    exact h₁ y hy ((mem_conj a h y).mp hy')
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy'
    · rw [Perm.mul_apply, Perm.mul_apply, he]
      exact h₂ (a z) (by simp [near])
    · obtain rfl := mem_singleton.mp hy'
      rw [mul_inv_rev, mul_inv_rev, inv_inv, Perm.mul_apply, Perm.mul_apply, he]
      exact h₂ (a⁻¹ z) (by simp [near])

theorem word_cost {S : Finset (Perm V)} {W R : ℕ} {a h : Perm V}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : a ∈ ball S W) (hh : h ∈ ball S R) :
    comm a (h * a * h⁻¹) ∈ ball S (12 * (W + R)) ∧ (comm a (h * a * h⁻¹)) ^ 3 ∈ ball S (12 * (W +
      R)) := by
  have hb := WordBall.mul_mem (WordBall.mul_mem hh ha) (WordBall.inv_mem hs hh)
  have hc : comm a (h * a * h⁻¹) ∈ ball S (4 * (W + R)) := by
    have hw := WordBall.mul_mem (WordBall.mul_mem (WordBall.mul_mem ha hb)
      (WordBall.inv_mem hs ha)) (WordBall.inv_mem hs hb)
    exact ball_mono (by omega : W + (R + W + R) + W + (R + W + R) ≤ 4 * (W + R)) hw
  refine ⟨ball_mono (by omega : 4 * (W + R) ≤ 12 * (W + R)) hc,?_⟩
  rw [pow_succ, pow_two]
  exact ball_mono (by omega : 4 * (W + R) + 4 * (W + R) + 4 * (W + R) ≤ 12 * (W + R))
    (WordBall.mul_mem (WordBall.mul_mem hc hc) hc)

end Three

end

-- Cells.lean
section

/-! Partial prescriptions for a random conjugator. All estimates use
unnormalized masses, so the conditional estimates need no division by
the probability of the prescriptions. -/
namespace Three
open Finset Equiv Law WordBall LowDegree
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- The uniform condition on good used in the three argument. -/
def Good (p : Prob V) : Prop :=
  ∀ k ≤ 9, ∀ x y : Tuple V k, (99999 / 100000 : ℝ) ≤ p.imageMass x y * Fintype.card (Tuple V k) ∧
    p.imageMass x y * Fintype.card (Tuple V k) ≤ (100001 / 100000 : ℝ)

open scoped Classical in
/-- The turn given by `if d then h⁻¹ else h`. -/
def turn (d : Bool) (h : Perm V) : Perm V := if d then h⁻¹ else h

open scoped Classical in
/-- The filtered set `univ.filter fun h : Perm V => ∀ x ∈ A, turn d h x = g x` used by `Three`. -/
def cell (d : Bool) (A : Finset V) (g : Perm V) :=
  univ.filter fun h : Perm V => ∀ x ∈ A, turn d h x = g x

open scoped Classical in
@[simp] theorem mem_cell {d : Bool} {A : Finset V} {g h : Perm V} :
    h ∈ cell d A g ↔ ∀ x ∈ A, turn d h x = g x := by simp [cell]

open scoped Classical in
/-- The sum over `h ∈ U` of `p.w h`. -/
def mass (p : Prob V) (U : Finset (Perm V)) := ∑ h ∈ U, p.w h

open scoped Classical in
/-- The sum over `h ∈ U` of `if Q h then p.w h else 0`. -/
def prob (p : Prob V) (U : Finset (Perm V)) (Q : Perm V → Prop) :=
  ∑ h ∈ U, if Q h then p.w h else 0

variable {p : Prob V} {U : Finset (Perm V)} {Q : Perm V → Prop}
  {A : Finset V} {g : Perm V} {d : Bool}

open scoped Classical in
theorem mass_nn (p : Prob V) (U : Finset (Perm V)) : 0 ≤ mass p U :=
  sum_nonneg fun h _ => p.nonneg h

open scoped Classical in
theorem prob_nn (p : Prob V) (U : Finset (Perm V)) (Q : Perm V → Prop) : 0 ≤ prob p U Q := by
  refine sum_nonneg fun h _ => ?_
  split
  · exact p.nonneg h
  · exact le_rfl

open scoped Classical in
theorem prob_le (p : Prob V) (U : Finset (Perm V)) (Q : Perm V → Prop) :
    prob p U Q ≤ mass p U := by
  refine sum_le_sum fun h _ => ?_
  split
  · exact le_rfl
  · exact p.nonneg h

open scoped Classical in
theorem prob_all (p : Prob V) (h : ∀ t ∈ U, Q t) : prob p U Q = mass p U := by
  exact sum_congr rfl fun t ht => by simp only [h t ht,↓reduceIte]

open scoped Classical in
theorem cell_flip (A : Finset V) (g : Perm V) :
    cell false A g = cell true (A.image g) g⁻¹ := by
  ext h
  simp only [mem_cell, turn, Bool.false_eq_true,↓reduceIte, mem_image]
  constructor
  · rintro hh _ ⟨x, hx, rfl⟩
    have hg : g⁻¹ (g x) = x := g.symm_apply_apply x
    rw [hg,← hh x hx]
    exact h.symm_apply_apply x
  · intro hh x hx
    have he := hh (g x) ⟨x, hx, rfl⟩
    rw [show g⁻¹ (g x) = x from g.symm_apply_apply x] at he
    exact (congrArg h he).symm.trans (h.apply_symm_apply _)

open scoped Classical in
theorem cell_bounds (hp : Good p) (hk : A.card ≤ 9) (d : Bool) (g : Perm V) :
    (99999 / 100000 : ℝ) ≤ mass p (cell d A g) * (Fintype.card V).descFactorial A.card ∧
    mass p (cell d A g) * (Fintype.card V).descFactorial A.card ≤ (100001 / 100000 : ℝ) := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let x : Tuple V A.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  let y := onTuple A.card g x
  have eqn (h : Perm V) : (∀ t ∈ A, turn d h t = g t) ↔
      onTuple A.card (turn d h) x = y := by
    constructor
    · intro hh
      exact Function.Embedding.ext fun i => hh _ (e i).property
    · intro hh t ht
      obtain ⟨i, hi⟩ := e.surjective ⟨t, ht⟩
      have he : turn d h (e i).val = g (e i).val := congrArg (fun z : Tuple V A.card => z i) hh
      rwa [hi] at he
  rw [← label_card]
  unfold mass cell
  rw [sum_filter]
  cases d
  · have he : (∑ h : Perm V, if ∀ t ∈ A, turn false h t = g t then p.w h else 0) =
        p.imageMass x y := by
      unfold Prob.imageMass
      simp only [eqn]
      rfl
    rw [he]
    exact hp _ hk x y
  · have he : (∑ h : Perm V, if ∀ t ∈ A, turn true h t = g t then p.w h else 0) =
        p.imageMass y x := by
      refine sum_congr rfl fun h _ => ?_
      have ht : onTuple A.card h⁻¹ x = y ↔ onTuple A.card h y = x := by
        constructor
        · intro hy
          rw [← hy,← onTuple_mul, mul_inv_cancel, onTuple_one]
        · intro hy
          rw [← hy,← onTuple_mul, inv_mul_cancel, onTuple_one]
      simp only [eqn]
      simp only [turn,↓reduceIte, ht]
    rw [he]
    exact hp _ hk y x

end
end Three

end

-- CountEvents.lean
section

/-!
# Counting points by summing their event probabilities

A bound on the weight of each point outside an exceptional set gives
a bound on the weighted cardinality, with the size of that set as loss.
-/

namespace Three
open WordBall Finset Law Equiv
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sum over `h ∈ U` of `p.w h * (f h : ℝ)`. -/
def avg (p : Prob V) (U : Finset (Perm V)) (f : Perm V → ℕ) : ℝ :=
  ∑ h ∈ U, p.w h * (f h : ℝ)

theorem avg_card (p : Prob V) (U : Finset (Perm V)) (F : Perm V → Finset V)
    (M : Finset V) (hsub : ∀ h, F h ⊆ M) :
    avg p U (fun h => (F h).card) = ∑ x ∈ M, prob p U (fun h => x ∈ F h) := by
  unfold avg prob
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  symm
  refine Eq.trans (b := ∑ x ∈ M, if x ∈ F h then p.w h else 0) ?_ ?_
  · refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ F h <;> simp [hx]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hf : M.filter (fun x => x ∈ F h) = F h := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun hx => hsub h hx))
  rw [hf, mul_comm]

theorem avg_low (p : Prob V) (U : Finset (Perm V)) (F : Perm V → Finset V)
    (M : Finset V) (k : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hex : ∃ E : Finset V, E.card ≤ k ∧ ∀ x ∈ M, x ∉ E →
      r * mass p U ≤ prob p U (fun h => x ∈ F h)) :
    ((M.card : ℝ)-k) * r * mass p U ≤ avg p U (fun h => (F h).card) := by
  obtain ⟨E, hk, hE⟩ := hex
  have hcount : (M.card : ℝ)-k ≤ (M \ E).card := by
    apply sub_le_iff_le_add.mpr
    have he : (M ∩ E).card ≤ k := (card_le_card inter_subset_right).trans hk
    exact_mod_cast (show M.card ≤ (M \ E).card + k by
      have := card_sdiff_add_card_inter M E
      omega)
  rw [avg_card p U F univ (fun _ => subset_univ _)]
  calc
    _ ≤ ((M \ E).card : ℝ) * r * mass p U :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount hr) (mass_nn p U)
    _ = ∑ _x ∈ M \ E, r * mass p U := by rw [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ x ∈ M \ E, prob p U (fun h => x ∈ F h) :=
      sum_le_sum fun x hx => hE x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => prob_nn _ _ _)

theorem avg_high (p : Prob V) (U : Finset (Perm V)) (F : Perm V → Finset V)
    (M : Finset V) (hsub : ∀ h, F h ⊆ M) (k : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hex : ∃ E : Finset V, E.card ≤ k ∧ ∀ x ∈ M, x ∉ E →
      prob p U (fun h => x ∈ F h) ≤ r * mass p U) :
    avg p U (fun h => (F h).card) ≤ ((k : ℝ) + M.card * r) * mass p U := by
  obtain ⟨E, hk, hE⟩ := hex
  have hk' : ((M.filter fun x => x ∈ E).card : ℝ) ≤ k := by
    exact Nat.cast_le.mpr ((card_le_card (show M.filter (fun x => x ∈ E) ⊆ E from
      fun _ hx => (mem_filter.mp hx).2)).trans hk)
  rw [avg_card p U F M hsub]
  calc
    _ ≤ ∑ x ∈ M, ((if x ∈ E then mass p U else 0) + r * mass p U) := by
      refine sum_le_sum fun x hx => ?_
      split
      · exact (prob_le _ _ _).trans (le_add_of_nonneg_right (mul_nonneg hr (mass_nn p U)))
      · rename_i he
        rw [zero_add]
        exact hE x hx he
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
        add_mul, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right hk' (mass_nn p U)) le_rfl

theorem avg_witness (p : Prob V) (U : Finset (Perm V)) (f : Perm V → ℕ)
    (r : ℝ) (hu : 0 < mass p U) (ha : avg p U f ≤ r * mass p U) :
    ∃ h ∈ U, p.w h ≠ 0 ∧ (f h : ℝ) ≤ r := by
  have hw : ∃ h ∈ U, 0 < p.w h := by
    by_contra! h
    exact hu.not_ge (sum_nonpos h)
  obtain ⟨a, ha', hpos⟩ := hw
  by_contra! h
  apply ha.not_gt
  unfold avg mass
  rw [mul_comm, sum_mul]
  refine sum_lt_sum (fun b hb => ?_) ⟨a, ha',?_⟩
  · by_cases hz : p.w b = 0
    · simp only [hz, zero_mul, le_refl]
    · exact mul_le_mul_of_nonneg_left (h b hb hz).le (p.nonneg b)
  · exact mul_lt_mul_of_pos_left (h a ha' hpos.ne') hpos

end
end Three

end

end BabaiDiameter

namespace BabaiDiameter

/-!
# Pointwise mixing on nine labels

Use short paths to give every transition weight at least 1/N². After
N such steps each row contains half the uniform measure. The contraction
for two more copies of this law then gives exponentially small error.
-/

namespace Three
open WordBall LowDegree Law Finset Sixteen

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}

lemma card_bound (V : Type*) [Fintype V] (k : ℕ) :
    Fintype.card (Tuple V k) ≤ (Fintype.card V) ^ k := by
  classical
  have hu := Fintype.card_le_of_injective (fun x : Tuple V k => (x : Fin k → V))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
  rwa [Fintype.card_fun, Fintype.card_fin] at hu

lemma radius_bound (n N : ℕ) (hn : 100000000 ≤ n) (hN : N ≤ n ^ 9) :
    2 * (n * 10) * (N * N + N * N) ≤ n ^ 60 := by
  calc
    _ = 40 * n * N * N := by ring
    _ ≤ n * n * n ^ 9 * n ^ 9 := by
      have h : 40 ≤ n := by omega
      gcongr
    _ = n ^ 20 := by ring
    _ ≤ n ^ 60 := Nat.pow_le_pow_right (by omega) (by decide)

lemma error_bound (n K : ℕ) (hn : 100000000 ≤ n) (hK : K ≤ n ^ 9) :
    ((1 / 2 : ℝ) ^ (n * 10) / 2) * K ≤ 1 / 100000 := by
  have hnat : 100000 * K ≤ 2 ^ (n * 10) := by
    calc
      _ ≤ n * n ^ 9 := Nat.mul_le_mul (by omega) hK
      _ = n ^ 10 := by ring
      _ ≤ (2 ^ n) ^ 10 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n)).le _
      _ = _ := (pow_mul 2 n 10).symm
  have hcast : 100000 * (K : ℝ) ≤ 2 ^ (n * 10) := by exact_mod_cast hnat
  rw [one_div_pow]
  field_simp
  linarith only [hcast, Nat.cast_nonneg (α:=ℝ) K]

/-- A single law with pointwise relative error at most 10⁻⁵, also on
shorter tuples. The same estimate therefore applies to inverse images. -/
theorem mix_nine (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S)
    (hn : 100000000 ≤ Fintype.card V) :
    ∃ p : Prob V, p.Supported S ((Fintype.card V) ^ 60) ∧
      ∀ k ≤ 9, ∀ x y : Tuple V k,
        (99999 / 100000 : ℝ) ≤ p.imageMass x y * Fintype.card (Tuple V k) ∧
        p.imageMass x y * Fintype.card (Tuple V k) ≤ (100001 / 100000 : ℝ) := by
  let n := Fintype.card V
  have h9n : 9 ≤ Fintype.card V := by omega
  let N := Fintype.card (Tuple V 9)
  let : Nonempty (Tuple V 9) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  obtain ⟨q, hq, hq'⟩ := pair_law N (nine_reach hs h9n h9 le_rfl)
  obtain ⟨p, hp, hp'⟩ := repeat_law hs q hq hq' N le_rfl
  have hm (x y : Tuple V 9) : 1 / (2 * (N : ℝ)) ≤ p.imageMass x y := by
    refine le_of_eq_of_le ?_ (hp' x y)
    have hn' : 0 < (Fintype.card (Tuple V 9) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    unfold N
    field_simp
  obtain ⟨u, hu, hsupp, _⟩ := Prob.amplify hs (two_steps p h9n hm)
    (by norm_num) (hp.thenP hp) (n * 10) (by unfold n; omega)
  refine ⟨u, fun g hg => ball_mono (radius_bound n N hn (card_bound V 9)) (hsupp g hg),
    fun k hk x y => ?_⟩
  let K := Fintype.card (Tuple V k)
  have hk' : K ≤ n ^ 9 :=
    (card_bound V k).trans (Nat.pow_le_pow_right (by omega) hk)
  have hkpos : 0 < (K : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have herr := (hu.mono hk h9n).event x {y}
  simp only [mem_singleton, card_singleton, Nat.cast_one] at herr
  change |u.imageMass x y - 1 / (K : ℝ)| ≤ _ at herr
  have hb := (mul_le_mul_of_nonneg_right herr hkpos.le).trans (error_bound n K hn hk')
  have hab (r : ℝ) : |r| * (K : ℝ) = |r * K| := by rw [abs_mul, abs_of_pos hkpos]
  rw [hab, sub_mul] at hb
  have hK : (1 / (K : ℝ)) * K = 1 := by field_simp
  rw [hK] at hb
  have hh := abs_le.mp hb
  change (99999 / 100000 : ℝ) ≤ u.imageMass x y * (K : ℝ) ∧
      u.imageMass x y * (K : ℝ) ≤ (100001 / 100000 : ℝ)
  constructor <;> linarith only [hh.1, hh.2]

end Three

end BabaiDiameter

namespace BabaiDiameter

-- Exposure.lean
section

/-! Adding one compatible prescription. The sign d allows images
and preimages to be exposed with the same estimate. -/
namespace Three
open Finset Equiv Law
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {p : Prob V} {A : Finset V} {g : Perm V} {x y : V} {d : Bool}

open scoped Classical in
theorem cell_pos (hp : Good p) (hk : A.card ≤ 9) (d : Bool) (g : Perm V) :
    0 < mass p (cell d A g) := by
  by_contra! h
  have hu := mul_nonpos_of_nonpos_of_nonneg h
    (Nat.cast_nonneg (α:=ℝ) ((Fintype.card V).descFactorial A.card))
  linarith only [hu, (cell_bounds hp hk d g).1]

open scoped Classical in
theorem next_bounds (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card < 9) (hx : x ∉ A) (d : Bool) (g t : Perm V) :
    (999 / 1000 : ℝ) / Fintype.card V * mass p (cell d A g) ≤ mass p (cell d (insert x A) t) ∧
    mass p (cell d (insert x A) t) ≤ (101 / 100 : ℝ) / Fintype.card V * mass p (cell d A g) := by
  let n := Fintype.card V
  let B := mass p (cell d A g)
  let C := mass p (cell d (insert x A) t)
  let r : ℝ := n.descFactorial A.card
  have hr : 0 < r := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by unfold n; omega))
  have hN : 100000000 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by linarith only [hN]
  have hak : (A.card : ℝ) ≤ 9 := by exact_mod_cast hk.le
  have hle : A.card ≤ Fintype.card V := by omega
  obtain ⟨h₁, h₂⟩ := cell_bounds hp hk.le d g
  have h := cell_bounds hp (A:=insert x A) (by rw [card_insert_of_notMem hx]; omega) d t
  rw [card_insert_of_notMem hx, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hle] at h
  change (99999 / 100000 : ℝ) ≤ B * r at h₁
  change B * r ≤ (100001 / 100000 : ℝ) at h₂
  change (99999 / 100000 : ℝ) ≤ C * ((n-A.card) * r) ∧ C * ((n-A.card) * r) ≤
    (100001 / 100000 : ℝ) at h
  have hp' : 0 ≤ C * r := mul_nonneg (mass_nn _ _) hr.le
  have hl := mul_nonneg hp' (Nat.cast_nonneg (α:=ℝ) A.card)
  have hu := mul_le_mul_of_nonneg_left (show (A.card : ℝ) ≤ (n : ℝ) / 1000 by linarith only [hak,
    hN]) hp'
  change (999 / 1000 : ℝ) / n * B ≤ C ∧ C ≤ (101 / 100 : ℝ) / n * B
  constructor
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hn').mpr
    apply (mul_le_mul_iff_left₀ hr).mp
    linarith only [hl, h.1, h₂]
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hn').mpr
    apply (mul_le_mul_iff_left₀ hr).mp
    linarith only [hu, h.2, h₁]

open scoped Classical in
theorem subcell (hx : x ∉ A) (hy : y ∉ A.image g) (d : Bool) :
    ∃ t : Perm V, t x = y ∧ (∀ z ∈ A, t z = g z) ∧
      (cell d A g).filter (fun h => turn d h x = y) = cell d (insert x A) t := by
  let t := swap (g x) y * g
  have ht : t x = y := by simp [t]
  have he (z : V) (hz : z ∈ A) : t z = g z := by
    have hn : g z ≠ y := fun h => hy (mem_image.mpr ⟨z, hz, h⟩)
    exact swap_apply_of_ne_of_ne (g.injective.ne (by rintro rfl; contradiction)) hn
  refine ⟨t, ht, he,?_⟩
  ext h
  simp only [mem_filter, mem_cell, forall_mem_insert]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂.trans ht.symm, fun z hz => (h₁ z hz).trans (he z hz).symm⟩,
    fun ⟨h₁, h₂⟩ => ⟨fun z hz => (h₂ z hz).trans (he z hz), h₁.trans ht⟩⟩

open scoped Classical in
lemma partition (p : Prob V) (U : Finset (Perm V)) (Q : Perm V → Prop)
    (F : Finset V) (d : Bool) (x : V) :
    (∑ y ∈ F, prob p (U.filter (fun h => turn d h x = y)) Q) =
      prob p U (fun h => turn d h x ∈ F ∧ Q h) := by
  unfold prob
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  by_cases he : turn d h x ∈ F <;> simp [he]

open scoped Classical in
theorem upper_event (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card < 9) (hx : x ∉ A) (d : Bool) (g : Perm V)
    (F : Finset V) (Q : Perm V → Prop)
    (hq : ∀ h ∈ cell d A g, Q h → turn d h x ∈ F) :
    prob p (cell d A g) Q ≤
      ((F.card : ℝ) * ((101 / 100 : ℝ) / Fintype.card V)) * mass p (cell d A g) := by
  have he : prob p (cell d A g) Q =
      prob p (cell d A g) (fun h => turn d h x ∈ F ∧ Q h) := by
    refine sum_congr rfl fun h hh => ?_
    by_cases hq' : Q h
    · simp [hq', hq h hh hq']
    · simp [hq']
  rw [he,← partition, mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y _ => (prob_le _ _ _).trans ?_
  by_cases hy : y ∈ A.image g
  · obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    have hz' : (cell d A g).filter (fun h => turn d h x = g z) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro h hh
      obtain ⟨hm, he'⟩ := mem_filter.mp hh
      have hxz := (turn d h).injective (he'.trans ((mem_cell.mp hm) z hz).symm)
      exact hx (hxz.symm ▸ hz)
    rw [hz']
    simpa only [mass, sum_empty] using mul_nonneg
      (show (0 : ℝ) ≤ (101 / 100 : ℝ) / Fintype.card V by positivity) (mass_nn p (cell d A g))
  · obtain ⟨t, _, _, ht⟩ := subcell hx hy d
    rw [ht]
    exact (next_bounds hp hn hk hx d g t).2

open scoped Classical in
theorem expose (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card < 9) (hx : x ∉ A) (d : Bool) (g : Perm V)
    (F : Finset V) (Q : Perm V → Prop)
    {q r : ℝ} (hq : q ≤ ((F \ A.image g).card : ℝ) * ((999 / 1000 : ℝ) / Fintype.card V))
    (hr : 0 ≤ r)
    (step : ∀ y ∈ F, y ∉ A.image g → ∀ t : Perm V, t x = y → (∀ z ∈ A, t z = g z) →
      r * mass p (cell d (insert x A) t) ≤ prob p (cell d (insert x A) t) Q) :
    q * r * mass p (cell d A g) ≤ prob p (cell d A g) Q := by
  let B := F \ A.image g
  let l := (999 / 1000 : ℝ) / Fintype.card V
  have he : prob p (cell d A g) (fun h => turn d h x ∈ B ∧ Q h) ≤ prob p (cell d A g) Q := by
    refine sum_le_sum fun h _ => ?_
    by_cases hq' : Q h
    · by_cases ht : turn d h x ∈ B <;> simp [ht, hq', p.nonneg h]
    · simp [hq']
  refine le_trans ?_ he
  rw [← partition]
  let m := mass p (cell d A g)
  have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hr)
    (mass_nn p (cell d A g))
  refine hle.trans ?_
  rw [show B.card * l * r * m = B.card * (r * (l * m)) by ring,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨hy₁, hy₂⟩ := mem_sdiff.mp hy
  obtain ⟨t, ht, ht', he'⟩ := subcell hx hy₂ d
  rw [he']
  exact (mul_le_mul_of_nonneg_left (next_bounds hp hn hk hx d g t).1 hr).trans
    (step y hy₁ hy₂ t ht ht')

end
end Three

end

-- MultiExpose.lean
section

/-! Expose a set at once to handle repeated neighbours in transpositions. -/
namespace Three
open Finset Equiv Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V} {q r : ℝ}

omit [Fintype V] in
open scoped Classical in
lemma left_after (F A : Finset V) (g : Perm V) :
    F.card ≤ (F \ A.image g).card + A.card := by
  have h := card_sdiff_add_card_inter F (A.image g)
  have hu := card_le_card (show F ∩ A.image g ⊆ A.image g from inter_subset_right)
  rw [card_image_of_injective _ g.injective] at hu
  omega

open scoped Classical in
theorem expose_many (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (d : Bool) (Q : Perm V → Prop) (F : Finset V)
    (hq₀ : 0 ≤ q) (hq : q ≤ ((F.card : ℝ) - 9) * ((999 / 1000 : ℝ) / Fintype.card V))
    (hr : 0 ≤ r) (A D : Finset V) (g : Perm V)
    (hk : A.card + D.card ≤ 9) (hd : Disjoint D A)
    (step : ∀ t : Perm V, (∀ z ∈ A, t z = g z) → (∀ z ∈ D, t z ∈ F) →
      r * mass p (cell d (A ∪ D) t) ≤ prob p (cell d (A ∪ D) t) Q) :
    q ^ D.card * r * mass p (cell d A g) ≤ prob p (cell d A g) Q := by
  induction D using Finset.induction_on generalizing A g with
  | empty =>
    simpa using step g (fun _ _ => rfl) (by simp)
  | @insert x D hx ih =>
    have hx' : x ∉ A := fun he => disjoint_left.mp hd (mem_insert_self _ _) he
    rw [card_insert_of_notMem hx] at hk ⊢
    rw [pow_succ', mul_assoc q]
    have hav := left_after F A g
    have hq' : q ≤ ((F \ A.image g).card : ℝ) * ((999 / 1000 : ℝ) / Fintype.card V) := by
      refine hq.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have hu : (F.card : ℝ) ≤ (F \ A.image g).card + 9 := by
        exact_mod_cast (show F.card ≤ (F \ A.image g).card + 9 by omega)
      linarith only [hu]
    apply expose hp hn (by omega) hx' d g F Q hq' (by positivity)
    intro y hy _ t ht he
    have hd' : Disjoint D (insert x A) := by
      refine disjoint_left.mpr fun z hz hz' => ?_
      rcases mem_insert.mp hz' with rfl | hh
      · contradiction
      · exact disjoint_left.mp hd (mem_insert_of_mem hz) hh
    apply ih (insert x A) t (by rw [card_insert_of_notMem hx']; omega) hd'
    intro u hu hv
    rw [show insert x A ∪ D = A ∪ insert x D by ext; simp]
    apply step u (fun z hz => (hu z (mem_insert_of_mem hz)).trans (he z hz))
    intro z hz
    rcases mem_insert.mp hz with rfl | hh
    · rwa [hu _ (mem_insert_self _ _), ht]
    · exact hv z hh

open scoped Classical in
theorem expose_two (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (d : Bool) (Q : Perm V → Prop) (F : Finset V)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hq : q ≤ ((F.card : ℝ) - 9) * ((999 / 1000 : ℝ) / Fintype.card V))
    (hr : 0 ≤ r) (A D : Finset V) (g : Perm V)
    (hk : A.card ≤ 7) (hD : D.card ≤ 2) (hd : Disjoint D A)
    (step : ∀ t : Perm V, (∀ z ∈ A, t z = g z) → (∀ z ∈ D, t z ∈ F) →
      r * mass p (cell d (A ∪ D) t) ≤ prob p (cell d (A ∪ D) t) Q) :
    q ^ 2 * r * mass p (cell d A g) ≤ prob p (cell d A g) Q := by
  refine le_trans ?_ (expose_many hp hn d Q F hq₀ hq hr A D g (by omega) hd step)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq₀ hq₁ hD) hr) (mass_nn _ _)

end
end Three

end

-- PairEvents.lean
section

/-! Expectations for the intersection and the two adjacency corrections.
Reversing all prescriptions exchanges the two corrections. -/
namespace Three
open Finset Equiv Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V}
    {A : Finset V} {q : ℝ}

omit [Fintype V] in
lemma pair_size (x y : V) : ({x, y} : Finset V).card ≤ 2 :=
  (card_insert_le x {y}).trans (by simp)

theorem avg_inter (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (g a : Perm V) :
    avg p (cell true A g) (fun h => (a.supportFinset ∩ (h * a * h⁻¹).supportFinset).card) ≤
      (4 + (a.supportFinset.card : ℝ) *
        ((a.supportFinset.card : ℝ) * ((101 / 100 : ℝ) / Fintype.card V))) *
      mass p (cell true A g) := by
  have he := avg_high p (cell true A g) (fun h => a.supportFinset ∩ (h * a * h⁻¹).supportFinset)
    a.supportFinset (fun _ => inter_subset_left) 4
    ((a.supportFinset.card : ℝ) * ((101 / 100 : ℝ) / Fintype.card V)) (by positivity)
  push_cast at he
  apply he
  refine ⟨A, hk,?_⟩
  intro x _ hx
  exact upper_event hp hn (by omega) hx true g a.supportFinset _
    (fun h _ he' => (mem_conj a h x).mp (mem_inter.mp he').2)

theorem avg_pair (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (d : Bool) (g a : Perm V) (F : Perm V → Finset V)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hq : q ≤ ((a.supportFinset.card : ℝ) - 20) * ((999 / 1000 : ℝ) / Fintype.card V))
    (hF : ∀ h x, x ∈ a.supportFinset → turn d h x ∈ a.supportFinset →
      turn d h (a x) ∈ a.supportFinset → x ∈ F h) :
    ((a.supportFinset.card : ℝ)-8) * q ^ 2 * mass p (cell d A g) ≤
      avg p (cell d A g) (fun h => (F h).card) := by
  have he := avg_low p (cell d A g) F a.supportFinset 8 (q ^ 2) (by positivity)
  push_cast at he
  apply he
  refine ⟨A ∪ A.image ⇑(a⁻¹), (card_union_le _ _).trans ?_,?_⟩
  · rw [card_image_of_injective _ (a⁻¹).injective]
    omega
  intro x hx he'
  have hd : Disjoint ({x, a x} : Finset V) A := by
    refine disjoint_left.mpr fun z hz hz' => he' ?_
    rcases mem_insert.mp hz with rfl | heq
    · exact mem_union_left _ hz'
    · rw [mem_singleton.mp heq] at hz'
      exact mem_union_right _ (mem_image.mpr ⟨_, hz', a.symm_apply_apply x⟩)
  have hq' : q ≤ ((a.supportFinset.card : ℝ)-9) * ((999 / 1000 : ℝ) / Fintype.card V) :=
    hq.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  rw [← mul_one (q ^ 2)]
  refine expose_two hp hn d _ _ hq₀ hq₁ hq' zero_le_one A _ g
    (by omega) (pair_size _ _) hd ?_
  intro t _ ht
  rw [one_mul]
  apply le_of_eq
  refine (prob_all p ?_).symm
  intro h hh
  have hh' (z : V) (hz : z ∈ ({x, a x} : Finset V)) : turn d h z ∈ a.supportFinset := by
    rw [mem_cell.mp hh z (mem_union_right _ hz)]
    exact ht z hz
  exact hF h x hx (hh' _ (by simp)) (hh' _ (by simp))

theorem avg_hits (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (g a : Perm V) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hq : q ≤ ((a.supportFinset.card : ℝ) - 20) * ((999 / 1000 : ℝ) / Fintype.card V)) :
    let U := cell false A g
    let B := ((a.supportFinset.card : ℝ)-8) * q ^ 2 * mass p U
    B ≤ avg p U (fun h => (hits a (h * a * h⁻¹).supportFinset).card) ∧
    B ≤ avg p U (fun h => (hits (h * a * h⁻¹) a.supportFinset).card) := by
  dsimp only
  constructor
  · rw [cell_flip]
    have hh : (A.image g).card ≤ 4 := card_image_le.trans hk
    exact avg_pair hp hn hh true g⁻¹ a (fun h => hits a (h * a * h⁻¹).supportFinset) hq₀ hq₁ hq
      (fun h x hx h₁ h₂ => mem_filter.mpr ⟨hx, (mem_conj a h x).mpr h₁,
        (mem_conj a h (a x)).mpr h₂⟩)
  · simp only [hits_conj]
    exact avg_pair hp hn hk false g a
      (fun h => a.supportFinset.filter fun x => h x ∈ a.supportFinset ∧ h (a x) ∈ a.supportFinset)
      hq₀ hq₁ hq (fun _ _ hx h₁ h₂ => mem_filter.mpr ⟨hx, h₁, h₂⟩)

end
end Three

end

-- Neighbours.lean
section

/-! Probability of an isolated point. We expose one preimage, up to two
more preimages, then up to two images. No independence is assumed. -/
namespace Three
open Finset Equiv Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V}
  {A B : Finset V} {a t : Perm V} {x z : V} {q f : ℝ}

/-- The fringe given by `A ∪ A.image a ∪ A.image ⇑(a⁻¹)`. -/
def fringe (a : Perm V) (A : Finset V) := A ∪ A.image a ∪ A.image ⇑(a⁻¹)

omit [Fintype V] in
theorem fringe_size (a : Perm V) (ha : A.card ≤ 4) : (fringe a A).card ≤ 12 := by
  unfold fringe
  refine (card_union_le _ _).trans ?_
  have hh := card_union_le A (A.image a)
  rw [card_image_of_injective _ a.injective] at hh
  rw [card_image_of_injective _ (a⁻¹).injective]
  omega

omit [Fintype V] in
theorem away (h : x ∉ fringe a A) : x ∉ A ∧ Disjoint (near a x) A := by
  refine ⟨fun hx => h (mem_union_left _ (mem_union_left _ hx)),?_⟩
  refine disjoint_left.mpr fun y hy hy' => h ?_
  rcases mem_insert.mp hy with rfl | hy
  · exact mem_union_right _ (mem_image.mpr ⟨_, hy', a.symm_apply_apply x⟩)
  · rw [mem_singleton.mp hy] at hy'
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_, hy', a.apply_symm_apply x⟩))

lemma neighbours (hx : x ∈ a.supportFinset) :
    x ∉ near a x ∧ near a x ⊆ a.supportFinset := by
  have h := Perm.mem_supportFinset_iff.mp hx
  constructor
  · intro hx'
    rcases mem_insert.mp hx' with he | he
    · exact h he.symm
    · exact h ((congrArg a (mem_singleton.mp he)).trans (a.apply_symm_apply _))
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact Perm.apply_mem_supportFinset.mpr hx
    · rw [mem_singleton.mp hz,← Perm.apply_mem_supportFinset (f:=a),
        show a (a⁻¹ x) = x from a.apply_symm_apply x]
      exact hx

lemma cell_back (B : Finset V) (t : Perm V) :
    cell true B t = cell false (B.image t) t⁻¹ := by
  rw [cell_flip, inv_inv]
  have hh : (B.image t).image ⇑(t⁻¹) = B := by
    rw [image_image]
    rw [show (⇑(t⁻¹) ∘ ⇑t) = id from funext t.symm_apply_apply, image_id]
  rw [hh]

/-- After the preimages have been chosen, reverse the prescriptions
and expose the images of the neighbours of z. -/
lemma last_exposure (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hx : x ∈ a.supportFinset) (hz : z ∈ a.supportFinset)
    (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1)
    (hf : f ≤ (((univ \ a.supportFinset).card : ℝ) - 9) * ((999 / 1000 : ℝ) / Fintype.card V))
    (hk : B.card ≤ 7) (hxb : x ∈ B) (ht : t x = z)
    (hb : near a x ⊆ B) (hfix : ∀ y ∈ near a x, t y ∉ a.supportFinset)
    (hd : Disjoint (near a z) (B.image t)) :
    f ^ 2 * mass p (cell true B t) ≤
      prob p (cell true B t) (fun h => x ∈ iso a (h * a * h⁻¹)) := by
  rw [cell_back,← mul_one (f ^ 2)]
  refine expose_two hp hn false _ _ hf₀ hf₁ hf zero_le_one _ (near a z) _
    (card_image_le.trans hk) (pair_size _ _) hd ?_
  intro u hu he
  rw [one_mul]
  apply le_of_eq
  refine (prob_all p ?_).symm
  intro h hh
  have hh' : h ∈ cell true B t := by
    rw [cell_back]
    refine mem_cell.mpr fun y hy => ?_
    exact (mem_cell.mp hh y (mem_union_left _ hy)).trans (hu y hy)
  refine iso_of a h x z hx hz ((mem_cell.mp hh' x hxb).trans ht) ?_ ?_
  · intro y hy
    change turn true h y ∉ a.supportFinset
    rw [mem_cell.mp hh' y (hb hy)]
    exact hfix y hy
  · intro y hy
    change turn false h y ∉ a.supportFinset
    rw [mem_cell.mp hh y (mem_union_right _ hy)]
    exact (mem_sdiff.mp (he y hy)).2

lemma middle_exposure (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hx : x ∈ a.supportFinset) (hz : z ∈ a.supportFinset)
    (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1)
    (hf : f ≤ (((univ \ a.supportFinset).card : ℝ) - 9) * ((999 / 1000 : ℝ) / Fintype.card V))
    (hk : A.card ≤ 4) (ht : t x = z)
    (hd : Disjoint (near a x) A) (hd' : Disjoint (near a z) (A.image t)) :
    f ^ 2 * f ^ 2 * mass p (cell true (insert x A) t) ≤
      prob p (cell true (insert x A) t) (fun h => x ∈ iso a (h * a * h⁻¹)) := by
  have ha : (insert x A).card ≤ 5 := (card_insert_le x A).trans (by omega)
  have he : Disjoint (near a x) (insert x A) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    rcases mem_insert.mp hy' with rfl | h
    · exact (neighbours hx).1 hy
    · exact disjoint_left.mp hd hy h
  refine expose_two hp hn true _ _ hf₀ hf₁ hf (sq_nonneg f) _ (near a x) _
    (by omega) (pair_size _ _) he ?_
  intro u hu hfix
  have hu' : u x = z := (hu x (mem_insert_self _ _)).trans ht
  have hcard : (insert x A ∪ near a x).card ≤ 7 :=
    (card_union_le _ _).trans (Nat.add_le_add ha (pair_size _ _))
  refine last_exposure hp hn hx hz hf₀ hf₁ hf hcard (mem_union_left _ (mem_insert_self _ _))
    hu' (fun _ hy => mem_union_right _ hy)
    (fun y hy => (mem_sdiff.mp (hfix y hy)).2) ?_
  refine disjoint_left.mpr fun y hy hy' => ?_
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hy'
  rcases mem_union.mp hw with hw | hw
  · rcases mem_insert.mp hw with rfl | hw
    · exact (neighbours hz).1 (hu' ▸ hy)
    · exact disjoint_left.mp hd' hy (mem_image.mpr ⟨w, hw, (hu w (mem_insert_of_mem hw)).symm⟩)
  · exact (mem_sdiff.mp (hfix w hw)).2 ((neighbours hz).2 hy)

end
end Three

end

-- Isolated.lean
section

/-! Up to twelve choices of x meet one of the original prescriptions
or an immediate neighbour. Every remaining x has the same lower bound. -/
namespace Three
open Finset Equiv Law

variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V}
    {A : Finset V} {q f : ℝ}

theorem avg_isolated (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (g a : Perm V) (hq₀ : 0 ≤ q)
    (hq : q ≤ ((a.supportFinset.card : ℝ) - 20) * ((999 / 1000 : ℝ) / Fintype.card V))
    (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1)
    (hf : f ≤ ((Fintype.card V : ℝ) - a.supportFinset.card - 10) *
      ((999 / 1000 : ℝ) / Fintype.card V)) :
    ((a.supportFinset.card : ℝ)-12) * (q * (f ^ 2 * f ^ 2)) * mass p (cell true A g) ≤
      avg p (cell true A g) (fun h => (iso a (h * a * h⁻¹)).card) := by
  have hf' : f ≤ (((univ \ a.supportFinset).card : ℝ)-9) * ((999 / 1000 : ℝ) / Fintype.card V) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Nat.cast_sub (card_le_univ _)]
    exact hf.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have he := avg_low p (cell true A g) (fun h => iso a (h * a * h⁻¹))
    a.supportFinset 12 (q * (f ^ 2 * f ^ 2)) (by positivity)
  push_cast at he
  apply he
  refine ⟨fringe a A, fringe_size a hk,?_⟩
  intro x hx hex
  obtain ⟨hxa, hd⟩ := away hex
  let E := fringe a (A.image g)
  let F := a.supportFinset \ E
  have hE : E.card ≤ 12 := fringe_size a (card_image_le.trans hk)
  have h1 : a.supportFinset.card ≤ F.card + E.card := by
    have h := card_sdiff_add_card_inter a.supportFinset E
    have hu := card_le_card (show a.supportFinset ∩ E ⊆ E from inter_subset_right)
    unfold F
    omega
  have h2 := left_after F A g
  have hav : q ≤ ((F \ A.image g).card : ℝ) * ((999 / 1000 : ℝ) / Fintype.card V) := by
    have hc : (a.supportFinset.card : ℝ) ≤ (F \ A.image g).card + 20 := by
      exact_mod_cast (show a.supportFinset.card ≤ (F \ A.image g).card + 20 by omega)
    exact hq.trans (mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity))
  refine expose hp hn (by omega) hxa true g F _ hav (by positivity) ?_
  intro z hz _ t ht he'
  obtain ⟨hz', hzE⟩ := mem_sdiff.mp hz
  refine middle_exposure hp hn hx hz' hf₀ hf₁ hf' hk ht hd ?_
  rw [show A.image t = A.image g from image_congr he']
  exact (away hzE).2

end Three

end

-- Rates.lean
section

/-! The quadratic support estimate, including all losses from the
prescribed images. The tangent to the negative quadratic at q = 1/2
gives a linear upper bound throughout the required range. -/
namespace Three

theorem rates (n m : ℕ) (hn : 10 ^ 16 ≤ n) (hm : 1000000 < m) (hc : 100 * m ≤ 51 * n) :
    let δ := (m : ℝ) / n
    let q := (99 / 100 : ℝ) * δ
    let f : ℝ := 48 / 100
    (0 ≤ q ∧ q ≤ 1) ∧
    q ≤ ((m : ℝ)-20) * ((999 / 1000 : ℝ) / n) ∧
    f ≤ ((n : ℝ)-m-10) * ((999 / 1000 : ℝ) / n) ∧
    3 * (4 + (m : ℝ) * ((m : ℝ) * ((101 / 100 : ℝ) / n))) - 2 * ((m : ℝ)-8) * q ^ 2 -
      3 * ((m : ℝ)-12) * (q * (f ^ 2 * f ^ 2)) ≤ (98 / 100 : ℝ) * m := by
  intro δ q f
  have hn' : (10 : ℝ) ^ 16 ≤ n := by exact_mod_cast hn
  have hm' : (1000000 : ℝ) < m := by exact_mod_cast hm
  have hc' : 100 * (m : ℝ) ≤ 51 * n := by exact_mod_cast hc
  have hp : 0 < (n : ℝ) := by linarith only [hn']
  have hd : δ ≤ 51 / 100 := by
    apply (div_le_iff₀ hp).mpr
    linarith only [hc']
  have hq : 0 ≤ q := by unfold q δ; positivity
  have hq' : q ≤ 1 := by unfold q; linarith only [hd]
  refine ⟨⟨hq, hq'⟩,?_,?_,?_⟩
  · unfold q δ
    rw [← mul_div_assoc,← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hp).mpr (by linarith only [hm'])
  · unfold f
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hp).mpr
    linarith only [hn', hc']
  · have gain : 3 * (101 / 100) * δ - 2 * q ^ 2 - 3 * q * (f ^ 2 * f ^ 2) ≤ 97 / 100 := by
      have ht := sq_nonneg (q-1 / 2)
      unfold q at ht ⊢
      unfold f
      linarith only [hd, ht]
    have loss : 12 + 16 * q ^ 2 + 36 * q * (f ^ 2 * f ^ 2) ≤ 64 := by
      have hq2 := mul_le_mul_of_nonneg_left hq' hq
      unfold f
      linarith only [hq', hq2]
    have he : (m : ℝ) * ((101 / 100 : ℝ) / n) = (101 / 100) * δ := by unfold δ; ring
    rw [he]
    calc
      _ = (m : ℝ) * (3 * (101 / 100) * δ - 2 * q ^ 2 - 3 * q * (f ^ 2 * f ^ 2)) +
          (12 + 16 * q ^ 2 + 36 * q * (f ^ 2 * f ^ 2)) := by ring
      _ ≤ (m : ℝ) * (97 / 100) + 64 := add_le_add
        (mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg m)) loss
      _ ≤ _ := by linarith only [hm']

theorem tiny (n m : ℕ) (hn : 10 ^ 16 ≤ n) (hm : m ≤ 1000000) :
    (m : ℝ) * ((m : ℝ) * ((101 / 100 : ℝ) / n)) < 1 := by
  have hn' : (10 : ℝ) ^ 16 ≤ n := by exact_mod_cast hn
  have hm' : (m : ℝ) ≤ 1000000 := by exact_mod_cast hm
  have hp : 0 < (n : ℝ) := by linarith only [hn']
  rw [← mul_div_assoc,← mul_div_assoc]
  apply (div_lt_iff₀ hp).mpr
  linarith only [hn', pow_le_pow_left₀ (Nat.cast_nonneg m) hm' 2]

end Three

end

-- MeanCube.lean
section

/-! The support estimate after fixing any four images, with explicit
constants. The event of agreeing on those images has positive mass. -/
namespace Three
open Finset Equiv Law
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V} {A : Finset V}

theorem avg_cube_bound (p : Prob V) (U : Finset (Perm V)) (a : Perm V) :
    avg p U (fun h => ((comm a (h * a * h⁻¹)) ^ 3).supportFinset.card) +
      avg p U (fun h => (hits a (h * a * h⁻¹).supportFinset).card) +
      avg p U (fun h => (hits (h * a * h⁻¹) a.supportFinset).card) +
      3 * avg p U (fun h => (iso a (h * a * h⁻¹)).card) ≤
      3 * avg p U (fun h => (a.supportFinset ∩ (h * a * h⁻¹).supportFinset).card) := by
  unfold avg
  rw [mul_sum, mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  have he := Nat.cast_le (α:=ℝ) |>.mpr (cube_bound a (h * a * h⁻¹))
  push_cast at he
  linarith only [mul_le_mul_of_nonneg_left he (p.nonneg h)]

theorem mean_cube (hp : Good p) (hn : 10 ^ 16 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (g a : Perm V)
    (hm : 1000000 < a.supportFinset.card) (hc : 100 * a.supportFinset.card ≤ 51 * Fintype.card V) :
    avg p (cell false A g) (fun h => ((comm a (h * a * h⁻¹)) ^ 3).supportFinset.card) ≤
      (98 / 100 : ℝ) * a.supportFinset.card * mass p (cell false A g) := by
  have hn' : 100000000 ≤ Fintype.card V := by omega
  obtain ⟨⟨hq₀, hq₁⟩, hq, hf, hnum⟩ := rates _ _ hn hm hc
  have hk' : (A.image g).card ≤ 4 := card_image_le.trans hk
  have hI := avg_inter hp hn' hk' g⁻¹ a
  obtain ⟨h₁, h₂⟩ := avg_hits hp hn' hk g a hq₀ hq₁ hq
  have h₃ := avg_isolated hp hn' hk' g⁻¹ a hq₀ hq
    (by norm_num : (0 : ℝ) ≤ 48 / 100) (by norm_num) hf
  rw [← cell_flip] at hI h₃
  have hnum' := mul_le_mul_of_nonneg_right hnum (mass_nn p (cell false A g))
  linarith only [avg_cube_bound p (cell false A g) a, hI, h₁, h₂, h₃, hnum']

end Three

end

-- TinyCycle.lean
section

/-! Once the support is small, prescribe one fixed point of h inside it.
With positive probability the conjugate meets the original support only
there. The commutator itself is then a three-cycle. -/
namespace Three
open Finset Equiv Law WordBall Sixteen
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}

lemma avoid_rest (p : Prob V) (hp : Good p) (hn : 10 ^ 16 ≤ Fintype.card V)
    (M : Finset V) (hm : M.card ≤ 1000000) (x : V) :
    ∃ h : Perm V, p.w h ≠ 0 ∧ h x = x ∧ ∀ y ∈ M, h y ∈ M → y = x := by
  let U := cell false {x} (1 : Perm V)
  let F (h : Perm V) := M.filter fun y => y ≠ x ∧ h y ∈ M
  let r := (M.card : ℝ) * ((101 / 100 : ℝ) / Fintype.card V)
  have hu : 0 < mass p U := cell_pos hp (by simp : ({x} : Finset V).card ≤ 9) false 1
  have hb : avg p U (fun h => (F h).card) ≤ ((M.card : ℝ) * r) * mass p U := by
    have he (y : V) (_ : y ∈ M) (_ : y ∉ (∅ : Finset V)) :
        prob p U (fun h => y ∈ F h) ≤ r * mass p U := by
      by_cases hy : y = x
      · have hz : prob p U (fun h => y ∈ F h) = 0 := by simp [prob, F, hy]
        rw [hz]
        exact mul_nonneg (by unfold r; positivity) hu.le
      apply upper_event hp (by omega) (by simp : ({x} : Finset V).card < 9)
        (by simpa using hy : y ∉ ({x} : Finset V)) false 1 M
      exact fun _ _ hh => (mem_filter.mp hh).2.2
    simpa only [Nat.cast_zero, zero_add] using avg_high p U F M
      (fun h => filter_subset _ M) 0 r (by unfold r; positivity) ⟨∅, le_rfl, he⟩
  obtain ⟨h, hh, hp', hc⟩ := avg_witness p U _ _ hu hb
  have hz : (F h).card = 0 := by
    have ht : (F h).card < 1 := by exact_mod_cast hc.trans_lt (tiny _ _ hn hm)
    omega
  refine ⟨h, hp', mem_cell.mp hh x (mem_singleton_self _),?_⟩
  intro y hy hy'
  by_contra hne
  exact (card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hne, hy'⟩⟩ : 0 < (F h).card).ne' hz

theorem last_cycle (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S) (hn : 10 ^ 16 ≤ Fintype.card V)
    (W : ℕ) (a : Perm V) (ha : a ∈ ball S W) (hne : a ≠ 1) (hm : a.supportFinset.card ≤ 1000000) :
    ∃ b ∈ ball S (12 * (W + (Fintype.card V) ^ 60)), b.IsThreeCycle := by
  obtain ⟨x, hx⟩ :=
    card_pos.mp (lt_trans Nat.zero_lt_one (Perm.one_lt_card_supportFinset_of_ne_one hne))
  obtain ⟨p, hsupp, hp⟩ := mix_nine hs h9 (by omega)
  obtain ⟨h, hw, hx', havoid⟩ := avoid_rest p hp hn a.supportFinset hm x
  refine ⟨_, (word_cost hs ha (hsupp h hw)).1, single_cycle _ _ (card_eq_one.mpr ⟨x,?_⟩)⟩
  ext z
  rw [mem_singleton, mem_inter, mem_conj]
  constructor
  · intro hz
    have he := havoid (h⁻¹ z) hz.2 (by simpa using hz.1)
    calc
      z = h (h⁻¹ z) := (h.apply_symm_apply z).symm
      _ = x := by rw [he, hx']
  · intro hz
    subst z
    have he : h⁻¹ x = x := by simpa only [hx'] using (show h⁻¹ (h x) = x from h.symm_apply_apply x)
    exact ⟨hx, by rwa [he]⟩

end Three

end

-- ThreeCycles.lean
section

/-! A short three-cycle supplies all three-cycles by transporting its support.
To bound the number of factors, remove two transpositions at a time.
Each transposition fixes a point and makes the support strictly smaller. -/
namespace Three
open WordBall Sixteen Finset Equiv Equiv.Perm LowDegree
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ}

lemma transfer_cycle (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S) (hn : 9 ≤ Fintype.card V)
    (a : Perm V) (ha : a ∈ ball S W) (h3 : a.IsThreeCycle)
    (g : Perm V) (hg : g.IsThreeCycle) :
    g ∈ ball S (W + 2 * (Fintype.card V) ^ 3) := by
  have hc : IsConj a g := isConj_iff_cycleType_eq.mpr (h3.cycleType.trans hg.cycleType.symm)
  obtain ⟨π, rfl⟩ := isConj_iff.mp hc
  let e := (Fintype.equivFinOfCardEq (α:= ↥a.supportFinset)
    (by rw [Fintype.card_coe, h3.card_supportFinset] : Fintype.card ↥a.supportFinset = 3)).symm
  let x : Tuple V 3 := e.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨b, hb, hbx⟩ := nine_reach hs hn h9 (by decide : 3 ≤ 9) x (onTuple 3 π x)
  have hdis : a.Disjoint (π⁻¹ * b) := by
    apply disjoint_iff_disjoint_supportFinset.mpr
    apply Finset.disjoint_left.mpr
    intro y hy h
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
    have he : b (x i) = π (x i) := DFunLike.congr_fun hbx i
    have hx : x i = y := congrArg Subtype.val hi
    rw [hx] at he
    exact (mem_supportFinset_iff.mp h) (by simp [he])
  have ht : b * a * b⁻¹ = π * a * π⁻¹ := by
    have he := congrArg (fun f : Perm V => π * f * b⁻¹) hdis.commute.eq
    simpa only [mul_assoc, inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_cancel_left]
      using he.symm
  have hcard : Fintype.card (Tuple V 3) ≤ Fintype.card V ^ 3 := by
    have hu := Fintype.card_le_of_injective (fun x : Tuple V 3 => (x : Fin 3 → V))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    rwa [Fintype.card_fun, Fintype.card_fin] at hu
  rw [← ht]
  exact ball_mono (by omega) (WordBall.mul_mem (WordBall.mul_mem hb ha) (WordBall.inv_mem hs hb))

lemma pair_swaps (hc : ∀ g : Perm V, g.IsThreeCycle → g ∈ ball S W)
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) :
    swap a b * swap c d ∈ ball S (W + W) := by
  have hsame {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) :
      swap x y * swap x z ∈ ball S W := by
    by_cases hyz : y = z
    · subst z
      simpa using WordBall.one_mem S W
    exact hc _ (isThreeCycle_swap_mul_swap_same hxy hxz hyz)
  by_cases hac : a = c
  · subst c
    exact ball_mono (by omega) (hsame hab hcd)
  have heq : swap a b * swap c d = swap a b * swap a c * (swap c a * swap c d) := by
    simp [swap_comm c a, mul_assoc]
  rw [heq]
  exact WordBall.mul_mem (hsame hab hac) (hsame (Ne.symm hac) hcd)

/-- Removing the two transpositions also pays for the two three-cycles. -/
lemma even_ball (hc : ∀ g : Perm V, g.IsThreeCycle → g ∈ ball S W)
    (g : Perm V) (he : g ∈ alternatingGroup V) : g ∈ ball S (g.supportFinset.card * W) := by
  by_cases ho : g = 1
  · subst g
    exact WordBall.one_mem _ _
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one
    (one_lt_card_supportFinset_of_ne_one ho))
  have hnx : x ≠ g x := (mem_supportFinset_iff.mp hx).symm
  let b := swap x (g x) * g
  have hb : b.supportFinset.card < g.supportFinset.card := card_supportFinset_swap_mul hnx.symm
  have hob : b ≠ 1 := by
    intro h
    have hs := congrArg sign h
    rw [show b = swap x (g x) * g from rfl, map_mul, sign_swap hnx,
      mem_alternatingGroup.mp he, map_one, mul_one] at hs
    exact (by decide : (-1 : ℤˣ) ≠ 1) hs
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one
    (one_lt_card_supportFinset_of_ne_one hob))
  have hny : y ≠ b y := (mem_supportFinset_iff.mp hy).symm
  let c := swap y (b y) * b
  have hcs : c.supportFinset.card < b.supportFinset.card := card_supportFinset_swap_mul hny.symm
  have hce : c ∈ alternatingGroup V := by
    change swap y (b y) * (swap x (g x) * g) ∈ alternatingGroup V
    rw [← mul_assoc]
    exact (alternatingGroup V).mul_mem (mul_mem_alternatingGroup_of_isSwap
      ⟨_, _, hny, rfl⟩ ⟨_, _, hnx, rfl⟩) he
  have hrec := even_ball hc c hce
  have hp := WordBall.mul_mem (pair_swaps hc hnx hny) hrec
  rw [show swap x (g x) * swap y (b y) * c = g by
    dsimp only [c, b]; simp [mul_assoc]] at hp
  apply ball_mono _ hp
  have hl : 2 + c.supportFinset.card ≤ g.supportFinset.card := by omega
  simpa only [Nat.add_mul, two_mul] using Nat.mul_le_mul_right W hl
termination_by g.supportFinset.card
decreasing_by exact hcs.trans hb

theorem cover_from_cycle (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (h9 : Nine S) (hn : 9 ≤ Fintype.card V)
    (a : Perm V) (ha : a ∈ ball S W) (h3 : a.IsThreeCycle) :
    ∀ g ∈ alternatingGroup V, g ∈ ball S ((Fintype.card V) ^ 2 * (W + 2 * (Fintype.card V) ^ 3))
      := by
  intro g hg
  have hgc := even_ball (transfer_cycle hs h9 hn a ha h3) g hg
  refine ball_mono (Nat.mul_le_mul_right _ ((card_le_univ g.supportFinset).trans ?_)) hgc
  rw [sq]
  exact Nat.le_mul_of_pos_right _ (by omega)

end Three

end

-- IterateSupport.lean
section

/-!
Each commutator step replaces the radius W by 12(W+n^60). To account
for the additive cost n^60 we track W+n^60, which grows by at most 13.
The factor m^256 in the induction bound absorbs this increase.
-/
namespace Three
open WordBall Sixteen Equiv Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}

lemma shrink_cost (W A m k : ℕ) (hk : 100 * k ≤ 98 * m) :
    12 * (12 * (W + A) + A) * k ^ 256 ≤ 12 * (W + A) * m ^ 256 := by
  have hu : 13 * k ^ 256 ≤ m ^ 256 := by
    have h := Nat.pow_le_pow_left hk 256
    rw [mul_pow, mul_pow] at h
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (100 : ℕ) ^ 256)
    rw [mul_left_comm]
    refine (Nat.mul_le_mul_left 13 h).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide : 13 * 98 ^ 256 ≤ 100 ^ 256)
  calc
    _ ≤ 12 * (13 * (W + A)) * k ^ 256 := Nat.mul_le_mul_right _ (by omega)
    _ = 12 * (W + A) * (13 * k ^ 256) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hu

lemma final_cost (n W m : ℕ) (hn : 10 ^ 16 ≤ n) (hw : 1 ≤ W) (hm : m ≤ n) :
    n ^ 2 * (12 * (W + n ^ 60) * m ^ 256 + 2 * n ^ 3) ≤ W * n ^ 400 := by
  have hn1 : 1 ≤ n := by omega
  have h0 : W + n ^ 60 ≤ 2 * (W * n ^ 60) := by
    have h1 := Nat.le_mul_of_pos_right W (one_le_pow₀ hn1 : 1 ≤ n ^ 60)
    have h2 := Nat.le_mul_of_pos_left (n ^ 60) hw
    omega
  have h1 : n ^ 3 ≤ W * n ^ 60 * n ^ 256 := by
    have he := Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 3 ≤ 60)
    exact he.trans ((Nat.le_mul_of_pos_left _ hw).trans
      (Nat.le_mul_of_pos_right _ (one_le_pow₀ hn1)))
  have h2 : 26 ≤ n ^ 82 := by
    exact (show 26 ≤ n by omega).trans (by
      simpa using Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 1 ≤ 82))
  calc
    _ ≤ n ^ 2 * (12 * (2 * (W * n ^ 60)) * n ^ 256 + 2 * (W * n ^ 60 * n ^ 256)) := by gcongr
    _ = (W * n ^ 318) * 26 := by ring
    _ ≤ (W * n ^ 318) * n ^ 82 := Nat.mul_le_mul_left _ h2
    _ = _ := by rw [mul_assoc,← pow_add]

theorem iterate_support (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S)
    (hn : 10 ^ 16 ≤ Fintype.card V)
    (step : ∀ (W : ℕ) (a : Perm V), a ∈ ball S W →
      1000000 < a.supportFinset.card → 100 * a.supportFinset.card ≤ 51 * Fintype.card V →
      ∃ b ∈ ball S (12 * (W + (Fintype.card V) ^ 60)), b ≠ 1 ∧
        100 * b.supportFinset.card ≤ 98 * a.supportFinset.card)
    (last : ∀ (W : ℕ) (a : Perm V), a ∈ ball S W → a ≠ 1 → a.supportFinset.card ≤ 1000000 →
      ∃ b ∈ ball S (12 * (W + (Fintype.card V) ^ 60)), b.IsThreeCycle)
    (W : ℕ) (hw : 1 ≤ W) (a : Perm V) (ha : a ∈ ball S W)
    (hne : a ≠ 1) (hc : 100 * a.supportFinset.card ≤ 51 * Fintype.card V) :
    ∀ g ∈ alternatingGroup V, g ∈ ball S (W * (Fintype.card V) ^ 400) := by
  let n := Fintype.card V
  have reduce (m : ℕ) (R : ℕ) (b : Perm V) (hb : b ∈ ball S R)
      (he : b ≠ 1) (hl : b.supportFinset.card = m) (hu : 100 * m ≤ 51 * n) :
      ∃ t ∈ ball S (12 * (R + n ^ 60) * m ^ 256), t.IsThreeCycle := by
    induction m using Nat.strong_induction_on generalizing R b
    rename_i m ih
    by_cases hsmall : m ≤ 1000000
    · obtain ⟨t, ht, ht3⟩ := last R b hb he (hl.le.trans hsmall)
      have hm : 1 ≤ m := by
        have h := Perm.one_lt_card_supportFinset_of_ne_one he
        omega
      exact ⟨t, ball_mono (Nat.le_mul_of_pos_right _ (one_le_pow₀ hm)) ht, ht3⟩
    · obtain ⟨u, hU, hu', hsu⟩ := step R b hb (by omega) (by rw [hl]; exact hu)
      rw [hl] at hsu
      obtain ⟨t, ht, ht3⟩ := ih u.supportFinset.card (by omega) _ u hU hu' rfl (by omega)
      exact ⟨t, ball_mono (shrink_cost R (n ^ 60) m _ hsu) ht, ht3⟩
  obtain ⟨t, ht, ht3⟩ := reduce _ W a ha hne rfl hc
  intro g hg
  have hcov := cover_from_cycle hs h9 (by omega) t ht ht3 g hg
  exact ball_mono (final_cost (Fintype.card V) W _ hn hw (card_le_univ a.supportFinset)) hcov

end Three

end

-- PropositionThree.lean
section

/-!
# Proposition 3. A short word of small support

The four prescribed images keep the cube of the commutator nontrivial.
The estimate for its support is uniform in the choice of prescriptions.
Iteration reduces to a single intersection and hence a three-cycle.
-/

namespace Three
open Finset Equiv Law WordBall Sixteen
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}

/-- The conjugator itself is short. Its commutator cube moves at least
one point and at most 98 percent of the support of a. -/
theorem shrinking_conjugator (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (h9 : Nine S) (hn : 10 ^ 16 ≤ Fintype.card V) (a : Perm V)
    (hm : 1000000 < a.supportFinset.card) (hc : 100 * a.supportFinset.card ≤ 51 * Fintype.card V) :
    ∃ h ∈ ball S ((Fintype.card V) ^ 60),
      (comm a (h * a * h⁻¹)) ^ 3 ≠ 1 ∧
      100 * ((comm a (h * a * h⁻¹)) ^ 3).supportFinset.card ≤ 98 * a.supportFinset.card := by
  obtain ⟨p, hpS, hp⟩ := mix_nine hs h9 (by omega)
  obtain ⟨A, g, hA, hkeep⟩ := pin_nontrivial a (by omega) hc
  have hu := cell_pos (p:=p) hp (A:=A) (by omega) false g
  obtain ⟨h, hh, hp', hsize⟩ := avg_witness p _ _ _ hu (mean_cube hp hn hA g a hm hc)
  refine ⟨h, hpS h hp', hkeep h (mem_cell.mp hh),?_⟩
  exact_mod_cast (show 100 * (((comm a (h * a * h⁻¹)) ^ 3).supportFinset.card : ℝ) ≤
    98 * (a.supportFinset.card : ℝ) by linarith only [hsize])

theorem reduce_support (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S)
    (hn : 10 ^ 16 ≤ Fintype.card V) (W : ℕ) (a : Perm V) (ha : a ∈ ball S W)
    (hm : 1000000 < a.supportFinset.card) (hc : 100 * a.supportFinset.card ≤ 51 * Fintype.card V) :
    ∃ b ∈ ball S (12 * (W + (Fintype.card V) ^ 60)), b ≠ 1 ∧
      100 * b.supportFinset.card ≤ 98 * a.supportFinset.card := by
  obtain ⟨h, hh, hne, hsize⟩ := shrinking_conjugator hs h9 hn a hm hc
  exact ⟨_, (word_cost hs ha hh).2, hne, hsize⟩

end Three

namespace WordBall
open Sixteen Three Finset Equiv
universe u

theorem proposition_three {V : Type u} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S)
    (hn : 10 ^ 16 ≤ Fintype.card V) (W : ℕ) (hw : 1 ≤ W)
    (a : Perm V) (ha : a ∈ ball S W) (hne : a ≠ 1)
    (hc : 100 * a.supportFinset.card ≤ 51 * Fintype.card V) :
    ∀ g ∈ alternatingGroup V, g ∈ ball S (W * (Fintype.card V) ^ 400) :=
  iterate_support hs h9 hn (reduce_support hs h9 hn) (last_cycle hs h9 hn)
    W hw a ha hne hc

end WordBall

end

-- FiveDefs.lean
section

/-! Common notation for expansion and the separation lemma. -/
namespace Five
open Finset WordBall LowDegree Law _root_.BabaiDiameter.Complement
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k j : ℕ}

/-- The bit given by `if x ∈ E then 1 else 0`. -/
def bit {X : Type*} [DecidableEq X] (E : Finset X) (x : X) : ℝ :=
  if x ∈ E then 1 else 0

/-- The sum over `x` of `|bit E x - bit E (onTuple k g x)|`. -/
def changeSum (E : Finset (Tuple V k)) (g : Equiv.Perm V) : ℝ :=
  ∑ x, |bit E x - bit E (onTuple k g x)|

/-- The boundary given by `p.E (changeSum E)`. -/
def boundary (p : Prob V) (E : Finset (Tuple V k)) : ℝ := p.E (changeSum E)

/--
The uniform condition `∀ x y : Tuple V k, |(Fintype.card (Tuple V k) : ℝ) * p.imageMass x y -
1| ≤ ε`.
-/
def Close (p : Prob V) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ x y : Tuple V k, |(Fintype.card (Tuple V k) : ℝ) * p.imageMass x y - 1| ≤ ε

/-- The uniform condition `∀ j ≤ k, Close p j ((Fintype.card V : ℝ) ^ (-100 : ℝ))`. -/
def Strong (p : Prob V) (k : ℕ) : Prop :=
  ∀ j ≤ k, Close p j ((Fintype.card V : ℝ) ^ (-100 : ℝ))

/-- The uniform condition on separated used in the five argument. -/
def Separated (p : Prob V) : Prop :=
  ∀ a b : Equiv.Perm V, p.w a ≠ 0 → p.w b ≠ 0 → a ≠ b →
    5 * (univ.filter (fun x => a x = b x)).card < 3 * Fintype.card V

/-- The numerical ball law used in the five estimate. -/
def ballLaw (S : Finset (Equiv.Perm V)) (W : ℕ) : Prob V where
  w g := if g ∈ ball S W then ((ball S W).card : ℝ)⁻¹ else 0
  nonneg _ := by split <;> positivity
  total := by
    have he : ((ball S W).card : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (card_pos.mpr ⟨_, WordBall.one_mem S W⟩)).ne'
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_inv_cancel₀ he]

end
end Five

end

-- SelectImage.lean
section

/-! Pick one image of the prefix and a representative over it. The same
choice controls both the size of the fibre and its mean error. -/
namespace Five
open Finset LowDegree Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}

/-- The sum over `g` of `if onTuple j g x = y then p.w g * f g else 0`. -/
def part (p : Prob V) (x y : Tuple V j) (f : Equiv.Perm V → ℝ) :=
  ∑ g, if onTuple j g x = y then p.w g * f g else 0

end
end Five

end

-- Slices.lean
section

/-! Disintegrating the boundary over prefixes. Each slice lives on the
actual complement of the prefix, so it can be used in the separation lemma. -/
namespace Five
open Finset WordBall LowDegree Law _root_.BabaiDiameter.Complement Eleven InvariantEntries
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {j s : ℕ}

/--
The filtered set `univ.filter fun z : Tuple ↥(outside x) s => complete x z ∈ E` used by
`Five`.
-/
def sectionAt (E : Finset (Tuple V (j + s))) (x : Tuple V j) :=
  univ.filter fun z : Tuple ↥(outside x) s => complete x z ∈ E

/--
The sum over `z : Tuple ↥(outside x) s` of `|bit E (complete x z) - bit E (onTuple (j + s) g
(complete x z))|`.
-/
def loss (E : Finset (Tuple V (j + s))) (x : Tuple V j) (g : Equiv.Perm V) :=
  ∑ z : Tuple ↥(outside x) s,
    |bit E (complete x z) - bit E (onTuple (j + s) g (complete x z))|

end
end Five

end

-- Anchors.lean
section

/-! Fix an image of the prefix and choose a reference permutation h
with this image. The quotient h⁻¹g acts on the complementary points.
The normalization is the mass of the chosen image. -/
namespace Five
open Finset WordBall Law LowDegree _root_.BabaiDiameter.Complement InvariantEntries Eleven

variable {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}

/-- The uniform condition on anchored used in the five argument. -/
def Anchored (p : Prob V) (x : Tuple V j) (h : Equiv.Perm V)
    (w : Prob ↥(outside x)) : Prop :=
  ∀ F : Equiv.Perm ↥(outside x) → ℝ,
    w.E F * p.imageMass x (onTuple j h x) =
      ∑ g, if onTuple j g x = onTuple j h x then
        p.w g * F (RestrictedQuotient.perm x 1 g h) else 0

variable {x : Tuple V j} {h : Equiv.Perm V} {w : Prob ↥(outside x)} {p : Prob V}

variable {S : Finset (Equiv.Perm V)} {W : ℕ}

end Five

end

-- SliceChoice.lean
section

/-! We only need one prefix whose two losses are small. Bounding
their sum chooses this prefix without separate exceptional sets. -/
namespace Five
open Finset WordBall LowDegree Law _root_.BabaiDiameter.Complement Eleven
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {j s : ℕ}

/-- The numerical blend used in the five estimate. -/
def blend (p q : Prob V) : Prob V where
  w g := (p.w g + q.w g) / 2
  nonneg g := div_nonneg (add_nonneg (p.nonneg _) (q.nonneg _)) (by norm_num)
  total := by rw [← sum_div, sum_add_distrib, p.total, q.total]; norm_num

lemma blend_support {S : Finset (Equiv.Perm V)} {p q : Prob V} {W : ℕ}
    (hp : p.Supported S W) (hq : q.Supported S W) : (blend p q).Supported S W := by
  intro g hg
  by_cases he : p.w g = 0
  · refine hq g (fun h => hg ?_)
    simp [blend, he, h]
  · exact hp g he

lemma blend_boundary (p q : Prob V) (E : Finset (Tuple V s)) :
    boundary p E + boundary q E = 2 * boundary (blend p q) E := by
  unfold boundary Prob.E
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  change p.w g * _ + q.w g * _ = 2 * ((p.w g + q.w g) / 2 * _)
  ring

lemma boundary_nonneg (p : Prob V) (E : Finset (Tuple V s)) : 0 ≤ boundary p E :=
  sum_nonneg fun g _ => mul_nonneg (p.nonneg g) (sum_nonneg fun _ _ => abs_nonneg _)

end
end Five

end

end BabaiDiameter

namespace BabaiDiameter

-- AmplifyFive.lean
section

/-! Increase the precision of a mixing law before taking conditional
probabilities. The same decay estimate also controls the later walk. -/
namespace Five
open WordBall Law LowDegree Sixteen Finset

lemma inverse_decay (n K k : ℕ) (hL : 100000000 ≤ Real.log n)
    (hk : (k : ℝ) ≤ Real.log n ^ 3 + 1)
    (hK : 0 < K) (hK' : K ≤ n ^ k) :
    Real.exp (-(Real.log n) ^ 5 / 2) * K ≤ (n : ℝ) ^ (-100 : ℝ) := by
  let L := Real.log n
  change 100000000 ≤ L at hL
  have hn : 0 < (n : ℝ) := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg n)
    unfold L at hL
    rw [hz, Real.log_zero] at hL
    norm_num at hL
  have hp : 1 ≤ L := by linarith only [hL]
  have h₄ : L ≤ L ^ 4 := by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 4)
  have h₅ : 100000000 * L ^ 4 ≤ L ^ 5 := by
    rw [show L ^ 5 = L * L ^ 4 by ring]
    exact mul_le_mul_of_nonneg_right hL (by positivity)
  have hlg := Real.log_le_log (Nat.cast_pos.mpr hK) (Nat.cast_le (α:=ℝ) |>.mpr hK')
  rw [Nat.cast_pow, Real.log_pow] at hlg
  have hkl : Real.log K ≤ (L ^ 3 + 1) * L := hlg.trans (mul_le_mul_of_nonneg_right hk (by linarith
    only [hp]))
  rw [Real.rpow_def_of_pos hn, ← Real.exp_log (Nat.cast_pos (α:=ℝ) |>.mpr hK),
    ← Real.exp_add, Real.exp_le_exp]
  change -L ^ 5 / 2 + Real.log K ≤ L * -100
  linarith only [hkl, h₄, h₅, hp]

lemma tuple_bound (V : Type*) [Fintype V] (k : ℕ) :
    Fintype.card (Tuple V k) ≤ (Fintype.card V) ^ k := by
  have hu := Fintype.card_le_of_injective (fun x : Tuple V k => (x : Fin k → V))
    (fun _ _ h => Function.Embedding.ext (congrFun h))
  rwa [Fintype.card_fun, Fintype.card_fin] at hu

lemma amp_radius (L : ℝ) (hL : 100000000 ≤ L) (W : ℕ) :
    2 * ⌈L ^ 5⌉₊ * (W + W) ≤ ⌊(W : ℝ) * L ^ 10⌋₊ := by
  have hp : 1 ≤ L := by linarith only [hL]
  have hu : 8 ≤ L ^ 5 :=
    le_trans (by linarith only [hL] : 8 ≤ L)
      (by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 5))
  have hc : (⌈L ^ 5⌉₊ : ℝ) ≤ 2 * L ^ 5 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ 5)).le.trans (by linarith only [hu])
  apply Nat.le_floor
  push_cast
  calc
    _ = (W : ℝ) * (4 * ⌈L ^ 5⌉₊) := by ring
    _ ≤ (W : ℝ) * (L ^ 5 * L ^ 5) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (by linarith only [hc] : 4 * (⌈L ^ 5⌉₊:ℝ) ≤ 8 * L ^ 5).trans
        (mul_le_mul_of_nonneg_right hu (by positivity))
    _ = _ := by rw [← pow_add]

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {W k : ℕ}

theorem amplify_five (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hk : (k : ℝ) ≤ Real.log (Fintype.card V) ^ 3) (hkn : k ≤ Fintype.card V)
    (h : Mix S W k) :
    ∃ p : Prob V, p.Supported S ⌊(W : ℝ) * Real.log (Fintype.card V) ^ 10⌋₊ ∧ Strong p k := by
  let n := Fintype.card V
  let L := Real.log n
  let t := ⌈L ^ 5⌉₊
  have hL' : 100000000 ≤ L := hL
  have ht : L ^ 5 ≤ (t : ℝ) := Nat.le_ceil _
  have ht' : 1 ≤ t := by
    exact_mod_cast ((one_le_pow₀ (by linarith only [hL'] : 1 ≤ L) (n:=5)).trans ht)
  obtain ⟨p, hp, hm⟩ := h
  obtain ⟨u, hu, hsupp, _⟩ := Prob.amplify hs (two_steps p hkn hm)
    (by norm_num) (hp.thenP hp) t ht'
  refine ⟨u, fun g hg => ball_mono (amp_radius L hL W) (hsupp g hg), fun j hj x y => ?_⟩
  let K := Fintype.card (Tuple V j)
  have hK : 0 < K := Fintype.card_pos_iff.mpr ⟨x⟩
  have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hj' : (j : ℝ) ≤ L ^ 3 + 1 :=
    (Nat.cast_le.mpr hj).trans (le_trans hk (by change L ^ 3 ≤ _; linarith))
  have he : (1 / 2 : ℝ) ^ t / 2 ≤ Real.exp (-L ^ 5 / 2) := by
    calc
      _ ≤ (1 / 2 : ℝ) ^ t := by linarith only [show 0 ≤ (1 / 2 : ℝ) ^ t by positivity]
      _ ≤ Real.exp (-1 / 2) ^ t :=
        pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) (Real.add_one_le_exp (-1 / 2))) _
      _ ≤ _ := by
        rw [← Real.exp_natCast_mul, Real.exp_le_exp]
        linarith only [ht]
  have herr := (hu.mono hj hkn).event x {y}
  simp only [mem_singleton, card_singleton, Nat.cast_one] at herr
  change |u.imageMass x y - 1 / (K : ℝ)| ≤ _ at herr
  have hb := (mul_le_mul_of_nonneg_left (herr.trans he) hK'.le).trans
    (by rw [mul_comm]; exact inverse_decay n K j hL hj' hK (tuple_bound V j) :
      (K : ℝ) * Real.exp (-L ^ 5 / 2) ≤ (n : ℝ) ^ (-100 : ℝ))
  rw [← abs_of_pos hK', ← abs_mul, mul_sub, mul_one_div, abs_of_pos hK', div_self hK'.ne'] at hb
  exact hb

end Five

end

-- Gap.lean
section

/-!
# The finite expansion estimate for the lazy walk

Peeling off the smallest positive level gives the finite layer-cake
identity. Young's inequality then bounds the Dirichlet energy from
below. Laziness turns this into contraction without a spectral theorem
or a symmetry assumption on the step law.
-/

namespace Five
open Finset LowDegree Law
noncomputable section

lemma median_exists {X : Type*} [Fintype X] (f : X → ℝ) :
    ∃ m : ℝ, 2 * (univ.filter (fun x => m < f x)).card ≤ Fintype.card X ∧
      2 * (univ.filter (fun x => f x < m)).card ≤ Fintype.card X := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨0, by simp, by simp⟩
  | inr h =>
    let U (z : X) := univ.filter fun x => f z < f x
    let A := univ.filter fun z => 2 * (U z).card ≤ Fintype.card X
    have hA : A.Nonempty := by
      obtain ⟨w, hw, hmax⟩ := univ.exists_max_image f univ_nonempty
      have he : U w = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        (mem_filter.mp hx).2.not_ge (hmax x (mem_univ _))
      exact ⟨w, mem_filter.mpr ⟨hw, by simp [he]⟩⟩
    obtain ⟨v, hv, hmin⟩ := A.exists_min_image f hA
    refine ⟨f v, (mem_filter.mp hv).2,?_⟩
    let B := univ.filter fun x => f x < f v
    change 2 * B.card ≤ _
    by_cases hb : B.Nonempty
    · obtain ⟨y, hy, hymax⟩ := B.exists_max_image f hb
      have hlt : Fintype.card X < 2 * (U y).card :=
        lt_of_not_ge fun hle => (mem_filter.mp hy).2.not_ge
          (hmin y (mem_filter.mpr ⟨mem_univ _, hle⟩))
      have hd : Disjoint B (U y) := disjoint_left.mpr fun x hx hx' =>
        (mem_filter.mp hx').2.not_ge (hymax x hx)
      have hu := card_le_univ (B ∪ U y)
      rw [card_union_of_disjoint hd] at hu
      omega
    · rw [not_nonempty_iff_eq_empty.mp hb]
      simp

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- The variation given by `p.E fun g => ∑ x, |f x - f (onTuple k g x)|`. -/
def variation (p : Prob V) (f : Tuple V k → ℝ) : ℝ :=
  p.E fun g => ∑ x, |f x - f (onTuple k g x)|

/-- The energy given by `p.E fun g => ∑ x, (f x - f (onTuple k g x)) ^ 2`. -/
def energy (p : Prob V) (f : Tuple V k → ℝ) : ℝ :=
  p.E fun g => ∑ x, (f x - f (onTuple k g x)) ^ 2

lemma peel (a b t u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : (a = 0 ∧ u = 0) ∨ (t ≤ a ∧ u = 1))
    (hv : (b = 0 ∧ v = 0) ∨ (t ≤ b ∧ v = 1)) :
    |a-b| = |(a-t * u)-(b-t * v)| + t*|u-v| := by
  rcases hu with ⟨rfl, rfl⟩ | ⟨ha', rfl⟩ <;> rcases hv with ⟨rfl, rfl⟩ | ⟨hb', rfl⟩
  · simp
  · simp [abs_of_nonneg hb, abs_of_nonpos (sub_nonpos.mpr hb')]
  · simp [abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr ha')]
  · rw [show (a-t * 1)-(b-t * 1) = a-b by ring]
    simp

theorem coarea (p : Prob V) (φ : ℝ)
    (hb : ∀ E : Finset (Tuple V k), 2 * E.card ≤ Fintype.card (Tuple V k) →
      φ * E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : 2 * (univ.filter (fun x => 0 < f x)).card ≤ Fintype.card (Tuple V k)) :
    φ * (∑ x, f x) ≤ variation p f := by
  let E := univ.filter fun x => 0 < f x
  by_cases hE : E.Nonempty
  · obtain ⟨w, hw, hmin⟩ := E.exists_min_image f hE
    have hw' : 0 < f w := (mem_filter.mp hw).2
    let r (x : Tuple V k) := f x - f w * bit E x
    have hspl (x : Tuple V k) : (f x = 0 ∧ bit E x = 0) ∨
        (f w ≤ f x ∧ bit E x = 1) := by
      by_cases hx : x ∈ E
      · exact Or.inr ⟨hmin x hx, by simp [bit, hx]⟩
      · exact Or.inl ⟨le_antisymm (le_of_not_gt fun h =>
          hx (mem_filter.mpr ⟨mem_univ _, h⟩)) (hf x), by simp [bit, hx]⟩
    have hr (x : Tuple V k) : 0 ≤ r x := by
      unfold r
      rcases hspl x with ⟨he, hb'⟩ | ⟨hle, hb'⟩
      · simp [he, hb']
      · simpa [hb'] using sub_nonneg.mpr hle
    have hlt : (univ.filter (fun x => 0 < r x)).card < E.card := by
      apply card_lt_card
      constructor
      · intro x hx
        refine mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hx).2 ?_⟩
        exact sub_le_self _ (mul_nonneg hw'.le (by unfold bit; split <;> norm_num))
      · intro hh
        have h := (mem_filter.mp (hh hw)).2
        simp [r, bit, hw] at h
    have hrec := coarea p φ hb r hr ((Nat.mul_le_mul_left 2 hlt.le).trans hs)
    have he : variation p f = variation p r + f w * boundary p E := by
      unfold variation boundary changeSum Prob.E
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun g _ => ?_
      rw [mul_left_comm (f w),← mul_add]
      congr 1
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun x _ => peel _ _ _ _ _ (hf x) (hf _) (hspl x) (hspl _)
    have hbit : ∑ x, bit E x = (E.card : ℝ) := by
      simp only [bit,← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
        mul_one]
    have hr' : ∑ x, r x = ∑ x, f x - f w * E.card := by
      unfold r
      rw [sum_sub_distrib,← mul_sum, hbit]
    rw [hr'] at hrec
    rw [he]
    linarith only [hrec, mul_le_mul_of_nonneg_left (hb E hs) hw'.le]
  · have hzero : f = fun _ => 0 := by
      funext x
      exact le_antisymm (le_of_not_gt fun hx => hE ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩) (hf x)
    simp [hzero, variation, Prob.E]
termination_by (univ.filter (fun x => 0 < f x)).card
decreasing_by exact hlt

lemma young_square (φ a b : ℝ) :
    φ * |a ^ 2-b ^ 2| ≤ 2 * (a-b) ^ 2 + (φ ^ 2 / 4) * (a ^ 2 + b ^ 2) := by
  rcases le_total 0 (a ^ 2-b ^ 2) with h | h
  · rw [abs_of_nonneg h]
    linarith only [sq_nonneg (4 * (a-b)-φ * (a + b)), sq_nonneg (φ * (a-b))]
  · rw [abs_of_nonpos h]
    linarith only [sq_nonneg (4 * (a-b) + φ * (a + b)), sq_nonneg (φ * (a-b))]

lemma weighted (p : Prob V) {a b : Equiv.Perm V → ℝ} (h : ∀ g, a g ≤ b g) :
    p.E a ≤ p.E b :=
  sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g) (p.nonneg g)

lemma linear (p : Prob V) (a b : Equiv.Perm V → ℝ) :
    p.E (fun g => a g + b g) = p.E a + p.E b := by
  simp only [Prob.E, mul_add, sum_add_distrib]

lemma supported_gap (p : Prob V) (φ : ℝ) (hφ : 0 < φ)
    (hb : ∀ E : Finset (Tuple V k), 2 * E.card ≤ Fintype.card (Tuple V k) →
      φ * E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : 2 * (univ.filter (fun x => 0 < f x)).card ≤ Fintype.card (Tuple V k)) :
    φ ^ 2 * (∑ x, (f x) ^ 2) ≤ 4 * energy p f := by
  have hs' : univ.filter (fun x => 0 < (f x) ^ 2) = univ.filter (fun x => 0 < f x) := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => lt_of_le_of_ne (hf x) (fun he => by rw [← he] at h; norm_num at h),
      fun h => pow_pos h _⟩
  have h := coarea p φ hb (fun x => (f x) ^ 2) (fun x => sq_nonneg _) (by rwa [hs'])
  have hstep (g : Equiv.Perm V) :
      φ * (∑ x, |(f x) ^ 2-(f (onTuple k g x)) ^ 2|) ≤
        2 * (∑ x, (f x-f (onTuple k g x)) ^ 2) + φ ^ 2 / 2 * (∑ x, (f x) ^ 2) := by
    have hu := sum_le_sum (s:=univ) fun x _ => young_square φ (f x) (f (onTuple k g x))
    have he : (∑ x, (f (onTuple k g x)) ^ 2) = ∑ x, (f x) ^ 2 :=
      Equiv.sum_comp (onTuple k g) (fun x => (f x) ^ 2)
    rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum, sum_add_distrib, he] at hu
    linarith only [hu]
  have hupper := weighted p hstep
  rw [Prob.E_mul, linear, Prob.E_mul, Prob.E_const] at hupper
  unfold variation at h
  unfold energy
  linarith only [hupper, mul_le_mul_of_nonneg_left h hφ.le]

lemma split_energy (a b m : ℝ) :
    (max (a-m) 0-max (b-m) 0) ^ 2 + (max (m-a) 0-max (m-b) 0) ^ 2 ≤ (a-b) ^ 2 := by
  rcases le_total a m with ha | ha <;> rcases le_total b m with hb | hb
  · rw [max_eq_right (sub_nonpos.mpr ha), max_eq_right (sub_nonpos.mpr hb),
      max_eq_left (sub_nonneg.mpr ha), max_eq_left (sub_nonneg.mpr hb)]
    exact le_of_eq (by ring)
  · rw [max_eq_right (sub_nonpos.mpr ha), max_eq_left (sub_nonneg.mpr hb),
      max_eq_left (sub_nonneg.mpr ha), max_eq_right (sub_nonpos.mpr hb)]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · rw [max_eq_left (sub_nonneg.mpr ha), max_eq_right (sub_nonpos.mpr hb),
      max_eq_right (sub_nonpos.mpr ha), max_eq_left (sub_nonneg.mpr hb)]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · rw [max_eq_left (sub_nonneg.mpr ha), max_eq_left (sub_nonneg.mpr hb),
      max_eq_right (sub_nonpos.mpr ha), max_eq_right (sub_nonpos.mpr hb)]
    exact le_of_eq (by ring)

theorem poincare (p : Prob V) (φ : ℝ) (hφ : 0 < φ)
    (hb : ∀ E : Finset (Tuple V k), 2 * E.card ≤ Fintype.card (Tuple V k) →
      φ * E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∑ x, f x = 0) :
    φ ^ 2 * (∑ x, (f x) ^ 2) ≤ 4 * energy p f := by
  obtain ⟨m, hu, hv⟩ := median_exists f
  let u (x : Tuple V k) := max (f x-m) 0
  let v (x : Tuple V k) := max (m-f x) 0
  have hu' := supported_gap p φ hφ hb u (fun _ => le_max_right _ _)
    (by simpa [u, lt_max_iff] using hu)
  have hv' := supported_gap p φ hφ hb v (fun _ => le_max_right _ _)
    (by simpa [v, lt_max_iff] using hv)
  have hm : (∑ x, (f x) ^ 2) ≤ (∑ x, (u x) ^ 2) + (∑ x, (v x) ^ 2) := by
    have he (x : Tuple V k) : (u x) ^ 2 + (v x) ^ 2 = (f x) ^ 2-2 * m * f x + m ^ 2 := by
      unfold u v
      rcases le_total (f x) m with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
        ring
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
        ring
    rw [← sum_add_distrib]
    simp only [he, sum_add_distrib, sum_sub_distrib,← mul_sum, hf, mul_zero, sub_zero]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have he : energy p u + energy p v ≤ energy p f := by
    unfold energy
    rw [← linear]
    apply weighted
    intro g
    rw [← sum_add_distrib]
    exact sum_le_sum fun x _ => split_energy (f x) (f (onTuple k g x)) m
  linarith only [hu', hv', he, mul_le_mul_of_nonneg_left hm (sq_nonneg φ)]

lemma lazy_entry (p : Prob V) (a : ℝ) (G : Equiv.Perm V → ℝ) :
    4 * ((a + p.E G) / 2) ^ 2 + p.E (fun g => (a-G g) ^ 2) ≤
      2 * a ^ 2 + 2 * p.E (fun g => (G g) ^ 2) := by
  let m := p.E G
  have h (g : Equiv.Perm V) :
      4 * ((a + m) / 2) ^ 2 + (a-G g) ^ 2 + 2 * (a + m) * (G g-m) ≤
      2 * a ^ 2 + 2 * (G g) ^ 2 := by
    linarith only [sq_nonneg (G g-m)]
  have hu := weighted p h
  rw [linear, linear, Prob.E_const, Prob.E_mul, Prob.E_sub, Prob.E_const,
    linear, Prob.E_const, Prob.E_mul] at hu
  unfold m at hu
  rwa [sub_self, mul_zero, add_zero] at hu

lemma sum_expected {X : Type*} [Fintype X] (p : Prob V)
    (f : X → Equiv.Perm V → ℝ) :
    (∑ x, p.E (fun g => f x g)) = p.E (fun g => ∑ x, f x g) := by
  simp only [Prob.E, mul_sum]
  rw [sum_comm]

/-- A lazy step contracts the squared norm of a mean-zero function.
The boundary counts both directions of a crossing. -/
theorem gap (p : Prob V) (φ : ℝ) (hφ : 0 < φ)
    (hb : ∀ E : Finset (Tuple V k), 2 * E.card ≤ Fintype.card (Tuple V k) →
      φ * E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∑ x, f x = 0) :
    (∑ x, ((f x + p.E (fun g => f (onTuple k g x))) / 2) ^ 2) ≤
      (1-φ ^ 2 / 100) * (∑ x, (f x) ^ 2) := by
  have h := sum_le_sum (s:=univ) fun x _ =>
    lazy_entry p (f x) (fun g => f (onTuple k g x))
  have hi (g : Equiv.Perm V) :
      (∑ x, (f (onTuple k g x)) ^ 2) = ∑ x, (f x) ^ 2 :=
    Equiv.sum_comp (onTuple k g) (fun x => (f x) ^ 2)
  rw [sum_add_distrib, sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_expected, sum_expected] at h
  simp only [hi, Prob.E_const] at h
  have he := poincare p φ hφ hb f hf
  unfold energy at he
  have hp : 0 ≤ φ ^ 2 * (∑ x, (f x) ^ 2) :=
    mul_nonneg (sq_nonneg φ) (sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [h, he, hp]

end
end Five

end

-- WalkMix.lean
section

/-! A lazy walk built from any law with an energy contraction.
The iteration acts on mean-zero functions. Testing on a centred
singleton gives the required pointwise lower bound. -/
namespace Five
open Finset LowDegree WordBall Law Sixteen
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W R k : ℕ} {p : Prob V}

/-- The numerical pause used in the five estimate. -/
def pause (p : Prob V) : Prob V where
  w g := (p.w g + (StepBridge.ident V).w g) / 2
  nonneg g := div_nonneg (add_nonneg (p.nonneg g) ((StepBridge.ident V).nonneg g))
    (by norm_num)
  total := by rw [← sum_div, sum_add_distrib, p.total, (StepBridge.ident V).total]; norm_num

lemma pause_support (hp : p.Supported S R) : (pause p).Supported S R := by
  intro g hg
  by_cases he : g = 1
  · rw [he]
    exact WordBall.one_mem S R
  apply hp g
  intro hw
  exact hg (by simp [pause, StepBridge.ident, he, hw])

lemma pause_mean (p : Prob V) (f : Equiv.Perm V → ℝ) :
    (pause p).E f = (f 1 + p.E f) / 2 := by
  simp only [Prob.E, pause, div_mul_eq_mul_div,← sum_div, add_mul, sum_add_distrib]
  simp [StepBridge.ident, ite_mul, add_comm]

/-- The move given by `p.E (fun g => f (onTuple k g x))`. -/
def move (p : Prob V) (f : Tuple V k → ℝ) (x : Tuple V k) :=
  p.E (fun g => f (onTuple k g x))

lemma move_sum (p : Prob V) (f : Tuple V k → ℝ) :
    ∑ x, move p f x = ∑ x, f x := by
  unfold move Prob.E
  rw [sum_comm]
  calc
    _ = ∑ g, p.w g * ∑ x, f x := by
      refine sum_congr rfl fun g _ => ?_
      rw [← mul_sum, Equiv.sum_comp (onTuple k g) f]
    _ = _ := by rw [← sum_mul, p.total, one_mul]

lemma iterate_walk (p : Prob V) (hp : p.Supported S R)
    (c : ℝ) (hc : 0 ≤ c)
    (hgap : ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
      (∑ x, ((f x + p.E (fun g => f (onTuple k g x))) / 2) ^ 2) ≤ c * ∑ x, (f x) ^ 2)
    (t : ℕ) : ∃ u : Prob V, u.Supported S (t * R) ∧
      ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
        (∑ x, (move u f x) ^ 2) ≤ c ^ t * ∑ x, (f x) ^ 2 := by
  induction t with
  | zero =>
    refine ⟨StepBridge.ident V,?_,?_⟩
    · intro g hg
      have he : g = 1 := by by_contra h; simp [StepBridge.ident, h] at hg
      rw [he]
      exact WordBall.one_mem _ _
    · intro f _
      simp [move, Prob.E, StepBridge.ident, ite_mul, onTuple_one]
  | succ t ih =>
    obtain ⟨u, hu, he⟩ := ih
    rw [Nat.succ_mul, Nat.add_comm]
    refine ⟨(pause p).thenP u, (pause_support hp).thenP hu,?_⟩
    intro f hf
    have he' (x : Tuple V k) : move ((pause p).thenP u) f x =
        (move u f x + p.E (fun g => move u f (onTuple k g x))) / 2 := by
      simp only [move, Prob.E_thenP, pause_mean, onTuple_mul, onTuple_one]
    simp only [he']
    rw [pow_succ', mul_assoc]
    exact (hgap (move u f) ((move_sum u f).trans hf)).trans
      (mul_le_mul_of_nonneg_left (he f hf) hc)

lemma test_singleton (p : Prob V) (r : ℝ) (hr : 0 ≤ r)
    (he : ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
      (∑ x, (move p f x) ^ 2) ≤ r * ∑ x, (f x) ^ 2)
    (x y : Tuple V k)
    (hr' : r ≤ (1 / (2 * (Fintype.card (Tuple V k) : ℝ))) ^ 2) :
    1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ p.imageMass x y := by
  let K : ℝ := Fintype.card (Tuple V k)
  have hK : 0 < K := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  let b : Tuple V k → ℝ := fun z => if z = y then 1 else 0
  let f : Tuple V k → ℝ := fun z => b z - 1 / K
  have hb : ∑ z, b z = 1 := by simp [b]
  have hb' : ∑ z, b z ^ 2 = 1 := by simp [b, ite_pow]
  have hf : ∑ z, f z = 0 := by
    unfold f
    rw [sum_sub_distrib, hb, sum_const, card_univ, nsmul_eq_mul]
    change 1 - K * (1 / K) = 0
    field_simp
    ring
  have hsq : (∑ z, f z ^ 2) ≤ 1 := by
    simp only [f, sub_sq, sum_add_distrib, sum_sub_distrib, hb',← sum_mul,← mul_sum, hb,
      sum_const, card_univ, nsmul_eq_mul]
    change 1-2 * 1 * (1 / K) + K * (1 / K) ^ 2 ≤ 1
    field_simp
    linarith
  have hu := (single_le_sum (s:=univ) (f:=fun z => (move p f z) ^ 2)
    (fun z _ => sq_nonneg _) (mem_univ x)).trans
      ((he f hf).trans ((mul_le_of_le_one_right hr hsq).trans hr'))
  have hp : move p f x = p.imageMass x y - 1 / K := by
    unfold move f b
    rw [Prob.E_sub, Prob.E_const, Ten.image_indicator]
  rw [hp] at hu
  change 1 / (2 * K) ≤ p.imageMass x y
  change (p.imageMass x y-1 / K) ^ 2 ≤ (1 / (2 * K)) ^ 2 at hu
  have hv := (sq_le_sq.mp hu).trans_eq (abs_of_pos (by positivity : 0 < 1 / (2 * K)))
  have hl := (abs_le.mp hv).1
  rw [show 1 / (2 * K) = (1 / K) / 2 by ring] at hl ⊢
  linarith only [hl]

lemma rate (L : ℝ) (hL : 100000000 ≤ L) :
    let c := 1-(L ^ 120)⁻¹ ^ 2 / 100
    0 ≤ c ∧ c ^ ⌈L ^ 250⌉₊ ≤ Real.exp (-L ^ 5 / 2) ^ 2 := by
  intro c
  have hp : 1 ≤ L := by linarith only [hL]
  have hpos : 0 < L := by linarith only [hp]
  have he : c = 1 - 1 / (100 * L ^ 240) := by
    unfold c
    rw [inv_pow,← pow_mul]
    ring
  rw [he]
  have hbig : 1 ≤ 100 * L ^ 240 := by
    linarith only [one_le_pow₀ hp (n:=240)]
  have hc : 0 ≤ 1-1 / (100 * L ^ 240) := by
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hbig)
  refine ⟨hc,?_⟩
  have h₁ : 100 ≤ L ^ 5 :=
    le_trans (by linarith only [hL] : 100 ≤ L)
      (by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 5))
  have h₂ : L ^ 5 * (100 * L ^ 240) ≤ (⌈L ^ 250⌉₊:ℝ) := by
    calc
      _ ≤ L ^ 5 * (L ^ 5 * L ^ 240) := by gcongr
      _ = L ^ 250 := by ring
      _ ≤ _ := Nat.le_ceil _
  calc
    _ ≤ Real.exp (-(1 / (100 * L ^ 240))) ^ ⌈L ^ 250⌉₊ := by
      apply pow_le_pow_left₀ hc
      linarith only [Real.add_one_le_exp (-(1 / (100 * L ^ 240)))]
    _ ≤ _ := by
      rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul, Real.exp_le_exp, Nat.cast_ofNat, mul_neg,
        mul_one_div]
      linarith only [(le_div_iff₀ (by positivity : 0 < 100 * L ^ 240)).mpr h₂]

lemma final_error (n K k : ℕ) (hL : 100000000 ≤ Real.log n)
    (hk : (k : ℝ) ≤ Real.log n ^ 3 + 1)
    (hK : 0 < K) (hK' : K ≤ n ^ k) :
    Real.exp (-(Real.log n) ^ 5 / 2) ^ 2 ≤ (1 / (2 * (K : ℝ))) ^ 2 := by
  have hn : 0 < (n : ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg n), Real.log_zero] at hL
    norm_num at hL
  have hsmall : (n : ℝ) ^ (-100 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_def_of_pos hn]
    have h : 2 ≤ Real.exp (Real.log n * 100) := by
      linarith only [Real.add_one_le_exp (Real.log n * 100), hL]
    rw [mul_neg, Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  have hK₀ : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [le_div_iff₀ (by positivity)]
  linarith only [(inverse_decay n K k hL hk hK hK').trans hsmall]

lemma walk_radius (L : ℝ) (hL : 100000000 ≤ L) (W : ℕ) :
    ⌈L ^ 250⌉₊ * ⌊(W : ℝ) * L ^ 10⌋₊ ≤ ⌊(W : ℝ) * L ^ 300⌋₊ := by
  have hp : 1 ≤ L := by linarith only [hL]
  have hu : (⌈L ^ 250⌉₊:ℝ) ≤ 2 * L ^ 250 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ 250)).le.trans
      (by linarith only [one_le_pow₀ hp (n:=250)])
  have h₂ : 2 ≤ L ^ 40 :=
    le_trans (by linarith only [hL] : 2 ≤ L)
      (by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 40))
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ (2 * L ^ 250) * ((W : ℝ) * L ^ 10) :=
      mul_le_mul hu (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)
    _ ≤ (L ^ 40 * L ^ 250) * ((W : ℝ) * L ^ 10) := by gcongr
    _ = _ := by ring

theorem walk_mix (p : Prob V) (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hk : (k : ℝ) ≤ Real.log (Fintype.card V) ^ 3 + 1)
    (hp : p.Supported S ⌊(W : ℝ) * Real.log (Fintype.card V) ^ 10⌋₊)
    (hgap : ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
      (∑ x, ((f x + p.E (fun g => f (onTuple k g x))) / 2) ^ 2) ≤
        (1-((Real.log (Fintype.card V)) ^ 120)⁻¹ ^ 2 / 100) * (∑ x, (f x) ^ 2)) :
    Mix S ⌊(W : ℝ) * Real.log (Fintype.card V) ^ 300⌋₊ k := by
  let L := Real.log (Fintype.card V)
  obtain ⟨hc, he⟩ := rate L hL
  obtain ⟨u, hu, hstep⟩ := iterate_walk p hp _ hc hgap ⌈L ^ 250⌉₊
  refine ⟨u, fun g hg => ball_mono (walk_radius L hL W) (hu g hg), fun x y => ?_⟩
  exact test_singleton u _ (pow_nonneg hc _) hstep x y
    (he.trans (final_error _ _ _ hL hk (Fintype.card_pos_iff.mpr ⟨x⟩) (tuple_bound V k)))

end
end Five

end

-- SevenFromCut.lean
section

/-!
# From a small boundary to a relation on seven points

The statement producing the two laws is independent of Lemma 4. The
second law has a pointwise upper bound, uniform over all permutations.
-/
namespace Five
open Finset WordBall LowDegree Law _root_.BabaiDiameter.Complement
noncomputable section
universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {j W N₀ C : ℕ}
  {S : Finset (Equiv.Perm V)}

/-- Exactly the hypotheses on the relation and laws in Lemma 4.
Boundary counts the symmetric difference, including both directions. -/
def RelationData (E : Finset (Tuple V 7)) (σ ν : Prob V) : Prop :=
  let N := Fintype.card V
  0 < E.card ∧ 100 * E.card ≤ 51 * Fintype.card (Tuple V 7) ∧
    Close σ 6 ((N : ℝ) ^ (-50 : ℝ)) ∧
    boundary σ E ≤ (Real.log N) ^ (-50 : ℝ) * E.card ∧
    boundary ν E ≤ (Real.log N) ^ (-50 : ℝ) * E.card ∧ Separated ν

/-- The seven-point separation statement (Lemma 4). -/
def SevenPointBound (N₀ C : ℕ) : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X],
    N₀ ≤ Fintype.card X → ∀ (E : Finset (Tuple X 7)) (σ ν : Prob X),
      RelationData E σ ν →
      ∃ h, (Fintype.card X : ℝ) ^ (-(C : ℝ) * Real.log (Fintype.card X)) ≤ ν.w h

lemma n_of_log (n : ℕ) (hL : 100000000 ≤ Real.log n) : 100000000 ≤ n := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (Sixteen.two_le n hL))
  exact_mod_cast (show (100000000 : ℝ) ≤ n by linarith only [hL, Real.log_le_sub_one_of_pos hn])

end
end Five

end

-- UseFive.lean
section

/-! # Applying the one-point extension to word-ball growth

There are two independent reductions. Lemma 4 suffices for all k.
Alternatively, one only needs to prove the extension for k < 32000 log n.
-/
universe u

namespace Sixteen
open WordBall LowDegree

/-- The uniform condition on short extension used in the sixteen argument. -/
def ShortExtension (n₀ M : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V)),
    (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ Fintype.card V → n₀ ≤ Fintype.card V →
    ∀ W k : ℕ, 1 ≤ W → 6 ≤ k → (k : ℝ) ≤ Real.log (Fintype.card V) ^ 3 →
      (k : ℝ) < 32000 * Real.log (Fintype.card V) →
      (k : ℝ) + M * Real.log (Fintype.card V) ≤ exponent S W →
      Mix S W k → NoSmall S (2 * W) →
      Mix S ⌊(W : ℝ) * Real.log (Fintype.card V) ^ 300⌋₊ (k + 1)

end Sixteen

namespace WordBall
open Sixteen Five

end WordBall

end

-- Decode.lean
section

namespace Five
open Finset WordBall LowDegree Law

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The filtered set `(univ.filter (fun y => d y ≠ g⁻¹ y)).card` used by `Five`. -/
def mistakes (g : Equiv.Perm V) (d : V → V) : ℕ :=
  (univ.filter (fun y => d y ≠ g⁻¹ y)).card

end Five

end

-- CountLabels.lean
section

/-! # Counting permutations from approximate recovery on points

If knowing the images of m labels lets us predict the inverse permutation
with expected Hamming error at most N/10, then at least half the mass is
carried by at most N^m permutations. This uses only separation.
-/
namespace Five
open Finset Law
variable {V : Type*} [Fintype V] [DecidableEq V] {ν : Prob V} {m : ℕ}

theorem unique_recovery (hs : Separated ν) {g h : Equiv.Perm V}
    (hg : ν.w g ≠ 0) (hh : ν.w h ≠ 0) (d : V → V)
    (hg' : 5 * mistakes g d ≤ Fintype.card V)
    (hh' : 5 * mistakes h d ≤ Fintype.card V) : g = h := by
  by_contra hne
  have ha := hs g h hg hh hne
  have hc : (univ.filter (fun x => ¬ g x = h x)).card ≤ mistakes g d + mistakes h d := by
    unfold mistakes
    refine le_trans ?_ (card_union_le _ _)
    refine card_le_card_of_injOn g ?_ g.injective.injOn
    intro x hx
    apply mem_union.mpr
    by_cases hx' : d (g x) = g⁻¹ (g x)
    · refine Or.inr (mem_filter.mpr ⟨mem_univ _,?_⟩)
      intro hd
      have he : h.symm (g x) = x := hd.symm.trans (hx'.trans (g.symm_apply_apply x))
      exact (mem_filter.mp hx).2 ((h.apply_symm_apply (g x)).symm.trans (congrArg h he))
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hx'⟩)
  have hu := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => g x = h x)
  rw [card_univ] at hu
  omega

theorem half_recovered (hn : 0 < Fintype.card V) (e : Equiv.Perm V → ℕ)
    (he : ν.E (fun g => (e g : ℝ)) ≤ (Fintype.card V : ℝ) / 10) :
    1 / 2 ≤ ∑ g ∈ univ.filter (fun g => ν.w g ≠ 0 ∧ 5 * e g ≤ Fintype.card V), ν.w g := by
  let n := Fintype.card V
  have h (g : Equiv.Perm V) :
      ν.w g * (n : ℝ) ≤ (if ν.w g ≠ 0 ∧ 5 * e g ≤ n then ν.w g else 0) * (n : ℝ) +
        5 * (ν.w g * (e g : ℝ)) := by
    split
    · exact le_add_of_nonneg_right (by have := ν.nonneg g; positivity)
    · rename_i h
      by_cases hz : ν.w g = 0
      · simp [hz]
      have hb : (n : ℝ) ≤ 5 * (e g : ℝ) := by
        exact_mod_cast (le_of_not_ge (fun h' => h ⟨hz, h'⟩))
      linarith only [mul_le_mul_of_nonneg_left hb (ν.nonneg g)]
  have hu := sum_le_sum (s := univ) fun g _ => h g
  rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum, ν.total, one_mul,← sum_filter] at hu
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : (0 : ℝ) < Fintype.card V)
  unfold Prob.E at he
  unfold n at hu
  linarith only [hu, he]

theorem count_labels (hn : 0 < Fintype.card V) (hs : Separated ν) (P : Fin m → V)
    (d : (Fin m → V) → V → V)
    (he : ν.E (fun g => (mistakes g (d (g ∘ P)) : ℝ)) ≤ (Fintype.card V : ℝ) / 10) :
    ∃ g, 1 / 2 ≤ (Fintype.card V : ℝ) ^ m * ν.w g := by
  let e := fun g : Equiv.Perm V => mistakes g (d (g ∘ P))
  let G := univ.filter (fun g => ν.w g ≠ 0 ∧ 5 * e g ≤ Fintype.card V)
  have hc : G.card ≤ (univ : Finset (Fin m → V)).card := by
    refine card_le_card_of_injOn (fun g : Equiv.Perm V => g ∘ P) (fun _ _ => mem_univ _) ?_
    intro g hg h hh hEq
    obtain ⟨hg₀, hg'⟩ := (mem_filter.mp hg).2
    obtain ⟨hh₀, hh'⟩ := (mem_filter.mp hh).2
    apply unique_recovery hs hg₀ hh₀ (d (g ∘ P)) hg'
    change g ∘ P = h ∘ P at hEq
    rw [hEq]
    exact hh'
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at hc
  obtain ⟨g, _, hmax⟩ := exists_max_image (univ : Finset (Equiv.Perm V)) ν.w univ_nonempty
  refine ⟨g, (half_recovered hn e he).trans ?_⟩
  calc
    (∑ h ∈ G, ν.w h) ≤ ∑ _h ∈ G, ν.w g := sum_le_sum fun h _ => hmax h (mem_univ h)
    _ = G.card * ν.w g := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (ν.nonneg g)

theorem large_atom {C : ℕ} (hn : 2 ≤ Fintype.card V)
    (hm : (m : ℝ) + 1 ≤ (C : ℝ) * Real.log (Fintype.card V))
    (hs : Separated ν) (P : Fin m → V) (d : (Fin m → V) → V → V)
    (he : ν.E (fun g => (mistakes g (d (g ∘ P)) : ℝ)) ≤ (Fintype.card V : ℝ) / 10) :
    ∃ g, (Fintype.card V : ℝ) ^ (-(C : ℝ) * Real.log (Fintype.card V)) ≤ ν.w g := by
  obtain ⟨g, hg⟩ := count_labels (by omega) hs P d he
  have hn' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hp : (0 : ℝ) < Fintype.card V := by linarith only [hn']
  refine ⟨g, le_of_mul_le_mul_left (le_trans ?_ hg) (pow_pos hp m)⟩
  rw [← Real.rpow_natCast, ← Real.rpow_add hp]
  calc
    _ ≤ (Fintype.card V : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hn']) (by linarith only [hm])
    _ ≤ _ := by
      rw [Real.rpow_neg_one, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hn'

end Five

end

-- PredictLabels.lean
section

/-! # The last averaging step in the seven-point argument

Use a single choice of labels and count vectors. Only the expected number
of incorrect vectors matters, with no independence required between points.
-/
namespace Five
open Finset WordBall LowDegree Law
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {ν : Prob V} {m s C : ℕ}

/--
The filtered set `ν.E fun g => ((univ.filter (fun x => F x ≠ A (g ∘ P) (g x))).card : ℝ)`
used by `Five`.
-/
def errors (ν : Prob V) (P : Fin m → V) (F : V → Fin s → ℕ)
    (A : (Fin m → V) → V → Fin s → ℕ) : ℝ :=
  ν.E fun g => ((univ.filter (fun x => F x ≠ A (g ∘ P) (g x))).card : ℝ)

/-- The remaining combinatorial construction in the proof of Lemma 4.
The values of F and A can be vectors of arbitrary nonnegative counts. -/
def Predictable (ν : Prob V) (C : ℕ) : Prop :=
  ∃ (m s : ℕ) (P : Fin m → V) (U : Finset V) (F : V → Fin s → ℕ)
      (A : (Fin m → V) → V → Fin s → ℕ),
    (m : ℝ) + 1 ≤ (C : ℝ) * Real.log (Fintype.card V) ∧
    Set.InjOn F {x | x ∉ U} ∧
    (U.card : ℝ) + errors ν P F A ≤ (Fintype.card V : ℝ) / 10

/-- A sufficient hypothesis for the remaining part of Lemma 4. -/
def LabelConstruction (N₀ C : ℕ) : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X],
    N₀ ≤ Fintype.card X → ∀ (E : Finset (Tuple X 7)) (σ ν : Prob X),
      RelationData E σ ν → Predictable ν C

end Five

namespace WordBall
open Five
universe u
end WordBall

end

-- LabelTrials.lean
section

/-! # Separating points with independent random tests

The set U is fixed here. A single test may use arbitrary auxiliary
randomness. The same list of tests has to distinguish all pairs.
-/
namespace Five
open Finset Law
noncomputable section

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] {s m C : ℕ}

open scoped Classical in
/-- The product over `i` of `w (a i)`. -/
def trials (w : J → ℝ) (a : Fin s → J) := ∏ i, w (a i)

omit [Fintype J] in
open scoped Classical in
lemma trials_nn (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (a : Fin s → J) : 0 ≤ trials w a :=
  prod_nonneg fun _ _ => hw _

open scoped Classical in
lemma trials_total (w : J → ℝ) (ht : ∑ j, w j = 1) :
    ∑ a : Fin s → J, trials w a = 1 := by
  unfold trials
  rw [← Fintype.prod_sum (κ := fun _ : Fin s => J) (fun _ => w)]
  simp only [ht, prod_const_one]

open scoped Classical in
/-- The separates given by `Set.InjOn (fun x i => f (a i) x) {x | x ∉ U}`. -/
def separates (U : Finset V) (f : J → V → ℕ) (a : Fin s → J) : Prop :=
  Set.InjOn (fun x i => f (a i) x) {x | x ∉ U}

open scoped Classical in
theorem logarithmic_trials {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hk : κ ≤ 1)
    (hs : 4 * Real.log n ≤ κ * (s : ℝ)) : (n : ℝ) ^ 2 * (1-κ) ^ s ≤ 1 / 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith only [hn']
  have h : (1-κ) ^ s ≤ Real.exp (-(4 * Real.log n)) := by
    refine le_trans (pow_le_pow_left₀ (sub_nonneg.mpr hk)
      (by linarith only [Real.add_one_le_exp (-κ)] : 1-κ ≤ Real.exp (-κ)) s) ?_
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    linarith only [hs]
  refine le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg _)) ?_
  rw [Real.exp_neg, show (4 : ℝ) * Real.log n = (4 : ℕ) * Real.log n by norm_num,
    Real.exp_natCast_mul, Real.exp_log hp,← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by
      norm_num)]
  nlinarith only [mul_le_mul_of_nonneg_right
    (show (2 : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith only [hn']) (sq_nonneg (n : ℝ))]

end
end Five

end

-- TrialsToGrowth.lean
section

/-! # From a single random test and count errors to word-ball growth -/
namespace Five
open Finset Law LowDegree
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {m s C : ℕ}

/-- The count error given by `ν.E fun g => ∑ x, ∑ i, |(F x i : ℝ) - A (g ∘ P) (g x) i|`. -/
def countError (ν : Prob V) (P : Fin m → V) (F : V → Fin s → ℕ)
    (A : (Fin m → V) → V → Fin s → ℕ) : ℝ :=
  ν.E fun g => ∑ x, ∑ i, |(F x i : ℝ) - A (g ∘ P) (g x) i|

/-- For fixed U, one random test f must separate each pair outside U.
On independent trials the counts can be estimated in total absolute error
using the images of m labels. Their indices may repeat. -/
def HasTests (ν : Prob V) (C : ℕ) : Prop :=
  ∃ (t s m : ℕ) (U : Finset V) (w : Fin t → ℝ) (f : Fin t → V → ℕ)
      (P : (Fin s → Fin t) → Fin m → V)
      (A : (Fin s → Fin t) → (Fin m → V) → V → Fin s → ℕ) (κ : ℝ),
    20 * U.card ≤ Fintype.card V ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
    (m : ℝ) + 1 ≤ (C : ℝ) * Real.log (Fintype.card V) ∧
    κ ≤ 1 ∧ 4 * Real.log (Fintype.card V) ≤ κ * (s : ℝ) ∧
    (∀ x ∉ U, ∀ y ∉ U, x ≠ y → (∑ j, if f j x = f j y then w j else 0) ≤ 1-κ) ∧
    (∑ a, trials w a * countError ν (P a) (fun x i => f (a i) x) (A a)) ≤
      (Fintype.card V : ℝ) / 50

/-- The uniform condition on test construction used in the five argument. -/
def TestConstruction (N₀ C : ℕ) : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X],
    N₀ ≤ Fintype.card X → ∀ (E : Finset (Tuple X 7)) (σ ν : Prob X),
      RelationData E σ ν → HasTests ν C

end Five

namespace WordBall
open Five Sixteen
universe u
end WordBall

end

-- DiameterStatements.lean
section

/-! # The claims in terms of Mathlib alone

These two propositions are elaborated independently of any project file.
`CheckedStatements` supplies the proof terms after importing the development.
The graph formulation uses generators in the subgroup. The list formulation
allows generators in the full symmetric group and specifies their closure.
-/

namespace DiameterSpecification

/-- The existence condition on graph used in the diameter specification argument. -/
def graph : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
      (SimpleGraph.mulCayley S).Connected ∧
      ((SimpleGraph.mulCayley S).diam : ℝ) ≤
        Real.exp (C * Real.log n * Real.log (Real.log n))

/-- The existence condition on words used in the diameter specification argument. -/
def words : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    ∀ S : Finset (Equiv.Perm (Fin n)),
      Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = alternatingGroup (Fin n) →
    ∀ g ∈ alternatingGroup (Fin n), ∃ w : List (Equiv.Perm (Fin n)),
      (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
      (w.length : ℝ) ≤ Real.exp (C * Real.log n * Real.log (Real.log n)) ∧
      w.prod = g

end DiameterSpecification

end

-- SmallBallWords.lean
section

/-! # Independent words and predictable rotations -/
namespace Twenty
open Finset Five
variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {j : ℕ}

/-- The extend given by `Fin.snoc (α := fun _ => A) q a`. -/
def extend (q : Fin j → A) (a : A) : Fin (j + 1) → A :=
  Fin.snoc (α := fun _ => A) q a

/--
The uniform condition `∀ j, j < m → ∀ q : Fin j → A, ∃ O : E ≃ₗᵢ[ℝ] E, ∀ a, X (j + 1) (extend
q a) = X j q + O (Y a)`.
-/
def Predictable (Y : A → E) (X : ∀ j : ℕ, (Fin j → A) → E) (m : ℕ) : Prop :=
  ∀ j, j < m → ∀ q : Fin j → A,
    ∃ O : E ≃ₗᵢ[ℝ] E, ∀ a, X (j + 1) (extend q a) = X j q + O (Y a)

omit [Fintype A] in
theorem weight_extend (w : A → ℝ) (q : Fin j → A) (a : A) :
    trials w (extend q a) = trials w q * w a := by
  unfold trials extend
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem condition_last (w : A → ℝ) (f : (Fin (j + 1) → A) → ℝ) :
    (∑ q, trials w q * f q) =
      ∑ q : Fin j → A, trials w q * ∑ a, w a * f (extend q a) := by
  let e := Fin.snocEquiv (fun _ : Fin (j + 1) => A)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change trials w (extend q a) * f (extend q a) = _
  rw [weight_extend, mul_assoc]

end Twenty

end

end BabaiDiameter
