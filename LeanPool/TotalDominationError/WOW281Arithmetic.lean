/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import Std

/-!
# Numerical reductions for Written on the Wall II, Problem 281

All graph parameters are natural
numbers. The deficit D and the error d are signed integers, so a negative
error cannot turn into an equality case through truncated subtraction.

This module has no graph axioms. The structure Inputs below lists the
graph-theoretic obligations explicitly. The numerical reductions for
the triangle pieces and the seven-vertex core can be used separately
when proving those obligations. The last theorem separates the universal
bound from the two existence constructions.
-/

@[expose] public section
namespace TotalDominationError.WOW281.Arithmetic

/-- The signed deficit is n plus three times mu minus three times gamma. -/
def deficit (n gamma mu : Nat) : Int :=
  (n : Int) + 3 * (mu : Int) - 3 * (gamma : Int)

/-- The signed error is gamma minus the matching number mu minus the frequency f. -/
def error (gamma mu f : Nat) : Int :=
  (gamma : Int) - (mu : Int) - (f : Int)

/-- The nonnegative part of floor((n - 10) / 3). -/
def cap (n : Nat) : Nat := (n - 10) / 3

theorem capAsFloor (n : Nat) :
    cap n = (((n : Int) - 10) / 3).toNat := by
  unfold cap
  omega

theorem identity (n gamma mu f : Nat) :
    3 * error gamma mu f + deficit n gamma mu + 3 * (f : Int) = (n : Int) := by
  unfold error deficit
  omega

theorem deficitResidue (n gamma mu : Nat) :
    deficit n gamma mu % 3 = (n : Int) % 3 := by
  unfold deficit
  omega

/-- The first order where the numerical envelope reaches a specified
positive error. The positivity hypothesis matters when n is below 10. -/
theorem capThreshold (n u : Nat) (hu : 1 ≤ u) :
    u ≤ cap n ↔ 10 + 3*u ≤ n := by
  unfold cap
  omega

theorem capZero (n : Nat) : cap n = 0 ↔ n ≤ 12 := by
  unfold cap
  omega

theorem splitOrder (n : Nat) (hn : 13 ≤ n) :
    ∃ q t : Nat, 2 ≤ q ∧ t ≤ 2 ∧ n = 7 + 3*q + t ∧ cap n + 1 = q := by
  refine ⟨cap n + 1, (n - 10) % 3, ?_⟩
  unfold cap
  omega

/-- Formula (3). Use gamma₀, mu₀ for a spanning subgraph without
isolated vertices. Equality of deficits fixes both parameters. -/
theorem restoreEdges (n gamma₀ mu₀ gamma mu : Nat)
    (hg : gamma ≤ gamma₀) (hm : mu₀ ≤ mu) :
    deficit n gamma mu - deficit n gamma₀ mu₀ =
      3 * ((mu : Int) - (mu₀ : Int)) + 3 * ((gamma₀ : Int) - (gamma : Int)) ∧
    deficit n gamma₀ mu₀ ≤ deficit n gamma mu ∧
    (deficit n gamma₀ mu₀ = deficit n gamma mu ↔ gamma = gamma₀ ∧ mu = mu₀) := by
  unfold deficit
  omega

theorem intermediateEdges (n gamma₀ mu₀ gamma₁ mu₁ gamma mu : Nat)
    (hg : gamma ≤ gamma₁) (hg₀ : gamma₁ ≤ gamma₀)
    (hm : mu₀ ≤ mu₁) (hm₁ : mu₁ ≤ mu)
    (he : deficit n gamma₀ mu₀ = deficit n gamma mu) :
    gamma₁ = gamma₀ ∧ mu₁ = mu₀ ∧ gamma = gamma₀ ∧ mu = mu₀ := by
  unfold deficit at he
  omega

/-! ## Triangle packing, Lemma 4

Here k counts designated pairwise disjoint triangles. A certificate
counts the exceptional pieces by b. Each exceptional piece costs at
most one unit and uses at least three triangles and two other vertices.
-/

/-- Some natural b satisfies 3b <= k, 3k + 2b <= n and 3k <= D + b. -/
def Charges (n k : Nat) (D : Int) : Prop :=
  ∃ b : Nat, 3*b ≤ k ∧ 3*k + 2*b ≤ n ∧ 3 * (k : Int) ≤ D + (b : Int)

theorem freePiece {n k : Nat} {D : Int} (hsize : 3*k ≤ n)
    (hd : 3 * (k : Int) ≤ D) : Charges n k D := by
  exact ⟨0, by omega⟩

theorem joinPieces {n₁ n₂ k₁ k₂ : Nat} {D₁ D₂ D : Int}
    (h₁ : Charges n₁ k₁ D₁) (h₂ : Charges n₂ k₂ D₂)
    (h : D₁ + D₂ ≤ D) : Charges (n₁+n₂) (k₁+k₂) D := by
  obtain ⟨b₁, hb₁, hn₁, hd₁⟩ := h₁
  obtain ⟨b₂, hb₂, hn₂, hd₂⟩ := h₂
  exact ⟨b₁+b₂, by omega⟩

/-- Arithmetic of (5). The improved choice c ≤ 1 for p = 0 and r = 1
is included. D is the deficit of this piece alone. -/
theorem triangleCenter (s t j p r m c : Nat) (D : Int)
    (hr : 1 ≤ r) (hr' : r ≤ 3) (hp : p ≤ r)
    (ht : r ≤ p + t) (hj : p ≤ s + j)
    (hm : m = p + (3-p)/2)
    (hc : c ≤ 2 ∨ c ≤ r) (hbetter : p = 0 → r = 1 → c ≤ 1)
    (hcost : 3 * ((j : Int) + 1) + (s : Int) + 2*(t : Int) + 3*(m : Int)
      ≤ D + 3*(c : Int)) :
    3 * ((j : Int) + 1) ≤ D ∨
      (D + 1 = 3 * ((j : Int) + 1) ∧ p = 2 ∧ r = 3 ∧
        s = 0 ∧ t = 1 ∧ 2 ≤ j) := by
  have hcases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> omega

theorem triangleCharge {s t j p r : Nat} {D : Int}
    (h : 3 * ((j : Int) + 1) ≤ D ∨
      (D + 1 = 3 * ((j : Int) + 1) ∧ p = 2 ∧ r = 3 ∧
        s = 0 ∧ t = 1 ∧ 2 ≤ j)) :
    Charges (3*(j+1) + s + 2*t) (j+1) D := by
  rcases h with h | ⟨he, _, _, hs, ht, hj⟩
  · exact ⟨0, by omega⟩
  · exact ⟨1, by omega⟩

/-- Both resource constraints from (4), and the exact rounded
consequence. The division on the right side of the last inequality
is natural-number division before coercion to Int. -/
theorem packingSharp {n k : Nat} {D : Int} (h : Charges n k D) :
    3 * (k : Int) - ((min (k/3) ((n-3*k)/2) : Nat) : Int) ≤ D ∧
    8 * (k : Int) ≤ 3 * D ∧
    (((8*k+2)/3 : Nat) : Int) ≤ D := by
  obtain ⟨b, hb, hn, hd⟩ := h
  have hmin : b ≤ min (k/3) ((n-3*k)/2) :=
    Nat.le_min.mpr ⟨by omega, by omega⟩
  omega

/-! ## Seven-vertex core, Lemma 5

The matching and dominating-set constructions supply hm and hg.
The case analysis at the two triangles and z must supply hC.
The first four counts are leaves, paths, roots with a leaf, and
roots with a path but no leaf. M counts the edges chosen in H-L.
-/

theorem coreCost (s t l a M g gamma mu : Nat)
    (hl : l ≤ s) (ha : a ≤ t)
    (hm : t + l + M ≤ mu) (hg : gamma ≤ t + l + a + g)
    (hC : a + 3*g ≤ 3*M + l) :
    7 ≤ deficit (7+s+2*t) gamma mu ∧
    (deficit (7+s+2*t) gamma mu = 7 →
      s = l ∧ t = a ∧ a + 3*g = 3*M + l ∧
      mu = t+l+M ∧ gamma = t+l+a+g) := by
  unfold deficit
  omega

/-- D₀ is the spanning subgraph's deficit, J is its core component,
and R is the sum of the deficits of all remaining components. -/
theorem coreReduction {D D₀ J R : Int}
    (hm : D₀ ≤ D) (hs : D₀ = J + R) (hj : 7 ≤ J) (hr : 0 ≤ R) :
    7 ≤ D ∧ (D = 7 → D₀ = 7 ∧ J = 7 ∧ R = 0) := by
  omega

/-! ## Universal bound, Section 4

Use n = order, gamma = total domination number, mu = matching number,
ell = minimum local independence number in complement neighborhoods,
f = frequency of the minimum, and k = maximum triangle packing size.

The seven fields of Inputs are the external proof obligations.
* All vertices form a total dominating set, and the minimum is attained.
* For ell = 0 a universal vertex suffices with one neighbor. For ell = 1
  use a minimal cover of the outside set and its distinct private neighbors.
* A nonminimizer leaves a triangle outside its closed neighborhood.
* With two minimizers that triangle contains a nonminimizer, giving
  a second disjoint triangle.
* A unique minimizer gives the seven-vertex subgraph H. The core
  reduction above gives D ≥ 7. The two triangles of H are disjoint.
* The packing estimate is needed only in the range of Lemma 4.
  Its field follows from the middle conclusion of packingSharp.

None of these fields assumes the claimed upper bound on the error.
-/

/-- The numerical hypotheses on graph parameters used to bound the signed error. -/
structure Inputs (n gamma mu ell f k : Nat) : Prop where
  /-- The total domination number is at most the order. -/
  trivial : gamma ≤ n
  /-- At least one vertex attains the minimum local independence number. -/
  attained : 1 ≤ f
  /-- If ell is at most one, the total domination number is at most mu plus one. -/
  small : ell ≤ 1 → gamma ≤ mu + 1
  /-- If ell is at least two and f is less than n, then n is at least four and k is positive. -/
  first : 2 ≤ ell → f < n → 4 ≤ n ∧ 1 ≤ k
  /-- If ell >= 2 and f = 2 < n, then the triangle packing parameter k is at least two. -/
  second : 2 ≤ ell → f < n → f = 2 → 2 ≤ k
  /-- If ell >= 2 and f = 1 < n, then k >= 2 and the deficit is at least seven. -/
  core : 2 ≤ ell → f < n → f = 1 → 2 ≤ k ∧ 7 ≤ deficit n gamma mu
  /-- For n >= 4 and k >= 1, three times the deficit is at least eight times k. -/
  packing : 4 ≤ n → 1 ≤ k → 8 * (k : Int) ≤ 3 * deficit n gamma mu

namespace Inputs

variable {n gamma mu ell f k : Nat}

theorem positive (I : Inputs n gamma mu ell f k) (h : mu + f < gamma) :
    2 ≤ ell ∧ f < n ∧ 4 ≤ n ∧ 1 ≤ k ∧
    8 * (k : Int) ≤ 3 * deficit n gamma mu := by
  have hf := I.attained
  have he : 2 ≤ ell := by
    by_cases hlow : ell ≤ 1
    · have := I.small hlow
      omega
    · omega
  have hn : f < n := by
    have := I.trivial
    omega
  obtain ⟨hn4, hk⟩ := I.first he hn
  exact ⟨he, hn, hn4, hk, I.packing hn4 hk⟩

/-- For f ≥ 3, the single triangle gives D ≥ 3. This stronger version
of the last branch is useful for rounding and for equality. -/
theorem frequencyCases (I : Inputs n gamma mu ell f k) (h : mu + f < gamma) :
    (f = 1 ∧ 2 ≤ k ∧ 7 ≤ deficit n gamma mu) ∨
    (f = 2 ∧ 2 ≤ k ∧ 6 ≤ deficit n gamma mu) ∨
    (3 ≤ f ∧ 1 ≤ k ∧ 3 ≤ deficit n gamma mu) := by
  obtain ⟨he, hn, _, hk, hp⟩ := I.positive h
  by_cases h₁ : f = 1
  · exact .inl ⟨h₁, I.core he hn h₁⟩
  by_cases h₂ : f = 2
  · have hk' := I.second he hn h₂
    exact .inr (.inl ⟨h₂, hk', by omega⟩)
  · have := I.attained
    exact .inr (.inr ⟨by omega, hk, by omega⟩)

theorem cost (I : Inputs n gamma mu ell f k) (h : mu + f < gamma) :
    10 ≤ deficit n gamma mu + 3 * (f : Int) ∧
    (2 ≤ f → 12 ≤ deficit n gamma mu + 3 * (f : Int)) ∧
    (4 ≤ f → 15 ≤ deficit n gamma mu + 3 * (f : Int)) := by
  rcases I.frequencyCases h with ⟨h₁, _, hd⟩ | ⟨h₂, _, hd⟩ | ⟨h₃, _, hd⟩ <;> omega

theorem orderNecessary (I : Inputs n gamma mu ell f k) {u : Nat}
    (hu : 1 ≤ u) (h : mu + f + u ≤ gamma) : 10 + 3*u ≤ n := by
  have hd := (I.cost (by omega)).1
  unfold deficit at hd
  omega

theorem upper (I : Inputs n gamma mu ell f k) :
    gamma ≤ mu + f + cap n := by
  by_cases h : mu + f < gamma
  · have ho := I.orderNecessary (u := gamma - (mu + f)) (by omega) (by omega)
    have hc := (capThreshold n (gamma - (mu + f)) (by omega)).mpr ho
    omega
  · omega

theorem upperSigned (I : Inputs n gamma mu ell f k) :
    error gamma mu f ≤ (cap n : Int) := by
  have h := I.upper
  unfold error
  omega

theorem throughTwelve (I : Inputs n gamma mu ell f k) (hn : n ≤ 12) :
    gamma ≤ mu + f := by
  have hb := I.upper
  have hc := (capZero n).mpr hn
  omega

theorem firstViolation (I : Inputs n gamma mu ell f k) (h : mu + f < gamma) :
    13 ≤ n := I.orderNecessary (u := 1) (by decide) (by omega)

end Inputs

/-! ## Equality after rounding

The next equivalence is purely arithmetic. At positive orders of
attainment the cost D + 3f has to be 10, 11 or 12, according to n.
-/

theorem equalityIff (n gamma mu f : Nat) (hn : 13 ≤ n) :
    error gamma mu f = (cap n : Int) ↔
    deficit n gamma mu + 3*(f : Int) = 10 + (((n-10)%3 : Nat) : Int) := by
  unfold error deficit cap
  omega

theorem positiveAtCap {n gamma mu f : Nat} (hn : 13 ≤ n)
    (he : error gamma mu f = (cap n : Int)) : mu + f < gamma := by
  have hc := (capThreshold n 1 (by decide)).mpr (by omega)
  unfold error at he
  omega

namespace Inputs

variable {n gamma mu ell f k : Nat}

/-- The sharp equality row in Section 5. The triangle packing is
exactly two since three triangles would cost at least eight. -/
theorem equalityOne (I : Inputs n gamma mu ell f k) (hn : 13 ≤ n)
    (hr : n % 3 = 1) (he : error gamma mu f = (cap n : Int)) :
    2 ≤ ell ∧ f < n ∧ f = 1 ∧ deficit n gamma mu = 7 ∧ k = 2 := by
  have h := positiveAtCap hn he
  obtain ⟨hel, hfn, _, _, hp⟩ := I.positive h
  have ht := (equalityIff n gamma mu f hn).mp he
  have hs : deficit n gamma mu + 3*(f : Int) = 10 := by omega
  rcases I.frequencyCases h with ⟨h₁, hk, hd⟩ | ⟨h₂, hk, hd⟩ | ⟨h₃, hk, hd⟩ <;> omega

theorem equalityAtSevenPlus (I : Inputs n gamma mu ell f k)
    (q : Nat) (hq : 2 ≤ q) (hn : n = 7 + 3*q)
    (he : gamma = mu + f + (q-1)) :
    2 ≤ ell ∧ f < n ∧ f = 1 ∧ deficit n gamma mu = 7 ∧ k = 2 := by
  apply I.equalityOne (by omega) (by omega)
  unfold cap error
  omega

theorem atThirteen (I : Inputs n gamma mu ell f k) (hn : n = 13)
    (h : mu + f < gamma) :
    error gamma mu f = 1 ∧ 2 ≤ ell ∧ f = 1 ∧
    deficit n gamma mu = 7 ∧ k = 2 ∧ gamma = mu + 2 := by
  have hc : cap n = 1 := by rw [hn]; decide
  have hu := I.upper
  have he : error gamma mu f = (cap n : Int) := by unfold error; omega
  obtain ⟨hel, _, hf, hd, hk⟩ := I.equalityOne (by omega) (by omega) he
  exact ⟨by omega, hel, hf, hd, hk, by omega⟩

/-- These last two residue statements are necessary profiles only.
They make no existence or graph classification assertion. -/
theorem equalityTwo (I : Inputs n gamma mu ell f k) (hn : 13 ≤ n)
    (hr : n % 3 = 2) (he : error gamma mu f = (cap n : Int)) :
    2 ≤ ell ∧ f = 1 ∧ deficit n gamma mu = 8 ∧ (k = 2 ∨ k = 3) := by
  have h := positiveAtCap hn he
  obtain ⟨hel, _, _, _, hp⟩ := I.positive h
  have ht := (equalityIff n gamma mu f hn).mp he
  have hs : deficit n gamma mu + 3*(f : Int) = 11 := by omega
  rcases I.frequencyCases h with ⟨h₁, hk, hd⟩ | ⟨h₂, hk, hd⟩ | ⟨h₃, hk, hd⟩ <;> omega

theorem equalityZero (I : Inputs n gamma mu ell f k) (hn : 13 ≤ n)
    (hr : n % 3 = 0) (he : error gamma mu f = (cap n : Int)) :
    (f = 1 ∧ deficit n gamma mu = 9 ∧ (k = 2 ∨ k = 3)) ∨
    (f = 2 ∧ deficit n gamma mu = 6 ∧ k = 2) ∨
    (f = 3 ∧ deficit n gamma mu = 3 ∧ k = 1) := by
  have h := positiveAtCap hn he
  obtain ⟨_, _, _, _, hp⟩ := I.positive h
  have ht := (equalityIff n gamma mu f hn).mp he
  have hs : deficit n gamma mu + 3*(f : Int) = 12 := by omega
  rcases I.frequencyCases h with h₁ | h₂ | h₃
  · left
    omega
  · right
    left
    omega
  · right
    right
    omega

end Inputs

/-! ## Attainment arithmetic

The concrete graph constructions have to supply the four parameters
in each row. These lemmas evaluate the error without assuming Inputs.
-/

theorem starAttains (n : Nat) (hn : n ≤ 12) : error 2 1 1 = (cap n : Int) := by
  rw [(capZero n).mpr hn]
  decide

theorem typeIAttains (q t : Nat) (hq : 2 ≤ q) (ht : t ≤ 2) :
    error (2*q+3) (q+3) 1 = (cap (7+3*q+t) : Int) := by
  unfold cap error
  omega

theorem typeIIAttains (q : Nat) (hq : 2 ≤ q) :
    error (2*q+4) (q+4) 1 = (cap (7+3*q) : Int) := by
  unfold cap error
  omega

theorem typeIIIAttains : error 10 7 1 = (cap 16 : Int) := by decide

/-- Conditional form of Theorem 1 for any family of admissible graphs
of a fixed order n. The two existence arguments are separate so a
formal graph development can use its own vertex and edge types. -/
theorem exactEnvelope {G : Type _} (n : Nat) (hn : 3 ≤ n)
    (gamma mu ell f k : G → Nat)
    (bounds : ∀ x, Inputs n (gamma x) (mu x) (ell x) (f x) (k x))
    (stars : 3 ≤ n → n ≤ 12 → ∃ x, gamma x = 2 ∧ mu x = 1 ∧ f x = 1)
    (family : ∀ q t : Nat, 2 ≤ q → t ≤ 2 → n = 7+3*q+t →
      ∃ x, gamma x = 2*q+3 ∧ mu x = q+3 ∧ f x = 1) :
    (∀ x, error (gamma x) (mu x) (f x) ≤ (cap n : Int)) ∧
    (∃ x, error (gamma x) (mu x) (f x) = (cap n : Int)) := by
  refine ⟨fun x => (bounds x).upperSigned, ?_⟩
  by_cases hs : n ≤ 12
  · obtain ⟨x, hg, hm, hf⟩ := stars hn hs
    exact ⟨x, by rw [hg, hm, hf]; exact starAttains n hs⟩
  · obtain ⟨q, t, hq, ht, he, _⟩ := splitOrder n (by omega)
    obtain ⟨x, hg, hm, hf⟩ := family q t hq ht he
    refine ⟨x, ?_⟩
    rw [hg, hm, hf, he]
    exact typeIAttains q t hq ht

end TotalDominationError.WOW281.Arithmetic
