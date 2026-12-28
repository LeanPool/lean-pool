/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Tun

/-! # The nest: what the topological half of (AL) uses about the polynomial

Definitions only (`notes-review/AL-blueprint-B.md`, 4, package T1).
* `NestP`: petals, cusps and the rays at the cusps; this is all that readers, lifts of words and
  C.2 need.
* `Nest`: also the centers of the stars. Behind each field: the package that uses it.
* `Chain`: a finite chain of satellite levels. `NestAng`: the statements on angles for it.
  `NestEx`: a chain gives a `Nest`. **`NestEx` has to be proved: the fields of `Nest` are
  hypotheses everywhere else.**
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Nc
open MLC.StarRot MLC.Prim MLC.Tun MLC.LitRen

noncomputable section

/-- petals are numbered by `ZMod (q * p)`, flowers by `ZMod p` -/
abbrev Pt (p q : ℕ) := ZMod (q * p)
/-- Project the cycle index to the index of its flower. -/
def fl {p q : ℕ} (i : Pt p q) : ZMod p := ZMod.castHom (dvd_mul_left p q) (ZMod p) i

/-- `x` and `y` are neighbours for the set of angles `S`: nothing of `S` is strictly between them -/
def Nb (S : Set ℝ) (x y : ℝ) : Prop := ∀ s ∈ S, s ∉ Ioo (min x y) (max x y)
/-- the set `A` of angles lies in the arc `(u, v)` of the circle -/
def InA (A : Set ℝ) (u v : ℝ) : Prop := ∀ x ∈ A, ∃ n : ℤ, x + n ∈ Ioo u v

/-- all angles that land at `z` -/
def An (r : ℝ → ℝ → ℂ) (z : ℂ) : Set ℝ := {x | Ld r x z}
/-- `y` separates `A` from `B`: two rays at `y` -/
def SepA (r : ℝ → ℝ → ℂ) (y : ℂ) (A B : Set ℝ) : Prop :=
  ∃ u v, Ld r u y ∧ Ld r v y ∧ u < v ∧ v < u + 1 ∧ InA A u v ∧ InA B v (u + 1)

/-- **The plane part.** `K i` petals, `a j` cusps, `θ i` the rays at the cusps. -/
structure NestP (c : ℂ) (r : ℝ → ℝ → ℂ) (p q : ℕ) [NeZero p] [NeZero q] (K : Pt p q → Set ℂ)
    (a : ZMod p → ℂ) (θ : Pt p q → ℝ) : Prop where
  dyn : ∃ g, Dyn r (fill c) (f c) g
  cpt : ∀ i, IsCompact (K i)
  conn : ∀ i, IsConnected (K i)
  sub : ∀ i, K i ⊆ fill c
  crit : (0 : ℂ) ∈ K 0
  mem : ∀ i, a (fl i) ∈ K i
  pre : ∀ i, f c ⁻¹' K (i + 1) = K i ∪ {z | -z ∈ K i}
  sym : ∀ z ∈ K 0, -z ∈ K 0
  touch : ∀ i j, i ≠ j → fl i = fl j → K i ∩ K j = {a (fl i)}
  disj : ∀ i j, fl i ≠ fl j → Disjoint (K i) (K j)
  /-- a petal and the opposite of another one meet at most in `-a 0` -/
  fan : ∀ i j, i ≠ 0 → ∀ z ∈ K j, -z ∈ K i → z = -a 0
  /-- the cusp is not a cut point -/
  cut : ∀ i, IsPreconnected (K i \ {a (fl i)})
  cyc : ∀ j, f c (a j) = a (j + 1)
  land : ∀ i, Ld r (θ i) (a (fl i))
  dbl : ∀ i, ∃ n : ℤ, θ (i + 1) = 2 * θ i + n
  ang_inj : ∀ i j, ∀ n : ℤ, θ i = θ j + n → i = j

/-- **All that is used about the polynomial.** `Z`: the centers of the stars. -/
structure Nest (c : ℂ) (r : ℝ → ℝ → ℂ) (p q : ℕ) [NeZero p] [NeZero q] (K : Pt p q → Set ℂ)
    (a : ZMod p → ℂ) (θ : Pt p q → ℝ) (Z : Set ℂ) : Prop extends NestP c r p q K a θ where
  /-- T6 -/
  sur : ∀ z ∉ fill c, ∃ x t, 0 < t ∧ z = r x t
  /-- T6 -/
  full : ∀ i, IsPreconnected (K i)ᶜ
  /-- T7 -/
  all : ∀ x j, Ld r x (a j) → ∃ i, fl i = j ∧ ∃ n : ℤ, x = θ i + n
  /-- T6 -/
  z_fin : Z.Finite
  /-- T10 -/
  z_sub : Z ⊆ fill c
  /-- T4 -/
  z_map : MapsTo (f c) Z Z
  /-- T7, T10 -/
  z_off : ∀ z ∈ Z, ∀ i, z ∉ K i
  /-- T6 -/
  z_ang : ∀ z ∈ Z, ((fun x : ℝ => Int.fract x) '' An r z).Finite
  /-- V1 (T7): of the two preimages of a ray at a center exactly one is a ray at a center -/
  z_one :
    ∀ z ∈ Z, ∀ x, Ld r x z → ((∃ y ∈ Z, Ld r (x / 2) y) ↔ ¬∃ y ∈ Z, Ld r (x / 2 + 1 / 2) y)
  /-- T10 -/
  sepF : ∀ i j, i ≠ j → ∃ z ∈ Z, SepA r z (An r (a i)) (An r (a j))
  /-- T10 -/
  sepZ : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → ∃ j, SepA r (a j) (An r z) (An r z')
  /-- T7: the start of the induction, at the flower of the critical value -/
  char :
    2 ≤ p →
      ∃ z ∈ Z,
        ∃ u v,
          Ld r u z ∧
            Ld r v z ∧
              u < v ∧
                v < u + 1 ∧ InA (An r (a 1)) u v ∧ ∀ z' ∈ Z, ∀ x, Ld r x z' → x ∉ Ioo u v
  /-- T7, T9: `char` says nothing for `p = 1` -/
  one : p = 1 → Z = ∅
  /--
  B2 of the first half: two petals of one flower are in different sectors of the rays at its cusp
  -/
  sect :
    ∀ i j,
      i ≠ j →
        fl i = fl j →
          ∀ z ∈ K i,
            z ≠ a (fl i) →
              ∀ w ∈ K j,
                w ≠ a (fl i) →
                  w ∉
                    connectedComponentIn
                      (⋃ l ∈ {l : Pt p q | fl l = fl i}, ry r (a (fl i)) (θ l))ᶜ z

/--
levels `1, …, N`, of periods `n 1 ∣ n 2 ∣ …`, `n 0 = 1`; `y k` is the landing point of `t k` and
`t' k`
-/
structure Chain (c : ℂ) (N : ℕ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ) : Prop where
  pos : 1 ≤ N
  zero : n 0 = 1
  lt : ∀ k < N, n k < n (k + 1) ∧ n k ∣ n (k + 1)
  po : ∀ k < N, Po (n (k + 1)) (t (k + 1)) (t' (k + 1)) (ρ (k + 1))
  mem : ∀ k < N, c ∈ Co (n (k + 1)) (t (k + 1)) (t' (k + 1)) (ρ (k + 1)) ∧ c ≠ ρ (k + 1)
  sat : ∀ k < N, SameOrb (t (k + 1)) (t' (k + 1))
  land :
    ∀ k < N, Ld (Btt.Rb c) (t (k + 1)) (y (k + 1)) ∧ Ld (Btt.Rb c) (t' (k + 1)) (y (k + 1))
  /-- no level between two consecutive ones -/
  next : ∀ k < N, ∀ m s s' u, n k < m → m < n (k + 1) → Po m s s' u → c ∉ Co m s s' u
/-- the centers: the orbits of `y 1, …, y (N - 1)`. The cusps are the orbit of `y N`. -/
def Cen (c : ℂ) (N : ℕ) (y : ℕ → ℂ) : Set ℂ := {z | ∃ k, 1 ≤ k ∧ k < N ∧ ∃ i, z = (f c)^[i] (y k)}
/-- The angular separation and orbit-period properties of the nested configuration. -/
def NestAng : Prop :=
  ∀ (c : ℂ) (N : ℕ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ),
    Chain c N n t t' ρ y →
      -- periods of the points
      (∀ k < N, minimalPeriod (f c) (y (k + 1)) = n k) ∧
        -- two flowers are separated by a center
        (∀ i j,
            (f c)^[i] (y N) ≠ (f c)^[j] (y N) →
              ∃ z ∈ Cen c N y,
                SepA (Btt.Rb c) z (An (Btt.Rb c) ((f c)^[i] (y N)))
                  (An (Btt.Rb c) ((f c)^[j] (y N)))) ∧
          -- two centers are separated by the rays at a cusp
          (∀ z ∈ Cen c N y,
              ∀ z' ∈ Cen c N y,
                z ≠ z' →
                  ∃ i,
                    SepA (Btt.Rb c) ((f c)^[i] (y N)) (An (Btt.Rb c) z)
                      (An (Btt.Rb c) z')) ∧
            -- The sector at level `N - 1` contains the critical value’s flower and
            -- excludes the rays of centers.
            (2 ≤ N →
              InA (An (Btt.Rb c) (y N)) (t (N - 1)) (t' (N - 1)) ∧
                ∀ z ∈ Cen c N y, ∀ x, Ld (Btt.Rb c) x z → x ∉ Ioo (t (N - 1)) (t' (N - 1)))
/--
**T1**: a chain gives a nest. `p = n (N - 1)` flowers with `q = n N / p` petals; `y N` is the cusp
at the critical value.
-/
def NestEx : Prop :=
  ∀ (c : ℂ) (N : ℕ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ),
    Chain c N n t t' ρ y →
      ∀ (p q : ℕ) [NeZero p] [NeZero q],
        p = n (N - 1) →
          q * p = n N →
            ∃ θ : Pt p q → ℝ,
              Nest c (Btt.Rb c) p q (fun i => (f c)^[i.val] '' Kn c (q * p))
                (fun j => (f c)^[(j - 1).val] (y N)) θ (Cen c N y)
end
end MLC.Nc
