/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Covariance
public import LeanPool.PlanarHalvingLines.MutualInfo.Weights
public import LeanPool.PlanarHalvingLines.MutualInfo.Lemma7_3
public import LeanPool.PlanarHalvingLines.Likelihood
public import LeanPool.PlanarHalvingLines.Prop7_1.CoverAbstract

/-! # Cells, admissibility and covers for Proposition 7.1 -/

@[expose] public section

noncomputable section

open Finset

namespace Halving
namespace Prop71

section

variable {Ω : Type} [Fintype Ω] (σ : Ω → ℝ) (x y S : Ω → ℝ) (n : Ω → ℕ)

open Classical in
/-- The scell given by `Covariance.dcell i (S f)`. -/
def scell (i : ℕ) (f : Ω) : ℤ := Covariance.dcell i (S f)

open Classical in
/-- The xcell given by `Covariance.dcell j (x f)`. -/
def xcell (j : ℕ) (f : Ω) : ℤ := Covariance.dcell j (x f)

open Classical in
/-- The zv given by `Covariance.Zfun S x y i`. -/
def Zv (i : ℕ) : Ω → ℝ := Covariance.Zfun S x y i

open Classical in
/-- The numerical rset used in the prop7 1 estimate. -/
def Rset (A : ℝ) (j : ℕ) (f : Ω) : Set Ω :=
  {f' | scell S (n f) f' = scell S (n f) f ∧ xcell x j f' = xcell x j f ∧
    |Zv x y S (n f) f' - Zv x y S (n f) f| ≤ A / 2 ^ (n f + j)}

open Classical in
/-- The numerical admissible used in the prop7 1 estimate. -/
def Admissible (Λ : ℝ) (K j : ℕ) (f : Ω) : Prop :=
  (2 : ℝ) ^ (-(Λ * K)) ≤ Covariance.mass σ {f' | xcell x (j + 1) f' = 2 * xcell x j f} ∧
  (2 : ℝ) ^ (-(Λ * K)) ≤ Covariance.mass σ {f' | xcell x (j + 1) f' = 2 * xcell x j f + 1}

open Classical in
/-- The cstar given by `-Real.logb 2 (1 - α)`. -/
def cstar (α : ℝ) : ℝ := -Real.logb 2 (1 - α)

open Classical in
/-- The nu given by `cstar α * g / 8`. -/
def nu (α g : ℝ) : ℝ := cstar α * g / 8

end

variable {Ω ρ : Type} [Fintype Ω]

section Data

variable (σ : Ω → ℝ) (P : Ω → ρ) (x y S : Ω → ℝ) (n : Ω → ℕ) (balanced : ℕ → ℤ → Prop)

open Classical in
/-- The hyp data used by `Prop7_1`, carrying `nonneg`, `total`, `x_mem`, `S_mem`, `xy_P`. -/
structure Hyp (K : ℕ) : Prop where
  nonneg : ∀ f, 0 ≤ σ f
  total : ∑ f, σ f = 1
  x_mem : ∀ f, 0 ≤ x f ∧ x f < 1
  S_mem : ∀ f, 0 ≤ S f ∧ S f < 1
  xy_P : ∀ f f', P f = P f' → x f = x f' ∧ y f = y f'
  balanced_lt : ∀ f i, balanced i (scell S i f) → i < n f
  balanced_K : ∀ f, ((range (n f)).filter (fun i => balanced i (scell S i f))).card ≤ K

open Classical in
/-- The numerical good used in the prop7 1 estimate. -/
def good (α γ : ℝ) (r0 : ℕ) (i : ℕ) (f : Ω) : Prop :=
  balanced i (scell S i f) ∧ ∃ kL kR : ℤ, kL / 2 ^ r0 = 2 * scell S i f ∧
    kR / 2 ^ r0 = 2 * scell S i f + 1 ∧
    α * Covariance.mass σ {f' | P f' = P f ∧ scell S i f' = scell S i f} ≤
      Covariance.mass σ {f' | P f' = P f ∧ scell S (i + 1 + r0) f' = kL} ∧
    α * Covariance.mass σ {f' | P f' = P f ∧ scell S i f' = scell S i f} ≤
      Covariance.mass σ {f' | P f' = P f ∧ scell S (i + 1 + r0) f' = kR} ∧
    γ * 2 ^ (r0 + 1) ≤ (kR : ℝ) - kL - 1

open Classical in
/--
The filtered set `(range (n f)).filter (fun i => good σ P S balanced α γ r0 i f)` used by
`Prop7_1`.
-/
def Gset (α γ : ℝ) (r0 : ℕ) (f : Ω) : Finset ℕ :=
  (range (n f)).filter (fun i => good σ P S balanced α γ r0 i f)

open Classical in
/-- The wv given by `Covariance.Wfun S x y j`. -/
def Wv (j : ℕ) : Ω → ℝ := Covariance.Wfun S x y j

open Classical in
/-- The uniform condition on cover used in the prop7 1 argument. -/
def Cover (α γ : ℝ) (r0 B : ℕ) (ν Λ : ℝ) (K : ℕ) (f : Ω) (a : ℝ) : Prop :=
  ∀ E : Finset ℕ, (∀ p ∈ E, p + B ≤ n f) → (∀ p ∈ E, ∀ p' ∈ E, p < p' → p + B ≤ p') →
    a ≤ E.card * ((B : ℝ) + 4 * Real.logb 2 B) + ν * K +
      Λ * (((Gset σ P S n balanced α γ r0 f).filter (fun i => ∀ p ∈ E, ¬ (p ≤ i ∧ i < p + B))).card)

end Data

section Labels

variable (σ : Ω → ℝ) (P : Ω → ρ) (x y S : Ω → ℝ)

open Classical in
/-- The ccell given by `if 0 ≤ t ∧ t < 1 then (Covariance.dcell j t).toNat else 0`. -/
def ccell (j : ℕ) (t : ℝ) : ℕ := if 0 ≤ t ∧ t < 1 then (Covariance.dcell j t).toNat else 0

open Classical in
/-- The xn given by `ccell j (x f)`. -/
def Xn (j : ℕ) (f : Ω) : ℕ := ccell j (x f)

open Classical in
/-- The sn given by `ccell i (S f)`. -/
def Sn (i : ℕ) (f : Ω) : ℕ := ccell i (S f)

open Classical in
/-- The gc given by `Covariance.gcell t ((2 : ℝ) ^ k) v`. -/
def gc (t : ℝ) (k : ℤ) (v : ℝ) : ℤ := Covariance.gcell t ((2 : ℝ) ^ k) v

open Classical in
/-- The l u given by `(Xn x j f, Sn S i f, gc (θW j) ((B : ℤ) - i - j) (Wv x y S j f))`. -/
def lU (θW : ℕ → ℝ) (B : ℕ) (j i : ℕ) (f : Ω) : ℕ × ℕ × ℤ :=
  (Xn x j f, Sn S i f, gc (θW j) ((B : ℤ) - i - j) (Wv x y S j f))

open Classical in
/-- The l a given by `(Sn S (i + r) f, gc (θW j) (-((i + j + r : ℕ) : ℤ)) (Wv x y S j f))`. -/
def lA (θW : ℕ → ℝ) (r : ℕ) (j i : ℕ) (f : Ω) : ℕ × ℤ :=
  (Sn S (i + r) f, gc (θW j) (-((i + j + r : ℕ) : ℤ)) (Wv x y S j f))

open Classical in
/-- The l v given by `(Sn S i f, Xn x j f, gc (θZ i) ((B : ℤ) - i - j) (Zv x y S i f))`. -/
def lV (θZ : ℕ → ℝ) (B : ℕ) (i j : ℕ) (f : Ω) : ℕ × ℕ × ℤ :=
  (Sn S i f, Xn x j f, gc (θZ i) ((B : ℤ) - i - j) (Zv x y S i f))

open Classical in
/-- The l y given by `(Xn x (j + r) f, gc (θZ i) (-((i + j + r : ℕ) : ℤ)) (Zv x y S i f))`. -/
def lY (θZ : ℕ → ℝ) (r : ℕ) (i j : ℕ) (f : Ω) : ℕ × ℤ :=
  (Xn x (j + r) f, gc (θZ i) (-((i + j + r : ℕ) : ℤ)) (Zv x y S i f))
open Classical in
/--
The l g given by `(Sn S i f, Xn x j f, gc (θW j) ((B : ℤ) - i - j) (Wv x y S j f), Xn x (j +
r) f)`.
-/
def lG (θW : ℕ → ℝ) (B r : ℕ) (i j : ℕ) (f : Ω) : ℕ × ℕ × ℤ × ℕ :=
  (Sn S i f, Xn x j f, gc (θW j) ((B : ℤ) - i - j) (Wv x y S j f), Xn x (j + r) f)

open Classical in
/-- The numerical dij used in the prop7 1 estimate. -/
def Dij (θW θZ : ℕ → ℝ) (B r i j : ℕ) (f : Ω) : ℝ :=
  MutualInfo.klCond σ (lA x y S θW r j i) (Xn x (j + r)) (lU x y S θW B j i) f +
    MutualInfo.condExp σ (lG x y S θW B r i j) (fun f' =>
      if lV x y S θZ B i j f' = lV x y S θZ B i j f then
        MutualInfo.klCond σ (Sn S (i + r)) (lY x y S θZ r i j) (lV x y S θZ B i j) f'
      else 0) f

open Classical in
/-- The g ps given by `(P f, Sn S i f)`. -/
def gPS (i : ℕ) (f : Ω) : ρ × ℕ := (P f, Sn S i f)
open Classical in
/-- The cand given by `Sn S (i + 1 + r0) f = 2 ^ (r0 + 1) * Sn S i f + (m : ℕ)`. -/
def cand (r0 i : ℕ) (m : Fin (2 ^ (r0 + 1))) (f : Ω) : Prop :=
  Sn S (i + 1 + r0) f = 2 ^ (r0 + 1) * Sn S i f + (m : ℕ)
open Classical in
/--
The sep fail given by `Likelihood.SepExc σ (lV x y S θZ B i) (gPS P S i) Nj (2 ^ (r0 + 1))
(cand S r0 i) α ω f`.
-/
def SepFail (θZ : ℕ → ℝ) (B r0 Nj i : ℕ) (α ω : ℝ) (f : Ω) : Prop :=
  Likelihood.SepExc σ (lV x y S θZ B i) (gPS P S i) Nj (2 ^ (r0 + 1)) (cand S r0 i) α ω f
open Classical in
/--
The l r given by `(Sn S k f, Xn x j f, gc (θZ k) ((B : ℤ) + (c / 2 : ℕ) - i - j) (Zv x y S k
f))`.
-/
def lR (θZ : ℕ → ℝ) (B c k i : ℕ) (j : ℕ) (f : Ω) : ℕ × ℕ × ℤ :=
  (Sn S k f, Xn x j f, gc (θZ k) ((B : ℤ) + (c / 2 : ℕ) - i - j) (Zv x y S k f))

open Classical in
/-- The existence condition on rat fail used in the prop7 1 argument. -/
def RatFail (θZ : ℕ → ℝ) (B c Nj k i : ℕ) (f : Ω) : Prop :=
  ∃ j ≤ Nj, (2 : ℝ) ^ (10 * Real.logb 2 B) * Likelihood.pv σ (gPS P S k) (Sn S i) (Sn S i f) f <
    Likelihood.pv σ (lR x y S θZ B c k i j) (Sn S i) (Sn S i f) f
end Labels

open Classical in
/-- The grid functions of type `(Fin Jmax → Fin (2 ^ (q + p))) × (Fin Imax → Fin (2 ^ (q + p)))`. -/
abbrev Grid (Jmax Imax q p : ℕ) := (Fin Jmax → Fin (2 ^ (q + p))) × (Fin Imax → Fin (2 ^ (q + p)))
open Classical in
/-- The θw given by `if h : j < Jmax then ((ζ.1 ⟨j, h⟩ : ℕ) : ℝ) / 2 ^ q else 0`. -/
def θW {Jmax Imax q p : ℕ} (ζ : Grid Jmax Imax q p) (j : ℕ) : ℝ :=
  if h : j < Jmax then ((ζ.1 ⟨j, h⟩ : ℕ) : ℝ) / 2 ^ q else 0

open Classical in
/-- The θz given by `if h : i < Imax then ((ζ.2 ⟨i, h⟩ : ℕ) : ℝ) / 2 ^ q else 0`. -/
def θZ {Jmax Imax q p : ℕ} (ζ : Grid Jmax Imax q p) (i : ℕ) : ℝ :=
  if h : i < Imax then ((ζ.2 ⟨i, h⟩ : ℕ) : ℝ) / 2 ^ q else 0

open Classical in
/-- The p g given by `1 / ((2 : ℝ) ^ (q + p)) ^ (Jmax + Imax)`. -/
def pG (Jmax Imax q p : ℕ) : ℝ := 1 / ((2 : ℝ) ^ (q + p)) ^ (Jmax + Imax)

section Except

variable (x y S : Ω → ℝ)

open Classical in
/-- The numerical int e used in the prop7 1 estimate. -/
def IntE (θW θZ : ℕ → ℝ) (ε₀ : ℝ) (B c i j k : ℕ) (f : Ω) : Prop :=
  ¬ Covariance.Interior (θW j) (2 ^ ((B : ℤ) - i - j)) ε₀ (Wv x y S j f) ∨
  ¬ Covariance.Interior (θZ i) (2 ^ ((B : ℤ) - i - j)) ε₀ (Zv x y S i f) ∨
  ¬ Covariance.Interior (θZ k) (2 ^ ((B : ℤ) + (c / 2 : ℕ) - i - j)) (3 / 2 ^ (c / 2))
      (Zv x y S k f) ∨
  ¬ Covariance.Interior (θW j) (2 ^ ((c : ℤ) - ((i - B : ℕ) : ℤ) - j)) ((2 ^ (c / 2) + 2) / 2 ^ c)
      (Wv x y S j f)

open Classical in
/-- The fij given by `Covariance.fval σ S x y θWj c j i f`. -/
def fij (σ : Ω → ℝ) (θWj : ℝ) (c j : ℕ) (i : ℕ) (f : Ω) : ℝ :=
  Covariance.fval σ S x y θWj c j i f

end Except

section First

variable (S : Ω → ℝ) (balanced : ℕ → ℤ → Prop)

open Classical in
/-- The existence condition `∃ k ∈ Ico (i - B) i, balanced k (scell S k f)`. -/
def hasBalanced (B i : ℕ) (f : Ω) : Prop := ∃ k ∈ Ico (i - B) i, balanced k (scell S k f)
open Classical in
/--
The k of given by `if h : ∃ k, k ∈ Ico (i - B) i ∧ balanced k (scell S k f) then Nat.find h
else i`.
-/
def kOf (B i : ℕ) (f : Ω) : ℕ :=
  if h : ∃ k, k ∈ Ico (i - B) i ∧ balanced k (scell S k f) then Nat.find h else i

end First

open Classical in
/-- The uniform condition on eq7 13 concl used in the prop7 1 argument. -/
def Eq713Concl (Ω : Type) [Fintype Ω] (c : ℕ) (ε₀ γ κ₀ ω χ C12 : ℝ) (B r : ℕ) : Prop :=
  ∀ (σ : Ω → ℝ) (s x y : Ω → ℝ) (f : Ω) (i j k : ℕ) (θW θZi θZk : ℝ)
    (ah : Ω → ℕ) (bh : Ω → ℕ) (wh : Ω → ℤ) (zh : Ω → ℤ) (β₁ β₂ : ℕ) (J₁ J₂ : Set ℝ),
    Covariance.Lemma7_2Local ε₀ γ κ₀ ω χ B r σ s x y f i j θW θZi ah bh wh zh β₁ β₂ J₁ J₂ →
    B ≤ i → k ≤ i → i ≤ k + B →
    Covariance.Interior θZk (2 ^ ((B : ℤ) + (c / 2 : ℕ) - i - j)) (3 / 2 ^ (c / 2))
      (Covariance.Zfun s x y k f) →
    Covariance.Interior θW (2 ^ ((c : ℤ) - ((i - B : ℕ) : ℤ) - j)) ((2 ^ (c / 2) + 2) / 2 ^ c)
      (Covariance.Wfun s x y j f) →
    (B : ℝ) - Real.logb 2 C12 -
        Real.logb 2 (Covariance.mass σ (Covariance.cellEv s i f ∩ Covariance.Gev s x y θZk B c i
            j k f) /
          Covariance.mass σ (Covariance.Gev s x y θZk B c i j k f)) ≤
      Covariance.fval σ s x y θW c j i f - Covariance.fval σ s x y θW c j (i - B) f
end Prop71
end Halving
