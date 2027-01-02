/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Witt.Rows
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Witt.Jet
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.Tile.Box

/-! # Lemmas on jet rows -/

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt
open NumberField OAI.NumberTheory.RankCircuits
open scoped TensorProduct

universe u

section
variable {p : Nat.Primes}

@[simp]
lemma Row.phi_zero {D : Type*} [AddCommGroup D] (r : Row p D) : r.phi 0 = r := by
  cases r with
  | mk k f h =>
    have : (fun x => W.phi 0 (f x)) = f := funext fun _ => W.phi_zero _
    simpa only [Row.phi, Row.mk.injEq, true_and] using this

variable {F : Type} [Field F] (σ : F →+* Cp p)

lemma jet_anti (j : ℤ) (q : ℕ) : Antitone (jet σ j q) := by
  intro a b hab x hx
  simp only [mem_jet, jetIdeal, Ideal.mem_iInf] at hx ⊢
  intro c hc
  exact hx c (hc.trans hab)

/-- Row lists that convert successfully for all ghost-index shifts,
including after the code reduction. The bound to use is
`cap = (k - q + 1) log p`, for a p^k code and k ≥ q. -/
def Converts [NumberField F] (q : ℕ) (cap : ℝ) {n : ℕ}
    (rs : List (Row p (OAI.NumberTheory.HeckeWeil.Tile.Box F n))) : Prop :=
  ∀ (j : ℤ) (a : ℝ), (p.val : ℝ)^j * a ≤ cap →
    let l := Rows.uniform (rs.map fun r => r.phi (-j)) a
    (l.comp (OAI.NumberTheory.HeckeWeil.Tile.code F n)).ker = jet σ j q a ∧
      l.ker = (jet σ j q a).map (ambMap p (OAI.NumberTheory.HeckeWeil.Tile.code F n))

variable {σ}

lemma Converts.ker_code [NumberField F] {q n : ℕ} {cap : ℝ}
    {rs : List (Row p (OAI.NumberTheory.HeckeWeil.Tile.Box F n))} (h : Converts σ q cap rs)
    {a : ℝ} (ha : a ≤ cap) :
    ((Rows.uniform rs a).comp (OAI.NumberTheory.HeckeWeil.Tile.code F n)).ker = jet σ 0 q a := by
  simpa using (h 0 a (by simpa)).1

end

/-- Compatibility with WTag bundled as a service. -/
class JetForceAPI : Prop where
  force {p : Nat.Primes} {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      {B : Type u} [NormedCommRing B] [WBase B] [NormedAlgebra (Cp p) B]
      {σ : F →+* Cp p} {q : ℕ} {ι : Type} [Fintype ι]
      (x : ι → 𝓞 F) (y : ι → W p B)
      (h : (∑ i, y i ⊗ₜ[ℤ] x i) ∈ W.branch σ 0 ^ q)
      (r : Row p (𝓞 F)) (a : ℝ)
      (hr : jet σ 0 q a ≤ r.ker a) :
    W.Deep r.k a (∑ i, y i * W.scalar B (r.val (x i)))

/-- Jet laws and conversion. -/
class JetRowAPI : Prop where
  length {p : Nat.Primes} {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      (σ : F →+* Cp p) (j : ℤ) (q : ℕ) (a : ℝ) :
    colength (jet σ j q a) = q * max a 0
  /-- Improved cost for raising coordinate tests while already imposing
  branch. In fact the estimate holds for arbitrary rows through q digits. -/
  increment {p : Nat.Primes} {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      (σ : F →+* Cp p) (q : ℕ)
      (rs : List (Row p (𝓞 F))) (hrs : ∀ r ∈ rs, r.k ≤ q)
      {a b : ℝ} (hab : a ≤ b) (hb : b ≤ Real.log p.val) :
    colength (jet σ 0 q b ⊓ (Rows.uniform rs b).ker)
      - colength (jet σ 0 q b ⊓ (Rows.uniform rs a).ker)
      ≤ ((Module.finrank ℚ F : ℝ) * q - q) * (max b 0 - max a 0)
  conversion {p : Nat.Primes} {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      (σ : F →+* Cp p) {q k : ℕ} (hk : q ≤ k) {n : ℕ} (hn : n = p.val^k) :
    ∃ rs : List (Row p (OAI.NumberTheory.HeckeWeil.Tile.Box F n)),
      Converts σ q (((k : ℝ) - q + 1) * Real.log p.val) rs

end OAI.NumberTheory.BSD.RADCOM.Witt
