/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.Code

/-! Section and code facts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

/-- Code properties of sections: injectivity of torsion evaluation, detection by more than `d`
points and interpolation on fewer than `d`. -/
class CodeFacts : Prop where
  evalT_injective (L : Line M) : Function.Injective (evalTLin L)
  evalTs_injective {I : Type} (L : Line (mp I)) : Function.Injective (evalTsLin L)
  code_detect {L : Line M} {d} (h : IsTwist L d)
      {u} (hu : u ∈ code L)
      {S : Finset Γ} (hS : d < S.card) (hz : ∀ x ∈ S, u x = 0) : u = 0
  code_surj {L : Line M} {d} (h : IsTwist L d)
      {S : Finset Γ} (hS : (S.card : ℤ) < d) (v : S → KB) :
      ∃ u ∈ code L, ∀ x : S, u x = v x
  code_finite {L : Line M} {d} (h : IsTwist L d) :
      Module.Finite KB (code L)
  code_finrank {L : Line M} {d} (h : IsTwist L d) (hd : 0 < d) :
      Module.finrank KB (code L) = d.toNat
  code_div {L : Line M} {d} (h : IsTwist L d)
      {D : Finset Γ} (hD : (D.card : ℤ) = d)
      {u} (hu : u ∈ code L) (hz : ∀ x, u x = 0 ↔ x ∈ D)
      {G : Line M} {v} (hv : v ∈ code (L+G)) (hzv : ∀ x ∈ D, v x = 0) :
      ∃ w ∈ code G, u * w = v
  boost {L : Line M} {d} (h : IsTwist L d) (hd : 2 ≤ d) (S : Finset Γ) :
      ∃ D : Finset Γ, (D.card : ℤ) = d ∧ Disjoint D S ∧
        ∃ s ∈ L.sects, ∀ x, evalT s x = 0 ↔ x ∈ D
  codeP_finite {I : Type} [Fintype I] {L : Line (mp I)} {T} (h : IsMat L T) :
      Module.Finite KB (codeP L)
  surf_finrank {L : Line surf} {B} (h : IsMat L B) (hp : BinPos B) :
      Module.finrank KB (codeP L) = B.det.toNat

  code_deck [DecidableEq Γ] (n : ℕ) [NeZero n] :
      ∃ (J : Γ.grid n → Line M) (u : Γ.grid n → Γ → KB),
        (∀ i, IsTwist (J i) 0) ∧
        (∀ x : Γ, ∃ v : Matrix (Γ.grid n) (Γ.zfiber n x) KB,
          v * Matrix.of (fun (y : Γ.zfiber n x) i => u i y.val) = 1 ∧
          Matrix.of (fun (y : Γ.zfiber n x) i => u i y.val) * v = 1)
        ∧ ∀ (i : Γ.grid n) (L : Line M), ∀ s ∈ code (L + J i),
          u i * (fun y => s (n • y)) ∈ code (L.pull (stepM 0 n))

  sections_pencil {H L : Line M} {d} (h : IsTwist (L-H) d) (hd : 0 < d)
      {p q s : M.Fn} (hp : p ∈ H.sects) (hq : q ∈ H.sects) (hpq : IsCoprime p q)
      (hs : s ∈ (L+H).sects) :
      ∃ u ∈ L.sects, ∃ v ∈ L.sects, p*u + q*v = s
  surf_pencil {H L : Line surf} {B} (h : IsMat (L-H) B) (hd : BinPos B)
      {p q s : surf.Fn} (hp : p ∈ H.sects) (hq : q ∈ H.sects) (hpq : IsCoprime p q)
      (hs : s ∈ (L+H).sects) :
      ∃ u ∈ L.sects, ∃ v ∈ L.sects, p*u + q*v = s

end OAI.NumberTheory.BSD.RADCOM.C11EC
