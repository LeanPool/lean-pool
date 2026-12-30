/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.EC.Ore
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.EC.Squid
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.North.Current

/-! # The fixed field of a sign character and Q(sqrt 5) -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open North

lemma rational {x : QB} (h : ∀ g : GQ, g x = x) : ∃ q : ℚ, (q : QB) = x := by
  obtain ⟨q,e⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed x).mpr h)
  exact ⟨q, by simpa using e⟩

namespace Grotto

open Squid

/-- The prime number 2, as an element of `Nat.Primes`. -/
def two : Nat.Primes := ⟨2,by decide⟩
/-- The element of `GQ` obtained by localizing the Frobenius `frob two` at the prime 2. -/
def swap : GQ := loc two (frob two)

lemma det_swap : (cycl₁ p5 swap : ZMod p5) = 2 := by
  rw [swap,cycl₁_frob (by decide),two]; rfl

lemma amber_swap : amber swap = -1 := by
  apply Units.ext
  change (cycl₁ p5 swap : ZMod p5)^2 = -1
  rw [det_swap]
  decide

/-- The subfield of `QB` fixed by the kernel of the character `amber`. -/
def goldfield : Subfield QB :=
  (IntermediateField.fixedField amber.ker).toSubfield

lemma mem (x : QB) : x ∈ goldfield ↔ ∀ g, amber g = 1 → g x = x :=
  IntermediateField.mem_fixedField_iff ..

lemma swap_mem {x : QB} (h : x ∈ goldfield) : swap x ∈ goldfield := by
  refine (mem _).mpr fun g hg => ?_
  have e := (mem _).mp h (swap⁻¹ * g * swap) (by simp [hg])
  simpa using congrArg swap e

/-- The restriction of the Galois element `swap` to a ring endomorphism of `goldfield`. -/
def bat : goldfield →+* goldfield :=
  ((swap : QB →+* QB).comp goldfield.subtype).codRestrict _ fun x => swap_mem x.prop

/-- The element `1 + 2 * (ζ₅ + ζ₅^4)` of `QB`, built from a fifth root of unity. -/
def radical : QB := 1 + 2 * (zeta 5 + zeta 5 ^ 4)

lemma fpow : zeta 5 ^ 5 = 1 := (primitive_zeta (by decide)).pow_eq_one
lemma fnon : zeta 5 ≠ 1 := (primitive_zeta (by decide)).ne_one (by decide)

lemma radmem : radical ∈ goldfield := by
  refine (mem _).mpr fun g hg => ?_
  rw [radical,map_add,map_one,map_mul,map_ofNat,map_add,map_pow,cycl₁_pow p5 g fpow]
  rcases unit_cases hg with e|e
  · rw [e, Units.val_one, root_one fpow]
  · rw [e,show ((-1 : (ZMod p5)ˣ) : ZMod p5).val = 4 by decide]
    kron_ideal [fpow]

/-- The `Gold` structure on `goldfield`, with `bat` as its involution fixing exactly the rationals.
-/
def gold : Gold goldfield where
  turn := bat
  twice x := Subtype.ext ((mem _).mp x.prop (swap*swap) (by rw [map_mul,amber_swap]; simp))
  descend {x} h := by
    have f (g : GQ) : g (x : QB) = x := by
      rcases amber_cases g with e|e
      · exact (mem _).mp x.prop g e
      · have s : swap (x : QB) = x := congrArg Subtype.val h
        simpa [s] using ((mem _).mp x.prop (g*swap) (by rw [map_mul,e,amber_swap]; simp))
    obtain ⟨q,hq⟩ := rational f
    exact ⟨q,Subtype.ext (by simpa using hq)⟩
  d := ⟨radical,radmem⟩
  root := Subtype.ext (by
    change radical ^ 2 = goldfield.subtype 5
    rw [radical,map_ofNat]
    kron_ideal [fpow,fnon])
  flip := Subtype.ext (by
    change swap radical = -radical
    rw [radical,map_add,map_one,map_mul,map_ofNat,map_add,map_pow,cycl₁_pow p5 swap fpow,
      det_swap,show (2 : ZMod p5).val = 2 by decide]
    kron_ideal [fpow,fnon])

end Grotto
end OAI.NumberTheory.RankCircuits.XL.EC
