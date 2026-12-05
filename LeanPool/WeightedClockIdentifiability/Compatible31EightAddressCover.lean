/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.Compatible31PhysicalQuadratics
public import LeanPool.WeightedClockIdentifiability.RealCertificateSoundness

/-!
# Every actual Compatible31 competitor reaches an initial root address

DRE20 Section 4: three full polynomial factor identities cover every real
competitor by the Cartesian set of eight Boolean addresses. Repeated roots
retain their two addresses; neither rational roots nor a unique address is
required. The factor identities are certificate premises, and the zero
equations follow from actual raw31 physical compatibility and measured guards.

This proves only the initial quadratic cover. Matrix parametrization, necessary
remainder sources, leaf soundness, fixture arithmetic, fixed-weight readout and
the edge32/oriented-pair adapter remain separate obligations. As for the accepted
physical quadratic sublemma, source applications retain DRE20's finite connected
simple bidirected model contract.
-/

@[expose] public section

namespace C109DRE20

open Polynomial

/-- Select a factor root by its Boolean address, retaining multiplicity. -/
def QuadraticCover.rootAt {Q : Polynomial ℝ} (cover : QuadraticCover Q) (bit : Bool) : ℝ :=
  if bit then cover.root₁ else cover.root₀

/-- Every real zero reaches a factor address, including repeated or irrational roots. -/
theorem QuadraticCover.exists_rootAt {Q : Polynomial ℝ} (cover : QuadraticCover Q)
    (x : ℝ) (hx : Q.eval x = 0) : ∃ bit : Bool, x = cover.rootAt bit := by
  rcases (cover.eval_eq_zero_iff x).mp hx with h₀ | h₁
  · exact ⟨false, by simpa only [rootAt, Bool.false_eq_true, ↓reduceIte] using h₀⟩
  · exact ⟨true, by simpa only [rootAt, ↓reduceIte] using h₁⟩

/-- Three independent binary factor choices give the full eight-address set. -/
abbrev InitialRootAddress := Fin 3 → Bool

theorem initialRootAddress_card : Fintype.card InitialRootAddress = 8 := by
  norm_num [InitialRootAddress, Fintype.card_fun]

/-- The complete Cartesian root cover for three arbitrary real coordinates. -/
theorem three_quadratic_covers_complete {Qx Qq Qz : Polynomial ℝ}
    (coverX : QuadraticCover Qx) (coverQ : QuadraticCover Qq)
    (coverZ : QuadraticCover Qz) (x q z : ℝ)
    (hx : Qx.eval x = 0) (hq : Qq.eval q = 0) (hz : Qz.eval z = 0) :
    ∃ bits : InitialRootAddress,
      x = coverX.rootAt (bits 0) ∧ q = coverQ.rootAt (bits 1) ∧
      z = coverZ.rootAt (bits 2) := by
  obtain ⟨bx, hx⟩ := coverX.exists_rootAt x hx
  obtain ⟨bq, hq⟩ := coverQ.exists_rootAt q hq
  obtain ⟨bz, hz⟩ := coverZ.exists_rootAt z hz
  refine ⟨![bx, bq, bz], ?_⟩
  exact ⟨hx, hq, hz⟩

namespace Compatible31EightAddressCover

open CXS6106n.ObservationSeparation CXS6106n.ActualTwoPort29
open CXS6106n.ActualTwoPort29.PhysicalTwoPort
open Compatible31PhysicalQx PhysicalQx Compatible31PhysicalQuadratics

variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Any actual raw31-compatible physical competitor satisfying the five measured
product guards belongs to one of all eight initial quadratic root addresses.
The covers carry full polynomial identities; no guessed branch is a premise. -/
theorem compatible31_in_complete_initial_cover (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized)
    (hp01 : extractedProductB D.normalized 0 1 ≠ 0)
    (hp03 : extractedProductB D.normalized 0 3 ≠ 0)
    (hp13 : extractedProductB D.normalized 1 3 ≠ 0)
    (hp04 : extractedProductB D.normalized 0 4 ≠ 0)
    (hp14 : extractedProductB D.normalized 1 4 ≠ 0)
    (coverX : QuadraticCover (Qx D.normalized))
    (coverQ : QuadraticCover (Qq D.normalized))
    (coverZ : QuadraticCover (Qz D.normalized)) :
    ∃ bits : InitialRootAddress,
      m.B 0 1 = coverX.rootAt (bits 0) ∧
      m.B 1 3 / m.B 0 3 = coverQ.rootAt (bits 1) ∧
      m.B 1 4 / m.B 0 4 = coverZ.rootAt (bits 2) := by
  obtain ⟨_, _, _, _, _, _, _, _, hx, hq, hz, _⟩ :=
    compatible31_forces_initial_quadratics D m hc hflat hp01 hp03 hp13 hp04 hp14
  exact three_quadratic_covers_complete coverX coverQ coverZ _ _ _ hx hq hz

end Compatible31EightAddressCover
end C109DRE20
