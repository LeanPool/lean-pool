/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.RingProperties.P98.Def
public import LeanPool.Dart.Proofs.RingProperties.P101.Def
public import LeanPool.Dart.Proofs.RingProperties.P102.Def
public import LeanPool.Dart.Proofs.RingTheorems.T86
public import LeanPool.Dart.Proofs.RingTheorems.T87
public import LeanPool.Dart.Proofs.RingTheorems.T89
public import LeanPool.Dart.Proofs.RingTheorems.T95
public import LeanPool.Dart.Proofs.RingTheorems.T131
public import LeanPool.Dart.Proofs.RingTheorems.T136
public import LeanPool.Dart.Proofs.RingTheorems.T262
public import LeanPool.Dart.Proofs.RingTheorems.T270
public import LeanPool.Dart.Proofs.RingTheorems.T380
public import LeanPool.Dart.Proofs.RingTheorems.T458

/-! # Database of Ring Theory logic entry 000245 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000245`: *"ring is commutative AND ring is essential socle on the right AND ring is
self-injective on the right AND ring is simple socle on the right `===>` ring is cogenerator ring
on the right."*

`PROP_000101` (essential socle), `PROP_000080` (self-injective) and `PROP_000098` (simple socle)
all carry DART side code `3` ("on the right"), and so does the conclusion `PROP_000102`
(cogenerator ring); `PROP_000001` (commutative) carries side code `0`. Per this repo's side-code
convention, side `3` maps directly onto `.right`, so the statement below is literally

> `R` commutative, `Soc(_R R)` essential, `R` self-injective, `Soc(_R R)` simple `⟹` `R` is a
> right cogenerator ring.

**Why commutativity trivializes the sidedness.** Since `R` is commutative,
`RingProperty.left_iff_right_of_isMulCommutative` converts every `.right` hypothesis/conclusion
above to the corresponding `.left` one (via `RingEquiv.toOpposite R : R ≃+* Rᵐᵒᵖ`, the identity
map read as a ring isomorphism), so the whole rule reduces to its `.left` reading, where the
composed theorems below are all already stated.

**The chain**, composing ten already-formalized theorems:

1. `T270` (`LOG_000270`, essential socle ∧ simple socle `⟹` uniform): the hypotheses on the
   socle give `P105.left R`, i.e. `R` is uniform (as a nonzero ring — `Nontrivial R` is extracted
   here from the simple socle being nonzero).
2. `T458` (`LOG_000458`, CS ∧ strongly connected `↔` uniform), used **backwards**: uniformity
   gives back `P37 R`, "strongly connected" (only trivial idempotents).
3. `T89` (`LOG_000089`, self-injective `⟹` continuous) then `T136` (`LOG_000136`, continuous
   `⟹` semiregular) then `T131` (`LOG_000131`, semiregular `⟹` exchange) chain self-injectivity
   down to `P47 R`, the exchange condition.
4. `T380` (`LOG_000380`, exchange ∧ strongly connected `↔` local), used forwards on the outputs
   of steps 2–3, gives `P23 R`, i.e. `R` is local.
5. `T95` (`LOG_000095`, local `⟹` top simple Artinian) then `T262` (`LOG_000262`, top simple
   Artinian `⟹` semilocal) give `P24 R`, semilocality.
6. `T86` (`LOG_000086`, PF `↔` essential socle ∧ self-injective ∧ semilocal), used **backwards**
   with the essential-socle hypothesis, self-injectivity, and the semilocality from step 5, gives
   `P78.left R`, i.e. `R` is a (left) pseudo-Frobenius ring.
7. `T87` (`LOG_000087`, PF `↔` right Kasch ∧ left cogenerator ring), used forwards, extracts the
   cogenerator half: `P102.left R`.

Converting that `.left` conclusion back to `.right` via commutativity finishes the proof. The
    `[Nontrivial R]`
side conditions of `T380`/`T458` are discharged internally from the simple-socle hypothesis. -/
@[dart_ring_theorem]
theorem T245 :
    P1 R ∧ P101.right R ∧ P80.right R ∧ P98.right R → P102.{u}.right R := by
  rintro ⟨hcomm, hEss, hSI, hSS⟩
  have hcommMul : IsMulCommutative R := hcomm
  have hEssL : P101.left R := (RingProperty.left_iff_right_of_isMulCommutative hcommMul).mpr hEss
  have hSIL : P80.left R := (RingProperty.left_iff_right_of_isMulCommutative hcommMul).mpr hSI
  have hSSL : P98.left R := (RingProperty.left_iff_right_of_isMulCommutative hcommMul).mpr hSS
  -- `R` is nontrivial: the simple socle is nonzero.
  have hSSL' : IsSimpleModule R (Ring.socle R) := hSSL
  have hne : Ring.socle R ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp (IsSimpleModule.nontrivial R
    (Ring.socle R))
  obtain ⟨x, -, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hnt : Nontrivial R := ⟨0, x, fun h => hx0 h.symm⟩
  have := hnt
  -- uniform, from essential + simple socle
  have huniform : P105.left R := T270 ⟨hEssL, hSSL⟩
  -- strongly connected, from uniform via `T458` backwards
  have hstrong : P37 R := (T458_mirror (R := R)).mpr huniform |>.2
  -- exchange, from self-injective via continuous, semiregular
  have hcont : P92.left R := T89 hSIL
  have hsemireg : P50 R := T136 (Or.inl hcont)
  have hexch : P47 R := T131 hsemireg
  -- local, from exchange + strongly connected
  have hlocal : P23 R := (T380 (R := R)).mp ⟨hexch, hstrong⟩
  -- semilocal, from local via top simple Artinian
  have htsA : P30 R := T95 hlocal
  have hsemilocal : P24 R := T262 htsA
  -- pseudo-Frobenius, from essential socle + self-injective + semilocal
  have hpf : P78.left R := (T86 (R := R)).mpr ⟨hEssL, hSIL, hsemilocal⟩
  -- cogenerator ring, the second half of PF
  have hcogL : P102.{u}.left R := ((T87 (R := R)).mp hpf).2
  exact (RingProperty.left_iff_right_of_isMulCommutative hcommMul).mp hcogL

end DartLean
