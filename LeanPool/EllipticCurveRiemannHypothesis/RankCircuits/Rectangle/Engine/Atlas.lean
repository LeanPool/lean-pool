/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Standard
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Probe.Depth
public meta import LeanPool.EllipticCurveRiemannHypothesis.Support.Internal.ProofLocalInstance
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Atlases of local prisms over a mesh -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

/-- A mesh at `p` together with a local prism for each embedding of `k₀.K`, with smallness bounds in
terms of `n` and `b`. -/
structure Atlas (k₀ : StationField) (p : Nat.Primes) (n : ℕ) (b : ℝ) where
  /-- The logarithmic mesh at the prime `p`. -/
  g : Mesh p
  /-- The integer `J` indexing the local prisms, with `b` inside the window `rho p J`. -/
  J : ℤ
  window : b ≤ rho p J
  /-- The local prism chosen for each embedding of `k₀.K`. -/
  P (v : FinEmb k₀.K p) : WPrism v J
  fine : g.err ≤ Real.exp (-n)
  tiny (v) : (P v).μ ≤ Real.exp (-n)

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

instance : Nonempty (Atlas k₀ p n b) := by
  have pos := Real.exp_pos (-n)
  obtain ⟨g,hg⟩ := Mesh.fine p pos
  obtain ⟨J,hJ⟩ := rho_high p b
  choose P h using fun v : FinEmb k₀.K p => PrismAPI.fine v J _ pos
  exact ⟨⟨g,J,hJ,P,hg,fun v => (h v).le⟩⟩

/-- The natural number `⌈b^2 * n / ell p⌉₊`. -/
def k (_A : Atlas k₀ p n b) := ⌈b^2*n/ell p⌉₊

/-- A point of the atlas: an embedding of `k₀.K` paired with a tile of the mesh. -/
structure Chip where
  /-- The embedding of `k₀.K` for the chip. -/
  v : FinEmb k₀.K p
  /-- The tile of the atlas mesh for the chip. -/
  i : A.g.Tile

namespace Chip
variable {A} (c : A.Chip)

/-- The local prism of the chip, given by its embedding. -/
abbrev P := A.P c.v
/-- The band of the mesh cell at the tile of the chip. -/
abbrev cell := A.g.cell c.i
/-- The depth of the chip's tile in its prism at height `b/4 * n`. -/
def beat := A.g.depth c.P (b/4*n) c.i
/-- The pane of the chip with exponents `k = A.k` and `d = 8 * c.beat`. -/
def D : c.P.Pane := ⟨A.k,8*c.beat⟩

lemma fits : c.cell.b * (2*b*n) ≤ c.D.d * c.P.μ := by
  simp only [D,Nat.cast_mul,Nat.cast_ofNat,beat]
  linarith [A.g.depth_fit c.P (b/4*n) c.i]

end Chip

/-- The scanner over the mesh at the embedding `v` built from the frame `E`, with the pane data of
each chip. -/
def scanner (v) {S} (E : Spectrum.Frame S) : Scanner A.g (A.P v) S where
  E := E
  k := A.k
  d i := (⟨v,i⟩ : A.Chip).D.d

lemma fits (v) {S} (E : Spectrum.Frame S) : (A.scanner v E).Fits (2*b*n) :=
  fun i => (⟨v,i⟩ : A.Chip).fits

end Atlas

namespace Params
variable (z : Params) {p : HPrime}

/-- The internal type of families assigning to every prime `p` an atlas. -/
@[internal] def atlases := ★[k := z.k, n := z.n,b := z.bar](∀ p, Atlas k p n b)

/-- A chosen family of atlases, one for each prime. -/
def maps : z.atlases := ★(fun _ => Classical.ofNonempty)

/-- The internal type of atlases at the prime `p`. -/
@[internal] def platesOf (p : HPrime) := ★[k := z.k,n := z.n,b := z.bar](Atlas k p n b)

/-- The atlas at the prime `p` taken from the chosen family `z.maps`. -/
@[internal] def atlas (p : HPrime) : z.platesOf p := ★[As := z.maps](As p)

/-- The internal set of chips of the chosen atlas at `p`, used as the cells. -/
@[internal] def chip (p : HPrime) := ★[A := z.atlas p](A.Chip)

end Params

/-- Like zstd, assumes `z` and `p`. Also names a₀ : Atlas, bar := z.bar. -/
scoped syntax &"astd" (" with" (ppSpace colGt ident)+)? : tactic

open Lean in
macro_rules
| `(tactic| astd $[with $hs:ident*]?) => do
    let i := mkIdent ∘ Name.mkSimple
    let z := i "z"
    `(tactic|
      (std_named [$(i "fld") := ($z).k, $(i "kit") := ($z).kit, $(i "L") := ($z).L,
        $(i "n") := ($z).n, $(i "hn") := ($z).n_pos, $(i "bar") := ($z).bar,
        hl := ($z).complex, hf := ($z).finite, he := ($z).nonempty,
        $(i "maps") := ($z).maps,
        $(i "a₀") := ($z).atlas $(i "p")] $[with $hs*]?
       proof_local_instance := hl
       proof_local_instance := hf
       proof_local_instance := Fintype.ofFinite $(i "L")
       proof_local_instance := he))

end OAI.NumberTheory.RankCircuits.Square
