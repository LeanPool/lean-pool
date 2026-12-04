/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.Background.QLD.QLDError
public import LeanPool.AldousLyons.MIPRE.Foundations.BlockOrder
public import LeanPool.AldousLyons.MIPRE.Foundations.Introspection.RegisterModel
public import LeanPool.AldousLyons.MIPRE.Foundations.POVMDomination
public import LeanPool.AldousLyons.MIPRE.Foundations.TensorExpand

/-!
# The Pauli basis test in a bipartite model

Phase 4 of `planning/mipco-track.md`. Introspection's soundness uses one fact about the Pauli
basis test, its soundness `thm:qld`, and uses it only through its conclusion: a local isometry
into the EPR register and an ancilla, the state carried near `|EPR⟩ ⊗ |aux⟩`, and each player's
Pauli measurements carried near the honest ones. This file states that conclusion for a projective
strategy in a bipartite model, as the property `QLD.SoundIn ω M` of the model, at the error
`qldErr` of `thm:qld`:

* **the ancilla** is a bipartite model `N` on a Hilbert space of `Type`, with ordered, proper
  algebras (`QLD.AncillaModel`), in place of the ancilla spaces `H_A`, `H_B` and the state
  `|aux⟩`;
* **the local isometries** are one local isometry of models (`BipartiteModel.LocalIsometry`) from
  `M` into `N` with the EPR register `Anc F m` adjoined (`BipartiteModel.reg`), in place of
  `V_A ⊗ V_B`; the players' operators move by its homomorphisms, as `X ↦ V_A X V_Aᴴ` does;
* **the errors** are the distance of the transported state to the state of the register model,
  and each player's summed squared state norms of the transported Pauli measurements minus the
  honest projectors `smulKron 1 (proj (weylOf W) h)` (`QLD.Extraction`);
* **the value model** `ω` dominates the POVM strategies of the ancilla model
  (`ValueModel.DominatesPOVM`): the strategy introspection extracts lives there, and its value
  has to count in `ω`.

**`thm:qld` is `SoundIn`** in every model in which the seeded low individual degree test is
sound, in every extension by a unit vector, and whose extensions the value model dominates
(`QLD.soundIn_of_lidt`, `MIPRE/Background/QLD/Soundness.lean`, Phase 5 of the plan). Its
tensor-product instance (`QLD.soundIn_tensor`) is the one the main theorem uses, through
introspection. **Its commuting-operator form** (`QLD.SoundCo`: the test is sound in the model of
every commuting-operator strategy, with `ω_co`) is the hypothesis on the Pauli basis test of
`MIPRE.mipco_eq_core_of_stages`, and follows from the seeded test's (`QLD.soundCo_of_lidt`).

The constants of `thm:qld` in closed form (`exists_qldErr_le`) are a fact about the function
`qldErr` alone, so the hypothesis at `qldErr` gives the introspection compiler's constants in any
model.
-/

@[expose] public section

noncomputable section

namespace MIPRE.QLD

open Finset Matrix Weyl BipartiteModel
open scoped Kronecker ComplexOrder MatrixOrder

/-! ## The ancilla -/

/-- **An ancilla model**: a bipartite model on a Hilbert space of `Type`, with ordered, proper
algebras compatible with the scalars (`StarModule ℂ`, which register measurements need) and a unit
state, packed with its algebras. -/
structure AncillaModel where
  /-- The algebra represented on the Hilbert space. -/
  𝒞 : Type
  /-- The first player's algebra. -/
  𝒜 : Type
  /-- The second player's algebra. -/
  ℬ : Type
  [instRing𝒞 : Ring 𝒞]
  [instStarRing𝒞 : StarRing 𝒞]
  [instAlgebra𝒞 : Algebra ℂ 𝒞]
  [instRing𝒜 : Ring 𝒜]
  [instStarRing𝒜 : StarRing 𝒜]
  [instAlgebra𝒜 : Algebra ℂ 𝒜]
  [instStarModule𝒜 : StarModule ℂ 𝒜]
  [instPartialOrder𝒜 : PartialOrder 𝒜]
  [instStarOrderedRing𝒜 : StarOrderedRing 𝒜]
  [instStarProper𝒜 : StarProper 𝒜]
  [instRingℬ : Ring ℬ]
  [instStarRingℬ : StarRing ℬ]
  [instAlgebraℬ : Algebra ℂ ℬ]
  [instStarModuleℬ : StarModule ℂ ℬ]
  [instPartialOrderℬ : PartialOrder ℬ]
  [instStarOrderedRingℬ : StarOrderedRing ℬ]
  [instStarProperℬ : StarProper ℬ]
  /-- The model. -/
  N : BipartiteModel.{0} 𝒞 𝒜 ℬ
  /-- Its state is a unit vector. -/
  unit : ‖N.ψ‖ = 1

attribute [instance] AncillaModel.instRing𝒞 AncillaModel.instStarRing𝒞 AncillaModel.instAlgebra𝒞
  AncillaModel.instRing𝒜 AncillaModel.instStarRing𝒜 AncillaModel.instAlgebra𝒜
  AncillaModel.instStarModule𝒜 AncillaModel.instPartialOrder𝒜 AncillaModel.instStarOrderedRing𝒜
  AncillaModel.instStarProper𝒜 AncillaModel.instRingℬ AncillaModel.instStarRingℬ
  AncillaModel.instAlgebraℬ AncillaModel.instStarModuleℬ AncillaModel.instPartialOrderℬ
    AncillaModel.instStarOrderedRingℬ AncillaModel.instStarProperℬ

/-- **A bipartite model as an ancilla model**: a model on a Hilbert space of `Type`, with ordered,
proper algebras compatible with the scalars, in a unit state. -/
abbrev AncillaModel.of {𝒞 𝒜 ℬ : Type} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
    [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜] [Ring ℬ]
    [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ] [PartialOrder ℬ] [StarOrderedRing ℬ] [StarProper ℬ]
    (N : BipartiteModel.{0} 𝒞 𝒜 ℬ) (h : ‖N.ψ‖ = 1) : AncillaModel where
  𝒞 := 𝒞
  𝒜 := 𝒜
  ℬ := ℬ
  N := N
  unit := h

/-! ## The conclusion of the Pauli basis test in a model -/

section Extraction

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]

/-- **The conclusion of the Pauli basis test** for a projective strategy `S` in the model `M`, at
error `δ`: an ancilla model `N` and a local isometry of `M` into `N` with the EPR register
`Anc F m` adjoined, carrying the state of `M` within `δ` of the state of the register model, and
carrying each player's coarse `(Pauli, W)` measurement within `δ` of the honest projectors on the
player's register, in summed squared state norm. -/
structure Extraction (M : BipartiteModel 𝒞 𝒜 ℬ) (hm : m ∣ Fintype.card F)
    (S : M.ProjStrat (qldGame (d := d) hm)) (δ : ℝ) where
  /-- The ancilla model. -/
  N : AncillaModel
  /-- The local isometry into the ancilla model with the EPR register adjoined. -/
  Φ : LocalIsometry M (N.N.reg (Anc F m))
  /-- The transported state is near `|EPR⟩ ⊗ ψ_N`. -/
  state_error : ‖Φ.W M.ψ - (N.N.reg (Anc F m)).ψ‖ ≤ δ
  /-- The first player's transported Pauli measurements are near the honest ones. -/
  alice_error : ∀ W : Bas, ∑ h : Anc F m, (N.N.reg (Anc F m)).stateSqNorm
    (Φ.ΦA (((S.PA (.pauli W)).map rdPauliVec).op h) - smulKron 1 (proj (weylOf W) h)) ≤ δ
  /-- The second player's transported Pauli measurements are near the honest ones. -/
  bob_error : ∀ W : Bas, ∑ h : Anc F m, (N.N.reg (Anc F m)).swap.stateSqNorm
    (Φ.ΦB (((S.PB (.pauli W)).map rdPauliVec).op h) - smulKron 1 (proj (weylOf W) h)) ≤ δ

/-- Increasing the error bound keeps the extraction. -/
def Extraction.mono {M : BipartiteModel 𝒞 𝒜 ℬ} {hm : m ∣ Fintype.card F}
    {S : M.ProjStrat (qldGame (d := d) hm)} {δ δ' : ℝ} (E : Extraction M hm S δ) (h : δ ≤ δ') :
    Extraction M hm S δ' where
  N := E.N
  Φ := E.Φ
  state_error := E.state_error.trans h
  alice_error W := (E.alice_error W).trans h
  bob_error W := (E.bob_error W).trans h

end Extraction

/-! ## Soundness in a model -/

/-- **The Pauli basis test is sound in the bipartite model `M`** (`def:qld-sound-in`), with the
value model `ω`: for every admissible `(q, m, d)`, a projective strategy in `M` failing the test
with probability at most `ε` has an extraction at error `qldErr ε m d q` whose ancilla model `ω`
dominates. -/
def SoundIn {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
    [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    [PartialOrder ℬ] [StarOrderedRing ℬ] (ω : ValueModel) (M : BipartiteModel 𝒞 𝒜 ℬ) : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ} [NeZero m]
    (hm : m ∣ Fintype.card F), 1 ≤ d →
    ∀ (S : M.ProjStrat (qldGame (d := d) hm)) {ε : ℝ}, 0 ≤ ε → 1 - S.value ≤ ε →
      ∃ E : Extraction M hm S (qldErr ε m d (Fintype.card F)), ω.DominatesPOVM E.N.N

/-! ## The commuting-operator model -/

/-- **The Pauli basis test is sound in the commuting-operator model** (`def:qld-sound-in`): in the
model of every commuting-operator strategy, with `ω_co`. It is the hypothesis on the Pauli basis
test of `MIPRE.mipco_eq_core_of_stages`, and follows from the soundness of the seeded test in the
commuting-operator model (`QLD.soundCo_of_lidt`, Phase 5 of `planning/mipco-track.md`). -/
def SoundCo : Prop :=
  ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (S : CommutingOperatorStrategy X Y A B), SoundIn .commuting S.toModel

/-! ## Values approached in models where the test is sound -/

/-- **The value model is approached by projective strategies in models where the Pauli basis test
is sound**: below the value of a game, and above `0`, lies the value of a projective strategy for
it in a bipartite model on a Hilbert space of `Type` in which the test is sound with `ω`.
Introspection applies the test inside the model of such a strategy. `val*` has it through the
tensor-product models of tensor-product strategies (`approxSoundIn_tensor`, in
`MIPRE/Background/QLD/Soundness.lean`), and `ω_co` whenever the test is sound in the model of every
commuting-operator strategy (`approxSoundIn_commuting`). -/
def ApproxSoundIn (ω : ValueModel) : Prop :=
  ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] (G : Game X Y A B) {t : ℝ},
    0 ≤ t → t < ω.val G →
      ∃ (𝒞 𝒜 ℬ : Type) (_ : Ring 𝒞) (_ : StarRing 𝒞) (_ : Algebra ℂ 𝒞) (_ : Ring 𝒜)
        (_ : StarRing 𝒜) (_ : Algebra ℂ 𝒜) (_ : Ring ℬ) (_ : StarRing ℬ) (_ : Algebra ℂ ℬ)
        (_ : PartialOrder 𝒜) (_ : StarOrderedRing 𝒜) (_ : PartialOrder ℬ)
        (_ : StarOrderedRing ℬ) (M : BipartiteModel.{0} 𝒞 𝒜 ℬ),
        SoundIn ω M ∧ ∃ S : M.ProjStrat G, t < S.value

/-- **`ω_co` is approached in the models of commuting-operator strategies**
(`exists_projStrat_lt_commutingOperatorValue`), where the test is sound if it is sound in every
such model. -/
theorem approxSoundIn_commuting (h : SoundCo) : ApproxSoundIn .commuting := fun G t ht hv => by
  obtain ⟨S, R, hR⟩ := exists_projStrat_lt_commutingOperatorValue ht hv
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, S.toModel, h S, R, hR⟩

end MIPRE.QLD

end
