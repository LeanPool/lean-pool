/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Tower
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Rational
public import LeanPool.WhiteheadAsphericity.CyclicTowers.Laurent

/-!
# The positive finite top, with explicit cellular input

The direct proof uses only injectivity of the degree-two boundary,
transported along inclusions and cyclic covers. For the cover step the
Laurent argument divides a cycle repeatedly by the deck difference and
uses finite support. For a finite connected top, the presentation after
collapsing a tree identifies the two-cell chains with the relation space.

This module gives a conditional theorem. It does not construct the
cellular boundary from singular homology or prove the presentation
theorem for arbitrary CW complexes.
-/

@[expose] public section

open Topology CyclicTowers.Topology CyclicTowers.Presentation CyclicTowers.Laurent

namespace WhiteheadDirect
universe u

/-- The rational finitely supported cellular chains in the specified degree. -/
abbrev CellChains (A : Stage.{u}) (d : ℕ) := RelCWComplex.cell A.carrier d →₀ ℚ

/-- Inclusion sends each cell to its underlying cell in the larger stage. -/
noncomputable def includeCells (B : Stage.{u}) (S : CWComplex.Subcomplex B.carrier) (d : ℕ) :
    CellChains (B.sub S) d → CellChains B d :=
  Finsupp.mapDomain (Subtype.val : ↥(S.I d) → RelCWComplex.cell B.carrier d)

theorem includeCells_injective (B : Stage.{u}) (S : CWComplex.Subcomplex B.carrier) (d : ℕ) :
    Function.Injective (includeCells B S d) :=
  Finsupp.mapDomain_injective Subtype.val_injective

/-- Compatibility of boundaries with inclusions and choices of lifts.
The latter must identify chain groups, intertwine the boundary, commute
with deck translation, and specialize to the original boundary. -/
structure TowerChains where
  /-- The degree-two cellular boundary for each CW stage. -/
  d : ∀ A : Stage.{u}, CellChains A 2 →+ CellChains A 1
  sub : ∀ (B : Stage.{u}) (S : CWComplex.Subcomplex B.carrier) (c : CellChains (B.sub S) 2),
    d B (includeCells B S 2 c) = includeCells B S 1 (d (B.sub S) c)
  lift : ∀ (A B : Stage.{u}) (p : C(A.carrier,B.carrier)), CyclicCover p → RespectsCells A B p →
    ∃ (i : CellChains A 2 ≃+ (ℤ →₀ CellChains B 2))
      (j : CellChains A 1 ≃+ (ℤ →₀ CellChains B 1))
      (D : (ℤ →₀ CellChains B 2) →+ (ℤ →₀ CellChains B 1)),
      (∀ x, D (i x) = j (d A x)) ∧ Equivariant D ∧
        ∀ x, augment (D (Finsupp.single 0 x)) = d B x

namespace TowerChains

variable (C : TowerChains.{u}) {A B : Stage.{u}}

theorem restrict (S : CWComplex.Subcomplex B.carrier) (inj : Function.Injective (C.d B)) :
    Function.Injective (C.d (B.sub S)) := by
  intro x y he
  apply includeCells_injective B S 2
  apply inj
  rw [C.sub,C.sub,he]

/-- Every cycle above a cyclic cover projects to zero, is divisible by
the deck difference in the kernel, and vanishes by support descent. -/
theorem cyclic {p : C(A.carrier, B.carrier)} (hp : CyclicCover p) (hc : RespectsCells A B p)
    (inj : Function.Injective (C.d B)) : Function.Injective (C.d A) := by
  obtain ⟨i,j,D,comm,eqv,spec⟩ := C.lift A B p hp hc
  have up := cyclic_cover (C.d B) D eqv spec inj
  intro x y he
  exact i.injective (up ((comm x).trans ((congrArg j he).trans (comm y).symm)))

theorem tower {q : C(A.carrier, B.carrier)} (t : Tower A B q) :
    Function.Injective (C.d B) → Function.Injective (C.d A) := by
  induction t with
  | id => exact fun h => h
  | sub B S => exact C.restrict S
  | cover A B p hp hc => exact C.cyclic hp hc
  | comp _ _ ip iq => exact fun h => ip (iq h)

/-- The only base-case homology input concerns contractible ambients. -/
def AcyclicAmbients : Prop :=
  ∀ (E : Type u) [TopologicalSpace E] [T2Space E] [CWComplex (Set.univ : Set E)]
    [ContractibleSpace E] (hd : DimLETwo (Set.univ : Set E)),
    Function.Injective (C.d { ambient := E, carrier := Set.univ, dim := hd })

theorem base (acyclic : C.AcyclicAmbients) (hb : IsSubcomplexOfContractible B) :
    Function.Injective (C.d B) := by
  obtain ⟨E,_,_,_,_,hd,S,rfl⟩ := hb
  let L : Stage := { ambient := E, carrier := Set.univ, dim := hd }
  exact C.restrict (B := L) S (acyclic E hd)

/-- Data from a maximal tree. Each two-cell gives one relator. The map
j includes cycles expressed in the non-tree basis back into edge chains.
We only need a surjection from the presented group onto the fundamental
group. -/
def TreeData (A : Stage.{u}) : Prop :=
  ∃ (a : A.carrier) (X : Type) (_ : Finite X)
    (r : RelCWComplex.cell A.carrier 2 → FreeGroup X)
    (j : (X →₀ ℚ) →+ CellChains A 1) (g : Old r →* FundamentalGroup A.carrier a),
    Nat.card (RelCWComplex.cell A.carrier 1) + 1 =
      Nat.card (RelCWComplex.cell A.carrier 0) + Nat.card X ∧
    (∀ c, C.d A c = j (boundary ℚ r c)) ∧ Function.Surjective g

/-- For a positive top, injectivity forces equality in the generator
count and hence surjectivity of the rational presentation boundary. -/
theorem no_cyclic_quotient (top : PositiveTop A) (inj : Function.Injective (C.d A))
    (tree : C.TreeData A) : ∃ a : A.carrier, ¬ MapsOntoZ (FundamentalGroup A.carrier a) := by
  obtain ⟨fin,_,pos⟩ := top
  obtain ⟨a,X,hX,r,j,g,count,comm,sur⟩ := tree
  let : CWComplex.Finite A.carrier := fin
  let : Finite (RelCWComplex.cell A.carrier 2) := RelCWComplex.FiniteType.finite_cell 2
  have hi : Function.Injective (boundary ℚ r) := by
    intro x y he
    exact inj ((comm x).trans ((congrArg j he).trans (comm y).symm))
  have rank := LinearMap.finrank_le_finrank_of_injective hi
  have eq : Module.finrank ℚ (CellChains A 2) = Module.finrank ℚ (X →₀ ℚ) := by
    rw [Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne,
      Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne] at rank ⊢
    omega
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp hi
  refine ⟨a,?_⟩
  rintro ⟨χ,hχ⟩
  exact no_epi_of_rational (rational_of_boundary r onto) ⟨χ.comp g,hχ.comp sur⟩

end TowerChains

/-- Apply the transferred assertion to the identity map of the top. -/
theorem DirectTheorem.positive_top (h : DirectTheorem.{u}) (C : TowerChains.{u})
    {A B : Stage.{u}} {q : C(A.carrier, B.carrier)} (t : Tower A B q)
    (hb : IsSubcomplexOfContractible B) (acyclic : C.AcyclicAmbients)
    (top : PositiveTop A) (tree : C.TreeData A) : ContractibleSpace A.carrier := by
  obtain ⟨a,none⟩ := C.no_cyclic_quotient top (C.tower t (C.base acyclic hb)) tree
  exact (contractible_iff_id_nullhomotopic _).mpr
    (h.tower_nullMaps t hb A top.1 top.2.1 a none (ContinuousMap.id _))

theorem DirectTheorem.positive_towers (h : DirectTheorem.{u}) (C : TowerChains.{u})
    (acyclic : C.AcyclicAmbients)
    (trees : ∀ A : Stage.{u}, CWComplex.Finite A.carrier → ConnectedSpace A.carrier → C.TreeData A)
    {B : Stage.{u}} (hb : IsSubcomplexOfContractible B) : PositiveTowerCriterion B :=
  fun A _ t top => h.positive_top C t hb acyclic top (trees A top.1 top.2.1)

end WhiteheadDirect
