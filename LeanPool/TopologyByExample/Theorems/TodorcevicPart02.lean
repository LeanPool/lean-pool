/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Data.Fintype.Lattice
import Mathlib.Topology.Bases
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.Instances.Real.Lemmas
import LeanPool.TopologyByExample.Theorems.BoundingScale
public import LeanPool.TopologyByExample.Theorems.Category
public import LeanPool.TopologyByExample.Theorems.CompactnessVariants
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.CountableExtent
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
import LeanPool.TopologyByExample.Theorems.OrdinalCardinalities
public import LeanPool.TopologyByExample.Theorems.Submetrizable
public import LeanPool.TopologyByExample.Theorems.TodorcevicPart01

/-!
# Todorcevic's walk and tree constructions (part 2)

Consolidated module combining the following components:
- `TodorcevicStrongSClopenStrips`: Countable clopen coordinate strips
- `TodorcevicStrongSUniformThinning`: Uniform cofinal refinements for the meeting argument
- `TodorcevicStrongSOrderedTuples`: Choosing a uniform least scale coordinate
- `TodorcevicStrongSScaleMeeting`: The finite-power meeting lemma for the unbounded scale
- `TodorcevicStrongSClosestCells`: The uniquely closest cells in the primary construction
- `TodorcevicStrongSClosureStrips`: Comparing ambient and recursive finite-power closures
- `TodorcevicStrongSBinaryMeeting`: The meeting lemma for an arbitrary binary-coded ordinal
  family
- `TodorcevicStrongSHereditarySeparability`: Hereditary separability of every finite power
- `TodorcevicStrongSPerfectNormality`: Perfect normality of every finite power
- `TodorcevicStrongSRealRefinement`: Refining arbitrary real sets of cardinality aleph one
- `TodorcevicStrongSStructuralFacts`: Structural properties of the recursive strong S-space

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

universe v

/-! ## Countable clopen coordinate strips -/

noncomputable section
open Set Topology TopologicalSpace

namespace TopologyByExample

/-- Open pieces of a countable clopen coordinate strip are sigma clopen in the entire power. -/
theorem sigmaClopen_open_coordinate_strip {X ι : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [ZeroDimensionalSpace X]
    (i : ι) {C : Set X} (hCc : C.Countable) (hC : IsClopen C)
    (hsmall : ∀ V : Set ({j : ι // j ≠ i} → X), IsOpen V → IsSigmaClopen V)
    {U : Set (ι → X)} (hU : IsOpen U) :
    IsSigmaClopen (U ∩ (fun x : ι → X ↦ x i) ⁻¹' C) := by
  classical
  let : Countable C := hCc.to_subtype
  let : ZeroDimensionalSpace C :=
    zeroDimensionalSpace_of_isInducing IsEmbedding.subtypeVal.isInducing
  let J := {j : ι // j ≠ i}
  let e : (ι → X) ≃ₜ (J → X) × X :=
    (Homeomorph.funSplitAt X i).trans (Homeomorph.prodComm X (J → X))
  let q : (J → X) × C → (J → X) × X := Prod.map id Subtype.val
  have hqo : IsOpenEmbedding q :=
    IsOpenEmbedding.id.prodMap hC.isOpen.isOpenEmbedding_subtypeVal
  have hqc : IsClosedEmbedding q :=
    IsClosedEmbedding.id.prodMap hC.isClosed.isClosedEmbedding_subtypeVal
  let v : (J → X) × C → (ι → X) := e.symm ∘ q
  have hvo : IsOpenMap v := e.symm.isOpenMap.comp hqo.isOpenMap
  have hvc : IsClosedMap v := e.symm.isClosedMap.comp hqc.isClosedMap
  have hv : Continuous v := e.symm.continuous.comp hqo.continuous
  have hs : IsSigmaClopen (v ⁻¹' U) := sigmaClopen_open_prod hsmall (hU.preimage hv)
  have heq : v '' (v ⁻¹' U) = U ∩ (fun x : ι → X ↦ x i) ⁻¹' C := by
    ext x
    constructor
    · rintro ⟨⟨z, c⟩, hx, rfl⟩
      refine ⟨hx, ?_⟩
      change (Homeomorph.funSplitAt X i).symm (c.val, z) i ∈ C
      simp
    · rintro ⟨hx, hxi⟩
      let z : J → X := fun j ↦ x j.val
      have hvx : v (z, ⟨x i, hxi⟩) = x :=
        (Homeomorph.funSplitAt X i).symm_apply_apply x
      refine ⟨(z, ⟨x i, hxi⟩), ?_, hvx⟩
      change v (z, ⟨x i, hxi⟩) ∈ U
      rw [hvx]
      exact hx
  exact heq ▸ hs.image hvo hvc

end TopologyByExample
end

/-! ## Uniform cofinal refinements for the meeting argument -/

noncomputable section
open Set Filter

namespace TopologyByExample.TodorcevicStrongS

/-- The countable family of restrictions of the injective ordinal codes at one level. -/
abbrev CodeLevel (a : OmegaOne) := range fun b : Ici a ↦ codeRestriction a b.val

instance (a : OmegaOne) : Countable (CodeLevel a) :=
  (countable_codeRestrictions a).to_subtype

/-- Label an ordinal by its restriction at an earlier level, with a harmless default otherwise. -/
def codeLabel (a b : OmegaOne) : CodeLevel a := by
  classical
  exact if h : a ≤ b then ⟨codeRestriction a b, ⟨⟨b, h⟩, rfl⟩⟩
    else ⟨codeRestriction a a, ⟨⟨a, show a ≤ a from le_rfl⟩, rfl⟩⟩

/-- Above the level, the label is exactly the actual code restriction. -/
theorem codeLabel_val {a b : OmegaOne} (h : a ≤ b) :
    (codeLabel a b).val = codeRestriction a b := by
  simp only [codeLabel, dite_eq_left h]

/-- Countable code levels become constant on a cofinal finite-tuple subfamily. -/
theorem CofinalOn.fixed_codes {J ι : Type*} [Finite ι]
    {v : J → ι → OmegaOne} {S : Set J} (hS : CofinalOn v S) (c : OmegaOne)
    (habove : ∀ x ∈ S, ∀ i, c ≤ v x i) :
    ∃ e : ι → Iio c → ℕ,
      CofinalOn v {x ∈ S | ∀ i, codeRestriction c (v x i) = e i} := by
  let label (x : J) (i : ι) := codeLabel c (v x i)
  obtain ⟨e, he⟩ := hS.exists_cofinal_fiber label (to_countable _)
  refine ⟨fun i ↦ (e i).val, he.mono ?_⟩
  intro x hx
  refine ⟨hx.1, fun i ↦ ?_⟩
  have h := congrArg (fun f : ι → CodeLevel c ↦ (f i).val) hx.2
  change (codeLabel c (v x i)).val = (e i).val at h
  rwa [codeLabel_val (habove x hx.1 i)] at h

/-- An eventual lower bound for all coordinates starts uniformly on a cofinal subfamily. -/
theorem CofinalOn.uniform_domination {J ι : Type*} [Finite ι]
    {v : J → ι → OmegaOne} {S : Set J} (hS : CofinalOn v S)
    (f : OmegaOne → ℕ → ℕ)
    (hinc : ∀ a b, a < b → ∀ᶠ n in atTop, f a n < f b n)
    (c : OmegaOne) (habove : ∀ x ∈ S, ∀ i, c < v x i) :
    ∃ m : ℕ, CofinalOn v {x ∈ S | ∀ i n, m ≤ n → f c n < f (v x i) n} := by
  apply hS.exists_cofinal_piece (fun m ↦ {x ∈ S | ∀ i n, m ≤ n → f c n < f (v x i) n})
  intro x hx
  have h : ∀ᶠ n in atTop, ∀ i, f c n < f (v x i) n :=
    eventually_all.2 fun i ↦ hinc c (v x i) (habove x hx i)
  obtain ⟨m, hm⟩ := eventually_atTop.1 h
  exact mem_iUnion.2 ⟨m, hx, fun i n hn ↦ hm n hn i⟩

/-- Finite ambient prefixes become constant on a cofinal finite-tuple subfamily. -/
theorem CofinalOn.fixed_prefixes {J ι : Type*} [Finite ι]
    {v : J → ι → OmegaOne} {S : Set J} (hS : CofinalOn v S)
    (u : OmegaOne → ℕ → ℕ) (n : ℕ) :
    ∃ t : ι → Fin n → ℕ,
      CofinalOn v {x ∈ S | ∀ i, ∀ k : Fin n, u (v x i) k = t i k} := by
  let label (x : J) (i : ι) (k : Fin n) := u (v x i) k
  obtain ⟨t, ht⟩ := hS.exists_cofinal_fiber label (to_countable _)
  refine ⟨t, ht.mono ?_⟩
  intro x hx
  exact ⟨hx.1, fun i k ↦ congrFun (congrFun hx.2 i) k⟩

end TopologyByExample.TodorcevicStrongS
end

/-! ## Choosing a uniform least scale coordinate -/

noncomputable section
open Set Filter

namespace TopologyByExample.TodorcevicStrongS

/-- A cofinal family can have its least tuple coordinate at one fixed index. -/
theorem CofinalOn.fixed_minimum {J ι : Type*} [Finite ι] [Nonempty ι]
    {v : J → ι → OmegaOne} {S : Set J} (hS : CofinalOn v S) :
    ∃ i₀ : ι, CofinalOn v {x ∈ S | ∀ i, v x i₀ ≤ v x i} := by
  classical
  choose least hleast using fun x : J ↦ Finite.exists_min (v x)
  obtain ⟨i₀, hi⟩ := hS.exists_cofinal_fiber least (to_countable _)
  refine ⟨i₀, hi.mono ?_⟩
  intro x hx
  exact ⟨hx.1, hx.2 ▸ hleast x⟩

/-- The least scale coordinate is uniformly pointwise least on a cofinal subfamily. -/
theorem CofinalOn.uniform_minimum {J ι : Type*} [Finite ι] [Nonempty ι]
    {v : J → ι → OmegaOne} {S : Set J} (hS : CofinalOn v S)
    (f : OmegaOne → ℕ → ℕ)
    (hinc : ∀ a b, a < b → ∀ᶠ n in atTop, f a n < f b n) :
    ∃ (i₀ : ι) (m : ℕ),
      CofinalOn v {x ∈ S | ∀ i n, m ≤ n → f (v x i₀) n ≤ f (v x i) n} := by
  obtain ⟨i₀, hi⟩ := hS.fixed_minimum
  obtain ⟨m, hm⟩ := hi.exists_cofinal_piece
    (fun m ↦ {x ∈ S | ∀ i n, m ≤ n → f (v x i₀) n ≤ f (v x i) n}) (by
      rintro x ⟨hx, hmin⟩
      have he (i : ι) : ∀ᶠ n in atTop, f (v x i₀) n ≤ f (v x i) n := by
        rcases (hmin i).eq_or_lt with h | h
        · exact Eventually.of_forall (fun _ ↦ h ▸ le_rfl)
        · exact (hinc _ _ h).mono fun _ h ↦ h.le
      obtain ⟨m, hm⟩ := eventually_atTop.1 (eventually_all.2 he)
      exact mem_iUnion.2 ⟨m, hx, fun i n hn ↦ hm n hn i⟩)
  exact ⟨i₀, m, hm⟩

end TopologyByExample.TodorcevicStrongS
end

/-! ## The finite-power meeting lemma for the unbounded scale -/

noncomputable section
open Set Filter

namespace TopologyByExample.TodorcevicStrongS

/-- The first differing coordinate is identified by an equal prefix and unequal next value. -/
theorem firstDiff_eq_of_prefix {f g : ℕ → ℕ} {m : ℕ}
    (hp : ∀ n < m, f n = g n) (hm : f m ≠ g m) : PiNat.firstDiff f g = m := by
  have hfg : f ≠ g := fun h ↦ hm (congrFun h m)
  apply le_antisymm
  · by_contra! h
    exact hm (PiNat.apply_eq_of_lt_firstDiff h)
  · by_contra! h
    exact PiNat.apply_firstDiff_ne hfg (hp _ h)

/-- Cofinal scale tuples in an ambient closure meet the actual H sets, with prescribed prefixes. -/
theorem exists_meeting_of_cofinal_ambient_closure {ι : Type*} [Finite ι] [Nonempty ι]
    (f : OmegaOne → ℕ → ℕ) (hmono : ∀ a, StrictMono (f a))
    (hinc : ∀ a b, a < b → ∀ᶠ n in atTop, f a n < f b n)
    (hunbounded : CardinalCharacteristics.IsUnbounded (range f))
    (D F : Set (ι → OmegaOne)) (hDc : D.Countable)
    (hF : CofinalOn (fun x : ι → OmegaOne ↦ x) F)
    (hclosure : tupleCode f '' F ⊆ closure (tupleCode f '' D)) (nreq : ℕ) :
    ∃ d ∈ D, ∃ y ∈ F,
      (∀ i, d i ∈ meetingSet f f (y i)) ∧
      ∀ i n, n < nreq → f (d i) n = f (y i) n := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := exists_strict_bound_countable_tuples hDc
  let S₀ := {x ∈ F | ∀ i, c < x i}
  have h₀ : CofinalOn (fun x : ι → OmegaOne ↦ x) S₀ := hF.tail c
  obtain ⟨mD, h₁⟩ := h₀.uniform_domination f hinc c (fun _ hx ↦ hx.2)
  let S₁ := {x ∈ S₀ | ∀ i n, mD ≤ n → f c n < f (x i) n}
  change CofinalOn (fun x : ι → OmegaOne ↦ x) S₁ at h₁
  obtain ⟨e, h₂⟩ := h₁.fixed_codes c (fun _ hx i ↦ (hx.1.2 i).le)
  let S₂ := {x ∈ S₁ | ∀ i, codeRestriction c (x i) = e i}
  change CofinalOn (fun x : ι → OmegaOne ↦ x) S₂ at h₂
  obtain ⟨i₀, mL, h₃⟩ := h₂.uniform_minimum f hinc
  let S₃ := {x ∈ S₂ | ∀ i n, mL ≤ n → f (x i₀) n ≤ f (x i) n}
  change CofinalOn (fun x : ι → OmegaOne ↦ x) S₃ at h₃
  let M := max (max mD mL) nreq
  obtain ⟨t₀, h₄⟩ := h₃.fixed_prefixes f M
  let S₄ := {x ∈ S₃ | ∀ i, ∀ k : Fin M, f (x i) k = t₀ i k}
  change CofinalOn (fun x : ι → OmegaOne ↦ x) S₄ at h₄
  have h₄F : S₄ ⊆ F := fun _ hx ↦ hx.1.1.1.1.1
  have hmin : ∀ x ∈ S₄, ∀ i n, M ≤ n → f (x i₀) n ≤ f (x i) n := by
    intro x hx i n hn
    exact hx.1.2 i n ((le_max_right mD mL).trans ((le_max_left _ _).trans hn))
  have hshort : ∀ n < M, BddAbove ((fun x : ι → OmegaOne ↦ f (x i₀) n) '' S₄) := by
    intro n hn
    refine ⟨t₀ i₀ ⟨n, hn⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hx.2 i₀ ⟨n, hn⟩).le
  obtain ⟨m, t, hw⟩ := exists_joint_escape (fun (x : ι → OmegaOne) i n ↦ f (x i) n)
    S₄ i₀ M hmin hshort (h₄.unbounded_scale_coordinate f hinc hunbounded i₀)
  have hmM (i : ι) : M ≤ m i := by
    by_contra! hi
    obtain ⟨x, hx, _, hlarge⟩ := hw (t₀ i ⟨m i, hi⟩)
    have he := hx.2 i ⟨m i, hi⟩
    exact (not_lt_of_ge he.le) (hlarge i)
  obtain ⟨x, hx, hpx, _⟩ := hw 0
  obtain ⟨d, hd, hpd⟩ := exists_tuple_prefix_of_mem_closure f
    (hclosure (mem_image_of_mem _ (h₄F hx))) m t hpx
  have hed : ∀ᶠ n in atTop, ∀ i, f (d i) n < f c n :=
    eventually_all.2 fun i ↦ hinc (d i) c (hc d hd i)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hed
  let R := max (f c N) (Finset.univ.sup (fun i ↦ e i ⟨d i, hc d hd i⟩))
  obtain ⟨y, hy, hpy, hlarge⟩ := hw R
  have hdiff (i : ι) : f (d i) (m i) < f (y i) (m i) := by
    by_cases hmi : m i < N
    · exact ((hmono (d i)).monotone hmi.le).trans_lt
        ((hN N le_rfl i).trans_le (le_max_left _ _) |>.trans (hlarge i))
    · have hmD : mD ≤ m i :=
        (le_max_left mD mL).trans ((le_max_left _ _).trans (hmM i))
      exact (hN (m i) (le_of_not_gt hmi) i).trans (hy.1.1.1.2 i (m i) hmD)
  have hfirst (i : ι) : PiNat.firstDiff (f (d i)) (f (y i)) = m i :=
    firstDiff_eq_of_prefix (fun n hn ↦ (hpd i ⟨n, hn⟩).trans (hpy i ⟨n, hn⟩).symm)
      (hdiff i).ne
  refine ⟨d, hd, y, h₄F hy, ?_, ?_⟩
  · intro i
    refine ⟨(hc d hd i).trans (hy.1.1.1.1.2 i), ?_⟩
    have he : ordinalCode (y i) (d i) = e i ⟨d i, hc d hd i⟩ :=
      congrFun (hy.1.1.2 i) ⟨d i, hc d hd i⟩
    rw [hfirst i, he]
    exact ((Finset.le_sup (f := fun j ↦ e j ⟨d j, hc d hd j⟩)
      (Finset.mem_univ i)).trans (le_max_right _ _)).trans (hlarge i).le
  · intro i n hn
    have hnm : n < m i := hn.trans_le ((le_max_right _ _).trans (hmM i))
    exact (hpd i ⟨n, hnm⟩).trans (hpy i ⟨n, hnm⟩).symm

/-- A strictly eventually increasing ordinal family is injective. -/
theorem injective_of_eventually_increasing (f : OmegaOne → ℕ → ℕ)
    (hinc : ∀ a b, a < b → ∀ᶠ n in atTop, f a n < f b n) : Function.Injective f := by
  intro a b he
  rcases lt_trichotomy a b with hab | hab | hba
  · obtain ⟨n, hn⟩ := (hinc a b hab).exists
    exact False.elim ((ne_of_lt hn) (congrFun he n))
  · exact hab
  · obtain ⟨n, hn⟩ := (hinc b a hba).exists
    exact False.elim ((ne_of_lt hn) (congrFun he.symm n))

/-- The closure meeting conclusion also holds for an arbitrary, possibly uncountable, family. -/
theorem exists_meeting_of_cofinal_closure {ι : Type*} [Finite ι] [Nonempty ι]
    (f : OmegaOne → ℕ → ℕ) (hmono : ∀ a, StrictMono (f a))
    (hinc : ∀ a b, a < b → ∀ᶠ n in atTop, f a n < f b n)
    (hunbounded : CardinalCharacteristics.IsUnbounded (range f))
    (D F : Set (ι → OmegaOne))
    (hF : CofinalOn (fun x : ι → OmegaOne ↦ x) F)
    (hclosure : tupleCode f '' F ⊆ closure (tupleCode f '' D)) (nreq : ℕ) :
    ∃ d ∈ D, ∃ y ∈ F,
      (∀ i, d i ∈ meetingSet f f (y i)) ∧
      ∀ i n, n < nreq → f (d i) n = f (y i) n := by
  obtain ⟨D₀, hD₀D, hD₀c, hD₀⟩ := exists_countable_ambient_dense_tuples f
    (injective_of_eventually_increasing f hinc) D
  have hclosure₀ : tupleCode f '' F ⊆ closure (tupleCode f '' D₀) :=
    hclosure.trans ((closure_mono hD₀).trans_eq closure_closure)
  obtain ⟨d, hd, y, hy, hm, hp⟩ := exists_meeting_of_cofinal_ambient_closure f hmono hinc
    hunbounded D₀ F hD₀c hF hclosure₀ nreq
  exact ⟨d, hD₀D hd, y, hy, hm, hp⟩

/-- Every cofinal finite-tuple family contains an actual pair satisfying all H incidences. -/
theorem exists_cofinal_meeting_pair {ι : Type*} [Finite ι] [Nonempty ι]
    (f : OmegaOne → ℕ → ℕ) (hmono : ∀ a, StrictMono (f a))
    (hinc : ∀ a b, a < b → ∀ᶠ n in atTop, f a n < f b n)
    (hunbounded : CardinalCharacteristics.IsUnbounded (range f))
    (F : Set (ι → OmegaOne)) (hF : CofinalOn (fun x : ι → OmegaOne ↦ x) F) :
    ∃ d ∈ F, ∃ y ∈ F, ∀ i, d i ∈ meetingSet f f (y i) := by
  obtain ⟨d, hd, y, hy, hm, _⟩ := exists_meeting_of_cofinal_closure f hmono hinc
    hunbounded F F hF subset_closure 0
  exact ⟨d, hd, y, hy, hm⟩

end TopologyByExample.TodorcevicStrongS
end

/-! ## The uniquely closest cells in the primary construction -/

noncomputable section
open Set

namespace TopologyByExample.TodorcevicStrongS

/-- A point is uniquely closest to the centre among that centre and the comparison set. -/
def UniquelyClosest (x c : ℕ → ℕ) (S : Set (ℕ → ℕ)) : Prop :=
  x = c ∨ ∀ d ∈ S, x ≠ d ∧ PiNat.firstDiff x d < PiNat.firstDiff x c

/-- Agreement longer than one first disagreement preserves that disagreement. -/
theorem firstDiff_eq_of_longer_agreement {x c d : ℕ → ℕ}
    (hcd : c ≠ d) (h : PiNat.firstDiff c d < PiNat.firstDiff x c) :
    PiNat.firstDiff x d = PiNat.firstDiff c d := by
  apply firstDiff_eq_of_prefix
  · intro k hk
    exact (PiNat.apply_eq_of_lt_firstDiff (hk.trans h)).trans
      (PiNat.apply_eq_of_lt_firstDiff hk)
  · exact fun he ↦ PiNat.apply_firstDiff_ne hcd
      ((PiNat.apply_eq_of_lt_firstDiff h).symm.trans he)

/-- Membership in the actual isolating cylinder is exactly the uniquely closest condition. -/
theorem mem_ambientCell_iff_uniquelyClosest (u g : OmegaOne → ℕ → ℕ)
    (hu : Function.Injective u) {b c : OmegaOne} (hc : c ∈ meetingSet u g b)
    (x : ℕ → ℕ) : x ∈ ambientCell u g b c ↔
      UniquelyClosest x (u c) (otherCodes u g b c) := by
  classical
  have hclosed := isClosed_otherCodes u g hu b c
  have hcS := notMem_otherCodes u g hu hc
  have hex := PiNat.exists_disjoint_cylinder hclosed hcS
  constructor
  · intro hx
    by_cases hxc : x = u c
    · exact Or.inl hxc
    · apply Or.inr
      have hm := (PiNat.mem_cylinder_iff_le_firstDiff hxc (isolationDepth u g b c)).1 hx
      intro d hd
      have hcd : u c ≠ d := (ne_of_mem_of_not_mem hd hcS).symm
      have hlt : PiNat.firstDiff (u c) d < PiNat.firstDiff x (u c) :=
        (PiNat.firstDiff_lt_shortestPrefixDiff hclosed hcS hd).trans_le hm
      have he := firstDiff_eq_of_longer_agreement hcd hlt
      refine ⟨?_, he ▸ hlt⟩
      intro hxd
      subst d
      rw [PiNat.firstDiff_comm] at hlt
      exact lt_irrefl _ hlt
  · rintro (rfl | hx)
    · exact self_mem_ambientCell u g b c
    · by_cases hxc : x = u c
      · exact hxc ▸ self_mem_ambientCell u g b c
      · apply (PiNat.mem_cylinder_iff_le_firstDiff hxc _).2
        by_contra! hm
        have hnot : ¬Disjoint (otherCodes u g b c)
            (PiNat.cylinder (u c) (PiNat.firstDiff x (u c))) := by
          unfold isolationDepth PiNat.shortestPrefixDiff at hm
          rw [dite_eq_left hex] at hm
          exact Nat.find_min hex hm
        obtain ⟨d, hd, hdc⟩ := not_disjoint_iff_nonempty_inter.1 hnot
        have hxd := hx d hd
        have hprefix : x ∈ PiNat.cylinder d (PiNat.firstDiff x (u c)) := by
          intro k hk
          exact (PiNat.apply_eq_of_lt_firstDiff hk).trans (hdc k hk).symm
        exact (not_le_of_gt hxd.2)
          ((PiNat.mem_cylinder_iff_le_firstDiff hxd.1 _).1 hprefix)

/-- The recursive sets satisfy the exact uniquely-closest rule of the primary construction. -/
theorem mem_recursiveSet_iff_source_rule (u g : OmegaOne → ℕ → ℕ)
    (hu : Function.Injective u) (b x : OmegaOne) : x ∈ recursiveSet u g b ↔
      x = b ∨ ∃ c ∈ meetingSet u g b, x ∈ recursiveSet u g c ∧
        UniquelyClosest (u x) (u c) (otherCodes u g b c) := by
  rw [mem_recursiveSet]
  constructor
  · rintro (h | ⟨c, hc, hx, hcell⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, hc, hx, (mem_ambientCell_iff_uniquelyClosest u g hu hc _).1 hcell⟩
  · rintro (h | ⟨c, hc, hx, hcell⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, hc, hx, (mem_ambientCell_iff_uniquelyClosest u g hu hc _).2 hcell⟩

end TopologyByExample.TodorcevicStrongS
end

/-! ## Comparing ambient and recursive finite-power closures -/

noncomputable section
open Set Filter Topology

namespace TopologyByExample.TodorcevicStrongS.Space

variable {ι : Type*} [Finite ι]

/-- A finite product of recursive neighbourhoods using a common prefix depth. -/
def productBasic (u g : OmegaOne → ℕ → ℕ) (x : ι → Space u g) (n : ℕ) :
    Set (ι → Space u g) := {y | ∀ i, y i ∈ basic u g (x i) n}

/-- A common finite prefix depth refines any neighbourhood of a finite tuple. -/
theorem exists_productBasic_subset (u g : OmegaOne → ℕ → ℕ)
    {x : ι → Space u g} {U : Set (ι → Space u g)} (hU : U ∈ 𝓝 x) :
    ∃ n, productBasic u g x n ⊆ U := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, _, V, hV, hVU⟩ := hU
  have hN : ∀ i, ∃ n, basic u g (x i) n ⊆ V i := fun i ↦ by
    obtain ⟨n, _, hn⟩ := (hasBasis_nhds u g (x i)).mem_iff.1 (hV i)
    exact ⟨n, hn⟩
  choose N hN using hN
  refine ⟨Finset.univ.sup N, ?_⟩
  intro y hy
  apply hVU
  intro i _
  exact hN i (basicSet_antitone u g (x i) (Finset.le_sup (Finset.mem_univ i)) (hy i))

/-- Each common-depth product set is a neighbourhood of its centre. -/
theorem productBasic_mem_nhds (u g : OmegaOne → ℕ → ℕ) (x : ι → Space u g) (n : ℕ) :
    productBasic u g x n ∈ 𝓝 x := by
  apply eventually_all.2
  intro i
  exact (continuous_apply i).continuousAt ((hasBasis_nhds u g (x i)).mem_of_mem (i := n) trivial)

/-- The ambient closure transported back along the tuple code. -/
def ambientClosure (u g : OmegaOne → ℕ → ℕ) (D : Set (ι → Space u g)) :
    Set (ι → Space u g) := {x | tupleCode u x ∈ closure (tupleCode u '' D)}

/-- The finite-prefix meeting property, stated independently of its combinatorial proof. -/
def HasClosureMeeting (u g : OmegaOne → ℕ → ℕ) : Prop :=
  ∀ (D F : Set (ι → OmegaOne)), CofinalOn (fun x : ι → OmegaOne ↦ x) F →
    tupleCode u '' F ⊆ closure (tupleCode u '' D) → ∀ n : ℕ,
      ∃ d ∈ D, ∃ y ∈ F, (∀ i, d i ∈ meetingSet u g (y i)) ∧
        ∀ i k, k < n → u (d i) k = u (y i) k

/-- The tuples in the ambient closure but outside the recursive closure are not cofinal. -/
theorem not_cofinal_closure_difference_of_meeting
    (u g : OmegaOne → ℕ → ℕ) (hmeeting : HasClosureMeeting (ι := ι) u g)
    (D : Set (ι → Space u g)) :
    ¬CofinalOn (fun x : ι → Space u g ↦ x) (ambientClosure u g D \ closure D) := by
  intro hbad
  let T (n : ℕ) : Set (ι → Space u g) :=
    {x | x ∈ ambientClosure u g D \ closure D ∧ productBasic u g x n ⊆ (closure D)ᶜ}
  have hcover : ambientClosure u g D \ closure D ⊆ ⋃ n, T n := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_productBasic_subset u g
      (isClosed_closure.isOpen_compl.mem_nhds hx.2)
    exact mem_iUnion.2 ⟨n, hx, hn⟩
  obtain ⟨n, hn⟩ := hbad.exists_cofinal_piece T hcover
  have hclosure : tupleCode u '' T n ⊆ closure (tupleCode u '' D) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1.1
  obtain ⟨d, hd, y, hy, hmeet, hprefix⟩ := hmeeting D (T n) hn hclosure n
  have hdy : d ∈ productBasic u g y n := fun i ↦
    ⟨meetingSet_subset_recursiveSet u g (y i) (hmeet i), hprefix i⟩
  exact hy.2 hdy (subset_closure hd)

/-- The difference of the two finite-power closures lies in countably bounded coordinate strips. -/
theorem closure_difference_bounded_strips_of_meeting
    (u g : OmegaOne → ℕ → ℕ) (hmeeting : HasClosureMeeting (ι := ι) u g)
    (D : Set (ι → Space u g)) :
    ∃ a : OmegaOne, ∀ x ∈ ambientClosure u g D \ closure D,
      ∃ i, @LE.le OmegaOne inferInstance (x i) a := by
  classical
  by_contra! h
  apply not_cofinal_closure_difference_of_meeting u g hmeeting D
  intro a
  obtain ⟨x, hx, ha⟩ := h a
  exact ⟨x, hx, fun i ↦ @lt_of_not_ge OmegaOne _ _ _ (ha i)⟩


/-- Simultaneous finite-strip control for all finite powers in a fixed index universe. -/
def HasClosureStripControl (u g : OmegaOne → ℕ → ℕ) : Prop :=
  ∀ (κ : Type v) [Finite κ] [Nonempty κ] (D : Set (κ → Space u g)),
    ∃ a : OmegaOne, ∀ x ∈ ambientClosure u g D \ closure D,
      ∃ i, @LE.le OmegaOne inferInstance (x i) a

/-- Meeting proofs supply the closure-strip interface for both finite-power inductions. -/
theorem closureStripControl_of_meeting (u g : OmegaOne → ℕ → ℕ)
    (hm : ∀ (κ : Type v) [Finite κ] [Nonempty κ], HasClosureMeeting (ι := κ) u g) :
    HasClosureStripControl.{v} u g := fun κ _ _ D ↦
  closure_difference_bounded_strips_of_meeting u g (hm κ) D

/-- The actual unbounded scale satisfies finite-strip control in all finite powers. -/
theorem closureStripControl_scale (f : OmegaOne → ℕ → ℕ)
    (hmono : ∀ a, StrictMono (f a))
    (hinc : ∀ a b, a < b → ∀ᶠ n in atTop, f a n < f b n)
    (hunbounded : CardinalCharacteristics.IsUnbounded (range f)) :
    HasClosureStripControl.{v} f f :=
  closureStripControl_of_meeting f f (fun _ _ _ ↦
    exists_meeting_of_cofinal_closure f hmono hinc hunbounded)

/-- The scale construction's closure difference has the required bounded coordinate strips. -/
theorem closure_difference_bounded_strips [Nonempty ι]
    (f : OmegaOne → ℕ → ℕ) (hmono : ∀ a, StrictMono (f a))
    (hinc : ∀ a b, a < b → ∀ᶠ n in atTop, f a n < f b n)
    (hunbounded : CardinalCharacteristics.IsUnbounded (range f))
    (D : Set (ι → Space f f)) :
    ∃ a : OmegaOne, ∀ x ∈ ambientClosure f f D \ closure D,
      ∃ i, @LE.le OmegaOne inferInstance (x i) a :=
  closureStripControl_scale f hmono hinc hunbounded ι D

end TopologyByExample.TodorcevicStrongS.Space
end

/-! ## The meeting lemma for an arbitrary binary-coded ordinal family -/

noncomputable section
open Set Filter

namespace TopologyByExample.TodorcevicStrongS

/-- Regard a binary sequence family as a natural-number sequence family. -/
def binaryCode (u : OmegaOne → ℕ → Bool) (a : OmegaOne) (n : ℕ) : ℕ := (u a n).toNat

/-- Passing from binary values to natural values preserves injectivity. -/
theorem injective_binaryCode {u : OmegaOne → ℕ → Bool} (hu : Function.Injective u) :
    Function.Injective (binaryCode u) := by
  intro a b h
  apply hu
  funext n
  have hn := congrFun h n
  change (u a n).toNat = (u b n).toNat at hn
  cases h₁ : u a n <;> cases h₂ : u b n <;> simp_all

/-- A finite label is constant on a subfamily with unbounded natural values. -/
theorem exists_unbounded_finite_fiber {J K : Type*} [Finite K]
    (S : Set J) (r : J → ℕ) (label : J → K) (hr : ¬BddAbove (r '' S)) :
    ∃ k, ¬BddAbove (r '' {x ∈ S | label x = k}) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  by_contra! h
  choose b hb using h
  apply hr
  refine ⟨Finset.univ.sup b, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hb (label x) (mem_image_of_mem r ⟨hx, rfl⟩)).trans
    (Finset.le_sup (Finset.mem_univ _))

/-- Binary-coded cofinal closure tuples meet the actual H sets with any prescribed prefix. -/
theorem exists_binary_meeting_of_countable_closure {ι : Type*} [Finite ι] [Nonempty ι]
    (u : OmegaOne → ℕ → Bool) (hu : Function.Injective u)
    (g : OmegaOne → ℕ → ℕ) (hmono : ∀ a, StrictMono (g a))
    (hinc : ∀ a b, a < b → ∀ᶠ n in atTop, g a n < g b n)
    (hunbounded : CardinalCharacteristics.IsUnbounded (range g))
    (D F : Set (ι → OmegaOne)) (hDc : D.Countable)
    (hF : CofinalOn (fun x : ι → OmegaOne ↦ x) F)
    (hclosure : tupleCode (binaryCode u) '' F ⊆ closure (tupleCode (binaryCode u) '' D))
    (nreq : ℕ) :
    ∃ d ∈ D, ∃ y ∈ F, (∀ i, d i ∈ meetingSet (binaryCode u) g (y i)) ∧
      ∀ i n, n < nreq → binaryCode u (d i) n = binaryCode u (y i) n := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := exists_strict_bound_countable_tuples hDc
  let S₀ := {x ∈ F | ∀ i, c < x i}
  have h₀ : CofinalOn (fun x : ι → OmegaOne ↦ x) S₀ := hF.tail c
  obtain ⟨e, h₁⟩ := h₀.fixed_codes c (fun _ hx i ↦ (hx.2 i).le)
  let S₁ := {x ∈ S₀ | ∀ i, codeRestriction c (x i) = e i}
  change CofinalOn (fun x : ι → OmegaOne ↦ x) S₁ at h₁
  obtain ⟨i₀, m₀, h₂⟩ := h₁.uniform_minimum g hinc
  let S₂ := {x ∈ S₁ | ∀ i n, m₀ ≤ n → g (x i₀) n ≤ g (x i) n}
  change CofinalOn (fun x : ι → OmegaOne ↦ x) S₂ at h₂
  let M := max m₀ nreq
  obtain ⟨t₀, h₃⟩ := h₂.fixed_prefixes g M
  let S₃ := {x ∈ S₂ | ∀ i, ∀ k : Fin M, g (x i) k = t₀ i k}
  change CofinalOn (fun x : ι → OmegaOne ↦ x) S₃ at h₃
  obtain ⟨N, hNraw⟩ := exists_unbounded_evaluation
    (h₃.unbounded_scale_coordinate g hinc hunbounded i₀)
  have hN : ¬BddAbove ((fun x : ι → OmegaOne ↦ g (x i₀) N) '' S₃) := by
    simpa only [image_image] using hNraw
  have hMN : M ≤ N := by
    by_contra! hn
    apply hN
    refine ⟨t₀ i₀ ⟨N, hn⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hx.2 i₀ ⟨N, hn⟩).le
  let label (x : ι → OmegaOne) : ι → Fin N → Bool := fun i k ↦ u (x i) k
  obtain ⟨t, ht⟩ := exists_unbounded_finite_fiber S₃
    (fun x : ι → OmegaOne ↦ g (x i₀) N) label hN
  let S₄ := {x ∈ S₃ | label x = t}
  have hw (R : ℕ) : ∃ x ∈ S₄, ∀ i, R < g (x i) N := by
    obtain ⟨z, hz, hRz⟩ := not_bddAbove_iff.1 ht R
    obtain ⟨x, hx, rfl⟩ := hz
    refine ⟨x, hx, fun i ↦ hRz.trans_le ?_⟩
    exact hx.1.1.2 i N ((le_max_left _ _).trans hMN)
  have h₄F : S₄ ⊆ F := fun _ hx ↦ hx.1.1.1.1.1
  have hprefix (x : ι → OmegaOne) (hx : x ∈ S₄) (i : ι) (k : Fin N) :
      binaryCode u (x i) k = (t i k).toNat :=
    congrArg Bool.toNat (congrFun (congrFun hx.2 i) k)
  obtain ⟨x, hx, _⟩ := hw 0
  obtain ⟨d, hd, hpd⟩ := exists_tuple_prefix_of_mem_closure (binaryCode u)
    (hclosure (mem_image_of_mem _ (h₄F hx))) (fun _ ↦ N)
    (fun i k ↦ (t i k).toNat) (hprefix x hx)
  obtain ⟨y, hy, hlarge⟩ := hw (Finset.univ.sup (fun i ↦ e i ⟨d i, hc d hd i⟩))
  have hdy (i : ι) : d i < y i := (hc d hd i).trans (hy.1.1.1.1.2 i)
  have hdiff (i : ι) : N ≤ PiNat.firstDiff (binaryCode u (d i)) (binaryCode u (y i)) := by
    apply (PiNat.mem_cylinder_iff_le_firstDiff ((injective_binaryCode hu).ne (hdy i).ne) N).1
    intro k hk
    exact (hpd i ⟨k, hk⟩).trans (hprefix y hy i ⟨k, hk⟩).symm
  refine ⟨d, hd, y, h₄F hy, ?_, ?_⟩
  · intro i
    refine ⟨hdy i, ?_⟩
    have he : ordinalCode (y i) (d i) = e i ⟨d i, hc d hd i⟩ :=
      congrFun (hy.1.1.1.2 i) ⟨d i, hc d hd i⟩
    rw [he]
    exact ((Finset.le_sup (Finset.mem_univ i)).trans (hlarge i).le).trans
      ((hmono (y i)).monotone (hdiff i))
  · intro i k hk
    have hkN : k < N := hk.trans_le ((le_max_right _ _).trans hMN)
    exact (hpd i ⟨k, hkN⟩).trans (hprefix y hy i ⟨k, hkN⟩).symm

/-- The binary-coded meeting conclusion holds for arbitrary ambient-closure families. -/
theorem closureMeeting_binary {ι : Type*} [Finite ι] [Nonempty ι]
    (u : OmegaOne → ℕ → Bool) (hu : Function.Injective u)
    (g : OmegaOne → ℕ → ℕ) (hmono : ∀ a, StrictMono (g a))
    (hinc : ∀ a b, a < b → ∀ᶠ n in atTop, g a n < g b n)
    (hunbounded : CardinalCharacteristics.IsUnbounded (range g)) :
    Space.HasClosureMeeting (ι := ι) (binaryCode u) g := by
  intro D F hF hclosure nreq
  obtain ⟨D₀, hD₀D, hD₀c, hD₀⟩ := exists_countable_ambient_dense_tuples (binaryCode u)
    (injective_binaryCode hu) D
  have hclosure₀ : tupleCode (binaryCode u) '' F ⊆ closure (tupleCode (binaryCode u) '' D₀) :=
    hclosure.trans ((closure_mono hD₀).trans_eq closure_closure)
  obtain ⟨d, hd, y, hy, hm, hp⟩ := exists_binary_meeting_of_countable_closure u hu g hmono hinc
    hunbounded D₀ F hD₀c hF hclosure₀ nreq
  exact ⟨d, hD₀D hd, y, hy, hm, hp⟩

/-- Binary-coded ordinal families satisfy the shared finite-power closure-strip interface. -/
theorem closureStripControl_binary (u : OmegaOne → ℕ → Bool) (hu : Function.Injective u)
    (g : OmegaOne → ℕ → ℕ) (hmono : ∀ a, StrictMono (g a))
    (hinc : ∀ a b, a < b → ∀ᶠ n in atTop, g a n < g b n)
    (hunbounded : CardinalCharacteristics.IsUnbounded (range g)) :
    Space.HasClosureStripControl (binaryCode u) g :=
  Space.closureStripControl_of_meeting (binaryCode u) g
    (fun _ _ _ ↦ closureMeeting_binary u hu g hmono hinc hunbounded)

end TopologyByExample.TodorcevicStrongS
end

/-! ## Hereditary separability of every finite power -/

noncomputable section
open Set Filter Topology TopologicalSpace

namespace TopologyByExample.TodorcevicStrongS.Space


/-- Every subset of a finite power has a countable dense subset contained in it. -/
theorem exists_countable_dense_finite_power_aux
    (u g : OmegaOne → ℕ → ℕ) (hu : Function.Injective u)
    (hstrip : HasClosureStripControl.{v} u g) (n : ℕ) :
    ∀ (ι : Type v) [Fintype ι], Fintype.card ι = n → ∀ B : Set (ι → Space u g),
      ∃ D ⊆ B, D.Countable ∧ B ⊆ closure D := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ hcard B
    cases isEmpty_or_nonempty ι with
    | inl hι =>
      let := hι
      exact ⟨B, subset_rfl, Set.to_countable B, subset_closure⟩
    | inr hι =>
      let := hι
      obtain ⟨D₀raw, hD₀B, hD₀c, hD₀⟩ := exists_countable_ambient_dense_tuples u hu B
      let D₀ : Set (ι → Space u g) := D₀raw
      obtain ⟨a, ha⟩ := hstrip ι D₀
      let K := ι × Iic a
      let : Countable (Iic a) := (OmegaOne.countable_Iic a).to_subtype
      let S (k : K) : Set (ι → Space u g) := {x | x ∈ B ∧ x k.1 = k.2.val}
      have hS (k : K) : ∃ D ⊆ S k, D.Countable ∧ S k ⊆ closure D := by
        let J := {j : ι // j ≠ k.1}
        have hJ : Fintype.card J < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (x := k.1) (not_not_intro rfl)
        have hsmall := ih (Fintype.card J) hJ J rfl
        let e : (J → Space u g) → (ι → Space u g) :=
          fun z ↦ (Homeomorph.funSplitAt (Space u g) k.1).symm (k.2.val, z)
        have he : Continuous e :=
          (Homeomorph.funSplitAt (Space u g) k.1).symm.continuous.comp
            (continuous_const.prodMk continuous_id)
        apply exists_countable_dense_subset_of_continuous_image hsmall he (S k)
        intro x hx
        refine ⟨fun j ↦ x j.val, ?_⟩
        have hp : (Homeomorph.funSplitAt (Space u g) k.1) x =
            (k.2.val, fun j : J ↦ x j.val) := Prod.ext hx.2 rfl
        exact (congrArg (Homeomorph.funSplitAt (Space u g) k.1).symm hp).symm.trans
          ((Homeomorph.funSplitAt (Space u g) k.1).symm_apply_apply x)
      choose E hES hEc hSE using hS
      let D := D₀ ∪ ⋃ k, E k
      refine ⟨D, ?_, hD₀c.union (countable_iUnion hEc), ?_⟩
      · intro x hx
        rcases hx with hx | hx
        · exact hD₀B hx
        · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
          exact (hES k hk).1
      · intro x hx
        by_cases hxD : x ∈ closure D₀
        · exact closure_mono subset_union_left hxD
        · have hxambient : x ∈ ambientClosure u g D₀ :=
            hD₀ (mem_image_of_mem _ hx)
          obtain ⟨i, hi⟩ := ha x ⟨hxambient, hxD⟩
          let k : K := (i, ⟨x i, hi⟩)
          have hxS : x ∈ S k := ⟨hx, rfl⟩
          exact closure_mono (fun y hy ↦ Or.inr (mem_iUnion.2 ⟨k, hy⟩)) (hSE k hxS)

/-- Every subspace of every finite power of the constructed scale topology is separable. -/
theorem separableSpace_finite_power_subtype {ι : Type v} [Finite ι]
    (f : OmegaOne → ℕ → ℕ) (hmono : ∀ a, StrictMono (f a))
    (hinc : ∀ a b, a < b → ∀ᶠ n in atTop, f a n < f b n)
    (hunbounded : CardinalCharacteristics.IsUnbounded (range f))
    (B : Set (ι → Space f f)) : SeparableSpace B := by
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨D, hDB, hDc, hD⟩ :=
    exists_countable_dense_finite_power_aux f f (injective_of_eventually_increasing f hinc)
      (closureStripControl_scale f hmono hinc hunbounded) (Fintype.card ι) ι rfl B
  exact separableSpace_of_countable_dense_subset hDc hDB hD

end TopologyByExample.TodorcevicStrongS.Space
end

/-! ## Perfect normality of every finite power -/

noncomputable section
open Set Filter Topology TopologicalSpace

namespace TopologyByExample.TodorcevicStrongS.Space


/-- The ambient code on finite or infinite tuples is continuous. -/
theorem continuous_tuple_code {ι : Type*} (u g : OmegaOne → ℕ → ℕ) :
    Continuous (fun x : ι → Space u g ↦ tupleCode u x) :=
  continuous_pi fun i ↦ (continuous_code u g).comp (continuous_apply i)

/-- Every open set in a finite power of the actual scale topology is a countable clopen union. -/
theorem sigmaClopen_finite_power_aux
    (u g : OmegaOne → ℕ → ℕ) (hu : Function.Injective u)
    (hstrip : HasClosureStripControl.{v} u g) (n : ℕ) :
    ∀ (ι : Type v) [Fintype ι], Fintype.card ι = n → ∀ U : Set (ι → Space u g),
      IsOpen U → IsSigmaClopen U := by
  classical
  let := zeroDimensionalSpace u g hu
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ hcard U hU
    cases isEmpty_or_nonempty ι with
    | inl hι =>
      let := hι
      exact IsSigmaClopen.of_isOpen hU
    | inr hι =>
      let := hι
      let K := Uᶜ
      obtain ⟨a, ha⟩ := hstrip ι K
      let L := ι × Iic a
      let : Countable (Iic a) := (OmegaOne.countable_Iic a).to_subtype
      let W (k : L) : Set (ι → Space u g) :=
        U ∩ (fun x : ι → Space u g ↦ x k.1) ⁻¹' basic u g k.2.val 0
      have hW (k : L) : IsSigmaClopen (W k) := by
        let J := {j : ι // j ≠ k.1}
        have hJ : Fintype.card J < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (x := k.1) (not_not_intro rfl)
        have hcount : (basic u g k.2.val 0).Countable :=
          (countable_recursiveSet u g k.2.val).mono inter_subset_left
        exact sigmaClopen_open_coordinate_strip k.1 hcount
          (isClopen_basic u g hu k.2.val 0)
          (ih (Fintype.card J) hJ J rfl) hU
      have hambient : IsSigmaClopen (ambientClosure u g K)ᶜ :=
        (IsSigmaClopen.of_isOpen isClosed_closure.isOpen_compl).preimage
          (continuous_tuple_code u g)
      have hdecomp : U = (ambientClosure u g K)ᶜ ∪ ⋃ k, W k := by
        ext x
        constructor
        · intro hx
          by_cases hxa : x ∈ ambientClosure u g K
          · apply Or.inr
            have hxK : x ∉ closure K := by
              rw [hU.isClosed_compl.closure_eq]
              exact not_not_intro hx
            obtain ⟨i, hi⟩ := ha x ⟨hxa, hxK⟩
            exact mem_iUnion.2 ⟨(i, ⟨x i, hi⟩), hx, self_mem_basicSet u g (x i) 0⟩
          · exact Or.inl hxa
        · rintro (hx | hx)
          · by_contra hxU
            apply hx
            exact subset_closure (mem_image_of_mem _ hxU)
          · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
            exact hk.1
      rw [hdecomp, union_eq_iUnion]
      apply IsSigmaClopen.iUnion
      intro b
      cases b
      · exact IsSigmaClopen.iUnion hW
      · exact hambient

/-- Every finite power of the constructed scale topology is perfectly normal. -/
theorem perfectlyNormalSpace_finite_power {ι : Type v} [Finite ι]
    (f : OmegaOne → ℕ → ℕ) (hmono : ∀ a, StrictMono (f a))
    (hinc : ∀ a b, a < b → ∀ᶠ n in atTop, f a n < f b n)
    (hunbounded : CardinalCharacteristics.IsUnbounded (range f)) :
    PerfectlyNormalSpace (ι → Space f f) := by
  let : Fintype ι := Fintype.ofFinite ι
  exact perfectlyNormalSpace_of_sigmaClopen_opens
    (sigmaClopen_finite_power_aux f f (injective_of_eventually_increasing f hinc)
      (closureStripControl_scale f hmono hinc hunbounded) (Fintype.card ι) ι rfl)

end TopologyByExample.TodorcevicStrongS.Space
end

/-! ## Refining arbitrary real sets of cardinality aleph one -/

noncomputable section
open Set Filter Topology TopologicalSpace

namespace TopologyByExample.TodorcevicStrongS

/-- The topological conclusions, including the full finite-power requirements. -/
def StrongRefinementProperties (X : Type*) [TopologicalSpace X] : Prop :=
  FirstCountableTopology X ∧ LocallyCompactSpace X ∧ T2Space X ∧ ZeroDimensionalSpace X ∧
    (∀ x : X, ∃ U : Set X, U.Countable ∧ IsOpen U ∧ x ∈ U) ∧
      ∀ n : ℕ, PerfectlyNormalSpace (Fin n → X) ∧
        ∀ S : Set (Fin n → X), SeparableSpace S

/-- An actual omega-one unbounded scale refines any second-countable T0 space of size aleph one. -/
theorem exists_strong_refinement_of_scale (X : Type) [tX : TopologicalSpace X]
    [SecondCountableTopology X] [T0Space X] (hX : Cardinal.mk X = Cardinal.aleph 1)
    (g : OmegaOne → ℕ → ℕ) (hmono : ∀ a, StrictMono (g a))
    (hinc : ∀ a b, a < b → ∀ᶠ n in atTop, g a n < g b n)
    (hunbounded : CardinalCharacteristics.IsUnbounded (range g)) :
    ∃ t : TopologicalSpace X, t ≤ tX ∧ @StrongRefinementProperties X t := by
  classical
  let B := Classical.choice (nonempty_binaryBasis X)
  let e : OmegaOne ≃ X := Classical.choice
    (Cardinal.eq.1 (OrdinalCardinalities.omegaOne.trans hX.symm))
  let u : OmegaOne → ℕ → Bool := B.code ∘ e
  have hu : Function.Injective u := B.injective_code.comp e.injective
  let Z := Space (binaryCode u) g
  have hcode : Continuous (fun z : Z ↦ fun n ↦ (B.code (e z) n).toNat) :=
    Space.continuous_code (binaryCode u) g
  have hEold : Continuous (show Z → X from e) := B.continuous_of_code hcode
  let t : TopologicalSpace X :=
    TopologicalSpace.induced (show X → Z from e.symm) inferInstance
  let E : @Homeomorph X Z t inferInstance :=
    (show X ≃ Z from e.symm).toHomeomorphOfIsInducing ⟨rfl⟩
  have hfiner : t ≤ tX := by
    apply continuous_id_iff_le.1
    have heq : (show Z → X from e) ∘ (E : X → Z) = id := by
      funext x
      exact e.apply_symm_apply x
    rw [← heq]
    exact @Continuous.comp X Z X t _ tX _ _ hEold E.continuous
  refine ⟨t, hfiner, ?_⟩
  let : TopologicalSpace X := t
  let : T2Space Z := Space.t2Space (binaryCode u) g (injective_binaryCode hu)
  let : LocallyCompactSpace Z := Space.locallyCompactSpace (binaryCode u) g
    (injective_binaryCode hu)
  let : ZeroDimensionalSpace Z := Space.zeroDimensionalSpace (binaryCode u) g
    (injective_binaryCode hu)
  have hstrip := closureStripControl_binary u hu g hmono hinc hunbounded
  refine ⟨E.isEmbedding.firstCountableTopology, E.isOpenEmbedding.locallyCompactSpace,
    E.isEmbedding.t2Space, zeroDimensionalSpace_of_isInducing E.isInducing, ?_, ?_⟩
  · intro x
    obtain ⟨U, hUc, hUo, hx⟩ := Space.exists_countable_open_nhds (binaryCode u) g (E x)
    exact ⟨E ⁻¹' U, hUc.preimage E.injective, hUo.preimage E.continuous, hx⟩
  · intro n
    let EP : (Fin n → X) ≃ₜ (Fin n → Z) := Homeomorph.piCongrRight (fun _ ↦ E)
    let : PerfectlyNormalSpace (Fin n → Z) := perfectlyNormalSpace_of_sigmaClopen_opens
      (Space.sigmaClopen_finite_power_aux (binaryCode u) g (injective_binaryCode hu)
        hstrip (Fintype.card (Fin n)) (Fin n) rfl)
    refine ⟨EP.isInducing.perfectlyNormalSpace, ?_⟩
    intro S
    obtain ⟨D, hDS, hDc, hD⟩ := exists_countable_dense_subset_of_continuous_image
      (Space.exists_countable_dense_finite_power_aux (binaryCode u) g (injective_binaryCode hu)
        hstrip (Fintype.card (Fin n)) (Fin n) rfl) EP.symm.continuous S
      (fun x _ ↦ ⟨EP x, EP.symm_apply_apply x⟩)
    exact separableSpace_of_countable_dense_subset hDc hDS hD

/-- The bounding-number hypothesis supplies the actual scale for the refinement theorem. -/
theorem exists_strong_refinement (X : Type) [tX : TopologicalSpace X]
    [SecondCountableTopology X] [T0Space X] (hX : Cardinal.mk X = Cardinal.aleph 1)
    (hb : CardinalCharacteristics.boundingNumber = Cardinal.aleph 1) :
    ∃ t : TopologicalSpace X, t ≤ tX ∧ @StrongRefinementProperties X t := by
  obtain ⟨g, hm, hi, hu⟩ := CardinalCharacteristics.exists_omegaOne_bounding_scale hb
  exact exists_strong_refinement_of_scale X hX g hm hi hu

/-- Every real set of size aleph one admits the stated finer topology when b is aleph one. -/
theorem exists_strong_refinement_real (A : Set ℝ) (hA : Cardinal.mk A = Cardinal.aleph 1)
    (hb : CardinalCharacteristics.boundingNumber = Cardinal.aleph 1) :
    ∃ t : TopologicalSpace A,
      t ≤ TopologicalSpace.induced (Subtype.val : A → ℝ) inferInstance ∧
      @StrongRefinementProperties A t :=
  exists_strong_refinement A hA hb

end TopologyByExample.TodorcevicStrongS
end

/-! ## Structural properties of the recursive strong S-space -/

noncomputable section
open Set Filter Topology TopologicalSpace

namespace TopologyByExample.TodorcevicStrongS.Space

variable (u g : OmegaOne → ℕ → ℕ)

/-- The construction retains exactly the ordinal carrier of cardinality aleph one. -/
theorem cardinality : Cardinal.mk (Space u g) = Cardinal.aleph 1 :=
  OrdinalCardinalities.omegaOne

instance : Uncountable (Space u g) := inferInstanceAs (Uncountable OmegaOne)

instance : Nonempty (Space u g) := ⟨(⊥ : OmegaOne)⟩

/-- The countable open neighbourhood cover has no countable subcover. -/
theorem not_lindelofSpace : ¬LindelofSpace (Space u g) := by
  intro h
  choose U hUc hUo hU using exists_countable_open_nhds u g
  obtain ⟨D, hDc, hD⟩ := LindelofSpace.elim_nhds_subcover U fun x ↦ (hUo x).mem_nhds (hU x)
  have hc : (⋃ x ∈ D, U x).Countable := hDc.biUnion fun x _ ↦ hUc x
  rw [hD, countable_univ_iff] at hc
  exact not_countable hc

/-- The least point of every nonempty subset is isolated within it. -/
theorem scatteredSpace : ScatteredSpace (Space u g) := by
  apply scatteredSpace_iff_exists_isolated.2
  intro S hS
  obtain ⟨a, ha, hmin⟩ :=
    (wellFounded_lt : WellFounded ((· < ·) : OmegaOne → OmegaOne → Prop)).has_min S hS
  refine ⟨a, ha, basic u g a 0, (isOpen_basic u g a 0).mem_nhds (self_mem_basicSet u g a 0), ?_⟩
  intro x hx
  exact @le_antisymm OmegaOne inferInstance x a (recursiveSet_subset_Iic u g a hx.1.1)
    ((@not_lt OmegaOne inferInstance x a).1 (hmin x hx.2))

/-- The injective Baire code gives a coarser metrizable topology. -/
theorem submetrizableSpace (hu : Function.Injective u) : SubmetrizableSpace (Space u g) := by
  refine ⟨TopologicalSpace.induced (fun x : Space u g ↦ u x) inferInstance,
    continuous_iff_le_induced.1 (continuous_code u g), ?_⟩
  let : TopologicalSpace (Space u g) :=
    TopologicalSpace.induced (fun x : Space u g ↦ u x) inferInstance
  exact (show Topology.IsEmbedding (fun x : Space u g ↦ u x) from ⟨⟨rfl⟩, hu⟩).metrizableSpace

variable (f : OmegaOne → ℕ → ℕ) (hmono : ∀ a, StrictMono (f a))
variable (hinc : ∀ a b, a < b → ∀ᶠ n in atTop, f a n < f b n)
variable (hunbounded : CardinalCharacteristics.IsUnbounded (range f))

include hmono hinc hunbounded in
/-- The single-coordinate specialization is perfectly normal. -/
theorem perfectlyNormalSpace : PerfectlyNormalSpace (Space f f) := by
  let : PerfectlyNormalSpace (Fin 1 → Space f f) :=
    perfectlyNormalSpace_finite_power f hmono hinc hunbounded
  exact (Homeomorph.piUnique (fun _ : Fin 1 ↦ Space f f)).symm.isInducing.perfectlyNormalSpace

include hmono hinc hunbounded in
/-- Every subspace of the constructed space is separable. -/
theorem separableSpace_subtype (S : Set (Space f f)) : SeparableSpace S := by
  let E := Homeomorph.piUnique (fun _ : Fin 1 ↦ Space f f)
  obtain ⟨D, hDS, hDc, hD⟩ := exists_countable_dense_subset_of_continuous_image
    (exists_countable_dense_finite_power_aux f f (injective_of_eventually_increasing f hinc)
      (closureStripControl_scale f hmono hinc hunbounded) 1 (Fin 1) rfl)
    E.continuous S (fun x _ ↦ ⟨E.symm x, E.apply_symm_apply x⟩)
  exact separableSpace_of_countable_dense_subset hDc hDS hD

include hmono hinc hunbounded in
/-- Hereditary separability makes every closed discrete subset countable. -/
theorem countableExtent : ∀ S : Set (Space f f), ¬S.Countable → ∃ x, AccPt x (𝓟 S) := by
  apply countableExtent_iff.2
  intro S _ hS
  let : DiscreteTopology S := isDiscrete_iff_discreteTopology.1 hS
  let : SeparableSpace S := separableSpace_subtype f hmono hinc hunbounded S
  let : Countable S := separableSpace_iff_countable.1 inferInstance
  exact Set.to_countable S

include hunbounded in
/-- An unbounded continuous Baire code prevents pseudocompactness. -/
theorem not_pseudocompactSpace : ¬PseudocompactSpace (Space f f) := by
  intro h
  have hbound : ∀ n : ℕ, ∃ k : ℕ, ∀ a : Space f f, f a n ≤ k := by
    intro n
    let F : C(Space f f, ℝ) := ⟨fun a ↦ (f a n : ℝ),
      continuous_of_discreteTopology.comp ((continuous_apply n).comp (continuous_code f f))⟩
    obtain ⟨M, hM⟩ := PseudocompactSpace.bddAbove_range F
    obtain ⟨k, hk⟩ := exists_nat_gt M
    refine ⟨k, fun a ↦ ?_⟩
    have ha : (f a n : ℝ) < k := (hM (mem_range_self a)).trans_lt hk
    exact (Nat.cast_lt.1 ha).le
  choose k hk using hbound
  apply hunbounded
  refine ⟨k, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact Eventually.of_forall (hk · a)

end TopologyByExample.TodorcevicStrongS.Space
end
