/-
Copyright (c) 2026 Yuki Obuchi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuki Obuchi
-/
module

-- Upstream code is MIT-licensed. The entry module includes the license text.
-- Modified for Lean Pool.

public import LeanPool.TseitinPCRSpace.Statement
public import LeanPool.TseitinPCRSpace.Rado
import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Lemma B (the compression lemma, size form) and the dynamics

Paper: Sections 3 and 4 (the cycle-space matroid, houses, Lemma 4.2) and Proposition 9.1
(the invariant on the size of the house). "Lemma B" is the compression lemma.
All steps are proved: the linear rank function of the coordinate matroid of `Z` and its
cographic formula (walk vectors and component sums), the contraction identity, lemma B
(items, deficiency, joint Rado representatives, parity repair) and the dynamics.
-/

@[expose] public section

namespace TseitinPCRSpace

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A binary clause on two distinct edges forbidding the pattern `(a, b)`. -/
structure PairClause (G : SimpleGraph V) where
  /-- The first edge of the two-literal clause. -/
  e : Edge G
  /-- The second edge of the two-literal clause. -/
  f : Edge G
  /-- The assigned value on the first edge that makes its literal true. -/
  a : ZMod 2
  /-- The assigned value on the second edge that makes its literal true. -/
  b : ZMod 2
  ne : e ≠ f
deriving DecidableEq

/-- Support of a pair clause. -/
def PairClause.supp {G : SimpleGraph V} (c : PairClause G) : Finset (Edge G) := {c.e, c.f}

/-- Satisfaction of a pair clause. -/
def PairClause.Sat {G : SimpleGraph V} (c : PairClause G) (x : Assignment G) : Prop :=
  ¬ (x c.e = c.a ∧ x c.f = c.b)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## Step 2: the `F₂` cycle space and its coordinate matroid -/

/-- The incidence map `x ↦ (u ↦ ∑_{e ∋ u} x e)`. -/
noncomputable def incidenceMap : Assignment G →ₗ[ZMod 2] (V → ZMod 2) :=
  LinearMap.pi fun u => ∑ e ∈ incidentEdges G u, LinearMap.proj e

/-- The cycle space `Z = ker(incidence)`. -/
noncomputable def cycleSpace : Submodule (ZMod 2) (Assignment G) :=
  LinearMap.ker (incidenceMap G)

/-- Restriction of an assignment to the coordinates `B`. -/
noncomputable def restrictTo (B : Finset (Edge G)) : Assignment G →ₗ[ZMod 2] (B → ZMod 2) :=
  LinearMap.pi fun e : B => LinearMap.proj (e : Edge G)

/-- Linear rank of `B`: `dim proj_B Z`. -/
noncomputable def linRank (B : Finset (Edge G)) : ℕ :=
  Module.finrank (ZMod 2) ((cycleSpace G).map (restrictTo G B))

/-- Rank–nullity for the restriction of a linear map to a subspace. -/
theorem finrank_map_add_finrank_inf_ker {K W W₂ : Type*} [Field K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] [AddCommGroup W₂] [Module K W₂]
    (P : Submodule K W) (f : W →ₗ[K] W₂) :
    Module.finrank K (P.map f) + Module.finrank K ↥(P ⊓ LinearMap.ker f) =
      Module.finrank K P := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict P)
  rw [LinearMap.range_domRestrict] at h
  have h2 : Module.finrank K (LinearMap.ker (f.domRestrict P)) =
      Module.finrank K ↥(P ⊓ LinearMap.ker f) := by
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
      Submodule.map_comap_subtype]
  omega

/-- Assignments vanishing on `B`. -/
def vanishOn (B : Finset (Edge G)) : Submodule (ZMod 2) (Assignment G) where
  carrier := {x | ∀ e ∈ B, x e = 0}
  add_mem' := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    intro e he
    simp [hx e he, hy e he]
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro e he
    simp [hx e he]

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem mem_vanishOn {B : Finset (Edge G)} {x : Assignment G} :
    x ∈ vanishOn G B ↔ ∀ e ∈ B, x e = 0 := Iff.rfl

variable [Finite V] in
omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem ker_restrictTo (B : Finset (Edge G)) :
    LinearMap.ker (restrictTo G B) = vanishOn G B := by
  classical
  let _ := Fintype.ofFinite V
  ext x
  rw [LinearMap.mem_ker, mem_vanishOn]
  constructor
  · intro h e he
    have := congrFun h ⟨e, he⟩
    simpa [restrictTo] using this
  · intro h
    funext e
    simp [restrictTo, h e.val e.property]

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem vanishOn_anti {A B : Finset (Edge G)} (h : A ⊆ B) : vanishOn G B ≤ vanishOn G A :=
  fun _ hx e he => hx e (h he)

variable [Finite V] in
omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem vanishOn_empty : vanishOn G ∅ = ⊤ := by
  classical
  let _ := Fintype.ofFinite V
  ext x
  simp [mem_vanishOn]

variable [Finite V] in
omit [DecidableRel G.Adj] [Fintype V] in
theorem vanishOn_insert (A : Finset (Edge G)) (e : Edge G) :
    vanishOn G (insert e A) = vanishOn G A ⊓ LinearMap.ker (LinearMap.proj e) := by
  classical
  let _ := Fintype.ofFinite V
  ext x
  simp only [Submodule.mem_inf, mem_vanishOn, LinearMap.mem_ker, LinearMap.proj_apply,
    Finset.mem_insert, forall_eq_or_imp]
  tauto

variable [Finite V] in
omit [DecidableRel G.Adj] [Fintype V] in
theorem vanishOn_union (A B : Finset (Edge G)) :
    vanishOn G (A ∪ B) = vanishOn G A ⊓ vanishOn G B := by
  classical
  let _ := Fintype.ofFinite V
  ext x
  simp only [Submodule.mem_inf, mem_vanishOn, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  · rintro ⟨h1, h2⟩ e (he | he)
    · exact h1 e he
    · exact h2 e he

/-- Nullity: `dim (Z ∩ {x | x vanishes on B})`. -/
noncomputable def nullity (B : Finset (Edge G)) : ℕ :=
  Module.finrank (ZMod 2) ↥(cycleSpace G ⊓ vanishOn G B)

theorem linRank_add_nullity (B : Finset (Edge G)) :
    linRank G B + nullity G B = Module.finrank (ZMod 2) (cycleSpace G) := by
  unfold linRank nullity
  rw [← ker_restrictTo]
  exact finrank_map_add_finrank_inf_ker _ _

theorem nullity_anti {A B : Finset (Edge G)} (h : A ⊆ B) : nullity G B ≤ nullity G A :=
  Submodule.finrank_mono (inf_le_inf_left _ (vanishOn_anti G h))

theorem nullity_empty : nullity G ∅ = Module.finrank (ZMod 2) (cycleSpace G) := by
  unfold nullity
  rw [vanishOn_empty, inf_top_eq]

theorem nullity_le_insert (A : Finset (Edge G)) (e : Edge G) :
    nullity G A ≤ nullity G (insert e A) + 1 := by
  have h := finrank_map_add_finrank_inf_ker (cycleSpace G ⊓ vanishOn G A)
    (LinearMap.proj (R := ZMod 2) (φ := fun _ : Edge G => ZMod 2) e)
  have h1 : Module.finrank (ZMod 2) ↥((cycleSpace G ⊓ vanishOn G A).map
      (LinearMap.proj (R := ZMod 2) (φ := fun _ : Edge G => ZMod 2) e)) ≤ 1 := by
    have := Submodule.finrank_le ((cycleSpace G ⊓ vanishOn G A).map
      (LinearMap.proj (R := ZMod 2) (φ := fun _ : Edge G => ZMod 2) e))
    rw [Module.finrank_self] at this
    exact this
  have h2 : cycleSpace G ⊓ vanishOn G A ⊓
      LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Edge G => ZMod 2) e) =
      cycleSpace G ⊓ vanishOn G (insert e A) := by
    rw [vanishOn_insert, inf_assoc]
  rw [h2] at h
  unfold nullity
  omega

theorem nullity_submod (A B : Finset (Edge G)) :
    nullity G A + nullity G B ≤ nullity G (A ∪ B) + nullity G (A ∩ B) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (cycleSpace G ⊓ vanishOn G A)
    (cycleSpace G ⊓ vanishOn G B)
  have h1 : (cycleSpace G ⊓ vanishOn G A) ⊓ (cycleSpace G ⊓ vanishOn G B) =
      cycleSpace G ⊓ vanishOn G (A ∪ B) := by
    rw [vanishOn_union]
    ext x
    simp only [Submodule.mem_inf]
    tauto
  have h2 : (cycleSpace G ⊓ vanishOn G A) ⊔ (cycleSpace G ⊓ vanishOn G B) ≤
      cycleSpace G ⊓ vanishOn G (A ∩ B) :=
    sup_le (inf_le_inf_left _ (vanishOn_anti G Finset.inter_subset_left))
      (inf_le_inf_left _ (vanishOn_anti G Finset.inter_subset_right))
  have h3 := Submodule.finrank_mono h2
  rw [h1] at h
  unfold nullity
  omega

/-- The linear rank is a matroid rank function. -/
noncomputable def linRankFn : RankFn (Edge G) where
  r := linRank G
  empty := by
    have := linRank_add_nullity G ∅
    rw [nullity_empty] at this
    omega
  mono := by
    intro A B h
    have h1 := linRank_add_nullity G A
    have h2 := linRank_add_nullity G B
    have h3 := nullity_anti G h
    omega
  insert_le := by
    intro A e
    have h1 := linRank_add_nullity G A
    have h2 := linRank_add_nullity G (insert e A)
    have h3 := nullity_le_insert G A e
    omega
  submod := by
    intro A B
    have h1 := linRank_add_nullity G A
    have h2 := linRank_add_nullity G B
    have h3 := linRank_add_nullity G (A ∪ B)
    have h4 := linRank_add_nullity G (A ∩ B)
    have h5 := nullity_submod G A B
    omega

theorem linRankFn_r (B : Finset (Edge G)) : (linRankFn G).r B = linRank G B := rfl

/-! ## Walk vectors, repair, and the dimension formulas -/

theorem zmodTwo_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

theorem zmodTwo_eq_one_of_ne_zero (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

theorem incidenceMap_apply (x : Assignment G) (u : V) :
    incidenceMap G x u = ∑ e ∈ incidentEdges G u, x e := by
  simp [incidenceMap]

/-- The incidence image of a single edge `s(a, b)` is `𝟙_a + 𝟙_b`. -/
theorem incidenceMap_single (a b : V) (hab : G.Adj a b) :
    incidenceMap G (Pi.single (⟨s(a, b), (SimpleGraph.mem_edgeSet G).mpr hab⟩ : Edge G) 1) =
      Pi.single a 1 + Pi.single b 1 := by
  have hne : a ≠ b := G.ne_of_adj hab
  funext u
  rw [incidenceMap_apply, Finset.sum_pi_single']
  simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
    Pi.add_apply, Pi.single_apply]
  by_cases ha : u = a
  · subst ha
    simp [hne]
  · by_cases hb : u = b
    · subst hb
      simp [ha]
    · simp [ha, hb]

/-- A walk in `G − S` from `u` to `w` gives an assignment vanishing on `S` whose
incidence image is `𝟙_u + 𝟙_w`. -/
theorem exists_walkVec {S : Set (Sym2 V)} {u w : V} (p : (G.deleteEdges S).Walk u w) :
    ∃ z : Assignment G, (∀ e : Edge G, (e : Sym2 V) ∈ S → z e = 0) ∧
      incidenceMap G z = Pi.single u 1 + Pi.single w 1 := by
  induction p with
  | nil =>
    refine ⟨0, fun _ _ => rfl, ?_⟩
    funext x
    simp only [map_zero, Pi.zero_apply, Pi.add_apply]
    exact (zmodTwo_add_self _).symm
  | @cons a b c h p ih =>
    obtain ⟨z, hz0, hz⟩ := ih
    have h' := SimpleGraph.deleteEdges_adj.mp h
    refine ⟨Pi.single (⟨s(a, b), (SimpleGraph.mem_edgeSet G).mpr h'.1⟩ : Edge G) 1 + z,
      ?_, ?_⟩
    · intro e he
      have hne : e ≠ ⟨s(a, b), (SimpleGraph.mem_edgeSet G).mpr h'.1⟩ := by
        rintro rfl
        exact h'.2 he
      simp [hne, hz0 e he]
    · rw [map_add, incidenceMap_single G a b h'.1, hz]
      funext x
      simp only [Pi.add_apply]
      linear_combination zmodTwo_add_self ((Pi.single b (1 : ZMod 2) : V → ZMod 2) x)

/-- Repair: if every vertex of `R` with nonzero target reaches, in `G − Y`, a vertex
outside `R`, then some assignment vanishing on `Y` has incidence image `d` on `R`. -/
theorem exists_repair (Y : Finset (Edge G)) (R : Finset V) (d : V → ZMod 2)
    (hreach : ∀ u ∈ R, d u ≠ 0 → ∃ w, w ∉ R ∧
      (G.deleteEdges (Subtype.val '' (Y : Set (Edge G)))).Reachable u w) :
    ∃ z : Assignment G, (∀ e ∈ Y, z e = 0) ∧ ∀ u ∈ R, incidenceMap G z u = d u := by
  classical
  have key : ∀ u ∈ R.filter (fun u => d u ≠ 0), ∃ (z : Assignment G) (w : V),
      (∀ e ∈ Y, z e = 0) ∧ w ∉ R ∧ incidenceMap G z = Pi.single u 1 + Pi.single w 1 := by
    intro u hu
    obtain ⟨huR, hdu⟩ := Finset.mem_filter.mp hu
    obtain ⟨w, hw, ⟨p⟩⟩ := hreach u huR hdu
    obtain ⟨z, hz0, hz⟩ := exists_walkVec G p
    refine ⟨z, w, fun e he => hz0 e ⟨e, he, rfl⟩, hw, hz⟩
  choose! zf wf hzf using key
  refine ⟨∑ u ∈ R.filter (fun u => d u ≠ 0), zf u, ?_, ?_⟩
  · intro e he
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun u hu => (hzf u hu).1 e he
  · intro u0 hu0
    rw [map_sum, Finset.sum_apply]
    have h1 : ∀ u ∈ R.filter (fun u => d u ≠ 0),
        incidenceMap G (zf u) u0 = (Pi.single u (1 : ZMod 2) : V → ZMod 2) u0 := by
      intro u hu
      obtain ⟨-, hw, hinc⟩ := hzf u hu
      have hne : u0 ≠ wf u := fun h => hw (h ▸ hu0)
      rw [hinc, Pi.add_apply, Pi.single_apply (wf u), ite_eq_right hne, add_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_pi_single]
    by_cases hd : d u0 = 0
    · simp [hd]
    · simp [hu0, zmodTwo_eq_one_of_ne_zero _ hd]

omit [DecidableEq V] in
theorem finrank_vanishOn (B : Finset (Edge G)) :
    Module.finrank (ZMod 2) (vanishOn G B) + B.card = Fintype.card (Edge G) := by
  classical
  have h := LinearMap.finrank_range_add_finrank_ker (restrictTo G B)
  have hsurj : LinearMap.range (restrictTo G B) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro g
    refine ⟨fun e => if h : e ∈ B then g ⟨e, h⟩ else 0, ?_⟩
    funext e
    simp [restrictTo, e.property]
  rw [hsurj, finrank_top, ker_restrictTo] at h
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  omega

section Components

variable (B : Finset (Edge G))

/-- The graph `G − B`. -/
abbrev delG : SimpleGraph V := G.deleteEdges (Subtype.val '' (B : Set (Edge G)))

/-- Sums of a vertex vector over the components of `G − B`. -/
noncomputable def compSum :
    (V → ZMod 2) →ₗ[ZMod 2] ((delG G B).ConnectedComponent → ZMod 2) := by
  classical
  exact LinearMap.pi fun C =>
    ∑ u ∈ Finset.univ.filter (fun u => (delG G B).connectedComponentMk u = C), LinearMap.proj u

omit [DecidableEq V] [DecidableRel G.Adj] in
open scoped Classical in
theorem compSum_apply (d : V → ZMod 2) (C : (delG G B).ConnectedComponent) :
    compSum G B d C =
      ∑ u ∈ Finset.univ.filter (fun u => (delG G B).connectedComponentMk u = C), d u := by
  simp [compSum]

omit [DecidableRel G.Adj] in
open scoped Classical in
theorem compSum_single (a : V) (C : (delG G B).ConnectedComponent) :
    compSum G B (Pi.single a 1) C =
      if (delG G B).connectedComponentMk a = C then 1 else 0 := by
  classical
  rw [compSum_apply, Finset.sum_pi_single']
  simp

theorem compSum_incidence (x : Assignment G) (hx : x ∈ vanishOn G B) :
    compSum G B (incidenceMap G x) = 0 := by
  classical
  have hdec : x = ∑ e, Pi.single e (x e) := by
    funext e0
    rw [Finset.sum_apply, Finset.sum_pi_single]
    simp
  rw [hdec, map_sum, map_sum]
  refine Finset.sum_eq_zero ?_
  rintro e -
  by_cases heB : e ∈ B
  · rw [hx e heB, Pi.single_zero, map_zero, map_zero]
  · have hxe : x e = 0 ∨ x e = 1 := by
      generalize x e = t
      fin_cases t
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hxe with h0 | h1
    · rw [h0, Pi.single_zero, map_zero, map_zero]
    rw [h1]
    clear h1
    obtain ⟨e, he⟩ := e
    revert he heB
    refine Sym2.ind (fun a b => ?_) e
    intro he heB
    have hab : G.Adj a b := (SimpleGraph.mem_edgeSet G).mp he
    have hmk : (delG G B).connectedComponentMk a = (delG G B).connectedComponentMk b := by
      apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hab, ?_⟩
      rintro ⟨e', he', heq⟩
      have : e' = ⟨s(a, b), he⟩ := Subtype.ext heq
      exact heB (this ▸ he')
    have := incidenceMap_single G a b hab
    rw [this, map_add]
    funext C
    simp only [Pi.add_apply, compSum_single, hmk, Pi.zero_apply]
    exact zmodTwo_add_self _

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem connectedComponentMk_surjective :
    Function.Surjective (delG G B).connectedComponentMk :=
  fun C => C.ind (fun v => ⟨v, rfl⟩)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem compSum_surjective : LinearMap.range (compSum G B) = ⊤ := by
  classical
  classical
  rw [LinearMap.range_eq_top]
  intro g
  set rep := Function.surjInv (connectedComponentMk_surjective G B) with hrep
  have hrep_mk : ∀ C, (delG G B).connectedComponentMk (rep C) = C :=
    Function.surjInv_eq (connectedComponentMk_surjective G B)
  refine ⟨fun u => if u = rep ((delG G B).connectedComponentMk u) then
    g ((delG G B).connectedComponentMk u) else 0, ?_⟩
  funext C
  rw [compSum_apply]
  rw [Finset.sum_congr rfl (g := fun u => if u = rep C then g C else 0)]
  · rw [Finset.sum_ite_eq']
    simp [hrep_mk]
  · intro u hu
    have hu' : (delG G B).connectedComponentMk u = C := (Finset.mem_filter.mp hu).2
    simp only [hu']

theorem map_incidence_vanishOn :
    (vanishOn G B).map (incidenceMap G) = LinearMap.ker (compSum G B) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact compSum_incidence G B x hx
  · intro d hd
    rw [LinearMap.mem_ker] at hd
    set rep := Function.surjInv (connectedComponentMk_surjective G B) with hrep
    have hrep_mk : ∀ C, (delG G B).connectedComponentMk (rep C) = C :=
      Function.surjInv_eq (connectedComponentMk_surjective G B)
    set R := Finset.univ.filter (fun u => u ≠ rep ((delG G B).connectedComponentMk u)) with hR
    obtain ⟨z, hzB, hz⟩ := exists_repair G B R d (by
      intro u _ _
      refine ⟨rep ((delG G B).connectedComponentMk u), ?_, ?_⟩
      · simp [hR, hrep_mk]
      · exact SimpleGraph.ConnectedComponent.eq.mp (hrep_mk _).symm)
    refine ⟨z, hzB, ?_⟩
    funext u
    by_cases hu : u ∈ R
    · exact hz u hu
    · set C := (delG G B).connectedComponentMk u with hC
      have hur : u = rep C := by
        by_contra hne
        exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have h1 := congrFun (compSum_incidence G B z hzB) C
      have h2 := congrFun hd C
      rw [compSum_apply, Pi.zero_apply] at h1 h2
      have h3 : ∑ v ∈ Finset.univ.filter (fun v => (delG G B).connectedComponentMk v = C),
          (incidenceMap G z v - d v) = 0 := by
        rw [Finset.sum_sub_distrib, h1, h2, sub_zero]
      rw [Finset.sum_eq_single u] at h3
      · exact sub_eq_zero.mp h3
      · intro v hv hvu
        have hvC : (delG G B).connectedComponentMk v = C := (Finset.mem_filter.mp hv).2
        have hvR : v ∈ R := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hvC]
          intro h
          exact hvu (h.trans hur.symm)
        rw [hz v hvR, sub_self]
      · intro hu'
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hC.symm⟩) hu'

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem finrank_ker_compSum :
    Module.finrank (ZMod 2) (LinearMap.ker (compSum G B)) +
      numComponentsDel G (B : Set (Edge G)) = Fintype.card V := by
  classical
  have h := LinearMap.finrank_range_add_finrank_ker (compSum G B)
  rw [compSum_surjective, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at h
  unfold numComponentsDel
  change _ + Nat.card (delG G B).ConnectedComponent = _
  simp only [Fintype.card_eq_nat_card] at h ⊢
  omega

/-- `dim (Z ∩ {x | x = 0 on B}) = |E ∖ B| − N + c(G − B)`: this subspace is the cycle space
of `G − B` (incidence image of `vanishOn B` = vectors with zero sum on each component). -/
theorem nullity_eq :
    (nullity G B : ℤ) = ((Fintype.card (Edge G) : ℤ) - B.card) - Fintype.card V +
      numComponentsDel G (B : Set (Edge G)) := by
  have h := finrank_map_add_finrank_inf_ker (vanishOn G B) (incidenceMap G)
  rw [map_incidence_vanishOn, inf_comm] at h
  have h2 := finrank_ker_compSum G B
  have h3 := finrank_vanishOn G B
  change Module.finrank (ZMod 2) (LinearMap.ker (compSum G B)) + nullity G B = _ at h
  omega

end Components

/-- `dim Z = |E| − N + 1` for connected `G`. -/
theorem finrank_cycleSpace_eq (hconn : G.Connected) :
    (Module.finrank (ZMod 2) (cycleSpace G) : ℤ) =
      (Fintype.card (Edge G) : ℤ) - Fintype.card V + 1 := by
  have h := nullity_eq G ∅
  rw [nullity_empty] at h
  have hc : numComponentsDel G ((∅ : Finset (Edge G)) : Set (Edge G)) = 1 := by
    unfold numComponentsDel
    simp only [Finset.coe_empty, Set.image_empty, SimpleGraph.deleteEdges_empty]
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨hconn.preconnected.subsingleton_connectedComponent,
      ⟨G.connectedComponentMk hconn.nonempty.some⟩⟩
  rw [hc] at h
  simp only [Finset.card_empty, Nat.cast_zero, sub_zero, Nat.cast_one] at h
  exact h

/-- `dim proj_B Z = |B| − c(G − B) + 1` for connected `G` (cographic rank). -/
theorem linRank_eq_cycleRank (hconn : G.Connected) (B : Finset (Edge G)) :
    (linRank G B : ℤ) = cycleRank G (B : Set (Edge G)) := by
  have h1 := linRank_add_nullity G B
  have h2 := finrank_cycleSpace_eq G hconn
  have h3 := nullity_eq G B
  unfold cycleRank
  rw [Set.ncard_coe_finset]
  have h1' : (linRank G B : ℤ) + nullity G B = Module.finrank (ZMod 2) (cycleSpace G) := by
    exact_mod_cast h1
  omega

/-- Independence of `B` in the coordinate matroid of `Z` iff `G − B` is connected. -/
theorem indep_iff_deleteEdges_connected (hconn : G.Connected) (B : Finset (Edge G)) :
    (linRankFn G).Indep B ↔
      (G.deleteEdges (Subtype.val '' (B : Set (Edge G)))).Connected := by
  have h := linRank_eq_cycleRank G hconn B
  unfold cycleRank at h
  rw [Set.ncard_coe_finset] at h
  have hiff : (linRankFn G).Indep B ↔ numComponentsDel G (B : Set (Edge G)) = 1 := by
    unfold RankFn.Indep
    rw [linRankFn_r]
    constructor
    · intro hi
      omega
    · intro hc
      omega
  rw [hiff, numComponentsDel, Nat.card_eq_one_iff_unique]
  have : Nonempty V := hconn.nonempty
  constructor
  · rintro ⟨hsub, -⟩
    exact ⟨fun u w => SimpleGraph.ConnectedComponent.eq.mp (Subsingleton.elim _ _)⟩
  · intro hc
    exact ⟨hc.preconnected.subsingleton_connectedComponent,
      ⟨SimpleGraph.connectedComponentMk _ hconn.nonempty.some⟩⟩

/-- Contraction identity: if `r(Y ∪ T) − r(Y) = |T|` with `T` disjoint from `Y`, then
every pattern on `T` is attained by a cycle vanishing on `Y`. -/
theorem exists_cycle_vanishing_on (Y T : Finset (Edge G)) (_hYT : Disjoint Y T)
    (hrank : ((linRankFn G).contract Y).r T = T.card) (w : Edge G → ZMod 2) :
    ∃ z ∈ cycleSpace G, (∀ e ∈ Y, z e = 0) ∧ (∀ e ∈ T, z e = w e) := by
  set P := cycleSpace G ⊓ vanishOn G Y with hP
  have h := finrank_map_add_finrank_inf_ker P (restrictTo G T)
  have hPk : P ⊓ LinearMap.ker (restrictTo G T) = cycleSpace G ⊓ vanishOn G (T ∪ Y) := by
    rw [ker_restrictTo, vanishOn_union, hP, inf_assoc, inf_comm (vanishOn G Y)]
  rw [hPk] at h
  have k1 := linRank_add_nullity G Y
  have k2 := linRank_add_nullity G (T ∪ Y)
  have k3 := nullity_anti G (Finset.subset_union_right : Y ⊆ T ∪ Y)
  rw [RankFn.contract_r, linRankFn_r, linRankFn_r] at hrank
  have hdim : Module.finrank (ZMod 2) (P.map (restrictTo G T)) =
      Module.finrank (ZMod 2) (T → ZMod 2) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    change Module.finrank (ZMod 2) (P.map (restrictTo G T)) + nullity G (T ∪ Y) =
      nullity G Y at h
    omega
  have htop := Submodule.eq_top_of_finrank_eq hdim
  have hw : (fun e : T => w e) ∈ P.map (restrictTo G T) := by
    rw [htop]
    trivial
  obtain ⟨z, hzP, hz⟩ := hw
  refine ⟨z, (Submodule.mem_inf.mp hzP).1, (Submodule.mem_inf.mp hzP).2, ?_⟩
  intro e he
  have := congrFun hz ⟨e, he⟩
  simpa [restrictTo] using this

/-! ## Houses -/

/-- `H_D`: assignments satisfying the parity constraints of all vertices of `D`. -/
def parityOn (χ : V → ZMod 2) (D : Finset V) : Set (Assignment G) :=
  {x | ∀ u ∈ D, x ∈ parityAt G χ u}

/-- Union of the supports `Φ` of a set of pair clauses. -/
def suppUnion (φ : Finset (PairClause G)) : Finset (Edge G) := φ.biUnion PairClause.supp

/-- Well-formed clause set: pairwise disjoint supports, globally independent union
(equivalently `G − Φ` connected). -/
def WellFormed (φ : Finset (PairClause G)) : Prop :=
  (∀ c ∈ φ, ∀ c' ∈ φ, c ≠ c' → Disjoint c.supp c'.supp) ∧
    (linRankFn G).Indep (suppUnion G φ)

/-- The house `H(D, φ)`. -/
def house (χ : V → ZMod 2) (D : Finset V) (φ : Finset (PairClause G)) : Set (Assignment G) :=
  parityOn G χ D ∩ {x | ∀ c ∈ φ, c.Sat x}

/-- `H_D` is nonempty for proper `D` (its rows are independent). -/
theorem parityOn_nonempty (hconn : G.Connected) (χ : V → ZMod 2) (D : Finset V)
    (hD : D ≠ Finset.univ) : (parityOn G χ D).Nonempty := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, w ∉ D := by
    by_contra h
    push Not at h
    exact hD (Finset.eq_univ_of_forall h)
  obtain ⟨z, -, hz⟩ := exists_repair G ∅ D χ (by
    intro u _ _
    refine ⟨w, hw, ?_⟩
    simp only [Finset.coe_empty, Set.image_empty, SimpleGraph.deleteEdges_empty]
    exact hconn.preconnected u w)
  refine ⟨z, fun u hu => ?_⟩
  have h1 := hz u hu
  rw [incidenceMap_apply] at h1
  exact h1

/-- `Z` is contained in the translation space of `H_D`. -/
theorem parityOn_add_cycle (χ : V → ZMod 2) (D : Finset V) (x z : Assignment G)
    (hx : x ∈ parityOn G χ D) (hz : z ∈ cycleSpace G) : x + z ∈ parityOn G χ D := by
  intro u hu
  have hzu : ∑ e ∈ incidentEdges G u, z e = 0 := by
    have := congrFun (LinearMap.mem_ker.mp hz) u
    simpa [incidenceMap] using this
  have hxu : ∑ e ∈ incidentEdges G u, x e = χ u := hx u hu
  change ∑ e ∈ incidentEdges G u, (x + z) e = χ u
  simp only [Pi.add_apply, Finset.sum_add_distrib, hzu, add_zero, hxu]

/-- A well-formed house over a proper `D` is nonempty. -/
theorem house_nonempty (hconn : G.Connected) (χ : V → ZMod 2) (D : Finset V)
    (hD : D ≠ Finset.univ) (φ : Finset (PairClause G)) (hφ : WellFormed G φ) :
    (house G χ D φ).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := parityOn_nonempty G hconn χ D hD
  let t : Edge G → ZMod 2 := fun e => ∑ c ∈ φ.filter (fun c => c.e = e), (c.a + 1)
  have ht : ∀ c ∈ φ, t c.e = c.a + 1 := by
    intro c hc
    have hfil : φ.filter (fun c' => c'.e = c.e) = {c} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hc, rfl⟩, ?_⟩
      intro c' hc'
      obtain ⟨hc'φ, hce⟩ := Finset.mem_filter.mp hc'
      by_contra hne
      have hdis := hφ.1 c' hc'φ c hc hne
      exact Finset.disjoint_left.mp hdis (Finset.mem_insert_self _ _)
        (by rw [hce]; exact Finset.mem_insert_self _ _)
    change ∑ c' ∈ φ.filter (fun c' => c'.e = c.e), (c'.a + 1) = c.a + 1
    rw [hfil, Finset.sum_singleton]
  have hrank : ((linRankFn G).contract ∅).r (suppUnion G φ) = (suppUnion G φ).card := by
    rw [RankFn.contract_r, Finset.union_empty, (linRankFn G).empty, Nat.sub_zero]
    exact hφ.2
  obtain ⟨z, hz, -, hzT⟩ := exists_cycle_vanishing_on G ∅ (suppUnion G φ)
    (Finset.disjoint_empty_left _) hrank (fun e => t e - x e)
  refine ⟨x + z, parityOn_add_cycle G χ D x z hx hz, ?_⟩
  change ∀ c ∈ φ, c.Sat (x + z)
  intro c hc
  have hce : c.e ∈ suppUnion G φ :=
    Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_insert_self _ _⟩
  have hval : (x + z) c.e = c.a + 1 := by
    simp only [Pi.add_apply, hzT c.e hce]
    rw [ht c hc]
    ring
  unfold PairClause.Sat
  rintro ⟨h1, -⟩
  rw [hval] at h1
  have hne : ∀ a : ZMod 2, a + 1 ≠ a := by decide
  exact hne c.a h1

/-! ## Step 3 (4): enclosed part and parity repair -/

/-- `enc(D, Y)`: the union of the components of `G − Y` that lie inside `D`. -/
noncomputable def enclosed (D : Finset V) (Y : Finset (Edge G)) : Finset V := by
  classical
  exact D.filter fun v =>
    ∀ w, (G.deleteEdges (Subtype.val '' (Y : Set (Edge G)))).Reachable v w → w ∈ D

theorem enclosed_subset (D : Finset V) (Y : Finset (Edge G)) : enclosed G D Y ⊆ D := by
  classical
  intro v hv
  unfold enclosed at hv
  exact (Finset.mem_filter.mp hv).1

/-- `δ(enc(D, Y)) ⊆ Y`. -/
theorem edgeBoundary_enclosed_subset (D : Finset V) (Y : Finset (Edge G)) :
    edgeBoundary G (enclosed G D Y : Set V) ⊆ (Y : Set (Edge G)) := by
  classical
  intro e he
  obtain ⟨a, b, hab, ha, hb⟩ := he
  by_contra heY
  have hadj : (G.deleteEdges (Subtype.val '' (Y : Set (Edge G)))).Adj a b := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨?_, ?_⟩
    · have := e.property
      rw [hab, SimpleGraph.mem_edgeSet] at this
      exact this
    · rintro ⟨e', he', he'eq⟩
      have : e' = e := Subtype.ext (he'eq.trans hab.symm)
      exact heY (this ▸ he')
  have ha' : a ∈ enclosed G D Y := ha
  have hb' : b ∉ enclosed G D Y := hb
  unfold enclosed at ha' hb'
  rw [Finset.mem_filter] at ha' hb'
  apply hb'
  refine ⟨ha'.2 b hadj.reachable, fun w hw => ha'.2 w (hadj.reachable.trans hw)⟩

/-- Expansion bound `h · |enc(D, Y)| ≤ |Y|` when `|D| ≤ N/2`. -/
theorem card_enclosed_le (h : ℝ) (hexp : IsEdgeExpander G h) (D : Finset V)
    (hD : 2 * D.card ≤ Fintype.card V) (Y : Finset (Edge G)) :
    h * ((enclosed G D Y).card : ℝ) ≤ (Y.card : ℝ) := by
  classical
  have h1 := hexp (enclosed G D Y : Set V)
  have h2 : (edgeBoundary G (enclosed G D Y : Set V)).ncard ≤ Y.card := by
    have := Set.ncard_le_ncard (edgeBoundary_enclosed_subset G D Y) (Finset.finite_toSet _)
    rwa [Set.ncard_coe_finset] at this
  have h3 : (enclosed G D Y).card ≤ D.card := Finset.card_le_card (enclosed_subset G D Y)
  have hc2 : (↑(enclosed G D Y) : Set V)ᶜ.ncard = Fintype.card V - (enclosed G D Y).card := by
    rw [← Finset.coe_compl, Set.ncard_coe_finset, Finset.card_compl]
  rw [Set.ncard_coe_finset, hc2, min_eq_left (by omega)] at h1
  have h2' : ((edgeBoundary G (enclosed G D Y : Set V)).ncard : ℝ) ≤ (Y.card : ℝ) := by
    exact_mod_cast h2
  linarith

/-- Parity repair: from `α ∈ H_{enc(D,Y)}` get `β ∈ H_D` agreeing with `α` on `Y`
(toggle paths inside the components of `G − Y` to a sink outside `D`). -/
theorem parity_repair (χ : V → ZMod 2) (D : Finset V) (Y : Finset (Edge G))
    (α : Assignment G) (hα : α ∈ parityOn G χ (enclosed G D Y)) :
    ∃ β ∈ parityOn G χ D, ∀ e ∈ Y, β e = α e := by
  classical
  obtain ⟨z, hzY, hz⟩ := exists_repair G Y D (fun u => χ u - incidenceMap G α u) (by
    intro u hu hd
    by_contra hno
    push Not at hno
    have huenc : u ∈ enclosed G D Y := by
      unfold enclosed
      rw [Finset.mem_filter]
      exact ⟨hu, fun w hw => by_contra fun hwD => hno w hwD hw⟩
    apply hd
    have h1 : ∑ e ∈ incidentEdges G u, α e = χ u := hα u huenc
    rw [incidenceMap_apply, h1, sub_self])
  refine ⟨α + z, ?_, ?_⟩
  · intro u hu
    change ∑ e ∈ incidentEdges G u, (α + z) e = χ u
    have h1 := hz u hu
    rw [incidenceMap_apply] at h1
    simp only [Pi.add_apply, Finset.sum_add_distrib, h1, incidenceMap_apply]
    ring
  · intro e he
    simp [hzY e he]

/-! ## Step 3 (1)–(3): items, deficiency, maximizer, joint Rado representatives -/

section Items

variable (M0 : Finset (Monomial G)) (φ : Finset (PairClause G))

/-- Items: two copies of each monomial of the dictionary, one per old clause. -/
abbrev Item : Type _ := ({m // m ∈ M0} × Fin 2) ⊕ {c // c ∈ φ}

/-- All items, as an explicit finset. -/
def allItems : Finset (Item G M0 φ) := (M0.attach ×ˢ Finset.univ).disjSum φ.attach

/-- Variables of a monomial. -/
def monoVars (m : Monomial G) : Finset (Edge G) := m.image Prod.fst

/-- Support of an item. -/
def itemSupp : Item G M0 φ → Finset (Edge G)
  | Sum.inl (m, _) => monoVars G m.val
  | Sum.inr c => c.val.supp

/-- `U(I)`. -/
def itemUnion (I : Finset (Item G M0 φ)) : Finset (Edge G) := I.biUnion (itemSupp G M0 φ)

/-- Deficiency `f(I) = |I| − r(U(I))`. -/
noncomputable def deficiency (I : Finset (Item G M0 φ)) : ℤ :=
  (I.card : ℤ) - (linRankFn G).r (itemUnion G M0 φ I)

theorem exists_max_deficiency :
    ∃ J : Finset (Item G M0 φ), ∀ I, deficiency G M0 φ I ≤ deficiency G M0 φ J := by
  have hmem : ∀ i, i ∈ allItems G M0 φ := by
    intro i
    rcases i with ⟨m, k⟩ | c
    · simp [allItems]
    · simp [allItems]
  obtain ⟨J, -, hJ⟩ := Finset.exists_max_image (allItems G M0 φ).powerset
    (deficiency G M0 φ) ⟨∅, Finset.empty_mem_powerset _⟩
  exact ⟨J, fun I => hJ I (Finset.mem_powerset.mpr fun i _ => hmem i)⟩

variable {M0 φ}

/-- (1) A maximizer contains both copies of a monomial or neither. -/
theorem max_copies (J : Finset (Item G M0 φ))
    (hJ : ∀ I, deficiency G M0 φ I ≤ deficiency G M0 φ J) (m : {m // m ∈ M0}) :
    (Sum.inl (m, 0) : Item G M0 φ) ∈ J ↔ (Sum.inl (m, 1) : Item G M0 φ) ∈ J := by
  classical
  have key : ∀ k k' : Fin 2, (Sum.inl (m, k) : Item G M0 φ) ∈ J →
      (Sum.inl (m, k') : Item G M0 φ) ∈ J := by
    intro k k' hk
    by_contra hk'
    have h1 := hJ (insert (Sum.inl (m, k')) J)
    have hU : itemUnion G M0 φ (insert (Sum.inl (m, k')) J) = itemUnion G M0 φ J := by
      unfold itemUnion
      rw [Finset.biUnion_insert]
      apply Finset.union_eq_right.mpr
      intro e he
      exact Finset.mem_biUnion.mpr ⟨_, hk, he⟩
    unfold deficiency at h1
    rw [hU, Finset.card_insert_of_notMem hk'] at h1
    push_cast at h1
    linarith
  exact ⟨key 0 1, key 1 0⟩

/-- Narrow monomials `a` (counted by their first copy) of a maximizer. -/
def narrowCount (J : Finset (Item G M0 φ)) : ℕ :=
  (J.filter fun i => Sum.elim (fun p => decide (p.2 = 0)) (fun _ => false) i = true).card

/-- Kept old clauses `b` of a maximizer. -/
def keptCount (J : Finset (Item G M0 φ)) : ℕ :=
  (J.filter fun i => i.isRight = true).card

/-- `|J| ≤ 2a + b` for a maximizer (both copies or neither). -/
theorem card_le_narrow_kept (J : Finset (Item G M0 φ))
    (hJ : ∀ I, deficiency G M0 φ I ≤ deficiency G M0 φ J) :
    J.card ≤ 2 * narrowCount G J + keptCount G J := by
  classical
  set F0 := J.filter fun i => Sum.elim (fun p => decide (p.2 = 0)) (fun _ => false) i = true
  set F1 := J.filter fun i => Sum.elim (fun p => decide (p.2 = 1)) (fun _ => false) i = true
  set FR := J.filter fun i => i.isRight = true
  have hsub : J ⊆ F0 ∪ F1 ∪ FR := by
    intro i hi
    rcases i with ⟨m, k⟩ | c
    · have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      rcases hk with rfl | rfl
      · simp [F0, hi]
      · simp [F1, hi]
    · simp [FR, hi]
  let g : Item G M0 φ → Item G M0 φ := Sum.elim (fun p => Sum.inl (p.1, 0)) Sum.inr
  have himg : F1.image g ⊆ F0 := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rcases i with ⟨m, k⟩ | c
    · have hi' := Finset.mem_filter.mp hi
      have hk : k = 1 := by simpa using hi'.2
      subst hk
      have h0 := (max_copies G J hJ m).mpr hi'.1
      simp [F0, g, h0]
    · simp [F1] at hi
  have hinj : Set.InjOn g ↑F1 := by
    intro i hi j hj hij
    rcases i with ⟨m, k⟩ | c <;> rcases j with ⟨m', k'⟩ | c'
    · have hk : k = 1 := (by simpa [F1] using hi : Sum.inl (m, k) ∈ J ∧ k = 1).2
      have hk' : k' = 1 := (by simpa [F1] using hj : Sum.inl (m', k') ∈ J ∧ k' = 1).2
      subst hk hk'
      simp only [g, Sum.elim_inl, Sum.inl.injEq, Prod.mk.injEq] at hij
      rw [hij.1]
    · simp [g] at hij
    · simp [g] at hij
    · simp only [g, Sum.elim_inr, Sum.inr.injEq] at hij
      rw [hij]
  have h1 : F1.card ≤ F0.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg
  have h2 := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  change J.card ≤ 2 * F0.card + FR.card
  omega

/-- `2b ≤ r(X)`: the supports of the kept old clauses are disjoint pairs inside `X` and
globally independent. -/
theorem two_kept_le_rank (hφ : WellFormed G φ) (J : Finset (Item G M0 φ)) :
    2 * keptCount G J ≤ (linRankFn G).r (itemUnion G M0 φ J) := by
  classical
  set FR := J.filter fun i => i.isRight = true
  set Kφ := FR.biUnion (itemSupp G M0 φ)
  have hKX : Kφ ⊆ itemUnion G M0 φ J :=
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _)
  have hKΦ : Kφ ⊆ suppUnion G φ := by
    intro e he
    obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
    rcases i with p | c
    · simp [FR] at hi
    · exact Finset.mem_biUnion.mpr ⟨c.val, c.property, he⟩
  have hind : (linRankFn G).Indep Kφ := (linRankFn G).indep_subset hφ.2 hKΦ
  have hcard : Kφ.card = 2 * FR.card := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_const_nat (m := 2)]
      · ring
      · intro i hi
        rcases i with p | c
        · simp [FR] at hi
        · exact Finset.card_pair c.val.ne
    · intro i hi j hj hij
      rcases i with p | c
      · simp [FR] at hi
      rcases j with p' | c'
      · simp [FR] at hj
      exact hφ.1 c.val c.property c'.val c'.property (fun h => hij (by rw [Subtype.ext h]))
  have hm := (linRankFn G).mono _ _ hKX
  unfold RankFn.Indep at hind
  change 2 * FR.card ≤ _
  omega

/-- (1) `b ≤ 2a` and `r(X) ≤ 4a` for a maximizer (uses global independence of `Φ`). -/
theorem kept_le_and_rank_le (hφ : WellFormed G φ) (J : Finset (Item G M0 φ))
    (hJ : ∀ I, deficiency G M0 φ I ≤ deficiency G M0 φ J) :
    keptCount G J ≤ 2 * narrowCount G J ∧
      (linRankFn G).r (itemUnion G M0 φ J) ≤ 4 * narrowCount G J := by
  have h0 := hJ ∅
  have hd0 : deficiency G M0 φ ∅ = 0 := by
    unfold deficiency itemUnion
    rw [Finset.biUnion_empty, (linRankFn G).empty]
    simp
  rw [hd0] at h0
  unfold deficiency at h0
  have h1 := card_le_narrow_kept G J hJ
  have h2 := two_kept_le_rank G hφ J
  constructor <;> omega

/-- (1) `|X| ≤ 4Ka` from `|B| ≤ K r(B)`. -/
theorem card_X_le (hconn : G.Connected) (K : ℕ)
    (hK : ∀ B : Set (Edge G), (B.ncard : ℤ) ≤ (K : ℤ) * cycleRank G B)
    (hφ : WellFormed G φ) (J : Finset (Item G M0 φ))
    (hJ : ∀ I, deficiency G M0 φ I ≤ deficiency G M0 φ J) :
    (itemUnion G M0 φ J).card ≤ 4 * K * narrowCount G J := by
  have h1 := hK (itemUnion G M0 φ J : Set (Edge G))
  rw [Set.ncard_coe_finset, ← linRank_eq_cycleRank G hconn] at h1
  have h2 := (kept_le_and_rank_le G hφ J hJ).2
  rw [linRankFn_r] at h2
  have h3 : (K : ℤ) * (linRank G (itemUnion G M0 φ J) : ℤ) ≤
      (K : ℤ) * (4 * (narrowCount G J : ℤ)) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (by positivity)
  have h4 : ((itemUnion G M0 φ J).card : ℤ) ≤ 4 * K * narrowCount G J := by
    linarith
  exact_mod_cast h4

/-- (2) Hall–Rado condition in `M / X` for the items outside a maximizer. -/
theorem hall_outside (J : Finset (Item G M0 φ))
    (hJ : ∀ I, deficiency G M0 φ I ≤ deficiency G M0 φ J) (I : Finset (Item G M0 φ))
    (hI : Disjoint I J) :
    I.card ≤ ((linRankFn G).contract (itemUnion G M0 φ J)).r (itemUnion G M0 φ I) := by
  classical
  have h1 := hJ (I ∪ J)
  have hU : itemUnion G M0 φ (I ∪ J) = itemUnion G M0 φ I ∪ itemUnion G M0 φ J := by
    unfold itemUnion
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨i, hi | hi, he⟩
      · exact Or.inl ⟨i, hi, he⟩
      · exact Or.inr ⟨i, hi, he⟩
    · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩)
      · exact ⟨i, Or.inl hi, he⟩
      · exact ⟨i, Or.inr hi, he⟩
  have hc := Finset.card_union_add_card_inter I J
  rw [Finset.disjoint_iff_inter_eq_empty.mp hI, Finset.card_empty] at hc
  have hm := (linRankFn G).mono (itemUnion G M0 φ J)
    (itemUnion G M0 φ I ∪ itemUnion G M0 φ J) Finset.subset_union_right
  unfold deficiency at h1
  rw [hU] at h1
  rw [RankFn.contract_r]
  omega

open Classical in
/-- (2) Joint representatives: an injective choice of one edge per item outside `J`,
in its support, independent in `M / X` (hence disjoint from `X`). Wide monomials get
two representatives (one per copy), discarded old clauses one. -/
theorem joint_representatives (J : Finset (Item G M0 φ))
    (hJ : ∀ I, deficiency G M0 φ I ≤ deficiency G M0 φ J) :
    ∃ rep : {i // i ∈ allItems G M0 φ \ J} → Edge G, Function.Injective rep ∧
      (∀ i, rep i ∈ itemSupp G M0 φ i.val) ∧
      ((linRankFn G).contract (itemUnion G M0 φ J)).Indep
        ((allItems G M0 φ \ J).attach.image rep) ∧
      Disjoint ((allItems G M0 φ \ J).attach.image rep) (itemUnion G M0 φ J) := by
  obtain ⟨f, hinj, hmem, hind⟩ := ((linRankFn G).contract (itemUnion G M0 φ J)).rado
    (fun i : {i // i ∈ allItems G M0 φ \ J} => itemSupp G M0 φ i.val) (by
      intro I'
      have h := hall_outside G J hJ (I'.map (Function.Embedding.subtype _)) (by
        rw [Finset.disjoint_left]
        intro i hi hiJ
        obtain ⟨i', _, rfl⟩ := Finset.mem_map.mp hi
        exact (Finset.mem_sdiff.mp i'.property).2 hiJ)
      have hb : (I'.map (Function.Embedding.subtype _)).biUnion (itemSupp G M0 φ) =
          I'.biUnion (fun i => itemSupp G M0 φ i.val) := by
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.subtype_apply]
        constructor
        · rintro ⟨_, ⟨i', hi', rfl⟩, he⟩
          exact ⟨i', hi', he⟩
        · rintro ⟨i', hi', he⟩
          exact ⟨i'.val, ⟨i', hi', rfl⟩, he⟩
      unfold itemUnion at h
      rw [hb, Finset.card_map] at h
      exact h)
  rw [Finset.univ_eq_attach] at hind
  exact ⟨f, hinj, hmem, hind, RankFn.contract_indep_disjoint _ _ _ hind⟩

end Items

/-! ## Step 3 (3)(6): contradictory monomials, values of monomials -/

/-- A monomial is consistent if it has no complementary pair of literals. -/
def Consistent (m : Monomial G) : Prop := ∀ l ∈ m, ∀ l' ∈ m, l.1 = l'.1 → l.2 = l'.2

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem not_monoHolds_of_not_consistent {m : Monomial G} (hm : ¬ Consistent G m)
    (x : Assignment G) : ¬ MonoHolds G m x := by
  intro hx
  apply hm
  intro l hl l' hl' he
  rw [← hx l hl, ← hx l' hl', he]

open Classical in
variable [Finite V] in
omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
/-- Discarding contradictory monomials keeps the cell-union property. -/
theorem isCellUnion_filter_consistent {M : Finset (Monomial G)} {S : Set (Assignment G)}
    (hS : IsCellUnion G M S) : IsCellUnion G (M.filter (Consistent G)) S := by
  classical
  let _ := Fintype.ofFinite V
  intro x y hxy hx
  apply hS x y _ hx
  intro m hm
  by_cases hc : Consistent G m
  · exact hxy m (Finset.mem_filter.mpr ⟨hm, hc⟩)
  · exact iff_of_false (not_monoHolds_of_not_consistent G hc x)
      (not_monoHolds_of_not_consistent G hc y)

omit [DecidableRel G.Adj] [Fintype V] in
/-- The value of a monomial depends only on its variables. -/
theorem monoHolds_congr {m : Monomial G} {x y : Assignment G}
    (h : ∀ e ∈ monoVars G m, x e = y e) : MonoHolds G m x ↔ MonoHolds G m y := by
  constructor
  · intro hx l hl
    rw [← h l.1 (Finset.mem_image_of_mem _ hl)]
    exact hx l hl
  · intro hx l hl
    rw [h l.1 (Finset.mem_image_of_mem _ hl)]
    exact hx l hl

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
/-- A literal `(e, a)` of `m` that `x` violates makes `m` false at `x` (the kill clause). -/
theorem not_monoHolds_of_lit {m : Monomial G} {e : Edge G} {a : ZMod 2} (hl : (e, a) ∈ m)
    {x : Assignment G} (hx : x e ≠ a) : ¬ MonoHolds G m x :=
  fun h => hx (h (e, a) hl)

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem mem_allItems {M0 : Finset (Monomial G)} {φ : Finset (PairClause G)}
    (i : Item G M0 φ) : i ∈ allItems G M0 φ := by
  rcases i with ⟨m, k⟩ | c
  · simp [allItems]
  · simp [allItems]

/-- The value of a literal of `m` on the edge `e` (meaningful when `e ∈ vars(m)`). -/
noncomputable def litVal (m : Monomial G) (e : Edge G) : ZMod 2 := by
  classical
  exact if h : ∃ a, (e, a) ∈ m then Classical.choose h else 0

omit [DecidableRel G.Adj] [Fintype V] in
theorem litVal_mem {m : Monomial G} {e : Edge G} (he : e ∈ monoVars G m) :
    (e, litVal G m e) ∈ m := by
  classical
  have h : ∃ a, (e, a) ∈ m := by
    obtain ⟨l, hl, hle⟩ := Finset.mem_image.mp he
    exact ⟨l.2, by rw [← hle]; exact hl⟩
  unfold litVal
  rw [dite_eq_left h]
  exact Classical.choose_spec h

open Classical in
omit [DecidableRel G.Adj] [Fintype V] in
/-- `a + (number of wide monomials) ≤ s`. -/
theorem narrow_add_wide_le {M0 : Finset (Monomial G)} {φ : Finset (PairClause G)}
    (J : Finset (Item G M0 φ)) :
    narrowCount G J + (M0.attach.filter (fun m => (Sum.inl (m, 0) : Item G M0 φ) ∉ J)).card
      ≤ M0.card := by
  have h1 : narrowCount G J ≤
      (M0.attach.filter (fun m => (Sum.inl (m, 0) : Item G M0 φ) ∈ J)).card := by
    let emb : {m // m ∈ M0} ↪ Item G M0 φ :=
      ⟨fun m => Sum.inl (m, 0), fun m m' h => by simpa using h⟩
    have hsub : J.filter (fun i => Sum.elim (fun p => decide (p.2 = 0)) (fun _ => false) i = true)
        ⊆ (M0.attach.filter (fun m => (Sum.inl (m, 0) : Item G M0 φ) ∈ J)).map emb := by
      intro i hi
      obtain ⟨hiJ, hp⟩ := Finset.mem_filter.mp hi
      rcases i with ⟨m, k⟩ | c
      · have hk : k = 0 := by simpa using hp
        subst hk
        exact Finset.mem_map.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hiJ⟩, rfl⟩
      · simp at hp
    have := Finset.card_le_card hsub
    rwa [Finset.card_map] at this
  have h2 := Finset.card_filter_add_card_filter_not (s := M0.attach)
    (fun m => (Sum.inl (m, 0) : Item G M0 φ) ∈ J)
  rw [Finset.card_attach] at h2
  omega

open Classical in
omit [DecidableRel G.Adj] [Fintype V] in
/-- The kept old clauses number at most `b`. -/
theorem card_kept_le {M0 : Finset (Monomial G)} {φ : Finset (PairClause G)}
    (J : Finset (Item G M0 φ)) :
    (φ.filter (fun c => ∃ hc : c ∈ φ, (Sum.inr ⟨c, hc⟩ : Item G M0 φ) ∈ J)).card ≤
      keptCount G J := by
  set KC := φ.filter (fun c => ∃ hc : c ∈ φ, (Sum.inr ⟨c, hc⟩ : Item G M0 φ) ∈ J)
  let f : {c // c ∈ KC} → Item G M0 φ := fun c =>
    Sum.inr ⟨c.val, (Finset.mem_filter.mp c.property).1⟩
  have hf : Function.Injective f := by
    intro c c' h
    simp only [f, Sum.inr.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext h
  have hsub : KC.attach.image f ⊆ J.filter (fun i => i.isRight = true) := by
    intro i hi
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨-, hc, hJ⟩ := Finset.mem_filter.mp c.property
    exact Finset.mem_filter.mpr ⟨hJ, rfl⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf, Finset.card_attach] at this
  exact this

/-- The arithmetic of the size bound in lemma B. -/
theorem lemmaB_size (h : ℝ) (hh : 0 < h) (K a b w s dD dY dX dP nφ : ℕ)
    (haw : a + w ≤ s) (hb : b ≤ 2 * a) (hX : dX ≤ 4 * K * a) (hP : dP ≤ 2 * w)
    (hY : dY ≤ dX + dP) (hD : h * (dD : ℝ) ≤ (dY : ℝ)) (hφ : nφ ≤ b + w)
    (hKw : 1 ≤ K ∨ w = 0) :
    (dD : ℝ) + nφ ≤ (4 * (K : ℝ) / h + 2) * s := by
  have h1 : dY ≤ 4 * K * s := by
    rcases hKw with hK | hw
    · have e1 : 2 * w ≤ 4 * K * w := Nat.mul_le_mul_right w (by omega)
      have e2 : 4 * K * (a + w) ≤ 4 * K * s := Nat.mul_le_mul_left _ haw
      have e3 : 4 * K * (a + w) = 4 * K * a + 4 * K * w := by ring
      omega
    · subst hw
      have e2 : 4 * K * a ≤ 4 * K * s := Nat.mul_le_mul_left _ (by omega)
      omega
  have h2 : (dD : ℝ) ≤ 4 * K * s / h := by
    rw [le_div_iff₀ hh]
    have : (dY : ℝ) ≤ 4 * K * s := by exact_mod_cast h1
    linarith
  have h3 : (nφ : ℝ) ≤ 2 * s := by exact_mod_cast (by omega : nφ ≤ 2 * s)
  have e : (4 * (K : ℝ) / h + 2) * s = 4 * K * s / h + 2 * s := by ring
  rw [e]
  linarith

omit [DecidableRel G.Adj] [Fintype V] in
theorem PairClause.e_mem_supp (c : PairClause G) : c.e ∈ c.supp := Finset.mem_insert_self _ _

omit [DecidableRel G.Adj] [Fintype V] in
theorem PairClause.f_mem_supp (c : PairClause G) : c.f ∈ c.supp :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

omit [DecidableRel G.Adj] [Fintype V] in
theorem PairClause.mem_supp {c : PairClause G} {e : Edge G} (he : e ∈ c.supp) :
    e = c.e ∨ e = c.f := by
  unfold PairClause.supp at he
  simpa using he

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
/-- A pair clause is satisfied if one of its two edges avoids the forbidden value. -/
theorem PairClause.sat_of_ne_a {c : PairClause G} {x : Assignment G} (h : x c.e ≠ c.a) :
    c.Sat x := fun h' => h h'.1

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem PairClause.sat_of_ne_b {c : PairClause G} {x : Assignment G} (h : x c.f ≠ c.b) :
    c.Sat x := fun h' => h h'.2

variable [Finite V] in
omit [DecidableRel G.Adj] [Fintype V] in
theorem PairClause.sat_congr {c : PairClause G} {x y : Assignment G}
    (h : ∀ e ∈ c.supp, x e = y e) (hx : c.Sat x) : c.Sat y := by
  classical
  let _ := Fintype.ofFinite V
  intro hy
  apply hx
  rw [h _ c.e_mem_supp, h _ c.f_mem_supp]
  exact hy

/-- Steps 3 (4)–(6) of lemma B in abstract form: parity repair to `D`, cycle repair on the
reserved representatives `T` of the discarded old clauses, and agreement of the monomial
values (narrow monomials live in `X`, wide ones are killed by a new clause). -/
theorem lemmaB_containment (χ : V → ZMod 2) (D : Finset V) (φ : Finset (PairClause G))
    (M0 : Finset (Monomial G)) (S : Set (Assignment G)) (hS : IsCellUnion G M0 S)
    (hsub : house G χ D φ ⊆ S)
    (X : Finset (Edge G)) (kept newCl : Finset (PairClause G))
    (hkeptX : ∀ c ∈ kept, c.supp ⊆ X)
    (hkill : ∀ m ∈ M0, monoVars G m ⊆ X ∨ ∃ c ∈ newCl, (c.e, c.a) ∈ m ∧ (c.f, c.b) ∈ m)
    (T : Finset (Edge G)) (tsel : PairClause G → Edge G)
    (htsel : ∀ c ∈ φ, c ∉ kept → tsel c ∈ T ∧ tsel c ∈ c.supp)
    (htinj : ∀ c ∈ φ, ∀ c' ∈ φ, c ∉ kept → c' ∉ kept → tsel c = tsel c' → c = c')
    (hT : ((linRankFn G).contract (X ∪ suppUnion G newCl)).Indep T) :
    house G χ (enclosed G D (X ∪ suppUnion G newCl)) (kept ∪ newCl) ⊆ S := by
  classical
  intro α hα
  obtain ⟨β, hβ, hβY⟩ := parity_repair G χ D (X ∪ suppUnion G newCl) α hα.1
  let disc := φ.filter (fun c => c ∉ kept)
  let τ : Edge G → ZMod 2 := fun e =>
    ∑ c ∈ disc.filter (fun c => tsel c = e), (if e = c.e then c.a + 1 else c.b + 1)
  have hτ : ∀ c ∈ φ, c ∉ kept →
      τ (tsel c) = if tsel c = c.e then c.a + 1 else c.b + 1 := by
    intro c hc hck
    have hfil : disc.filter (fun c' => tsel c' = tsel c) = {c} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hc, hck⟩, rfl⟩, ?_⟩
      intro c' hc'
      obtain ⟨hc'd, hce⟩ := Finset.mem_filter.mp hc'
      obtain ⟨hc'φ, hc'k⟩ := Finset.mem_filter.mp hc'd
      exact htinj c' hc'φ c hc hc'k hck hce
    change ∑ c' ∈ disc.filter (fun c' => tsel c' = tsel c),
      (if tsel c = c'.e then c'.a + 1 else c'.b + 1) = _
    rw [hfil, Finset.sum_singleton]
  have hdisjTY : Disjoint (X ∪ suppUnion G newCl) T :=
    (RankFn.contract_indep_disjoint _ _ _ hT).symm
  obtain ⟨z, hz, hzY, hzT⟩ := exists_cycle_vanishing_on G (X ∪ suppUnion G newCl) T hdisjTY
    hT (fun e => τ e - β e)
  have hγY : ∀ e ∈ X ∪ suppUnion G newCl, (β + z) e = α e := by
    intro e he
    rw [Pi.add_apply, hzY e he, add_zero, hβY e he]
  have hne : ∀ a : ZMod 2, a + 1 ≠ a := by decide
  have hγ : β + z ∈ house G χ D φ := by
    refine ⟨parityOn_add_cycle G χ D β z hβ hz, ?_⟩
    change ∀ c ∈ φ, c.Sat (β + z)
    intro c hc
    by_cases hk : c ∈ kept
    · refine PairClause.sat_congr G (fun e he => (hγY e ?_).symm)
        (hα.2 c (Finset.mem_union_left _ hk))
      exact Finset.mem_union_left _ (hkeptX c hk he)
    · obtain ⟨htT, hts⟩ := htsel c hc hk
      have hval : (β + z) (tsel c) = τ (tsel c) := by
        simp only [Pi.add_apply, hzT _ htT]
        ring
      rw [hτ c hc hk] at hval
      by_cases hte : tsel c = c.e
      · rw [ite_eq_left hte, hte] at hval
        apply PairClause.sat_of_ne_a G
        rw [hval]
        exact hne _
      · rw [ite_eq_right hte] at hval
        have htf : tsel c = c.f := (PairClause.mem_supp G hts).resolve_left hte
        rw [htf] at hval
        apply PairClause.sat_of_ne_b G
        rw [hval]
        exact hne _
  have hγS := hsub hγ
  refine hS (β + z) α ?_ hγS
  intro m hm
  rcases hkill m hm with hX | ⟨c, hc, h1, h2⟩
  · exact monoHolds_congr G fun e he => hγY e (Finset.mem_union_left _ (hX he))
  · have hcY : ∀ e ∈ c.supp, (β + z) e = α e := fun e he =>
      hγY e (Finset.mem_union_right _ (Finset.subset_biUnion_of_mem _ hc he))
    have hαc : c.Sat α := hα.2 c (Finset.mem_union_right _ hc)
    have hkillα : ∀ x : Assignment G, c.Sat x → ¬ MonoHolds G m x := by
      intro x hx
      by_cases hea : x c.e = c.a
      · exact not_monoHolds_of_lit G h2 (fun hfb => hx ⟨hea, hfb⟩)
      · exact not_monoHolds_of_lit G h1 hea
    exact iff_of_false (hkillα _ (PairClause.sat_congr G (fun e he => (hcY e he).symm) hαc))
      (hkillα _ hαc)

/-! ## Lemma B -/

/-- Compress a house inside a dictionary cell union, keeping separate bounds for the
edges supplied by narrow monomials and the new clauses from wide monomials. -/
theorem exists_compressed_house (χ : V → ZMod 2) (D : Finset V)
    (φ : Finset (PairClause G)) (hφ : WellFormed G φ)
    (M0 : Finset (Monomial G)) (S : Set (Assignment G)) (hS : IsCellUnion G M0 S)
    (hsub : house G χ D φ ⊆ S) :
    ∃ (X P : Finset (Edge G)) (φ' : Finset (PairClause G)) (narrow wide : ℕ),
      WellFormed G φ' ∧ house G χ (enclosed G D (X ∪ P)) φ' ⊆ S ∧
      narrow + wide ≤ M0.card ∧ linRank G X ≤ 4 * narrow ∧
      P.card ≤ 2 * wide ∧ φ'.card ≤ 2 * narrow + wide ∧
      (wide = 0 ∨ Nonempty (Edge G)) := by
  classical
  obtain ⟨J, hJ⟩ := exists_max_deficiency G M0 φ
  obtain ⟨rep, hinj, hmemrep, hind, hdisjX⟩ := joint_representatives G J hJ
  have hout : ∀ (m : {m // m ∈ M0}) (k : Fin 2), (Sum.inl (m, 0) : Item G M0 φ) ∉ J →
      (Sum.inl (m, k) : Item G M0 φ) ∈ allItems G M0 φ \ J := by
    intro m k hm
    refine Finset.mem_sdiff.mpr ⟨mem_allItems G _, ?_⟩
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · exact hm
    · exact fun h1 => hm ((max_copies G J hJ m).mpr h1)
  have houtc : ∀ c : {c // c ∈ φ}, (Sum.inr c : Item G M0 φ) ∉ J →
      (Sum.inr c : Item G M0 φ) ∈ allItems G M0 φ \ J :=
    fun c hc => Finset.mem_sdiff.mpr ⟨mem_allItems G _, hc⟩
  set Wd := M0.attach.filter (fun m => (Sum.inl (m, 0) : Item G M0 φ) ∉ J) with hWd
  let pr : {w // w ∈ Wd} → Fin 2 → Edge G := fun w k =>
    rep ⟨Sum.inl (w.val, k), hout w.val k (Finset.mem_filter.mp w.property).2⟩
  have hpr_ne : ∀ w, pr w 0 ≠ pr w 1 := by
    intro w heq
    have := hinj heq
    simp only [Subtype.mk.injEq, Sum.inl.injEq, Prod.mk.injEq] at this
    exact absurd this.2 (by decide)
  let newOf : {w // w ∈ Wd} → PairClause G := fun w =>
    ⟨pr w 0, pr w 1, litVal G w.val.val (pr w 0), litVal G w.val.val (pr w 1), hpr_ne w⟩
  set newCl := Wd.attach.image newOf with hnewCl
  set keptCl := φ.filter (fun c => ∃ hc : c ∈ φ, (Sum.inr ⟨c, hc⟩ : Item G M0 φ) ∈ J)
    with hkeptCl
  set X := itemUnion G M0 φ J with hX
  let tsel : PairClause G → Edge G := fun c =>
    if hc : c ∈ φ then
      (if hJc : (Sum.inr ⟨c, hc⟩ : Item G M0 φ) ∈ J then c.e
        else rep ⟨_, houtc ⟨c, hc⟩ hJc⟩)
    else c.e
  set T := (φ.filter (fun c => c ∉ keptCl)).image tsel with hT
  set P := suppUnion G newCl with hP
  set R := (allItems G M0 φ \ J).attach.image rep with hR
  have hrepR : ∀ o, rep o ∈ R := fun o => Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
  have hPsub : ∀ e ∈ P, ∃ w : {w // w ∈ Wd}, ∃ k : Fin 2, e = pr w k := by
    intro e he
    obtain ⟨c, hc, hec⟩ := Finset.mem_biUnion.mp he
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hc
    rcases PairClause.mem_supp G hec with h1 | h1
    · exact ⟨w, 0, h1⟩
    · exact ⟨w, 1, h1⟩
  have hkeptφ : ∀ c ∈ keptCl, c ∈ φ := fun c hc => (Finset.mem_filter.mp hc).1
  have hkeptX : ∀ c ∈ keptCl, c.supp ⊆ X := by
    intro c hc
    obtain ⟨hcφ, hJc⟩ := (Finset.mem_filter.mp hc).2
    exact Finset.subset_biUnion_of_mem (itemSupp G M0 φ) hJc
  have hPX : Disjoint P X := by
    rw [Finset.disjoint_left]
    intro e he heX
    obtain ⟨w, k, rfl⟩ := hPsub e he
    exact Finset.disjoint_left.mp hdisjX (hrepR _) heX
  have hnotJ : ∀ c (hc : c ∈ φ), c ∉ keptCl → (Sum.inr ⟨c, hc⟩ : Item G M0 φ) ∉ J :=
    fun c hc hck hJ' => hck (Finset.mem_filter.mpr ⟨hc, hc, hJ'⟩)
  have htselφ : ∀ c (hc : c ∈ φ) (hck : c ∉ keptCl),
      tsel c = rep ⟨Sum.inr ⟨c, hc⟩, houtc ⟨c, hc⟩ (hnotJ c hc hck)⟩ := by
    intro c hc hck
    simp only [tsel, dite_eq_left hc, dite_eq_right (hnotJ c hc hck)]
  have hkill : ∀ m ∈ M0, monoVars G m ⊆ X ∨
      ∃ c ∈ newCl, (c.e, c.a) ∈ m ∧ (c.f, c.b) ∈ m := by
    intro m hm
    by_cases hmJ : (Sum.inl (⟨m, hm⟩, 0) : Item G M0 φ) ∈ J
    · left
      exact Finset.subset_biUnion_of_mem (itemSupp G M0 φ) hmJ
    · right
      have hw : (⟨m, hm⟩ : {m // m ∈ M0}) ∈ Wd :=
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hmJ⟩
      refine ⟨newOf ⟨_, hw⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), ?_, ?_⟩
      · exact litVal_mem G (hmemrep _)
      · exact litVal_mem G (hmemrep _)
  have htsel : ∀ c ∈ φ, c ∉ keptCl → tsel c ∈ T ∧ tsel c ∈ c.supp := by
    intro c hc hck
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hc, hck⟩), ?_⟩
    rw [htselφ c hc hck]
    exact hmemrep ⟨Sum.inr ⟨c, hc⟩, houtc ⟨c, hc⟩ (hnotJ c hc hck)⟩
  have htinj : ∀ c ∈ φ, ∀ c' ∈ φ, c ∉ keptCl → c' ∉ keptCl → tsel c = tsel c' → c = c' := by
    intro c hc c' hc' hck hck' heq
    rw [htselφ c hc hck, htselφ c' hc' hck'] at heq
    have := hinj heq
    simp only [Subtype.mk.injEq, Sum.inr.injEq] at this
    exact this
  have hPT : Disjoint P T := by
    rw [Finset.disjoint_left]
    intro e heP heT
    obtain ⟨w, k, rfl⟩ := hPsub e heP
    obtain ⟨c, hcf, hce⟩ := Finset.mem_image.mp heT
    obtain ⟨hc, hck⟩ := Finset.mem_filter.mp hcf
    rw [htselφ c hc hck] at hce
    have := hinj hce
    simp only [Subtype.mk.injEq, reduceCtorEq] at this
  have hPTR : P ∪ T ⊆ R := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨w, k, rfl⟩ := hPsub e he
      exact hrepR _
    · obtain ⟨c, hcf, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hc, hck⟩ := Finset.mem_filter.mp hcf
      rw [htselφ c hc hck]
      exact hrepR _
  have hTind : ((linRankFn G).contract (X ∪ P)).Indep T :=
    RankFn.contract_indep_union_right _ (RankFn.indep_subset _ hind hPTR) hPT
  have hwf : WellFormed G (keptCl ∪ newCl) := by
    refine ⟨?_, ?_⟩
    · intro c hc c' hc' hne
      rcases Finset.mem_union.mp hc with hck | hcn <;>
        rcases Finset.mem_union.mp hc' with hck' | hcn'
      · exact hφ.1 c (hkeptφ c hck) c' (hkeptφ c' hck') hne
      · have h2 : c'.supp ⊆ P := Finset.subset_biUnion_of_mem _ hcn'
        exact Finset.disjoint_of_subset_left (hkeptX c hck)
          (Finset.disjoint_of_subset_right h2 hPX.symm)
      · have h1 : c.supp ⊆ P := Finset.subset_biUnion_of_mem _ hcn
        exact Finset.disjoint_of_subset_left h1
          (Finset.disjoint_of_subset_right (hkeptX c' hck') hPX)
      · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hcn
        obtain ⟨w', -, rfl⟩ := Finset.mem_image.mp hcn'
        have hww : w ≠ w' := fun h1 => hne (by rw [h1])
        rw [Finset.disjoint_left]
        intro e he he'
        rcases PairClause.mem_supp G he with h1 | h1 <;>
          rcases PairClause.mem_supp G he' with h2 | h2 <;>
        · have := hinj (h1.symm.trans h2)
          simp only [Subtype.mk.injEq, Sum.inl.injEq, Prod.mk.injEq] at this
          exact hww (Subtype.ext this.1)
    · have hsU : suppUnion G (keptCl ∪ newCl) = suppUnion G keptCl ∪ P := by
        ext e
        simp only [suppUnion, hP, Finset.mem_biUnion, Finset.mem_union]
        constructor
        · rintro ⟨c, hc | hc, he⟩
          · exact Or.inl ⟨c, hc, he⟩
          · exact Or.inr ⟨c, hc, he⟩
        · rintro (⟨c, hc, he⟩ | ⟨c, hc, he⟩)
          · exact ⟨c, Or.inl hc, he⟩
          · exact ⟨c, Or.inr hc, he⟩
      rw [hsU]
      have hKind : (linRankFn G).Indep (suppUnion G keptCl) :=
        RankFn.indep_subset _ hφ.2
          (Finset.biUnion_subset_biUnion_of_subset_left _ fun c hc => hkeptφ c hc)
      have hKX : suppUnion G keptCl ⊆ X := Finset.biUnion_subset.mpr hkeptX
      have hPind : ((linRankFn G).contract X).Indep P :=
        RankFn.indep_subset _ hind fun e he => hPTR (Finset.mem_union_left _ he)
      exact RankFn.indep_union_of_contract _ hKind hKX hPind
  have hcont := lemmaB_containment G χ D φ M0 S hS hsub X keptCl newCl hkeptX hkill T tsel
    htsel htinj hTind
  have hnarrow := narrow_add_wide_le G J
  obtain ⟨hkept, hrank⟩ := kept_le_and_rank_le G hφ J hJ
  have hnew : newCl.card ≤ Wd.card := Finset.card_image_le.trans Finset.card_attach.le
  have hsupport : P.card ≤ newCl.card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ 2 fun c _ => by
      unfold PairClause.supp
      exact Finset.card_le_two
  have hclauses := (Finset.card_union_le keptCl newCl).trans
    (Nat.add_le_add (card_kept_le G J) hnew)
  refine ⟨X, P, keptCl ∪ newCl, narrowCount G J, Wd.card, hwf, hcont,
    hnarrow, hrank, by omega, by omega, ?_⟩
  by_cases hempty : Wd.card = 0
  · exact Or.inl hempty
  · obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
    exact Or.inr ⟨pr ⟨w, hw⟩ 0⟩

/-- Lemma B (simultaneous compression). If a well-formed house over `D` with
`|D| ≤ N/2` lies in a union of cells of a dictionary of `s` monomials, then a
well-formed house over some `D' ⊆ D` lies in the same set with
`|D'| + |φ'| ≤ (4K/h + 2) s`. -/
theorem lemmaB (hconn : G.Connected) (χ : V → ZMod 2) (h : ℝ) (hh : 0 < h)
    (hexp : IsEdgeExpander G h) (K : ℕ)
    (hK : ∀ B : Set (Edge G), (B.ncard : ℤ) ≤ (K : ℤ) * cycleRank G B)
    (D : Finset V) (hD : 2 * D.card ≤ Fintype.card V)
    (φ : Finset (PairClause G)) (hφ : WellFormed G φ)
    (M0 : Finset (Monomial G)) (S : Set (Assignment G)) (hS : IsCellUnion G M0 S)
    (hsub : house G χ D φ ⊆ S) :
    ∃ (D' : Finset V) (φ' : Finset (PairClause G)), D' ⊆ D ∧ WellFormed G φ' ∧
      house G χ D' φ' ⊆ S ∧
      ((D'.card : ℝ) + φ'.card) ≤ (4 * (K : ℝ) / h + 2) * M0.card := by
  obtain ⟨X, P, φ', narrow, wide, hwf, hcont, hsum, hrank, hP, hclauses, hwide⟩ :=
    exists_compressed_house G χ D φ hφ M0 S hS hsub
  have hX : X.card ≤ 4 * K * narrow := by
    have hbound := hK (X : Set (Edge G))
    rw [Set.ncard_coe_finset, ← linRank_eq_cycleRank G hconn] at hbound
    have hboundNat : X.card ≤ K * linRank G X := by exact_mod_cast hbound
    calc
      X.card ≤ K * linRank G X := hboundNat
      _ ≤ K * (4 * narrow) := Nat.mul_le_mul_left K hrank
      _ = 4 * K * narrow := by ring
  have hKw : 1 ≤ K ∨ wide = 0 := by
    rcases hwide with hzero | hnonempty
    · exact Or.inr hzero
    · obtain ⟨edge⟩ := hnonempty
      left
      have hsingle := hK {edge}
      rw [Set.ncard_singleton] at hsingle
      by_contra! hKzero
      have : K = 0 := by omega
      simp [this] at hsingle
  refine ⟨enclosed G D (X ∪ P), φ', enclosed_subset G D _, hwf, hcont, ?_⟩
  exact lemmaB_size h hh K narrow (2 * narrow) wide M0.card
    (enclosed G D (X ∪ P)).card (X ∪ P).card X.card P.card φ'.card
    hsum le_rfl hX hP (Finset.card_union_le _ _)
    (card_enclosed_le G h hexp D hD (X ∪ P)) hclauses hKw

/-! ## Step 4: dynamics -/

/-- The invariant along a semantic refutation, while `A s + 1 ≤ N/2`. -/
theorem invariant (hconn : G.Connected) (χ : V → ZMod 2) (h : ℝ) (hh : 0 < h)
    (hexp : IsEdgeExpander G h) (K s : ℕ)
    (hK : ∀ B : Set (Edge G), (B.ncard : ℤ) ≤ (K : ℤ) * cycleRank G B)
    (R : SemanticRefutation G χ s)
    (hsmall : (4 * (K : ℝ) / h + 2) * s + 1 ≤ (Fintype.card V : ℝ) / 2) :
    ∀ t ≤ R.len, ∃ (D : Finset V) (φ : Finset (PairClause G)), WellFormed G φ ∧
      house G χ D φ ⊆ R.S t ∧ ((D.card : ℝ) + φ.card) ≤ (4 * (K : ℝ) / h + 2) * s := by
  have hA : 0 ≤ 4 * (K : ℝ) / h + 2 := by
    have := div_nonneg (by positivity : (0 : ℝ) ≤ 4 * K) hh.le
    linarith
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨∅, ∅, ⟨fun c hc => absurd hc (Finset.notMem_empty c), ?_⟩, ?_, ?_⟩
    · unfold RankFn.Indep suppUnion
      rw [Finset.biUnion_empty, (linRankFn G).empty, Finset.card_empty]
    · rw [R.start]
      exact Set.subset_univ _
    · simp only [Finset.card_empty, Nat.cast_zero, add_zero]
      exact mul_nonneg hA (Nat.cast_nonneg s)
  | succ t ih =>
    intro ht
    obtain ⟨D, φ, hφ, hsub, hsz⟩ := ih (by omega)
    rcases R.step t (by omega) with hstep | ⟨u, hu⟩
    · exact ⟨D, φ, hφ, hsub.trans hstep, hsz⟩
    · have hD1 : 2 * (insert u D).card ≤ Fintype.card V := by
        have h1 := Finset.card_insert_le u D
        have h1' : ((insert u D).card : ℝ) ≤ D.card + 1 := by exact_mod_cast h1
        have h0 : (0 : ℝ) ≤ φ.card := Nat.cast_nonneg _
        have h3 : (2 * (insert u D).card : ℝ) ≤ Fintype.card V := by linarith
        exact_mod_cast h3
      have hsub1 : house G χ (insert u D) φ ⊆ R.S (t + 1) := by
        intro x hx
        apply hu
        exact ⟨hsub ⟨fun v hv => hx.1 v (Finset.mem_insert_of_mem hv), hx.2⟩,
          hx.1 u (Finset.mem_insert_self _ _)⟩
      obtain ⟨D', φ', -, hφ', hsub', hsz'⟩ := lemmaB G hconn χ h hh hexp K hK (insert u D) hD1
        φ hφ (R.dict (t + 1)) (R.S (t + 1)) (R.cellUnion (t + 1) ht) hsub1
      refine ⟨D', φ', hφ', hsub', hsz'.trans ?_⟩
      have hc : ((R.dict (t + 1)).card : ℝ) ≤ s := by exact_mod_cast R.dict_card (t + 1) ht
      exact mul_le_mul_of_nonneg_left hc hA

/-- Layer 1 from lemma B and the dynamics (odd charge is not used here: it only makes a
refutation possible). -/
theorem semantic_main_proof : SemanticMainStatement G := by
  intro χ h K s hconn _hodd hh hexp hK R
  by_contra hcon
  push Not at hcon
  obtain ⟨D, φ, hφ, hsub, hsz⟩ := invariant G hconn χ h hh hexp K s hK R hcon R.len le_rfl
  have hDne : D ≠ Finset.univ := by
    intro hDu
    have h0 : (0 : ℝ) ≤ φ.card := Nat.cast_nonneg _
    have h1 : (D.card : ℝ) ≤ (4 * K / h + 2) * s := by linarith
    rw [hDu, Finset.card_univ] at h1
    have h2 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    linarith
  obtain ⟨x, hx⟩ := house_nonempty G hconn χ D hDne φ hφ
  have := hsub hx
  rw [R.finish] at this
  exact this

end TseitinPCRSpace
