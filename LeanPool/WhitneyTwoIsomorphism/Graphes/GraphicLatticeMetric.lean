/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import LeanPool.WhitneyTwoIsomorphism.Graphes.EuclideanIncidenceLattices
public import LeanPool.WhitneyTwoIsomorphism.Graphes.SignedCircuitsCocircuits
public import LeanPool.WhitneyTwoIsomorphism.Fondations.IntegralLatticeMetric

/-! # Graphic Lattice Metric -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

open Theorie Theorie.Reseaux
open scoped BigOperators Matrix

section CircuitBondNorms

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] in theorem quadraticNorm_signedCircuit (G : Network V E)
    (x : E → ℤ) (hx : IsSignedCircuit G x) :
    ∃ C : Finset E, IsCircuit G C ∧ quadraticNorm x = C.card := by
  obtain ⟨C, hC, hs⟩ := hx.2.2
  have heq : integralSupport x = C := by
    ext e
    rw [mem_integralSupport, hs]
  exact ⟨C, hC, by rw [quadraticNorm_unitCoefficients x hx.2.1, heq]⟩

omit [Fintype V] [DecidableEq E] in theorem quadraticNorm_signedCut
    (G : Network V E) (S : Set V) :
    quadraticNorm (signedCut G S) = (G.cutEdges S).card := by
  classical
  have heq : integralSupport (signedCut G S) = G.cutEdges S := by
    ext e
    rw [mem_integralSupport, signedCut_ne_zero_iff]
  rw [quadraticNorm_unitCoefficients _ (signedCut_values G S), heq]

omit [Fintype V] in
theorem E2_evenCycle_iff_evenCircuits [Finite V] (G : Network V E) :
    IsEvenLattice G.intCycleLattice ↔
      ∀ C : Finset E, IsCircuit G C → Even (C.card : ℤ) := by
  let := Fintype.ofFinite V
  constructor
  · intro h C hC
    obtain ⟨e, he⟩ := D1_circuit_nonempty G hC
    obtain ⟨u, hu, _, hs⟩ := D3_exists_signed_circuit G hC he
    have heq : integralSupport u = C := by
      ext f
      rw [mem_integralSupport, hs]
    have hn := h u hu.1
    rwa [quadraticNorm_unitCoefficients u hu.2.1, heq] at hn
  · intro h x hx
    obtain ⟨ys, hs, hy⟩ := D5_conformal_circuit_decomposition G x hx
    rw [← hs]
    apply quadraticNorm_even_list_sum
    intro y hym
    obtain ⟨C, hC, hn⟩ := quadraticNorm_signedCircuit G y (hy y hym).2.1
    rw [hn]
    exact h C hC

end CircuitBondNorms

section CycleMinimum

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- The least cardinality of the support of a signed circuit. -/
def IsGirth (G : Network V E) (g : ℕ) : Prop :=
  (∃ C : Finset E, IsCircuit G C ∧ C.card = g) ∧
    ∀ C : Finset E, IsCircuit G C → g ≤ C.card

omit [Fintype V] [Fintype E] in theorem girth_exists (G : Network V E)
    (hG : ∃ C : Finset E, IsCircuit G C) :
    ∃ g : ℕ, IsGirth G g := by
  classical
  have hex : ∃ n : ℕ, ∃ C : Finset E, IsCircuit G C ∧ C.card = n := by
    obtain ⟨C, hC⟩ := hG
    exact ⟨C.card, C, hC, rfl⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro C hC
  exact Nat.find_min' hex ⟨C, hC, rfl⟩

omit [Fintype V] in
theorem E5_quadraticMinimum_eq_girth [Finite V] (G : Network V E)
    (g : ℕ) (hg : IsGirth G g) :
    IsQuadraticMinimum G.intCycleLattice (g : ℤ) := by
  let := Fintype.ofFinite V
  obtain ⟨C, hC, hcard⟩ := hg.1
  obtain ⟨e, he⟩ := D1_circuit_nonempty G hC
  obtain ⟨u, hu, _, hs⟩ := D3_exists_signed_circuit G hC he
  have heq : integralSupport u = C := by
    ext f
    rw [mem_integralSupport, hs]
  refine ⟨⟨u, hu.1, signedCircuit_ne_zero G hu, ?_⟩, ?_⟩
  · rw [quadraticNorm_unitCoefficients u hu.2.1, heq, hcard]
  · intro x hx hn
    obtain ⟨y, hy, hc⟩ := intCycle_exists_conformal_circuit G x hx hn
    obtain ⟨B, hB, hb⟩ := quadraticNorm_signedCircuit G y hy
    have hle : (g : ℤ) ≤ (B.card : ℤ) := by
      exact_mod_cast hg.2 B hB
    rw [← hb] at hle
    exact hle.trans (quadraticNorm_conformal_unit_le x y hy.2.1 hc)

omit [Fintype V] in
theorem E5_exists_girth_quadraticMinimum [Finite V] (G : Network V E)
    (hG : ∃ C : Finset E, IsCircuit G C) :
    ∃ g : ℕ, IsGirth G g ∧ IsQuadraticMinimum G.intCycleLattice (g : ℤ) := by
  let := Fintype.ofFinite V
  obtain ⟨g, hg⟩ := girth_exists G hG
  exact ⟨g, hg, E5_quadraticMinimum_eq_girth G g hg⟩

end CycleMinimum

section CutMinimum

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- The least cardinality of a nonempty undirected cut. -/
def IsMinimumNonemptyCutCard (G : Network V E) (k : ℕ) : Prop :=
  (∃ S : Set V, (G.cutEdges S).Nonempty ∧ (G.cutEdges S).card = k) ∧
    ∀ S : Set V, (G.cutEdges S).Nonempty → k ≤ (G.cutEdges S).card

omit [Fintype V] [DecidableEq E] in theorem minimumNonemptyCutCard_exists (G : Network V E)
    (hG : ∃ S : Set V, (G.cutEdges S).Nonempty) :
    ∃ k : ℕ, IsMinimumNonemptyCutCard G k := by
  classical
  have hex : ∃ n : ℕ, ∃ S : Set V,
      (G.cutEdges S).Nonempty ∧ (G.cutEdges S).card = n := by
    obtain ⟨S, hS⟩ := hG
    exact ⟨(G.cutEdges S).card, S, hS, rfl⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro S hS
  exact Nat.find_min' hex ⟨S, hS, rfl⟩

omit [Fintype V] [DecidableEq E] in theorem minimum_cut_is_bond (G : Network V E)
    (k : ℕ) (hk : IsMinimumNonemptyCutCard G k) (S : Set V)
    (hs : (G.cutEdges S).Nonempty) (hc : (G.cutEdges S).card = k) :
    IsBond G (G.cutEdges S) := by
  refine ⟨hs, ⟨S, rfl⟩, ?_⟩
  intro T ht hsub
  apply Finset.eq_of_subset_of_card_le hsub
  rw [hc]
  exact hk.2 T ht

omit [DecidableEq E] in
theorem E6_quadraticMinimum_eq_minimumNonemptyCutCard (G : Network V E)
    (k : ℕ) (hk : IsMinimumNonemptyCutCard G k) :
    IsQuadraticMinimum G.intCutLattice (k : ℤ) := by
  classical
  obtain ⟨S, hs, hc⟩ := hk.1
  have hn : signedCut G S ≠ 0 := by
    obtain ⟨e, he⟩ := hs
    intro hz
    exact (signedCut_ne_zero_iff G S e).mpr he (congrFun hz e)
  refine ⟨⟨signedCut G S, signedCut_mem_intCutLattice G S, hn, ?_⟩, ?_⟩
  · rw [quadraticNorm_signedCut, hc]
  · intro x hx hxn
    obtain ⟨T, hT, hconf⟩ := intCut_exists_conformal_bond G x hx hxn
    have hle : (k : ℤ) ≤ ((G.cutEdges T).card : ℤ) := by
      exact_mod_cast hk.2 T hT.1
    rw [← quadraticNorm_signedCut G T] at hle
    exact hle.trans (quadraticNorm_conformal_unit_le x (signedCut G T)
      (signedCut_values G T) hconf)

omit [DecidableEq E] in
theorem E6_exists_minimumNonemptyCutCard_quadraticMinimum (G : Network V E)
    (hG : ∃ S : Set V, (G.cutEdges S).Nonempty) :
    ∃ k : ℕ, IsMinimumNonemptyCutCard G k ∧ IsQuadraticMinimum G.intCutLattice (k : ℤ) := by
  classical
  obtain ⟨k, hk⟩ := minimumNonemptyCutCard_exists G hG
  exact ⟨k, hk, E6_quadraticMinimum_eq_minimumNonemptyCutCard G k hk⟩

/-- Minimum cut cardinality over nontrivial vertex bipartitions. -/
def IsEdgeConnectivity (G : Network V E) (k : ℕ) : Prop :=
  (∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ (G.cutEdges S).card = k) ∧
    ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ (G.cutEdges S).card

omit [Fintype V] [DecidableEq E] in
theorem edgeConnectivity_exists (G : Network V E)
    (hV : ∃ u v : V, u ≠ v) : ∃ k : ℕ, IsEdgeConnectivity G k := by
  classical
  obtain ⟨u, v, huv⟩ := hV
  have hex : ∃ n : ℕ, ∃ S : Set V,
      S.Nonempty ∧ Sᶜ.Nonempty ∧ (G.cutEdges S).card = n := by
    refine ⟨(G.cutEdges {u}).card, {u}, ⟨u, by simp⟩, ⟨v, ?_⟩, rfl⟩
    simpa using huv.symm
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro S hs ht
  exact Nat.find_min' hex ⟨S, hs, ht, rfl⟩

omit [Fintype V] [DecidableEq E] in
theorem edgeConnectivity_zero_of_not_connected (G : Network V E)
    (hc : ¬ ∀ u v : V, G.Reaches u v) : IsEdgeConnectivity G 0 := by
  classical
  push Not at hc
  obtain ⟨u, v, huv⟩ := hc
  let S : Set V := {w | G.Reaches u w}
  have hz : G.cutEdges S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    apply (G.mem_cutEdges S e).mp he
    change G.Reaches u (G.tail e) ↔ G.Reaches u (G.head e)
    have hr : G.Reaches (G.tail e) (G.head e) :=
      Relation.ReflTransGen.single (Or.inl ⟨e, rfl, rfl⟩)
    exact ⟨fun h => h.trans hr, fun h => h.trans (G.reaches_reverse_path hr)⟩
  exact ⟨⟨S, ⟨u, Relation.ReflTransGen.refl⟩, ⟨v, huv⟩, by simp [hz]⟩,
    fun _ _ _ => Nat.zero_le _⟩

omit [Fintype V] [DecidableEq E] in
theorem edgeConnectivity_iff_minimumNonemptyCutCard (G : Network V E)
    (hc : ∀ u v : V, G.Reaches u v) (k : ℕ) :
    IsEdgeConnectivity G k ↔ IsMinimumNonemptyCutCard G k := by
  classical
  have hn (S : Set V) (hs : S.Nonempty) (ht : Sᶜ.Nonempty) :
      (G.cutEdges S).Nonempty := by
    obtain ⟨u, hu⟩ := hs
    obtain ⟨v, hv⟩ := ht
    exact G.cutEdges_nonempty_of_reaches hu hv (hc u v)
  have hp (S : Set V) (hs : (G.cutEdges S).Nonempty) :
      S.Nonempty ∧ Sᶜ.Nonempty := by
    obtain ⟨e, he⟩ := hs
    have h := (G.mem_cutEdges S e).mp he
    by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S
    · exact False.elim (h (iff_of_true ht hh))
    · exact ⟨⟨_, ht⟩, ⟨_, hh⟩⟩
    · exact ⟨⟨_, hh⟩, ⟨_, ht⟩⟩
    · exact False.elim (h (iff_of_false ht hh))
  constructor
  · rintro ⟨⟨S, hs, ht, hk⟩, hm⟩
    exact ⟨⟨S, hn S hs ht, hk⟩, fun T hT => hm T (hp T hT).1 (hp T hT).2⟩
  · rintro ⟨⟨S, hs, hk⟩, hm⟩
    exact ⟨⟨S, (hp S hs).1, (hp S hs).2, hk⟩, fun T hT hTc => hm T (hn T hT hTc)⟩

end CutMinimum

section RestrictedDegree

variable {V E : Type*}

/-- Degree on an indexed edge subset, counting each loop twice. -/
noncomputable def restrictedDegree (G : Network V E) (S : Finset E) (v : V) : ℕ := by
  classical
  exact ∑ e ∈ S, ((if G.tail e = v then 1 else 0) + (if G.head e = v then 1 else 0))

end RestrictedDegree

section IndexedDegrees

variable {V E : Type*} [Fintype E]

/-- The degree of a vertex in the indexed network, counting edges with their multiplicities. -/
noncomputable def indexedDegree (G : Network V E) (v : V) : ℤ :=
  (restrictedDegree G Finset.univ v : ℤ)

theorem restrictedDegree_full_eq_indexedDegree (G : Network V E) (v : V) :
    (restrictedDegree G Finset.univ v : ℤ) = indexedDegree G v := rfl

/-- All indexed vertex degrees are even; no global Euler tour is asserted. -/
def HasEvenIndexedDegrees (G : Network V E) : Prop :=
  ∀ v, Even (indexedDegree G v)

/-- The number of loop edges at a vertex. -/
noncomputable def indexedLoopCount (G : Network V E) (v : V) : ℤ := by
  classical
  exact ∑ e, if G.tail e = v ∧ G.head e = v then (1 : ℤ) else 0

theorem indexedDegree_eq_singleton_norm_add_loops (G : Network V E) (v : V) :
    indexedDegree G v = quadraticNorm (signedCut G {v}) +
      2 * indexedLoopCount G v := by
  classical
  unfold indexedDegree restrictedDegree quadraticNorm indexedLoopCount
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
    simp [signedCut, ht, hh]

theorem indexedDegree_even_iff_singleton_norm_even (G : Network V E) (v : V) :
    Even (indexedDegree G v) ↔ Even (quadraticNorm (signedCut G {v})) := by
  rw [indexedDegree_eq_singleton_norm_add_loops]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - indexedLoopCount G v, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + indexedLoopCount G v, by omega⟩

end IndexedDegrees

section EulerianNecessity

variable {V E : Type*} [Fintype V] [Fintype E]

theorem E3_evenIndexedDegrees_of_evenCut (G : Network V E)
    (h : IsEvenLattice G.intCutLattice) : HasEvenIndexedDegrees G := by
  intro v
  apply (indexedDegree_even_iff_singleton_norm_even G v).mpr
  exact h _ (signedCut_mem_intCutLattice G {v})

end EulerianNecessity

section CutGeneration

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype E] in theorem potential_eq_sum_singleton_gradients
    (G : Network V E) (p : V → ℤ) :
    (fun e => p (G.tail e) - p (G.head e)) =
      ∑ v : V, p v • signedCut G {v} := by
  classical
  funext e
  rw [Finset.sum_apply]
  change p (G.tail e) - p (G.head e) =
    ∑ v : V, p v * signedCut G {v} e
  simp only [signedCut, Set.mem_singleton_iff, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero]
  simp

omit [Fintype E] in theorem intCut_eq_sum_singleton_gradients (G : Network V E)
    (x : E → ℤ) (hx : x ∈ G.intCutLattice) :
    ∃ p : V → ℤ, x = ∑ v : V, p v • signedCut G {v} := by
  obtain ⟨p, hp⟩ := intCut_exists_potential G x hx
  refine ⟨p, ?_⟩
  calc
    x = (fun e => p (G.tail e) - p (G.head e)) := funext hp
    _ = ∑ v : V, p v • signedCut G {v} :=
      potential_eq_sum_singleton_gradients G p

end CutGeneration

section EulerianEquivalence

variable {V E : Type*} [Fintype V] [Fintype E]

theorem E3_evenCut_of_evenIndexedDegrees (G : Network V E)
    (h : HasEvenIndexedDegrees G) : IsEvenLattice G.intCutLattice := by
  intro x hx
  obtain ⟨p, hp⟩ := intCut_eq_sum_singleton_gradients G x hx
  rw [hp]
  apply quadraticNorm_even_finset_sum
  intro v _
  apply quadraticNorm_even_smul
  exact (indexedDegree_even_iff_singleton_norm_even G v).mp (h v)

theorem E3_evenCut_iff_evenIndexedDegrees (G : Network V E) :
    IsEvenLattice G.intCutLattice ↔ HasEvenIndexedDegrees G :=
  ⟨E3_evenIndexedDegrees_of_evenCut G, E3_evenCut_of_evenIndexedDegrees G⟩

end EulerianEquivalence

section BipartiteNecessity

variable {V E : Type*} [Fintype V] [Fintype E]

/-- A vertex bipartition in which each edge has its endpoints on opposite sides. -/
def IsBipartite (G : Network V E) : Prop :=
  ∃ c : V → Bool, ∀ e : E, c (G.tail e) ≠ c (G.head e)

omit [Fintype V] [Fintype E] in
/-- Indexed bipartiteness is looplessness together with bipartiteness of the support graph. -/
theorem isBipartite_iff_loopless_support (G : Network V E) :
    IsBipartite G ↔ (∀ e, G.tail e ≠ G.head e) ∧ G.connectivityGraph.IsBipartite := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun e he => hc e (congrArg c he), ?_⟩
    refine ⟨fun v => if c v then (1 : Fin 2) else 0, ?_⟩
    intro a b hab
    have hn : c a ≠ c b := by
      rcases hab.2 with ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩
      · simpa only [ht, hh] using hc e
      · simpa only [ht, hh] using (Ne.symm (hc e))
    cases ha : c a <;> cases hb : c b <;> simp_all
  · rintro ⟨hl, ⟨c, hc⟩⟩
    refine ⟨fun v => decide (c v = 1), ?_⟩
    intro e
    have hn := hc (show G.connectivityGraph.Adj (G.tail e) (G.head e) from
      ⟨hl e, Or.inl ⟨e, rfl, rfl⟩⟩)
    change c (G.tail e) ≠ c (G.head e) at hn
    change decide (c (G.tail e) = 1) ≠ decide (c (G.head e) = 1)
    revert hn
    generalize c (G.tail e) = a
    generalize c (G.head e) = b
    fin_cases a <;> fin_cases b <;> decide

omit [Fintype V] in theorem E2_bipartite_of_evenCycle (G : Network V E)
    (h : IsEvenLattice G.intCycleLattice) : IsBipartite G := by
  classical
  have hs (c : G.connectivityGraph.ConnectedComponent) :
      ∃ v : V, G.connectivityGraph.connectedComponentMk v = c := by
    refine SimpleGraph.ConnectedComponent.ind (G := G.connectivityGraph) ?_ c
    intro v
    exact ⟨v, rfl⟩
  let r := fun c => Classical.choose (hs c)
  let b := fun v : V => r (G.connectivityGraph.connectedComponentMk v)
  have hr (v : V) : G.Reaches v (b v) := by
    apply (G.connectivityGraph_reachable _ _).mp
    apply SimpleGraph.ConnectedComponent.exact
    exact (Classical.choose_spec (hs (G.connectivityGraph.connectedComponentMk v))).symm
  have hj (v : V) := G.incidence_image_source_difference (hr v)
  let j : V → E → ℤ := fun v => Classical.choose (hj v)
  have hjv (v : V) : G.incidence ℤ *ᵥ j v =
      fun w => (if v = w then (1 : ℤ) else 0) - (if b v = w then 1 else 0) :=
    Classical.choose_spec (hj v)
  refine ⟨fun v => decide (Even (∑ f : E, j v f)), ?_⟩
  intro e
  have he : G.connectivityGraph.connectedComponentMk (G.tail e) =
      G.connectivityGraph.connectedComponentMk (G.head e) :=
    SimpleGraph.ConnectedComponent.sound ((G.connectivityGraph_reachable _ _).mpr
      (Relation.ReflTransGen.single (Or.inl ⟨e, rfl, rfl⟩)))
  have hb : b (G.tail e) = b (G.head e) := by
    simp only [b, he]
  let x : E → ℤ := j (G.tail e) - j (G.head e) - Pi.single e 1
  have hx : x ∈ G.intCycleLattice := by
    change G.incidence ℤ *ᵥ x = 0
    dsimp only [x]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, hjv, hjv, Matrix.mulVec_single_one, hb]
    funext w
    simp only [Pi.sub_apply, Pi.zero_apply, Matrix.col, Network.incidence, Matrix.transpose_apply,
        Matrix.of_apply]
    abel
  have hp := (quadraticNorm_even_iff_sum_even x).mp (h x hx)
  have hsum : (∑ f : E, x f) =
      (∑ f : E, j (G.tail e) f) - (∑ f : E, j (G.head e) f) - 1 := by
    simp [x, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply]
  rw [hsum] at hp
  intro hc
  have hpar : Even (∑ f : E, j (G.tail e) f) ↔
      Even (∑ f : E, j (G.head e) f) := by
    simpa only [decide_eq_decide] using hc
  obtain ⟨k, hk⟩ := hp
  rcases Int.even_or_odd (∑ f : E, j (G.tail e) f) with ht | ht
  · obtain ⟨a, ha⟩ := ht
    obtain ⟨d, hd⟩ := hpar.mp ⟨a, ha⟩
    omega
  · have hh : Odd (∑ f : E, j (G.head e) f) := by
      apply Int.not_even_iff_odd.mp
      intro hn
      exact (Int.not_even_iff_odd.mpr ht) (hpar.mpr hn)
    obtain ⟨a, ha⟩ := ht
    obtain ⟨d, hd⟩ := hh
    omega

end BipartiteNecessity

section BipartiteSufficiency

variable {V E : Type*} [Fintype V] [Fintype E]

theorem intCycle_dot_intCut_zero (G : Network V E)
    (x y : E → ℤ) (hx : x ∈ G.intCycleLattice)
    (hy : y ∈ G.intCutLattice) : dotProduct x y = 0 := by
  have h := euclideanLattices_orthogonal G (integralEmbedding y) (integralEmbedding x)
    ((mem_euclideanLattice_iff G.intCutLattice _).mpr ⟨y, hy, rfl⟩)
    ((mem_euclideanLattice_iff G.intCycleLattice _).mpr ⟨x, hx, rfl⟩)
  rw [integralEmbedding_inner] at h
  rw [dotProduct_comm]
  exact_mod_cast h

omit [Fintype V] in
theorem E2_evenCycle_of_bipartite [Finite V] (G : Network V E)
    (h : IsBipartite G) : IsEvenLattice G.intCycleLattice := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨c, hc⟩ := h
  let p : V → ℤ := fun v => if c v then 1 else 0
  intro x hx
  apply (quadraticNorm_even_iff_sum_even x).mpr
  have hcut : (fun e => p (G.tail e) - p (G.head e)) ∈ G.intCutLattice := by
    refine ⟨p, ?_⟩
    funext e
    exact G.transpose_incidence_mulVec p e
  have hz := intCycle_dot_intCut_zero G x _ hx hcut
  change (∑ e, x e * (p (G.tail e) - p (G.head e))) = 0 at hz
  have hp (e : E) : p (G.tail e) - p (G.head e) = -1 ∨
      p (G.tail e) - p (G.head e) = 1 := by
    have hn := hc e
    cases ht : c (G.tail e) <;> cases hh : c (G.head e) <;>
      simp_all [p]
  have heven : ∀ s : Finset E,
      Even (∑ e ∈ s, (x e - x e * (p (G.tail e) - p (G.head e)))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert e s he ih =>
      rw [Finset.sum_insert he]
      apply Even.add _ ih
      rcases hp e with hneg | hpos
      · rw [hneg]
        exact ⟨x e, by ring⟩
      · simp [hpos]
  have hh := heven Finset.univ
  rw [Finset.sum_sub_distrib, hz, sub_zero] at hh
  exact hh

omit [Fintype V] in
theorem E2_evenCycle_iff_bipartite [Finite V] (G : Network V E) :
    IsEvenLattice G.intCycleLattice ↔ IsBipartite G := by
  let := Fintype.ofFinite V
  exact ⟨E2_bipartite_of_evenCycle G, E2_evenCycle_of_bipartite G⟩

end BipartiteSufficiency

end Theorie.Reseaux
