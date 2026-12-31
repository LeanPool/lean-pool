/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic

/-!
# The pairing (configuration) model

Half-edges ("stubs") of a `d`-regular configuration on `n` vertices are the pairs
`(v, i) : Fin n × Fin d`. A pairing is a fixed-point-free involution of the stubs.
Its multigraph adjacency matrix `pairAdj σ` counts, for vertices `u, v`, the ordered
stub pairs `(i, j)` with `σ (u, i) = (v, j)`; in particular a loop is counted twice on
the diagonal, exactly as in Section 1 of the paper.

The main result of this file is the exact transfer identity
`#{σ simple pairing : P (pairGraph σ)} = (d!)^n · #{G simple d-regular : P G}`:
conditional on simplicity, the pairing model is the uniform simple `d`-regular graph.
-/

@[expose] public section

namespace SharpSingularity

open Finset

variable {n d : ℕ}

/-- `σ` is a pairing of the stubs `Fin n × Fin d`: a fixed-point-free involution. -/
def IsPairing (σ : Equiv.Perm (Fin n × Fin d)) : Prop :=
  ∀ x, σ (σ x) = x ∧ σ x ≠ x

/-- The finite set of all pairings of the stubs `Fin n × Fin d`. -/
noncomputable def pairings (n d : ℕ) : Finset (Equiv.Perm (Fin n × Fin d)) := by
  classical
  exact univ.filter IsPairing

/-- Multigraph adjacency matrix of a pairing: the number of ordered stub pairs `(i, j)`
with `σ (u, i) = (v, j)` (so a loop contributes `2` to the diagonal). -/
noncomputable def pairAdj (σ : Equiv.Perm (Fin n × Fin d)) (u v : Fin n) : ℕ := by
  classical
  exact (univ.filter fun ij : Fin d × Fin d => σ (u, ij.1) = (v, ij.2)).card

/-- The pairing is simple: no loops and no multiple edges. -/
def IsSimplePairing (σ : Equiv.Perm (Fin n × Fin d)) : Prop :=
  (∀ u, pairAdj σ u u = 0) ∧ ∀ u v, pairAdj σ u v ≤ 1

/-- The simple graph underlying a pairing (loops and multiplicities forgotten). -/
def pairGraph (σ : Equiv.Perm (Fin n × Fin d)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((∃ i j, σ (u, i) = (v, j)) ∨ ∃ i j, σ (v, j) = (u, i))
  symm := ⟨fun _ _ h =>
    ⟨h.1.symm, h.2.symm.imp (fun ⟨i, j, h⟩ => ⟨j, i, h⟩) fun ⟨i, j, h⟩ => ⟨j, i, h⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The probability of an event in the uniform pairing model. -/
noncomputable def pairProb (n d : ℕ) (P : Equiv.Perm (Fin n × Fin d) → Prop) : ℝ := by
  classical
  exact ((pairings n d).filter P).card / (pairings n d).card

theorem isPairing_of_mem {σ : Equiv.Perm (Fin n × Fin d)} (h : σ ∈ pairings n d) :
    IsPairing σ := by
  classical
  unfold pairings at h
  exact (mem_filter.mp h).2

theorem mem_pairings {σ : Equiv.Perm (Fin n × Fin d)} (h : IsPairing σ) : σ ∈ pairings n d := by
  classical
  unfold pairings
  exact mem_filter.mpr ⟨mem_univ _, h⟩

/-! ### Elementary structure of simple pairings -/

section Simple

variable {σ : Equiv.Perm (Fin n × Fin d)}

theorem pairAdj_pos_of_eq {u v : Fin n} {i j : Fin d} (h : σ (u, i) = (v, j)) :
    0 < pairAdj σ u v := by
  classical
  unfold pairAdj
  exact card_pos.mpr ⟨(i, j), by simp [h]⟩

theorem fst_ne_of_simple (hs : IsSimplePairing σ) (v : Fin n) (i : Fin d) :
    (σ (v, i)).1 ≠ v := by
  intro h
  have := pairAdj_pos_of_eq (σ := σ) (u := v) (v := v) (i := i) (j := (σ (v, i)).2)
    (by ext <;> simp [h])
  rw [hs.1 v] at this
  exact lt_irrefl _ this

theorem fst_injective_of_simple (hs : IsSimplePairing σ) (v : Fin n) :
    Function.Injective fun i => (σ (v, i)).1 := by
  classical
  intro i i' h
  by_contra hne
  have h2 : 1 < pairAdj σ v (σ (v, i)).1 := by
    unfold pairAdj
    rw [one_lt_card]
    refine ⟨(i, (σ (v, i)).2), ?_, (i', (σ (v, i')).2), ?_, ?_⟩
    · simp
    · simp only [mem_filter, mem_univ, true_and]
      exact Prod.ext h.symm rfl
    · intro h'
      exact hne (congrArg Prod.fst h')
  exact absurd (hs.2 _ _) (not_le.mpr h2)

theorem pairGraph_adj_iff (hp : IsPairing σ) (hs : IsSimplePairing σ) (v w : Fin n) :
    (pairGraph σ).Adj v w ↔ ∃ i, (σ (v, i)).1 = w := by
  constructor
  · rintro ⟨-, ⟨i, j, h⟩ | ⟨i, j, h⟩⟩
    · exact ⟨i, by rw [h]⟩
    · refine ⟨i, ?_⟩
      have := (hp (w, j)).1
      rw [h] at this
      rw [this]
  · rintro ⟨i, rfl⟩
    exact ⟨(fst_ne_of_simple hs v i).symm, Or.inl ⟨i, (σ (v, i)).2, rfl⟩⟩

theorem fst_mem_neighborSet (hp : IsPairing σ) (hs : IsSimplePairing σ) (v : Fin n)
    (i : Fin d) : (σ (v, i)).1 ∈ (pairGraph σ).neighborSet v :=
  (pairGraph_adj_iff hp hs v _).mpr ⟨i, rfl⟩

/-- For a simple pairing, the stubs at `v` are in bijection with the neighbours of `v`. -/
theorem stub_bijective (hp : IsPairing σ) (hs : IsSimplePairing σ) (v : Fin n) :
    Function.Bijective fun i : Fin d =>
      (⟨(σ (v, i)).1, fst_mem_neighborSet hp hs v i⟩ : (pairGraph σ).neighborSet v) := by
  refine ⟨fun i i' h => fst_injective_of_simple hs v (congrArg Subtype.val h), ?_⟩
  rintro ⟨w, hw⟩
  obtain ⟨i, hi⟩ := (pairGraph_adj_iff hp hs v w).mp hw
  exact ⟨i, Subtype.ext hi⟩

theorem pairGraph_mem_regularGraphs (hp : IsPairing σ) (hs : IsSimplePairing σ) :
    pairGraph σ ∈ regularGraphs n d := by
  classical
  unfold regularGraphs
  rw [mem_filter]
  refine ⟨mem_univ _, fun v => ?_⟩
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  rw [← Fintype.card_congr (Equiv.ofBijective _ (stub_bijective hp hs v)), Fintype.card_fin]

open Classical in
/-- For a simple pairing, the multigraph adjacency matrix is the `0/1` adjacency matrix of
the underlying simple graph. -/
theorem pairAdj_eq_adj (hp : IsPairing σ) (hs : IsSimplePairing σ) (u v : Fin n) :
    pairAdj σ u v = if (pairGraph σ).Adj u v then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨i, hi⟩ := (pairGraph_adj_iff hp hs u v).mp h
    exact le_antisymm (hs.2 u v) (pairAdj_pos_of_eq (i := i) (j := (σ (u, i)).2) (Prod.ext hi rfl))
  · unfold pairAdj
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨i, j⟩ - hij
    exact h ((pairGraph_adj_iff hp hs u v).mpr ⟨i, by simp [hij]⟩)

end Simple

/-! ### The fibre of a regular graph: `(d!)^n` labelled pairings -/

section Fibre

variable (G : SimpleGraph (Fin n))

/-- Stub labellings of `G`: for every vertex a bijection from its stubs to its neighbours. -/
abbrev StubLabelling (d : ℕ) := ∀ v, Fin d ≃ G.neighborSet v

variable {G}

/-- The stub map of a labelling: stub `(v, i)` goes to the neighbour `w = φ v i`, at the
stub of `w` that is labelled by `v`. -/
def labFun (φ : StubLabelling G d) (x : Fin n × Fin d) : Fin n × Fin d :=
  ((φ x.1 x.2).val, (φ (φ x.1 x.2).val).symm ⟨x.1, (φ x.1 x.2).property.symm⟩)

theorem lab_symm_eq (φ : StubLabelling G d) {w v : Fin n} (h : v ∈ G.neighborSet w)
    {i : Fin d} (hi : (φ w i).val = v) : (φ w).symm ⟨v, h⟩ = i :=
  (Equiv.symm_apply_eq _).mpr (Subtype.ext hi.symm)

theorem labFun_involutive (φ : StubLabelling G d) : Function.Involutive (labFun φ) := by
  rintro ⟨v, i⟩
  set w := (φ v i).val with hw
  set j := (φ w).symm ⟨v, (φ v i).property.symm⟩ with hj
  have h1 : (φ w j).val = v := by simp [hj]
  change ((φ w j).val, (φ (φ w j).val).symm ⟨w, (φ w j).property.symm⟩) = (v, i)
  refine Prod.ext h1 ?_
  exact lab_symm_eq φ _ (by rw [h1])

/-- The pairing determined by a stub labelling. -/
def labPerm (φ : StubLabelling G d) : Equiv.Perm (Fin n × Fin d) :=
  (labFun_involutive φ).toPerm

theorem labPerm_apply_fst (φ : StubLabelling G d) (v : Fin n) (i : Fin d) :
    (labPerm φ (v, i)).1 = (φ v i).val := rfl

theorem labPerm_isPairing (φ : StubLabelling G d) : IsPairing (labPerm φ) := by
  intro x
  refine ⟨labFun_involutive φ x, fun h => ?_⟩
  have h1 : (φ x.1 x.2).val = x.1 := congrArg Prod.fst h
  have hadj : G.Adj x.1 (φ x.1 x.2).val := (φ x.1 x.2).property
  rw [h1] at hadj
  exact G.ne_of_adj hadj rfl

theorem labPerm_isSimple (φ : StubLabelling G d) : IsSimplePairing (labPerm φ) := by
  classical
  refine ⟨fun u => ?_, fun u v => ?_⟩
  · unfold pairAdj
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨i, j⟩ - h
    have h1 : (φ u i).val = u := congrArg Prod.fst h
    have hadj : G.Adj u (φ u i).val := (φ u i).property
    rw [h1] at hadj
    exact G.ne_of_adj hadj rfl
  · unfold pairAdj
    rw [card_le_one]
    rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij'
    simp only [mem_filter, mem_univ, true_and] at hij hij'
    have hi : i = i' := by
      have a := congrArg Prod.fst hij
      have b := congrArg Prod.fst hij'
      rw [labPerm_apply_fst] at a b
      exact (φ u).injective (Subtype.ext (a.trans b.symm))
    subst hi
    rw [hij] at hij'
    exact Prod.ext rfl (Prod.ext_iff.mp hij').2

theorem pairGraph_labPerm (φ : StubLabelling G d) : pairGraph (labPerm φ) = G := by
  ext u v
  rw [pairGraph_adj_iff (labPerm_isPairing φ) (labPerm_isSimple φ)]
  constructor
  · rintro ⟨i, hi⟩
    rw [labPerm_apply_fst] at hi
    exact hi ▸ (φ u i).property
  · intro h
    exact ⟨(φ u).symm ⟨v, h⟩, by rw [labPerm_apply_fst]; simp⟩

theorem labPerm_injective : Function.Injective (labPerm (G := G) (d := d)) := by
  intro φ ψ h
  funext v
  refine Equiv.ext fun i => Subtype.ext ?_
  have := congrArg Prod.fst (congrFun (congrArg DFunLike.coe h) (v, i))
  rw [labPerm_apply_fst, labPerm_apply_fst] at this
  exact this

/-- Every simple pairing with underlying graph `G` comes from a stub labelling of `G`. -/
theorem exists_labPerm_eq {σ : Equiv.Perm (Fin n × Fin d)} (hp : IsPairing σ)
    (hs : IsSimplePairing σ) (hG : pairGraph σ = G) : ∃ φ : StubLabelling G d, labPerm φ = σ := by
  subst hG
  let φ : StubLabelling (pairGraph σ) d := fun v => Equiv.ofBijective _ (stub_bijective hp hs v)
  have hφ : ∀ v i, (φ v i).val = (σ (v, i)).1 := fun _ _ => rfl
  refine ⟨φ, Equiv.ext fun ⟨v, i⟩ => Prod.ext rfl ?_⟩
  · change (labPerm φ (v, i)).2 = (σ (v, i)).2
    refine lab_symm_eq φ _ ?_
    rw [hφ, hφ]
    have := (hp (v, i)).1
    conv_rhs => rw [← this]

end Fibre

/-! ### The transfer identity -/

open Classical in
theorem card_stubLabelling {G : SimpleGraph (Fin n)} (hG : G ∈ regularGraphs n d) :
    Fintype.card (StubLabelling G d) = d.factorial ^ n := by
  classical
  unfold regularGraphs at hG
  rw [mem_filter] at hG
  rw [Fintype.card_pi]
  have : ∀ v, Fintype.card (Fin d ≃ G.neighborSet v) = d.factorial := by
    intro v
    have hc : Fintype.card (G.neighborSet v) = d := by
      rw [SimpleGraph.card_neighborSet_eq_degree]
      convert hG.2 v
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hc])),
      Fintype.card_fin]
  simp [this]

open Classical in
/-- The fibre over a regular graph has exactly `(d!)^n` simple pairings. -/
theorem card_fibre {G : SimpleGraph (Fin n)} (hG : G ∈ regularGraphs n d) :
    ((pairings n d).filter fun σ => IsSimplePairing σ ∧ pairGraph σ = G).card =
      d.factorial ^ n := by
  classical
  rw [← card_stubLabelling hG, ← Finset.card_univ,
    ← Finset.card_image_of_injective _ labPerm_injective]
  congr 1
  ext σ
  simp only [pairings, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨hp, hs, hσ⟩
    exact exists_labPerm_eq hp hs hσ
  · rintro ⟨φ, rfl⟩
    exact ⟨labPerm_isPairing φ, labPerm_isSimple φ, pairGraph_labPerm φ⟩

open Classical in
/-- **Transfer identity.** Simple pairings whose graph has property `P` number exactly
`(d!)^n` times the simple `d`-regular graphs with property `P`. -/
theorem card_simple_pairings_filter (P : SimpleGraph (Fin n) → Prop) :
    ((pairings n d).filter fun σ => IsSimplePairing σ ∧ P (pairGraph σ)).card =
      d.factorial ^ n * ((regularGraphs n d).filter P).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := pairGraph) (t := (regularGraphs n d).filter P)]
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun G hG => ?_
    rw [mem_filter] at hG
    rw [← card_fibre hG.1, filter_filter]
    congr 1
    refine filter_congr fun σ _ => ?_
    constructor
    · rintro ⟨⟨hs, -⟩, h⟩; exact ⟨hs, h⟩
    · rintro ⟨hs, h⟩; exact ⟨⟨hs, h ▸ hG.2⟩, h⟩
  · intro σ hσ
    rw [mem_coe, mem_filter] at hσ
    rw [mem_coe, mem_filter]
    exact ⟨pairGraph_mem_regularGraphs (isPairing_of_mem hσ.1) hσ.2.1, hσ.2.2⟩

/-- Conditional on simplicity, the pairing model is the uniform simple `d`-regular graph:
`P_simple(P) = P_pair(J ∧ P(graph)) / P_pair(J)`. -/
theorem regProb_eq_pairProb_div (P : SimpleGraph (Fin n) → Prop) :
    regProb n d P = pairProb n d (fun σ => IsSimplePairing σ ∧ P (pairGraph σ)) /
      pairProb n d IsSimplePairing := by
  classical
  have h1 := card_simple_pairings_filter (n := n) (d := d) P
  have h2 : ((pairings n d).filter IsSimplePairing).card =
      d.factorial ^ n * (regularGraphs n d).card := by
    have := card_simple_pairings_filter (n := n) (d := d) (fun _ => True)
    convert this using 3 <;> simp
  unfold regProb pairProb
  have hF : (0 : ℝ) < (d.factorial ^ n : ℕ) := by exact_mod_cast pow_pos d.factorial_pos n
  set N : ℝ := ((pairings n d).card : ℝ) with hNdef
  rcases eq_or_ne N 0 with hN | hN
  · have hN' : ((pairings n d).card : ℝ) = 0 := hN
    have hP : (pairings n d) = ∅ := card_eq_zero.mp (by exact_mod_cast hN')
    have : (regularGraphs n d).card = 0 := by
      have h2' := h2
      rw [hP, filter_empty, card_empty] at h2'
      rcases Nat.mul_eq_zero.mp h2'.symm with h | h
      · exact absurd h (pow_pos d.factorial_pos n).ne'
      · exact h
    simp [this, hN]
  · rw [div_div_div_cancel_right₀ hN]
    have key : (((regularGraphs n d).filter P).card : ℝ) / (regularGraphs n d).card =
        ((d.factorial ^ n * ((regularGraphs n d).filter P).card : ℕ) : ℝ) /
          ((d.factorial ^ n * (regularGraphs n d).card : ℕ) : ℝ) := by
      push_cast
      rw [mul_div_mul_left _ _ (by exact_mod_cast hF.ne')]
    rw [key, ← h1, ← h2]
    convert rfl

end SharpSingularity
