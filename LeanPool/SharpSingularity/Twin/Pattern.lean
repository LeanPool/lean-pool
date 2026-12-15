/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Janson.Regular

/-!
# Twin patterns in the configuration model

A twin pair `u < v` with common neighbourhood `W = {ψ 0, …, ψ (d-1)}` in a pairing of the stubs
`Fin n × Fin d` is described by the data `D = (u, v, ψ, a, ρ, b)`:
* stub `i` of `u` is paired with stub `a i` of `ψ i`;
* stub `ρ i` of `v` is paired with stub `b i` of `ψ i`.
Validity: `u < v`, `ψ` injective avoiding `u, v`, `ρ` injective, `b i ≠ a i`.
The `2d` required stub pairs form `twinReq D`.
-/

@[expose] public section


namespace SharpSingularity

open Finset

variable {n d : ℕ}

/-- Raw twin-pattern data `(u, v, ψ, a, ρ, b)`. -/
abbrev TwinData (n d : ℕ) :=
  Fin n × Fin n × (Fin d → Fin n) × (Fin d → Fin d) × (Fin d → Fin d) × (Fin d → Fin d)

namespace TwinData

variable (D : TwinData n d)

/-- First centre. -/
def u : Fin n := D.1
/-- Second centre. -/
def v : Fin n := D.2.1
/-- Common neighbours. -/
def ψ : Fin d → Fin n := D.2.2.1
/-- Stubs of the neighbours used by `u`. -/
def a : Fin d → Fin d := D.2.2.2.1
/-- Stubs of `v` (indexed by the neighbour). -/
def ρ : Fin d → Fin d := D.2.2.2.2.1
/-- Stubs of the neighbours used by `v`. -/
def b : Fin d → Fin d := D.2.2.2.2.2

/-- Validity of twin-pattern data. -/
def Valid : Prop :=
  D.u < D.v ∧ Function.Injective D.ψ ∧ (∀ i, D.ψ i ≠ D.u ∧ D.ψ i ≠ D.v) ∧
    Function.Injective D.ρ ∧ ∀ i, D.b i ≠ D.a i

theorem ext' {D D' : TwinData n d} (h1 : D.u = D'.u) (h2 : D.v = D'.v) (h3 : D.ψ = D'.ψ)
    (h4 : D.a = D'.a) (h5 : D.ρ = D'.ρ) (h6 : D.b = D'.b) : D = D' := by
  obtain ⟨_, _, _, _, _, _⟩ := D
  obtain ⟨_, _, _, _, _, _⟩ := D'
  simp only [u, v, ψ, a, ρ, b] at *
  subst h1 h2 h3 h4 h5 h6
  rfl

/-- The first family of required pairs (at `u`). -/
def pairU (i : Fin d) : Sym2 (Stub n d) := s(toLex (D.u, i), toLex (D.ψ i, D.a i))

/-- The second family of required pairs (at `v`). -/
def pairV (i : Fin d) : Sym2 (Stub n d) := s(toLex (D.v, D.ρ i), toLex (D.ψ i, D.b i))

end TwinData

/-- All valid twin-pattern data. -/
noncomputable def twinData (n d : ℕ) : Finset (TwinData n d) := by
  classical
  exact univ.filter TwinData.Valid

theorem mem_twinData {D : TwinData n d} : D ∈ twinData n d ↔ D.Valid := by
  classical
  unfold twinData
  simp

/-- The `2d` stub pairs required by a twin pattern. -/
noncomputable def twinReq (D : TwinData n d) : Finset (Sym2 (Stub n d)) :=
  univ.image D.pairU ∪ univ.image D.pairV

namespace TwinData

variable {D : TwinData n d}

theorem Valid.ρ_bijective (h : D.Valid) : Function.Bijective D.ρ :=
  Finite.injective_iff_bijective.mp h.2.2.2.1

theorem Valid.u_ne_v (h : D.Valid) : D.u ≠ D.v := h.1.ne

theorem mem_twinReq {e : Sym2 (Stub n d)} :
    e ∈ twinReq D ↔ (∃ i, e = D.pairU i) ∨ ∃ i, e = D.pairV i := by
  unfold twinReq
  simp only [mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩

theorem toLex_ne_of_fst_ne {x y : Fin n × Fin d} (h : x.1 ≠ y.1) :
    (toLex x : Stub n d) ≠ toLex y := fun e => h (by rw [toLex.injective e])

/-- **Containment.** A pairing contains the twin pattern iff it realises both families. -/
theorem containsPairs_twinReq_iff {τ : Equiv.Perm (Stub n d)} (hτ : IsFPFInv τ) :
    ContainsPairs τ (twinReq D) ↔
      (∀ i, τ (toLex (D.u, i)) = toLex (D.ψ i, D.a i)) ∧
        ∀ i, τ (toLex (D.v, D.ρ i)) = toLex (D.ψ i, D.b i) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩
    · exact (isPairOf_mk_iff hτ).mp (h _ (mem_twinReq.mpr (Or.inl ⟨i, rfl⟩)))
    · exact (isPairOf_mk_iff hτ).mp (h _ (mem_twinReq.mpr (Or.inr ⟨i, rfl⟩)))
  · rintro ⟨h1, h2⟩ e he
    rcases mem_twinReq.mp he with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (isPairOf_mk_iff hτ).mpr (h1 i)
    · exact (isPairOf_mk_iff hτ).mpr (h2 i)

theorem toLex_eq_iff {x y : Fin n × Fin d} : (toLex x : Stub n d) = toLex y ↔ x = y :=
  toLex.injective.eq_iff

theorem mem_pairU {x : Stub n d} {i : Fin d} :
    x ∈ D.pairU i ↔ x = toLex (D.u, i) ∨ x = toLex (D.ψ i, D.a i) := Sym2.mem_iff

theorem mem_pairV {x : Stub n d} {i : Fin d} :
    x ∈ D.pairV i ↔ x = toLex (D.v, D.ρ i) ∨ x = toLex (D.ψ i, D.b i) := Sym2.mem_iff

variable (h : D.Valid)
include h

theorem Valid.ψ_ne_u (i : Fin d) : D.ψ i ≠ D.u := (h.2.2.1 i).1
theorem Valid.ψ_ne_v (i : Fin d) : D.ψ i ≠ D.v := (h.2.2.1 i).2
theorem Valid.ψ_inj {i j : Fin d} : D.ψ i = D.ψ j ↔ i = j := h.2.1.eq_iff
theorem Valid.ρ_inj {i j : Fin d} : D.ρ i = D.ρ j ↔ i = j := h.2.2.2.1.eq_iff
theorem Valid.b_ne_a (i : Fin d) : D.b i ≠ D.a i := h.2.2.2.2 i

/-- The stubs covered by the pattern. -/
theorem Valid.mem_matchSupport {x : Stub n d} :
    x ∈ matchSupport (twinReq D) ↔ stubVertex x = D.u ∨ stubVertex x = D.v ∨
      (∃ i, x = toLex (D.ψ i, D.a i)) ∨ ∃ i, x = toLex (D.ψ i, D.b i) := by
  rw [SharpSingularity.mem_matchSupport]
  constructor
  · rintro ⟨e, he, hx⟩
    rcases mem_twinReq.mp he with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rcases mem_pairU.mp hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
    · rcases mem_pairV.mp hx with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))
  · rintro (hx | hx | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨D.pairU (ofLex x).2, mem_twinReq.mpr (Or.inl ⟨_, rfl⟩), mem_pairU.mpr (Or.inl ?_)⟩
      rw [← hx]; rfl
    · obtain ⟨i, hi⟩ := h.ρ_bijective.2 (ofLex x).2
      refine ⟨D.pairV i, mem_twinReq.mpr (Or.inr ⟨_, rfl⟩), mem_pairV.mpr (Or.inl ?_)⟩
      rw [hi, ← hx]; rfl
    · exact ⟨D.pairU i, mem_twinReq.mpr (Or.inl ⟨_, rfl⟩), mem_pairU.mpr (Or.inr rfl)⟩
    · exact ⟨D.pairV i, mem_twinReq.mpr (Or.inr ⟨_, rfl⟩), mem_pairV.mpr (Or.inr rfl)⟩

theorem Valid.pairU_injective : Function.Injective D.pairU := by
  intro i j hij
  rw [pairU, pairU, Sym2.eq_iff, toLex_eq_iff, toLex_eq_iff, toLex_eq_iff, toLex_eq_iff] at hij
  simp only [Prod.mk.injEq] at hij
  rcases hij with ⟨⟨_, e⟩, _⟩ | ⟨⟨e, _⟩, _⟩
  · exact e
  · exact absurd e.symm (h.ψ_ne_u j)

theorem Valid.pairV_injective : Function.Injective D.pairV := by
  intro i j hij
  rw [pairV, pairV, Sym2.eq_iff, toLex_eq_iff, toLex_eq_iff, toLex_eq_iff, toLex_eq_iff] at hij
  simp only [Prod.mk.injEq] at hij
  rcases hij with ⟨⟨_, e⟩, _⟩ | ⟨⟨e, _⟩, _⟩
  · exact h.ρ_inj.mp e
  · exact absurd e.symm (h.ψ_ne_v j)

theorem Valid.pairU_ne_pairV (i j : Fin d) : D.pairU i ≠ D.pairV j := by
  intro hij
  rw [pairU, pairV, Sym2.eq_iff, toLex_eq_iff, toLex_eq_iff, toLex_eq_iff, toLex_eq_iff] at hij
  simp only [Prod.mk.injEq] at hij
  rcases hij with ⟨⟨e, _⟩, _⟩ | ⟨⟨e, _⟩, _⟩
  · exact h.u_ne_v e
  · exact h.ψ_ne_u j e.symm

theorem Valid.card_twinReq : (twinReq D).card = 2 * d := by
  unfold twinReq
  rw [card_union_of_disjoint, card_image_of_injective _ h.pairU_injective,
    card_image_of_injective _ h.pairV_injective, card_univ, Fintype.card_fin]
  · ring
  · rw [disjoint_left]
    intro e he he'
    simp only [mem_image, mem_univ, true_and] at he he'
    obtain ⟨i, rfl⟩ := he
    obtain ⟨j, hj⟩ := he'
    exact h.pairU_ne_pairV i j hj.symm

theorem Valid.isMatching : IsMatching (twinReq D) := by
  refine ⟨fun e he => ?_, fun e he e' he' x hx hx' => ?_⟩
  · rcases mem_twinReq.mp he with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [pairU, Sym2.mk_isDiag_iff, toLex_eq_iff, Prod.mk.injEq]
      exact fun e => absurd e.1.symm (h.ψ_ne_u i)
    · rw [pairV, Sym2.mk_isDiag_iff, toLex_eq_iff, Prod.mk.injEq]
      exact fun e => absurd e.1.symm (h.ψ_ne_v i)
  · rcases mem_twinReq.mp he with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases mem_twinReq.mp he' with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rcases mem_pairU.mp hx with rfl | rfl <;> rcases mem_pairU.mp hx' with e | e <;>
        rw [toLex_eq_iff, Prod.mk.injEq] at e
      · rw [e.2]
      · exact absurd e.1.symm (h.ψ_ne_u j)
      · exact absurd e.1 (h.ψ_ne_u i)
      · rw [h.ψ_inj.mp e.1]
    · exfalso
      rcases mem_pairU.mp hx with rfl | rfl <;> rcases mem_pairV.mp hx' with e | e <;>
        rw [toLex_eq_iff, Prod.mk.injEq] at e
      · exact h.u_ne_v e.1
      · exact h.ψ_ne_u j e.1.symm
      · exact h.ψ_ne_v i e.1
      · have hij := h.ψ_inj.mp e.1
        subst hij
        exact h.b_ne_a i e.2.symm
    · exfalso
      rcases mem_pairV.mp hx with rfl | rfl <;> rcases mem_pairU.mp hx' with e | e <;>
        rw [toLex_eq_iff, Prod.mk.injEq] at e
      · exact h.u_ne_v e.1.symm
      · exact h.ψ_ne_v j e.1.symm
      · exact h.ψ_ne_u i e.1
      · have hij := h.ψ_inj.mp e.1
        subst hij
        exact h.b_ne_a i e.2
    · rcases mem_pairV.mp hx with rfl | rfl <;> rcases mem_pairV.mp hx' with e | e <;>
        rw [toLex_eq_iff, Prod.mk.injEq] at e
      · rw [h.ρ_inj.mp e.2]
      · exact absurd e.1.symm (h.ψ_ne_v j)
      · exact absurd e.1 (h.ψ_ne_v i)
      · rw [h.ψ_inj.mp e.1]

theorem Valid.vset_twinReq (hd : 0 < d) :
    vset stubVertex (twinReq D) = insert D.u (insert D.v (univ.image D.ψ)) := by
  ext w
  simp only [vset, mem_image, h.mem_matchSupport, mem_insert, mem_univ, true_and]
  constructor
  · rintro ⟨x, hx | hx | ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
  · rintro (rfl | rfl | ⟨i, rfl⟩)
    · exact ⟨toLex (D.u, ⟨0, hd⟩), Or.inl rfl, rfl⟩
    · exact ⟨toLex (D.v, ⟨0, hd⟩), Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨toLex (D.ψ i, D.a i), Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)), rfl⟩

/-- Distinct pairs of the pattern join distinct vertex pairs. -/
theorem Valid.map_injOn {e e' : Sym2 (Stub n d)} (he : e ∈ twinReq D) (he' : e' ∈ twinReq D)
    (hm : e.map stubVertex = e'.map stubVertex) : e = e' := by
  rcases mem_twinReq.mp he with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases mem_twinReq.mp he' with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [pairU, pairV, Sym2.map_mk, stubVertex, ofLex_toLex, Sym2.eq_iff] at hm
  · rcases hm with ⟨_, e⟩ | ⟨e, _⟩
    · rw [h.ψ_inj.mp e]
    · exact absurd e.symm (h.ψ_ne_u j)
  · rcases hm with ⟨e, _⟩ | ⟨e, _⟩
    · exact absurd e h.u_ne_v
    · exact absurd e.symm (h.ψ_ne_u j)
  · rcases hm with ⟨e, _⟩ | ⟨e, _⟩
    · exact absurd e.symm h.u_ne_v
    · exact absurd e.symm (h.ψ_ne_v j)
  · rcases hm with ⟨_, e⟩ | ⟨e, _⟩
    · rw [h.ψ_inj.mp e]
    · exact absurd e.symm (h.ψ_ne_v j)

end TwinData

/-! ### Twin patterns and twin pairs -/

section Correspondence

variable {σ : Equiv.Perm (Fin n × Fin d)}

theorem pairGraph_adj_iff' (hp : IsPairing σ) (c x : Fin n) :
    (pairGraph σ).Adj c x ↔ c ≠ x ∧ ∃ j, (σ (c, j)).1 = x := by
  constructor
  · rintro ⟨hne, ⟨i, j, h⟩ | ⟨i, j, h⟩⟩
    · exact ⟨hne, i, by rw [h]⟩
    · refine ⟨hne, i, ?_⟩
      rw [← h, (hp _).1]
  · rintro ⟨hne, j, hj⟩
    exact ⟨hne, Or.inl ⟨j, (σ (c, j)).2, by rw [← hj]⟩⟩

theorem contains_lexPerm_iff {D : TwinData n d} (hp : IsPairing σ) :
    ContainsPairs (lexPerm σ) (twinReq D) ↔
      (∀ i, σ (D.u, i) = (D.ψ i, D.a i)) ∧ ∀ i, σ (D.v, D.ρ i) = (D.ψ i, D.b i) := by
  rw [TwinData.containsPairs_twinReq_iff (isFPFInv_lexPerm_iff.mpr hp)]
  simp only [lexPerm_apply, ofLex_toLex, TwinData.toLex_eq_iff]

/-- A contained twin pattern yields a twin pair of the pairing graph. -/
theorem hasTwins_of_contains {D : TwinData n d} (hD : D.Valid) (hp : IsPairing σ)
    (hc : ContainsPairs (lexPerm σ) (twinReq D)) : HasTwins (pairGraph σ) := by
  rw [contains_lexPerm_iff hp] at hc
  refine ⟨D.u, D.v, hD.u_ne_v, ?_⟩
  ext x
  simp only [SimpleGraph.mem_neighborSet, pairGraph_adj_iff' hp]
  have hU : (∃ j, (σ (D.u, j)).1 = x) ↔ ∃ i, D.ψ i = x := by
    simp only [hc.1]
  have hV : (∃ j, (σ (D.v, j)).1 = x) ↔ ∃ i, D.ψ i = x := by
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨i, rfl⟩ := hD.ρ_bijective.2 j
      exact ⟨i, by rw [← hj, hc.2]⟩
    · rintro ⟨i, hi⟩
      exact ⟨D.ρ i, by rw [hc.2, ← hi]⟩
  rw [hU, hV]
  constructor
  · rintro ⟨-, i, rfl⟩
    exact ⟨fun e => hD.ψ_ne_v i e.symm, i, rfl⟩
  · rintro ⟨-, i, rfl⟩
    exact ⟨fun e => hD.ψ_ne_u i e.symm, i, rfl⟩

/-- A twin pair `u < v` of a simple pairing is described by a twin pattern. -/
theorem exists_twinData_of_twins (hp : IsPairing σ) (hs : IsSimplePairing σ) {u v : Fin n}
    (huv : u < v) (hN : (pairGraph σ).neighborSet u = (pairGraph σ).neighborSet v) :
    ∃ D ∈ twinData n d, D.u = u ∧ D.v = v ∧ ContainsPairs (lexPerm σ) (twinReq D) := by
  classical
  set ψ : Fin d → Fin n := fun i => (σ (u, i)).1
  set a : Fin d → Fin d := fun i => (σ (u, i)).2
  have hadj : ∀ i, (pairGraph σ).Adj v (ψ i) := by
    intro i
    have : ψ i ∈ (pairGraph σ).neighborSet u := by
      rw [SimpleGraph.mem_neighborSet, pairGraph_adj_iff' hp]
      exact ⟨fun e => fst_ne_of_simple hs u i e.symm, i, rfl⟩
    rw [hN, SimpleGraph.mem_neighborSet] at this
    exact this
  have hex : ∀ i, ∃ j, (σ (v, j)).1 = ψ i := fun i => ((pairGraph_adj_iff' hp _ _).mp (hadj i)).2
  set ρ : Fin d → Fin d := fun i => Classical.choose (hex i)
  have hρ : ∀ i, (σ (v, ρ i)).1 = ψ i := fun i => Classical.choose_spec (hex i)
  set b : Fin d → Fin d := fun i => (σ (v, ρ i)).2
  refine ⟨(u, v, ψ, a, ρ, b), mem_twinData.mpr ⟨huv, fst_injective_of_simple hs u,
    fun i => ⟨fst_ne_of_simple hs u i, fun e => (hadj i).ne e.symm⟩, fun i k hik => ?_,
    fun i hba => ?_⟩, rfl, rfl, ?_⟩
  · apply fst_injective_of_simple hs u
    change ψ i = ψ k
    rw [← hρ i, ← hρ k]
    simp only [TwinData.ρ] at hik
    rw [hik]
  · simp only [TwinData.b, TwinData.a] at hba
    have : σ (v, ρ i) = σ (u, i) := Prod.ext ((hρ i).trans rfl) hba
    have := congrArg Prod.fst (σ.injective this)
    exact huv.ne this.symm
  · rw [contains_lexPerm_iff hp]
    exact ⟨fun i => rfl, fun i => Prod.ext (hρ i) rfl⟩

end Correspondence

/-- **Uniqueness.** A pairing contains at most one twin pattern with given centres. -/
theorem TwinData.eq_of_contains {τ : Equiv.Perm (Stub n d)} (hτ : IsFPFInv τ)
    {D D' : TwinData n d} (hD : D.Valid) (hD' : D'.Valid)
    (hc : ContainsPairs τ (twinReq D)) (hc' : ContainsPairs τ (twinReq D'))
    (hu : D.u = D'.u) (hv : D.v = D'.v) : D = D' := by
  rw [TwinData.containsPairs_twinReq_iff hτ] at hc hc'
  have hψa : ∀ i, D.ψ i = D'.ψ i ∧ D.a i = D'.a i := by
    intro i
    have := (hc.1 i).symm.trans (hu ▸ hc'.1 i)
    rw [TwinData.toLex_eq_iff, Prod.mk.injEq] at this
    exact this
  have hψ : D.ψ = D'.ψ := funext fun i => (hψa i).1
  have hρb : ∀ i, D.ρ i = D'.ρ i ∧ D.b i = D'.b i := by
    intro i
    obtain ⟨k, hk⟩ := hD.ρ_bijective.2 (D'.ρ i)
    have e1 : τ (toLex (D.v, D.ρ k)) = toLex (D'.ψ i, D'.b i) := by
      rw [hk, hv]; exact hc'.2 i
    have e := (hc.2 k).symm.trans e1
    rw [TwinData.toLex_eq_iff, Prod.mk.injEq, hψ, hD'.ψ_inj] at e
    obtain ⟨rfl, e2⟩ := e
    exact ⟨hk, e2⟩
  exact TwinData.ext' hu hv hψ (funext fun i => (hψa i).2) (funext fun i => (hρb i).1)
    (funext fun i => (hρb i).2)

end SharpSingularity
