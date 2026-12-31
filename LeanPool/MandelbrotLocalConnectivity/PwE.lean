/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FunnelFacts
public import LeanPool.MandelbrotLocalConnectivity.Lemniscate
public import LeanPool.MandelbrotLocalConnectivity.UzD
public import LeanPool.MandelbrotLocalConnectivity.UnifC
public import LeanPool.MandelbrotLocalConnectivity.Schoen
public import TauCeti.Topology.ConnectedComponents

/-!
# Existence of annular covers

`notes-review/Chain.md`, J8: for a bounded domain `V` and a compact set `𝒦 ⊆ V` with finitely many
components, all full and none a point, the annular cover of `V ∖ 𝒦` at each component
exists. The work is done in `CoverFacts.exists_family`; here the statement is in the form of
`Height.AnnularCover`, and without hypotheses. `V` need not be simply connected.
The record `CoverFacts.AC` of the same cover (lifting, collar) is given too.
-/

public section

open Set Filter Topology Complex Metric

namespace MLC.Pw

/-- **The annular covers of `V ∖ ⋃ K i`**, for a finite family of disjoint full continua. -/
theorem exists_annular_family {V : Set ℂ} (hV : IsOpen V) (hVc : IsConnected V)
    (hVb : Bornology.IsBounded V) {ι : Type*} [Finite ι] {K : ι → Set ℂ}
    (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, IsConnected (K i))
    (hKf : ∀ i, IsPreconnected (K i)ᶜ) (hKn : ∀ i, (K i).Nontrivial)
    (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (hKV : ∀ i, K i ⊆ V) (i : ι) :
    ∃ h P,
      Height.AnnularCover V (⋃ j, K j) (K i) h P ∧ CoverFacts.AC (K i) (V \ ⋃ j, K j) P h :=
  by
  classical
  obtain ⟨p, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  set K' : ℕ → Set ℂ := fun n => if h : n < p then K (e.symm ⟨n, h⟩) else ∅ with hK'
  have e1 : ∀ n (h : n < p), K' n = K (e.symm ⟨n, h⟩) := fun n h => dite_eq_left h
  have e2 : ∀ j, K' (e j) = K j := fun j => by rw [e1 _ (e j).isLt]; simp
  have hun : ⋃ j ∈ Iio p, K' j = ⋃ j, K j :=
    by
    ext x
    simp only [mem_iUnion, mem_Iio, exists_prop]
    constructor
    · rintro ⟨n, h, hx⟩; exact ⟨_, e1 n h ▸ hx⟩
    · rintro ⟨j, hx⟩; exact ⟨e j, (e j).isLt, (e2 j).symm ▸ hx⟩
  obtain ⟨P, h, A⟩ :=
    CoverFacts.exists_family Uz.planeUnif
      (extRiemann (Unif.riemannMapping Uz.planeUnif schoenflies)) hV hVc hVb (p := p) (K :=
      K') (fun n h => e1 n h ▸ hK _) (fun n h => e1 n h ▸ hKc _) (fun n h => e1 n h ▸ hKf _)
      (fun n h => e1 n h ▸ hKn _)
      (fun n h m h' hnm => by
        rw [e1 n h, e1 m h']
        exact hKd _ _ fun h0 => hnm (by simpa using h0))
      (fun n h => e1 n h ▸ hKV _)
  have Ai := A (e i) (e i).isLt
  rw [hun, e2] at Ai
  exact
    ⟨_, _,
      FunnelFacts.annular_of Ai
        (hV.sdiff (isClosed_iUnion_of_finite fun j => (hK j).isClosed)) (hK i) (hKc i)
        (disjoint_left.2 fun x hx h => h.2 (mem_iUnion.2 ⟨i, hx⟩)),
      Ai⟩

/-- **J8.** The annular cover at a component `B` of `𝒦`. -/
theorem exists_annular {V 𝒦 : Set ℂ} (hV : IsOpen V) (hVc : IsConnected V)
    (hVb : Bornology.IsBounded V) (hK : IsCompact 𝒦) (hKV : 𝒦 ⊆ V)
    (hfin : (connectedComponentIn 𝒦 '' 𝒦).Finite)
    (hfull : ∀ x ∈ 𝒦, IsPreconnected (connectedComponentIn 𝒦 x)ᶜ)
    (hnt : ∀ x ∈ 𝒦, (connectedComponentIn 𝒦 x).Nontrivial) {x : ℂ} (hx : x ∈ 𝒦) :
    ∃ h > 0,
      ∃ P,
        Height.AnnularCover V 𝒦 (connectedComponentIn 𝒦 x) h P ∧
          CoverFacts.AC (connectedComponentIn 𝒦 x) (V \ 𝒦) P h :=
  by
  have := hfin.to_subtype
  have hun : ⋃ C : connectedComponentIn 𝒦 '' 𝒦, (C : Set ℂ) = 𝒦 :=
    by
    refine
      Subset.antisymm (iUnion_subset ?_) fun y hy =>
        mem_iUnion.2 ⟨⟨_, y, hy, rfl⟩, mem_connectedComponentIn hy⟩
    rintro ⟨_, y, -, rfl⟩; exact connectedComponentIn_subset _ _
  obtain ⟨h, P, A⟩ :=
    exists_annular_family hV hVc hVb (K := fun C : connectedComponentIn 𝒦 '' 𝒦 =>
      (C : Set ℂ))
      (by rintro ⟨_, y, -, rfl⟩; exact hK.of_isClosed_subset hK.isClosed.connectedComponentIn
            (connectedComponentIn_subset _ _))
      (by rintro ⟨_, y, hy, rfl⟩; exact isConnected_connectedComponentIn_iff.2 hy)
      (by rintro ⟨_, y, hy, rfl⟩; exact hfull y hy)
      (by rintro ⟨_, y, hy, rfl⟩; exact hnt y hy)
      (by
        rintro ⟨_, y, hy, rfl⟩ ⟨_, z, hz, rfl⟩ hne
        refine disjoint_left.2 fun w h1 h2 => hne (Subtype.ext ?_)
        exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm)
      (by rintro ⟨_, y, -, rfl⟩; exact (connectedComponentIn_subset _ _).trans hKV)
      ⟨_, x, hx, rfl⟩
  rw [hun] at A
  exact ⟨h, A.1.pos, P, A⟩

end MLC.Pw
