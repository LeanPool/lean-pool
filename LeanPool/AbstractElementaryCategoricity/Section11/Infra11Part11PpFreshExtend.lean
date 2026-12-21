/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbFreshStack

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:731-734
- step: Extending pieces along the chain makes the whole tuple jointly fresh over X.
- excerpt: aec.tex 4462 "The assertion just proved puts each new coordinate in a complementary
  piece over the preceding system. Extending pieces along the chain makes the whole tuple jointly
  fresh over X."
- note: route: `infra_11_10_tb_fresh_stack` stacks the two piece extensions (pieces of `X` in `V`
  with extra `C`, pieces of `V` in `V'` with extra `C'`) into one over `X` with extra `kg '' C ∪
  C'`; the old coordinates go to `kg '' C`, the new one lies in `C'`; distinctness: `kg` is
  injective at each vertex (an embedding) and `kg '' C` is disjoint from `C'`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_11_pp_fresh_extend {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X V V' : GeometricSystem K n L} (g : GeometricArrow K X V)
    (kg : GeometricArrow K V V') (gc : GeometricArrow K X V')
    (hgc : ∀ t, (kg.onVertex t).comp (g.onVertex t) = gc.onVertex t)
    (k : ℕ) (labs : Fin (k + 1) → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
    (c : ∀ i : Fin k, (V.vertex (labs i.castSucc)).carrier)
    (d : (V'.vertex (labs (Fin.last k))).carrier)
    (hc : JointlyFreshIndexed g (fun i : Fin k => labs i.castSucc) (fun i => hlabs i.castSucc) c)
    (hd : JointlyFreshIndexed kg (fun _ : PUnit.{u+1} => labs (Fin.last k))
      (fun _ => hlabs (Fin.last k)) (fun _ => d)) :
    JointlyFreshIndexed gc labs hlabs
      (Fin.lastCases (motive := fun i => (V'.vertex (labs i)).carrier) d
        (fun i => kg.onVertex (labs i.castSucc) (c i))) := by
  obtain ⟨⟨C, hC1, hC2, hC3⟩, hcinj⟩ := hc
  obtain ⟨⟨C', hD1, hD2, hD3⟩, -⟩ := hd
  have h1 : IsPieceExtension g C := fun s hs => ⟨hC1 s hs, hC2 s hs⟩
  have h2 : IsPieceExtension kg C' := fun s hs => ⟨hD1 s hs, hD2 s hs⟩
  obtain ⟨hst, hdisj⟩ := infra_11_10_tb_fresh_stack g kg gc hgc C C' h1 h2
  -- membership travels along an equality of sigma pairs
  have key : ∀ {p q : Σ t : Finset (Fin n), (V'.vertex t).carrier} (_h : p = q)
      (P : ∀ t, Set ((V'.vertex t).carrier)), p.2 ∈ P p.1 → q.2 ∈ P q.1 := by
    intro p q h P hp; subst h; exact hp
  have key2 : ∀ (p q : Σ t : Finset (Fin n), (V.vertex t).carrier),
      (⟨p.1, kg.onVertex p.1 p.2⟩ : Σ t : Finset (Fin n), (V'.vertex t).carrier) =
        ⟨q.1, kg.onVertex q.1 q.2⟩ → p = q := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    rw [heq_iff_eq] at h2
    exact Sigma.ext rfl (heq_of_eq ((kg.onVertex _).injective h2))
  have hlast : ∀ j : Fin k,
      (⟨labs (Fin.last k), d⟩ : Σ t : Finset (Fin n), (V'.vertex t).carrier) ≠
        ⟨labs j.castSucc, kg.onVertex (labs j.castSucc) (c j)⟩ := by
    intro j h
    have hm := key h (fun t => {x | ∃ ht : t ∈ L, x ∈ C' t ht}) ⟨hlabs _, hD3 PUnit.unit⟩
    obtain ⟨ht, hx⟩ := hm
    exact Set.disjoint_left.mp (hdisj _ ht) ⟨c j, hC3 j, rfl⟩ hx
  refine ⟨⟨fun s hs => kg.onVertex s '' C s hs ∪ C' s hs, fun s hs => (hst s hs).1,
    fun s hs => (hst s hs).2, ?_⟩, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact Or.inr (hD3 PUnit.unit)
    | cast j => simp only [Fin.lastCases_castSucc]; exact Or.inl ⟨c j, hC3 j, rfl⟩
  · intro i j h
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h (hlast j)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h.symm (hlast i)
      | cast j =>
        simp only [Fin.lastCases_castSucc] at h
        exact congrArg Fin.castSucc (hcinj (key2 ⟨_, c i⟩ ⟨_, c j⟩ h))

end
end AEC
