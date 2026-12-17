/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import LeanPool.OhbaNRW.Step

/-!
# Ohba's conjecture (Noel–Reed–Wu 2015)

* `OhbaNRW.ohba_core`: a complete multipartite graph with at most `k` parts and at most `2k+1`
  vertices is `k`-choosable.
* `OhbaNRW.ohba`: a `k`-colourable graph on at most `2k+1` vertices is `k`-choosable.
* `OhbaNRW.ohba_chromaticNumber`: `ch(G) ≤ χ(G)` when `|V(G)| ≤ 2χ(G)+1`.
* `OhbaNRW.colorable_of_choosableWith`: `χ(G) ≤ ch(G)` (with `Fin k` colours).
-/

@[expose] public section

open Finset

namespace OhbaNRW

variable {V C : Type*}

/-- **Ohba's statement for complete multipartite graphs.** -/
theorem ohba_core [Nonempty C] (p : V → ℕ) (S : Finset V)
    (L : V → Finset C) (k : ℕ) (hp : numParts p S ≤ k) (hS : #S ≤ 2 * k + 1)
    (hL : ∀ v ∈ S, k ≤ #(L v)) : Colourable p S L := by
  classical
  exact ohba_core_of_step (fun p S L k => colourable_of_exact p S L k) _ p S L k rfl hp hS hL

/-- **Ohba's conjecture (Noel–Reed–Wu).** A `k`-colourable graph on at most `2k+1` vertices is
`k`-choosable, for lists over any colour type. -/
theorem ohba [Fintype V] {G : SimpleGraph V} {k : ℕ} (hG : G.Colorable k)
    (hV : Fintype.card V ≤ 2 * k + 1) (C : Type*) : ChoosableWith G C k := by
  classical
  intro L hL
  obtain ⟨c⟩ := hG
  rcases isEmpty_or_nonempty C with hC | hC
  · by_cases hVe : IsEmpty V
    · exact ⟨SimpleGraph.Coloring.mk (fun v => isEmptyElim v) (fun {v} => isEmptyElim v),
        fun v => isEmptyElim v⟩
    · exfalso
      obtain ⟨v⟩ := not_isEmpty_iff.1 hVe
      have h1 := hL v
      rw [Finset.eq_empty_of_isEmpty (L v), card_empty, Nat.le_zero] at h1
      subst h1
      exact (c v).elim0
  · have hp : numParts (fun v => ((c v : Fin k) : ℕ)) univ ≤ k := by
      unfold numParts
      calc #(univ.image fun v => ((c v : Fin k) : ℕ)) ≤ #(range k) :=
            card_le_card (fun x hx => by
              obtain ⟨v, -, rfl⟩ := mem_image.1 hx
              exact mem_range.2 (c v).isLt)
        _ = k := card_range k
    obtain ⟨f, hf1, hf2⟩ := ohba_core (fun v => ((c v : Fin k) : ℕ)) univ L k hp
      (by rwa [card_univ]) (fun v _ => hL v)
    refine ⟨SimpleGraph.Coloring.mk f ?_, fun v => hf1 v (mem_univ v)⟩
    intro u v huv
    apply hf2 u (mem_univ _) v (mem_univ _)
    intro h
    exact c.valid huv (Fin.ext h)

/-- **Ohba's conjecture, chromatic-number form.** If `|V(G)| ≤ 2χ(G)+1` then `G` is
`χ(G)`-choosable. -/
theorem ohba_chromaticNumber [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V ≤ 2 * G.chromaticNumber.toNat + 1) (C : Type*) :
    ChoosableWith G C G.chromaticNumber.toNat :=
  ohba (G.colorable_chromaticNumber_of_fintype) hV C

/-- `k`-choosability with `k` colours available gives a `k`-colouring (`χ ≤ ch`). -/
theorem colorable_of_choosableWith {G : SimpleGraph V} {k : ℕ}
    (h : ChoosableWith G (Fin k) k) : G.Colorable k := by
  obtain ⟨c, -⟩ := h (fun _ => univ) (fun _ => by simp)
  exact ⟨c⟩

/-- `ch(G) = χ(G)` for `|V(G)| ≤ 2χ(G)+1`: `G` is `χ(G)`-choosable over every colour type, and
no `k < χ(G)` works. -/
theorem ohba_chromatic_choosable [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V ≤ 2 * G.chromaticNumber.toNat + 1) :
    (∀ C : Type*, ChoosableWith G C G.chromaticNumber.toNat) ∧
      ∀ k, ChoosableWith G (Fin k) k → G.chromaticNumber.toNat ≤ k := by
  refine ⟨ohba_chromaticNumber G hV, fun k hk => ?_⟩
  have h1 := (colorable_of_choosableWith hk).chromaticNumber_le
  have h2 : G.chromaticNumber ≠ ⊤ := (SimpleGraph.chromaticNumber_ne_top_iff_exists).2 ⟨k,
    colorable_of_choosableWith hk⟩
  rw [← ENat.natCast_toNat h2] at h1
  exact_mod_cast h1

end OhbaNRW
