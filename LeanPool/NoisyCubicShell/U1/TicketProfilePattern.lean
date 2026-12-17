/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.TicketProfileDisintegration
public import LeanPool.NoisyCubicShell.U1.TicketBasisSelection

/-! # Ticket Profile Pattern -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

variable {T L F V : Type*} [Fintype T] [DecidableEq T] [DecidableEq L] [Field F]
  [AddCommGroup V] [Module F V]

/-- Two chronological words with the same revealed low directions have the same mask. -/
theorem sameProfile_samePattern (v : T → V) (h : V) (pre pre' q q' : List T)
    (hp : pre.map v = pre'.map v) (hq : q.map v = q'.map v) (bits : List Bool) :
    q ∈ dependentSuffixes (dependentTicket (F := F) v h) pre bits ↔
      q' ∈ dependentSuffixes (dependentTicket (F := F) v h) pre' bits :=
  by
  have hs (a b : List T) (e : a.map v = b.map v) :
    markedTicketSpan (F := F) v h a = markedTicketSpan (F := F) v h b :=
    by
    unfold markedTicketSpan ticketSpan
    congr 2
    ext x
    change (∃ t ∈ a, v t = x) ↔ (∃ t ∈ b, v t = x)
    simpa only [List.mem_map] using (show x ∈ a.map v ↔ x ∈ b.map v by rw [e])
  induction bits generalizing pre pre' q q' with
  | nil =>
    simp only [mem_dependentSuffixes_nil]
    simpa only [List.map_eq_nil_iff] using
      (show List.map v q = [] ↔ List.map v q' = [] by rw [hq])
  | cons b bs ih =>
    cases q with
    | nil =>
      have hq' : q' = [] := by simpa using hq.symm
      subst q'
      simp [mem_dependentSuffixes_cons]
    | cons t tail =>
      cases q' with
      | nil => simp at hq
      | cons t' tail' =>
        have he := List.cons.inj hq
        have hd : dependentTicket (F := F) v h pre t = dependentTicket (F := F) v h pre' t' :=
          by
          rw [Bool.eq_iff_iff, dependentTicket_eq_true, dependentTicket_eq_true,
            hs pre pre' hp, he.1]
        have hr :=
          ih (pre ++ [t]) (pre' ++ [t']) tail tail' (by simp [List.map_append, hp, he.1]) he.2
        simp [mem_dependentSuffixes_cons, hd, hr]

/-- Original ticket words admitted by the given chronological low dependence mask. -/
def ticketMaskWords (v : T → V) (h : V) (bits : List Bool) : Finset (Fin bits.length → T) :=
  by
  classical
    exact
    univ.filter
      (fun x => List.ofFn x ∈ dependentSuffixes (dependentTicket (F := F) v h) [] bits)

/-- A bound on the integer count of chronological words, without conditioning on
the uniformity of low profile fibers. -/
theorem ticketMaskWords_card_le (v : T → V) (h : V) (bits : List Bool) (D : ℝ) (hD : 0 ≤ D)
    (hcap :
      ∀ pre,
        pre.length < bits.length →
          ((univ.filter (fun t => dependentTicket (F := F) v h pre t = true)).card : ℝ) ≤
            D * (Fintype.card T : ℝ)) :
    ((ticketMaskWords (F := F) v h bits).card : ℝ) ≤
      (Fintype.card T : ℝ) ^ bits.length * D ^ bits.count true :=
  by
  classical
  have hcard :
    (ticketMaskWords (F := F) v h bits).card ≤
      (dependentSuffixes (dependentTicket (F := F) v h) [] bits).card :=
    by
    let f :
      ↥(ticketMaskWords (F := F) v h bits) →
        ↥(dependentSuffixes (dependentTicket (F := F) v h) [] bits) :=
      fun x => ⟨List.ofFn x.val, (mem_filter.mp x.property).2⟩
    have hinj : Function.Injective f := fun _ _ e =>
      Subtype.ext (List.ofFn_injective (congrArg Subtype.val e))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  exact
    (show
          ((ticketMaskWords (F := F) v h bits).card : ℝ) ≤
            ((dependentSuffixes (dependentTicket (F := F) v h) [] bits).card : ℝ)
          by exact_mod_cast hcard).trans
      (dependentSuffixes_bounded_card_le _ D hD bits.length hcap [] bits (by simp))

/-- True high equation restricted to one observed chronological low mask. -/
def ticketMaskSolutions (v : T → V) (s : T → F) (h : V) (bits : List Bool) :
    Finset (Fin bits.length → T) := by
  classical
    exact (ticketMaskWords (F := F) v h bits).filter (fun x => (∑ i, s (x i) • v (x i)) = h)

/-- Integrate the basis-fiber bound over the actual low ticket distribution, for a
given chronological mask. The exponent is the ordinary (unmarked) low rank;
the target contributes one initial rank only when it is nonzero. -/
theorem ticketMaskHigh_count (p : T → L) (v₀ : L → V) (s : T → F) (h : V) (bits : List Bool)
    (hs : ∀ q : L, Set.InjOn s (↑(profileTicketFiber p q))) (P : ℝ) (hP : 0 ≤ P)
    (hAtom :
      ∀ q : L,
        (profileTicketFiber p q).Nonempty → (1 : ℝ) / ((profileTicketFiber p q).card : ℝ) ≤ P)
    (r : ℕ) (hr : r + bits.count true = bits.length + if h = 0 then 0 else 1) :
    ((ticketMaskSolutions (v₀ ∘ p) s h bits).card : ℝ) ≤
      P ^ r * ((ticketMaskWords (F := F) (v₀ ∘ p) h bits).card : ℝ) :=
  by
  classical
  let v := v₀ ∘ p
  let Q : (Fin bits.length → T) → (Fin bits.length → L) := fun x i => p (x i)
  let A := ticketMaskSolutions v s h bits
  let B := ticketMaskWords (F := F) v h bits
  have hab : A ⊆ B := filter_subset _ _
  apply card_le_profile_fraction Q A B (P ^ r) (by positivity) ((image_mono Q) hab)
  intro l hl
  obtain ⟨x, hx, hxl⟩ := mem_image.mp hl
  have hxb : x ∈ B := hab hx
  have hxe : (∑ i, s (x i) • v (x i)) = h := (mem_filter.mp hx).2
  have hxm : List.ofFn x ∈ dependentSuffixes (dependentTicket (F := F) v h) [] bits :=
    (mem_filter.mp hxb).2
  have htarget := target_mem_ticketSpan_ofFn (F := F) v x (fun i => s (x i)) h hxe
  have hRank := viableTicketPattern_rank (F := F) v h _ bits hxm htarget
  rw [List.length_ofFn, ticketSpan_ofFn] at hRank
  have he (i : Fin bits.length) : v (x i) = v₀ (l i) := congrArg v₀ (congrFun hxl i)
  have hFun : (fun i : Fin bits.length => v (x i)) = fun i => v₀ (l i) := funext he
  rw [hFun] at hRank
  obtain ⟨b, hbi, hbc⟩ := exists_basis_tickets (F := F) (fun i => v₀ (l i))
  have hbr : b.card = r := by omega
  have hY : B.filter (fun y => Q y = l) = wordsOfProfile p l :=
    by
    ext y
    simp only [mem_filter, wordsOfProfile, mem_univ, true_and]
    refine ⟨fun hy => hy.2, fun hy => ⟨?_, hy⟩⟩
    have hmaps : (List.ofFn x).map v = (List.ofFn y).map v :=
      by
      rw [List.map_ofFn, List.map_ofFn]
      congr 1
      funext i
      exact (he i).trans (congrArg v₀ (congrFun hy i)).symm
    exact
      mem_filter.mpr
        ⟨mem_univ _, (sameProfile_samePattern (F := F) v h [] [] _ _ rfl hmaps bits).mp hxm⟩
  rw [hY, ← hbr]
  refine
    profileHighCount_le p s (fun i => v₀ (l i)) l h _ (fun y hy => ⟨(mem_filter.mp hy).2, ?_⟩)
      hs ?_ b hbi P hP ?_
  · have hh := (mem_filter.mp (mem_filter.mp hy).1).2
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans hh
    exact congrArg (s (y i) • ·) (congrArg v₀ (congrFun (mem_filter.mp hy).2 i)).symm
  · exact ⟨x, mem_filter.mpr ⟨mem_univ _, hxl⟩⟩
  · intro i _
    exact hAtom (l i) ⟨x i, mem_filter.mpr ⟨mem_univ _, congrFun hxl i⟩⟩

end
end U1.Chi
