/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.FreshStripAbstract

/-!
# Proposition 6.15 for a prescribed strip order

Proposition 6.15 inserts into `J` a fresh convex strip of size `µ` with countably many disjoint
convex substrips, each of size `µ`.  `fid_615_arbitrary_strip` is that statement for `G = P.E` and
an
arbitrary strip; `infra_615_gap_transfer_arbitrary` is its form at a cut of `J` (Lemma 8.3 invokes
it
with a prescribed saturated strip `W`), and `infra_615_strip_enlargement` supplies the standard
enlargement `J ⊕ₗ (ℕ ×ₗ lvlOrder μ)`.
-/

@[expose] public section

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}


section Arbitrary

/-- **The `ω`-tower of a fresh strip.** The order-theoretic content of Proposition 6.15: an
  enlargement
`Jplus = range emb ⊔ strip` with a convex strip of size `μ` carrying countably many disjoint convex
substrips of size `μ` gives a `StripTower` over `emb` (stage `n` is `range emb ∪ V 0 ∪ … ∪ V
(n-1)`). -/
theorem infra_615_stripTower_of_strip {μ : Cardinal.{u}}
    (J : Type u) [LinearOrder J] (hJ : #J = μ)
    (Jplus : Type u) [LinearOrder Jplus] (emb : J ↪o Jplus)
    (strip : Set Jplus) (V : ℕ → Set Jplus)
    (hJplus : #Jplus = μ) (_hstrip : IsConvexRegion strip) (_hscard : #strip = μ)
    (hV : ∀ n, IsConvexRegion (V n) ∧ #(V n) = μ ∧ V n ⊆ strip)
    (hVd : Pairwise (Function.onFun Disjoint V))
    (_hcover : Set.range emb ∪ strip = Set.univ) (hdisj : Disjoint (Set.range emb) strip) :
    ∃ T : StripTower Jplus J μ, T.emb = emb ∧ ∀ n, T.X (n + 1) \ T.X n = V n := by
  classical
  have hVne : ∀ n, V n ∩ Set.range emb = ∅ := fun n =>
    Set.eq_empty_of_forall_notMem fun x hx =>
      Set.disjoint_left.mp hdisj hx.2 ((hV n).2.2 hx.1)
  have hside : ∀ {C : Set Jplus}, IsConvexRegion C → ∀ x, x ∉ C →
      (∀ a ∈ C, x < a) ∨ (∀ a ∈ C, a < x) := by
    intro C hC x hx
    by_contra h
    push Not at h
    obtain ⟨⟨a1, ha1, h1⟩, ⟨a2, ha2, h2⟩⟩ := h
    exact hx (hC a1 ha1 a2 ha2 x h1 h2)
  let Xs : ℕ → Set Jplus := fun n => Set.range emb ∪ ⋃ m, ⋃ (_ : m < n), V m
  have hX0 : ∀ n, Set.range emb ⊆ Xs n := fun n => Set.subset_union_left
  have hXV : ∀ n m, m < n → V m ⊆ Xs n := fun n m hm x hx =>
    Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm, hx⟩⟩)
  have hnot : ∀ n, ∀ x ∈ Xs n, x ∉ V n := by
    intro n x hx hxV
    rcases hx with hx | hx
    · exact Set.disjoint_left.mp hdisj hx ((hV n).2.2 hxV)
    · obtain ⟨m, hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hm, hx⟩ := Set.mem_iUnion.mp hx
      exact Set.disjoint_left.mp (hVd (Nat.ne_of_lt hm)) hx hxV
  have hdiff : ∀ n, Xs (n + 1) \ Xs n = V n := by
    intro n
    ext x
    constructor
    · rintro ⟨hx, hxn⟩
      rcases hx with hx | hx
      · exact (hxn (hX0 n hx)).elim
      · obtain ⟨m, hx⟩ := Set.mem_iUnion.mp hx
        obtain ⟨hm, hx⟩ := Set.mem_iUnion.mp hx
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
        · exact (hxn (hXV n m hm hx)).elim
        · exact hm ▸ hx
    · intro hx
      exact ⟨hXV (n + 1) n (Nat.lt_succ_self n) hx, fun h => hnot n x h hx⟩
  have hmono : ∀ n, Xs n ⊆ Xs (n + 1) := by
    intro n x hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · obtain ⟨m, hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hm, hx⟩ := Set.mem_iUnion.mp hx
      exact Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm.trans (Nat.lt_succ_self n), hx⟩⟩)
  have hrange : #(Set.range emb) = μ := by rw [mk_range_eq emb emb.injective, hJ]
  let T : StripTower Jplus J μ :=
    { X := Xs
      emb := emb
      mono := hmono
      base := fun j => hX0 0 ⟨j, rfl⟩
      card_base := hJ
      card := fun n => le_antisymm ((mk_set_le _).trans_eq hJplus)
        (hrange.symm.le.trans (mk_le_mk_of_subset (hX0 n)))
      fresh_cardX := fun n => by rw [hdiff n]; exact (hV n).2.1
      side := fun n x hx => by
        rw [hdiff n]
        exact hside (hV n).1 x (hnot n x hx) }
  exact ⟨T, rfl, hdiff⟩


/-- **Proposition 6.15 at the paper's strength** (`G = P.E`): insert into `J` an *arbitrary* fresh
convex strip of size `µ` with countably many disjoint convex substrips, each of size `µ`, and call
the result `A⁺ = P.E(J⁺)`.  No padding of the substrips is assumed: the paper's proof only uses that
`G(S ∪ V)` is a level object "because `|V| = µ`" (p. 49).  Then every same-level extension of `A =
P.E(J)`
embeds strongly into `A⁺` over `A`.  `J⁺` is `J ⊔ strip`, with `J` order-embedded by `emb` and the
strip a convex region disjoint from the image.  The proof is the `ω`-tower of
`infra_615_tower_exhaust`
(`FreshStripAbstract.lean`) over `X n = range emb ∪ V 0 ∪ … ∪ V (n-1)`, each stage realized in the
next
substrip by `infra_615_realize_in_substrip`: by model saturation of `G(S ∪ V)`, which is a level
object
"because `|V| = µ`", no placement lemma is needed. -/
theorem fid_615_arbitrary_strip (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra615Closed P)
    (J : Type u) [LinearOrder J] [Nonempty J] (hJ : #J = μ)
    (Jplus : Type u) [LinearOrder Jplus] [Nonempty Jplus] (emb : J ↪o Jplus)
    (strip : Set Jplus) (V : ℕ → Set Jplus)
    (hJplus : #Jplus = μ) (hstrip : IsConvexRegion strip) (hscard : #strip = μ)
    (hV : ∀ n, IsConvexRegion (V n) ∧ #(V n) = μ ∧ V n ⊆ strip)
    (hVd : Pairwise (Function.onFun Disjoint V))
    (hcover : Set.range emb ∪ strip = Set.univ) (hdisj : Disjoint (Set.range emb) strip) :
    ∀ (B : Model K.τ) (f : Language.Embedding K.τ (P.E.obj J).carrier B.carrier),
      K.Mem B → K.Strong f → Model.card B = μ →
      ∃ g : Language.Embedding K.τ B.carrier (P.E.obj Jplus).carrier,
        K.Strong g ∧ ∀ a, g (f a) = P.E.map emb a := by
  intro B f hB hf hcard
  obtain ⟨T, hT, -⟩ := infra_615_stripTower_of_strip J hJ Jplus emb strip V hJplus hstrip hscard
    hV hVd hcover hdisj
  subst hT
  exact infra_615_tower_exhaust P hμ T f hB hf hcard


/-- **Proposition 6.15 for the standard two-sided strip.** Every same-level strong extension of
`E(L ⊕ₗ R)` embeds into `E(MTop)` over the inclusion that keeps `L` on the left of the strip and `R`
on the right.  This is `fid_615_arbitrary_strip` for `MTop = L ⊕ₗ (ℕ ×ₗ lvlOrder μ) ⊕ₗ R`. -/
theorem infra_615_middle_exhaust {L R : Type u} [LinearOrder L] [Nonempty L] [LinearOrder R]
    [Nonempty R]
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra615Closed P)
    (h0 : #(L ⊕ₗ R) = μ)
    {B : Model K.τ}
    (f : Language.Embedding K.τ (P.E.obj (L ⊕ₗ R)).carrier B.carrier)
    (hB : K.Mem B) (hf : K.Strong f) (hcard : Model.card B = μ) :
    ∃ g : Language.Embedding K.τ B.carrier
        (P.E.obj (MTop (L := L) (R := R) μ)).carrier,
      K.Strong g ∧ ∀ a, g (f a) = P.E.map (baseInto (L := L) (R := R) μ) a := by
  have hμinf : ℵ₀ ≤ μ := P.aleph0_le hμ.1
  have : Nonempty (L ⊕ₗ R) := ⟨Sum.inlₗ (Classical.arbitrary L)⟩
  have : Nonempty (MTop (L := L) (R := R) μ) := ⟨Sum.inlₗ (Classical.arbitrary L)⟩
  refine (fid_615_arbitrary_strip P hμ (L ⊕ₗ R) h0 (MTop (L := L) (R := R) μ)
    (baseInto (L := L) (R := R) μ) (midStrip (L := L) (R := R) μ)
    (midV (L := L) (R := R) μ) (mtop_card hμinf h0) (midStrip_convex μ)
    (midStrip_card hμinf)
    (fun n => ⟨midV_convex μ n, midV_card hμinf n, midV_subset μ n⟩)
    (midV_disjoint μ) ?_ ?_ B f hB hf hcard)
  · ext x
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    rcases h : ofLex x with l | y
    · exact Or.inl ⟨Sum.inlₗ l, by rw [eq_inlₗ h]; rfl⟩
    · rcases h2 : ofLex y with p | r
      · exact Or.inr ⟨toLex (ofLex p), by
          rw [eq_inrₗ h, eq_inlₗ h2]; rfl⟩
      · exact Or.inl ⟨Sum.inrₗ r, by rw [eq_inrₗ h, eq_inrₗ h2]; rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨h, hh⟩
    rcases hz : ofLex z with l | r
    · rw [eq_inlₗ hz] at hh
      exact (Sum.Lex.inl_lt_inr _ _).ne' hh
    · rw [eq_inrₗ hz] at hh
      exact ((Sum.Lex.inr_lt_inr_iff).mpr (Sum.Lex.inl_lt_inr _ _)).ne hh

end Arbitrary

end AEC
