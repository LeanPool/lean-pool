/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

module

public import LeanPool.BurnsideX.Proof.Rank.BoundaryBoundsInterface
public import LeanPool.BurnsideX.Proof.Parameters
public import Mathlib.Algebra.Ring.Parity

/-!
# Rank: Interface

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The first twelve rank invariants, grouped as a proof interface. This is the
user-authorized exception allowing a Prop-valued structure in phase one.
The data and operations remain deferred; the proofs of these fields are Higher
obligations. In particular, the structure is not installed as a sorried instance. -/
structure RankCoreHypotheses (m n r : ℕ)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)) : Prop where
  /-- IH 1: the canonical words are precisely the representatives obtained. -/
  image : canonicalWords (m := m) n r = Set.range (rankCanonicalForm n r)
  /-- IH 2, excluding the raw-word initial index eliminated by the free-group encoding. -/
  nested : 0 < r → canonicalWords (m := m) n r ⊆ canonicalWords n (r - 1)
  /-- IH 3: inverse stability. -/
  rel_inv : ∀ x ∈ relators (m := m) n r, x⁻¹ ∈ relators n r
  /-- IH 3: cyclic-shift stability. -/
  rel_rotate : ∀ x ∈ relators (m := m) n r, ∀ k,
    FreeGroup.mk (x.toWord.rotate k) ∈ relators n r
  /-- IH 3: disjointness from earlier ranks. -/
  rel_disjoint : ∀ i < r, Disjoint (relators (m := m) n i) (relators n r)
  /-- IH 3: the rank-zero relator set. -/
  rel_zero : r = 0 → relators (m := m) n r = {1}
  /-- IH 3: positive-rank relators are powers of primitive cyclically reduced roots. -/
  rel_power : 0 < r → ∀ x ∈ relators (m := m) n r,
    ∃ a, IsPrimitive a ∧ FreeGroup.IsCyclicallyReduced a.toWord ∧ x = a ^ n
  /-- IH 4: no sufficiently long new power implies immediate canonicality. -/
  immediate : 0 < r → ∀ x ∈ canonicalWords (m := m) n (r - 1),
    ¬HasLargeRankPower n r (rankImmediateThreshold n : ℚ) x → x ∈ canonicalWords n r
  /-- Immediate canonicality for a word with bounded outer marks and
  the ordinary measure threshold on its counted interior marks. -/
  boundary_immediate : 0 < r → ∀ x ∈ canonicalWords (m := m) n (r - 1),
    RankPowerBoundaryBounds n r (rankImmediateThreshold n) x → x ∈ canonicalWords n r
  /-- IH 5: the same-rank clause includes the user-approved distinctness correction. -/
  smallCancellation : ∀ i, 1 ≤ i → i ≤ r → ∀ x y : FreeGroup (Fin m),
    x ^ n ∈ relators n i → y ^ n ∈ relators n r →
    ∀ c : List (Fin m × Bool), c <+: (x ^ n).toWord → c <+: (y ^ n).toWord →
    (i < r → c.length < 2 * y.toWord.length) ∧
    (i = r → x ≠ y → x.toWord.length ≤ y.toWord.length →
      c.length < min (16 * x.toWord.length) (2 * y.toWord.length))
  /-- IH 6: canonical words are fixed. -/
  fixed : ∀ x ∈ canonicalWords (m := m) n r, rankCanonicalForm n r x = x
  /-- IH 7: inversion compatibility. -/
  inv : ∀ x : FreeGroup (Fin m),
    rankCanonicalForm n r x⁻¹ = (rankCanonicalForm n r x)⁻¹
  /-- IH 8: equality of representatives is equality in the rank quotient. -/
  classify : ∀ x y : FreeGroup (Fin m),
    rankCanonicalForm n r x = rankCanonicalForm n r y ↔
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) x =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) y
  /-- IH 9: no nonempty subword of a canonical word dies in the rank quotient. -/
  subword_ne_one : ∀ A ∈ canonicalWords (m := m) n r, ∀ b : FreeGroup (Fin m),
    b ≠ 1 → b.toWord <:+: A.toWord →
    b ∉ Subgroup.normalClosure (⋃ i ≤ r, relators n i)
  /-- Corrected IH 10: the explicitly selected triangle realizes the product and
  is coherent with the explicitly selected preceding triangle. No assertion is
  made about arbitrary triples satisfying the standalone triangle predicate. -/
  triangle : ∀ A ∈ canonicalWords (m := m) n r, ∀ B ∈ canonicalWords n r,
    let (p, q, X, d₁, d₂, d₃) := triangles r A B
    TriangleRealizes n r A B p q X d₁ d₂ d₃ ∧
      (0 < r →
        let (p₀, q₀, X₀, e₁, e₂, e₃) := triangles (r - 1) A B
        X = X₀ ∧ p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
          (d₁ = e₁ → d₂ = e₂ → d₃ = e₃))
  /-- The rank-zero selected triangles are trivial, as required by the induction
  basis. The broad standalone triangle predicate is not claimed to imply this. -/
  triangle_zero : r = 0 → ∀ A B : FreeGroup (Fin m),
    let (_, _, _, d₁, d₂, d₃) := triangles r A B
    d₁ = 1 ∧ d₂ = 1 ∧ d₃ = 1
  /-- IH 11: extension and gluing along a primitive period. -/
  extend : ∀ a : FreeGroup (Fin m), IsPrimitive a →
    a ^ n ∉ (⋃ i ≤ r, relators n i) →
    ∀ L₁ R₁ L₂ R₂ : FreeGroup (Fin m),
      FreeGroup.IsReduced
        (L₁.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₁.toWord) →
      FreeGroup.IsReduced
        (L₂.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₂.toWord) →
      L₁ * a ^ 15 * R₁ ∈ canonicalWords n r →
      L₂ * a ^ 15 * R₂ ∈ canonicalWords n r →
      ∀ N, 15 ≤ N → L₁ * a ^ N * R₂ ∈ canonicalWords n r ∧
        FreeGroup.IsReduced
          (L₁.toWord ++ (List.replicate N a.toWord).flatten ++ R₂.toWord)
  /-- IH 12: canonicalization of a prefix is confined to a canonical triangle.
  Its original quantifiers are retained. Proving this for the corrected triangle
  predicate remains part of the Higher rank-construction obligation. -/
  prefix_triangle : ∀ A ∈ canonicalWords (m := m) n r, ∀ a : FreeGroup (Fin m),
    a.toWord <+: A.toWord → ∃ p d₁ d₃ : FreeGroup (Fin m),
      IsCanonicalTriangle n r d₁ 1 d₃ ∧
      a.toWord = p.toWord ++ d₁.toWord ∧
      (rankCanonicalForm n r a).toWord = p.toWord ++ d₃.toWord

/-- The complete rank interface adds IH 13 only after the first twelve laws are
available. The induction may use `RankCoreHypotheses` at the new rank without
assuming the power theorem it is currently proving. -/
structure RankHypotheses (m n r : ℕ)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)) : Prop extends
      RankCoreHypotheses m n r triangles where
  /-- IH 13: eventual periodic shape of canonical powers. -/
  powers : ∀ a : FreeGroup (Fin m),
    a ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r, relators n i) →
    ∃ K M₀ : ℕ, ∃ W Z b : FreeGroup (Fin m),
      (∀ M, M₀ ≤ M → (rankCanonicalForm n r (a ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord) ∧
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) a)
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) b)

/-- A rank invariant refers only to the triangle family through that rank.
Changing future choices therefore preserves the completed rank proof. -/
theorem RankHypotheses.congr_upto {m n r : ℕ}
    {f g : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hfg : ∀ i, i ≤ r → f i = g i) (h : RankHypotheses m n r f) :
    RankHypotheses m n r g := by
  refine { toRankCoreHypotheses := {
    image := h.image, nested := h.nested, rel_inv := h.rel_inv, rel_rotate := h.rel_rotate,
    rel_disjoint := h.rel_disjoint, rel_zero := h.rel_zero, rel_power := h.rel_power,
    immediate := h.immediate, boundary_immediate := h.boundary_immediate,
    smallCancellation := h.smallCancellation, fixed := h.fixed,
    inv := h.inv, classify := h.classify, subword_ne_one := h.subword_ne_one,
    triangle := ?_, triangle_zero := ?_, extend := h.extend,
    prefix_triangle := h.prefix_triangle }, powers := h.powers }
  · intro A hA B hB
    simpa only [hfg r le_rfl, hfg (r - 1) (Nat.sub_le r 1)] using h.triangle A hA B hB
  · intro hr A B
    simpa only [hfg r le_rfl] using h.triangle_zero hr A B

/-- A chosen triangle operation agreeing with the rank hypotheses whenever one exists. -/
noncomputable def selectedTriangles {m : ℕ} (n : ℕ) :
    ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) :=
  Classical.epsilon (fun triangles => ∀ r, RankHypotheses m n r triangles)

/-- Basic obligation: select a family from a proved existence statement. This is
only the choice-specification law; its full existence premise is a Higher theorem. -/
theorem selectedTriangles_spec (m n : ℕ)
    (hex : ∃ triangles, ∀ r, RankHypotheses m n r triangles) :
    ∀ r, RankHypotheses m n r (selectedTriangles n) := by
  exact Classical.epsilon_spec hex

/-- Basic obligation: the final form selects the unique eventual value of the
rank sequence. The premise gives a stabilization witness explicitly. -/
theorem canonicalForm_eq_rank_of_stable (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (x : FreeGroup (Fin m)) (s : ℕ)
    (hs : ∀ i, s ≤ i → rankCanonicalForm n i x = rankCanonicalForm n s x) :
    canonicalForm n x = rankCanonicalForm n s x := by
  classical
  have _ := And.intro hm (And.intro hn hbound)
  obtain ⟨t, ht⟩ := Classical.epsilon_spec
    (p := fun y => ∃ t : ℕ, ∀ i, t ≤ i → rankCanonicalForm n i x = y) ⟨_, s, hs⟩
  exact (ht (max s t) (Nat.le_max_right s t)).symm.trans (hs _ (Nat.le_max_left s t))

/-- A fractional power of measure greater than a threshold at least three
contains a literal cube of a cyclic cut of its period. This follows from the
two defining characterizations without implementing either predicate. -/
theorem IsCubeFree.not_hasLargeRankPower {m : ℕ} (n r : ℕ) (q : ℚ) (hq : 3 ≤ q)
    {x : FreeGroup (Fin m)} (hx : IsCubeFree x.toWord) :
    ¬HasLargeRankPower n r q x := by
  intro hlarge
  obtain ⟨a, ha, _, _, k, u, hperiod, hword, hlength⟩ :=
    (hasLargeRankPower_iff n r q x).mp hlarge
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hthree : (3 : ℚ) * (a.toWord.length : ℚ) < (u.length : ℚ) :=
    (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans_lt hlength
  have hcast : ((3 * a.toWord.length : ℕ) : ℚ) < (u.length : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hthree
  have hnat : 3 * a.toWord.length ≤ u.length :=
    ((Nat.cast_lt (α := ℚ)).mp hcast).le
  obtain ⟨P, Q, hcut, hup⟩ := exists_cyclic_cut_of_replicate_infix a.toWord u k hperiod
  have hcutlen : (Q ++ P).length = a.toWord.length := by
    simp only [hcut, List.length_append, Nat.add_comm]
  have hcubePrefix : (List.replicate 3 (Q ++ P)).flatten <+: u := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix (Q ++ P) (by omega : 3 ≤ k + 1 + 3))
      (hup.trans (flatten_replicate_prefix (Q ++ P) (by omega : k + 1 ≤ k + 1 + 3)))
    simpa only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, hcutlen] using hnat
  have hcutne : Q ++ P ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [hcutlen, List.length_nil] at hlen
    omega
  exact (isCubeFree_iff x.toWord).mp hx (Q ++ P) hcutne (hcubePrefix.isInfix.trans hword)

/-- The normal subgroup generated by the relators up to a rank increases with
the rank. This uses only the existing normal-closure construction. -/
theorem rankNormalClosure_mono {m n i j : ℕ} (hij : i ≤ j) :
    Subgroup.normalClosure (⋃ k ≤ i, relators (m := m) n k) ≤
      Subgroup.normalClosure (⋃ k ≤ j, relators n k) := by
  apply Subgroup.normalClosure_mono
  intro x hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hki, hxk⟩ := Set.mem_iUnion.mp hk
  exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hki.trans hij, hxk⟩⟩

end BurnsideX.Proof
