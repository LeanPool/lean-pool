/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.InducedSunEncodings.SunEqualize
public import LeanPool.InducedSunEncodings.SunCanonical

/-!
# One common center count for every induced sun

The input is an arbitrary formula of signed triples. Each original row
and its two tautologies have combined cost 20. The three blocks of the
padded formula therefore have cost 20r. The graph is precisely the host
of the padded formula, with the original path widths and real edge labels.

Copies are counted by the images of induced embeddings, forgetting the
ordering. Uniformity is proved for every possible witness of every image.
-/

@[expose] public section
namespace SunUniform
open SunFormula SunEqualize SunCanonical

variable {q r k : Nat}

/-! ## Summing three consecutive blocks without a nonemptiness assumption -/

theorem three_blocks (w : Fin (3 * r) → Nat) (d : Nat)
    (hw : ∀ j : Fin r, w (origIndex j) + w (tIndex j) + w (uIndex j) = d) :
    SunLength.tally w (List.finRange (3 * r)) = d * r := by
  have partialSum : ∀ n, n ≤ r →
      SunTraverse.offset w n + SunTraverse.offset w (r + n) +
        SunTraverse.offset w (2 * r + n) =
      SunTraverse.offset w r + SunTraverse.offset w (2 * r) + d * n := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [SunTraverse.offset]
    | succ n ih =>
      intro hn
      let j : Fin r := ⟨n, hn⟩
      have prev := ih (by omega)
      have ho : SunTraverse.offset w (n + 1) =
          SunTraverse.offset w n + w (origIndex j) :=
        SunTraverse.offset_succ w (origIndex j)
      have ht : SunTraverse.offset w (r + n + 1) =
          SunTraverse.offset w (r + n) + w (tIndex j) :=
        SunTraverse.offset_succ w (tIndex j)
      have hu : SunTraverse.offset w (2 * r + n + 1) =
          SunTraverse.offset w (2 * r + n) + w (uIndex j) :=
        SunTraverse.offset_succ w (uIndex j)
      have row := hw j
      change SunTraverse.offset w (n + 1) + SunTraverse.offset w (r + n + 1) +
        SunTraverse.offset w (2 * r + n + 1) =
        SunTraverse.offset w r + SunTraverse.offset w (2 * r) + d * (n + 1)
      rw [ho, ht, hu, Nat.mul_succ d n]
      omega
  have endSum := partialSum r (Nat.le_refl r)
  rw [show r + r = 2 * r by omega, show 2 * r + r = 3 * r by omega] at endSum
  rw [← SunLength.total_eq_tally, SunTraverse.total]
  omega

theorem cost_sum (F : Formula q r) (a : Assignment q) :
    SunLength.tally (fun j => SunLength.clauseCost a (padded F j))
      (List.finRange (3 * r)) = 20 * r :=
  three_blocks (fun j => SunLength.clauseCost a (padded F j)) 20 (padded_cost F a)

theorem padded_occurrences (F : Formula q r) (a : Assignment q)
    (hs : Satisfies (padded F) a) :
    SunLength.occurrences (padded F) a = q + 20 * r := by
  rw [SunLength.occurrences_local _ _ hs, cost_sum]

theorem padded_length (F : Formula q r) (a : Assignment q)
    (hs : Satisfies (padded F) a) :
    SunReduction.sunLength (padded F) a = 3 * q + 43 * r + 3 := by
  rw [SunLength.length_occurrences, padded_occurrences F a hs]
  omega

theorem model_length (F : Formula q r) (a : Assignment q) (hs : Satisfies F a) :
    SunReduction.sunLength (padded F) a = 3 * q + 43 * r + 3 :=
  padded_length F a ((satisfies_iff F a).mpr hs)

/-! ## All induced copies, including arbitrary orderings -/

/-- The vertex type of the host for the formula padded with both blocks of tautologies. -/
abbrev Host (F : Formula q r) := SunReduction.Node (padded F)
/-- Adjacency in the host for the formula padded with both blocks of tautologies. -/
abbrev adj (F : Formula q r) := SunReduction.adj (padded F)
/-- The common center count 3 * q + 43 * r + 3 of induced suns in the padded host. -/
abbrev centerCount (q r : Nat) := 3 * q + 43 * r + 3

theorem encode_induces (F : Formula q r) (a : Assignment q) (hs : Satisfies F a) :
    Induces (adj F) (centerCount q r) (SunReduction.encode (padded F) a) := by
  have hp := (satisfies_iff F a).mpr hs
  have h := SunReduction.sun_of_model (padded F) a hp
  rw [padded_length F a hp] at h
  exact (fixed_iff (padded F) _ _).mpr h

theorem all_bijection (F : Formula q r) :
    SunHost.InverseOn (Satisfies F) (SunImage (adj F))
      (SunReduction.encode (padded F)) (SunReduction.decode (padded F)) := by
  rw [← same_models F]
  exact canonical_bijection (padded F)

theorem image_models (F : Formula q r) (S : Host F → Prop) :
    SunImage (adj F) S ↔
      ∃ a, Satisfies F a ∧ SunReduction.encode (padded F) a = S := by
  constructor
  · intro h
    exact ⟨SunReduction.decode (padded F) S, (all_bijection F).backward S h⟩
  · rintro ⟨a, ha, rfl⟩
    exact ((all_bijection F).forward a ha).1

theorem uniform_iff (F : Formula q r) (S : Host F → Prop) :
    SunImage (adj F) S ↔ Induces (adj F) (centerCount q r) S := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := (image_models F S).mp h
    exact encode_induces F a ha
  · exact fun h => ⟨_, h⟩

theorem center_count (F : Formula q r) {S : Host F → Prop}
    (h : Induces (adj F) k S) : k = 3 * q + 43 * r + 3 :=
  length_unique h ((uniform_iff F S).mp ⟨k, h⟩)

theorem induces_models (F : Formula q r) (k : Nat) (S : Host F → Prop) :
    Induces (adj F) k S ↔ k = 3 * q + 43 * r + 3 ∧
      ∃ a, Satisfies F a ∧ SunReduction.encode (padded F) a = S := by
  constructor
  · intro h
    exact ⟨center_count F h, (image_models F S).mp ⟨k, h⟩⟩
  · rintro ⟨rfl, a, ha, rfl⟩
    exact encode_induces F a ha

/-- An external statement using just a simple graph relation, two banks
    of indices, an injection reflecting adjacency, and its unordered image. -/
theorem fin_embedding_iff (F : Formula q r) (k : Nat) (S : Host F → Prop) :
    (3 ≤ k ∧ ∃ f : (Fin k ⊕ Fin k) → Host F,
      (∀ x y, f x = f y → x = y) ∧
      (∀ x y, adj F (f x) (f y) ↔ SunCanonical.Adj x y) ∧
      (∀ v, S v ↔ ∃ x, f x = v)) ↔
    k = 3 * q + 43 * r + 3 ∧ ∃ a, Satisfies F a ∧ SunReduction.encode (padded F) a = S := by
  rw [← induces_models F k S]
  constructor
  · rintro ⟨hk, f, inj, edges, cover⟩
    exact ⟨hk, f, ⟨inj, edges⟩, funext fun v => propext (cover v)⟩
  · rintro ⟨hk, f, hf, rfl⟩
    exact ⟨hk, f, hf.inj, hf.adj_iff, fun _ => Iff.rfl⟩

theorem embedding_size (F : Formula q r) (hk : 3 ≤ k)
    (f : (Fin k ⊕ Fin k) → Host F) (hf : Embedding (adj F) f) :
    k = 3 * q + 43 * r + 3 :=
  center_count F (S := image f) ⟨hk, f, hf, rfl⟩

theorem ordered_size (F : Formula q r) (c t : Fin k → Host F)
    (h : SunCycle.Sun (adj F) c t) : k = 3 * q + 43 * r + 3 :=
  center_count F (S := SunHost.support c t)
    ((fixed_iff (padded F) k _).mpr ⟨c, t, h, rfl⟩)

theorem isSun_iff (F : Formula q r) (S : Host F → Prop) :
    SunReduction.IsSun (padded F) S ↔ Induces (adj F) (centerCount q r) S :=
  (canonical_iff (padded F) S).symm.trans (uniform_iff F S)

theorem exists_embedding_iff (F : Formula q r) (k : Nat) :
    (3 ≤ k ∧ ∃ f : (Fin k ⊕ Fin k) → Host F, Embedding (adj F) f) ↔
      k = 3 * q + 43 * r + 3 ∧ ∃ a, Satisfies F a := by
  constructor
  · rintro ⟨hk, f, hf⟩
    have h : Induces (adj F) k (image f) := ⟨hk, f, hf, rfl⟩
    obtain ⟨eq, a, ha, _⟩ := (induces_models F k (image f)).mp h
    exact ⟨eq, a, ha⟩
  · rintro ⟨rfl, a, ha⟩
    obtain ⟨hk, f, hf, _⟩ := encode_induces F a ha
    exact ⟨hk, f, hf⟩

theorem no_sun_iff (F : Formula q r) :
    (∀ S, ¬ SunImage (adj F) S) ↔ ∀ a, ¬ Satisfies F a := by
  constructor
  · intro h a ha
    exact h _ ((all_bijection F).forward a ha).1
  · intro h S hs
    exact h _ ((all_bijection F).backward S hs).1

theorem empty_case (F : Formula 0 0) :
    ∃ S, Induces (adj F) 3 S ∧ ∀ T, SunImage (adj F) T → T = S :=
  empty_instance (padded F)

/-- The two roles are recovered just from membership in the image and
    the host clique. No role labels need to be included with a copy. -/
theorem role_counts (F : Formula q r) (S : Host F → Prop) (h : SunImage (adj F) S) :
    SunHost.HasCount (fun v => S v ∧ SunHost.InClique v) (3 * q + 43 * r + 3) ∧
    SunHost.HasCount (fun v => S v ∧ ¬ SunHost.InClique v) (3 * q + 43 * r + 3) ∧
    SunHost.HasCount S (6 * q + 86 * r + 6) := by
  have fixed := (uniform_iff F S).mp h
  obtain ⟨c, t, wit, eq⟩ := (fixed_iff (padded F) (centerCount q r) S).mp fixed
  refine ⟨⟨c, wit.centers, ?_⟩, ⟨t, wit.tips, ?_⟩, ?_⟩
  · intro v
    rw [eq]
    exact (SunHost.center_role (SunReduction.capacity (padded F))
      (SunReduction.matching (padded F)) wit v).symm
  · intro v
    rw [eq]
    exact (SunHost.tip_role (SunReduction.capacity (padded F))
      (SunReduction.matching (padded F)) wit v).symm
  · rw [show 6 * q + 86 * r + 6 = 2 * (3 * q + 43 * r + 3) by omega]
    exact image_count fixed

/-! ## Bijection and all length-specific counts -/

theorem fixed_bijection (F : Formula q r) :
    SunHost.InverseOn (Satisfies F) (Induces (adj F) (centerCount q r))
      (SunReduction.encode (padded F)) (SunReduction.decode (padded F)) := by
  have eq : SunImage (adj F) = Induces (adj F) (centerCount q r) :=
    funext fun S => propext (uniform_iff F S)
  rw [← eq]
  exact all_bijection F

theorem count_iff (F : Formula q r) (n : Nat) :
    SunHost.HasCount (Satisfies F) n ↔
      SunHost.HasCount (Induces (adj F) (3 * q + 43 * r + 3)) n :=
  (fixed_bijection F).count_iff n

theorem count_other (F : Formula q r) (k : Nat) (hne : k ≠ centerCount q r) :
    SunHost.HasCount (Induces (adj F) k) 0 := by
  refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro S
    constructor
    · intro h
      exact False.elim (hne (center_count F h))
    · rintro ⟨i, _⟩
      exact Fin.elim0 i

theorem spectrum (F : Formula q r) :
    ∃ n, n ≤ 2 ^ q ∧ SunHost.HasCount (Satisfies F) n ∧
      SunHost.HasCount (SunImage (adj F)) n ∧
      ∀ k, SunHost.HasCount (Induces (adj F) k) (if k = 3 * q + 43 * r + 3 then n else 0) := by
  obtain ⟨n, hn, hm, _⟩ := SunReduction.common_count F
  refine ⟨n, hn, hm, ((all_bijection F).count_iff n).mp hm, ?_⟩
  intro k
  by_cases he : k = 3 * q + 43 * r + 3
  · rw [ite_eq_left he, he]
    exact (count_iff F n).mp hm
  · rw [ite_eq_right he]
    exact count_other F k he

theorem host_size (F : Formula q r) :
    SunHost.HasCount (fun _ : Host F => True) (11 * q + 228 * r + 6) := by
  rw [show 11 * q + 228 * r + 6 = 11 * q + 76 * (3 * r) + 6 by omega]
  exact host_count (padded F)

/-- The graph, size, bijection and counting properties of the uniform reduction for F. -/
structure UniformReduction (F : Formula q r) : Prop where
  /-- Adjacency in the padded host is symmetric and irreflexive. -/
  simple : Simple (adj F)
  /-- The padded host is weakly chordal. -/
  weaklyChordal : SunWeak.WeaklyChordal (adj F)
  /-- The padded host has exactly 11 * q + 228 * r + 6 vertices. -/
  vertices : SunHost.HasCount (fun _ : Host F => True) (11 * q + 228 * r + 6)
  /-- Every model of F yields a sun with 3 * q + 43 * r + 3 centers in the padded host. -/
  length : ∀ a, Satisfies F a → SunReduction.sunLength (padded F) a = 3 * q + 43 * r + 3
  /-- Every induced sun in the padded host has exactly 3 * q + 43 * r + 3 centers. -/
  onlySize : ∀ k S, Induces (adj F) k S → k = 3 * q + 43 * r + 3
  /-- A set is a sun image exactly when it induces a sun of the prescribed center count. -/
  allCopies : ∀ S, SunImage (adj F) S ↔ Induces (adj F) (3 * q + 43 * r + 3) S
  /-- Encoding and decoding are inverse on models of F and sun images of the prescribed size. -/
  bijection : SunHost.InverseOn (Satisfies F) (Induces (adj F) (3 * q + 43 * r + 3))
    (SunReduction.encode (padded F)) (SunReduction.decode (padded F))
  /-- Models and sun images have equal counts at most 2 ^ q, with no suns of other sizes. -/
  counts : ∃ n, n ≤ 2 ^ q ∧ SunHost.HasCount (Satisfies F) n ∧
    SunHost.HasCount (SunImage (adj F)) n ∧
    ∀ k, SunHost.HasCount (Induces (adj F) k) (if k = 3 * q + 43 * r + 3 then n else 0)

theorem reduction (F : Formula q r) : UniformReduction F :=
  ⟨host_simple (padded F), SunReduction.weakly_chordal (padded F), host_size F,
    model_length F, fun _ _ h => center_count F h, uniform_iff F, fixed_bijection F,
    spectrum F⟩

end SunUniform
end
