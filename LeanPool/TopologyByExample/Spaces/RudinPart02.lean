/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.RudinPart01
public import LeanPool.TopologyByExample.Theorems.DiscreteFamilies
public import LeanPool.TopologyByExample.Theorems.DowkerInterval
public import LeanPool.TopologyByExample.Theorems.Paracompactness

/-!
# Rudin's Dowker and related spaces (part 2)

Consolidated module combining the following components:
- `RudinCone`: Rudin's downward cone lemma
- `RudinNotCountablyParacompact`: Rudin's space is not countably paracompact
- `RudinRecurrentIndex`: Recurrent cofinal indices
- `RudinLowCofinality`: Simultaneous bounds for the low-cofinality coordinates
- `RudinMixedLimit`: Simultaneous limits of paired coordinate chains
- `RudinPairChain`: Recursion of paired witnesses below an ambient endpoint
- `RudinSeparationCone`: Separation cones below endpoints of uncountable cofinality
- `RudinCellBounds`: Coordinate suprema and clopen coordinate cuts
- `RudinCellRefinement`: Local disjoint refinements for Rudin's space
- `RudinOpenPartitions`: Open partitions and countable common refinements
- `RudinPartitionSequence`: Refinement through the countable ordinals
- `RudinCollectionwiseNormal`: Collectionwise normality and the Dowker property

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## Rudin's downward cone lemma -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- An open set containing a strict tail cone at one stratum contains a cone
at the preceding stratum. -/
theorem exists_cone_below {n : ℕ} (hn : 1 ≤ n) {U : Set Space} (hU : IsOpen U)
    {f : Space} (hf : f ∈ stratum (n + 1))
    (hcone : ∀ x ∈ stratum (n + 1), TailLT (n + 1) f.coord x.coord → x ∈ U) :
    ∃ g ∈ stratum n, ∀ x ∈ stratum n, TailLT n g.coord x.coord → x ∈ U := by
  classical
  by_contra! h
  let S : Set Space := stratum n \ U
  have hcofinal : ∀ g ∈ stratum n, ∃ x ∈ S, TailLT n g.coord x.coord := by
    intro g hg
    obtain ⟨x, hx, hgx, hxU⟩ := h g hg
    exact ⟨x, ⟨hx, hxU⟩, hgx⟩
  let lower : Ambient := Function.update f.coord n (zero n)
  have hlower : ∀ k, n ≤ k → lower k < top k := by
    intro k hk
    by_cases hkn : k = n
    · subst k
      simpa only [lower, Function.update_self, zero, top, ← ordinal_lt_ordinal,
        ordinal_coordinate] using Ordinal.omega_pos (n + 1)
    · simpa only [lower, Function.update_of_ne hkn] using hf.2 k (by omega)
  obtain ⟨c, hclower, hcstrict⟩ := exists_strict_tail_chain hn (S := S)
    (fun _ hx ↦ hx.1) hcofinal lower hlower
  obtain ⟨x, hx, hxord, hxcl⟩ := exists_strict_tail_chain_limit
    (fun a ↦ (c a).val) (fun a ↦ (c a).property.1) hcstrict
  have hfx : TailLT (n + 1) f.coord x.coord := by
    intro k hk
    let a : Index n := Classical.choice inferInstance
    have hfl : f.coord k < (c a).val.coord k := by
      simpa only [lower, Function.update_of_ne (show k ≠ n by omega)] using
        hclower a k (by omega)
    apply hfl.trans_le
    apply ordinal_le_ordinal.1
    rw [hxord]
    exact Ordinal.le_iSup (fun a ↦ ordinal ((c a).val.coord k)) a
  have hxU : x ∈ U := hcone x hx hfx
  have hxnotU : x ∈ Uᶜ := (closure_minimal (by
    rintro _ ⟨a, rfl⟩
    exact (c a).property.2) hU.isClosed_compl) hxcl
  exact hxnotU hxU

/-- Finitely many applications of the cone lemma descend to the first stratum. -/
theorem exists_cone_at_one {U : Set Space} (hU : IsOpen U) (m : ℕ)
    (hcone : ∃ f ∈ stratum (m + 1),
      ∀ x ∈ stratum (m + 1), TailLT (m + 1) f.coord x.coord → x ∈ U) :
    ∃ f ∈ stratum 1, ∀ x ∈ stratum 1, TailLT 1 f.coord x.coord → x ∈ U := by
  induction m with
  | zero => exact hcone
  | succ m ih =>
    obtain ⟨f, hf, hfc⟩ := hcone
    exact ih (exists_cone_below (by omega : 1 ≤ m + 1) hU hf hfc)

/-- An open neighbourhood of a closed tail contains a cone in the first stratum. -/
theorem exists_cone_of_closedTail {U : Set Space} (hU : IsOpen U) (n : ℕ)
    (hDU : closedTail n ⊆ U) :
    ∃ f ∈ stratum 1, ∀ x ∈ stratum 1, TailLT 1 f.coord x.coord → x ∈ U := by
  apply exists_cone_at_one hU n
  obtain ⟨f, hf⟩ := stratum_nonempty (by omega : 1 ≤ n + 1)
  exact ⟨f, hf, fun x hx _ ↦ hDU (stratum_succ_subset_closedTail n hx)⟩

end TopologyByExample.RudinDowker
end

/-! ## Rudin's space is not countably paracompact -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- Any sequence of open neighbourhoods of Rudin's decreasing closed tails has
nonempty intersection. -/
theorem iInter_open_closedTail_nonempty (U : ℕ → Set Space)
    (hU : ∀ n, IsOpen (U n)) (hDU : ∀ n, closedTail n ⊆ U n) :
    (⋂ n, U n).Nonempty := by
  classical
  choose f hf hcone using fun n ↦ exists_cone_of_closedTail (hU n) n (hDU n)
  obtain ⟨x, hx, hfx⟩ := exists_stratum_above (n := 1) le_rfl
    (ι := ℕ) (by simp) (fun i k ↦ ordinal ((f i).coord k)) (by
      intro i k hk
      simpa only [top, ordinal_coordinate] using ordinal_lt_ordinal.2 ((hf i).2 k hk))
  refine ⟨x, mem_iInter.2 fun n ↦ hcone n x hx (fun k hk ↦ ?_)⟩
  exact ordinal_lt_ordinal.1 (hfx n k hk)

/-- **Rudin's obstruction.** The space is not countably paracompact. -/
theorem not_countablyParacompactSpace : ¬CountablyParacompactSpace Space := by
  intro h
  let := h
  obtain ⟨U, hUo, hDU, -, hcl⟩ :=
    CountablyParacompactSpace.exists_open_iInter_closure_eq_empty
      isClosed_closedTail closedTail_antitone iInter_closedTail
  obtain ⟨x, hx⟩ := iInter_open_closedTail_nonempty U hUo hDU
  have hxcl : x ∈ ⋂ n, closure (U n) := mem_iInter.2 fun n ↦ subset_closure (mem_iInter.1 hx n)
  simp only [hcl, mem_empty_iff_false] at hxcl

end TopologyByExample.RudinDowker
end

/-! ## Recurrent cofinal indices -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- A small enough nonempty type can be listed so that each value occurs
arbitrarily late in the regular ordinal index. -/
theorem exists_recurrent_index_map (n : ℕ) (R : Type) [Nonempty R]
    (hR : Cardinal.mk R ≤ Cardinal.aleph (n + 1)) :
    ∃ r : Index n → R, ∀ a : Index n, ∀ b : R, ∃ c, a < c ∧ r c = b := by
  classical
  have hcard : Cardinal.mk (Index n × R) = Cardinal.mk (Index n) := by
    rw [Cardinal.mk_prod, cardinal_index, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph _) hR (Cardinal.mk_ne_zero R)
  let e : Index n × R ≃ Index n := Classical.choice (Cardinal.eq.1 hcard)
  refine ⟨fun c ↦ (e.symm c).2, ?_⟩
  intro a b
  by_contra! h
  have hle (i : Index n) : e (i, b) ≤ a := by
    by_contra hle
    exact h (e (i, b)) (lt_of_not_ge hle) (by simp)
  let g : Index n → Iio (Order.succ a) := fun i ↦
    ⟨e (i, b), Order.lt_succ_iff.2 (hle i)⟩
  have hg : Function.Injective g := by
    intro i j hij
    exact (Prod.mk.inj (e.injective (congrArg Subtype.val hij))).1
  have hc := Cardinal.mk_le_of_injective hg
  rw [cardinal_index] at hc
  exact (cardinal_initial_lt (Order.succ a)).not_ge hc

/-- A tuple of one cofinal index for each of finitely many successor alephs. -/
abbrev CofinalityTuple (n : ℕ) : Type := ∀ i : Fin (n + 1), Index i.val

/-- There are at most `ℵ_(n+1)` such finite tuples. -/
theorem cardinal_cofinalityTuple_le (n : ℕ) :
    Cardinal.mk (CofinalityTuple n) ≤ Cardinal.aleph (n + 1) := by
  classical
  have embeddings : ∀ i : Fin (n + 1), Nonempty (Index i.val ↪ Index n) := by
    intro i
    apply (Cardinal.le_def _ _).1
    rw [cardinal_index, cardinal_index]
    exact Cardinal.aleph.monotone (by exact_mod_cast (show i.val + 1 ≤ n + 1 by omega))
  let e (i : Fin (n + 1)) : Index i.val ↪ Index n := Classical.choice (embeddings i)
  let f : CofinalityTuple n → (Fin (n + 1) → Index n) := fun r i ↦ e i (r i)
  have hf : Function.Injective f := by
    intro r s hrs
    funext i
    exact (e i).injective (congrFun hrs i)
  apply (Cardinal.mk_le_of_injective hf).trans
  simp only [Cardinal.mk_arrow, cardinal_index, Cardinal.lift_id, Cardinal.mk_fintype,
    Fintype.card_fin, Cardinal.power_natCast]
  exact Cardinal.power_nat_le (Cardinal.aleph0_le_aleph (n + 1))

/-- The finite cofinality tuples admit a recurrent enumeration. -/
theorem exists_recurrent_cofinalityTuple (n : ℕ) :
    ∃ r : Index n → CofinalityTuple n,
      ∀ a : Index n, ∀ b : CofinalityTuple n, ∃ c, a < c ∧ r c = b :=
  exists_recurrent_index_map n (CofinalityTuple n) (cardinal_cofinalityTuple_le n)

end TopologyByExample.RudinDowker
end

/-! ## Simultaneous bounds for the low-cofinality coordinates -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- Coordinates whose endpoint cofinality is at most the specified finite aleph. -/
def LowCofinality (n : ℕ) (t : Ambient) (k : ℕ) : Prop :=
  (ordinal (t k)).cof ≤ Cardinal.aleph (n + 1)

/-- Choose the finite cofinality class of a low-cofinality coordinate. -/
def cofinalityClass (n : ℕ) (t : Ambient)
    (ht : ∀ k, ℵ₀ < (ordinal (t k)).cof) (k : ℕ)
    (hk : LowCofinality n t k) : Fin (n + 1) :=
  ⟨(exists_finite_aleph_index (ht k) n hk).choose,
    Nat.lt_succ_of_le (exists_finite_aleph_index (ht k) n hk).choose_spec.1⟩

/-- The chosen class has exactly the coordinate's cofinality. -/
theorem cofinalityClass_spec (n : ℕ) (t : Ambient)
    (ht : ∀ k, ℵ₀ < (ordinal (t k)).cof) (k : ℕ) (hk : LowCofinality n t k) :
    (ordinal (t k)).cof = Cardinal.aleph ((cofinalityClass n t ht k hk).val + 1) :=
  (exists_finite_aleph_index (ht k) n hk).choose_spec.2

/-- A cofinal coordinate sequence in the indicated class; zero if the class does not match. -/
def coordinateSequence (t : Ambient) (k i : ℕ) : Index i → Ordinal.{0} :=
  if h : (ordinal (t k)).cof = Cardinal.aleph (i + 1) then
    (exists_cofinal_index_map h).choose else fun _ ↦ 0

/-- A matching coordinate sequence stays below its endpoint. -/
theorem coordinateSequence_lt (t : Ambient) (k i : ℕ)
    (h : (ordinal (t k)).cof = Cardinal.aleph (i + 1)) (a : Index i) :
    coordinateSequence t k i a < ordinal (t k) := by
  simpa only [coordinateSequence, dite_eq_left h] using
    (exists_cofinal_index_map h).choose_spec.2.1 a

/-- Matching coordinate sequences are increasing. -/
theorem coordinateSequence_strictMono (t : Ambient) (k i : ℕ)
    (h : (ordinal (t k)).cof = Cardinal.aleph (i + 1)) :
    StrictMono (coordinateSequence t k i) := by
  simpa only [coordinateSequence, dite_eq_left h] using
    (exists_cofinal_index_map h).choose_spec.1

/-- Matching coordinate sequences are strictly cofinal. -/
theorem exists_lt_coordinateSequence (t : Ambient) (k i : ℕ)
    (h : (ordinal (t k)).cof = Cardinal.aleph (i + 1))
    {b : Ordinal.{0}} (hb : b < ordinal (t k)) :
    ∃ a, b < coordinateSequence t k i a := by
  simpa only [coordinateSequence, dite_eq_left h] using
    (exists_cofinal_index_map h).choose_spec.2.2 b hb

/-- One finite tuple of cofinal indices exceeds all the low-coordinate lower bounds. -/
theorem exists_cofinalityTuple_above (n : ℕ) (t lower : Ambient)
    (ht : ∀ k, ℵ₀ < (ordinal (t k)).cof) (hlower : ∀ k, lower k < t k) :
    ∃ r : CofinalityTuple n, ∀ k (hk : LowCofinality n t k),
      ordinal (lower k) < coordinateSequence t k
        (cofinalityClass n t ht k hk).val (r (cofinalityClass n t ht k hk)) := by
  classical
  have choice_exists (i : Fin (n + 1)) (k : ℕ) :
      ∃ a : Index i.val,
        (ordinal (t k)).cof = Cardinal.aleph (i.val + 1) →
          ordinal (lower k) < coordinateSequence t k i.val a := by
    by_cases hi : (ordinal (t k)).cof = Cardinal.aleph (i.val + 1)
    · obtain ⟨a, ha⟩ := exists_lt_coordinateSequence t k i.val hi
        (ordinal_lt_ordinal.2 (hlower k))
      exact ⟨a, fun _ ↦ ha⟩
    · exact ⟨Classical.choice inferInstance, fun h ↦ False.elim (hi h)⟩
  choose a ha using choice_exists
  have upper_exists (i : Fin (n + 1)) : ∃ b : Index i.val, ∀ k, a i k < b := by
    exact exists_index_above (by simp) (a i)
  choose r hr using upper_exists
  refine ⟨r, fun k hk ↦ ?_⟩
  let i := cofinalityClass n t ht k hk
  have hi : (ordinal (t k)).cof = Cardinal.aleph (i.val + 1) :=
    cofinalityClass_spec n t ht k hk
  exact (ha i k hi).trans (coordinateSequence_strictMono t k i.val hi (hr i k))

end TopologyByExample.RudinDowker
end

/-! ## Simultaneous limits of paired coordinate chains -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- Paired chains with recurrent low-coordinate parameters have a common
adherence point, with both members of one pair in every neighbourhood. -/
theorem exists_mixed_pair_limit (n : ℕ) (t : Ambient)
    (ht : ∀ k, ℵ₀ < (ordinal (t k)).cof)
    (r : Index n → CofinalityTuple n)
    (hr : ∀ a b, ∃ c, a < c ∧ r c = b)
    (q : Index n → Bool → Space)
    (hbound : ∀ a c k, (q a c).coord k ≤ t k)
    (hcof : ∀ a c k, (ordinal ((q a c).coord k)).cof ≤ Cardinal.aleph (n + 1))
    (hstrict : ∀ a b, a < b → ∀ c d k, ¬LowCofinality n t k →
      (q a c).coord k < (q b d).coord k)
    (hlow : ∀ a c k (hk : LowCofinality n t k),
      coordinateSequence t k (cofinalityClass n t ht k hk).val
        (r a (cofinalityClass n t ht k hk)) < ordinal ((q a c).coord k)) :
    ∃ x : Space, ∀ U : Set Space, IsOpen U → x ∈ U → ∃ a, ∀ c, q a c ∈ U := by
  classical
  let s : ℕ → Ordinal.{0} := fun k ↦ ⨆ a, ordinal ((q a false).coord k)
  have hpoint_lt (a : Index n) (c : Bool) (k : ℕ) (hk : ¬LowCofinality n t k) :
      ordinal ((q a c).coord k) < ordinal (t k) := by
    apply lt_of_le_of_ne (ordinal_le_ordinal.2 (hbound a c k))
    intro he
    exact hk (by simpa only [LowCofinality, he] using hcof a c k)
  have hslt (k : ℕ) (hk : ¬LowCofinality n t k) : s k < ordinal (t k) := by
    apply Ordinal.iSup_lt_of_lt_cof
    · rw [cardinal_index]
      exact lt_of_not_ge hk
    · exact fun a ↦ hpoint_lt a false k hk
  have hscof (k : ℕ) (hk : ¬LowCofinality n t k) :
      (s k).cof = Cardinal.aleph (n + 1) := by
    apply cof_iSup_index
    intro a b hab
    exact ordinal_lt_ordinal.2 (hstrict a b hab false false k hk)
  let f : Ambient := fun k ↦ if hk : LowCofinality n t k then t k
    else coordinate k (s k) ((hslt k hk).le.trans (ordinal_le _))
  have hflow (k : ℕ) (hk : LowCofinality n t k) : f k = t k := by
    simp only [f, dite_eq_left hk]
  have hfhigh (k : ℕ) (hk : ¬LowCofinality n t k) : ordinal (f k) = s k := by
    simp only [f, dite_eq_right hk, ordinal_coordinate]
  have hfc : ∃ i : ℕ, ∀ k, ℵ₀ < (ordinal (f k)).cof ∧
      (ordinal (f k)).cof < Cardinal.aleph i := by
    refine ⟨n + 2, fun k ↦ ?_⟩
    have haleph : Cardinal.aleph (n + 1) < Cardinal.aleph (↑(n + 2)) :=
      Cardinal.aleph.strictMono (by exact_mod_cast (show n + 1 < n + 2 by omega))
    by_cases hk : LowCofinality n t k
    · rw [hflow k hk]
      exact ⟨ht k, hk.trans_lt haleph⟩
    · rw [hfhigh k hk, hscof k hk]
      exact ⟨Cardinal.aleph0_lt_aleph.2 (by positivity), haleph⟩
  let x : Space := ⟨f, hfc⟩
  have hxle (k : ℕ) : x.coord k ≤ t k := by
    by_cases hk : LowCofinality n t k
    · exact (hflow k hk).le
    · apply ordinal_le_ordinal.1
      change ordinal (f k) ≤ _
      rw [hfhigh k hk]
      exact (hslt k hk).le
  have hqx (a : Index n) (c : Bool) (k : ℕ) : (q a c).coord k ≤ x.coord k := by
    by_cases hk : LowCofinality n t k
    · change _ ≤ f k
      rw [hflow k hk]
      exact hbound a c k
    · apply ordinal_le_ordinal.1
      change _ ≤ ordinal (f k)
      rw [hfhigh k hk]
      obtain ⟨b, hab⟩ := exists_gt a
      exact (ordinal_lt_ordinal.2 (hstrict a b hab c false k hk)).le.trans
        (Ordinal.le_iSup (fun a ↦ ordinal ((q a false).coord k)) b)
  refine ⟨x, ?_⟩
  intro U hU hxU
  obtain ⟨lower, hxl, hlU⟩ := exists_box_self_subset hU hxU
  obtain ⟨tuple, htuple⟩ := exists_cofinalityTuple_above n t lower ht
    (fun k ↦ (hxl k).1.trans_le (hxle k))
  have stage_exists (k : ℕ) : ∃ a : Index n,
      ¬LowCofinality n t k → ordinal (lower k) < ordinal ((q a false).coord k) := by
    by_cases hk : LowCofinality n t k
    · exact ⟨Classical.choice inferInstance, fun h ↦ False.elim (h hk)⟩
    · have hl : ordinal (lower k) < s k := by
        rw [← hfhigh k hk]
        exact ordinal_lt_ordinal.2 (hxl k).1
      obtain ⟨a, ha⟩ := Ordinal.lt_iSup_iff.1 hl
      exact ⟨a, fun _ ↦ ha⟩
  choose a ha using stage_exists
  obtain ⟨b, hb⟩ := exists_index_above (by simp) a
  obtain ⟨c, hbc, hrc⟩ := hr b tuple
  refine ⟨c, fun d ↦ hlU (fun k ↦ ⟨?_, hqx c d k⟩)⟩
  by_cases hk : LowCofinality n t k
  · apply ordinal_lt_ordinal.1
    have h := hlow c d k hk
    rw [hrc] at h
    exact (htuple k hk).trans h
  · exact (ordinal_lt_ordinal.1 (ha k hk)).trans
      (hstrict (a k) c ((hb k).trans hbc) false d k hk)

end TopologyByExample.RudinDowker
end

/-! ## Recursion of paired witnesses below an ambient endpoint -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- A pair of points with a common coordinate upper bound and finite cofinality bound. -/
structure BoundedPair (n : ℕ) (t : Ambient) (P : Space → Space → Prop) where
  /-- The two points. -/
  point : Bool → Space
  /-- The property required of the pair. -/
  property : P (point false) (point true)
  /-- Both points lie below the ambient endpoint. -/
  bound : ∀ c k, (point c).coord k ≤ t k
  /-- Every coordinate has cofinality at most the specified finite aleph. -/
  cofinality : ∀ c k, (ordinal ((point c).coord k)).cof ≤ Cardinal.aleph (n + 1)

/-- In a high-cofinality coordinate, a bounded-cofinality point lies strictly below
the ambient endpoint. -/
theorem BoundedPair.coordinate_lt {n : ℕ} {t : Ambient} {P : Space → Space → Prop}
    (p : BoundedPair n t P) (c : Bool) (k : ℕ) (hk : ¬LowCofinality n t k) :
    ordinal ((p.point c).coord k) < ordinal (t k) := by
  apply lt_of_le_of_ne (ordinal_le_ordinal.2 (p.bound c k))
  intro he
  exact hk (by simpa only [LowCofinality, he] using p.cofinality c k)

/-- Construct the paired witnesses with strict increase on high-cofinality
coordinates and specified cofinal bounds on low-cofinality coordinates. -/
theorem exists_bounded_pair_chain (n : ℕ) (t : Ambient)
    (ht : ∀ k, ℵ₀ < (ordinal (t k)).cof) (P : Space → Space → Prop)
    (r : Index n → CofinalityTuple n)
    (hpair : ∀ f : Ambient, (∀ k, f k < t k) →
      ∃ p : BoundedPair n t P, ∀ c k, f k < (p.point c).coord k) :
    ∃ q : Index n → BoundedPair n t P,
      (∀ a b, a < b → ∀ c d k, ¬LowCofinality n t k →
        ((q a).point c).coord k < ((q b).point d).coord k) ∧
      (∀ a c k (hk : LowCofinality n t k),
        coordinateSequence t k (cofinalityClass n t ht k hk).val
          (r a (cofinalityClass n t ht k hk)) < ordinal (((q a).point c).coord k)) := by
  classical
  have stage (a : Index n) (prev : ∀ b, b < a → BoundedPair n t P) :
      ∃ p : BoundedPair n t P,
        (∀ c k (hk : LowCofinality n t k),
          coordinateSequence t k (cofinalityClass n t ht k hk).val
            (r a (cofinalityClass n t ht k hk)) < ordinal ((p.point c).coord k)) ∧
        (∀ b (hb : b < a) c d k, ¬LowCofinality n t k →
          ((prev b hb).point c).coord k < (p.point d).coord k) := by
    let bounds : ℕ → Ordinal.{0} := fun k ↦ if hk : LowCofinality n t k then
      coordinateSequence t k (cofinalityClass n t ht k hk).val
        (r a (cofinalityClass n t ht k hk))
      else ⨆ b : Iio a, max (ordinal (((prev b.val b.property).point false).coord k))
        (ordinal (((prev b.val b.property).point true).coord k))
    have hb (k : ℕ) : bounds k < ordinal (t k) := by
      by_cases hk : LowCofinality n t k
      · simp only [bounds, dite_eq_left hk]
        exact coordinateSequence_lt t k _ (cofinalityClass_spec n t ht k hk) _
      · simp only [bounds, dite_eq_right hk]
        apply Ordinal.iSup_lt_of_lt_cof
        · exact (cardinal_initial_lt a).trans (lt_of_not_ge hk)
        · intro b
          exact max_lt ((prev b.val b.property).coordinate_lt false k hk)
            ((prev b.val b.property).coordinate_lt true k hk)
    let f : Ambient := fun k ↦ coordinate k (bounds k) ((hb k).le.trans (ordinal_le _))
    have hft : ∀ k, f k < t k := fun k ↦
      ordinal_lt_ordinal.1 (by simpa only [f, ordinal_coordinate] using hb k)
    obtain ⟨p, hp⟩ := hpair f hft
    refine ⟨p, ?_, ?_⟩
    · intro c k hk
      have h := ordinal_lt_ordinal.2 (hp c k)
      simpa only [f, ordinal_coordinate, bounds, dite_eq_left hk] using h
    · intro b hb c d k hk
      apply ordinal_lt_ordinal.1
      have h := ordinal_lt_ordinal.2 (hp d k)
      simp only [f, ordinal_coordinate, bounds, dite_eq_right hk] at h
      apply lt_of_le_of_lt _ h
      have hle := Ordinal.le_iSup (fun b : Iio a ↦
        max (ordinal (((prev b.val b.property).point false).coord k))
          (ordinal (((prev b.val b.property).point true).coord k))) ⟨b, hb⟩
      cases c with
      | false => exact (le_max_left _ _).trans hle
      | true => exact (le_max_right _ _).trans hle
  let q : Index n → BoundedPair n t P :=
    wellFounded_lt.fix fun a prev ↦ (stage a prev).choose
  have hq (a : Index n) :
      (∀ c k (hk : LowCofinality n t k),
        coordinateSequence t k (cofinalityClass n t ht k hk).val
          (r a (cofinalityClass n t ht k hk)) < ordinal (((q a).point c).coord k)) ∧
      (∀ b, b < a → ∀ c d k, ¬LowCofinality n t k →
        ((q b).point c).coord k < ((q a).point d).coord k) := by
    have he : q a = (stage a (fun b _ ↦ q b)).choose := by
      dsimp only [q]
      rw [WellFounded.fix_eq]
    rw [he]
    exact (stage a (fun b _ ↦ q b)).choose_spec
  exact ⟨q, fun a b hab ↦ (hq b).2 a hab, fun a ↦ (hq a).1⟩

end TopologyByExample.RudinDowker
end

/-! ## Separation cones below endpoints of uncountable cofinality -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- With a fixed finite cofinality bound, a locally avoidable pair relation is
absent from some strict cone below the ambient endpoint. -/
theorem exists_bounded_pair_free_cone (n : ℕ) (t : Ambient)
    (ht : ∀ k, ℵ₀ < (ordinal (t k)).cof) (P : Space → Space → Prop)
    (hP : ∀ x : Space, ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, ¬P y z) :
    ∃ f : Ambient, (∀ k, f k < t k) ∧
      ∀ p : BoundedPair n t P, ¬(∀ c k, f k < (p.point c).coord k) := by
  classical
  by_contra! h
  obtain ⟨r, hr⟩ := exists_recurrent_cofinalityTuple n
  obtain ⟨q, hstrict, hlow⟩ := exists_bounded_pair_chain n t ht P r h
  obtain ⟨x, hx⟩ := exists_mixed_pair_limit n t ht r hr (fun a ↦ (q a).point)
    (fun a ↦ (q a).bound) (fun a ↦ (q a).cofinality) hstrict hlow
  obtain ⟨U, hU, hxU, hUP⟩ := hP x
  obtain ⟨a, ha⟩ := hx U hU hxU
  exact hUP _ (ha false) _ (ha true) (q a).property

/-- Combine the finite cofinality bounds: below an endpoint with uncountable
coordinate cofinalities, one cone avoids every locally avoidable pair relation. -/
theorem exists_pair_free_cone (t : Ambient)
    (ht : ∀ k, ℵ₀ < (ordinal (t k)).cof) (P : Space → Space → Prop)
    (hP : ∀ x : Space, ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, ¬P y z) :
    ∃ f : Ambient, (∀ k, f k < t k) ∧
      ∀ x y : Space, (∀ k, x.coord k ≤ t k) → (∀ k, y.coord k ≤ t k) →
        (∀ k, f k < x.coord k) → (∀ k, f k < y.coord k) → ¬P x y := by
  classical
  choose lower hlower hfree using fun n ↦ exists_bounded_pair_free_cone n t ht P hP
  let s : ℕ → Ordinal.{0} := fun k ↦ ⨆ n, ordinal (lower n k)
  have hs (k : ℕ) : s k < ordinal (t k) :=
    Ordinal.iSup_lt_of_lt_cof (by simpa using ht k)
      (fun n ↦ ordinal_lt_ordinal.2 (hlower n k))
  let f : Ambient := fun k ↦ coordinate k (s k) ((hs k).le.trans (ordinal_le _))
  have hfl (n k : ℕ) : lower n k ≤ f k := by
    apply ordinal_le_ordinal.1
    simpa only [f, ordinal_coordinate] using Ordinal.le_iSup (fun n ↦ ordinal (lower n k)) n
  refine ⟨f, fun k ↦ ordinal_lt_ordinal.1 (by
    simpa only [f, ordinal_coordinate] using hs k), ?_⟩
  intro x y hxt hyt hfx hfy hPxy
  obtain ⟨i, hi⟩ := x.cofinalities
  obtain ⟨j, hj⟩ := y.cofinalities
  let n := max i j
  have hxc (k : ℕ) : (ordinal (x.coord k)).cof ≤ Cardinal.aleph (n + 1) :=
    (hi k).2.le.trans (Cardinal.aleph.monotone (by exact_mod_cast (show i ≤ n + 1 by omega)))
  have hyc (k : ℕ) : (ordinal (y.coord k)).cof ≤ Cardinal.aleph (n + 1) :=
    (hj k).2.le.trans (Cardinal.aleph.monotone (by exact_mod_cast (show j ≤ n + 1 by omega)))
  let p : BoundedPair n t P := {
    point := fun c ↦ if c then y else x
    property := hPxy
    bound := by intro c; cases c <;> assumption
    cofinality := by intro c; cases c <;> assumption }
  apply hfree n p
  intro c k
  cases c with
  | false => exact (hfl n k).trans_lt (hfx k)
  | true => exact (hfl n k).trans_lt (hfy k)

/-- The cone meets at most one member of a discrete family, among points below
the specified ambient endpoint. -/
theorem exists_discrete_family_cone {ι : Type*} (H : ι → Set Space)
    (hH : IsDiscreteFamily H) (t : Ambient)
    (ht : ∀ k, ℵ₀ < (ordinal (t k)).cof) :
    ∃ f : Ambient, (∀ k, f k < t k) ∧
      ∀ i j, ∀ x ∈ H i, ∀ y ∈ H j,
        (∀ k, x.coord k ≤ t k) → (∀ k, y.coord k ≤ t k) →
        (∀ k, f k < x.coord k) → (∀ k, f k < y.coord k) → i = j := by
  let P : Space → Space → Prop := fun x y ↦ ∃ i j, x ∈ H i ∧ y ∈ H j ∧ i ≠ j
  have hP : ∀ x : Space, ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, ¬P y z := by
    intro x
    obtain ⟨U, hU, hxU, hUi⟩ := hH x
    refine ⟨U, hU, hxU, ?_⟩
    rintro y hy z hz ⟨i, j, hyi, hzj, hij⟩
    exact hij (hUi i j ⟨y, hy, hyi⟩ ⟨z, hz, hzj⟩)
  obtain ⟨f, hft, hfree⟩ := exists_pair_free_cone t ht P hP
  refine ⟨f, hft, ?_⟩
  intro i j x hx y hy hxt hyt hfx hfy
  by_contra hij
  exact hfree x y hxt hyt hfx hfy ⟨i, j, hx, hy, hij⟩

end TopologyByExample.RudinDowker
end

/-! ## Coordinate suprema and clopen coordinate cuts -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- The coordinatewise ordinal supremum of a subset. -/
def upperOrdinal (U : Set Space) (k : ℕ) : Ordinal.{0} := ⨆ x : U, ordinal (x.val.coord k)

/-- The supremum stays below the prescribed coordinate bound. -/
theorem upperOrdinal_le (U : Set Space) (k : ℕ) : upperOrdinal U k ≤ Ordinal.omega (k + 1) :=
  Ordinal.iSup_le fun _ ↦ ordinal_le _

/-- The ambient coordinate function of suprema. -/
def upper (U : Set Space) : Ambient :=
  fun k ↦ coordinate k (upperOrdinal U k) (upperOrdinal_le U k)

@[simp]
theorem ordinal_upper (U : Set Space) (k : ℕ) : ordinal (upper U k) = upperOrdinal U k :=
  ordinal_coordinate k (upperOrdinal U k) (upperOrdinal_le U k)

/-- Every point of a subset lies below its coordinatewise supremum. -/
theorem coord_le_upper {U : Set Space} {x : Space} (hx : x ∈ U) (k : ℕ) :
    x.coord k ≤ upper U k := by
  apply ordinal_le_ordinal.1
  rw [ordinal_upper]
  exact Ordinal.le_iSup (fun x : U ↦ ordinal (x.val.coord k)) ⟨x, hx⟩

/-- Coordinatewise suprema respect inclusion. -/
theorem upper_mono {U V : Set Space} (hUV : U ⊆ V) (k : ℕ) : upper U k ≤ upper V k := by
  apply ordinal_le_ordinal.1
  simp only [ordinal_upper, upperOrdinal]
  apply Ordinal.iSup_le
  intro x
  exact Ordinal.le_iSup (fun y : V ↦ ordinal (y.val.coord k)) ⟨x.val, hUV x.property⟩

/-- Any coordinate bound for every point bounds the coordinate supremum. -/
theorem upper_le_of_forall {U : Set Space} {k : ℕ} {a : Coordinate k}
    (h : ∀ x ∈ U, x.coord k ≤ a) : upper U k ≤ a := by
  apply ordinal_le_ordinal.1
  rw [ordinal_upper]
  exact Ordinal.iSup_le fun x ↦ ordinal_le_ordinal.2 (h x.val x.property)

/-- Every coordinate supremum of a nonempty subset is a limit ordinal. -/
theorem isSuccLimit_upperOrdinal {U : Set Space} (hU : U.Nonempty) (k : ℕ) :
    Order.IsSuccLimit (upperOrdinal U k) := by
  rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
  constructor
  · obtain ⟨x, hx⟩ := hU
    have hp : 0 < ordinal (x.coord k) := by
      simpa only [zero, ordinal_coordinate] using ordinal_lt_ordinal.2 (zero_lt_coord x k)
    exact (hp.trans_le (Ordinal.le_iSup (fun x : U ↦ ordinal (x.val.coord k)) ⟨x, hx⟩)).ne'
  · intro a ha
    obtain ⟨x, hx⟩ := Ordinal.lt_iSup_iff.1 ha
    have hl : Order.IsSuccLimit (ordinal (x.val.coord k)) :=
      Ordinal.one_lt_cof_iff.1 (Cardinal.one_lt_aleph0.trans (uncountable_cofinality x.val k))
    exact (hl.succ_lt hx).trans_le (Ordinal.le_iSup (fun x : U ↦ ordinal (x.val.coord k)) x)

/-- A coordinate supremum of a nonempty subset has at least countable cofinality. -/
theorem aleph0_le_cof_upper {U : Set Space} (hU : U.Nonempty) (k : ℕ) :
    ℵ₀ ≤ (ordinal (upper U k)).cof := by
  rw [ordinal_upper, Ordinal.aleph0_le_cof_iff, Ordinal.one_lt_cof_iff]
  exact isSuccLimit_upperOrdinal hU k

/-- An ordinal of countable cofinality has a countable cofinal sequence below it. -/
theorem exists_nat_cofinal_of_cof_eq_aleph0 {a : Ordinal.{0}} (ha : a.cof = ℵ₀) :
    ∃ f : ℕ → Ordinal.{0}, (∀ n, f n < a) ∧ ∀ b < a, ∃ n, b ≤ f n := by
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := a) (a := ω)
    (by rw [ha, Cardinal.ord_aleph0])
  let g : ℕ → Ordinal := fun n ↦ (f ⟨n, Ordinal.natCast_lt_omega0 n⟩).val
  refine ⟨g, fun n ↦ (f ⟨n, Ordinal.natCast_lt_omega0 n⟩).property, ?_⟩
  intro b hb
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hf.isCofinal_range ⟨b, hb⟩
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 i.property
  refine ⟨n, ?_⟩
  have he : i = ⟨n, Ordinal.natCast_lt_omega0 n⟩ := Subtype.ext hn
  change b ≤ (f i).val at hi
  rw [he] at hi
  exact hi

/-- Bounding one coordinate defines a clopen subset. -/
theorem isClopen_coordinate_le (k : ℕ) (a : Coordinate k) :
    IsClopen {x : Space | x.coord k ≤ a} := by
  classical
  have he : {x : Space | x.coord k ≤ a} = box zero (Function.update top k a) := by
    ext x
    constructor
    · intro hx j
      change x.coord k ≤ a at hx
      refine ⟨zero_lt_coord x j, ?_⟩
      by_cases hj : j = k
      · subst j
        simpa only [Function.update_self] using hx
      · rw [Function.update_of_ne hj]
        apply ordinal_le_ordinal.1
        simpa only [top, ordinal_coordinate] using ordinal_le (x.coord j)
    · intro hx
      change x.coord k ≤ a
      simpa only [Function.update_self] using (hx k).2
  rw [he]
  exact isClopen_box _ _

/-- Points with the same weak-coordinate-cut pattern as a given point. -/
def coordinatePattern (f : Ambient) (x : Space) : Set Space :=
  {y | ∀ k, y.coord k ≤ f k ↔ x.coord k ≤ f k}

/-- Coordinate-cut pattern cells are open, using the P-space property. -/
theorem isOpen_coordinatePattern (f : Ambient) (x : Space) : IsOpen (coordinatePattern f x) := by
  classical
  have he : coordinatePattern f x = ⋂ k,
      if x.coord k ≤ f k then {y : Space | y.coord k ≤ f k}
        else {y : Space | y.coord k ≤ f k}ᶜ := by
    ext y
    simp only [coordinatePattern, mem_ofPred_eq, mem_iInter]
    apply forall_congr'
    intro k
    by_cases hk : x.coord k ≤ f k <;> simp [hk]
  rw [he]
  apply PSpace.isOpen_iInter
  intro k
  split_ifs
  · exact (isClopen_coordinate_le _ _).isOpen
  · exact (isClopen_coordinate_le _ _).isClosed.isOpen_compl

/-- Each point belongs to its own pattern cell. -/
theorem mem_coordinatePattern (f : Ambient) (x : Space) : x ∈ coordinatePattern f x :=
  fun _ ↦ Iff.rfl

/-- Coordinate pattern cells are equal or disjoint. -/
theorem coordinatePattern_eq_or_disjoint (f : Ambient) (x y : Space) :
    coordinatePattern f x = coordinatePattern f y ∨
      Disjoint (coordinatePattern f x) (coordinatePattern f y) := by
  by_cases h : (coordinatePattern f x ∩ coordinatePattern f y).Nonempty
  · obtain ⟨z, hz, hz'⟩ := h
    left
    ext w
    constructor
    · intro hw k
      exact (hw k).trans ((hz k).symm.trans (hz' k))
    · intro hw k
      exact (hw k).trans ((hz' k).symm.trans (hz k))
  · right
    exact disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h)

end TopologyByExample.RudinDowker
end

/-! ## Local disjoint refinements for Rudin's space -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

variable {ι : Type*} (H : ι → Set Space)

/-- A set meets at most one member of the indexed family. -/
def GoodCell (U : Set Space) : Prop :=
  ∀ i j, (U ∩ H i).Nonempty → (U ∩ H j).Nonempty → i = j

/-- A disjoint open refinement of one open cell, selected by its points in the
union of the family. Bad pieces have smaller coordinate supremum. -/
structure CellRefinement (U : Set Space) where
  /-- The selected open piece for each point that needs covering. -/
  cell : ↥(U ∩ ⋃ i, H i) → Set Space
  /-- Each selected piece is open. -/
  isOpen : ∀ x, IsOpen (cell x)
  /-- It contains its selecting point. -/
  mem : ∀ x, x.val ∈ cell x
  /-- It refines the original cell. -/
  subset : ∀ x, cell x ⊆ U
  /-- Selected pieces form a partition. -/
  eq_or_disjoint : ∀ x y, cell x = cell y ∨ Disjoint (cell x) (cell y)
  /-- A piece that still meets two members has strictly smaller coordinate supremum. -/
  progress : ∀ x, ¬GoodCell H (cell x) → ∃ k, upper (cell x) k < upper U k

/-- A cell already meeting at most one member needs no refinement. -/
def trivialCellRefinement {U : Set Space} (hU : IsOpen U) (hgood : GoodCell H U) :
    CellRefinement H U where
  cell _ := U
  isOpen _ := hU
  mem x := x.property.1
  subset _ := subset_rfl
  eq_or_disjoint _ _ := Or.inl rfl
  progress _ h := False.elim (h hgood)

/-- Below endpoints of uncountable cofinality, the cone's coordinate-cut patterns
supply the required local refinement. -/
theorem nonempty_cellRefinement_of_uncountable {U : Set Space} (hU : IsOpen U)
    (hH : IsDiscreteFamily H)
    (ht : ∀ k, ℵ₀ < (ordinal (upper U k)).cof) : Nonempty (CellRefinement H U) := by
  classical
  obtain ⟨f, hft, hcone⟩ := exists_discrete_family_cone H hH (upper U) ht
  let V : ↥(U ∩ ⋃ i, H i) → Set Space := fun x ↦ U ∩ coordinatePattern f x.val
  refine ⟨{
    cell := V
    isOpen := fun x ↦ hU.inter (isOpen_coordinatePattern f x.val)
    mem := fun x ↦ ⟨x.property.1, mem_coordinatePattern f x.val⟩
    subset := fun _ ↦ inter_subset_left
    eq_or_disjoint := ?_
    progress := ?_ }⟩
  · intro x y
    rcases coordinatePattern_eq_or_disjoint f x.val y.val with he | hd
    · exact Or.inl (congrArg (U ∩ ·) he)
    · exact Or.inr (hd.mono inter_subset_right inter_subset_right)
  · intro x hbad
    have hsome : ∃ k, x.val.coord k ≤ f k := by
      by_contra! hnone
      apply hbad
      intro i j hi hj
      obtain ⟨y, hy, hyi⟩ := hi
      obtain ⟨z, hz, hzj⟩ := hj
      refine hcone i j y hyi z hzj (coord_le_upper hy.1) (coord_le_upper hz.1) ?_ ?_
      · intro k
        exact lt_of_not_ge (fun h ↦ (hnone k).not_ge ((hy.2 k).1 h))
      · intro k
        exact lt_of_not_ge (fun h ↦ (hnone k).not_ge ((hz.2 k).1 h))
    obtain ⟨k, hk⟩ := hsome
    refine ⟨k, (upper_le_of_forall (fun y hy ↦ (hy.2 k).2 hk)).trans_lt (hft k)⟩

/-- A countable family of clopen coordinate upper cuts produces disjoint open
strips, choosing the first cut that contains a point. -/
theorem nonempty_cellRefinement_of_countable {U : Set Space} (hU : IsOpen U)
    (hne : U.Nonempty) (k : ℕ) (hcof : (ordinal (upper U k)).cof ≤ ℵ₀) :
    Nonempty (CellRefinement H U) := by
  classical
  have heq : (ordinal (upper U k)).cof = ℵ₀ :=
    hcof.antisymm (aleph0_le_cof_upper hne k)
  obtain ⟨a, ha, hcofinal⟩ := exists_nat_cofinal_of_cof_eq_aleph0 heq
  let b : ℕ → Coordinate k := fun n ↦ coordinate k (a n) ((ha n).le.trans (ordinal_le _))
  have hb (n : ℕ) : b n < upper U k := by
    apply ordinal_lt_ordinal.1
    simpa only [b, ordinal_coordinate] using ha n
  have hcover (x : U) : ∃ n, x.val.coord k ≤ b n := by
    have hxlt : ordinal (x.val.coord k) < ordinal (upper U k) := by
      apply lt_of_le_of_ne (ordinal_le_ordinal.2 (coord_le_upper x.property k))
      intro hxeq
      have hc := uncountable_cofinality x.val k
      rw [hxeq, heq] at hc
      exact hc.false
    obtain ⟨n, hn⟩ := hcofinal _ hxlt
    exact ⟨n, ordinal_le_ordinal.1 (by simpa only [b, ordinal_coordinate] using hn)⟩
  let index (x : U) : ℕ := Nat.find (hcover x)
  let strip (n : ℕ) : Set Space :=
    {x | x.coord k ≤ b n} ∩ ⋂ m : {m : ℕ // m < n}, {x | x.coord k ≤ b m.val}ᶜ
  have hstripOpen (n : ℕ) : IsOpen (strip n) :=
    (isClopen_coordinate_le k (b n)).isOpen.inter (PSpace.isOpen_iInter _
      (fun m ↦ (isClopen_coordinate_le k (b m.val)).isClosed.isOpen_compl))
  have hxstrip (x : U) : x.val ∈ strip (index x) := by
    refine ⟨Nat.find_spec (hcover x), mem_iInter.2 ?_⟩
    intro m
    exact Nat.find_min (hcover x) m.property
  have hdisj {n m : ℕ} (hnm : n ≠ m) : Disjoint (strip n) (strip m) := by
    rw [disjoint_left]
    intro x hx hy
    rcases lt_or_gt_of_ne hnm with h | h
    · exact (mem_iInter.1 hy.2 ⟨n, h⟩) hx.1
    · exact (mem_iInter.1 hx.2 ⟨m, h⟩) hy.1
  let V : ↥(U ∩ ⋃ i, H i) → Set Space := fun x ↦ U ∩ strip (index ⟨x.val, x.property.1⟩)
  refine ⟨{
    cell := V
    isOpen := fun x ↦ hU.inter (hstripOpen _)
    mem := fun x ↦ ⟨x.property.1, hxstrip ⟨x.val, x.property.1⟩⟩
    subset := fun _ ↦ inter_subset_left
    eq_or_disjoint := ?_
    progress := ?_ }⟩
  · intro x y
    by_cases he : index ⟨x.val, x.property.1⟩ = index ⟨y.val, y.property.1⟩
    · exact Or.inl (congrArg (fun n ↦ U ∩ strip n) he)
    · exact Or.inr ((hdisj he).mono inter_subset_right inter_subset_right)
  · intro x _
    have hbound : upper (V x) k ≤ b (index ⟨x.val, x.property.1⟩) :=
      upper_le_of_forall (fun _ hy ↦ hy.2.1)
    exact ⟨k, hbound.trans_lt (hb _)⟩

/-- Every open cell admits a disjoint open refinement with strict decrease of
coordinate suprema on the pieces that still meet two family members. -/
theorem nonempty_cellRefinement (hH : IsDiscreteFamily H) {U : Set Space} (hU : IsOpen U) :
    Nonempty (CellRefinement H U) := by
  classical
  by_cases hne : U.Nonempty
  · by_cases hcount : ∃ k, (ordinal (upper U k)).cof ≤ ℵ₀
    · obtain ⟨k, hk⟩ := hcount
      exact nonempty_cellRefinement_of_countable H hU hne k hk
    · push Not at hcount
      exact nonempty_cellRefinement_of_uncountable H hU hH hcount
  · have he : U = ∅ := not_nonempty_iff_eq_empty.1 hne
    refine ⟨trivialCellRefinement H hU ?_⟩
    intro i j hi _
    simp only [he, empty_inter, Set.not_nonempty_empty] at hi

end TopologyByExample.RudinDowker
end

/-! ## Open partitions and countable common refinements -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

/-- Open cells partitioning a neighbourhood of a specified subset. -/
structure OpenPartition (K : Set Space) where
  /-- The cell selected by a covered point. -/
  cell : K → Set Space
  /-- Every selected cell is open. -/
  isOpen : ∀ x, IsOpen (cell x)
  /-- Every covered point belongs to its selected cell. -/
  mem : ∀ x, x.val ∈ cell x
  /-- Selected cells are equal or disjoint. -/
  eq_or_disjoint : ∀ x y, cell x = cell y ∨ Disjoint (cell x) (cell y)

/-- Countably many open partitions have an open common refinement in a P-space. -/
def commonPartition {K : Set Space} {κ : Type*} [Countable κ]
    (p : κ → OpenPartition K) : OpenPartition K where
  cell x := ⋂ i, (p i).cell x
  isOpen x := PSpace.isOpen_iInter _ (fun i ↦ (p i).isOpen x)
  mem x := mem_iInter.2 (fun i ↦ (p i).mem x)
  eq_or_disjoint x y := by
    classical
    by_cases h : ∀ i, (p i).cell x = (p i).cell y
    · exact Or.inl (iInter_congr h)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rcases (p i).eq_or_disjoint x y with he | hd
      · exact False.elim (hi he)
      · exact Or.inr (hd.mono (iInter_subset _ i) (iInter_subset _ i))

/-- The common refinement lies in each selected original cell. -/
theorem commonPartition_subset {K : Set Space} {κ : Type*} [Countable κ]
    (p : κ → OpenPartition K) (x : K) (i : κ) :
    (commonPartition p).cell x ⊆ (p i).cell x := iInter_subset _ i

variable {ι : Type*} (H : ι → Set Space) (hH : IsDiscreteFamily H)

/-- A fixed choice of the local refinement for each open set. -/
def chosenCellRefinement (U : Set Space) (hU : IsOpen U) : CellRefinement H U :=
  Classical.choice (nonempty_cellRefinement H hH hU)

/-- Apply the chosen local refinement to the cell selected by a point. -/
def refinedCell (p : OpenPartition (⋃ i, H i)) (x : ↥(⋃ i, H i)) : Set Space :=
  (chosenCellRefinement H hH (p.cell x) (p.isOpen x)).cell
    ⟨x.val, p.mem x, x.property⟩

/-- Refining each cell by its local disjoint refinement produces an open partition. -/
def refinePartition (p : OpenPartition (⋃ i, H i)) : OpenPartition (⋃ i, H i) where
  cell := refinedCell H hH p
  isOpen x := (chosenCellRefinement H hH (p.cell x) (p.isOpen x)).isOpen _
  mem x := (chosenCellRefinement H hH (p.cell x) (p.isOpen x)).mem _
  eq_or_disjoint x y := by
    rcases p.eq_or_disjoint x y with he | hd
    · have same {U V : Set Space} (hU : IsOpen U) (hV : IsOpen V) (hUV : U = V)
          (u : ↥(U ∩ ⋃ i, H i)) (v : ↥(V ∩ ⋃ i, H i)) :
          (chosenCellRefinement H hH U hU).cell u =
              (chosenCellRefinement H hH V hV).cell v ∨
            Disjoint ((chosenCellRefinement H hH U hU).cell u)
              ((chosenCellRefinement H hH V hV).cell v) := by
        subst V
        exact (chosenCellRefinement H hH U hU).eq_or_disjoint u v
      exact same (p.isOpen x) (p.isOpen y) he
        ⟨x.val, p.mem x, x.property⟩ ⟨y.val, p.mem y, y.property⟩
    · exact Or.inr (hd.mono
        ((chosenCellRefinement H hH (p.cell x) (p.isOpen x)).subset _)
        ((chosenCellRefinement H hH (p.cell y) (p.isOpen y)).subset _))

/-- A locally refined cell stays inside its original cell. -/
theorem refinePartition_subset (p : OpenPartition (⋃ i, H i)) (x : ↥(⋃ i, H i)) :
    (refinePartition H hH p).cell x ⊆ p.cell x :=
  (chosenCellRefinement H hH (p.cell x) (p.isOpen x)).subset _

/-- A bad refined cell has a strictly smaller coordinate supremum. -/
theorem refinePartition_progress (p : OpenPartition (⋃ i, H i)) (x : ↥(⋃ i, H i))
    (hbad : ¬GoodCell H ((refinePartition H hH p).cell x)) :
    ∃ k, upper ((refinePartition H hH p).cell x) k < upper (p.cell x) k :=
  (chosenCellRefinement H hH (p.cell x) (p.isOpen x)).progress _ hbad

end TopologyByExample.RudinDowker
end

/-! ## Refinement through the countable ordinals -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

variable {ι : Type*} (H : ι → Set Space) (hH : IsDiscreteFamily H)

/-- Disjoint open refinements indexed by the countable ordinals. -/
def partitionSequence : Index 0 → OpenPartition (⋃ i, H i) :=
  wellFounded_lt.fix fun a prev ↦ refinePartition H hH
    (commonPartition (fun b : Iio a ↦ prev b.val b.property))

/-- The defining recursion equation for the partitions. -/
theorem partitionSequence_eq (a : Index 0) :
    partitionSequence H hH a = refinePartition H hH
      (commonPartition (fun b : Iio a ↦ partitionSequence H hH b.val)) := by
  rw [partitionSequence, WellFounded.fix_eq]

/-- A later cell lies inside every earlier cell selected by the same point. -/
theorem partitionSequence_subset {a b : Index 0} (hba : b < a) (x : ↥(⋃ i, H i)) :
    (partitionSequence H hH a).cell x ⊆ (partitionSequence H hH b).cell x := by
  rw [partitionSequence_eq H hH a]
  exact (refinePartition_subset H hH
    (commonPartition (fun c : Iio a ↦ partitionSequence H hH c.val)) x).trans
    (commonPartition_subset (fun c : Iio a ↦ partitionSequence H hH c.val) x ⟨b, hba⟩)

/-- If a later cell is bad, some coordinate supremum has strictly decreased
relative to every earlier cell selected by the same point. -/
theorem partitionSequence_progress {a b : Index 0} (hba : b < a) (x : ↥(⋃ i, H i))
    (hbad : ¬GoodCell H ((partitionSequence H hH a).cell x)) :
    ∃ k, upper ((partitionSequence H hH a).cell x) k <
      upper ((partitionSequence H hH b).cell x) k := by
  rw [partitionSequence_eq H hH a] at hbad ⊢
  obtain ⟨k, hk⟩ := refinePartition_progress H hH
    (commonPartition (fun c : Iio a ↦ partitionSequence H hH c.val)) x hbad
  exact ⟨k, hk.trans_le (upper_mono
    (commonPartition_subset (fun c : Iio a ↦ partitionSequence H hH c.val) x ⟨b, hba⟩) k)⟩

/-- Every point eventually belongs to a cell meeting at most one family member. -/
theorem exists_good_partition_cell (x : ↥(⋃ i, H i)) :
    ∃ a : Index 0, GoodCell H ((partitionSequence H hH a).cell x) := by
  classical
  let rank : Index 0 → ℕ → Ordinal.{0} := fun a k ↦
    ordinal (upper ((partitionSequence H hH a).cell x) k)
  have minima (k : ℕ) : ∃ a : Index 0, ∀ b, rank a k ≤ rank b k := by
    obtain ⟨v, ⟨a, rfl⟩, hmin⟩ := wellFounded_lt.has_min
      (range (fun a ↦ rank a k)) (range_nonempty _)
    exact ⟨a, fun b ↦ le_of_not_gt (hmin _ (mem_range_self b))⟩
  choose a ha using minima
  obtain ⟨b, hb⟩ := exists_index_above (n := 0) (by simp) a
  obtain ⟨c, hbc⟩ := exists_gt b
  refine ⟨c, ?_⟩
  by_contra hbad
  obtain ⟨k, hk⟩ := partitionSequence_progress H hH hbc x hbad
  have hba : rank b k ≤ rank (a k) k := ordinal_le_ordinal.2
    (upper_mono (partitionSequence_subset H hH (hb k) x) k)
  have hmin : rank b k ≤ rank c k := hba.trans (ha k c)
  exact (ordinal_lt_ordinal.2 hk).not_ge hmin

/-- A cell at a later stage either lies inside an earlier selected cell or is
disjoint from it, even when selected by different points. -/
theorem partitionSequence_subset_or_disjoint {a b : Index 0} (hab : a ≤ b)
    (x y : ↥(⋃ i, H i)) :
    (partitionSequence H hH b).cell y ⊆ (partitionSequence H hH a).cell x ∨
      Disjoint ((partitionSequence H hH a).cell x) ((partitionSequence H hH b).cell y) := by
  have hsub : (partitionSequence H hH b).cell y ⊆ (partitionSequence H hH a).cell y := by
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact partitionSequence_subset H hH hlt y
    · exact subset_rfl
  rcases (partitionSequence H hH a).eq_or_disjoint x y with he | hd
  · exact Or.inl (he.symm ▸ hsub)
  · exact Or.inr (hd.mono_right hsub)

end TopologyByExample.RudinDowker
end

/-! ## Collectionwise normality and the Dowker property -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal Ordinal

namespace TopologyByExample.RudinDowker

variable {ι : Type*} (H : ι → Set Space) (hH : IsDiscreteFamily H)

/-- The union of all good partition cells meeting one member of the family. -/
def goodNeighbourhood (i : ι) : Set Space :=
  ⋃ a : Index 0, ⋃ x : ↥(⋃ j, H j),
    ⋃ (_ : GoodCell H ((partitionSequence H hH a).cell x)),
    ⋃ (_ : (((partitionSequence H hH a).cell x) ∩ H i).Nonempty),
      (partitionSequence H hH a).cell x

/-- The expansion of a family member is open. -/
theorem isOpen_goodNeighbourhood (i : ι) : IsOpen (goodNeighbourhood H hH i) :=
  isOpen_iUnion fun a ↦ isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦
    isOpen_iUnion fun _ ↦ (partitionSequence H hH a).isOpen x

/-- Every member is contained in its expansion. -/
theorem subset_goodNeighbourhood (i : ι) : H i ⊆ goodNeighbourhood H hH i := by
  intro x hx
  let y : ↥(⋃ j, H j) := ⟨x, mem_iUnion.2 ⟨i, hx⟩⟩
  obtain ⟨a, ha⟩ := exists_good_partition_cell H hH y
  have hy := (partitionSequence H hH a).mem y
  exact mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨y, mem_iUnion.2 ⟨ha,
    mem_iUnion.2 ⟨⟨x, hy, hx⟩, hy⟩⟩⟩⟩

/-- Intersecting good cells cannot be assigned to different members. -/
theorem good_cells_same_member {a b : Index 0} (x y : ↥(⋃ j, H j))
    (hxgood : GoodCell H ((partitionSequence H hH a).cell x))
    (hygood : GoodCell H ((partitionSequence H hH b).cell y)) {i j : ι}
    (hxi : (((partitionSequence H hH a).cell x) ∩ H i).Nonempty)
    (hyj : (((partitionSequence H hH b).cell y) ∩ H j).Nonempty)
    (hint : (((partitionSequence H hH a).cell x) ∩
      ((partitionSequence H hH b).cell y)).Nonempty) : i = j := by
  have ordered {a b : Index 0} (hab : a ≤ b) (x y : ↥(⋃ j, H j))
      (hg : GoodCell H ((partitionSequence H hH a).cell x)) {i j : ι}
      (hi : (((partitionSequence H hH a).cell x) ∩ H i).Nonempty)
      (hj : (((partitionSequence H hH b).cell y) ∩ H j).Nonempty)
      (he : (((partitionSequence H hH a).cell x) ∩
        ((partitionSequence H hH b).cell y)).Nonempty) : i = j := by
    rcases partitionSequence_subset_or_disjoint H hH hab x y with hsub | hd
    · exact hg i j hi (hj.mono (inter_subset_inter_left _ hsub))
    · obtain ⟨z, hza, hzb⟩ := he
      exact False.elim (disjoint_left.1 hd hza hzb)
  rcases le_total a b with hab | hba
  · exact ordered hab x y hxgood hxi hyj hint
  · exact (ordered hba y x hygood hyj hxi (by simpa only [inter_comm] using hint)).symm

/-- The expansions of distinct family members are disjoint. -/
theorem pairwiseDisjoint_goodNeighbourhood :
    Pairwise (fun i j ↦ Disjoint (goodNeighbourhood H hH i) (goodNeighbourhood H hH j)) := by
  intro i j hij
  rw [disjoint_left]
  intro z hzi hzj
  obtain ⟨a, hz⟩ := mem_iUnion.1 hzi
  obtain ⟨x, hz⟩ := mem_iUnion.1 hz
  obtain ⟨hxgood, hz⟩ := mem_iUnion.1 hz
  obtain ⟨hxi, hzx⟩ := mem_iUnion.1 hz
  obtain ⟨b, hz⟩ := mem_iUnion.1 hzj
  obtain ⟨y, hz⟩ := mem_iUnion.1 hz
  obtain ⟨hygood, hz⟩ := mem_iUnion.1 hz
  obtain ⟨hyj, hzy⟩ := mem_iUnion.1 hz
  exact hij (good_cells_same_member H hH x y hxgood hygood hxi hyj ⟨z, hzx, hzy⟩)

include hH in
/-- **Rudin's collectionwise-normality theorem.** Every discrete family admits
pairwise disjoint open expansions. In particular this holds for every discrete
family of closed subsets, with no restriction on its index cardinality. -/
theorem collectionwise_normal :
    ∃ U : ι → Set Space, (∀ i, IsOpen (U i)) ∧ (∀ i, H i ⊆ U i) ∧
      Pairwise (fun i j ↦ Disjoint (U i) (U j)) :=
  ⟨goodNeighbourhood H hH, isOpen_goodNeighbourhood H hH,
    subset_goodNeighbourhood H hH, pairwiseDisjoint_goodNeighbourhood H hH⟩

instance : NormalSpace Space where
  normal A B hA hB hAB := by
    let H : Bool → Set Space := fun i ↦ if i then B else A
    have hpair : Pairwise (fun i j ↦ Disjoint (H i) (H j)) := by
      intro i j hij
      cases i <;> cases j
      · exact False.elim (hij rfl)
      · exact hAB
      · exact hAB.symm
      · exact False.elim (hij rfl)
    have hclosed : ∀ J : Set Bool, IsClosed (⋃ i ∈ J, H i) := by
      intro J
      have h : IsClosed (⋃ i : J, H i.val) := isClosed_iUnion_of_finite (fun i ↦ by
        cases i.val <;> assumption)
      simpa only [iUnion_subtype] using h
    have hdisc := isDiscreteFamily_of_pairwiseDisjoint_of_isClosed_biUnion hpair hclosed
    obtain ⟨U, hUo, hHU, hUU⟩ := collectionwise_normal H hdisc
    exact ⟨U false, U true, hUo false, hUo true, hHU false, hHU true,
      hUU (by decide : false ≠ true)⟩

/-- The product of Rudin's normal Hausdorff space with the unit interval is not normal. -/
theorem not_normalSpace_prod_unitInterval : ¬NormalSpace (Space × unitInterval) :=
  TopologyByExample.not_normalSpace_prod_unitInterval_of_not_countablyParacompactSpace
    not_countablyParacompactSpace

end TopologyByExample.RudinDowker
end
