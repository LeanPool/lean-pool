/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Connected.LocallyConnected
public import LeanPool.TopologyByExample.Spaces.MisraPart02
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Theorems.Category

/-!
# Misra's spaces and related constructions (part 4)

Consolidated module combining the following components:
- `MisraSparseTopology`: Hausdorffness and stage embeddings of the sparse Misra limit
- `MisraSparseCardinality`: Cardinality of the sparse Misra limit
- `MisraSparseCategory`: Category of the sparse Misra limit
- `MisraSparseLocalConnectedness`: Failure of local connectedness in the sparse limit
- `MisraSparseMetacompactness`: Metacompactness of the sparse limit
- `MisraSparseRegularOpen`: Regular-open refinement tools for sparse attachments
- `MisraSparseRefinements`: Clipped regular-open extensions in the sparse Misra limit
- `MisraSparseStageDisconnectedness`: Total disconnectedness of finite sparse stages

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## Hausdorffness and stage embeddings of the sparse Misra limit -/

section
open Set Topology

namespace TopologyByExample.MisraSparse
open MisraAttachment

/-- The carrier of a finite sparse attachment stage. -/
abbrev Stage (e : OmegaOne → OmegaOne) (n : ℕ) := (layer e n).Carrier

variable (e : OmegaOne → OmegaOne)

/-- Each sparse bonding map is a closed embedding. -/
theorem isClosedEmbedding_step (n : ℕ) : IsClosedEmbedding (step e n) :=
  isClosedEmbedding_base (attachment e (layer e n))

/-- Each finite-stage map to the sparse limit is continuous. -/
theorem continuous_toLimit (n : ℕ) : Continuous (toLimit e n) :=
  continuous_quot_mk.comp continuous_sigmaMk

/-- Successive-stage maps agree along the bonding map. -/
theorem toLimit_step (n : ℕ) (x : Stage e n) :
    toLimit e n x = toLimit e (n + 1) (step e n x) := Quot.sound (Rel.step n x)

/-- Carry a point from one finite stage to any later stage. -/
noncomputable def advance {n m : ℕ} (h : n ≤ m) (x : Stage e n) : Stage e m :=
  Nat.leRecOn h (fun {k} ↦ step e k) x

@[simp] theorem advance_self (n : ℕ) (x : Stage e n) : advance e (le_refl n) x = x :=
  Nat.leRecOn_self x

/-- Advancing one more stage applies the bonding map. -/
theorem advance_succ {n m : ℕ} (h : n ≤ m) (x : Stage e n) :
    advance e (h.trans (Nat.le_succ m)) x = step e m (advance e h x) := Nat.leRecOn_succ h x

/-- Starting after the first bonding map gives the same later point. -/
theorem advance_succ_left {n m : ℕ} (h : n + 1 ≤ m) (x : Stage e n) :
    advance e h (step e n x) = advance e ((Nat.le_succ n).trans h) x :=
  Nat.leRecOn_succ_left x h

/-- Iterated bonding maps are continuous. -/
theorem continuous_advance {n m : ℕ} (h : n ≤ m) : Continuous (advance e h) := by
  induction m, h using Nat.le_induction with
  | base =>
    have he : advance e (le_refl n) = (id : Stage e n → Stage e n) := funext (advance_self e n)
    rw [he]
    exact continuous_id
  | succ m h ih =>
    simpa only [show advance e (h.trans (Nat.le_succ m)) = step e m ∘ advance e h from
      funext (advance_succ e h)] using (isClosedEmbedding_step e m).continuous.comp ih

/-- Advancing a point does not change its image in the limit. -/
theorem toLimit_advance {n m : ℕ} (h : n ≤ m) (x : Stage e n) :
    toLimit e m (advance e h x) = toLimit e n x := by
  induction m, h using Nat.le_induction with
  | base => simp only [advance_self e]
  | succ m h ih =>
    rw [advance_succ e h, ← toLimit_step e]
    exact ih

/-- Extend a subset through all subsequent stages by apex tails. -/
noncomputable def forward {n m : ℕ} (h : n ≤ m) (U : Set (Stage e n)) : Set (Stage e m) :=
  Nat.leRecOn h (fun {k} V ↦ (tailPatch (attachment e (layer e k)) V ⊥).set) U

@[simp] theorem forward_self (n : ℕ) (U : Set (Stage e n)) : forward e (le_refl n) U = U :=
  Nat.leRecOn_self (motive := fun k ↦ Set (Stage e k)) U

/-- The next extension is the tail patch of the current extension. -/
theorem forward_succ {n m : ℕ} (h : n ≤ m) (U : Set (Stage e n)) :
    forward e (h.trans (Nat.le_succ m)) U =
      (tailPatch (attachment e (layer e m)) (forward e h U) ⊥).set :=
  Nat.leRecOn_succ (motive := fun k ↦ Set (Stage e k)) h U

/-- Forward extensions of open sets are open. -/
theorem isOpen_forward {n m : ℕ} (h : n ≤ m) {U : Set (Stage e n)} (hU : IsOpen U) :
    IsOpen (forward e h U) := by
  induction m, h using Nat.le_induction with
  | base => simpa only [forward_self e] using hU
  | succ m h ih =>
    rw [forward_succ e h]
    exact isOpen_tailPatch (attachment e (layer e m)) ih ⊥

/-- Forward extensions of disjoint sets remain disjoint. -/
theorem disjoint_forward {n m : ℕ} (h : n ≤ m) {U V : Set (Stage e n)}
    (hUV : Disjoint U V) : Disjoint (forward e h U) (forward e h V) := by
  induction m, h using Nat.le_induction with
  | base => simpa only [forward_self e] using hUV
  | succ m h ih =>
    rw [forward_succ e h, forward_succ e h]
    exact disjoint_tailPatch (attachment e (layer e m)) ih ⊥ ⊥

/-- A subset at one stage determines compatible subsets at all stages. -/
noncomputable def thread (n : ℕ) (U : Set (Stage e n)) (k : ℕ) : Set (Stage e k) :=
  if h : n ≤ k then forward e h U else advance e (Nat.le_of_lt (Nat.lt_of_not_ge h)) ⁻¹' U

@[simp] theorem thread_self (n : ℕ) (U : Set (Stage e n)) : thread e n U n = U := by
  simp [thread]

/-- Successive members of a thread have exactly matching traces. -/
theorem thread_compatible (n : ℕ) (U : Set (Stage e n)) (k : ℕ) :
    step e k ⁻¹' thread e n U (k + 1) = thread e n U k := by
  by_cases h : n ≤ k
  · rw [thread, dite_eq_left (h.trans (Nat.le_succ k)), thread, dite_eq_left h, forward_succ e h]
    rfl
  · by_cases h' : n ≤ k + 1
    · have heq : n = k + 1 := by omega
      subst n
      rw [thread_self e, thread, dite_eq_right h]
      congr 1
      funext x
      exact ((advance_succ e (le_refl k) x).trans (congrArg (step e k) (advance_self e k x))).symm
    · rw [thread, dite_eq_right h', thread, dite_eq_right h]
      ext x
      exact congrArg (fun y ↦ y ∈ U) (advance_succ_left e (by omega) x) |> Iff.of_eq

/-- Every member of the thread of an open set is open. -/
theorem isOpen_thread (n : ℕ) {U : Set (Stage e n)} (hU : IsOpen U) (k : ℕ) :
    IsOpen (thread e n U k) := by
  unfold thread
  split_ifs with h
  · exact isOpen_forward e h hU
  · exact hU.preimage (continuous_advance e _)

/-- Threads of disjoint sets are pointwise disjoint. -/
theorem disjoint_thread (n : ℕ) {U V : Set (Stage e n)} (hUV : Disjoint U V) (k : ℕ) :
    Disjoint (thread e n U k) (thread e n V k) := by
  unfold thread
  split_ifs with h
  · exact disjoint_forward e h hUV
  · exact hUV.preimage _

/-- Descend a compatible thread to a subset of the limit. -/
noncomputable def limitSet (n : ℕ) (U : Set (Stage e n)) : Set (Limit e) :=
  Set.ofPred <| Quot.lift (fun p : Σ k, Stage e k ↦ p.2 ∈ thread e n U p.1) (by
    intro a b h
    cases h with
    | step k x =>
      exact congrArg (fun V : Set (Stage e k) ↦ x ∈ V) (thread_compatible e n U k).symm)

/-- The trace of a limit subset on each stage is its thread member. -/
@[simp] theorem preimage_limitSet (n : ℕ) (U : Set (Stage e n)) (k : ℕ) :
    toLimit e k ⁻¹' limitSet e n U = thread e n U k := rfl

/-- The limit extension has the original prescribed trace. -/
theorem preimage_limitSet_self (n : ℕ) (U : Set (Stage e n)) :
    toLimit e n ⁻¹' limitSet e n U = U := thread_self e n U

/-- Open stage subsets extend to open limit subsets. -/
theorem isOpen_limitSet (n : ℕ) {U : Set (Stage e n)} (hU : IsOpen U) :
    IsOpen (limitSet e n U) := by
  apply (isQuotientMap_quot_mk (r := (Rel e))).isOpen_preimage.mp
  exact isOpen_sigma_iff.2 (isOpen_thread e n hU)

/-- Disjoint stage subsets have disjoint limit extensions. -/
theorem disjoint_limitSet (n : ℕ) {U V : Set (Stage e n)} (hUV : Disjoint U V) :
    Disjoint (limitSet e n U) (limitSet e n V) := by
  apply disjoint_left.2
  intro z
  induction z using Quot.inductionOn with
  | h p => exact fun hu hv ↦ disjoint_left.1 (disjoint_thread e n hUV p.1) hu hv

instance : T2Space (Limit e) where
  t2 x y hxy := by
    induction x using Quot.inductionOn with
    | h p =>
      induction y using Quot.inductionOn with
      | h q =>
        rcases p with ⟨n, a⟩
        rcases q with ⟨m, b⟩
        let k := max n m
        let a' := advance e (le_max_left n m) a
        let b' := advance e (le_max_right n m) b
        have ha : toLimit e k a' = toLimit e n a := toLimit_advance e _ a
        have hb : toLimit e k b' = toLimit e m b := toLimit_advance e _ b
        have hab : a' ≠ b' := by
          intro h
          exact hxy (ha.symm.trans ((congrArg (toLimit e k) h).trans hb))
        obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
        refine ⟨limitSet e k U, limitSet e k V, isOpen_limitSet e k hU,
          isOpen_limitSet e k hV, ?_, ?_, disjoint_limitSet e k hUV⟩
        · change toLimit e n a ∈ limitSet e k U
          rw [← ha]
          exact (show a' ∈ toLimit e k ⁻¹' limitSet e k U from
            (preimage_limitSet_self e k U).symm ▸ haU)
        · change toLimit e m b ∈ limitSet e k V
          rw [← hb]
          exact (show b' ∈ toLimit e k ⁻¹' limitSet e k V from
            (preimage_limitSet_self e k V).symm ▸ hbV)

/-- Each finite stage has its original topology as a subspace of the limit. -/
theorem isInducing_toLimit (n : ℕ) : IsInducing (toLimit e n) := by
  constructor
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · intro hU
    exact ⟨limitSet e n U, isOpen_limitSet e n hU, preimage_limitSet_self e n U⟩
  · rintro ⟨V, hV, rfl⟩
    exact hV.preimage (continuous_toLimit e n)

/-- No two points of a finite stage are identified in the limit. -/
theorem toLimit_injective (n : ℕ) : Function.Injective (toLimit e n) := by
  intro x y h
  by_contra hxy
  let U : Set (Stage e n) := {y}ᶜ
  have hx : toLimit e n x ∈ limitSet e n U := by
    change x ∈ toLimit e n ⁻¹' limitSet e n U
    rw [preimage_limitSet_self e]
    exact hxy
  have hy : toLimit e n y ∉ limitSet e n U := by
    change y ∉ toLimit e n ⁻¹' limitSet e n U
    rw [preimage_limitSet_self e]
    exact fun h ↦ h rfl
  exact hy (h ▸ hx)

/-- Every finite stage embeds into the limit. -/
theorem isEmbedding_toLimit (n : ℕ) : IsEmbedding (toLimit e n) :=
  ⟨isInducing_toLimit e n, toLimit_injective e n⟩

/-- Each composite of finite-stage bonding maps is a closed embedding. -/
theorem isClosedEmbedding_advance {n m : ℕ} (h : n ≤ m) :
    IsClosedEmbedding (advance e h) := by
  induction m, h using Nat.le_induction with
  | base =>
    have he : advance e (le_refl n) = (id : Stage e n → Stage e n) := funext (advance_self e n)
    rw [he]
    exact IsClosedEmbedding.id
  | succ m h ih =>
    have he : advance e (h.trans (Nat.le_succ m)) = step e m ∘ advance e h :=
      funext (advance_succ e h)
    rw [he]
    exact (isClosedEmbedding_step e m).comp ih

/-- A stage's image meets a later stage in exactly its finite bonding image. -/
theorem preimage_range_toLimit_of_le {n m : ℕ} (h : n ≤ m) :
    toLimit e m ⁻¹' range (toLimit e n) = range (advance e h) := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, (toLimit_injective e m) ?_⟩
    exact (toLimit_advance e h y).trans hy
  · rintro ⟨y, rfl⟩
    exact ⟨y, (toLimit_advance e h y).symm⟩

/-- Every earlier stage lies in the image of a later stage. -/
theorem preimage_range_toLimit_of_ge {n m : ℕ} (h : m ≤ n) :
    toLimit e m ⁻¹' range (toLimit e n) = univ := by
  apply eq_univ_of_forall
  intro x
  exact ⟨advance e h x, toLimit_advance e h x⟩

/-- Every finite stage has closed image in the limit. -/
theorem isClosed_range_toLimit (n : ℕ) : IsClosed (range (toLimit e n)) := by
  apply (isQuotientMap_quot_mk (r := (Rel e))).isClosed_preimage.mp
  apply isClosed_sigma_iff.2
  intro m
  change IsClosed (toLimit e m ⁻¹' range (toLimit e n))
  rcases le_total n m with h | h
  · rw [preimage_range_toLimit_of_le e h]
    exact (isClosedEmbedding_advance e h).isClosed_range
  · rw [preimage_range_toLimit_of_ge e h]
    exact isClosed_univ

/-- Each finite stage is a closed subspace of the limit. -/
theorem isClosedEmbedding_toLimit (n : ℕ) : IsClosedEmbedding (toLimit e n) :=
  ⟨isEmbedding_toLimit e n, isClosed_range_toLimit e n⟩

/-- The closed initial E₀ obstructs countable paracompactness of the limit. -/
theorem not_countablyParacompactSpace : ¬CountablyParacompactSpace (Limit e) := by
  intro h
  let := h
  exact MisraE0.not_countablyParacompactSpace
    (isClosedEmbedding_toLimit e 0).countablyParacompactSpace

/-- The embedded initial E₀ obstructs Urysohn separation in every sparse limit. -/
theorem not_t25Space : ¬T25Space (Limit e) := by
  intro h
  let := h
  exact MisraE0.not_t25Space (isEmbedding_toLimit e 0).t25Space

end TopologyByExample.MisraSparse
end

/-! ## Cardinality of the sparse Misra limit -/

section
open Set Cardinal Topology

namespace TopologyByExample.MisraSparse
open MisraAttachment

/-- The ordinal edge indices have cardinality at most aleph one. -/
theorem cardinality_edge_le : #Edge ≤ aleph 1 := by
  let f : Edge → OmegaOne × OmegaOne × (Option Bool × Bool)
    | (none, b, β) => (⊥, β, none, b)
    | (some (s, α), b, β) => (α, β, some s, b)
  have hf : Function.Injective f := by
    rintro ⟨u, b, β⟩ ⟨v, c, γ⟩ h
    cases u <;> cases v <;>
      simp_all only [f, Prod.mk.injEq, Option.some.injEq, reduceCtorEq,
        and_false, false_and, and_true, true_and]
    exact Prod.ext h.2.2.1 h.1
  calc
    #Edge ≤ #(OmegaOne × OmegaOne × (Option Bool × Bool)) := mk_le_of_injective hf
    _ ≤ aleph 1 * (aleph 1 * aleph0) := by
      simp only [mk_prod, lift_id, OrdinalCardinalities.omegaOne]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl mk_le_aleph0)
    _ = aleph 1 := by
      rw [mul_eq_left (aleph0_le_aleph _) (aleph0_le_aleph _) aleph0_ne_zero]
      exact mul_eq_self (aleph0_le_aleph _)

variable (e : OmegaOne → OmegaOne)

/-- At most aleph one copies are designated at each finite stage. -/
theorem cardinality_copies_le (n : ℕ) : #(layer e n).Copies ≤ aleph 1 := by
  induction n with
  | zero =>
    exact (show #Unit ≤ aleph0 from mk_le_aleph0).trans (aleph0_le_aleph _)
  | succ n ih =>
    change #((layer e n).Copies × Edge) ≤ aleph 1
    rw [mk_prod, lift_id, lift_id]
    exact (mul_le_mul' ih cardinality_edge_le).trans_eq (mul_eq_self (aleph0_le_aleph _))

/-- Every finite sparse stage has cardinality aleph one. -/
theorem cardinality_stage (n : ℕ) : #(Stage e n) = aleph 1 := by
  induction n with
  | zero => exact MisraE0.cardinality
  | succ n ih =>
    apply le_antisymm
    · have hq := mk_le_of_surjective (Quot.exists_rep (r := MisraAttachment.Rel
        (attachment e (layer e n))))
      calc
        #(Stage e (n + 1)) ≤ #(Stage e n ⊕ (Σ _ : (layer e (n + 1)).Copies, MisraE0)) := hq
        _ = #(Stage e n) + #(layer e (n + 1)).Copies * #MisraE0 := by
          rw [mk_sum, lift_id, lift_id,
            mk_congr (Equiv.sigmaEquivProd (layer e (n + 1)).Copies MisraE0), mk_prod,
            lift_id, lift_id]
        _ ≤ aleph 1 + aleph 1 * aleph 1 := by
          rw [ih, MisraE0.cardinality]
          exact add_le_add le_rfl (mul_le_mul' (cardinality_copies_le e (n + 1)) le_rfl)
        _ = aleph 1 := by
          rw [mul_eq_self (aleph0_le_aleph _), add_eq_self (aleph0_le_aleph _)]
    · rw [← ih]
      exact mk_le_of_injective (isClosedEmbedding_step e n).injective

/-- The sparse quotient limit has cardinality aleph one. -/
theorem cardinality_limit : #(Limit e) = aleph 1 := by
  apply le_antisymm
  · calc
      #(Limit e) ≤ #(Σ n, Stage e n) := mk_le_of_surjective (Quot.exists_rep (r := Rel e))
      _ = aleph 1 := by
        rw [mk_sigma]
        simp only [cardinality_stage]
        rw [sum_const, mk_nat, mul_comm]
        simp only [lift_id]
        exact mul_eq_left (aleph0_le_aleph _) (aleph0_le_aleph _) aleph0_ne_zero
  · rw [← MisraE0.cardinality]
    exact mk_le_of_injective (toLimit_injective e 0)

/-- Countable compactness would force this Hausdorff P-space to be finite. -/
theorem not_countablyCompactSpace : ¬CountablyCompactSpace (Limit e) := by
  intro h
  let := h
  let := PSpace.finite_of_countablyCompactSpace (X := Limit e)
  have hc : #(Limit e) ≤ aleph0 := mk_le_aleph0
  rw [cardinality_limit] at hc
  exact aleph0_lt_aleph_one.not_ge hc

/-- The singletons of an initial row extend to an uncountable family of disjoint open sets. -/
theorem not_countableChainCondition :
    ¬∀ S : Set (Set (Limit e)), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable := by
  let U : OmegaOne → Set (Limit e) := fun β ↦ limitSet e 0 {MisraE0.cell false ⊥ β}
  have hinj : Function.Injective U := by
    intro β γ h
    have he := congrArg (fun V : Set (Limit e) ↦ toLimit e 0 ⁻¹' V) h
    have hc : ({MisraE0.cell false ⊥ β} : Set (Stage e 0)) = {MisraE0.cell false ⊥ γ} := by
      simpa only [U, preimage_limitSet_self] using he
    exact (MisraE0.cell.inj (singleton_injective hc)).2.2
  have ho : ∀ β, IsOpen (U β) := fun β ↦
    isOpen_limitSet e 0 (MisraE0.isOpen_singleton_cell false ⊥ β)
  have hn : ∀ β, (U β).Nonempty := by
    intro β
    refine ⟨toLimit e 0 (MisraE0.cell false ⊥ β), ?_⟩
    change MisraE0.cell false ⊥ β ∈ toLimit e 0 ⁻¹' U β
    rw [show U β = limitSet e 0 {MisraE0.cell false ⊥ β} from rfl, preimage_limitSet_self]
    exact mem_singleton _
  intro h
  have hc : (range U).Countable := h _ (by
    rintro _ ⟨β, rfl⟩
    exact ⟨ho β, hn β⟩) (by
    rintro _ ⟨β, rfl⟩ _ ⟨γ, rfl⟩ hne
    apply disjoint_limitSet e 0
    apply disjoint_singleton.2
    intro he
    exact hne (congrArg U (MisraE0.cell.inj he).2.2))
  exact not_countable_univ (countable_of_injective_of_countable_image hinj.injOn
    (by simpa using hc))

end TopologyByExample.MisraSparse
end

/-! ## Category of the sparse Misra limit -/

section
open Set Topology

namespace TopologyByExample.MisraSparse
open MisraAttachment

/-- Every nonempty open subset of E₀ contains a cell. -/
theorem exists_cell_mem {U : Set MisraE0} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ s α β, MisraE0.cell s α β ∈ U := by
  obtain ⟨x, hx⟩ := hne
  cases x with
  | cell s α β => exact ⟨s, α, β, hx⟩
  | row α =>
    obtain ⟨β, hβ, _⟩ := (hU.1 α hx false).exists_mem_inter (hU.1 α hx false)
    exact ⟨false, α, β, hβ⟩
  | apex s =>
    obtain ⟨δ, hδ⟩ := hU.2 s hx
    obtain ⟨α, hα⟩ := exists_gt δ
    obtain ⟨β, hβ, _⟩ := (hδ α hα).exists_mem_inter (hδ α hα)
    exact ⟨s, α, β, hβ⟩

variable (e : OmegaOne → OmegaOne)

/-- The designated copy maps at every finite stage are continuous. -/
theorem continuous_layer_copy (n : ℕ) (i : (layer e n).Copies) :
    Continuous ((layer e n).copyMap i) := by
  cases n with
  | zero => exact continuous_id
  | succ n => exact continuous_copy (attachment e (layer e n)) i

/-- An open set containing an attached endpoint contains a fresh cell of that copy. -/
theorem exists_fresh_cell_of_endpoint (n : ℕ) (i : (layer e (n + 1)).Copies)
    {U : Set (Stage e (n + 1))} (hU : IsOpen U)
    (hx : step e n (attachment e (layer e n) i false) ∈ U) :
    ∃ s α β, (layer e (n + 1)).copyMap i (MisraE0.cell s α β) ∈ U := by
  have hV := hU.preimage (continuous_copy (attachment e (layer e n)) i)
  have ha : MisraE0.apex false ∈ copy (attachment e (layer e n)) i ⁻¹' U := by
    change copy (attachment e (layer e n)) i (MisraE0.apex false) ∈ U
    exact (copy_apex (attachment e (layer e n)) i false).symm ▸ hx
  exact exists_cell_mem hV ⟨_, ha⟩

/-- Every nonempty open stage subset meets a cell in a designated copy. -/
theorem exists_designated_cell (n : ℕ) {U : Set (Stage e n)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ i s α β, (layer e n).copyMap i (MisraE0.cell s α β) ∈ U := by
  induction n with
  | zero =>
    obtain ⟨s, α, β, h⟩ := exists_cell_mem hU hne
    exact ⟨(), s, α, β, h⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := hne
    rcases base_or_new (attachment e (layer e n)) x with ⟨y, rfl⟩ | ⟨i, y, _, rfl⟩
    · obtain ⟨i, s, α, β, hi⟩ := ih
        (hU.preimage (isClosedEmbedding_step e n).continuous) ⟨y, hx⟩
      let j : (layer e (n + 1)).Copies := (i, some (s, α), true, β)
      have hj : attachment e (layer e n) j false =
          (layer e n).copyMap i (MisraE0.cell s α β) := rfl
      obtain ⟨t, γ, δ, hh⟩ := exists_fresh_cell_of_endpoint e n j hU (hj.symm ▸ hi)
      exact ⟨j, t, γ, δ, hh⟩
    · obtain ⟨s, α, β, hh⟩ := exists_cell_mem
        (hU.preimage (continuous_copy (attachment e (layer e n)) i)) ⟨y, hx⟩
      exact ⟨i, s, α, β, hh⟩

/-- Every nonempty open subset meeting the old stage contains a genuinely new point. -/
theorem exists_new_mem (n : ℕ) (x : Stage e n) {U : Set (Stage e (n + 1))}
    (hU : IsOpen U) (hx : step e n x ∈ U) :
    ∃ z ∈ U, z ∉ range (step e n) := by
  obtain ⟨i, s, α, β, hi⟩ := exists_designated_cell e n
    (hU.preimage (isClosedEmbedding_step e n).continuous) ⟨x, hx⟩
  let j : (layer e (n + 1)).Copies := (i, some (s, α), true, β)
  have hj : attachment e (layer e n) j false =
      (layer e n).copyMap i (MisraE0.cell s α β) := rfl
  obtain ⟨t, γ, δ, hh⟩ := exists_fresh_cell_of_endpoint e n j hU (hj.symm ▸ hi)
  refine ⟨(layer e (n + 1)).copyMap j (MisraE0.cell t γ δ), hh, ?_⟩
  rintro ⟨a, ha⟩
  have he := congrArg (oldLabel (attachment e (layer e n))) ha
  change (some a : Option (Stage e n)) = none at he
  contradiction

/-- Every finite stage has empty interior in the limit. -/
theorem interior_range_toLimit (n : ℕ) : interior (range (toLimit e n)) = ∅ := by
  apply eq_empty_iff_forall_notMem.2
  intro z hz
  obtain ⟨x, rfl⟩ := interior_subset hz
  let U : Set (Stage e (n + 1)) := toLimit e (n + 1) ⁻¹' interior (range (toLimit e n))
  have hU : IsOpen U := isOpen_interior.preimage (continuous_toLimit e (n + 1))
  have hx : step e n x ∈ U := by
    change toLimit e (n + 1) (step e n x) ∈ interior (range (toLimit e n))
    rwa [← toLimit_step e]
  obtain ⟨y, hy, hnew⟩ := exists_new_mem e n x hU hx
  apply hnew
  have hr : y ∈ toLimit e (n + 1) ⁻¹' range (toLimit e n) := by
    change toLimit e (n + 1) y ∈ range (toLimit e n)
    exact interior_subset (show toLimit e (n + 1) y ∈ interior (range (toLimit e n)) from hy)
  rw [preimage_range_toLimit_of_le e (Nat.le_succ n)] at hr
  obtain ⟨a, ha⟩ := hr
  refine ⟨a, ?_⟩
  have he : advance e (Nat.le_succ n) a = step e n a := by
    rw [advance_succ e (le_refl n), advance_self e]
  exact he.symm.trans ha

/-- Each finite stage is nowhere dense in the limit. -/
theorem isNowhereDense_range_toLimit (n : ℕ) : IsNowhereDense (range (toLimit e n)) := by
  change interior (closure (range (toLimit e n))) = ∅
  rw [(isClosed_range_toLimit e n).closure_eq]
  exact interior_range_toLimit e n

/-- The finite-stage images cover the limit. -/
theorem iUnion_range_toLimit : ⋃ n, range (toLimit e n) = (univ : Set (Limit e)) := by
  apply eq_univ_of_forall
  intro z
  induction z using Quot.inductionOn with
  | h p => exact mem_iUnion.2 ⟨p.1, p.2, rfl⟩

/-- The sparse limit is meagre, being a countable union of closed nowhere dense stages. -/
theorem isMeagre_univ : IsMeagre (univ : Set (Limit e)) := by
  rw [← iUnion_range_toLimit e]
  exact isMeagre_iUnion (fun n ↦ (isNowhereDense_range_toLimit e n).isMeagre)

end TopologyByExample.MisraSparse
end

/-! ## Failure of local connectedness in the sparse limit -/

section
open Set Topology

namespace TopologyByExample.MisraSparse
open MisraAttachment

variable (e : OmegaOne → OmegaOne)

/-- Forward extension commutes with binary unions. -/
theorem forward_union {n m : ℕ} (h : n ≤ m) (U V : Set (Stage e n)) :
    forward e h (U ∪ V) = forward e h U ∪ forward e h V := by
  induction m, h using Nat.le_induction with
  | base => simp only [forward_self]
  | succ m h ih =>
    rw [forward_succ e h, forward_succ e h, forward_succ e h, ih, MisraAllPairs.tailPatch_union]
    rfl

/-- Extending through an intermediate stage gives the same final extension. -/
theorem forward_trans {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) (U : Set (Stage e n)) :
    forward e h' (forward e h U) = forward e (h.trans h') U := by
  induction k, h' using Nat.le_induction with
  | base => simp only [forward_self]
  | succ k hk ih => rw [forward_succ e hk, forward_succ e (h.trans hk), ih]

/-- Limit subsets are equal if their traces agree on all sufficiently late stages. -/
theorem eq_of_eventual_preimage_eq {A B : Set (Limit e)} (n : ℕ)
    (h : ∀ k, n ≤ k → toLimit e k ⁻¹' A = toLimit e k ⁻¹' B) : A = B := by
  ext z
  obtain ⟨⟨m, x⟩, hx⟩ := Quot.exists_rep z
  change toLimit e m x = z at hx
  let k := max n m
  let y := advance e (Nat.le_max_right n m) x
  have hy : toLimit e k y = z := (toLimit_advance e _ x).trans hx
  have he := congrArg (fun S : Set (Stage e k) ↦ y ∈ S) (h k (Nat.le_max_left n m))
  change (toLimit e k y ∈ A) = (toLimit e k y ∈ B) at he
  rw [hy] at he
  exact Iff.of_eq he

/-- Limit extension commutes with binary unions. -/
theorem limitSet_union (n : ℕ) (U V : Set (Stage e n)) :
    limitSet e n (U ∪ V) = limitSet e n U ∪ limitSet e n V := by
  apply eq_of_eventual_preimage_eq e n
  intro k h
  simp only [preimage_union, preimage_limitSet, thread, dite_eq_left h, forward_union e]

/-- Restarting a tail extension at a later trace leaves its limit subset unchanged. -/
theorem limitSet_forward {n m : ℕ} (h : n ≤ m) (U : Set (Stage e n)) :
    limitSet e m (forward e h U) = limitSet e n U := by
  apply eq_of_eventual_preimage_eq e m
  intro k hk
  simp only [preimage_limitSet, thread]
  rw [dite_eq_left hk, dite_eq_left (h.trans hk), forward_trans e]

/-- No connected open neighbourhood of an initial point fits inside its canonical tail extension. -/
theorem no_connected_open_neighbourhood (x : Stage e 0) {C : Set (Limit e)}
    (hC : IsOpen C) (hx : toLimit e 0 x ∈ C)
    (hsub : C ⊆ limitSet e 0 (univ : Set (Stage e 0))) : ¬IsPreconnected C := by
  classical
  let U : Set (Stage e 1) := forward e (Nat.zero_le 1) (univ : Set (Stage e 0))
  have hU : IsOpen U := isOpen_forward e _ isOpen_univ
  have htrace : limitSet e 1 U = limitSet e 0 (univ : Set (Stage e 0)) :=
    limitSet_forward e (Nat.zero_le 1) univ
  have hx1 : step e 0 x ∈ toLimit e 1 ⁻¹' C := by
    change toLimit e 1 (step e 0 x) ∈ C
    rwa [← toLimit_step e]
  obtain ⟨y, hyC, hynew⟩ := exists_new_mem e 0 x (hC.preimage (continuous_toLimit e 1)) hx1
  have hyx : y ≠ step e 0 x := fun h ↦ hynew ⟨x, h.symm⟩
  obtain ⟨W, hW, hyW, hxW⟩ : ∃ W : Set (Stage e 1), IsClopen W ∧ y ∈ W ∧ step e 0 x ∉ W := by
    rcases base_or_new (attachment e (layer e 0)) y with ⟨a, ha⟩ | ⟨i, z, hz, rfl⟩
    · exact False.elim (hynew ⟨a, ha.symm⟩)
    · exact exists_clopen_separator_new (attachment e (layer e 0)) i hz hyx
  let A := limitSet e 1 (U ∩ W)
  let B := limitSet e 1 (U ∩ Wᶜ)
  have hA : IsOpen A := isOpen_limitSet e 1 (hU.inter hW.isOpen)
  have hB : IsOpen B := isOpen_limitSet e 1 (hU.inter hW.isClosed.isOpen_compl)
  have hAB : Disjoint A B := disjoint_limitSet e 1 (by
    apply disjoint_left.2
    exact fun z hz hz' ↦ hz'.2 hz.2)
  have hcover : A ∪ B = limitSet e 0 (univ : Set (Stage e 0)) := by
    rw [← limitSet_union e]
    have he : (U ∩ W) ∪ (U ∩ Wᶜ) = U := by ext z; simp
    rw [he]
    exact htrace
  have hyU : y ∈ U := by
    have hm := hsub hyC
    rw [← htrace] at hm
    exact (preimage_limitSet_self e 1 U) ▸ hm
  have hxU : step e 0 x ∈ U := by
    have hm := hsub hx
    rw [toLimit_step e 0 x, ← htrace] at hm
    exact (preimage_limitSet_self e 1 U) ▸ hm
  have hya : toLimit e 1 y ∈ A := by
    change (y : Stage e 1) ∈ toLimit e 1 ⁻¹' limitSet e 1 (U ∩ W)
    exact (preimage_limitSet_self e 1 (U ∩ W)).symm ▸ ⟨hyU, hyW⟩
  have hxb : toLimit e 0 x ∈ B := by
    rw [toLimit_step e 0 x]
    change step e 0 x ∈ toLimit e 1 ⁻¹' limitSet e 1 (U ∩ Wᶜ)
    exact (preimage_limitSet_self e 1 (U ∩ Wᶜ)).symm ▸ ⟨hxU, hxW⟩
  intro hc
  have hs : C ⊆ A ∪ B := by rwa [hcover]
  rcases hc.subset_or_subset hA hB hAB hs with ha | hb
  · exact disjoint_left.1 hAB (ha hx) hxb
  · exact disjoint_left.1 hAB hya (hb hyC)

/-- The sparse Misra limit is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace (Limit e) := by
  intro h
  let := h
  let x : Stage e 0 := MisraE0.apex false
  let O := limitSet e 0 (univ : Set (Stage e 0))
  have hO : IsOpen O := isOpen_limitSet e 0 isOpen_univ
  have hx : toLimit e 0 x ∈ O := by
    change x ∈ toLimit e 0 ⁻¹' limitSet e 0 (univ : Set (Stage e 0))
    exact (preimage_limitSet_self e 0 (univ : Set (Stage e 0))).symm ▸ mem_univ x
  obtain ⟨C, hsub, hC, hxC, hc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 h (toLimit e 0 x) O (hO.mem_nhds hx)
  exact no_connected_open_neighbourhood e x hC hxC hsub hc.isPreconnected

end TopologyByExample.MisraSparse
end

/-! ## Metacompactness of the sparse limit -/

section
open Set Topology

namespace TopologyByExample.MisraSparse
open MisraAttachment

variable (e : OmegaOne → OmegaOne)

/-- Iterated tail extension preserves point finiteness. -/
theorem finite_forward_support {κ : Type*} {n m : ℕ} (h : n ≤ m)
    (U : κ → Set (Stage e n)) (hU : ∀ x, {i | x ∈ U i}.Finite) (x : Stage e m) :
    {i | x ∈ forward e h (U i)}.Finite := by
  induction m, h using Nat.le_induction with
  | base => simpa only [forward_self] using hU x
  | succ m h ih =>
    simp only [forward_succ e h]
    exact finite_tailPatch_support (attachment e (layer e m)) (fun i ↦ forward e h (U i)) ih ⊥ x

/-- Extending a point-finite family from a finite stage preserves point finiteness in the limit. -/
theorem finite_limitSet_support {κ : Type*} (n : ℕ) (U : κ → Set (Stage e n))
    (hU : ∀ x, {i | x ∈ U i}.Finite) (z : Limit e) : {i | z ∈ limitSet e n (U i)}.Finite := by
  induction z using Quot.inductionOn with
  | h p =>
    change {i | p.2 ∈ thread e n (U i) p.1}.Finite
    by_cases h : n ≤ p.1
    · simpa only [thread, dite_eq_left h] using finite_forward_support e h U hU p.2
    · simpa only [thread, dite_eq_right h, mem_preimage] using
        hU (advance e (Nat.le_of_lt (Nat.lt_of_not_ge h)) p.2)

/-- Indices for neighbourhood pieces born at a given stage. -/
def Birth (e : OmegaOne → OmegaOne) : ℕ → Type
  | 0 => MisraE0
  | n + 1 => (layer e (n + 1)).Copies × MisraE0

/-- The point associated with a birth index. -/
noncomputable def birthPoint : (n : ℕ) → Birth e n → Stage e n
  | 0 => id
  | n + 1 => fun p ↦ copy (attachment e (layer e n)) p.1 p.2

/-- Fixed neighbourhood pieces, omitting the apex pieces at positive birth stages. -/
noncomputable def birthPiece : (n : ℕ) → Birth e n → Set (Stage e n)
  | 0 => MisraE0.coverPart (fun _ ↦ univ)
  | n + 1 => fun p ↦ (freshPatch (attachment e (layer e n)) (fun _ _ ↦ univ) p.1 p.2).set

/-- Every birth piece is open in its stage. -/
theorem isOpen_birthPiece (n : ℕ) (i : Birth e n) : IsOpen (birthPiece e n i) := by
  cases n with
  | zero =>
    cases i with
    | apex s => exact isOpen_univ
    | row α => exact isOpen_univ.inter (MisraE0.isOpen_rowNhd α)
    | cell s α β => exact MisraE0.isOpen_singleton_cell s α β
  | succ n => exact isOpen_freshPatch (attachment e (layer e n)) _ (fun _ _ ↦ isOpen_univ) i.1 i.2

/-- Birth pieces form a point-finite indexed family at each stage. -/
theorem finite_birthPiece_support (n : ℕ) (x : Stage e n) :
    {i | x ∈ birthPiece e n i}.Finite := by
  cases n with
  | zero => exact MisraE0.finite_coverPart_support _ x
  | succ n => exact finite_freshPatch_support (attachment e (layer e n)) _ x

/-- Positive-stage birth pieces contain no point of the preceding stage. -/
theorem step_notMem_birthPiece (n : ℕ) (i : Birth e (n + 1)) (x : Stage e n) :
    step e n x ∉ birthPiece e (n + 1) i := notMem_empty x

/-- A subset avoiding the preceding stage has a limit extension avoiding all earlier stages. -/
theorem notMem_limitSet_of_old_trace_empty {n m : ℕ} (h : m ≤ n)
    {U : Set (Stage e (n + 1))} (hU : ∀ x, step e n x ∉ U) (x : Stage e m) :
    toLimit e m x ∉ limitSet e (n + 1) U := by
  intro hx
  have he : toLimit e (n + 1) (step e n (advance e h x)) = toLimit e m x :=
    (toLimit_step e n (advance e h x)).symm.trans (toLimit_advance e h x)
  have hm : step e n (advance e h x) ∈ toLimit e (n + 1) ⁻¹' limitSet e (n + 1) U := by
    change toLimit e (n + 1) (step e n (advance e h x)) ∈ limitSet e (n + 1) U
    rwa [he]
  rw [preimage_limitSet_self e] at hm
  exact hU _ hm

/-- A point represented at stage m belongs to no extension born after m. -/
theorem notMem_later_birthPiece {m n : ℕ} (h : m < n) (i : Birth e n) (x : Stage e m) :
    toLimit e m x ∉ limitSet e n (birthPiece e n i) := by
  cases n with
  | zero => omega
  | succ n =>
    exact notMem_limitSet_of_old_trace_empty e (n := n) (m := m) (by omega)
      (step_notMem_birthPiece e n i) x

/-- All extended birth families together are point finite in the limit. -/
theorem finite_all_birth_support (z : Limit e) :
    {p : Σ n, Birth e n | z ∈ limitSet e p.1 (birthPiece e p.1 p.2)}.Finite := by
  obtain ⟨⟨m, x⟩, hx⟩ := Quot.exists_rep z
  change toLimit e m x = z at hx
  have hf (n : ℕ) : {i | z ∈ limitSet e n (birthPiece e n i)}.Finite :=
    finite_limitSet_support e n (birthPiece e n) (finite_birthPiece_support e n) z
  apply ((finite_Iic m).biUnion (fun n _ ↦ (hf n).image (Sigma.mk n))).subset
  rintro ⟨n, i⟩ hi
  have hn : n ≤ m := by
    by_contra hn
    exact notMem_later_birthPiece e (Nat.lt_of_not_ge hn) i x (hx.symm ▸ hi)
  exact mem_iUnion₂.2 ⟨n, hn, ⟨i, hi, rfl⟩⟩

/-- Every limit point is the centre of a birth piece containing it. -/
theorem exists_birth_centre (z : Limit e) :
    ∃ n, ∃ i : Birth e n, toLimit e n (birthPoint e n i) = z ∧
      birthPoint e n i ∈ birthPiece e n i := by
  have hs (n : ℕ) (x : Stage e n) :
      ∃ k, ∃ i : Birth e k, toLimit e k (birthPoint e k i) = toLimit e n x ∧
        birthPoint e k i ∈ birthPiece e k i := by
    induction n with
    | zero =>
      refine ⟨0, x, rfl, ?_⟩
      cases x with
      | apex s => exact mem_univ _
      | row α =>
        refine ⟨mem_univ _, ?_⟩
        change MisraE0.row α ∈ MisraE0.rowNhd α
        simp [MisraE0.rowNhd]
      | cell s α β => exact mem_singleton _
    | succ n ih =>
      rcases base_or_new (attachment e (layer e n)) x with ⟨y, rfl⟩ | ⟨i, y, hy, rfl⟩
      · obtain ⟨k, i, hi, hmem⟩ := ih y
        exact ⟨k, i, hi.trans (toLimit_step e n y), hmem⟩
      · refine ⟨n + 1, (i, y), rfl, ?_⟩
        change copy (attachment e (layer e n)) i y ∈
          (freshPatch (attachment e (layer e n)) (fun _ _ ↦ univ) i y).set
        classical
        simpa [freshPatch, singlePatch] using mem_freshPart (fun _ ↦ univ) (fun _ ↦ mem_univ _) y hy
  induction z using Quot.inductionOn with
  | h p => exact hs p.1 p.2

/-- The fixed birth pieces yield point-finite refinements of arbitrary open covers. -/
instance : MetacompactSpace (Limit e) := by
  classical
  refine ⟨fun U hUo hU ↦ ?_⟩
  have hcover (z : Limit e) : ∃ u ∈ U, z ∈ u := mem_sUnion.1 (hU ▸ mem_univ z)
  choose u hu hzu using hcover
  let F (p : Σ n, Birth e n) : Set (Limit e) :=
    limitSet e p.1 (birthPiece e p.1 p.2) ∩ u (toLimit e p.1 (birthPoint e p.1 p.2))
  refine ⟨range F, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact (isOpen_limitSet e p.1 (isOpen_birthPiece e p.1 p.2)).inter (hUo _ (hu _))
  · apply eq_univ_of_forall
    intro z
    obtain ⟨n, i, hi, hmem⟩ := exists_birth_centre e z
    refine mem_sUnion.2 ⟨F ⟨n, i⟩, mem_range_self _, ?_⟩
    change z ∈ limitSet e n (birthPiece e n i) ∩ u (toLimit e n (birthPoint e n i))
    rw [← hi]
    refine ⟨?_, hzu _⟩
    change birthPoint e n i ∈ toLimit e n ⁻¹' limitSet e n (birthPiece e n i)
    exact (preimage_limitSet_self e n (birthPiece e n i)).symm ▸ hmem
  · intro z
    apply Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply ((finite_all_birth_support e z).image F).subset
    rintro _ ⟨⟨V, ⟨p, rfl⟩⟩, hz, rfl⟩
    exact ⟨p, hz.1, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨u _, hu _, inter_subset_right⟩

end TopologyByExample.MisraSparse
end

/-! ## Regular-open refinement tools for sparse attachments -/

section
open Set Topology
namespace TopologyByExample.MisraAttachment

/-- A neighbourhood of an excluded endpoint meets an open set disjoint from the tail patch. -/
theorem exists_open_disjoint_tailPatch_at_endpoint {X ι : Type*} [TopologicalSpace X]
    (t : ι → Bool → X) (i : ι) (s : Bool) {U : Set X} (hx : t i s ∉ U)
    {O : Set (Space t)} (hO : IsOpen O) (hxo : base t (t i s) ∈ O) :
    ∃ W : Set (Space t), IsOpen W ∧ (O ∩ W).Nonempty ∧
      Disjoint W (tailPatch t U ⊥).set := by
  classical
  have hV := hO.preimage (continuous_copy t i)
  have ha : MisraE0.apex s ∈ copy t i ⁻¹' O := by
    simpa only [mem_preimage, copy_apex] using hxo
  obtain ⟨δ, hδ⟩ := hV.2 s ha
  obtain ⟨α, hα⟩ := exists_gt δ
  obtain ⟨β, hβ, _⟩ := (hδ α hα).exists_mem_inter (hδ α hα)
  let z := MisraE0.cell s α β
  have hz : IsClopen ({z} : Set MisraE0) :=
    ⟨isClosed_singleton, MisraE0.isOpen_singleton_cell s α β⟩
  have hn : ∀ b, MisraE0.apex b ∉ ({z} : Set MisraE0) := by simp [z]
  let P := singlePatch t i {z} hn
  refine ⟨P.set, (isClopen_singlePatch t i hz hn).isOpen,
    ⟨copy t i z, hβ, ?_⟩, ?_⟩
  · simp [P, singlePatch]
  · apply Patch.disjoint
    · exact disjoint_bot_left
    · intro j
      by_cases hj : j = i
      · subst j
        change Disjoint (if i = i then {z} else ∅) (⋃ b, ⋃ (_ : t i b ∈ U), MisraE0.apexNhd b ⊥)
        simp only [ite_true, disjoint_singleton_left, mem_iUnion, not_exists]
        intro b hb
        have hsb : s ≠ b := by
          intro heq
          exact hx (heq ▸ hb)
        simp [z, MisraE0.apexNhd, hsb]
      · simp [P, singlePatch, hj]

end TopologyByExample.MisraAttachment

namespace TopologyByExample.MisraSparse
open MisraAttachment

/-- Each non-apex point in a designated copy is an endpoint at the next stage. -/
theorem exists_attachment_endpoint (e : OmegaOne → OmegaOne) (n : ℕ)
    (i : (layer e n).Copies) (y : MisraE0) (hy : ∀ s, y ≠ MisraE0.apex s) :
    ∃ j, attachment e (layer e n) j false = (layer e n).copyMap i y := by
  cases y with
  | apex s => exact False.elim (hy s rfl)
  | row α => exact ⟨(i, none, true, α), rfl⟩
  | cell s α β => exact ⟨(i, some (s, α), true, β), rfl⟩

variable (e : OmegaOne → OmegaOne)

/-- Tail control after a fixed stage preserves disjointness from a later open extension. -/
theorem disjoint_limitSet_of_tail_bound (n : ℕ) {V : Set (Limit e)}
    (hb : ∀ k, n ≤ k → toLimit e (k + 1) ⁻¹' V ⊆
      (tailPatch (attachment e (layer e k)) (toLimit e k ⁻¹' V) ⊥).set)
    {W : Set (Stage e n)} (hd : Disjoint W (toLimit e n ⁻¹' V)) :
    Disjoint (limitSet e n W) V := by
  have hlate {k : ℕ} (h : n ≤ k) : Disjoint (forward e h W) (toLimit e k ⁻¹' V) := by
    induction k, h using Nat.le_induction with
    | base => simpa only [forward_self] using hd
    | succ k h ih =>
      rw [forward_succ e h]
      exact (disjoint_tailPatch (attachment e (layer e k)) ih ⊥ ⊥).mono_right (hb k h)
  apply disjoint_left.2
  intro z hz hv
  obtain ⟨⟨m, x⟩, hx⟩ := Quot.exists_rep z
  change toLimit e m x = z at hx
  let k := max n m
  let y := advance e (Nat.le_max_right n m) x
  have hy : toLimit e k y = z := (toLimit_advance e _ x).trans hx
  have hyw : y ∈ forward e (Nat.le_max_left n m) W := by
    have hmem : y ∈ toLimit e k ⁻¹' limitSet e n W := by simpa only [mem_preimage, hy] using hz
    simpa only [preimage_limitSet, thread, k, dite_eq_left (Nat.le_max_left n m)] using hmem
  exact disjoint_left.1 (hlate (Nat.le_max_left n m)) hyw (by
    change toLimit e k y ∈ V
    rwa [hy])


/-- A limit point is either old at a fixed stage or is born in a later designated copy. -/
theorem old_or_later_birth (n : ℕ) (z : Limit e) :
    (∃ x : Stage e n, toLimit e n x = z) ∨
      ∃ k, n < k ∧ ∃ i : (layer e k).Copies, ∃ y : MisraE0,
        (∀ s, y ≠ MisraE0.apex s) ∧ toLimit e k ((layer e k).copyMap i y) = z := by
  obtain ⟨⟨m, x⟩, rfl⟩ := Quot.exists_rep z
  change (∃ a : Stage e n, toLimit e n a = toLimit e m x) ∨ _
  induction m with
  | zero =>
    exact Or.inl ⟨advance e (Nat.zero_le n) x, toLimit_advance e _ x⟩
  | succ m ih =>
    by_cases h : m + 1 ≤ n
    · exact Or.inl ⟨advance e h x, toLimit_advance e h x⟩
    · rcases base_or_new (attachment e (layer e m)) x with ⟨a, rfl⟩ | ⟨i, y, hy, rfl⟩
      · rcases ih a with ⟨b, hb⟩ | ⟨k, hk, i, y, hy, he⟩
        · exact Or.inl ⟨b, hb.trans (toLimit_step e m a)⟩
        · exact Or.inr ⟨k, hk, i, y, hy, he.trans (toLimit_step e m a)⟩
      · exact Or.inr ⟨m + 1, Nat.lt_of_not_ge h, i, y, hy, rfl⟩

/-- Tail-bounded extensions create no extra closure points on their starting stage. -/
theorem preimage_closure_subset_of_tail_bound (n : ℕ) {V : Set (Limit e)}
    (hb : ∀ k, n ≤ k → toLimit e (k + 1) ⁻¹' V ⊆
      (tailPatch (attachment e (layer e k)) (toLimit e k ⁻¹' V) ⊥).set) :
    toLimit e n ⁻¹' closure V ⊆ closure (toLimit e n ⁻¹' V) := by
  intro x hx
  by_contra hn
  let W : Set (Stage e n) := (closure (toLimit e n ⁻¹' V))ᶜ
  have hW : IsOpen W := isClosed_closure.isOpen_compl
  have hd : Disjoint W (toLimit e n ⁻¹' V) :=
    disjoint_left.2 (fun _ hw hv ↦ hw (subset_closure hv))
  have hdL := disjoint_limitSet_of_tail_bound e n hb hd
  have hxW : toLimit e n x ∈ limitSet e n W := by
    change x ∈ toLimit e n ⁻¹' limitSet e n W
    exact (preimage_limitSet_self e n W).symm ▸ hn
  exact disjoint_left.1 (hdL.closure_right (isOpen_limitSet e n hW)) hxW hx

/-- A regular-open initial trace makes a tail-bounded open limit extension regular open. -/
theorem isRegularOpen_of_tail_bound {V : Set (Limit e)} (hV : IsOpen V) (n : ℕ)
    (hr : IsRegularOpen (toLimit e n ⁻¹' V))
    (hb : ∀ k, n ≤ k → toLimit e (k + 1) ⁻¹' V ⊆
      (tailPatch (attachment e (layer e k)) (toLimit e k ⁻¹' V) ⊥).set) :
    IsRegularOpen V := by
  apply le_antisymm
  · intro z hz
    by_contra hzV
    rcases old_or_later_birth e n z with ⟨x, rfl⟩ | ⟨k, hk, i, y, hy, rfl⟩
    · have hsub : toLimit e n ⁻¹' interior (closure V) ⊆
          interior (closure (toLimit e n ⁻¹' V)) :=
        interior_maximal
          ((preimage_mono interior_subset).trans (preimage_closure_subset_of_tail_bound e n hb))
          (isOpen_interior.preimage (continuous_toLimit e n))
      have hx := hsub hz
      rw [hr] at hx
      exact hzV hx
    · let a := (layer e k).copyMap i y
      obtain ⟨j, hj⟩ := exists_attachment_endpoint e k i y hy
      let O := toLimit e (k + 1) ⁻¹' interior (closure V)
      have hO : IsOpen O := isOpen_interior.preimage (continuous_toLimit e (k + 1))
      have hao : base (attachment e (layer e k)) (attachment e (layer e k) j false) ∈ O := by
        change toLimit e (k + 1) (step e k (attachment e (layer e k) j false)) ∈
          interior (closure V)
        rw [← toLimit_step, hj]
        exact hz
      have han : attachment e (layer e k) j false ∉ toLimit e k ⁻¹' V := by
        rw [hj]
        exact hzV
      obtain ⟨W, hW, ⟨b, hbO, hbW⟩, hd⟩ :=
        exists_open_disjoint_tailPatch_at_endpoint (attachment e (layer e k)) j false han hO hao
      have hd' : Disjoint W (toLimit e (k + 1) ⁻¹' V) := hd.mono_right (hb k hk.le)
      have he := disjoint_limitSet_of_tail_bound e (k + 1)
        (fun l hl ↦ hb l (hk.le.trans ((Nat.le_succ k).trans hl))) hd'
      have hbL : toLimit e (k + 1) b ∈ limitSet e (k + 1) W := by
        change b ∈ toLimit e (k + 1) ⁻¹' limitSet e (k + 1) W
        exact (preimage_limitSet_self e (k + 1) W).symm ▸ hbW
      exact disjoint_left.1 (he.closure_right (isOpen_limitSet e _ hW)) hbL
        (interior_subset hbO)
  · exact hV.subset_interior_closure

end TopologyByExample.MisraSparse
end

/-! ## Clipped regular-open extensions in the sparse Misra limit -/

section
open Set Topology
namespace TopologyByExample.MisraSparse
open MisraAttachment

variable (e : OmegaOne → OmegaOne)

/-- Extend a chosen trace by tail patches clipped to a prescribed limit subset. -/
noncomputable def clippedForward (O : Set (Limit e)) {n m : ℕ} (U : Set (Stage e n))
    (h : n ≤ m) : Set (Stage e m) :=
  Nat.leRecOn h (fun {k} V ↦
    (tailPatch (attachment e (layer e k)) V ⊥).set ∩ toLimit e (k + 1) ⁻¹' O) U

@[simp] theorem clippedForward_self (O : Set (Limit e)) (n : ℕ) (U : Set (Stage e n)) :
    clippedForward e O U (le_refl n) = U := Nat.leRecOn_self _

/-- Each later clipped trace intersects a tail patch with the prescribed trace. -/
theorem clippedForward_succ (O : Set (Limit e)) {n m : ℕ} (U : Set (Stage e n)) (h : n ≤ m) :
    clippedForward e O U (h.trans (Nat.le_succ m)) =
      (tailPatch (attachment e (layer e m)) (clippedForward e O U h) ⊥).set ∩
        toLimit e (m + 1) ⁻¹' O := Nat.leRecOn_succ h _

/-- Every clipped trace stays in the prescribed subset when the starting trace does. -/
theorem clippedForward_subset (O : Set (Limit e)) {n m : ℕ} {U : Set (Stage e n)}
    (hU : U ⊆ toLimit e n ⁻¹' O) (h : n ≤ m) :
    clippedForward e O U h ⊆ toLimit e m ⁻¹' O := by
  induction m, h using Nat.le_induction with
  | base => simpa only [clippedForward_self] using hU
  | succ m h _ => rw [clippedForward_succ e O U h]; exact inter_subset_right

/-- Clipping open traces preserves openness. -/
theorem isOpen_clippedForward {O : Set (Limit e)} (hO : IsOpen O) {n m : ℕ}
    {U : Set (Stage e n)} (hU : IsOpen U) (h : n ≤ m) :
    IsOpen (clippedForward e O U h) := by
  induction m, h using Nat.le_induction with
  | base => simpa only [clippedForward_self] using hU
  | succ m h ih =>
    rw [clippedForward_succ e O U h]
    exact (isOpen_tailPatch (attachment e (layer e m)) ih ⊥).inter
      (hO.preimage (continuous_toLimit e (m + 1)))

/-- Clipping does not alter the preceding trace. -/
theorem preimage_clippedForward_succ (O : Set (Limit e)) {n m : ℕ}
    {U : Set (Stage e n)} (hU : U ⊆ toLimit e n ⁻¹' O) (h : n ≤ m) :
    step e m ⁻¹' clippedForward e O U (h.trans (Nat.le_succ m)) =
      clippedForward e O U h := by
  rw [clippedForward_succ e O U h]
  ext x
  change (x ∈ clippedForward e O U h ∧ toLimit e (m + 1) (step e m x) ∈ O) ↔ _
  rw [← toLimit_step]
  exact ⟨And.left, fun hx ↦ ⟨hx, clippedForward_subset e O hU h hx⟩⟩

/-- Use clipped traces later and inverse bonding images earlier. -/
noncomputable def clippedThread (O : Set (Limit e)) (n : ℕ) (U : Set (Stage e n))
    (k : ℕ) : Set (Stage e k) :=
  if h : n ≤ k then clippedForward e O U h
  else advance e (Nat.le_of_lt (Nat.lt_of_not_ge h)) ⁻¹' U

/-- The clipped traces agree along each bonding map. -/
theorem clippedThread_compatible (O : Set (Limit e)) (n : ℕ) {U : Set (Stage e n)}
    (hU : U ⊆ toLimit e n ⁻¹' O) (k : ℕ) :
    step e k ⁻¹' clippedThread e O n U (k + 1) = clippedThread e O n U k := by
  by_cases h : n ≤ k
  · rw [clippedThread, dite_eq_left (h.trans (Nat.le_succ k)),
      clippedThread, dite_eq_left h, preimage_clippedForward_succ e O hU h]
  · by_cases h' : n ≤ k + 1
    · have heq : n = k + 1 := by omega
      subst n
      rw [clippedThread, dite_eq_left (le_refl (k + 1)), clippedForward_self,
        clippedThread, dite_eq_right h]
      congr 1
      funext x
      exact ((advance_succ e (le_refl k) x).trans
        (congrArg (step e k) (advance_self e k x))).symm
    · rw [clippedThread, dite_eq_right h', clippedThread, dite_eq_right h]
      ext x
      exact Iff.of_eq (congrArg (fun y ↦ y ∈ U) (advance_succ_left e (by omega) x))

/-- Descend the clipped traces to a subset of the limit. -/
noncomputable def clippedSet (O : Set (Limit e)) (n : ℕ) {U : Set (Stage e n)}
    (hU : U ⊆ toLimit e n ⁻¹' O) : Set (Limit e) :=
  Set.ofPred <| Quot.lift (fun p : Σ k, Stage e k ↦ p.2 ∈ clippedThread e O n U p.1) (by
    intro a b h
    cases h with
    | step k x =>
      exact congrArg (fun V : Set (Stage e k) ↦ x ∈ V)
        (clippedThread_compatible e O n hU k).symm)

/-- The trace of the clipped subset is its thread member. -/
@[simp] theorem preimage_clippedSet (O : Set (Limit e)) (n k : ℕ) {U : Set (Stage e n)}
    (hU : U ⊆ toLimit e n ⁻¹' O) :
    toLimit e k ⁻¹' clippedSet e O n hU = clippedThread e O n U k := rfl

/-- The starting trace is retained exactly. -/
theorem preimage_clippedSet_self (O : Set (Limit e)) (n : ℕ) {U : Set (Stage e n)}
    (hU : U ⊆ toLimit e n ⁻¹' O) : toLimit e n ⁻¹' clippedSet e O n hU = U := by
  simp [clippedThread]

/-- The clipped subset refines the prescribed limit subset. -/
theorem clippedSet_subset (O : Set (Limit e)) (n : ℕ) {U : Set (Stage e n)}
    (hU : U ⊆ toLimit e n ⁻¹' O) : clippedSet e O n hU ⊆ O := by
  intro z
  induction z using Quot.inductionOn with
  | h p =>
    change p.2 ∈ clippedThread e O n U p.1 → toLimit e p.1 p.2 ∈ O
    unfold clippedThread
    split_ifs with h
    · intro hx
      exact clippedForward_subset e O hU h hx
    · intro hx
      have hy := hU hx
      change toLimit e n (advance e _ p.2) ∈ O at hy
      rwa [toLimit_advance] at hy

/-- Clipped extensions of open traces inside open subsets are open. -/
theorem isOpen_clippedSet {O : Set (Limit e)} (hO : IsOpen O) (n : ℕ)
    {U : Set (Stage e n)} (ho : IsOpen U) (hU : U ⊆ toLimit e n ⁻¹' O) :
    IsOpen (clippedSet e O n hU) := by
  apply (isQuotientMap_quot_mk (r := Rel e)).isOpen_preimage.mp
  apply isOpen_sigma_iff.2
  intro k
  change IsOpen (clippedThread e O n U k)
  unfold clippedThread
  split_ifs with h
  · exact isOpen_clippedForward e hO ho h
  · exact ho.preimage (continuous_advance e _)

/-- A regular-open starting trace yields a regular-open clipped extension. -/
theorem isRegularOpen_clippedSet {O : Set (Limit e)} (hO : IsOpen O) (n : ℕ)
    {U : Set (Stage e n)} (hr : IsRegularOpen U) (hU : U ⊆ toLimit e n ⁻¹' O) :
    IsRegularOpen (clippedSet e O n hU) := by
  apply isRegularOpen_of_tail_bound e (isOpen_clippedSet e hO n hr.isOpen hU) n
  · rw [preimage_clippedSet_self]
    exact hr
  · intro k h
    simp only [preimage_clippedSet, clippedThread]
    rw [dite_eq_left (h.trans (Nat.le_succ k)), dite_eq_left h, clippedForward_succ e O U h]
    exact inter_subset_left

/-- A genuinely new point has a clopen neighbourhood inside any prescribed open set. -/
theorem exists_clopen_refinement_new {X ι : Type*} [TopologicalSpace X]
    (t : ι → Bool → X) (i : ι) {x : MisraE0} (hx : ∀ s, x ≠ MisraE0.apex s)
    {O : Set (Space t)} (hO : IsOpen O) (hxO : copy t i x ∈ O) :
    ∃ W : Set (Space t), IsClopen W ∧ copy t i x ∈ W ∧ W ⊆ O := by
  classical
  let F : Set MisraE0 := {MisraE0.apex false, MisraE0.apex true}
  have hF : IsClosed F := ((finite_singleton (MisraE0.apex true)).insert _).isClosed
  have hxF : x ∈ Fᶜ := by simp [F, hx false, hx true]
  obtain ⟨U, hU, hxU, hsub⟩ := MisraE0.exists_isClopen_subset_of_ne_apex hx
    ((hO.preimage (continuous_copy t i)).inter hF.isOpen_compl) ⟨hxO, hxF⟩
  have ha : ∀ s, MisraE0.apex s ∉ U := by
    intro s hs
    exact (hsub hs).2 (by cases s <;> simp [F])
  refine ⟨(singlePatch t i U ha).set, isClopen_singlePatch t i hU ha, ?_, ?_⟩
  · simpa [singlePatch] using hxU
  · intro z
    induction z using Quot.inductionOn with
    | h z =>
      cases z with
      | inl a => exact False.elim
      | inr p =>
        rcases p with ⟨j, y⟩
        intro hz
        change y ∈ (singlePatch t i U ha).fresh j at hz
        by_cases hj : j = i
        · subst j
          have hy : y ∈ U := by simpa [singlePatch] using hz
          exact (hsub hy).1
        · simp [singlePatch, hj] at hz

/-- Every open neighbourhood in the sparse limit contains a regular-open neighbourhood. -/
theorem exists_regularOpen_neighbourhood {O : Set (Limit e)} (hO : IsOpen O)
    {z : Limit e} (hz : z ∈ O) :
    ∃ V : Set (Limit e), IsRegularOpen V ∧ z ∈ V ∧ V ⊆ O := by
  have hlift (n : ℕ) {U : Set (Stage e n)} (hr : IsRegularOpen U)
      (hsub : U ⊆ toLimit e n ⁻¹' O) {x : Stage e n} (hx : x ∈ U)
      (he : toLimit e n x = z) :
      ∃ V : Set (Limit e), IsRegularOpen V ∧ z ∈ V ∧ V ⊆ O := by
    refine ⟨clippedSet e O n hsub, isRegularOpen_clippedSet e hO n hr hsub, ?_,
      clippedSet_subset e O n hsub⟩
    rw [← he]
    change x ∈ toLimit e n ⁻¹' clippedSet e O n hsub
    exact (preimage_clippedSet_self e O n hsub).symm ▸ hx
  rcases old_or_later_birth e 0 z with ⟨x, rfl⟩ | ⟨k, hk, i, y, hy, rfl⟩
  · have hb := (inferInstance : SemiregularSpace MisraE0).isTopologicalBasis
    obtain ⟨U, hU, hx, hsub⟩ := hb.exists_subset_of_mem_open hz
      (hO.preimage (continuous_toLimit e 0))
    exact hlift 0 hU hsub hx rfl
  · cases k with
    | zero => omega
    | succ k =>
      obtain ⟨U, hU, hx, hsub⟩ := exists_clopen_refinement_new
        (attachment e (layer e k)) i hy (hO.preimage (continuous_toLimit e (k + 1))) hz
      exact hlift (k + 1) (TopologyByExample.IsClopen.isRegularOpen hU) hsub hx rfl

/-- The sparse limit has a base of regular-open subsets. -/
instance : SemiregularSpace (Limit e) := by
  refine ⟨TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun _ hs ↦ IsRegularOpen.isOpen hs) ?_⟩
  intro z O hz hO
  obtain ⟨V, hV, hzV, hsub⟩ := exists_regularOpen_neighbourhood e hO hz
  exact ⟨V, hV, hzV, hsub⟩

end TopologyByExample.MisraSparse
end

/-! ## Total disconnectedness of finite sparse stages -/

section
open Set Topology
namespace TopologyByExample.MisraAttachment

/-- Attaching copies of E₀ preserves total disconnectedness of the old space. -/
instance {X ι : Type*} [TopologicalSpace X] [TotallyDisconnectedSpace X]
    (t : ι → Bool → X) : TotallyDisconnectedSpace (Space t) := by
  constructor
  intro C _ hC
  by_cases hsub : C ⊆ range (base t)
  · exact ((isEmbedding_base t).isTotallyDisconnected_range.2 inferInstance) C hsub hC
  · obtain ⟨x, hxC, hx⟩ := not_subset.1 hsub
    rcases base_or_new t x with ⟨a, rfl⟩ | ⟨i, y, hy, rfl⟩
    · exact False.elim (hx ⟨a, rfl⟩)
    · have heq (z : Space t) (hzC : z ∈ C) : copy t i y = z := by
        by_contra hne
        obtain ⟨W, hW, hyW, hzW⟩ := exists_clopen_separator_new t i hy hne
        rcases hC.subset_or_subset hW.isOpen hW.isClosed.isOpen_compl
          disjoint_compl_right (by simp) with h | h
        · exact hzW (h hzC)
        · exact h hxC hyW
      exact fun a ha b hb ↦ (heq a ha).symm.trans (heq b hb)

end TopologyByExample.MisraAttachment

namespace TopologyByExample.MisraSparse

/-- Every finite sparse stage is totally disconnected. -/
instance (e : OmegaOne → OmegaOne) (n : ℕ) : TotallyDisconnectedSpace (Stage e n) := by
  induction n with
  | zero => exact inferInstanceAs (TotallyDisconnectedSpace MisraE0)
  | succ n ih =>
    let := ih
    exact inferInstanceAs
      (TotallyDisconnectedSpace (MisraAttachment.Space (attachment e (layer e n))))

end TopologyByExample.MisraSparse
end
