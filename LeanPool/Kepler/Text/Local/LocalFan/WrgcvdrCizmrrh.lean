/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: AzimCycle, FanHypermap, WrgcvdrCizmrrh
module

public import LeanPool.Kepler.Text.Fan.Fan
public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Fan.TopologyFan
public import LeanPool.Kepler.Text.Packing.Voronoi.OmegaList

/-! ### Section: `AzimCycle` -/

@[expose] public section

section
/-!
# Cyclic-Set Azimuth Cycle and Local Fan Definitions (`WRGCVDR.hl` Part 1)
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set

noncomputable instance (priority := 0) dartDecEq3 : DecidableEq (V3 × V3) :=
  fun a b => instDecidableEqProd a b

/-- Forward orbit of a point under iteration of the map. -/
def orbitF_p3 {α : Type*} (f : α → α) (x : α) : Set α := {y | ∃ n : ℕ, f^[n] x = y}

/-- Select the next point by azimuth, breaking ties by projected distance. -/
noncomputable def azimCycle_p3 (W : Set V3) (v w p : V3) : V3 := by
  classical
  exact if W ⊆ {p} then p
    else
      Classical.epsilon fun u : V3 => u ≠ p ∧ u ∈ W ∧ ∀ q ∈ W, q ≠ p →
        azim v w p u < azim v w p q ∨
          azim v w p u = azim v w p q ∧
            ‖projection (u - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖

/-- Assert that the given positive iterate is the first identity iterate. -/
def hasOrders_p3 {α : Type*} (f : α → α) (k : ℕ) : Prop :=
  (∀ i, 0 < i → i < k → ¬(f^[i] = id)) ∧ f^[k] = id

/-- Assert that the forward orbit of every point of the set is the whole set. -/
def cyclicOn_p3 {α : Type*} (f : α → α) (S : Set α) : Prop :=
  ∀ x ∈ S, S = {z | ∃ n : ℕ, z = f^[n] x}

/-- Dihedral hypermap condition with two k-element face sides and involutory edge and node maps. -/
def dih2k_p3 {α : Type*} [DecidableEq α] (H : Hypermap α) (k : ℕ) : Prop :=
  H.darts.card = 2 * k ∧
    (∀ x ∈ H.darts, (↑H.darts : Set α) = H.face x ∪ (H.nodeMap : α → α) '' H.face x) ∧
    hasOrders_p3 (H.faceMap : α → α) k ∧
    hasOrders_p3 (H.edgeMap : α → α) 2 ∧
    hasOrders_p3 (H.nodeMap : α → α) 2

/-- Set of neighbors of the given vertex in the unordered edge set. -/
def EE_p3 {α : Type*} (v : α) (S : Set (Set α)) : Set α := {w | {v, w} ∈ S}

/-- Ordered pairs of endpoints representing the edges. -/
def ordPairs_p3 {α : Type*} (E : Set (Set α)) : Set (α × α) := {p | {p.1, p.2} ∈ E}

/-- Degenerate darts used to represent isolated vertices. -/
def selfPairs_p3 {α : Type*} (E : Set (Set α)) (V : Set α) : Set (α × α) :=
  {p | p.1 = p.2 ∧ p.1 ∈ V ∧ EE_p3 p.1 E = ∅}

/-- Darts of the graph, with both orientations of each edge and one dart per isolated vertex. -/
def dartsOfHyp_p3 {α : Type*} (E : Set (Set α)) (V : Set α) : Set (α × α) :=
  ordPairs_p3 E ∪ selfPairs_p3 E V

/-- Edge map reversing the two vertices of a dart. -/
noncomputable def eeOfHyp_p3 (_x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 := by
  classical
  exact if d ∈ dartsOfHyp_p3 E V then (d.2, d.1) else d


/-- Node map advancing to the next neighbor of the first vertex in azimuth order. -/
noncomputable def nnOfHyp_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 := by
  classical
  exact if d ∈ dartsOfHyp_p3 E V then (d.1, azimCycle_p3 (EE_p3 d.1 E) x d.1 d.2) else d


/-- Select a predecessor in the azimuth cycle, fixing the point for an empty neighbor set. -/
noncomputable def ivsAzimCycle_p3 (W : Set V3) (v0 v w : V3) : V3 :=
  if W = ∅ then w else Classical.epsilon fun x => x ∈ W ∧ azimCycle_p3 W v0 v x = w

/-- Face map obtained by reversing the dart and taking the inverse azimuth successor. -/
noncomputable def ffOfHyp_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 := by
  classical
  exact if d ∈ dartsOfHyp_p3 E V then (d.2, ivsAzimCycle_p3 (EE_p3 d.2 E) x d.2 d.1) else d


/-- Tuple of fan darts and their edge, node and face maps. -/
noncomputable def HYP_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) :
    Set (V3 × V3) × ((V3 × V3 → V3 × V3) × ((V3 × V3 → V3 × V3) × (V3 × V3 → V3 × V3))) :=
  (dartsOfHyp_p3 E V, (eeOfHyp_p3 x V E, (nnOfHyp_p3 x V E, ffOfHyp_p3 x V E)))

/-- A fan with a distinguished hypermap face satisfying the dihedral local structure. -/
def localFan_p3 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) : Prop :=
  ∃ H : Hypermap (V3 × V3),
    (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
    (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 0 V E ∧
    (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 0 V E ∧
    (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 0 V E ∧
    FAN 0 V E ∧
    (∃ x ∈ H.darts, FF = H.face x) ∧
    dih2k_p3 H FF.ncard

/-- Angle from a dart to its azimuth successor, with a full turn for degree at most one. -/
noncomputable def azimInFan_p3 (d : V3 × V3) (E : Set (Set V3)) : ℝ :=
  let dd := azimCycle_p3 (EE_p3 d.1 E) 0 d.1 d.2
  if 1 < (EE_p3 d.1 E).ncard then azim 0 d.1 d.2 dd else 2 * Real.pi

/-- Open angular region between the dart and its azimuth successor. -/
noncomputable def wedgeInFanGt_p3 (d : V3 × V3) (E : Set (Set V3)) : Set V3 :=
  if 1 < (EE_p3 d.1 E).ncard then
    Kepler.Geom.wedge 0 d.1 d.2 (azimCycle_p3 (EE_p3 d.1 E) 0 d.1 d.2)
  else if EE_p3 d.1 E = {d.2} then
    {x | x ∉ affGe ({0, d.1} : Set V3) {d.2}}
  else
    {x | x ∉ affineSpan ℝ ({0, d.1} : Set V3)}

/-- Closed angular interval measured about the oriented axis. -/
def wedgeGe_p3 (v0 v1 w1 w2 : V3) : Set V3 :=
  {z | 0 ≤ azim v0 v1 w1 z ∧ azim v0 v1 w1 z ≤ azim v0 v1 w1 w2}

/-- Closed angular region at the dart, with the entire space for degree at most one. -/
noncomputable def wedgeInFanGe_p3 (d : V3 × V3) (E : Set (Set V3)) : Set V3 :=
  if 1 < (EE_p3 d.1 E).ncard then
    wedgeGe_p3 0 d.1 d.2 (azimCycle_p3 (EE_p3 d.1 E) 0 d.1 d.2)
  else univ

/-- Local fan whose distinguished face has angles at most pi and contains every vertex in its
wedges. -/
def convexLocalFan_p3 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) : Prop :=
  localFan_p3 V E FF ∧
    ∀ x ∈ FF, azimInFan_p3 x E ≤ Real.pi ∧ V ⊆ wedgeInFanGe_p3 x E

/-- Finite point set away from the axis with distinct projections transverse to it. -/
def cyclicSet_p3 (W : Set V3) (v w : V3) : Prop :=
  v ≠ w ∧ W.Finite ∧
    (∀ p ∈ W, ∀ q ∈ W, ∀ h : ℝ, p - q = h • (v - w) → p = q) ∧
    W ∩ affineSpan ℝ ({v, w} : Set V3) = ∅

/-- Preservation and injectivity on the selected set with every external point fixed. -/
def permutesF_p3 {α : Type*} (g : α → α) (D : Set α) : Prop :=
  (∀ d ∈ D, g d ∈ D) ∧ (∀ d ∉ D, g d = d) ∧ ∀ a ∈ D, ∀ b ∈ D, g a = g b → a = b

/-- Iterate the point map with the origin, vertices and edges held fixed. -/
def powerMapPoints_p3 (f : V3 → Set V3 → Set (Set V3) → V3 → V3 → V3) (x : V3)
    (V : Set V3) (E : Set (Set V3)) (v w : V3) (n : ℕ) : V3 :=
  (f x V E v)^[n] w

/-- Vertices that occur first in a dart of the distinguished face. -/
def vPrime_p3 (V : Set V3) (FF : Set (V3 × V3)) : Set V3 := {v | v ∈ V ∧ ∃ w, (v, w) ∈ FF}

/-- Edges represented by darts of the distinguished face. -/
def ePrime_p3 (E : Set (Set V3)) (FF : Set (V3 × V3)) : Set (Set V3) :=
  {e | ∃ v w, e = {v, w} ∧ {v, w} ∈ E ∧ (v, w) ∈ FF}

/-- Nonintersection of each closed edge cone with the opposite ray through any vertex. -/
def generic_p3 (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∀ v w u, {v, w} ∈ E → u ∈ V → affGe {0} {v, w} ∩ affLt {0} {u} = ∅

/-- Existence of an edge whose open cone contains an opposite vertex ray. -/
def circular_p3 (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∃ v w u, {v, w} ∈ E ∧ u ∈ V ∧ ¬(affGt {0} {v, w} ∩ affLt {0} {u} = ∅)

/-- Collinear distinct vertices in a fan satisfying the noncircularity condition. -/
def lunar_p3 (d : V3 × V3) (V : Set V3) (E : Set (Set V3)) : Prop :=
  ¬circular_p3 V E ∧ {d.1, d.2} ⊆ V ∧ d.1 ≠ d.2 ∧ Collinear3 0 d.1 d.2

/-! ## Hypermap plumbing, darts, and orbit basics -/

theorem FST_SND_FORM_OF_4_TUPLE {α β γ δ : Type*} {X : α × β × γ × δ}
    {D : α} {e : β} {n : γ} {f : δ} :
    (X.1 = D ∧ X.2.1 = e ∧ X.2.2.1 = n ∧ X.2.2.2 = f) ↔ X = (D, e, n, f) := by
  rcases X with ⟨a, b, c, d⟩; simp

theorem SPEC_HY_ELEMS {α : Type*}
    (X : Finset α × Equiv.Perm α × Equiv.Perm α × Equiv.Perm α)
    (D : Finset α) (e n f : Equiv.Perm α) :
    (X.1 = D ∧ X.2.1 = e ∧ X.2.2.1 = n ∧ X.2.2.2 = f) ↔ X = (D, e, n, f) :=
  FST_SND_FORM_OF_4_TUPLE

theorem HYPERMAP {α : Type*} [DecidableEq α] (H : Hypermap α) :
    PermutesOn H.edgeMap H.darts ∧ PermutesOn H.nodeMap H.darts ∧
      PermutesOn H.faceMap H.darts ∧ H.edgeMap * H.nodeMap * H.faceMap = 1 :=
  H.hypermap_lemma

theorem PAIRS_IN_UNIONS {E : Set (Set V3)} {V : Set V3} {a b : V3}
    (he : {a, b} ∈ E) (hsub : ⋃₀ E ⊆ V) : a ∈ V ∧ b ∈ V :=
  ⟨hsub ⟨{a, b}, he, by simp⟩, hsub ⟨{a, b}, he, by simp⟩⟩

theorem IN_DARTS_HYP_IMP_FST_SND_IN_V {E : Set (Set V3)} {V : Set V3}
    (hsub : ⋃₀ E ⊆ V) {y : V3 × V3} (hy : y ∈ dartsOfHyp_p3 E V) :
    y.1 ∈ V ∧ y.2 ∈ V :=
  hy.elim (fun h => PAIRS_IN_UNIONS h hsub) fun h => ⟨h.2.1, h.1 ▸ h.2.1⟩

theorem V_IN_DARTS_IMP_SWICH_SO_DO {α : Type*} {E : Set (Set α)} {V : Set α}
    {v : α × α} (h : v ∈ dartsOfHyp_p3 E V) : (v.2, v.1) ∈ dartsOfHyp_p3 E V :=
  h.elim (fun h => Or.inl (by change {v.2, v.1} ∈ E; rwa [Set.pair_comm]))
    fun h => Or.inr ⟨h.1.symm, h.1 ▸ h.2.1, h.1 ▸ h.2.2⟩

theorem V_IN_DARTS_IFF_SWICH_SO_DO {α : Type*} {E : Set (Set α)} {V : Set α}
    {v : α × α} : v ∈ dartsOfHyp_p3 E V ↔ (v.2, v.1) ∈ dartsOfHyp_p3 E V :=
  ⟨V_IN_DARTS_IMP_SWICH_SO_DO, V_IN_DARTS_IMP_SWICH_SO_DO⟩

theorem POWER_SND {α : Type*} (f : α → α) (n : ℕ) : f^[n + 1] = f ∘ f^[n] :=
  Function.iterate_succ' f n

theorem POWER_TO_ITER {α : Type*} (f : α → α) (n : ℕ) :
    (f^[n] : α → α) = fun x => f^[n] x := rfl

theorem ITER_N_I {α : Type*} (n : ℕ) : (id : α → α)^[n] = id := Function.iterate_id n

theorem ITER1 {α : Type*} (f : α → α) : f^[1] = f := Function.iterate_one f

theorem X_IN_ITS_ORBIT {α : Type*} (f : α → α) (x : α) : x ∈ orbitF_p3 f x := ⟨0, rfl⟩

theorem X_IN_HYP_ORBITS {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    x ∈ H.edge x ∧ x ∈ H.node x ∧ x ∈ H.face x :=
  ⟨H.mem_edge_self x, H.mem_node_self x, H.mem_face_self x⟩

theorem IN_ORBIT_MAP_IMP_F_Y {α : Type*} {f : α → α} {x y : α}
    (h : y ∈ orbitF_p3 f x) : f y ∈ orbitF_p3 f x := by
  obtain ⟨n, rfl⟩ := h; exact ⟨n + 1, Function.iterate_succ_apply' f n x⟩

theorem IN_ORD_PAIRS_IMP_IMP_IN_TOO {α : Type*} {E : Set (Set α)} {V : Set α}
    {y : α × α} {d : α} (hy : y ∈ ordPairs_p3 E)
    (hd : (y.1, d) ∈ dartsOfHyp_p3 E V) : (y.1, d) ∈ ordPairs_p3 E :=
  hd.elim id fun h => by
    have hyE : y.2 ∈ EE_p3 y.1 E := hy
    rw [h.2.2] at hyE; exact hyE.elim

theorem IN_ORD_PAIRS_IMP_SND_IN_EE_FST {α : Type*} {E : Set (Set α)}
    {y : α × α} (hy : y ∈ ordPairs_p3 E) : y.2 ∈ EE_p3 y.1 E := hy

theorem IN_SELF_PAIRS_IMP_EE_EMPTY {α : Type*} {E : Set (Set α)} {V : Set α}
    {x : α × α} (h : x ∈ selfPairs_p3 E V) : EE_p3 x.1 E = ∅ := h.2.2

theorem IN_SELF_PAIRS_IMP_FST_EQ_SND_FORALL {α : Type*} {E : Set (Set α)} {V : Set α}
    (v : α) {y : α × α} (hy : y ∈ selfPairs_p3 E V)
    (hd : (y.1, v) ∈ dartsOfHyp_p3 E V) : y.1 = v :=
  hd.elim (fun h => by have hv : v ∈ EE_p3 y.1 E := h; rw [hy.2.2] at hv; exact hv.elim) fun h =>
    h.1

theorem IN_E_IMP_IMP_IN_DARTS {α : Type*} {E : Set (Set α)} {V : Set α} {a b : α}
    (h : {a, b} ∈ E) : (a, b) ∈ dartsOfHyp_p3 E V := Or.inl h

theorem PAIR_EQ2 {α β : Type*} {a b : α × β} : a = b ↔ a.1 = b.1 ∧ a.2 = b.2 := Prod.ext_iff

theorem IN_ORD_E_EQ_IN_E {α : Type*} {E : Set (Set α)} (x : α × α) :
    x ∈ ordPairs_p3 E ↔ {x.1, x.2} ∈ E := Iff.rfl

theorem IN_E_IFF_IN_ORD_E {α : Type*} {E : Set (Set α)} (a b : α) :
    {a, b} ∈ E ↔ (a, b) ∈ ordPairs_p3 E := Iff.rfl

theorem IN_ORD_E_IFF_SWITCH_TOO {α : Type*} {E : Set (Set α)} (x : α × α) :
    x ∈ ordPairs_p3 E ↔ (x.2, x.1) ∈ ordPairs_p3 E :=
  ⟨fun h => by change {x.2, x.1} ∈ E; rwa [Set.pair_comm],
   fun h => by change {x.1, x.2} ∈ E; rwa [Set.pair_comm]⟩

theorem UNI_E_IMP_EE_EQ_SET_OF_EDGE {E : Set (Set V3)} {V : Set V3}
    (h : ⋃₀ E ⊆ V) (v : V3) : EE_p3 v E = setOfEdge v V E :=
  Set.ext fun _ => ⟨fun hw => ⟨hw, h ⟨_, hw, by simp⟩⟩, fun hw => hw.1⟩

theorem EE_SUBSET_UNIONS_E {α : Type*} (v : α) (E : Set (Set α)) :
    EE_p3 v E ⊆ ⋃₀ E := fun _ hw => ⟨_, hw, by simp⟩

theorem SUBSET_IMP_SO_DO_EE {α : Type*} {W1 W2 : Set (Set α)} (h : W1 ⊆ W2) (v : α) :
    EE_p3 v W1 ⊆ EE_p3 v W2 := fun _ hw => h hw

theorem IN_V_OF_FAN_EXISTS_DART {E : Set (Set V3)} {V : Set V3} (hsub : ⋃₀ E ⊆ V)
    {u : V3} (hu : u ∈ V) : ∃ v ∈ V, (u, v) ∈ dartsOfHyp_p3 E V := by
  by_cases hex : ∃ w, {u, w} ∈ E
  · obtain ⟨w, hw⟩ := hex; exact ⟨w, hsub ⟨_, hw, by simp⟩, Or.inl hw⟩
  · exact ⟨u, hu, Or.inr ⟨rfl, hu, Set.eq_empty_iff_forall_notMem.mpr fun w hw => hex ⟨w, hw⟩⟩⟩

/-- Choose the second endpoint of an outgoing dart of a specified vertex. -/
noncomputable def chooseNdPoint_p3 (u : V3) (E : Set (Set V3)) (V : Set V3) : V3 := by
  classical
  exact if h : ⋃₀ E ⊆ V ∧ u ∈ V then Classical.choose (IN_V_OF_FAN_EXISTS_DART h.1 h.2) else u


theorem choose_nd_point (u : V3) (E : Set (Set V3)) (V : Set V3) (h1 : ⋃₀ E ⊆ V)
    (h2 : u ∈ V) :
    chooseNdPoint_p3 u E V ∈ V ∧ (u, chooseNdPoint_p3 u E V) ∈ dartsOfHyp_p3 E V := by
  rw [chooseNdPoint_p3, dite_eq_left ⟨h1, h2⟩]
  exact Classical.choose_spec (IN_V_OF_FAN_EXISTS_DART h1 h2)

/-! ## Order and cardinality lemmas -/

private theorem iter_mod_eq {α : Type*} {f : α → α} {k : ℕ} (hk : f^[k] = id) (n : ℕ) (x : α) :
    f^[n] x = f^[n % k] x := by
  conv_lhs => rw [← Nat.div_add_mod n k]
  rw [Function.iterate_add_apply, Function.iterate_mul, hk, Function.iterate_id]; rfl

theorem HAS_ORDERS_IMP_ORBIT_MAP_FIRST_ROW {α : Type*} {f : α → α} {k : ℕ}
    (hf : hasOrders_p3 f k) (hk : k ≠ 0) (x : α) :
    orbitF_p3 f x = {y | ∃ n < k, f^[n] x = y} :=
  Set.ext fun _ => ⟨fun ⟨n, hn⟩ => ⟨n % k, Nat.mod_lt n (Nat.pos_of_ne_zero hk), (iter_mod_eq hf.2 n
    x).symm.trans hn⟩,
                    fun ⟨n, _, hn⟩ => ⟨n, hn⟩⟩

theorem FINITENESS_OF_K_FIRST_ELMS {α : Type*} (f : ℕ → α) (k : ℕ) :
    (f '' {n : ℕ | n < k}).Finite := (Set.finite_Iio k).image f

theorem FINITE_OF_N_FIRST_ELMS {α : Type*} (f : α → α) (k : ℕ) (x : α) :
    {y : α | ∃ n < k, f^[n] x = y}.Finite :=
  FINITENESS_OF_K_FIRST_ELMS (fun n => f^[n] x) k

theorem CARD_INSERT_GE_AND_LE {α : Type*} [DecidableEq α] (s : Finset α) (x : α) :
    s.card ≤ (insert x s).card ∧ (insert x s).card ≤ s.card + 1 :=
  ⟨Finset.card_le_card (Finset.subset_insert _ _), Finset.card_insert_le x s⟩

theorem CARD_K_FIRST_ELMS_LE_K {α : Type*} (f : ℕ → α) (k : ℕ) :
    Set.ncard (f '' {n : ℕ | n < k}) ≤ k := by
  have hEq : (f '' {n : ℕ | n < k}) = f '' (Finset.range k : Set ℕ) := by ext; simp
  rw [hEq]
  exact (Set.ncard_image_le (Finset.finite_toSet _)).trans (by rw [Set.ncard_coe_finset,
    Finset.card_range])

theorem HAVING_ORDERS_K_IMP_CARD_ORBIT_LE_K {α : Type*} {f : α → α} {k : ℕ}
    (hf : hasOrders_p3 f k) (hk : k ≠ 0) (x : α) : (orbitF_p3 f x).ncard ≤ k := by
  rw [HAS_ORDERS_IMP_ORBIT_MAP_FIRST_ROW hf hk x]
  exact CARD_K_FIRST_ELMS_LE_K (fun n => f^[n] x) k

theorem CARD_LE_K_OF_SET_K_FIRST_ELMS {α : Type*} (f : ℕ → α) (k : ℕ) :
    Set.ncard (f '' {n : ℕ | n < k}) ≤ k := CARD_K_FIRST_ELMS_LE_K f k

theorem CARD_K_ELMS_EQ_K_IMP_ALL_DISTINCT {α : Type*} (f : ℕ → α)
    (k : ℕ) (h : Set.ncard (f '' {n : ℕ | n < k}) = k) :
    ∀ i j, i < k → j < k → i ≠ j → f i ≠ f j := by
  classical
  have hEq : (f '' {n : ℕ | n < k}) = f '' (Finset.range k : Set ℕ) := by ext; simp
  rw [hEq] at h
  have hinj : Set.InjOn f ((Finset.range k : Finset ℕ) : Set ℕ) :=
    Finset.card_image_iff.mp (by rw [← Set.ncard_coe_finset, Finset.coe_image, h,
      Finset.card_range])
  exact fun i j hi hj hij hfe => hij (hinj (by simpa using hi) (by simpa using hj) hfe)

theorem CARD_ITER_K_EK_IMP_DIST {α : Type*} (f : α → α) (x : α) (k : ℕ)
    (h : Set.ncard ((fun n => f^[n] x) '' {n : ℕ | n < k}) = k) :
    ∀ i j, i < k → j < k → i ≠ j → f^[i] x ≠ f^[j] x :=
  CARD_K_ELMS_EQ_K_IMP_ALL_DISTINCT (fun n => f^[n] x) k h

theorem CARD_UNION_NOT_DISTJ_LT {α : Type*} {s t : Set α} (hs : s.Finite) (ht : t.Finite)
    (h : s ∩ t ≠ ∅) : (s ∪ t).ncard < s.ncard + t.ncard :=
  Set.ncard_union_lt hs ht fun hd => h (Set.disjoint_iff_inter_eq_empty.mp hd)

theorem HAS_ORDK_IN_ORBIT_IMP_SAME_ORBIT {α : Type*} {f : α → α} {k : ℕ}
    (hf : hasOrders_p3 f k) (hk : k ≠ 0) {x y : α} (h : x ∈ orbitF_p3 f y) :
    orbitF_p3 f x = orbitF_p3 f y := by
  obtain ⟨n, rfl⟩ := h
  rw [iter_mod_eq hf.2 n y]
  have hq : n % k < k := Nat.mod_lt n (Nat.pos_of_ne_zero hk)
  ext z; constructor
  · rintro ⟨m, rfl⟩; exact ⟨m + n % k, Function.iterate_add_apply f m (n % k) y⟩
  · rintro ⟨m, rfl⟩
    have hy : f^[k - n % k] (f^[n % k] y) = y := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hq.le, hf.2]; rfl
    exact ⟨m + (k - n % k), by rw [Function.iterate_add_apply, hy]⟩

theorem TOW_BIJS_IMP_BIJ_BETWEEN_FIRST {α β γ : Type*} {f : β → α} {g : γ → α}
    {S1 : Set β} {S2 : Set γ} {V : Set α}
    {aa : γ} (hf : Set.BijOn f S1 V) (hg : Set.BijOn g S2 V) (ff : β → γ)
    (hff : ∀ x, ff x = @dite γ (∃ a : γ, a ∈ S2 ∧ f x = g a)
      (Classical.propDecidable _) (fun h => h.choose) (fun _ => aa)) :
    Set.BijOn ff S1 S2 := by
  have hkey : ∀ x ∈ S1, ff x ∈ S2 ∧ f x = g (ff x) := fun x hx => by
    obtain ⟨a, ha2, hga⟩ := hg.surjOn (hf.mapsTo hx)
    have hex : ∃ a : γ, a ∈ S2 ∧ f x = g a := ⟨a, ha2, hga.symm⟩
    rw [hff x, dite_eq_left hex]; exact hex.choose_spec
  refine ⟨fun x hx => (hkey x hx).1,
    fun a ha c hc hfe => hf.injOn ha hc ((hkey a ha).2.trans (hfe ▸ (hkey c hc).2.symm)),
    fun y hy => ?_⟩
  obtain ⟨x, hx1, hx2⟩ := hf.surjOn (hg.mapsTo hy)
  exact ⟨x, hx1, hg.injOn (hkey x hx1).1 hy ((hkey x hx1).2.symm.trans hx2)⟩

theorem INDENT_IN_S1_IMP_BIJ {α β : Type*} {f g : α → β} {S1 : Set α} {S2 : Set β}
    (h : Set.BijOn f S1 S2) (h2 : ∀ x ∈ S1, f x = g x) : Set.BijOn g S1 S2 :=
  h.congr h2

theorem SURJ_IMP_S2_EQ_IMAGE_S1 {α β : Type*} {f : α → β} {S1 : Set α} {S2 : Set β}
    (h : Set.MapsTo f S1 S2 ∧ Set.SurjOn f S1 S2) : f '' S1 = S2 :=
  h.2.image_eq_of_mapsTo h.1

theorem ITER_FIXPOINT2 {α : Type*} {f : α → α} {x : α} (h : f x = x) (n : ℕ) :
    f^[n] x = x := Function.iterate_fixed h n

theorem EXISTS_SMALLEST_ELMS {α : Type*} (ll : α → α → Prop)
    (W : Set α) (hfin : W.Finite) (hne : W ≠ ∅)
    (hconn : ∀ x y : α, ll x y ∨ ll y x)
    (htrans : ∀ x y z : α, ll x y → ll y z → ll x z) :
    ∃ v ∈ W, ∀ w ∈ W, ll v w := by
  classical
  have haux : ∀ s : Finset α, s.Nonempty → ∃ v ∈ s, ∀ w ∈ s, ll v w := by
    intro s; induction s using Finset.induction_on with
    | empty => intro h; exact absurd h (by simp)
    | insert a s ha ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hs
      · refine ⟨a, by simp, fun w hw => ?_⟩
        have hw' : w = a := by simpa using hw
        exact hw'.symm ▸ (hconn a a).elim id id
      · obtain ⟨v, hv, hvall⟩ := ih hs
        rcases hconn a v with hav | hva
        · exact ⟨a, by simp, fun w hw => (Finset.mem_insert.mp hw).elim
            (fun h => by rw [h]; exact (hconn a a).elim id id) (fun h => htrans a v w hav (hvall w
              h))⟩
        · exact ⟨v, Finset.mem_insert_of_mem hv, fun w hw => (Finset.mem_insert.mp hw).elim
            (fun h => h ▸ hva) (hvall w)⟩
  obtain ⟨v, hv, hvall⟩ := haux hfin.toFinset (by simpa [Set.nonempty_iff_ne_empty] using hne)
  exact ⟨v, by simpa using hv, fun w hw => hvall w (by simpa using hw)⟩

/-! ## `azim_cycle` kit, `ivs_azim_cycle`, and projection lemmas -/

theorem EXIS_SMALLEST_WITH_AZIM_ORD {W : Set V3} {v w p : V3}
    (h1 : ¬(W ⊆ {p})) (hfin : W.Finite) :
    ∃ u : V3, u ≠ p ∧ u ∈ W ∧ ∀ q ∈ W, q ≠ p →
      azim v w p u < azim v w p q ∨
        azim v w p u = azim v w p q ∧
          ‖projection (u - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖ := by
  have hne : {u : V3 | u ∈ W ∧ u ≠ p}.Nonempty := by
    by_contra hc; exact h1 fun x hx => by_contra fun hxp => hc ⟨x, hx, hxp⟩
  obtain ⟨q, hqin, hqmin⟩ := Set.exists_min_image {u : V3 | u ∈ W ∧ u ≠ p}
    (fun x => toLex (azim v w p x, ‖projection (x - v) (w - v)‖)) (hfin.subset fun _ h => h.1) hne
  exact ⟨q, hqin.2, hqin.1, fun r hr hpr => Prod.Lex.toLex_le_toLex.mp (hqmin r ⟨hr, hpr⟩)⟩

theorem AZIM_CYCLE_PROPERTIES {W : Set V3} {p : V3} (hsub : ¬(W ⊆ {p})) (hfin : W.Finite)
    (v w : V3) :
    azimCycle_p3 W v w p ≠ p ∧ azimCycle_p3 W v w p ∈ W ∧
      ∀ q ∈ W, q ≠ p →
        azim v w p (azimCycle_p3 W v w p) < azim v w p q ∨
          azim v w p (azimCycle_p3 W v w p) = azim v w p q ∧
            ‖projection (azimCycle_p3 W v w p - v) (w - v)‖ ≤
              ‖projection (q - v) (w - v)‖ := by
  rw [azimCycle_p3, ite_eq_right hsub]
  exact Classical.epsilon_spec (EXIS_SMALLEST_WITH_AZIM_ORD (v := v) (w := w) hsub hfin)

theorem W_SUBSET_SINGLETON_IMP_IDE {W : Set V3} {p : V3} (h : W ⊆ {p}) (v w : V3) :
    azimCycle_p3 W v w p = p := by simp only [azimCycle_p3, ite_eq_left h]

theorem LINEAR_PROJECTION (t : ℝ) (x e : V3) :
    projection (t • x) e = t • projection x e := by
  unfold projection; simp only [WithLp.ofLp_smul]
  rw [smul_dotProduct, smul_sub, smul_smul, smul_eq_mul, ← mul_div_assoc']

theorem SLIDABLE_PROJECTION (t : ℝ) {e x : V3} (he : e ≠ 0) :
    projection (t • e + x) e = projection x e := by
  have hne : (e.ofLp ⬝ᵥ e.ofLp) ≠ 0 := fun h => he (WithLp.ofLp_injective 2
    (dotProduct_self_eq_zero.mp h))
  unfold projection; simp only [WithLp.ofLp_add, WithLp.ofLp_smul]
  rw [add_dotProduct, smul_dotProduct, add_div, add_smul, smul_eq_mul, mul_div_cancel_right₀ _ hne,
      add_sub_add_left_eq_sub]

theorem IDENTIFY_AZIM_CYCLE {W : Set V3} {v w p u : V3}
    (h1 : ¬(W ⊆ {p})) (h2 : ¬Collinear3 v w p) (h3 : cyclicSet_p3 W v w)
    (h4 : u ≠ p ∧ u ∈ W)
    (h5 : ∀ q ∈ W, q ≠ p →
      azim v w p u < azim v w p q ∨
        azim v w p u = azim v w p q ∧
          ‖projection (u - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖) :
    azimCycle_p3 W v w p = u := by
  obtain ⟨hvw, hWfin, hline, hinter⟩ := h3
  obtain ⟨hu, huW⟩ := h4
  obtain ⟨huu1, huu2, huu3⟩ := AZIM_CYCLE_PROPERTIES h1 hWfin v w
  have hkey : azim v w p u = azim v w p (azimCycle_p3 W v w p) ∧
      ‖projection (azimCycle_p3 W v w p - v) (w - v)‖ = ‖projection (u - v) (w - v)‖ := by
    rcases h5 _ huu2 huu1 with h1' | ⟨h1', h1''⟩ <;> rcases huu3 u huW hu with h2' | ⟨h2', h2''⟩
    · linarith
    · exact absurd h2'.symm h1'.ne
    · exact absurd h1'.symm h2'.ne
    · exact ⟨h1', le_antisymm h2'' h1''⟩
  have hmemAFF : ∀ z ∈ W, z ∉ affineSpan ℝ ({v, w} : Set V3) := fun z hz hz2 =>
    Set.notMem_empty z (hinter ▸ ⟨hz, hz2⟩)
  have hnotcol : ∀ z ∈ W, ¬ Collinear ℝ ({v, w, z} : Set V3) := fun z hz hcol =>
    hmemAFF z hz (Collinear.mem_affineSpan_of_mem_of_ne hcol (by simp) (by simp) (by simp) hvw)
  have huv : u ≠ v := fun h => hmemAFF u huW (h ▸ mem_affineSpan ℝ (by simp))
  have huw : u ≠ w := fun h => hmemAFF u huW (h ▸ mem_affineSpan ℝ (by simp))
  obtain ⟨c, hc, h, hray⟩ := (affGt_pair_iff hvw huv huw).mp
    ((azim_eq_azim_iff h2 (hnotcol u huW) (hnotcol _ huu2)).mp hkey.1)
  have hprojray : projection (azimCycle_p3 W v w p - v) (w - v) = c • projection (u - v) (w - v) :=
    by
    rw [hray, add_comm, SLIDABLE_PROJECTION h (sub_ne_zero.mpr hvw.symm), LINEAR_PROJECTION]
  have hAc : c * ‖projection (u - v) (w - v)‖ = ‖projection (u - v) (w - v)‖ := by
    have h2 := hkey.2; rw [hprojray, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at h2; exact h2
  rcases mul_eq_zero.mp (show ‖projection (u - v) (w - v)‖ * (c - 1) = 0 by linarith) with hA0 | hc1
  · exfalso; apply hmemAFF u huW
    have huv2 : u - v = (((u - v : V3) : Fin 3 → ℝ) ⬝ᵥ ((w - v : V3) : Fin 3 → ℝ) /
        (((w - v : V3) : Fin 3 → ℝ) ⬝ᵥ ((w - v : V3) : Fin 3 → ℝ))) • (w - v) :=
      sub_eq_zero.mp (norm_eq_zero.mp hA0)
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(((u - v : V3) : Fin 3 → ℝ) ⬝ᵥ ((w - v : V3) : Fin 3 → ℝ)) /
      (((w - v : V3) : Fin 3 → ℝ) ⬝ᵥ ((w - v : V3) : Fin 3 → ℝ)), ?_⟩
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add]
    rw [← huv2]
    abel_nf
  · rw [sub_eq_zero.mp hc1, one_smul] at hray
    exact (hline u huW _ huu2 h (by
      rw [show u - azimCycle_p3 W v w p = (u - v) - (azimCycle_p3 W v w p - v) by abel, hray];
        module)).symm

theorem CYCLIC_SET_IMP_NOT_COLLINEAR {W : Set V3} {x y : V3} (h : cyclicSet_p3 W x y) :
    ∀ v ∈ W, ¬Collinear3 v x y := fun v hv hcol =>
  Set.notMem_empty v (h.2.2.2 ▸ ⟨hv, Collinear.mem_affineSpan_of_mem_of_ne hcol (by simp) (by simp)
    (by simp) h.1⟩)

theorem AZIM_CYCLE_EQ_SIGMA_FAN {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : u ∈ setOfEdge v V E) :
    azimCycle_p3 (EE_p3 v E) x v u = sigmaFan x V E v u := by
  have hEE : EE_p3 v E = setOfEdge v V E := UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v
  have hfinEE : (EE_p3 v E).Finite := hfan.2.2.1.1.subset ((EE_SUBSET_UNIONS_E v E).trans hfan.1)
  by_cases hne : setOfEdge v V E = {u}
  · rw [W_SUBSET_SINGLETON_IMP_IDE (hEE ▸ hne.subset) x v, sigmaFan, ite_eq_left hne]
  · have hneE : ¬(EE_p3 v E ⊆ {u}) := fun hc =>
      hne (Set.eq_singleton_iff_unique_mem.mpr ⟨hu, fun w hw => hc (hEE ▸ hw)⟩)
    obtain ⟨hz1, hz2, hz3⟩ := AZIM_CYCLE_PROPERTIES (W := EE_p3 v E) (p := u) hneE hfinEE x v
    obtain ⟨hs1, hs2, hs3⟩ := SIGMA_FAN hne hfan hu
    have hminz : azim x v u (azimCycle_p3 (EE_p3 v E) x v u) ≤ azim x v u (sigmaFan x V E v u) :=
      (hz3 _ (hEE ▸ hs1) hs2).elim le_of_lt fun h => le_of_eq h.1
    exact unique_azim_point_fan hfan
      ((properties_of_setOfEdge_fan x V E v u hfan).mpr hu)
      ((properties_of_setOfEdge_fan x V E v _ hfan).mpr (hEE ▸ hz2))
      ((properties_of_setOfEdge_fan x V E v _ hfan).mpr hs1)
      (le_antisymm hminz (hs3 _ (hEE ▸ hz2) hz1))

theorem IVS_AZIM_AS_SIGMA_FAN {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : u ∈ setOfEdge v V E) :
    ivsAzimCycle_p3 (setOfEdge v V E) x v u =
      Classical.epsilon (fun xx : V3 => xx ∈ setOfEdge v V E ∧ sigmaFan x V E v xx = u) := by
  have hEE := UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v
  rw [ivsAzimCycle_p3, ite_eq_right (Set.nonempty_iff_ne_empty.mp ⟨u, hu⟩)]
  refine congrArg Classical.epsilon (funext fun z => propext ?_)
  by_cases hz : z ∈ setOfEdge v V E
  · rw [← hEE, AZIM_CYCLE_EQ_SIGMA_FAN hfan hz]
  · simp [hz]

theorem IVS_AZIM_PROPERTIES {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : u ∈ setOfEdge v V E) :
    ivsAzimCycle_p3 (setOfEdge v V E) x v u ∈ setOfEdge v V E ∧
      sigmaFan x V E v (ivsAzimCycle_p3 (setOfEdge v V E) x v u) = u := by
  rw [IVS_AZIM_AS_SIGMA_FAN hfan hu]
  have hEu := (properties_of_setOfEdge_fan x V E v u hfan).mpr hu
  exact Classical.epsilon_spec (p := fun z => z ∈ setOfEdge v V E ∧ sigmaFan x V E v z = u)
    ⟨inverse1SigmaFan x V E v u,
      (properties_of_setOfEdge_fan x V E v _ hfan).mp ((INVERSE1_SIGMA_FAN hfan).1 u hEu),
      (INVERSE1_SIGMA_FAN hfan).2.1 u hEu⟩

theorem IVS_AZIM_EQ_INVERSE_SIGMA_FAN {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hw : {v, u} ∈ E) :
    ivsAzimCycle_p3 (EE_p3 v E) x v u = inverse1SigmaFan x V E v u := by
  have hu := (properties_of_setOfEdge_fan x V E v u hfan).mp hw
  rw [UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v]
  obtain ⟨h1, h2⟩ := IVS_AZIM_PROPERTIES hfan hu
  exact mono_sigma_fan hfan h1
    ((properties_of_setOfEdge_fan x V E v _ hfan).mp ((INVERSE1_SIGMA_FAN hfan).1 u hw))
    (h2.trans ((INVERSE1_SIGMA_FAN hfan).2.1 u hw).symm)

theorem EE_OF_HYP_PERMUTES_DARTS (x : V3) (V : Set V3) (E : Set (Set V3)) :
    permutesF_p3 (eeOfHyp_p3 x V E) (dartsOfHyp_p3 E V) :=
  ⟨fun d hd => by rw [eeOfHyp_p3, ite_eq_left hd]; exact V_IN_DARTS_IMP_SWICH_SO_DO hd,
   fun d hd => by rw [eeOfHyp_p3, ite_eq_right hd],
   fun a ha b hb hab => by
     rw [eeOfHyp_p3, ite_eq_left ha, eeOfHyp_p3, ite_eq_left hb, Prod.mk.injEq] at hab
     exact Prod.ext hab.2 hab.1⟩

theorem FAN_IMP_FINITE_EE {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E)
    (v : V3) : (EE_p3 v E).Finite :=
  hfan.2.2.1.1.subset ((EE_SUBSET_UNIONS_E v E).trans hfan.1)

theorem SIG_AND_INVERSE1_SIG {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E)
    {u w v : V3} (hw : {u, w} ∈ E) (hv : sigmaFan x V E u w = v) :
    inverse1SigmaFan x V E u v = w := by
  have hmem := (properties_of_setOfEdge_fan x V E u w hfan).mp hw
  have hve : {u, v} ∈ E := hv ▸ (properties_of_setOfEdge_fan x V E u _ hfan).mpr
    (sigma_fan_in_setOfEdge hfan hmem)
  have hin := INVERSE1_SIGMA_FAN (x := x) (V := V) (E := E) (v := u) hfan
  exact mono_sigma_fan hfan ((properties_of_setOfEdge_fan x V E u _ hfan).mp (hin.1 v hve)) hmem
    ((hin.2.1 v hve).trans hv.symm)

theorem INVERSE1_SIG_AND_SIG {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E)
    {u v w : V3} (hv : {u, v} ∈ E) (hw : inverse1SigmaFan x V E u v = w) :
    sigmaFan x V E u w = v :=
  hw ▸ (INVERSE1_SIGMA_FAN (x := x) (V := V) (E := E) (v := u) hfan).2.1 v hv

end Kepler.Text
end

/-! ### Section: `FanHypermap` -/
section
/-!
# Fan Hypermap Darts, Orbits, and Face-Vertex Bijection (`WRGCVDR.hl` Part 2)

Port of the fan-hypermap dart and bijection machinery from Flyspeck `local/WRGCVDR.hl`:
* `nnOfHyp_p3` and `ffOfHyp_p3` permutation proofs on fan darts.
* `FIRST_AAUHTVE`, `HYP_LEMMA`, and `ELMS_OF_HYPERMAP_HYP`.
* `N_HYP_TO_AZIM_CYCLE_LEM`, `ITER_AZIM_CYCLE_EQ_ITER_SIGMA`,
  `CYCLIC_SET_IMP_STABLE_SET2`, `FAN_IMP_BIJ_V_NODE_OF_HYP`, and `BIJ_BETWEEN_FF_AND_V`.
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set

/-! ## FAN darts machinery: `nnOfHyp_p3` / `ffOfHyp_p3` vs `nFanPair` / `fFanPair` -/

private theorem nnOfHyp_isolated {x : V3} {V : Set V3} {E : Set (Set V3)}
    {y : V3 × V3} (hy : y.1 = y.2 ∧ y.1 ∈ V ∧ EE_p3 y.1 E = ∅) :
    nnOfHyp_p3 x V E y = y := by
  have hd : y ∈ dartsOfHyp_p3 E V := Or.inr hy
  simp only [nnOfHyp_p3, hd, ↓reduceIte]
  rw [W_SUBSET_SINGLETON_IMP_IDE (v := x) (w := y.1) (p := y.2) (by simp [hy.2.2])]

private theorem ffOfHyp_isolated {x : V3} {V : Set V3} {E : Set (Set V3)}
    {y : V3 × V3} (hy : y.1 = y.2 ∧ y.1 ∈ V ∧ EE_p3 y.1 E = ∅) :
    ffOfHyp_p3 x V E y = y := by
  have hd : y ∈ dartsOfHyp_p3 E V := Or.inr hy
  have hE : EE_p3 y.2 E = ∅ := hy.1 ▸ hy.2.2
  simp only [ffOfHyp_p3, hd, ↓reduceIte, hE, ivsAzimCycle_p3]
  exact Prod.ext hy.1.symm hy.1

private theorem nnOfHyp_eq_nFanPair {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {y : V3 × V3} (hy : y ∈ dart1OfFan V E) :
    nnOfHyp_p3 x V E y = nFanPair x V E y := by
  have hd : y ∈ dartsOfHyp_p3 E V := Or.inl hy
  have hy2 := (properties_of_setOfEdge_fan x V E y.1 y.2 hfan).mp hy
  simp only [nnOfHyp_p3, hd, ↓reduceIte, AZIM_CYCLE_EQ_SIGMA_FAN hfan hy2, nFanPair]

private theorem ffOfHyp_eq_fFanPair {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {y : V3 × V3} (hy : y ∈ dart1OfFan V E) :
    ffOfHyp_p3 x V E y = fFanPair x V E y := by
  have hd : y ∈ dartsOfHyp_p3 E V := Or.inl hy
  have hw : {y.2, y.1} ∈ E := Set.pair_comm _ _ ▸ hy
  simp only [ffOfHyp_p3, hd, ↓reduceIte, IVS_AZIM_EQ_INVERSE_SIGMA_FAN hfan hw,
    inverse_sigma_fan_eq_inverse1 hfan hw, fFanPair]

private theorem sigmaFan_ne_self {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {y : V3 × V3} (hy : y ∈ dart1OfFan V E) :
    sigmaFan x V E y.1 y.2 ≠ y.1 := fun h => by
  have hsig := sigma_fan_in_setOfEdge hfan ((properties_of_setOfEdge_fan x V E y.1 y.2 hfan).mp hy)
  rw [h] at hsig
  exact edge_ne_of_fan hfan ((properties_of_setOfEdge_fan x V E y.1 y.1 hfan).mpr hsig) rfl

private theorem invSigmaFan_ne_self {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {y : V3 × V3} (hy : y ∈ dart1OfFan V E) :
    inverseSigmaFan x V E y.2 y.1 ≠ y.2 := fun h => by
  have hmem := (properties_of_setOfEdge_fan x V E y.2 y.1 hfan).mp (Set.pair_comm _ _ ▸ hy)
  have h1 : extensionSigmaFan x V E y.2 (inverseSigmaFan x V E y.2 y.1) = y.1 :=
    congrFun (inverse_sigma_fan_comp hfan (u := y.1) hmem).2 y.1
  have hnm : y.2 ∉ setOfEdge y.2 V E := fun hm =>
    edge_ne_of_fan hfan ((properties_of_setOfEdge_fan x V E y.2 y.2 hfan).mpr hm) rfl
  rw [h, show extensionSigmaFan x V E y.2 y.2 = y.2 by simp [extensionSigmaFan, hnm]] at h1
  exact edge_ne_of_fan hfan hy h1.symm

/-- WRGCVDR.hl:1302 `IN_DARTS_IFF_NN_OF_HYP_TOO`. -/
theorem IN_DARTS_IFF_NN_OF_HYP_TOO {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) (y : V3 × V3) :
    y ∈ dartsOfHyp_p3 E V ↔ nnOfHyp_p3 x V E y ∈ dartsOfHyp_p3 E V := by
  constructor
  · rintro (h1 | h2)
    · rw [nnOfHyp_eq_nFanPair _hfan h1]; exact Or.inl (nFanPair_mem_dart1 _hfan h1)
    · rw [nnOfHyp_isolated h2]; exact Or.inr h2
  · intro hy; by_contra hnd; simp [nnOfHyp_p3, hnd] at hy

/-- WRGCVDR.hl:1372 `FAN_IMP_NN_OF_HYP_PERMUTES_DARTS`. -/
theorem FAN_IMP_NN_OF_HYP_PERMUTES_DARTS {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) : permutesF_p3 (nnOfHyp_p3 x V E) (dartsOfHyp_p3 E V) := by
  refine ⟨fun d hd => (IN_DARTS_IFF_NN_OF_HYP_TOO _hfan d).mp hd,
    fun d hd => by simp [nnOfHyp_p3, hd], ?_⟩
  intro a ha b hb hab
  rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
  · rw [nnOfHyp_eq_nFanPair _hfan ha1, nnOfHyp_eq_nFanPair _hfan hb1] at hab
    simp only [nFanPair, Prod.mk.injEq] at hab
    have hmem1 := (properties_of_setOfEdge_fan x V E a.1 a.2 _hfan).mp ha1
    have hmem2 := (properties_of_setOfEdge_fan x V E b.1 b.2 _hfan).mp hb1
    rw [← hab.1] at hmem2
    exact Prod.ext hab.1 (mono_sigma_fan _hfan hmem1 hmem2 (hab.1 ▸ hab.2))
  · rw [nnOfHyp_eq_nFanPair _hfan ha1, nnOfHyp_isolated hb2] at hab
    simp only [nFanPair, Prod.ext_iff] at hab
    exact absurd (hab.2.trans (hb2.1.symm.trans hab.1.symm)) (sigmaFan_ne_self _hfan ha1)
  · rw [nnOfHyp_isolated ha2, nnOfHyp_eq_nFanPair _hfan hb1] at hab
    simp only [nFanPair, Prod.ext_iff] at hab
    exact absurd (hab.2.symm.trans (ha2.1.symm.trans hab.1)) (sigmaFan_ne_self _hfan hb1)
  · rwa [nnOfHyp_isolated ha2, nnOfHyp_isolated hb2] at hab

/-- WRGCVDR.hl:1521 `IVS_AZIM_EMPTY_IDE`. -/
theorem IVS_AZIM_EMPTY_IDE (x y t : V3) : ivsAzimCycle_p3 ∅ x y t = t := by
  simp [ivsAzimCycle_p3]

/-- WRGCVDR.hl:1529 `FAN_IMP_IN_DARTS_IFF_FF_TOO`. -/
theorem FAN_IMP_IN_DARTS_IFF_FF_TOO {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) (y : V3 × V3) :
    y ∈ dartsOfHyp_p3 E V ↔ ffOfHyp_p3 x V E y ∈ dartsOfHyp_p3 E V := by
  constructor
  · rintro (h1 | h2)
    · rw [ffOfHyp_eq_fFanPair _hfan h1]; exact Or.inl (fFanPair_mem_dart1 _hfan h1)
    · rw [ffOfHyp_isolated h2]; exact Or.inr h2
  · intro hy; by_contra hnd; simp [ffOfHyp_p3, hnd] at hy

/-- WRGCVDR.hl:1748 `nn_of_hyp3_alt`. -/
theorem nn_of_hyp3_alt (x : V3) (V : Set V3) (E : Set (Set V3)) (y : V3 × V3) :
    nnOfHyp_p3 x V E y =
      @ite (V3 × V3) (y ∉ dartsOfHyp_p3 E V ∨ y ∈ selfPairs_p3 E V)
        (Classical.propDecidable _) y (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) := by
  by_cases h : y ∈ dartsOfHyp_p3 E V
  · by_cases hs : y ∈ selfPairs_p3 E V
    · simp [nnOfHyp_isolated hs, hs]
    · simp [nnOfHyp_p3, h, hs]
  · simp [nnOfHyp_p3, h]

/-- WRGCVDR.hl:1762 `ff_of_hyp3`. -/
theorem ff_of_hyp3 (x : V3) (V : Set V3) (E : Set (Set V3)) (u : V3 × V3) :
    ffOfHyp_p3 x V E u =
      @ite (V3 × V3) (u ∉ dartsOfHyp_p3 E V ∨ u ∈ selfPairs_p3 E V)
        (Classical.propDecidable _) u (u.2, ivsAzimCycle_p3 (EE_p3 u.2 E) x u.2 u.1) := by
  by_cases h : u ∈ dartsOfHyp_p3 E V
  · by_cases hs : u ∈ selfPairs_p3 E V
    · simp [ffOfHyp_isolated hs, hs]
    · simp [ffOfHyp_p3, h, hs]
  · simp [ffOfHyp_p3, h]

/-- WRGCVDR.hl:1610 `FAN_IMP_FACE_MAP_PERMUTES_DARTS`. -/
theorem FAN_IMP_FACE_MAP_PERMUTES_DARTS {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) : permutesF_p3 (ffOfHyp_p3 x V E) (dartsOfHyp_p3 E V) := by
  refine ⟨fun d hd => (FAN_IMP_IN_DARTS_IFF_FF_TOO _hfan d).mp hd,
    fun d hd => by simp [ffOfHyp_p3, hd], ?_⟩
  intro a ha b hb hab
  rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
  · rw [ffOfHyp_eq_fFanPair _hfan ha1, ffOfHyp_eq_fFanPair _hfan hb1] at hab
    simp only [fFanPair, Prod.mk.injEq] at hab
    have hmem := (properties_of_setOfEdge_fan x V E a.2 a.1 _hfan).mp (Set.pair_comm _ _ ▸ ha1)
    have hcomp := (inverse_sigma_fan_comp _hfan (u := a.1) hmem).2
    have h1 : extensionSigmaFan x V E a.2 (inverseSigmaFan x V E a.2 a.1) = a.1 :=
      congrFun hcomp a.1
    have h2 : extensionSigmaFan x V E a.2 (inverseSigmaFan x V E a.2 b.1) = b.1 :=
      congrFun hcomp b.1
    have hc2 : inverseSigmaFan x V E a.2 a.1 = inverseSigmaFan x V E a.2 b.1 :=
      hab.1 ▸ hab.2
    rw [hc2] at h1
    exact Prod.ext (h1.symm.trans h2) hab.1
  · rw [ffOfHyp_eq_fFanPair _hfan ha1, ffOfHyp_isolated hb2] at hab
    simp only [fFanPair, Prod.ext_iff] at hab
    exact absurd (hab.2.trans (hb2.1.symm.trans hab.1.symm)) (invSigmaFan_ne_self _hfan ha1)
  · rw [ffOfHyp_isolated ha2, ffOfHyp_eq_fFanPair _hfan hb1] at hab
    simp only [fFanPair, Prod.ext_iff] at hab
    exact absurd (hab.2.symm.trans (ha2.1.symm.trans hab.1)) (invSigmaFan_ne_self _hfan hb1)
  · rwa [ffOfHyp_isolated ha2, ffOfHyp_isolated hb2] at hab

/-- WRGCVDR.hl:1779 `FAN_IMP_FIMITE_DARTS`. -/
theorem FAN_IMP_FIMITE_DARTS {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    (dartsOfHyp_p3 E V).Finite :=
  (hfan.2.2.1.1.prod hfan.2.2.1.1).subset fun _ hp => IN_DARTS_HYP_IMP_FST_SND_IN_V hfan.1 hp

/-- WRGCVDR.hl:1802 `FAN_IMP_EE_EQ_SET_OF_EDGE`. -/
theorem FAN_IMP_EE_EQ_SET_OF_EDGE {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (v : V3) : EE_p3 v E = setOfEdge v V E :=
  UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v

/-- WRGCVDR.hl:1809 `FAN_IMP_IN_SELF_PAIRS_IFF_FF_OF_HYP`. -/
theorem FAN_IMP_IN_SELF_PAIRS_IFF_FF_OF_HYP {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) (y : V3 × V3) :
    y ∈ selfPairs_p3 E V ↔ ffOfHyp_p3 x V E y ∈ selfPairs_p3 E V := by
  constructor
  · intro hy; rwa [ffOfHyp_isolated hy]
  · intro hy
    by_cases hd : y ∈ dartsOfHyp_p3 E V
    · rcases hd with h1 | h2
      · rw [ffOfHyp_eq_fFanPair _hfan h1, fFanPair] at hy
        exact absurd hy.1.symm (invSigmaFan_ne_self _hfan h1)
      · exact h2
    · simpa [ffOfHyp_p3, hd] using hy

/-- Kit: the `Hypermap` witness underlying `FIRST_AAUHTVE`/`HYP_LEMMA`/`ELMS_OF_HYPERMAP_HYP`. -/
private theorem p3_exists_hyp_hypermap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E := by
  have hfin := FAN_IMP_FIMITE_DARTS hfan
  have hcoe : (↑hfin.toFinset : Set (V3 × V3)) = dartsOfHyp_p3 E V := hfin.coe_toFinset
  have mkPerm : ∀ {g : V3 × V3 → V3 × V3}, permutesF_p3 g (dartsOfHyp_p3 E V) →
      ∃ p : Equiv.Perm (V3 × V3),
        (∀ d, d ∉ hfin.toFinset → p d = d) ∧ (p : V3 × V3 → V3 × V3) = g := by
    intro g hp
    have himg : g '' dartsOfHyp_p3 E V ⊆ dartsOfHyp_p3 E V := Set.mapsTo_iff_image_subset.mp hp.1
    have hsurj : Set.SurjOn g (dartsOfHyp_p3 E V) (dartsOfHyp_p3 E V) := by
      rw [Set.SurjOn, Set.eq_of_subset_of_ncard_le himg (Set.InjOn.ncard_image hp.2.2).ge hfin]
    have hBr := bijOn_res hcoe ⟨hp.1, hp.2.2, hsurj⟩
    refine ⟨extendPerm hfin.toFinset g hBr, extendPerm_permutes, funext fun d => ?_⟩
    simp only [extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res, hcoe]
    by_cases hd : d ∈ dartsOfHyp_p3 E V
    · simp [hd]
    · simp [hd, hp.2.1 d hd]
  obtain ⟨pe, hpe_p, hHe⟩ := mkPerm (EE_OF_HYP_PERMUTES_DARTS x V E)
  obtain ⟨pn, hpn_p, hHn⟩ := mkPerm (FAN_IMP_NN_OF_HYP_PERMUTES_DARTS hfan)
  obtain ⟨pf, hpf_p, hHf⟩ := mkPerm (FAN_IMP_FACE_MAP_PERMUTES_DARTS hfan)
  refine ⟨⟨hfin.toFinset, pe, pn, pf, hpe_p, hpn_p, hpf_p, ?_⟩, hcoe, hHe, hHn, hHf⟩
  refine Equiv.Perm.ext fun d => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hHe, hHn, hHf]
  by_cases hd : d ∈ dartsOfHyp_p3 E V
  · rcases hd with hord | hself
    · rw [ffOfHyp_eq_fFanPair hfan hord]
      have hf1 := fFanPair_mem_dart1 hfan hord
      rw [nnOfHyp_eq_nFanPair hfan hf1]
      have hn1 : nFanPair x V E (fFanPair x V E d) ∈ dartsOfHyp_p3 E V :=
        Or.inl (nFanPair_mem_dart1 hfan hf1)
      simp only [eeOfHyp_p3, hn1, ↓reduceIte]
      exact condition_hypermap_fan hfan d hord
    · rw [ffOfHyp_isolated hself, nnOfHyp_isolated hself]
      have hd' : d ∈ dartsOfHyp_p3 E V := Or.inr hself
      simp only [eeOfHyp_p3, hd', ↓reduceIte]
      exact Prod.ext hself.1.symm hself.1
  · simp [ffOfHyp_p3, nnOfHyp_p3, eeOfHyp_p3, hd]

/-- WRGCVDR.hl:1846 `FIRST_AAUHTVE`: under `FAN`, the components of `HYP`
carry a hypermap structure with `e² = I`. -/
theorem FIRST_AAUHTVE {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E ∧
      (H.edgeMap : V3 × V3 → V3 × V3) ∘ (H.edgeMap : V3 × V3 → V3 × V3) = id := by
  obtain ⟨H, hd, he, hn, hf⟩ := p3_exists_hyp_hypermap _hfan
  refine ⟨H, hd, he, hn, hf, ?_⟩
  rw [he]; funext d
  by_cases hm : d ∈ dartsOfHyp_p3 E V
  · have hsw := V_IN_DARTS_IMP_SWICH_SO_DO hm
    have hfirst : eeOfHyp_p3 x V E d = (d.2, d.1) := by
      rw [eeOfHyp_p3, ite_eq_left hm]
    change eeOfHyp_p3 x V E (eeOfHyp_p3 x V E d) = d
    rw [hfirst, eeOfHyp_p3, ite_eq_left hsw]
  · simp [eeOfHyp_p3, hm]

/-- WRGCVDR.hl:1966 `HYP_LEMMA` (structure encoding: the tuple is realized
by an honest `Hypermap`). -/
theorem HYP_LEMMA {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E := p3_exists_hyp_hypermap _hfan

/-- WRGCVDR.hl:1986 `ELMS_OF_HYPERMAP_HYP` (component reading of
`hypermap (HYP (x,V,E))`). -/
theorem ELMS_OF_HYPERMAP_HYP {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      HYP_p3 x V E = ((↑H.darts : Set (V3 × V3)),
        ((H.edgeMap : V3 × V3 → V3 × V3),
          ((H.nodeMap : V3 × V3 → V3 × V3), (H.faceMap : V3 × V3 → V3 × V3)))) := by
  obtain ⟨H, hd, he, hn, hf⟩ := p3_exists_hyp_hypermap _hfan
  exact ⟨H, Prod.ext hd.symm (Prod.ext he.symm (Prod.ext hn.symm hf.symm))⟩

/-- WRGCVDR.hl:2030 `iter_sigma_fan_in_set_of_edge`. -/
theorem iter_sigma_fan_in_set_of_edge {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : u ∈ setOfEdge v V E) (n : ℕ) :
    (sigmaFan x V E v)^[n] u ∈ setOfEdge v V E := by
  induction n with
  | zero => exact hu
  | succ k ih => rw [Function.iterate_succ_apply']; exact sigma_fan_in_setOfEdge hfan ih

/-! ## Orbits of the nn map; faces as orbits -/

/-- WRGCVDR.hl:1995 `N_HYP_TO_AZIM_CYCLE_LEM`. -/
theorem N_HYP_TO_AZIM_CYCLE_LEM {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {u v : V3} (_huv : (u, v) ∈ dartsOfHyp_p3 E V) (n : ℕ) :
    (nnOfHyp_p3 x V E)^[n] (u, v) = (u, (azimCycle_p3 (EE_p3 u E) x u)^[n] v) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hkD : (nnOfHyp_p3 x V E)^[k] (u, v) ∈ dartsOfHyp_p3 E V := by
      clear ih
      induction k with
      | zero => exact _huv
      | succ j jh =>
        rw [Function.iterate_succ_apply']
        exact (IN_DARTS_IFF_NN_OF_HYP_TOO _hfan _).mp jh
    rw [ih] at hkD
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [nnOfHyp_p3, hkD]

/-- WRGCVDR.hl:2044 `ITER_AZIM_CYCLE_EQ_ITER_SIGMA`. -/
theorem ITER_AZIM_CYCLE_EQ_ITER_SIGMA {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {v u : V3} (_hv : {v, u} ∈ E) (a : V3) (_ha : a ∈ EE_p3 v E)
    (n : ℕ) :
    (azimCycle_p3 (EE_p3 v E) x v)^[n] a = (sigmaFan x V E v)^[n] a := by
  have haE : a ∈ setOfEdge v V E := UNI_E_IMP_EE_EQ_SET_OF_EDGE _hfan.1 v ▸ _ha
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact AZIM_CYCLE_EQ_SIGMA_FAN _hfan (iter_sigma_fan_in_set_of_edge _hfan haE k)

/-- WRGCVDR.hl:2070 `pmp_to_iter`. -/
theorem pmp_to_iter (f : V3 → Set V3 → Set (Set V3) → V3 → V3 → V3) (x : V3) (V : Set V3)
    (E : Set (Set V3)) (v w : V3) (n : ℕ) :
    powerMapPoints_p3 f x V E v w n = (f x V E v)^[n] w := rfl

/-! ### Private aux kit and bij theorems -/

private theorem p3_nodeMem_iterate {x : V3} {V : Set V3} {E : Set (Set V3)}
    {H : Hypermap (V3 × V3)}
    (hn : (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E) (d w : V3 × V3) :
    w ∈ H.node d ↔ ∃ n : ℕ, (nnOfHyp_p3 x V E)^[n] d = w := by
  simp only [Hypermap.node, orbitMap, Set.mem_ofPred_eq, Equiv.Perm.coe_pow, hn]

/-- Faces are orbits of the face map (bridge, generic form). -/
theorem p3_faceEqOrbit {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    H.face d = orbitF_p3 (H.faceMap : α → α) d := by
  ext y; simp only [Hypermap.face, orbitMap, orbitF_p3, Set.mem_ofPred_eq, Equiv.Perm.coe_pow]

private theorem p3_fst_iterate (x : V3) (V : Set V3) (E : Set (Set V3)) :
    ∀ (m : ℕ) (d : V3 × V3), ((nnOfHyp_p3 x V E)^[m] d).1 = d.1 := by
  have hFst : ∀ d : V3 × V3, (nnOfHyp_p3 x V E d).1 = d.1 := fun d => by
    unfold nnOfHyp_p3; split <;> rfl
  intro m
  induction m with
  | zero => intro d; rfl
  | succ k ih => intro d; rw [Function.iterate_succ_apply', hFst, ih]

/-- WRGCVDR.hl:589 `DIH2K_IMP_PRE_SIMPLE_HYP`. -/
theorem p3_preSimple {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (hd : dih2k_p3 H k) (hk : k ≠ 0) :
    ∀ z ∈ H.darts, (H.nodeMap : α → α) z ∉ H.face z := by
  intro z hz hmem
  have hfinS : (H.face z).Finite := H.darts.finite_toSet.subset (H.face_subset_darts hz)
  have hSle : (H.face z).ncard ≤ k := by
    rw [p3_faceEqOrbit]
    exact HAVING_ORDERS_K_IMP_CARD_ORBIT_LE_K (f := (H.faceMap : α → α)) hd.2.2.1 hk z
  have hinter : H.face z ∩ ((H.nodeMap : α → α) '' H.face z) ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp ⟨_, hmem, z, H.mem_face_self z, rfl⟩
  have hcard := CARD_UNION_NOT_DISTJ_LT hfinS (hfinS.image _) hinter
  have himg : ((H.nodeMap : α → α) '' H.face z).ncard ≤ (H.face z).ncard :=
    Set.ncard_image_le hfinS
  rw [← hd.2.1 z hz, Set.ncard_coe_finset, hd.1] at hcard
  omega

/-- WRGCVDR.hl:641 `DIH2K_IMP_SIMPLE_HYPERMAP`. -/
theorem p3_simple {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (hd : dih2k_p3 H k) (hk : k ≠ 0) : H.Simple := by
  intro z hz
  have hnode : H.node z = {z, (H.nodeMap : α → α) z} := by
    have hno : H.node z = orbitF_p3 (H.nodeMap : α → α) z := by
      simp only [Hypermap.node, orbitMap, orbitF_p3, Equiv.Perm.coe_pow]
    rw [hno, HAS_ORDERS_IMP_ORBIT_MAP_FIRST_ROW hd.2.2.2.2 two_ne_zero z]
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hnlt, rfl⟩
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
  ext w
  constructor
  · rintro ⟨hn', hf'⟩
    rw [hnode] at hn'
    rcases hn' with rfl | rfl
    · rfl
    · exact absurd hf' (p3_preSimple hd hk z hz)
  · rintro rfl; exact ⟨H.mem_node_self w, H.mem_face_self w⟩

/-- WRGCVDR.hl:717 `DIH_IMP_EVERY_NODE_INTER_FACE`. -/
theorem p3_everyNode {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (hd : dih2k_p3 H k) {a b : α} (ha : a ∈ H.darts) (hb : b ∈ H.darts) :
    ∃ d, d ∈ H.node a ∧ d ∈ H.face b := by
  have ha' : a ∈ H.face b ∪ (H.nodeMap : α → α) '' H.face b := by
    rw [← hd.2.1 b hb]; exact ha
  rcases ha' with h1 | ⟨z, hzF, hza⟩
  · exact ⟨a, H.mem_node_self a, h1⟩
  · refine ⟨z, ⟨1, ?_⟩, hzF⟩
    have h2 : (H.nodeMap : α → α)^[2] z = z := congrFun hd.2.2.2.2.2 z
    simpa [Equiv.Perm.coe_pow, ← hza] using h2

/-- WRGCVDR.hl:2080 `CYCLIC_SET_IMP_STABLE_SET2`. -/
theorem CYCLIC_SET_IMP_STABLE_SET2 {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {v u : V3} (_hv : {v, u} ∈ E) (a : V3) (_ha : a ∈ EE_p3 v E) :
    EE_p3 v E = {y | ∃ n : ℕ, y = (azimCycle_p3 (EE_p3 v E) x v)^[n] a} := by
  have hEE : EE_p3 v E = setOfEdge v V E := UNI_E_IMP_EE_EQ_SET_OF_EDGE _hfan.1 v
  have hae : {v, a} ∈ E := (properties_of_setOfEdge_fan x V E v a _hfan).mpr (hEE ▸ _ha)
  ext y
  rw [show (y ∈ EE_p3 v E) ↔ y ∈ setOfOrbitsPointsFan x V E v a by
    rw [hEE, orbit_eq_setOfEdge _hfan hae]]
  simp only [setOfOrbitsPointsFan, Set.mem_ofPred_eq,
    ITER_AZIM_CYCLE_EQ_ITER_SIGMA _hfan _hv a _ha, eq_comm]

/-- Two darts with the same first component lie in the same node orbit. -/
private theorem p3_same_fst_node {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d1 d2 : V3 × V3} (hd1 : d1 ∈ dartsOfHyp_p3 E V)
    (hd2 : d2 ∈ dartsOfHyp_p3 E V) (h12 : d1.1 = d2.1) :
    d2 ∈ orbitF_p3 (nnOfHyp_p3 x V E) d1 := by
  rcases hd1 with ho1 | hs1 <;> rcases hd2 with ho2 | hs2
  · have hvE2 : d2.2 ∈ EE_p3 d1.1 E := h12.symm ▸ ho2
    obtain ⟨m, hm⟩ :=
      (CYCLIC_SET_IMP_STABLE_SET2 (x := x) hfan ho1 d1.2 ho1) ▸ hvE2
    exact ⟨m, by rw [N_HYP_TO_AZIM_CYCLE_LEM hfan (Or.inl ho1) m]; exact Prod.ext h12 hm.symm⟩
  · exact absurd (show d1.2 ∈ EE_p3 d1.1 E from ho1) (by rw [h12, hs2.2.2]; exact id)
  · exact absurd (show d2.2 ∈ EE_p3 d1.1 E from h12.symm ▸ ho2) (by rw [hs1.2.2]; exact id)
  · exact ⟨0, Prod.ext h12 (hs1.1.symm.trans (h12.trans hs2.1))⟩

/-- WRGCVDR.hl:2106 `FAN_IMP_BIJ_V_NODE_OF_HYP`. -/
theorem FAN_IMP_BIJ_V_NODE_OF_HYP {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E ∧
      Set.BijOn
        (fun u : V3 =>
          @ite (Set (V3 × V3)) (u ∈ V) (Classical.propDecidable _)
            (H.node (u, chooseNdPoint_p3 u E V)) ∅)
        V ((fun y : V3 × V3 => H.node y) '' dartsOfHyp_p3 E V) := by
  obtain ⟨H, hd, he, hn, hf⟩ := p3_exists_hyp_hypermap _hfan
  refine ⟨H, hd, he, hn, hf, ?_, ?_, ?_⟩
  · intro u hu
    simpa [hu] using Set.mem_image_of_mem H.node (choose_nd_point u E V _hfan.1 hu).2
  · intro u1 hu1 u2 hu2 heq
    simp only [hu1, hu2, ↓reduceIte] at heq
    obtain ⟨n, hnn⟩ := (p3_nodeMem_iterate hn _ _).mp (heq ▸ H.mem_node_self _)
    have hfst := p3_fst_iterate x V E n (u2, chooseNdPoint_p3 u2 E V)
    rwa [hnn] at hfst
  · rintro _ ⟨d, hdD, rfl⟩
    have hdV : d.1 ∈ V := (IN_DARTS_HYP_IMP_FST_SND_IN_V _hfan.1 hdD).1
    refine ⟨d.1, hdV, ?_⟩
    simp only [hdV, ↓reduceIte]
    have hc := (choose_nd_point d.1 E V _hfan.1 hdV).2
    exact H.node_eq_of_mem ((p3_nodeMem_iterate hn _ _).mpr (p3_same_fst_node _hfan hc hdD rfl))

/-- WRGCVDR.hl:2311 `LOCAL_FAN_IMP_FF_SUBSET_DARTS`. -/
theorem LOCAL_FAN_IMP_FF_SUBSET_DARTS {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (h : localFan_p3 V E FF) : FF ⊆ dartsOfHyp_p3 E V := by
  obtain ⟨H, hd, -, -, -, -, ⟨x, hx, hFx⟩, -⟩ := h
  rw [hFx, ← hd]; exact H.face_subset_darts hx

/-- WRGCVDR.hl:2333 `LOCAL_IMP_FINITE_DARTS`. -/
theorem LOCAL_IMP_FINITE_DARTS {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p3 V E FF) : (dartsOfHyp_p3 E V).Finite := by
  obtain ⟨H, hd, -⟩ := h; rw [← hd]; exact H.darts.finite_toSet

/-- WRGCVDR.hl:2345 `LOCAL_FAN_FINITE_FF`. -/
theorem LOCAL_FAN_FINITE_FF {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p3 V E FF) : FF.Finite :=
  (LOCAL_IMP_FINITE_DARTS h).subset (LOCAL_FAN_IMP_FF_SUBSET_DARTS h)

/-- Shared local-fan face properties (`FF.ncard ≠ 0` and face constancy on `FF`). -/
private theorem localFan_face_kit {FF : Set (V3 × V3)}
    {H : Hypermap (V3 × V3)} {z : V3 × V3}
    (hfin : FF.Finite) (hFF : FF = H.face z) (hdih : dih2k_p3 H FF.ncard) :
    FF.ncard ≠ 0 ∧ ∀ d ∈ FF, H.face d = FF := by
  have hk : FF.ncard ≠ 0 := by
    intro h0
    have hz : z ∈ FF := hFF ▸ H.mem_face_self z
    rw [(Set.ncard_eq_zero hfin).mp h0] at hz
    exact hz
  refine ⟨hk, fun d hdF => ?_⟩
  rw [hFF, p3_faceEqOrbit]
  exact HAS_ORDK_IN_ORBIT_IMP_SAME_ORBIT (f := (H.faceMap : V3 × V3 → V3 × V3))
    hdih.2.2.1 hk (p3_faceEqOrbit H z ▸ hFF ▸ hdF)

/-- WRGCVDR.hl:2362 `LOCAL_FAN_IMP_BIJ_FF_NODES`. -/
theorem LOCAL_FAN_IMP_BIJ_FF_NODES {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (_h : localFan_p3 V E FF) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 0 V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 0 V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 0 V E ∧
      Set.BijOn (fun y : V3 × V3 => H.node y) FF
        ((fun y : V3 × V3 => H.node y) '' dartsOfHyp_p3 E V) := by
  have hkeep := _h
  obtain ⟨H, hd, he, hn, hf, -, ⟨z, hzd, hFF⟩, hdih⟩ := _h
  obtain ⟨hk, hface⟩ := localFan_face_kit (LOCAL_FAN_FINITE_FF hkeep) hFF hdih
  refine ⟨H, hd, he, hn, hf,
    fun d hdF => ⟨d, LOCAL_FAN_IMP_FF_SUBSET_DARTS hkeep hdF, rfl⟩, ?_, ?_⟩
  · intro d1 hd1 d2 hd2 heq
    have hnode2 : d2 ∈ H.node d1 := by
      rw [show H.node d1 = H.node d2 from heq]
      exact H.mem_node_self d2
    have hboth : d2 ∈ H.node d1 ∩ H.face d1 := ⟨hnode2, hface d1 hd1 ▸ hd2⟩
    rw [p3_simple hdih hk d1 (H.face_subset_darts hzd (hFF ▸ hd1))] at hboth
    exact hboth.symm
  · rintro _ ⟨d, hdD, rfl⟩
    obtain ⟨e, heN, heF⟩ := p3_everyNode hdih (hd ▸ hdD) hzd
    exact ⟨e, hFF ▸ heF, (H.node_eq_of_mem heN).symm⟩

/-- WRGCVDR.hl:2508 `NOT_IN_DARTS_NN_OF_HYP_POWER_IDE`. -/
theorem NOT_IN_DARTS_NN_OF_HYP_POWER_IDE (x : V3) (V : Set V3) (E : Set (Set V3))
    {y : V3 × V3} (h : y ∉ dartsOfHyp_p3 E V) :
    ∀ n : ℕ, (nnOfHyp_p3 x V E)^[n] y = y := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [nnOfHyp_p3, h]

/-- WRGCVDR.hl:2519 `IN_NODE_IMP_FIRST_EQ`. -/
theorem IN_NODE_IMP_FIRST_EQ {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E)
    {H : Hypermap (V3 × V3)}
    (_hd : (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V)
    (_he : (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E)
    (_hn : (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E)
    (_hf : (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E)
    {a b : V3 × V3} (_ha : a ∈ H.node b) : a.1 = b.1 := by
  obtain ⟨n, rfl⟩ := (p3_nodeMem_iterate _hn b a).mp _ha
  exact p3_fst_iterate x V E n b

/-- WRGCVDR.hl:2548 `BIJ_BETWEEN_FF_AND_V`. -/
theorem BIJ_BETWEEN_FF_AND_V {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (_h : localFan_p3 V E FF) : Set.BijOn (fun d : V3 × V3 => d.1) FF V := by
  have hkeep := _h
  obtain ⟨H, hd, -, hn, -, hfan, ⟨z, hzd, hFF⟩, hdih⟩ := _h
  obtain ⟨hk, hface⟩ := localFan_face_kit (LOCAL_FAN_FINITE_FF hkeep) hFF hdih
  have hdartOf := LOCAL_FAN_IMP_FF_SUBSET_DARTS hkeep
  refine ⟨fun d hdF => (IN_DARTS_HYP_IMP_FST_SND_IN_V hfan.1 (hdartOf hdF)).1, ?_, ?_⟩
  · intro d1 hd1 d2 hd2 h12
    have hboth : d2 ∈ H.node d1 ∩ H.face d1 :=
      ⟨(p3_nodeMem_iterate hn d1 d2).mpr (p3_same_fst_node hfan (hdartOf hd1) (hdartOf hd2) h12),
        hface d1 hd1 ▸ hd2⟩
    rw [p3_simple hdih hk d1 (H.face_subset_darts hzd (hFF ▸ hd1))] at hboth
    exact hboth.symm
  · intro v hv
    obtain ⟨d, hdN, hdF⟩ :=
      p3_everyNode hdih (hd ▸ (choose_nd_point v E V hfan.1 hv).2) hzd
    obtain ⟨n, rfl⟩ := (p3_nodeMem_iterate hn _ d).mp hdN
    exact ⟨_, hFF ▸ hdF, p3_fst_iterate 0 V E n _⟩

end Kepler.Text
end

/-! ### Section: `WrgcvdrCizmrrh` -/
section
/-!
# Fan Localization (`WRGCVDR`) and Generic/Circular/Lunar Trichotomy (`CIZMRRH`)
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set

theorem WRGCVDR {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (_hlf : localFan_p3 V E FF) (hro : V3 → V3) :
    Set.BijOn (fun d : V3 × V3 => d.1) FF V ∧
      ((∀ x ∈ V, (x, hro x) ∈ FF) →
        (∀ x ∈ FF, x = (x.1, hro x.1)) →
        ∀ x ∈ V, V = orbitF_p3 hro x) := by
  refine ⟨BIJ_BETWEEN_FF_AND_V _hlf, fun h1 h2 x hxV => ?_⟩
  have hlf := _hlf
  obtain ⟨H, -, -, -, hf, -, ⟨z, -, hFF⟩, -⟩ := _hlf
  have hfaceEq : ∀ d ∈ FF, H.face d = FF := fun d hd => by
    rw [hFF]; exact (H.face_eq_of_mem (hFF ▸ hd)).symm
  have hstep : ∀ d ∈ FF, (H.faceMap : V3 × V3 → V3 × V3) d = (d.2, hro d.2) := fun d hd => by
    have hmemF : H.faceMap d ∈ FF := by
      rw [← hfaceEq d hd, p3_faceEqOrbit]; exact ⟨1, by simp⟩
    have hfst : (H.faceMap d).1 = d.2 := by
      classical
      rw [hf]; change (if d ∈ dartsOfHyp_p3 E V then (d.2, _) else d).1 = d.2
      rw [ite_eq_left (LOCAL_FAN_IMP_FF_SUBSET_DARTS hlf hd)]
    rw [h2 _ hmemF, hfst]
  have hiter : ∀ n : ℕ, H.faceMap^[n] (x, hro x) = (hro^[n] x, hro^[n + 1] x) := fun n => by
    induction n with
    | zero => simp
    | succ k ih =>
      have hk : (hro^[k] x, hro^[k + 1] x) ∈ FF := by
        rw [← ih, ← hfaceEq _ (h1 x hxV), p3_faceEqOrbit]; exact ⟨k, rfl⟩
      rw [Function.iterate_succ_apply', ih, hstep _ hk]
      simp only [Function.iterate_succ_apply']
  ext y; constructor
  · intro hyV
    have hmem : (y, hro y) ∈ orbitF_p3 H.faceMap (x, hro x) := by
      rw [← p3_faceEqOrbit, hfaceEq _ (h1 x hxV)]; exact h1 y hyV
    obtain ⟨n, hn⟩ := hmem
    exact ⟨n, by simpa using congrArg Prod.fst ((hiter n).symm.trans hn)⟩
  · rintro ⟨n, rfl⟩
    have hk : (hro^[n] x, hro^[n + 1] x) ∈ FF := by
      rw [← hiter n, ← hfaceEq _ (h1 x hxV), p3_faceEqOrbit]; exact ⟨n, rfl⟩
    exact (BIJ_BETWEEN_FF_AND_V hlf).1 hk

theorem IMP_FAN_V_PRIME_E_PRIME {v : V3} {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (_hfan : FAN v V E)
    (_hH : ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 v V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 v V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 v V E ∧
      ∃ x ∈ H.darts, FF = H.face x) :
    FAN v (vPrime_p3 V FF) (ePrime_p3 E FF) := by
  obtain ⟨hUn, hGraph, hfan1, hfan2, hfan6, hfan7⟩ := _hfan
  obtain ⟨H, hdarts, -, -, hface, x, hxd, hxFF⟩ := _hH
  have hFFdarts : ∀ d ∈ FF, d ∈ dartsOfHyp_p3 E V := fun d hd =>
    hdarts ▸ H.face_subset_darts hxd (hxFF ▸ hd)
  have hstep : ∀ d ∈ FF, ∃ c : V3, (d.2, c) ∈ FF := fun d hd => by
    have hfaceD : H.face d = FF := by rw [hxFF]; exact (H.face_eq_of_mem (hxFF ▸ hd)).symm
    have hmem : H.faceMap d ∈ FF := hfaceD ▸ by simpa using H.pow_faceMap_mem_face d 1
    rw [hface, ffOfHyp_p3, ite_eq_left (hFFdarts d hd)] at hmem
    exact ⟨_, hmem⟩
  refine ⟨?_, fun e ⟨a, b, h, hE, _⟩ => h ▸ hGraph _ hE,
          ⟨hfan1.1.subset fun _ hz => hz.1, Set.nonempty_iff_ne_empty.mp
            ⟨x.1, (IN_DARTS_HYP_IMP_FST_SND_IN_V hUn (hdarts ▸ hxd)).1, x.2, hxFF ▸ H.mem_face_self
                x⟩⟩,
          fun h0 => hfan2 h0.1,
          fun e ⟨a, b, h, hE, _⟩ => h ▸ hfan6 _ hE,
          fun e1 he1 e2 he2 => hfan7 e1 ?_ e2 ?_⟩
  · rintro z ⟨e, ⟨a, b, rfl, -, hab⟩, hze⟩
    have hend := IN_DARTS_HYP_IMP_FST_SND_IN_V hUn (hFFdarts _ hab)
    rcases Set.mem_insert_iff.mp hze with rfl | hzb
    · exact ⟨hend.1, b, hab⟩
    · rw [Set.mem_singleton_iff.mp hzb]
      obtain ⟨c, hbc⟩ := hstep (a, b) hab; exact ⟨hend.2, c, hbc⟩
  · rcases he1 with ⟨a, b, rfl, hE, -⟩ | ⟨u, hu, rfl⟩
    · exact Or.inl hE
    · exact Or.inr ⟨u, hu.1, rfl⟩
  · rcases he2 with ⟨a, b, rfl, hE, -⟩ | ⟨u, hu, rfl⟩
    · exact Or.inl hE
    · exact Or.inr ⟨u, hu.1, rfl⟩

theorem E_PRIME_SUBSET_E (E : Set (Set V3)) (FF : Set (V3 × V3)) :
    ePrime_p3 E FF ⊆ E := fun _ ⟨_, _, h, hE, _⟩ => h ▸ hE

theorem CYCLIC_MAP_IMP_CIRCLE_ITSELF {α : Type*} {f : α → α} {W : Set α}
    (h : ∀ x ∈ W, W = orbitF_p3 f x) {y : α} (hy : y ∈ W) : ∃ x ∈ W, y = f x := by
  have h1 : f y ∈ W := (h y hy).symm ▸ IN_ORBIT_MAP_IMP_F_Y (X_IN_ITS_ORBIT f y)
  obtain ⟨n, hn⟩ : y ∈ orbitF_p3 f (f y) := (h (f y) h1).symm ▸ hy
  exact ⟨f^[n] y, (h y hy).symm ▸ ⟨n, rfl⟩, by
    symm; rw [← Function.iterate_succ_apply' f n y, Function.iterate_succ_apply]; exact hn⟩

theorem DIH2K_IMP_PRE_SIMPLE_HYP {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (_hd : dih2k_p3 H k) (_hk : k ≠ 0) :
    ∀ x ∈ H.darts, (H.nodeMap : α → α) x ∉ H.face x := p3_preSimple _hd _hk

theorem DIH2K_IMP_SIMPLE_HYPERMAP {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (_hd : dih2k_p3 H k) (_hk : k ≠ 0) : H.Simple := p3_simple _hd _hk

theorem DIH_IMP_EVERY_NODE_INTER_FACE {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (_hd : dih2k_p3 H k) :
    ∀ x ∈ H.darts, ∀ y ∈ H.darts, ∃ d, d ∈ H.node x ∧ d ∈ H.face y :=
  fun _ hx _ hy => p3_everyNode _hd hx hy

theorem DIH2K_IMP_NODE_MAP_X_DIFF_X {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (_hd : dih2k_p3 H k) (_hk : k ≠ 0) :
    ∀ x ∈ H.darts, (H.nodeMap : α → α) x ≠ x := fun x hx h0 =>
  p3_preSimple _hd _hk x hx (by rw [h0]; exact H.mem_face_self x)

theorem FAN7_SIMPLE {V : Set V3} {E : Set (Set V3)} {x : V3} (h : fan7 x V E)
    (a b : V3) (ha : a ∈ V) (hb : b ∈ V) :
    affGe {x} ({a} : Set V3) ∩ affGe {x} ({b} : Set V3) = affGe {x} (({a} ∩ {b} : Set V3)) := by
  simpa using h {a} (Set.mem_union_right _ ⟨a, ha, rfl⟩) {b} (Set.mem_union_right _ ⟨b, hb, rfl⟩)

theorem FAN_IMP_NOT_EMPTY_DARTS {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) : dartsOfHyp_p3 E V ≠ ∅ := by
  obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hfan.2.2.1.2
  by_cases hE : EE_p3 u E = ∅
  · exact Set.nonempty_iff_ne_empty.mp ⟨(u, u), Set.mem_union_right _ ⟨rfl, hu, hE⟩⟩
  · obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hE
    exact Set.nonempty_iff_ne_empty.mp ⟨(u, w), Set.mem_union_left _ hw⟩

theorem FAN_IMP_DIFF {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    ∀ v ∈ (V ∪ ⋃₀ E), v ≠ x := by
  rintro v (hv | hv) rfl
  · exact hfan.2.2.2.1 hv
  · exact hfan.2.2.2.1 (hfan.1 hv)

/-! ### Unified `Affsign` helpers -/

private theorem affGt_sub_affGe {s t : Set V3} : affGt s t ⊆ affGe s t :=
  fun _ ⟨f, hfin, hv, hpos, hone⟩ => ⟨f, hfin, hv, fun w hw => le_of_lt (hpos w hw), hone⟩

private theorem affGe_empty (x : V3) : affGe {x} (∅ : Set V3) = {x} := by
  ext y; constructor
  · rintro ⟨f, hfin, hsum, -, hone⟩
    have hT : hfin.toFinset = {x} := by ext; simp
    rw [hT, Finset.sum_singleton] at hsum hone; rw [hsum, hone, one_smul]; rfl
  · rintro rfl
    have hfin : ({y} ∪ (∅ : Set V3)).Finite := by simp
    exact ⟨fun _ => 1, hfin, by simp, by simp, by simp⟩

private theorem affsign_single_iff {P : ℝ → Prop} {x v z : V3} (hxv : x ≠ v) :
    Affsign P {x} {v} z ↔ ∃ t : ℝ, P t ∧ z = (1 - t) • x + t • v := by
  constructor
  · rintro ⟨f, hfin, hvz, hP, hone⟩
    rw [sum_insert_single_s hfin hxv] at hone
    rw [sum_insert_single_v hfin hxv] at hvz
    exact ⟨f v, hP v rfl, by rw [hvz, show f x = 1 - f v by linarith]⟩
  · rintro ⟨t, ht, rfl⟩
    have hfin : ({x} ∪ {v} : Set V3).Finite := by simp
    refine ⟨fun w => if w = v then t else 1 - t, hfin, ?_, ?_, ?_⟩
    · rw [sum_insert_single_v hfin hxv]; simp [hxv]
    · rintro _ rfl; simpa
    · rw [sum_insert_single_s hfin hxv]; simp [hxv]

private theorem affGe_single_iff {x v z : V3} (hxv : x ≠ v) :
    z ∈ affGe {x} {v} ↔ ∃ t : ℝ, 0 ≤ t ∧ z = (1 - t) • x + t • v := affsign_single_iff hxv

private theorem affLt_single_iff {x v z : V3} (hxv : x ≠ v) :
    z ∈ affLt {x} {v} ↔ ∃ t : ℝ, t < 0 ∧ z = (1 - t) • x + t • v :=
  affsign_single_iff (P := fun r => r < 0) hxv

private theorem affGe_pair_ray {x u v z : V3} (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (hmem : z ∈ affGe {x} {u, v}) :
    ∃ a b c : ℝ, a + b + c = 1 ∧ 0 ≤ b ∧ 0 ≤ c ∧ z = a • x + b • u + c • v := by
  obtain ⟨f, hfin, hvz, hsign, hone⟩ := hmem
  have hT : hfin.toFinset = {x, u, v} := by ext; simp; tauto
  rw [hT, Finset.sum_insert (by simp [hxu, hxv]), Finset.sum_insert (by simp [huv]),
    Finset.sum_singleton, ← add_assoc] at hone hvz
  exact ⟨f x, f u, f v, hone, hsign u (by simp), hsign v (by simp), hvz⟩

theorem AFF_GE_TO_AFF_GT2_GE1 {x u v : V3} (hu : u ≠ x) (hv : v ≠ x) :
    affGe {x} {u, v} = affGt {x} {u, v} ∪ affGe {x} {u} ∪ affGe {x} {v} := by
  by_cases huv : u = v
  · subst huv; ext z; simp only [Set.pair_eq_singleton, Set.mem_union]
    refine ⟨Or.inr, ?_⟩
    rintro ((h | h) | h)
    · exact affGt_sub_affGe h
    · exact h
    · exact h
  · have hxu := hu.symm; have hxv := hv.symm
    ext z; constructor
    · intro hz
      obtain ⟨a, b, c, habc, hb, hc, hzabc⟩ := affGe_pair_ray hxu hxv huv hz
      rcases lt_or_eq_of_le hb with hb0 | rfl
      · rcases lt_or_eq_of_le hc with hc0 | rfl
        · have ha : 1 - b - c = a := by linarith
          exact Or.inl (Or.inl (Affsign.of_triple b c hb0 hc0 (ha.symm ▸ hzabc) hxu hxv huv))
        · have ha : 1 - b = a := by linarith
          exact Or.inl (Or.inr ((affGe_single_iff hxu).2 ⟨b, hb, by simp [ha, hzabc]⟩))
      · exact Or.inr ((affGe_single_iff hxv).2 ⟨c, hc, by simp [show 1 - c = a by linarith, hzabc]⟩)
    · rintro ((h | h) | h)
      · exact affGt_sub_affGe h
      · obtain ⟨t, ht, rfl⟩ := (affGe_single_iff hxu).1 h
        exact Affsign.of_triple t 0 ht le_rfl (by simp) hxu hxv huv
      · obtain ⟨t, ht, rfl⟩ := (affGe_single_iff hxv).1 h
        exact Affsign.of_triple 0 t le_rfl ht (by simp) hxu hxv huv

theorem AFF_GE_INTER_AFF_LT_IMP_NOT_EQ_COL {u v : V3} (hv : v ≠ 0) (hu : u ≠ 0)
    (hne : affGe {0} {v} ∩ affLt {0} {u} ≠ ∅) :
    u ≠ v ∧ Collinear3 0 u v := by
  obtain ⟨z, hz1, hz2⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨t, ht, hzt⟩ := (affGe_single_iff hv.symm).1 hz1
  obtain ⟨s, hs, hzs⟩ := (affLt_single_iff hu.symm).1 hz2
  rw [smul_zero, zero_add] at hzt hzs
  have huv : u ≠ v := by
    rintro rfl
    have hts : (t - s) • u = 0 := by rw [sub_smul, ← hzt, hzs, sub_self]
    rcases smul_eq_zero.mp hts with h1 | h1 <;> [linarith; exact hu h1]
  have ht0 : t ≠ 0 := by
    rintro rfl; rw [zero_smul] at hzt
    rcases smul_eq_zero.mp (hzs.symm.trans hzt) with h1 | h1 <;> [linarith; exact hu h1]
  refine ⟨huv, (collinear3_iff_smul hu).2 ⟨s / t, ?_⟩⟩
  simp only [sub_zero]
  apply smul_right_injective V3 ht0
  change t • v = t • ((s / t) • u)
  rw [← hzt, smul_smul, mul_div_cancel₀ _ ht0, hzs]

private theorem w3b_lunar_absent {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hlf : localFan_p3 V E FF) (hgen : generic_p3 V E) {p q : V3}
    (hsub : {p, q} ⊆ V) (hpq : p ≠ q) (hcol : Collinear3 0 p q) : False := by
  obtain ⟨H, hdarts, -, hnode, -, hfan, -, hdih⟩ := hlf
  have hpV : p ∈ V := hsub (by simp); have hqV : q ∈ V := hsub (by simp)
  have hp0 : p ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hpV)
  have hq0 : q ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hqV)
  have hk0 : FF.ncard ≠ 0 := fun h0 => FAN_IMP_NOT_EMPTY_DARTS hfan (by
    have hE : H.darts = ∅ := Finset.card_eq_zero.mp (by rw [hdih.1, h0])
    rw [← hdarts, hE]; simp)
  obtain ⟨q', hq'V, hdart⟩ := IN_V_OF_FAN_EXISTS_DART hfan.1 hpV
  have hq'0 : q' ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hq'V)
  have hdart0 := hdart
  have hdartH : (p, q') ∈ H.darts := Finset.mem_coe.mp (by rw [hdarts]; exact hdart)
  rcases hdart with hE | ⟨-, -, hEE⟩
  · have hpq' : p ≠ q' := by
      rintro rfl; obtain ⟨hfin, hcard⟩ := hfan.2.1 _ hE
      have : hfin.toFinset = {p} := by ext; simp
      rw [this, Finset.card_singleton] at hcard; omega
    obtain ⟨t, ht⟩ := (collinear3_iff_smul hp0).1 hcol
    simp only [sub_zero] at ht
    rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · have hge : -q ∈ affGe ({0} : Set V3) {p, q'} :=
        Affsign.of_triple (-t) 0 (by linarith) le_rfl (by simp [neg_smul, ← ht]) hp0.symm hq'0.symm
          hpq'
      have hlt : -q ∈ affLt ({0} : Set V3) {q} :=
        (affLt_single_iff hq0.symm).2 ⟨-1, by norm_num, by simp⟩
      have hmem : -q ∈ affGe ({0} : Set V3) {p, q'} ∩ affLt ({0} : Set V3) {q} := ⟨hge, hlt⟩
      rwa [hgen p q' q hE hqV] at hmem
    · exact hq0 (by simpa using ht)
    · have h12 := FAN7_SIMPLE hfan.2.2.2.2.2 p q hpV hqV
      rw [Set.singleton_inter_of_notMem (by simp [hpq]), affGe_empty] at h12
      have hqp : q ∈ affGe {0} {p} := (affGe_single_iff hp0.symm).2 ⟨t, ht0.le, by simp [ht]⟩
      have hqq : q ∈ affGe {0} {q} := (affGe_single_iff hq0.symm).2 ⟨1, by norm_num, by simp⟩
      exact hq0 (Set.mem_singleton_iff.mp (h12 ▸ ⟨hqp, hqq⟩))
  · refine DIH2K_IMP_NODE_MAP_X_DIFF_X hdih hk0 _ hdartH ?_
    rw [hnode]; simp [nnOfHyp_p3, hdart0, hEE, W_SUBSET_SINGLETON_IMP_IDE (Set.empty_subset {q'})]

theorem CIZMRRH {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (_hlf : localFan_p3 V E FF) :
    generic_p3 V E ∧ ¬(circular_p3 V E ∨ ∃ v w, lunar_p3 (v, w) V E) ∨
      circular_p3 V E ∧ ¬(generic_p3 V E ∨ ∃ v w, lunar_p3 (v, w) V E) ∨
      (∃ v w, lunar_p3 (v, w) V E) ∧ ¬(generic_p3 V E ∨ circular_p3 V E) := by
  by_cases hgen : generic_p3 V E
  · refine Or.inl ⟨hgen, ?_⟩
    rintro (⟨a, b, c, he, hu, hgt⟩ | ⟨d, e, -, hsub, hne, hcol⟩)
    · obtain ⟨z, hz1, hz2⟩ := Set.nonempty_iff_ne_empty.mpr hgt
      have hmem : z ∈ affGe ({0} : Set V3) {a, b} ∩ affLt ({0} : Set V3) {c} := ⟨affGt_sub_affGe
        hz1, hz2⟩
      rwa [hgen a b c he hu] at hmem
    · exact w3b_lunar_absent _hlf hgen hsub hne hcol
  · by_cases hcirc : circular_p3 V E
    · refine Or.inr (Or.inl ⟨hcirc, ?_⟩)
      rintro (hg | ⟨_, _, hnc, _⟩)
      · exact hgen hg
      · exact hnc hcirc
    · refine Or.inr (Or.inr ⟨?_, ?_⟩)
      swap
      · rintro (hg | hc)
        · exact hgen hg
        · exact hcirc hc
      have hgen' := hgen; unfold generic_p3 at hgen'; push Not at hgen'
      obtain ⟨v, w, u, he, hu, z, hz1, hz2⟩ := hgen'
      obtain ⟨-, -, -, -, -, hfan, -, -⟩ := _hlf
      have hvV : v ∈ V := hfan.1 ⟨{v, w}, he, by simp⟩
      have hwV : w ∈ V := hfan.1 ⟨{v, w}, he, by simp⟩
      have hv0 : v ≠ 0 := FAN_IMP_DIFF hfan v (Or.inl hvV)
      have hw0 : w ≠ 0 := FAN_IMP_DIFF hfan w (Or.inl hwV)
      have hu0 : u ≠ 0 := FAN_IMP_DIFF hfan u (Or.inl hu)
      have mkLunar : ∀ a : V3, a ∈ V → a ≠ 0 → z ∈ affGe {0} {a} → ∃ p q, lunar_p3 (p, q) V E :=
        fun a haV ha0 hza => by
          obtain ⟨hne2, hcol⟩ := AFF_GE_INTER_AFF_LT_IMP_NOT_EQ_COL ha0 hu0
            (Set.nonempty_iff_ne_empty.mp ⟨z, hza, hz2⟩)
          have hsub : ({a, u} : Set V3) ⊆ V := by
            rintro y (rfl | rfl)
            · exact haV
            · exact hu
          refine ⟨a, u, hcirc, hsub, hne2.symm, ?_⟩
          change Collinear ℝ ({0, a, u} : Set V3)
          rwa [show ({0, a, u} : Set V3) = {0, u, a} by ext; simp; tauto]
      rw [AFF_GE_TO_AFF_GT2_GE1 hv0 hw0] at hz1
      rcases hz1 with (hzgt | hzv) | hzw
      · exact absurd ⟨v, w, u, he, hu, Set.nonempty_iff_ne_empty.mp ⟨z, hzgt, hz2⟩⟩ hcirc
      · exact mkLunar v hvV hv0 hzv
      · exact mkLunar w hwV hw0 hzw

end Kepler.Text
end
