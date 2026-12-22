/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: Localization, OrbitKit
module

public import LeanPool.Kepler.Text.Fan.Fan
public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Fan.TopologyFan
public import LeanPool.Kepler.Text.Local.LocalFan.WrgcvdrCizmrrh
public import LeanPool.Kepler.Text.Packing.CellCluster.PeriodicModel
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import LeanPool.Kepler.Text.Packing.Tskajxy.Cell3Gamma
public import LeanPool.Kepler.Text.Packing.Voronoi.OmegaList

/-!
# Local Fan Localization (`localization.hl`, `LDURDPN.hl`, `LFJCIXP.hl`)

Port of Flyspeck `local/localization.hl`, `local/LDURDPN.hl`, and `local/LFJCIXP.hl`.
-/

@[expose] public section

/-! ### Section: `Localization` -/
section
namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

/-! ## Definitions (`localization.hl`, `LDURDPN.hl`) -/

noncomputable instance (priority := 0) dartDecEq2 : DecidableEq (V3 × V3) :=
  fun a b => instDecidableEqProd a b

/-- Forward orbit of a point under a self-map. -/
def orbitF_p2 {α : Type*} (f : α → α) (x : α) : Set α := {y | ∃ n : ℕ, f^[n] x = y}

open Classical in
/-- Next point in the cyclic azimuth order about the supplied axis. -/
noncomputable def azimCycle_p2 (W : Set V3) (v w p : V3) : V3 :=
  if W ⊆ {p} then p
  else
    Classical.epsilon fun u : V3 => u ≠ p ∧ u ∈ W ∧ ∀ q ∈ W, q ≠ p →
      azim v w p u < azim v w p q ∨
        azim v w p u = azim v w p q ∧
          ‖projection (u - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖

/-- The given iterate is the identity and no smaller positive iterate is the identity. -/
def hasOrders_p2 {α : Type*} (f : α → α) (k : ℕ) : Prop :=
  (∀ i, 0 < i → i < k → ¬(f^[i] = id)) ∧ f^[k] = id

/-- A forward step count chosen to reach the second point with no smaller positive step count. -/
noncomputable def order_p2 {α : Type*} (f : α → α) (x y : α) : ℕ :=
  Classical.epsilon fun n => f^[n] x = y ∧ ∀ i, 0 < i → i < n → ¬(f^[i] x = y)

/-- Every point of the set has the same forward orbit as the set. -/
def cyclicOn_p2 {α : Type*} (f : α → α) (S : Set α) : Prop :=
  ∀ x ∈ S, S = {z | ∃ n : ℕ, z = f^[n] x}

/-- Combinatorial conditions for a two-sided cyclic hypermap. -/
def dih2k_p2 {α : Type*} [DecidableEq α] (H : Hypermap α) (k : ℕ) : Prop :=
  H.darts.card = 2 * k ∧
    (∀ x ∈ H.darts, (↑H.darts : Set α) = H.face x ∪ (H.nodeMap : α → α) '' H.face x) ∧
    hasOrders_p2 (H.faceMap : α → α) k ∧
    hasOrders_p2 (H.edgeMap : α → α) 2 ∧
    hasOrders_p2 (H.nodeMap : α → α) 2

/-- Vertices joined by an edge to the specified vertex. -/
def EE_p2 {α : Type*} (v : α) (S : Set (Set α)) : Set α := {w | {v, w} ∈ S}

/-- Order each edge in both directions to form oriented pairs. -/
def ordPairs_p2 {α : Type*} (E : Set (Set α)) : Set (α × α) := {p | {p.1, p.2} ∈ E}

/-- Self-darts associated with isolated vertices. -/
def selfPairs_p2 {α : Type*} (E : Set (Set α)) (V : Set α) : Set (α × α) :=
  {p | p.1 = p.2 ∧ p.1 ∈ V ∧ EE_p2 p.1 E = ∅}

/-- Oriented edges and isolated self-darts of the graph. -/
def dartsOfHyp_p2 {α : Type*} (E : Set (Set α)) (V : Set α) : Set (α × α) :=
  ordPairs_p2 E ∪ selfPairs_p2 E V

open Classical in
/-- Edge permutation for the fan hypermap including isolated darts. -/
noncomputable def eeOfHyp_p2 (_x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 :=
  if d ∈ dartsOfHyp_p2 E V then (d.2, d.1) else d

open Classical in
/-- Node permutation for the fan hypermap including isolated darts. -/
noncomputable def nnOfHyp_p2 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 :=
  if d ∈ dartsOfHyp_p2 E V then (d.1, azimCycle_p2 (EE_p2 d.1 E) x d.1 d.2) else d

/-- Predecessor in the azimuth order about the supplied axis. -/
noncomputable def ivsAzimCycle_p2 (W : Set V3) (v0 v w : V3) : V3 :=
  if W = ∅ then w else Classical.epsilon fun x => x ∈ W ∧ azimCycle_p2 W v0 v x = w

open Classical in
/-- Face permutation for the fan hypermap including isolated darts. -/
noncomputable def ffOfHyp_p2 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 :=
  if d ∈ dartsOfHyp_p2 E V then (d.2, ivsAzimCycle_p2 (EE_p2 d.2 E) x d.2 d.1) else d

/-- Dart set and three maps for the hypermap associated with the fan. -/
noncomputable def HYP_p2 (x : V3) (V : Set V3) (E : Set (Set V3)) :
    Set (V3 × V3) × ((V3 × V3 → V3 × V3) × ((V3 × V3 → V3 × V3) × (V3 × V3 → V3 × V3))) :=
  (dartsOfHyp_p2 E V, (eeOfHyp_p2 x V E, (nnOfHyp_p2 x V E, ffOfHyp_p2 x V E)))

/-- Predicate identifying the hypermap induced by the fan. -/
def IsHyp_p2 (x : V3) (V : Set V3) (E : Set (Set V3)) (HS : Hypermap (V3 × V3)) : Prop :=
  (↑HS.darts : Set (V3 × V3)) = dartsOfHyp_p2 E V ∧
    (HS.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p2 x V E ∧
    (HS.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p2 x V E ∧
    (HS.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p2 x V E

/-- Conditions on the fan and the distinguished face orbit. -/
def localFan_p2 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) : Prop :=
  ∃ HS : Hypermap (V3 × V3),
    (↑HS.darts : Set (V3 × V3)) = dartsOfHyp_p2 E V ∧
    (HS.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p2 0 V E ∧
    (HS.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p2 0 V E ∧
    (HS.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p2 0 V E ∧
    FAN 0 V E ∧
    (∃ x ∈ HS.darts, FF = HS.face x) ∧
    dih2k_p2 HS FF.ncard

/-- Successor of a vertex on the distinguished face. -/
noncomputable def rhoNode1_p2 (FF : Set (V3 × V3)) (v : V3) : V3 :=
  Classical.epsilon fun w => (v, w) ∈ FF

/-- Predecessor of a vertex on the distinguished face. -/
noncomputable def ivsRhoNode1_p2 (FF : Set (V3 × V3)) (v : V3) : V3 :=
  Classical.epsilon fun a => (a, v) ∈ FF

/-- Azimuth interior angle at the vertex along the face boundary. -/
noncomputable def interiorAngle1_p2 (x : V3) (FF : Set (V3 × V3)) (v : V3) : ℝ :=
  azim x v (rhoNode1_p2 FF v) (ivsRhoNode1_p2 FF v)

/-- Azimuth angle associated with the oriented fan edge. -/
noncomputable def azimInFan_p2 (d : V3 × V3) (E : Set (Set V3)) : ℝ :=
  if 1 < (EE_p2 d.1 E).ncard then azim 0 d.1 d.2 (azimCycle_p2 (EE_p2 d.1 E) 0 d.1 d.2)
  else 2 * Real.pi

/-- Open sector of space associated with a fan dart. -/
noncomputable def wedgeInFanGt_p2 (d : V3 × V3) (E : Set (Set V3)) : Set V3 :=
  if 1 < (EE_p2 d.1 E).ncard then
    wedge 0 d.1 d.2 (azimCycle_p2 (EE_p2 d.1 E) 0 d.1 d.2)
  else if EE_p2 d.1 E = {d.2} then
    {x | x ∉ affGe ({0, d.1} : Set V3) {d.2}}
  else
    {x | x ∉ affineSpan ℝ ({0, d.1} : Set V3)}

/-- Closed sector defined by its axis and two boundary rays. -/
def wedgeGe_p2 (v0 v1 w1 w2 : V3) : Set V3 :=
  {z | 0 ≤ azim v0 v1 w1 z ∧ azim v0 v1 w1 z ≤ azim v0 v1 w1 w2}

/-- Closed sector of space associated with a fan dart. -/
noncomputable def wedgeInFanGe_p2 (d : V3 × V3) (E : Set (Set V3)) : Set V3 :=
  if 1 < (EE_p2 d.1 E).ncard then
    wedgeGe_p2 0 d.1 d.2 (azimCycle_p2 (EE_p2 d.1 E) 0 d.1 d.2)
  else Set.univ

/-- Local fan whose vertices lie in the closed sectors along its face. -/
def convexLocalFan_p2 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) : Prop :=
  localFan_p2 V E FF ∧
    ∀ x ∈ FF, azimInFan_p2 x E ≤ Real.pi ∧ V ⊆ wedgeInFanGe_p2 x E

/-- Vertices on the distinguished face. -/
def vPrime_p2 (V : Set V3) (FF : Set (V3 × V3)) : Set V3 :=
  {v | v ∈ V ∧ ∃ w, (v, w) ∈ FF}

/-- Edges on the distinguished face. -/
def ePrime_p2 (E : Set (Set V3)) (FF : Set (V3 × V3)) : Set (Set V3) :=
  {e | ∃ v w, e = {v, w} ∧ {v, w} ∈ E ∧ (v, w) ∈ FF}

/-- Edge cones are disjoint from the strictly negative rays of fan vertices. -/
def generic_p2 (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∀ v w u : V3, {v, w} ∈ E → u ∈ V → affGe ({0} : Set V3) {v, w} ∩ affLt ({0} : Set V3) {u} = ∅

/-- Some positive edge cone meets a strictly negative vertex ray. -/
def circular_p2 (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∃ v w u : V3, {v, w} ∈ E ∧ u ∈ V ∧ ¬(affGt ({0} : Set V3) {v, w} ∩ affLt ({0} : Set V3) {u} = ∅)

/-- The fan is noncircular and has the specified pair of collinear vertices. -/
def lunar_p2 (v w : V3) (V : Set V3) (E : Set (Set V3)) : Prop :=
  ¬circular_p2 V E ∧ {v, w} ⊆ V ∧ v ≠ w ∧ Collinear ℝ ({0, v, w} : Set V3)

/-- Solid angle of the local face from its azimuth angles. -/
noncomputable def solLocal_p2 (E : Set (Set V3)) (f : Set (V3 × V3)) : ℝ :=
  2 * Real.pi + setSum f (fun e => azimInFan_p2 e E - Real.pi)

/-- Affine radial weight used in the local face score. -/
noncomputable def rhoFun_p2 (y : ℝ) : ℝ :=
  1 + (1 / (2 * h0 - 2)) * (1 / Real.pi) * sol0 * (y - 2)

/-- Weighted azimuth sum for the local face with its normalization subtracted. -/
noncomputable def tauFun_p2 (_V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) : ℝ :=
  setSum f (fun e => rhoFun_p2 ‖e.1‖ * azimInFan_p2 e E) -
    (Real.pi + sol0) * ((f.ncard - 2 : ℕ) : ℝ)

/-- Coordinatewise continuous family of vertex motions fixing the initial positions. -/
def deformation_p2 (ff : V3 → ℝ → V3) (V : Set V3) (a b : ℝ) : Prop :=
  (0 : ℝ) ∈ Set.Ioo a b ∧
    (∀ v : V3, v ∈ V → ∀ r : ℝ, r ∈ Set.Ioo a b → ContinuousAt (ff v) r) ∧
    ∀ v ∈ V, ff v 0 = v

/-- Vertices and edges belonging to the distinguished local face. -/
def localization_p2 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) :
    Set V3 × Set (Set V3) :=
  (vPrime_p2 V FF, ePrime_p2 E FF)

/-- Upper edge-length threshold used for the stabilized ear constraint. -/
noncomputable def cstab_p2 : ℝ := 3.01

open Classical in
/-- Lower edge bounds for a triangle with the selected long-edge pairs. -/
noncomputable def aEar0_p2 (J : Set (Set ℕ)) (i j : ℕ) : ℝ :=
  if i % 3 = j % 3 then 0 else if ({i % 3, j % 3} : Set ℕ) ∈ J then Real.sqrt 8 else 2

open Classical in
/-- Upper edge bounds for a triangle with the selected long-edge pairs. -/
noncomputable def bEar0_p2 (J : Set (Set ℕ)) (i j : ℕ) : ℝ :=
  if i % 3 = j % 3 then 0 else if ({i % 3, j % 3} : Set ℕ) ∈ J then cstab_p2 else 2 * h0

/-- Fan of cross products of successive vertices along the distinguished face. -/
noncomputable def polarFan_p2 (V : Set V3) (FF : Set (V3 × V3)) :
    Set V3 × Set (Set V3) × Set (V3 × V3) :=
  let r := rhoNode1_p2 FF
  let prime : V3 → V3 := fun v =>
    WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ) ((r v : V3) : Fin 3 → ℝ))
  (prime '' V, (fun v => {prime v, prime (r v)}) '' V,
    (fun v => (prime v, prime (r v))) '' V)

/-- Vertices along the directed face arc between the specified vertices. -/
def slicev_p2 (_E : Set (Set V3)) (FF : Set (V3 × V3)) (v w : V3) : Set V3 :=
  {u | ∃ n : ℕ, n ≤ order_p2 (rhoNode1_p2 FF) v w ∧ u = (rhoNode1_p2 FF)^[n] v}

/-- Edges along the face arc together with the closing edge. -/
def slicee_p2 (E : Set (Set V3)) (FF : Set (V3 × V3)) (v w : V3) : Set (Set V3) :=
  {e | ∃ u, u ∈ slicev_p2 E FF v w ∧ u ≠ w ∧ e = {u, rhoNode1_p2 FF u}} ∪ {{w, v}}

/-- Directed face arc together with the closing dart. -/
def slicef_p2 (E : Set (Set V3)) (FF : Set (V3 × V3)) (v w : V3) : Set (V3 × V3) :=
  {f | ∃ u, u ∈ slicev_p2 E FF v w ∧ u ≠ w ∧ f = (u, rhoNode1_p2 FF u)} ∪ {(w, v)}

/-- Affine interpolation through two points in the plane. -/
noncomputable def interp_p2 (x1 y1 x2 y2 x : ℝ) : ℝ :=
  y1 + (x - x1) * (y2 - y1) / (x2 - x1)

/-- Affine cutoff interpolating from one at 2 to zero at 2.52. -/
noncomputable def ly_p2 (y : ℝ) : ℝ := interp_p2 2 1 2.52 0 y

/-- Radial weight expressed in terms of the affine cutoff. -/
noncomputable def rho_p2 (y : ℝ) : ℝ := 1 + const1 - const1 * ly_p2 y

/-- Half the norm of the initial vertex of a dart. -/
noncomputable def hDart_p2 (x : V3 × V3) : ℝ := ‖x.1‖ / 2

/-- Weighted face score using the linear cutoff at half the vertex norm. -/
noncomputable def tauVEF_p2 (V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) : ℝ :=
  setSum f (fun x => azimDart V E x * (1 + (sol0 / Real.pi) * (1 - lmfun (hDart_p2 x)))) +
    (Real.pi + sol0) * (2 - (f.ncard : ℝ))

/-- Vectors represented by strictly positive affine-sign combinations of the set. -/
def conv0_p2 (S : Set V3) : Set V3 := {v | Affsign (fun x : ℝ => 0 < x) ∅ S v}

/-- An affine plane spanned by a noncollinear triple. -/
def plane_p2 (A : Set V3) : Prop :=
  ∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧ A = affineSpan ℝ ({u, v, w} : Set V3)

/-! ## Basic fan, dart, and affine lemmas -/

private theorem p2_EE_eq_setOfEdge {E : Set (Set V3)} {V : Set V3}
    (h : ⋃₀ E ⊆ V) (v : V3) : EE_p2 v E = setOfEdge v V E :=
  Set.ext fun w => ⟨fun hw => ⟨hw, h ⟨{v, w}, hw, by simp⟩⟩, fun hw => hw.1⟩

private theorem p2_finite_EE {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (v : V3) : (EE_p2 v E).Finite :=
  hfan.2.2.1.1.subset fun _ hw => hfan.1 ⟨_, hw, by simp⟩

theorem FAN_EDGE_SUBSET_V (hfan : FAN 0 V E) {e : Set V3} (he : e ∈ E) : e ⊆ V :=
  (Set.subset_sUnion_of_mem he).trans hfan.1

theorem FAN_EDGE_EL_V (hfan : FAN 0 V E) {u v : V3} (he : {u, v} ∈ E) : v ∈ V :=
  FAN_EDGE_SUBSET_V hfan he (by simp)

theorem EE_elim (hfan : FAN 0 V E) (v : V3) : EE_p2 v E = setOfEdge v V E :=
  p2_EE_eq_setOfEdge hfan.1 v

theorem dart_of_fan_eq (V : Set V3) (E : Set (Set V3)) :
    dartOfFan V E =
      dart1OfFan V E ∪ {d | d.1 = d.2 ∧ d.1 ∈ V ∧ setOfEdge d.1 V E = ∅} :=
  Set.union_comm _ _

theorem darts_of_hyp_elim (hfan : FAN 0 V E) : dartsOfHyp_p2 E V = dartOfFan V E := by
  ext d
  simp only [dartsOfHyp_p2, ordPairs_p2, selfPairs_p2, dartOfFan, dart1OfFan,
    Set.mem_union, Set.mem_ofPred, EE_elim hfan]
  tauto

theorem ee_of_hyp_elim (hfan : FAN 0 V E) :
    eeOfHyp_p2 0 V E = eFanPairExt V E := by
  classical
  funext ⟨a, b⟩
  unfold eeOfHyp_p2 eFanPairExt eFanPair
  rw [darts_of_hyp_elim hfan]
  by_cases hd : (a, b) ∈ dart1OfFan V E
  · have hd' : (a, b) ∈ dartOfFan V E := Or.inr hd
    rw [ite_eq_left hd', ite_eq_left hd]
  · rw [ite_eq_right hd]
    by_cases hd' : (a, b) ∈ dartOfFan V E
    · rw [ite_eq_left hd']
      rcases hd' with ⟨hab, _, _⟩ | he
      · exact Prod.ext hab.symm hab
      · exact (hd he).elim
    · rw [ite_eq_right hd']


theorem V_PRIME_SUBSET_V (V : Set V3) (f : Set (V3 × V3)) : vPrime_p2 V f ⊆ V :=
  fun _ hv => hv.1

theorem WEDGE_VV (a b c d : V3) : b ∉ wedge a b c d := fun hb =>
  hb.1 (by simpa [Collinear3] using collinear_pair ℝ a b)

theorem SUBSET_P_HULL_p2 (S : Set V3) : S ⊆ convexHull ℝ S := subset_convexHull ℝ S

theorem IN_HULL_INSERT_p2 (x : V3) (S : Set V3) : x ∈ convexHull ℝ (insert x S) :=
  subset_convexHull ℝ _ (Set.mem_insert _ _)

theorem VECTOR_SCALE_CHANGE {a : ℝ} {x y : V3} (ha : a ≠ 0) : a • x = y ↔ x = (1 / a) • y := by
  constructor <;> rintro rfl <;> simp [smul_smul, ha]

theorem ly_EQ_lmfun (x : V3 × V3) (hx : ‖x.1‖ ≤ 2 * h0) :
    lmfun (hDart_p2 x) = ly_p2 ‖x.1‖ := by
  have h2 : ‖x.1‖ / 2 ≤ h0 := by linarith
  rw [hDart_p2, lmfun, ite_eq_left_iff.mpr fun h => absurd h2 h, ly_p2, interp_p2,
    show h0 = 1.26 from rfl]
  field_simp; ring

theorem aff_ge_INTER_aff_lt {y : V3} (hy : y ≠ 0) :
    affGe ({0} : Set V3) {y} ∩ affLt ({0} : Set V3) {y} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun z ⟨⟨f, ffin, hfz, hfpos, _⟩, ⟨g, gfin, hgz, hgneg,
    _⟩⟩ => ?_
  have sumEq : ∀ (hfin : (({0} : Set V3) ∪ {y}).Finite) (c : V3 → ℝ),
      ∑ w ∈ hfin.toFinset, c w • w = c y • y := fun hfin c =>
    Finset.sum_eq_single_of_mem y (hfin.mem_toFinset.mpr (by simp)) fun b hb hne => by
      rcases hfin.mem_toFinset.mp hb with rfl | rfl
      · simp
      · exact absurd rfl hne
  have hsub : (f y - g y) • y = 0 := by
    rw [sub_smul, ← sumEq ffin f, ← sumEq gfin g, ← hfz, ← hgz, sub_self]
  rcases smul_eq_zero.mp hsub with h | h
  · linarith [hfpos y rfl, hgneg y rfl]
  · exact hy h

/-! ## `azimCycle_p2` properties and `IDENTIFY_AZIM_CYCLE_p2` -/

theorem AZIM_CYCLE_PROPERTIES_p2 {W : Set V3} {p : V3} (hsub : ¬(W ⊆ {p}))
    (hfin : W.Finite) (v w : V3) :
    azimCycle_p2 W v w p ≠ p ∧ azimCycle_p2 W v w p ∈ W ∧
      ∀ q ∈ W, q ≠ p →
        azim v w p (azimCycle_p2 W v w p) < azim v w p q ∨
          azim v w p (azimCycle_p2 W v w p) = azim v w p q ∧
            ‖projection (azimCycle_p2 W v w p - v) (w - v)‖ ≤
              ‖projection (q - v) (w - v)‖ := by
  classical
  have hne : {u : V3 | u ∈ W ∧ u ≠ p}.Nonempty := by
    by_contra hc; exact hsub fun x hx => by by_contra hxp; exact hc ⟨x, hx, hxp⟩
  obtain ⟨q, hqin, hqmin⟩ := Set.exists_min_image {u : V3 | u ∈ W ∧ u ≠ p}
    (fun x => toLex (azim v w p x, ‖projection (x - v) (w - v)‖))
    (hfin.subset fun _ h => h.1) hne
  rw [azimCycle_p2, ite_eq_right_iff.mpr fun h => absurd h hsub]
  have hex : ∃ u : V3, u ≠ p ∧ u ∈ W ∧ ∀ r ∈ W, r ≠ p →
      azim v w p u < azim v w p r ∨
        azim v w p u = azim v w p r ∧
          ‖projection (u - v) (w - v)‖ ≤ ‖projection (r - v) (w - v)‖ :=
    ⟨q, hqin.2, hqin.1, fun r hr hpr => Prod.Lex.toLex_le_toLex.mp (hqmin r ⟨hr, hpr⟩)⟩
  exact Classical.epsilon_spec hex

private theorem p2_collinear_triple_mem {x y z : V3}
    (hcol : Collinear ℝ ({x, y, z} : Set V3)) :
    z ∈ affineSpan ℝ ({x, y} : Set V3) ∨ x = y := by
  obtain ⟨p₀, r, hr⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
  obtain ⟨a, ha⟩ := hr x (by simp)
  obtain ⟨b, hb⟩ := hr y (by simp)
  obtain ⟨c, hc⟩ := hr z (by simp)
  simp only [vadd_eq_add] at ha hb hc
  rcases eq_or_ne x y with rfl | hxy
  · exact Or.inr rfl
  · have hba : b - a ≠ 0 := fun h0 => hxy (by rw [ha, hb, sub_eq_zero.mp h0])
    refine Or.inl (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(c - a) / (b - a), ?_⟩)
    have hsub : y - x = (b - a) • r := by rw [hb, ha]; module
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hsub, smul_smul,
      div_mul_cancel₀ _ hba, ha, hc]
    module

private theorem p2_projection_add {d x y : V3} :
    projection (x + y) d = projection x d + projection y d := by
  simp only [projection, WithLp.ofLp_add, add_dotProduct, add_div, add_smul]; module

private theorem p2_projection_smul (t : ℝ) (x d : V3) :
    projection (t • x) d = t • projection x d := by
  simp only [projection, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]; module

theorem IDENTIFY_AZIM_CYCLE_p2 {W : Set V3} {v w p u : V3}
    (hvw : v ≠ w) (hWfin : W.Finite)
    (hline : ∀ a ∈ W, ∀ b ∈ W, ∀ h : ℝ, a - b = h • (v - w) → a = b)
    (hinter : W ∩ affineSpan ℝ ({v, w} : Set V3) = ∅)
    (hsub : ¬(W ⊆ {p})) (hcoll : ¬ Collinear ℝ ({p, v, w} : Set V3))
    (hu : u ≠ p) (huW : u ∈ W)
    (hmin : ∀ q ∈ W, q ≠ p →
      azim v w p u < azim v w p q ∨
        azim v w p u = azim v w p q ∧
          ‖projection (u - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖) :
    azimCycle_p2 W v w p = u := by
  obtain ⟨huu1, huu2, huu3⟩ := AZIM_CYCLE_PROPERTIES_p2 hsub hWfin v w
  set z := azimCycle_p2 W v w p
  have hkey : azim v w p u = azim v w p z ∧
      ‖projection (u - v) (w - v)‖ = ‖projection (z - v) (w - v)‖ := by
    rcases hmin z huu2 huu1 with h1 | ⟨h1, h1'⟩ <;> rcases huu3 u huW hu with h2 | ⟨h2, h2'⟩
    · linarith
    · exact absurd h2.symm h1.ne
    · exact absurd h1.symm h2.ne
    · exact ⟨h1, le_antisymm h1' h2'⟩
  have hmemAFF : ∀ q ∈ W, q ∉ affineSpan ℝ ({v, w} : Set V3) :=
    fun q hq hq2 => Set.eq_empty_iff_forall_notMem.mp hinter q ⟨hq, hq2⟩
  have hcoll2 : ¬ Collinear ℝ ({v, w, p} : Set V3) := fun hc =>
    hcoll (hc.subset (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto))
  have hnotCol : ∀ q ∈ W, ¬ Collinear ℝ ({v, w, q} : Set V3) := fun q hq hc =>
    (p2_collinear_triple_mem hc).elim (hmemAFF q hq) hvw
  have huv : u ≠ v := fun he => hmemAFF u huW (he ▸ mem_affineSpan ℝ (by simp))
  have huw : u ≠ w := fun he => hmemAFF u huW (he ▸ mem_affineSpan ℝ (by simp))
  have haffgt : z ∈ affGt ({v, w} : Set V3) ({u} : Set V3) :=
    (azim_eq_azim_iff hcoll2 (hnotCol u huW) (hnotCol z huu2)).mp hkey.1
  obtain ⟨c, hc, h, hray⟩ := (affGt_pair_iff hvw huv huw).mp haffgt
  have hse2 : ((w - v : V3) : Fin 3 → ℝ) ⬝ᵥ ((w - v : V3) : Fin 3 → ℝ) ≠ 0 := fun hz =>
    hvw (sub_eq_zero.mp (WithLp.ofLp_injective 2 (dotProduct_self_eq_zero.mp hz))).symm
  have hproj0 : projection (w - v) (w - v) = 0 := by rw [projection, div_self hse2, one_smul,
    sub_self]
  have hprojray : projection (z - v) (w - v) = c • projection (u - v) (w - v) := by
    rw [hray, p2_projection_add, p2_projection_smul, p2_projection_smul, hproj0, smul_zero,
      add_zero]
  have hnormeq : ‖projection (z - v) (w - v)‖ = c * ‖projection (u - v) (w - v)‖ := by
    rw [hprojray, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hprod : ‖projection (u - v) (w - v)‖ * (c - 1) = 0 := by linarith [hkey.2, hnormeq]
  rcases mul_eq_zero.mp hprod with hA0 | hc1
  · exfalso
    apply hmemAFF u huW
    have hp0 : projection (u - v) (w - v) = 0 := norm_eq_zero.mp hA0
    rw [projection] at hp0
    set t : ℝ := ((u - v : V3) : Fin 3 → ℝ) ⬝ᵥ ((w - v : V3) : Fin 3 → ℝ) /
      (((w - v : V3) : Fin 3 → ℝ) ⬝ᵥ ((w - v : V3) : Fin 3 → ℝ))
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← sub_eq_zero.mp hp0]
    abel
  · rw [sub_eq_zero.mp hc1, one_smul] at hray
    refine (hline u huW z huu2 h ?_).symm
    have hsplit : u - z = (u - v) - (z - v) := by abel
    rw [hsplit, hray]; module

/-! ## `WRGCVDR_BIJ` and `WRGCVDR_ORBIT` -/

private theorem p2_in_darts_fst_snd {E : Set (Set V3)} {V : Set V3}
    (hsub : ⋃₀ E ⊆ V) {y : V3 × V3} (hy : y ∈ dartsOfHyp_p2 E V) : y.1 ∈ V ∧ y.2 ∈ V := by
  rcases hy with h | ⟨h1, h2, -⟩
  · exact ⟨hsub ⟨{y.1, y.2}, h, by simp⟩, hsub ⟨{y.1, y.2}, h, by simp⟩⟩
  · exact ⟨h2, h1 ▸ h2⟩

private theorem p2_orbit_first_row {α : Type*} {f : α → α} {k : ℕ}
    (hf : hasOrders_p2 f k) (hk : k ≠ 0) (x : α) :
    orbitF_p2 f x = {y | ∃ n < k, f^[n] x = y} := by
  have key : ∀ n : ℕ, f^[n] x = f^[n % k] x := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n k]
    rw [Function.iterate_add, Function.iterate_mul, hf.2]; simp
  ext y
  exact ⟨fun ⟨n, hn⟩ => ⟨n % k, Nat.mod_lt n (Nat.pos_of_ne_zero hk), (key n).symm.trans hn⟩,
    fun ⟨n, _, hn⟩ => ⟨n, hn⟩⟩

private theorem p2_azimCycle_eq_sigmaFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : u ∈ setOfEdge v V E) :
    azimCycle_p2 (EE_p2 v E) x v u = sigmaFan x V E v u := by
  have hEE : EE_p2 v E = setOfEdge v V E := p2_EE_eq_setOfEdge hfan.1 v
  by_cases hne : setOfEdge v V E = {u}
  · simp [azimCycle_p2, sigmaFan, hEE, hne]
  · have hneE : ¬(EE_p2 v E ⊆ {u}) := fun hc =>
      hne (Set.eq_singleton_iff_unique_mem.mpr ⟨hu, fun w hw => hc (hEE.symm ▸ hw)⟩)
    obtain ⟨hz1, hz2, hz3⟩ := AZIM_CYCLE_PROPERTIES_p2 hneE (p2_finite_EE hfan v) x v
    obtain ⟨hs1, hs2, hs3⟩ := SIGMA_FAN hne hfan hu
    have hminz : azim x v u (azimCycle_p2 (EE_p2 v E) x v u) ≤ azim x v u (sigmaFan x V E v u) :=
      (hz3 _ (hEE ▸ hs1) hs2).elim le_of_lt (fun h => le_of_eq h.1)
    exact unique_azim_point_fan hfan
      ((properties_of_setOfEdge_fan x V E v u hfan).mpr hu)
      ((properties_of_setOfEdge_fan x V E v _ hfan).mpr (hEE ▸ hz2))
      ((properties_of_setOfEdge_fan x V E v _ hfan).mpr hs1)
      (le_antisymm hminz (hs3 _ (hEE ▸ hz2) hz1))

theorem AZIM_CYCLE_EQ_SIGMA_FAN_ALT (hfan : FAN 0 V E) {u v : V3}
    (hu : u ∈ setOfEdge v V E) :
    azimCycle_p2 (setOfEdge v V E) 0 v u = sigmaFan 0 V E v u := by
  rw [← EE_elim hfan v]; exact p2_azimCycle_eq_sigmaFan hfan hu

private theorem p2_iter_nnOfHyp {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {u v : V3} (huv : (u, v) ∈ dartsOfHyp_p2 E V) (n : ℕ) :
    (nnOfHyp_p2 x V E)^[n] (u, v) = (u, (azimCycle_p2 (EE_p2 u E) x u)^[n] v) := by
  classical
  have hstep : ∀ {z : V3}, (u, z) ∈ dartsOfHyp_p2 E V →
      (u, azimCycle_p2 (EE_p2 u E) x u z) ∈ dartsOfHyp_p2 E V := by
    intro z hz
    rcases hz with h1 | ⟨huz, huV, hE⟩
    · by_cases hsub : EE_p2 u E ⊆ {z}
      · rw [azimCycle_p2, ite_eq_left_iff.mpr fun h => absurd hsub h]; exact Or.inl h1
      · exact Or.inl (AZIM_CYCLE_PROPERTIES_p2 hsub (p2_finite_EE hfan u) x u).2.1
    · simp only at huz huV hE
      rw [← huz, azimCycle_p2, ite_eq_left_iff.mpr fun h => absurd (by simp [hE]) h]
      exact Or.inr ⟨rfl, huV, hE⟩
  have hmem : ∀ m : ℕ, (u, (azimCycle_p2 (EE_p2 u E) x u)^[m] v) ∈ dartsOfHyp_p2 E V := by
    intro m; induction m with
    | zero => exact huv
    | succ k ih => rw [Function.iterate_succ_apply']; exact hstep ih
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [nnOfHyp_p2, hmem k]

private theorem p2_same_fst_node {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d1 d2 : V3 × V3} (hd1 : d1 ∈ dartsOfHyp_p2 E V)
    (hd2 : d2 ∈ dartsOfHyp_p2 E V) (h12 : d1.1 = d2.1) :
    d2 ∈ orbitF_p2 (nnOfHyp_p2 x V E) d1 := by
  rcases hd1 with ho1 | ⟨hs11, _, hs1E⟩ <;> rcases hd2 with ho2 | ⟨hs21, _, hs2E⟩
  · have hEE : EE_p2 d1.1 E = setOfEdge d1.1 V E := p2_EE_eq_setOfEdge hfan.1 d1.1
    have hmem : ∀ m : ℕ, (sigmaFan x V E d1.1)^[m] d1.2 ∈ setOfEdge d1.1 V E := by
      intro m; induction m with
      | zero => exact hEE ▸ ho1
      | succ k ih => rw [Function.iterate_succ_apply']; exact sigma_fan_in_setOfEdge hfan ih
    have hiter : ∀ m : ℕ, (azimCycle_p2 (EE_p2 d1.1 E) x d1.1)^[m] d1.2 =
        (sigmaFan x V E d1.1)^[m] d1.2 := by
      intro m; induction m with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact p2_azimCycle_eq_sigmaFan hfan (hmem k)
    have h2in : d2.2 ∈ setOfOrbitsPointsFan x V E d1.1 d1.2 := by
      rw [orbit_eq_setOfEdge hfan ho1, ← hEE, h12]; exact ho2
    obtain ⟨m, hm⟩ := h2in
    exact ⟨m, by rw [p2_iter_nnOfHyp hfan (Or.inl ho1) m, hiter m]; exact Prod.ext h12 hm⟩
  · exact absurd (show d1.2 ∈ EE_p2 d1.1 E from ho1) (by rw [h12, hs2E]; exact Set.notMem_empty _)
  · exact absurd (show d2.2 ∈ EE_p2 d1.1 E from h12.symm ▸ ho2) (by
      rw [hs1E]
      exact Set.notMem_empty _)
  · exact ⟨0, Prod.ext h12 (hs11.symm.trans (h12.trans hs21))⟩

private theorem p2_faceEqOrbit {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    H.face d = orbitF_p2 (H.faceMap : α → α) d := by
  ext y; simp [Hypermap.face, orbitMap, orbitF_p2, Equiv.Perm.coe_pow]

private theorem p2_simple {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (hd : dih2k_p2 H k) (hk : k ≠ 0) : H.Simple := by
  intro z hz
  have hfinS : (H.face z).Finite := H.darts.finite_toSet.subset (H.face_subset_darts hz)
  have hSle : (H.face z).ncard ≤ k := by
    rw [p2_faceEqOrbit, p2_orbit_first_row hd.2.2.1 hk z]
    have hEq : {y : α | ∃ n < k, (H.faceMap : α → α)^[n] z = y} =
        (fun n => (H.faceMap : α → α)^[n] z) '' (Finset.range k : Set ℕ) := by
      ext y; simp
    rw [hEq]
    exact Nat.le_trans Set.ncard_image_le (by rw [Set.ncard_coe_finset, Finset.card_range])
  have hpre : (H.nodeMap : α → α) z ∉ H.face z := fun hmem => by
    have hlt := Set.ncard_union_lt hfinS (hfinS.image (H.nodeMap : α → α)) fun hdj =>
      Set.disjoint_left.mp hdj hmem ⟨z, H.mem_face_self z, rfl⟩
    rw [← hd.2.1 z hz, Set.ncard_coe_finset, hd.1] at hlt
    have himg : ((H.nodeMap : α → α) '' H.face z).ncard ≤ (H.face z).ncard :=
      Set.ncard_image_le (hs := hfinS)
    omega
  have hnode : H.node z = {z, (H.nodeMap : α → α) z} := by
    have hno : H.node z = orbitF_p2 (H.nodeMap : α → α) z := by
      ext y; simp [Hypermap.node, orbitMap, orbitF_p2, Equiv.Perm.coe_pow]
    rw [hno, p2_orbit_first_row hd.2.2.2.2 two_ne_zero z]
    ext y
    constructor
    · rintro ⟨n, hn, rfl⟩
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, by simp⟩
  ext w
  constructor
  · rintro ⟨hn', hf'⟩
    rw [hnode] at hn'
    rcases hn' with rfl | rfl
    · rfl
    · exact absurd hf' hpre
  · rintro rfl; exact ⟨H.mem_node_self w, H.mem_face_self w⟩

private theorem p2_everyNode {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (hd : dih2k_p2 H k) {a b : α} (ha : a ∈ H.darts) (hb : b ∈ H.darts) :
    ∃ d, d ∈ H.node a ∧ d ∈ H.face b := by
  have hinv : ∀ z : α, (H.nodeMap : α → α) ((H.nodeMap : α → α) z) = z := fun z => by
    have h2 : (H.nodeMap : α → α)^[2] z = z := by rw [hd.2.2.2.2.2]; rfl
    simpa [Function.iterate_succ_apply'] using h2
  rcases (hd.2.1 b hb ▸ ha : a ∈ H.face b ∪ (H.nodeMap : α → α) '' H.face b) with h1 | ⟨z, hzF, hza⟩
  · exact ⟨a, H.mem_node_self a, h1⟩
  · exact ⟨z, ⟨1, by simpa [Equiv.Perm.coe_pow, ← hza] using hinv z⟩, hzF⟩

theorem WRGCVDR_BIJ (h : localFan_p2 V E FF) : Set.BijOn Prod.fst FF V := by
  obtain ⟨H, hd, -, hn, -, hfan, ⟨z, hzd, hFF⟩, hdih⟩ := h
  have hdartOf : ∀ d ∈ FF, d ∈ dartsOfHyp_p2 E V := fun d hdF =>
    hd ▸ H.face_subset_darts hzd (hFF ▸ hdF)
  have hfinFF : FF.Finite := H.darts.finite_toSet.subset fun d hdF => hd ▸ hdartOf d hdF
  have hk : FF.ncard ≠ 0 := fun h0 => by
    have hFE : FF = ∅ := (Set.ncard_eq_zero hfinFF).mp h0
    exact Set.notMem_empty z (hFE ▸ hFF ▸ H.mem_face_self z)
  have hnodeIff : ∀ d w, w ∈ H.node d ↔ ∃ n : ℕ, (nnOfHyp_p2 0 V E)^[n] d = w := fun d w => by
    simp [Hypermap.node, orbitMap, Equiv.Perm.coe_pow, hn]
  refine ⟨fun d hdF => (p2_in_darts_fst_snd hfan.1 (hdartOf d hdF)).1, ?_, ?_⟩
  · intro d1 hd1 d2 hd2 h12
    have hnode2 : d2 ∈ H.node d1 := (hnodeIff d1 d2).mpr
      (p2_same_fst_node hfan (hdartOf d1 hd1) (hdartOf d2 hd2) h12)
    have hd1' : d1 ∈ H.face z := hFF ▸ hd1
    have hface1 : H.face d1 = FF :=
      (orbitMap_eq_of_mem H.faceMap_permutes hd1').trans hFF.symm
    have hboth : d2 ∈ H.node d1 ∩ H.face d1 := ⟨hnode2, hface1.symm ▸ hd2⟩
    rw [p2_simple hdih hk d1 (H.face_subset_darts hzd (hFF ▸ hd1))] at hboth
    exact hboth.symm
  · intro v hv
    have hexDart : ∃ w, (v, w) ∈ dartsOfHyp_p2 E V := by
      by_cases hex : ∃ w, {v, w} ∈ E
      · obtain ⟨w, hw⟩ := hex; exact ⟨w, Or.inl hw⟩
      · exact ⟨v, Or.inr ⟨rfl, hv, Set.eq_empty_iff_forall_notMem.mpr fun w hw => hex ⟨w, hw⟩⟩⟩
    obtain ⟨w, hwD⟩ := hexDart
    obtain ⟨d, hdN, hdF⟩ := p2_everyNode hdih (Finset.mem_coe.mp (hd.symm ▸ hwD)) hzd
    obtain ⟨n, rfl⟩ := (hnodeIff (v, w) d).mp hdN
    exact ⟨_, hFF ▸ hdF, by rw [p2_iter_nnOfHyp hfan hwD n]⟩

theorem WRGCVDR_ORBIT (h : localFan_p2 V E FF) :
    ∀ v ∈ V, orbitF_p2 (rhoNode1_p2 FF) v = V := by
  intro v hv
  obtain ⟨hmap, hinj, hsurj⟩ := WRGCVDR_BIJ h
  obtain ⟨H, hd, -, -, hface, hfan, ⟨z, hzd, hFF⟩, -⟩ := h
  have hdartOf : ∀ d ∈ FF, d ∈ dartsOfHyp_p2 E V := fun d hdF =>
    hd ▸ H.face_subset_darts hzd (hFF ▸ hdF)
  have hleft : ∀ x ∈ V, (x, rhoNode1_p2 FF x) ∈ FF := fun x hx => by
    obtain ⟨d, hdF, rfl⟩ := hsurj hx
    exact Classical.epsilon_spec (p := fun w => (d.1, w) ∈ FF) ⟨d.2, hdF⟩
  have hdet : ∀ d ∈ FF, d = (d.1, rhoNode1_p2 FF d.1) := fun d hdF =>
    (hinj (hleft d.1 (hmap hdF)) hdF rfl).symm
  set d0 : V3 × V3 := (v, rhoNode1_p2 FF v)
  have hd0F : d0 ∈ H.face z := hFF ▸ hleft v hv
  have hfaceV : FF = H.face d0 :=
    hFF.trans (orbitMap_eq_of_mem H.faceMap_permutes hd0F).symm
  have hmemIter : ∀ n : ℕ, (H.faceMap : V3 × V3 → V3 × V3)^[n] d0 ∈ FF := fun n => by
    rw [hfaceV, p2_faceEqOrbit]; exact ⟨n, rfl⟩
  have hstep : ∀ a b : V3, (a, b) ∈ FF →
      (H.faceMap : V3 × V3 → V3 × V3) (a, b) = (b, rhoNode1_p2 FF b) := fun a b hab => by
    have hres : (H.faceMap : V3 × V3 → V3 × V3) (a, b) ∈ FF := by
      have h1 : (H.faceMap : V3 × V3 → V3 × V3) (a, b) ∈ H.face (a, b) := by
        rw [p2_faceEqOrbit]; exact ⟨1, by simp⟩
      have hab' : (a, b) ∈ H.face d0 := hfaceV ▸ hab
      have h2 : H.face (a, b) = H.face d0 := orbitMap_eq_of_mem H.faceMap_permutes hab'
      rwa [h2, ← hfaceV] at h1
    have hproj : ((H.faceMap : V3 × V3 → V3 × V3) (a, b)).1 = b := by
      rw [hface]; simp [ffOfHyp_p2, hdartOf (a, b) hab]
    rw [hdet _ hres, hproj]
  have hkey : ∀ n : ℕ, (H.faceMap : V3 × V3 → V3 × V3)^[n] d0 =
      ((rhoNode1_p2 FF)^[n] v, (rhoNode1_p2 FF)^[n + 1] v) := by
    intro n; induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hstep _ _ (ih ▸ hmemIter k),
        ← Function.iterate_succ_apply' (rhoNode1_p2 FF) (k + 1) v]
  ext w
  constructor
  · rintro ⟨n, rfl⟩
    exact (p2_in_darts_fst_snd hfan.1 (hdartOf _ (hkey n ▸ hmemIter n))).1
  · intro hw
    obtain ⟨d, hdF, hfd⟩ := hsurj hw
    have hd' : d ∈ H.face d0 := hfaceV ▸ hdF
    rw [p2_faceEqOrbit] at hd'
    obtain ⟨m, hm⟩ := hd'
    rw [hkey m] at hm
    exact ⟨m, by rw [← hfd, ← hm]⟩

/-! ## `LDURDPN.hl` and `LFJCIXP.hl` -/

private theorem p2_not_collinear_ne {u v : V3} (hcol : ¬ Collinear ℝ ({0, u, v} : Set V3)) :
    u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v :=
  ⟨fun h => hcol (by rw [h]; simpa [Collinear3, Set.pair_comm] using collinear_pair ℝ (0:V3) v),
   fun h => hcol (by rw [h]; simpa [Collinear3, Set.pair_comm] using collinear_pair ℝ (0:V3) u),
   fun h => hcol (by rw [h]; simpa [Collinear3, Set.pair_comm] using collinear_pair ℝ (0:V3) v)⟩

private theorem p2_affLt_iff {u v w : V3} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) :
    w ∈ affLt ({0, u} : Set V3) ({v} : Set V3) ↔
      ∃ t2 t3 : ℝ, t3 < 0 ∧ w = t2 • u + t3 • v := by
  have htf : ∀ (hfin : (({0, u} : Set V3) ∪ {v}).Finite), hfin.toFinset = {0, u, v} := fun hfin =>
    by
    ext q; simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]; tauto
  constructor
  · rintro ⟨f, hfin, hsum, hneg, -⟩
    rw [htf hfin, Finset.sum_insert (by simp [hu0.symm, hv0.symm]),
      Finset.sum_insert (by simp [huv]), Finset.sum_singleton, smul_zero, zero_add] at hsum
    exact ⟨f u, f v, hneg v rfl, hsum⟩
  · rintro ⟨t2, t3, ht3, hrep⟩
    have hfin : (({0, u} : Set V3) ∪ {v}).Finite := by simp
    refine ⟨fun q => if q = v then t3 else if q = u then t2 else 1 - t2 - t3, hfin, ?_, ?_, ?_⟩
    · rw [htf hfin, Finset.sum_insert (by simp [hu0.symm, hv0.symm]),
        Finset.sum_insert (by simp [huv]), Finset.sum_singleton]
      simp [hu0.symm, hv0.symm, huv, hrep]
    · rintro q rfl; simpa using ht3
    · rw [htf hfin, Finset.sum_insert (by simp [hu0.symm, hv0.symm]),
        Finset.sum_insert (by simp [huv]), Finset.sum_singleton]
      simp [hu0.symm, hv0.symm, huv]

theorem AFF_CONV0_IN_AFF_LT {u v w : V3} (hcol : ¬ Collinear ℝ ({0, u, v} : Set V3))
    (hint : ((affineSpan ℝ ({0, u} : Set V3) ∩ conv0_p2 {v, w} : Set V3)) ≠ ∅) :
    w ∈ affLt ({0, u} : Set V3) ({v} : Set V3) := by
  obtain ⟨z, hz1, ff, ffin, hfz, hfpos, hfsum⟩ := Set.nonempty_iff_ne_empty.mpr hint
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz1
  have hr' : r • u = z := by simpa [AffineMap.lineMap_apply] using hr
  obtain ⟨hu0, hv0, huv⟩ := p2_not_collinear_ne hcol
  rcases eq_or_ne v w with rfl | hvw
  · exfalso
    have h1 : ffin.toFinset = {v} := by ext x; simp
    rw [h1, Finset.sum_singleton] at hfz hfsum
    have hvin : v ∈ affineSpan ℝ ({0, u} : Set V3) :=
      mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨r, by
        simpa [AffineMap.lineMap_apply, hfsum] using hr'.trans hfz⟩
    have hc := collinear_insert_of_mem_affineSpan_pair (p₁ := v) (p₂ := 0) (p₃ := u) hvin
    exact hcol (hc.subset (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto))
  · have hapos : 0 < ff v := hfpos v (by simp)
    have hbpos : 0 < ff w := hfpos w (by simp)
    have h1 : ffin.toFinset = {v, w} := by ext x; simp
    rw [h1, Finset.sum_insert (by simp [hvw]), Finset.sum_singleton] at hfz
    refine (p2_affLt_iff hu0 hv0 huv).mpr ⟨(ff w)⁻¹ * r, -((ff w)⁻¹ * ff v),
      neg_lt_zero.mpr (mul_pos (inv_pos.mpr hbpos) hapos), ?_⟩
    have hbw : ff w • w = r • u - ff v • v := by rw [hr', hfz, add_sub_cancel_left]
    have h2 := congrArg ((ff w)⁻¹ • ·) hbw
    rw [smul_smul, inv_mul_cancel₀ hbpos.ne', one_smul, smul_sub, smul_smul, smul_smul,
      sub_eq_add_neg, ← neg_smul] at h2
    exact h2

private theorem p2_azim_pi_iff_affLt {u v w : V3}
    (huv : ¬ Collinear3 0 u v) (huw : ¬ Collinear3 0 u w) :
    azim 0 u v w = Real.pi ↔ w ∈ affLt ({0, u} : Set V3) ({v} : Set V3) := by
  obtain ⟨hu0, hv0, huvne⟩ := p2_not_collinear_ne huv
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (u - 0) (sub_ne_zero.mpr hu0)
  have hax : (u - 0 : V3) = dist u 0 • e3 := by rw [dist_eq_norm]; exact halign
  rw [p2_affLt_iff hu0 hv0 huvne]
  constructor
  · intro hpi
    obtain ⟨h1, h2, hframes⟩ := (azim_master (0 : V3) u v w).2.2
    obtain ⟨ψ, r1, r2, repv, repw, hr1, hr2⟩ := hframes e1 e2 e3 hon hax hu0
    have hr1' : 0 < r1 := hr1 huv
    have hr2' : 0 < r2 := hr2 huw
    rw [hpi, Real.cos_add_pi, Real.sin_add_pi] at repw
    refine ⟨h2 + (r2 / r1) * h1, -(r2 / r1), neg_lt_zero.mpr (div_pos hr2' hr1'), ?_⟩
    have hkey : w - 0 = (-(r2 / r1)) • (v - 0) + (h2 + (r2 / r1) * h1) • (u - 0) := by
      rw [repv, repw]; simp only [smul_add, smul_smul]
      have hc1 : -(r2 / r1) * (r1 * Real.cos ψ) = -(r2 * Real.cos ψ) := by
        rw [neg_mul, ← mul_assoc, div_mul_cancel₀ _ hr1'.ne']
      have hc2 : -(r2 / r1) * (r1 * Real.sin ψ) = -(r2 * Real.sin ψ) := by
        rw [neg_mul, ← mul_assoc, div_mul_cancel₀ _ hr1'.ne']
      have hc3 : -(r2 / r1) * h1 + (h2 + (r2 / r1) * h1) = h2 := by ring
      rw [hc1, hc2, ← hc3]; module
    simpa [add_comm] using hkey
  · rintro ⟨t2, t3, ht3, hrep⟩
    obtain ⟨ψ, r1, r2, hr1', hr2', hzv, hzw⟩ :=
      azim_frame_spec (v := (0 : V3)) (w := u) (w1 := v) (w2 := w) huv huw hon hax hu0
    have hzu : zOf e1 e2 u = 0 := by simpa using zOf_axis (v := (0 : V3)) (w := u) hax hon
    have hzlin : zOf e1 e2 (w - 0) = ((t3 : ℝ) : ℂ) * zOf e1 e2 (v - 0) := by
      rw [sub_zero, hrep, zOf_add, zOf_smul, zOf_smul, hzu]; simp
    rw [hzv, hzw, show (((ψ + azim 0 u v w : ℝ) : ℂ) * Complex.I) =
      ((ψ : ℂ) * Complex.I) + ((azim 0 u v w : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add] at hzlin
    have hkey : ((r2 : ℝ) : ℂ) * Complex.exp ((azim 0 u v w : ℂ) * Complex.I) =
        ((t3 * r1 : ℝ) : ℂ) :=
      mul_right_cancel₀ (Complex.exp_ne_zero ((ψ : ℂ) * Complex.I))
        (by push_cast; linear_combination hzlin)
    have hsin : Real.sin (azim 0 u v w) = 0 := by
      have hi := congrArg Complex.im hkey
      simp [Complex.exp_mul_I, Complex.cos_ofReal_im, Complex.sin_ofReal_re] at hi
      exact hi.resolve_left hr2'.ne'
    have hcos : Real.cos (azim 0 u v w) < 0 := by
      have hr := congrArg Complex.re hkey
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_mul_I,
        Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero,
        mul_one, sub_zero, Complex.cos_ofReal_re, Complex.sin_ofReal_im] at hr
      by_contra hc
      exact (mul_neg_of_neg_of_pos ht3 hr1').not_ge (hr ▸ mul_nonneg hr2'.le (not_lt.mp hc))
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
    have hpi0 := Real.pi_pos
    have hθ0 := azim_nonneg 0 u v w
    have hθπ := azim_lt_two_pi 0 u v w
    have hn0 : 0 ≤ n := by
      by_contra hc; have : ((n : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      nlinarith
    have hn1 : n ≤ 1 := by
      by_contra hc; have : (2 : ℝ) ≤ ((n : ℤ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      nlinarith
    interval_cases n
    · rw [← hn] at hcos; norm_num at hcos
    · rw [← hn]; simp

theorem LDURDPN {u v w : V3} (huv : ¬ Collinear ℝ ({0, u, v} : Set V3))
    (huw : ¬ Collinear ℝ ({0, u, w} : Set V3)) :
    (azim 0 u v w = Real.pi ↔
      (∃ A : Set V3, plane_p2 A ∧ ({0, u, v, w} : Set V3) ⊆ A) ∧
        ¬((affineSpan ℝ ({0, u} : Set V3) ∩ conv0_p2 {v, w} : Set V3) = ∅)) := by
  obtain ⟨hu0, hv0, huvne⟩ := p2_not_collinear_ne huv
  have hmem := p2_azim_pi_iff_affLt (u := u) (v := v) (w := w) huv huw
  constructor
  · intro hpi
    obtain ⟨t2, t3, ht3, hwrep⟩ := (p2_affLt_iff hu0 hv0 huvne).mp (hmem.mp hpi)
    have hvw : v ≠ w := fun he => Real.pi_pos.ne' (by rw [he, azim_self] at hpi; exact hpi.symm)
    have h0S : ∀ S : Set V3, (0 : V3) ∈ S → (0 : V3) ∈ affineSpan ℝ S := fun _ h => mem_affineSpan ℝ
      h
    have hmemLin : ∀ (S : Set V3), (0 : V3) ∈ S → ∀ x ∈ S, ∀ c : ℝ,
        c • x ∈ (affineSpan ℝ S).direction := fun S h0 x hx c => by
      simpa using Submodule.smul_mem _ c (AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hx)
        (h0S S h0))
    refine ⟨⟨affineSpan ℝ ({0, u, v} : Set V3), ⟨0, u, v, huv, rfl⟩, ?_⟩, ?_⟩
    · intro q hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact mem_affineSpan ℝ (by simp)
      · exact mem_affineSpan ℝ (by simp)
      · exact mem_affineSpan ℝ (by simp)
      · have hd := Submodule.add_mem _ (hmemLin {0, u, v} (by simp) u (by simp) t2)
          (hmemLin {0, u, v} (by simp) v (by simp) t3)
        simpa [hwrep] using AffineSubspace.vadd_mem_of_mem_direction hd (h0S {0, u, v} (by simp))
    · intro hcon
      have h1t3 : (0 : ℝ) < 1 - t3 := by linarith
      set z := (1 / (1 - t3)) • (w - t3 • v)
      have hzmem : z ∈ affineSpan ℝ ({0, u} : Set V3) := by
        have hval : z = (t2 / (1 - t3)) • u +ᵥ (0 : V3) := by
          simp only [z, hwrep, add_sub_cancel_right, smul_smul, vadd_eq_add, add_zero]
          congr 1; ring
        rw [hval]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (hmemLin {0, u} (by simp) u (by simp) _) (h0S {0, u} (by simp))
      have hzconv : z ∈ conv0_p2 ({v, w} : Set V3) := by
        have hfin : ((∅ : Set V3) ∪ {v, w}).Finite := by simp
        have hEq : hfin.toFinset = {v, w} := by ext q; simp
        refine ⟨fun q => if q = v then -t3 / (1 - t3) else 1 / (1 - t3), hfin, ?_, ?_, ?_⟩
        · rw [hEq, Finset.sum_insert (by simp [hvw]), Finset.sum_singleton]
          simp only [↓reduceIte, Ne.symm hvw, z, smul_sub, smul_smul]
          have hc : -t3 / (1 - t3) = -(1 / (1 - t3) * t3) := by ring
          rw [hc, neg_smul]; abel
        · rintro q (rfl | rfl)
          · simp only [↓reduceIte]; exact div_pos (by linarith) h1t3
          · simp only [Ne.symm hvw, ↓reduceIte]; exact div_pos one_pos h1t3
        · rw [hEq, Finset.sum_insert (by simp [hvw]), Finset.sum_singleton]
          simp only [↓reduceIte, Ne.symm hvw]
          rw [← add_div, show -t3 + 1 = 1 - t3 by ring, div_self h1t3.ne']
      exact Set.notMem_empty z (hcon ▸ ⟨hzmem, hzconv⟩)
  · rintro ⟨-, hint⟩
    exact hmem.mpr (AFF_CONV0_IN_AFF_LT huv hint)

end Kepler.Text
end

/-! ### Section: `OrbitKit` -/
section
/-!
# Local Fan Orbit Kit and Plane Orientation (`local_lemmas.hl` Part 1)

Port of the foundational local-fan orbit, collinearity, coplanarity, and
cyclic-set orientation lemmas from Flyspeck `local/local_lemmas.hl`.
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

/-! ## Port support -/

theorem epsilonFixed {α : Type*} [Nonempty α] {p : α → Prop} {a : α} (hpa : p a)
    (huniq : ∀ y, p y → y = a) : Classical.epsilon p = a :=
  huniq _ (Classical.epsilon_spec ⟨a, hpa⟩)

theorem Affsign_convex {s t : Set V3} :
    Convex ℝ {v : V3 | Affsign (fun x : ℝ => 0 ≤ x) s t v} := by
  intro a ⟨f1, h1, hv1, hs1, hsum1⟩ b ⟨f2, h2, hv2, hs2, hsum2⟩ m n hm hn hmn
  have hEq : h1.toFinset = h2.toFinset := by ext w; simp
  refine ⟨fun w => m * f1 w + n * f2 w, h1, ?_, fun w hw => by nlinarith [hs1 w hw, hs2 w hw], ?_⟩
  · rw [hv1, hv2, ← hEq, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by rw [smul_smul, smul_smul, ← add_smul]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1, hEq, hsum2]; simpa

theorem collinear_triple_iff {x v u : V3} :
    Collinear ℝ ({x, v, u} : Set V3) ↔ u ∈ affineSpan ℝ ({x, v} : Set V3) ∨ x = v := by
  constructor
  · intro hcol
    rcases eq_or_ne x v with rfl | hxv
    · exact Or.inr rfl
    · obtain ⟨p₀, r, hr⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
      obtain ⟨a, ha⟩ := hr x (by simp)
      obtain ⟨b, hb⟩ := hr v (by simp)
      obtain ⟨c, hc⟩ := hr u (by simp)
      simp only [vadd_eq_add] at ha hb hc
      have hba : b - a ≠ 0 := fun h0 => hxv (by rw [ha, hb, sub_eq_zero.mp h0])
      refine Or.inl (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(c - a) / (b - a), ?_⟩)
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        show v - x = (b - a) • r by rw [hb, ha]; module, smul_smul, div_mul_cancel₀ _ hba, ha, hc]
      module
  · rintro (hmem | rfl)
    · exact (collinear_insert_of_mem_affineSpan_pair (p₁ := u) (p₂ := x) (p₃ := v) hmem).subset
        (by intro z hz; simp at hz ⊢; tauto)
    · simpa using collinear_pair ℝ x u

/-! ## Local-fan structure kit and FAN darts -/

theorem la5_FAN_of_localFan (h : localFan_p2 V E FF) : FAN 0 V E := by
  obtain ⟨-, -, -, -, -, hfan, -, -⟩ := h; exact hfan

theorem la5_FF_subset_darts (h : localFan_p2 V E FF) : FF ⊆ dartsOfHyp_p2 E V := by
  obtain ⟨HS, hd, -, -, -, -, ⟨x, hx, hFx⟩, -⟩ := h
  exact hFx ▸ hd ▸ HS.face_subset_darts hx

theorem la5_dart_mem_V (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dartsOfHyp_p2 E V) :
    d.1 ∈ V ∧ d.2 ∈ V := by
  rcases hd with ho | hs
  · have hsub : ({d.1, d.2} : Set V3) ⊆ V := (Set.subset_sUnion_of_mem ho).trans hfan.1
    exact ⟨hsub (by simp), hsub (by simp)⟩
  · exact ⟨hs.2.1, hs.1 ▸ hs.2.1⟩

theorem LOCAL_FAN_IMP_IN_V (h : localFan_p2 V E FF) {d1 d2 : V3 × V3}
    (hd1 : d1 ∈ FF) (hd2 : d2 ∈ FF) :
    d1.1 ∈ V ∧ d1.2 ∈ V ∧ d2.1 ∈ V ∧ d2.2 ∈ V :=
  let e1 := la5_dart_mem_V (la5_FAN_of_localFan h) (la5_FF_subset_darts h hd1)
  let e2 := la5_dart_mem_V (la5_FAN_of_localFan h) (la5_FF_subset_darts h hd2)
  ⟨e1.1, e1.2, e2.1, e2.2⟩

theorem LOCAL_FAN_RHO_NODE_PROS (h : localFan_p2 V E FF) :
    (∀ x ∈ V, (x, rhoNode1_p2 FF x) ∈ FF) ∧ ∀ x ∈ FF, x = (x.1, rhoNode1_p2 FF x.1) := by
  obtain ⟨hmap, hinj, hsurj⟩ := WRGCVDR_BIJ h
  have hleft : ∀ x ∈ V, (x, rhoNode1_p2 FF x) ∈ FF := fun x hx => by
    obtain ⟨d, hd, hfd⟩ := hsurj hx
    have hdeq : (x, d.2) = d := Prod.ext hfd.symm rfl
    exact Classical.epsilon_spec (p := fun w => (x, w) ∈ FF) ⟨d.2, hdeq.symm ▸ hd⟩
  exact ⟨hleft, fun d hd => (hinj (hleft d.1 (hmap hd)) hd rfl).symm⟩

theorem ORTHONORMAL_CYCLIC {x y : V3} {U : Set V3} (hxy : ¬(x = y)) (hfin : U.Finite)
    (hdot : ∀ u1 ∈ U, ∀ u2 ∈ U, (u1 - u2) ⬝ᵥ (x - y) = 0)
    (hinter : U ∩ affineSpan ℝ ({x, y} : Set V3) = ∅) :
    cyclicSet_p3 U x y := by
  refine ⟨hxy, hfin, fun p hp q hq h hpq => ?_, hinter⟩
  have hnorm : ((x - y : V3) : Fin 3 → ℝ) ⬝ᵥ ((x - y : V3) : Fin 3 → ℝ) ≠ 0 := fun h0 =>
    hxy (sub_eq_zero.mp (WithLp.ofLp_injective 2 (dotProduct_self_eq_zero.mp h0)))
  have h1 : (p - q) ⬝ᵥ (x - y) = 0 := hdot p hp q hq
  rw [hpq, WithLp.ofLp_smul 2, dotProduct_comm, dotProduct_smul, smul_eq_mul] at h1
  have h0 : h = 0 := (mul_eq_zero.mp h1).resolve_right hnorm
  simpa [h0, sub_eq_zero] using hpq

private theorem graph_not_singleton {z : V3} (hgraph : Graph E) : ({z} : Set V3) ∉ E := by
  intro hz
  obtain ⟨hf, hc⟩ := hgraph _ hz
  have h1 : hf.toFinset = {z} := by ext; simp
  rw [h1] at hc; simp at hc

theorem FAN_SINGLETON_V_DARTS {v : V3} (hfan : FAN 0 V E) (hV : V = {v}) :
    dartsOfHyp_p2 E V = ({(v, v)} : Set (V3 × V3)) := by
  have hEE : EE_p2 v E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw => by
    have hwV : w ∈ V := (Set.subset_sUnion_of_mem hw).trans hfan.1 (by simp)
    have hwv : w = v := by simpa [hV] using hwV
    have hw' : ({v, w} : Set V3) ∈ E := hw
    exact graph_not_singleton hfan.2.1 (by simpa [hwv] using hw')
  ext d; constructor
  · intro hd
    have ⟨h1, h2⟩ := la5_dart_mem_V hfan hd
    rw [hV] at h1 h2
    exact Prod.ext h1 h2
  · rintro rfl; exact Or.inr ⟨rfl, by simp [hV], hEE⟩

theorem FAN_IN_DARTS_FST_EQ_SND_SELF_PAIRS (hfan : FAN 0 V E) {y : V3 × V3}
    (hy : y ∈ dartsOfHyp_p2 E V) : (y.1 = y.2 ↔ y ∈ selfPairs_p2 E V) :=
  ⟨fun h => hy.elim (fun ho =>
    let ho' : ({y.1, y.2} : Set V3) ∈ E := ho
    (graph_not_singleton hfan.2.1 (by simpa [h] using ho')).elim) id,
   fun h => h.1⟩

theorem FAN_FST_EQ_SND_SUPPER_EQ (hfan : FAN 0 V E) {y : V3 × V3} (hy : y.1 = y.2) :
    eeOfHyp_p2 0 V E y = y ∧ nnOfHyp_p2 0 V E y = y ∧ ffOfHyp_p2 0 V E y = y := by
  obtain ⟨y1, y2⟩ := y; dsimp at hy; subst hy
  by_cases hd : (y1, y1) ∈ dartsOfHyp_p2 E V
  · have h1 : EE_p2 y1 E = ∅ := ((FAN_IN_DARTS_FST_EQ_SND_SELF_PAIRS hfan hd).mp rfl).2.2
    simp [eeOfHyp_p2, nnOfHyp_p2, ffOfHyp_p2, hd, h1, azimCycle_p2, ivsAzimCycle_p2]
  · simp [eeOfHyp_p2, nnOfHyp_p2, ffOfHyp_p2, hd]

private theorem la5_not_face_card_one (h : localFan_p2 V E FF) (h1 : FF.ncard = 1) : False := by
  have hsub0 := la5_FF_subset_darts h
  obtain ⟨HS, hd, -, h3, h4, hfan, ⟨x, hx, hFx⟩, hdih⟩ := h
  have hsub : FF ⊆ (↑HS.darts : Set (V3 × V3)) := hd ▸ hsub0
  obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp h1
  have hcard2 : HS.darts.card = 2 := by rw [hdih.1]; simp
  have heD : e ∈ (↑HS.darts : Set (V3 × V3)) := hsub rfl
  have hmem : e ∈ dartsOfHyp_p2 E V := hd ▸ heD
  obtain ⟨m, hm⟩ : e ∈ HS.face x := hFx ▸ Set.mem_singleton e
  rcases eq_or_ne e.1 e.2 with hself | hne2
  · have hfixF : (HS.faceMap : V3 × V3 → V3 × V3) e = e :=
      h4 ▸ (FAN_FST_EQ_SND_SUPPER_EQ hfan hself).2.2
    have hfixN : (HS.nodeMap : V3 × V3 → V3 × V3) e = e :=
      h3 ▸ (FAN_FST_EQ_SND_SUPPER_EQ hfan hself).2.1
    have hfaceE1 : HS.face e = {e} := orbitMap_eq_singleton hfixF
    have hunion := hdih.2.1 e heD
    rw [hfaceE1, Set.image_singleton, hfixN, Set.union_self] at hunion
    rw [← Set.ncard_coe_finset, hunion] at hcard2; simp at hcard2
  · have hfixed : (HS.faceMap : V3 × V3 → V3 × V3) e = e := by
      have : (HS.faceMap : V3 × V3 → V3 × V3) e ∈ HS.face x :=
        ⟨m + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hm]⟩
      simpa [← hFx] using this
    rw [h4] at hfixed
    have hff := congrArg Prod.fst hfixed
    simp only [ffOfHyp_p2, hd ▸ heD, ↓reduceIte] at hff
    exact hne2 hff.symm

private theorem la5_face_singleton_of_mem_self {d : V3 × V3} (h : localFan_p2 V E FF)
    (hdF : d ∈ FF) (hself : d.1 = d.2) : FF = {d} := by
  obtain ⟨HS, -, -, -, h4, hfan, ⟨x, -, hFx⟩, -⟩ := h
  have hfixD : (HS.faceMap : V3 × V3 → V3 × V3) d = d :=
    h4 ▸ (FAN_FST_EQ_SND_SUPPER_EQ hfan hself).2.2
  have hpow : ∀ n : ℕ, ((HS.faceMap : Equiv.Perm (V3 × V3)) ^ n) d = d := fun n => by
    induction n with
    | zero => rfl
    | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, hfixD, ih]
  obtain ⟨m, hm⟩ : d ∈ HS.face x := hFx ▸ hdF
  have hxd : x = d := Equiv.injective (HS.faceMap ^ m) (hm.trans (hpow m).symm)
  rw [hFx, hxd]
  exact orbitMap_eq_singleton hfixD

theorem la5_toLp_eq_zero {f : Fin 3 → ℝ} : (WithLp.toLp 2 f : V3) = 0 ↔ f = 0 :=
  ⟨fun h => by simpa using congrArg (fun w : V3 => (w : Fin 3 → ℝ)) h, fun h => h ▸ rfl⟩

theorem la5_coe_smul (t : ℝ) (a : V3) :
    ((t • a : V3) : Fin 3 → ℝ) = t • ((a : V3) : Fin 3 → ℝ) := rfl

private theorem la5_range3 {p q r : V3} :
    (Set.range ![p, q, r] : Set V3) = ({p, q, r} : Set V3) := by
  ext w; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

theorem COLLINEAR_CROSS_0 {x y z : V3} :
    Collinear ℝ ({x, y, z} : Set V3) ↔
      (WithLp.toLp 2 (crossProduct ((y - x : V3) : Fin 3 → ℝ)
        ((z - x : V3) : Fin 3 → ℝ)) : V3) = 0 := by
  constructor
  · intro hcol
    rcases collinear_triple_iff.mp hcol with hmem | rfl
    · obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
      have hz : ((z - x : V3) : Fin 3 → ℝ) = t • ((y - x : V3) : Fin 3 → ℝ) :=
        congrArg (fun w : V3 => (w : Fin 3 → ℝ)) (by rw [← ht]; simp [AffineMap.lineMap_apply])
      rw [hz, map_smul, cross_self, smul_zero]; exact la5_toLp_eq_zero.mpr rfl
    · simp
  · intro h0
    rcases eq_or_ne x y with rfl | hxy
    · exact collinear_triple_iff.mpr (Or.inr rfl)
    · refine collinear_triple_iff.mpr (Or.inl (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ?_))
      have hvy : ((y - x : V3) : Fin 3 → ℝ) ≠ 0 := fun h =>
        hxy (sub_eq_zero.mp (WithLp.ofLp_injective 2 h)).symm
      have hLI : ¬ LinearIndependent ℝ ![((y - x : V3) : Fin 3 → ℝ), ((z - x : V3) : Fin 3 → ℝ)] :=
        crossProduct_ne_zero_iff_linearIndependent.not.mp (not_not.mpr (la5_toLp_eq_zero.mp h0))
      have hdep : ∃ a : ℝ, ((z - x : V3) : Fin 3 → ℝ) = a • ((y - x : V3) : Fin 3 → ℝ) := by
        by_contra hdep; push Not at hdep
        exact hLI ((LinearIndependent.pair_iff' hvy).mpr fun a hne => hdep a hne.symm)
      obtain ⟨a, ha⟩ := hdep
      refine ⟨a, ?_⟩
      have hz2 : (z : V3) - x = a • ((y : V3) - x) := WithLp.ofLp_injective 2 ha
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← hz2]; abel

theorem DET_CROSS (x y z : V3) :
    Matrix.det (Matrix.of fun i j => (![x, y, z] : Fin 3 → V3) i j) =
      (crossProduct ((x : V3) : Fin 3 → ℝ) ((y : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((z : V3) : Fin 3 → ℝ) := by
  rw [dotProduct_comm, triple_product_permutation]
  exact (triple_product_eq_det _ _ _).symm

private theorem la5_notcollinear_li {x y z : V3} (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3)) :
    LinearIndependent ℝ ![((y - x : V3) : Fin 3 → ℝ), ((z - x : V3) : Fin 3 → ℝ)] :=
  crossProduct_ne_zero_iff_linearIndependent.mp fun h =>
    hcol (COLLINEAR_CROSS_0.mpr (la5_toLp_eq_zero.mpr h))

theorem la5_coplanar_diff_span {x y z t : V3}
    (hcop : Coplanar ({x, y, z, t} : Set V3)) (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3)) :
    (t - x : V3) ∈ Submodule.span ℝ ({y - x, z - x} : Set V3) := by
  have hLI := la5_notcollinear_li hcol
  obtain ⟨u, v, w, hsub⟩ := hcop
  have hxK : x ∈ (affineSpan ℝ ({u, v, w} : Set V3) : Set V3) := hsub (by simp)
  have hLIV3 : LinearIndependent ℝ ![(y - x : V3), (z - x : V3)] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    exact Fintype.linearIndependent_iff.mp hLI g
      (by simpa using congrArg (fun q : V3 => (q : Fin 3 → ℝ)) hg) i
  have hset : (Set.range ![y - x, z - x] : Set V3) = ({y - x, z - x} : Set V3) := by
    ext s; constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have hf2 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![y - x, z - x] : Set V3)) = 2 := by
    simpa using finrank_span_eq_card (R := ℝ) (M := V3) hLIV3
  have hfrK : Module.finrank ℝ (affineSpan ℝ ({u, v, w} : Set V3)).direction ≤ 2 := by
    rw [direction_affineSpan, ← la5_range3]; exact finrank_vectorSpan_range_le ℝ ![u, v, w] (by
      norm_num)
  have : FiniteDimensional ℝ (affineSpan ℝ ({u, v, w} : Set V3)).direction :=
    inferInstance
  have hle : Submodule.span ℝ (Set.range ![y - x, z - x] : Set V3) ≤
      (affineSpan ℝ ({u, v, w} : Set V3)).direction := by
    rw [Submodule.span_le, hset]; rintro s (rfl | rfl) <;>
      exact AffineSubspace.vsub_mem_direction (hsub (by simp)) hxK
  have hEq : Submodule.span ℝ ({y - x, z - x} : Set V3) =
      (affineSpan ℝ ({u, v, w} : Set V3)).direction := by
    rw [← hset]
    exact Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle) (hfrK.trans hf2.ge))
  exact hEq ▸ AffineSubspace.vsub_mem_direction (hsub (by simp)) hxK

theorem COPLANAR_IFF_CROSS_DOT {x y z t : V3} :
    Coplanar ({x, y, z, t} : Set V3) ↔
      (WithLp.toLp 2 (crossProduct ((y - x : V3) : Fin 3 → ℝ)
        ((z - x : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (t - x) = 0 := by
  set u : Fin 3 → ℝ := ((y - x : V3) : Fin 3 → ℝ)
  set v : Fin 3 → ℝ := ((z - x : V3) : Fin 3 → ℝ)
  set n : Fin 3 → ℝ := crossProduct u v
  constructor
  · intro hcop
    by_cases hcol : Collinear ℝ ({x, y, z} : Set V3)
    · rw [COLLINEAR_CROSS_0.mp hcol]; simp
    · obtain ⟨a, b, hrab⟩ := Submodule.mem_span_pair.mp (la5_coplanar_diff_span hcop hcol)
      have hrabPi : ((t - x : V3) : Fin 3 → ℝ) = a • u + b • v :=
        (congrArg (fun w : V3 => (w : Fin 3 → ℝ)) hrab).symm
      change n ⬝ᵥ ((t - x : V3) : Fin 3 → ℝ) = 0
      rw [hrabPi, dotProduct_add, dotProduct_smul, dotProduct_smul,
        dotProduct_comm n u, dot_self_cross, dotProduct_comm n v, dot_cross_self]
      simp
  · intro h0
    by_cases hcol : Collinear ℝ ({x, y, z} : Set V3)
    · rcases eq_or_ne x y with rfl | hxy
      · refine ⟨x, z, t, fun s hs => ?_⟩
        rcases hs with rfl | rfl | rfl | rfl <;> exact mem_affineSpan _ (by simp)
      · have hzmem := (collinear_triple_iff.mp hcol).resolve_right hxy
        refine ⟨x, y, t, fun s hs => ?_⟩
        rcases hs with rfl | rfl | rfl | rfl
        · exact mem_affineSpan _ (by simp)
        · exact mem_affineSpan _ (by simp)
        · exact affineSpan_mono ℝ (by intro p hp; simp at hp ⊢; tauto) hzmem
        · exact mem_affineSpan _ (by simp)
    · have hLI2 := la5_notcollinear_li hcol
      have hncross : n ≠ 0 := fun hc => hcol (COLLINEAR_CROSS_0.mpr (la5_toLp_eq_zero.mpr hc))
      have hnnpos : 0 < n ⬝ᵥ n := (dot_self_pos_iff _).mpr hncross
      have hLI3 : LinearIndependent ℝ ![u, v, n] := by
        rw [Fintype.linearIndependent_iff]; intro g hg i
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg
        have hd : (g 0 • u + g 1 • v + g 2 • n) ⬝ᵥ n = 0 := by rw [hg, zero_dotProduct]
        simp only [add_dotProduct, smul_dotProduct, n, dot_self_cross, dot_cross_self,
          smul_eq_mul, mul_zero, add_zero, zero_add] at hd
        have hgn : g 2 = 0 := (mul_eq_zero.mp hd).resolve_right hnnpos.ne'
        rw [hgn, zero_smul, add_zero] at hg
        have hsum2 : (∑ j : Fin 2, g j.castSucc • (![u, v] : Fin 2 → (Fin 3 → ℝ)) j) = 0 := by
          simpa using hg
        fin_cases i
        · exact Fintype.linearIndependent_iff.mp hLI2 _ hsum2 0
        · exact Fintype.linearIndependent_iff.mp hLI2 _ hsum2 1
        · exact hgn
      let b := basisOfLinearIndependentOfCardEqFinrank hLI3 (by simp)
      have hcoe : ⇑b = ![u, v, n] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
      have hdecomp : ((t - x : V3) : Fin 3 → ℝ) =
          b.repr ((t - x : V3) : Fin 3 → ℝ) 0 • u + b.repr ((t - x : V3) : Fin 3 → ℝ) 1 • v +
          b.repr ((t - x : V3) : Fin 3 → ℝ) 2 • n := by
        have := (b.sum_repr ((t - x : V3) : Fin 3 → ℝ)).symm
        rw [hcoe] at this; simpa [Fin.sum_univ_three] using this
      have hc0 : b.repr ((t - x : V3) : Fin 3 → ℝ) 2 = 0 := by
        have h1 : n ⬝ᵥ ((t - x : V3) : Fin 3 → ℝ) = 0 := h0
        rw [hdecomp, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
          dotProduct_smul, dotProduct_comm n u, dot_self_cross, dotProduct_comm n v,
          dot_cross_self] at h1
        exact (mul_eq_zero.mp (by simpa using h1)).resolve_right hnnpos.ne'
      rw [hc0, zero_smul, add_zero] at hdecomp
      refine ⟨x, y, z, fun s hs => ?_⟩
      rcases hs with rfl | rfl | rfl | hs
      · exact mem_affineSpan _ (by simp)
      · exact mem_affineSpan _ (by simp)
      · exact mem_affineSpan _ (by simp)
      · rw [Set.mem_singleton_iff.mp hs]
        have htx : (t : V3) - x =
            b.repr ((t - x : V3) : Fin 3 → ℝ) 0 • (y - x) +
            b.repr ((t - x : V3) : Fin 3 → ℝ) 1 • (z - x) := WithLp.ofLp_injective 2 hdecomp
        rw [show t = (b.repr ((t - x : V3) : Fin 3 → ℝ) 0 • (y - x) +
            b.repr ((t - x : V3) : Fin 3 → ℝ) 1 • (z - x)) + x by rw [← htx]; abel]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.add_mem _
            (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
              (mem_affineSpan _ (by simp)) (mem_affineSpan _ (by simp))))
            (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
              (mem_affineSpan _ (by simp)) (mem_affineSpan _ (by simp)))))
          (mem_affineSpan _ (by simp))

theorem CROSS_DOT_COPLANAR {x y z : V3} :
    (WithLp.toLp 2 (crossProduct ((x : V3) : Fin 3 → ℝ)
      ((y : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ z = 0 ↔
      Coplanar ({0, x, y, z} : Set V3) := by
  simpa [sub_zero] using (COPLANAR_IFF_CROSS_DOT (x := (0:V3)) (y := x) (z := y) (t := z)).symm

theorem SUBSET_NOT_COLLINEAR_AFFINE_HULL_EQ {a b c x y z : V3}
    (hsub : ({a, b, c} : Set V3) ⊆ affineSpan ℝ ({x, y, z} : Set V3))
    (hcol : ¬ Collinear ℝ ({a, b, c} : Set V3)) :
    affineSpan ℝ ({x, y, z} : Set V3) = affineSpan ℝ ({a, b, c} : Set V3) := by
  have hAK : affineSpan ℝ ({a, b, c} : Set V3) ≤ affineSpan ℝ ({x, y, z} : Set V3) :=
    affineSpan_le.mpr hsub
  have : FiniteDimensional ℝ (affineSpan ℝ ({a, b, c} : Set V3)).direction :=
    inferInstance
  have : FiniteDimensional ℝ (affineSpan ℝ ({x, y, z} : Set V3)).direction :=
    inferInstance
  have hfdA2 : Module.finrank ℝ (affineSpan ℝ ({a, b, c} : Set V3)).direction = 2 := by
    rw [direction_affineSpan, ← la5_range3]
    exact (affineIndependent_iff_not_collinear_set.mpr hcol).finrank_vectorSpan (by norm_num)
  have hfdK2 : Module.finrank ℝ (affineSpan ℝ ({x, y, z} : Set V3)).direction ≤ 2 := by
    rw [direction_affineSpan, ← la5_range3]
    exact finrank_vectorSpan_range_le ℝ ![x, y, z] (by norm_num)
  have hdirEq := Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hAK)
    (le_antisymm (Submodule.finrank_mono (AffineSubspace.direction_le hAK)) (hfdK2.trans hfdA2.ge))
  exact (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdirEq
    (by rw [affineSpan_nonempty]; exact ⟨a, by simp⟩) hAK).symm

theorem THREE_NOT_COLL_DETER_PLANE {P : Set V3} {a b c : V3} (hP : plane_p2 P)
    (hsub : ({a, b, c} : Set V3) ⊆ P) (hcol : ¬ Collinear ℝ ({a, b, c} : Set V3)) :
    affineSpan ℝ ({a, b, c} : Set V3) = P := by
  obtain ⟨u, v, w, -, hPdef⟩ := hP
  rw [hPdef]
  exact congrArg (fun S : AffineSubspace ℝ V3 => (S : Set V3))
    (SUBSET_NOT_COLLINEAR_AFFINE_HULL_EQ (by rwa [← hPdef]) hcol).symm

theorem LOCAL_FAN_NOT_V_SING (h : localFan_p2 V E FF) : ¬ ∃ v : V3, V = {v} := by
  rintro ⟨v, rfl⟩
  obtain ⟨HS, hd, -, -, -, hfan, -, hdih⟩ := h
  have hcard : HS.darts.card = 1 := by
    rw [← Set.ncard_coe_finset, hd, FAN_SINGLETON_V_DARTS hfan rfl]; simp
  rw [hdih.1] at hcard; omega

theorem LOCAL_FAN_NOT_SING_FF (h : localFan_p2 V E FF) : ¬ ∃ x : V3 × V3, FF = {x} := by
  rintro ⟨d, rfl⟩; exact la5_not_face_card_one h (by simp)

theorem LOCAL_FAN_IN_FF_DISTINCT (h : localFan_p2 V E FF) {d : V3 × V3} (hd : d ∈ FF) :
    d.1 ≠ d.2 := fun hself =>
  la5_not_face_card_one h (by rw [la5_face_singleton_of_mem_self h hd hself]; simp)

theorem LOCAL_FAN_IN_FF_IN_ORD_PAIRS (h : localFan_p2 V E FF) {d : V3 × V3} (hd : d ∈ FF) :
    d ∈ ordPairs_p2 E :=
  (la5_FF_subset_darts h hd).elim id fun hs =>
    absurd ((FAN_IN_DARTS_FST_EQ_SND_SELF_PAIRS (la5_FAN_of_localFan h)
      (la5_FF_subset_darts h hd)).mpr hs) (LOCAL_FAN_IN_FF_DISTINCT h hd)

theorem LOCAL_FAN_IN_FF_NOT_COLLINEAR (h : localFan_p2 V E FF) {d : V3 × V3} (hd : d ∈ FF) :
    ¬ Collinear ℝ ({0, d.1, d.2} : Set V3) :=
  (la5_FAN_of_localFan h).2.2.2.2.1 _ (LOCAL_FAN_IN_FF_IN_ORD_PAIRS h hd)

theorem LOCAL_FAN_CHARACTER_OF_RHO_NODE (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    rhoNode1_p2 FF v ≠ v ∧ (v, rhoNode1_p2 FF v) ∈ ordPairs_p2 E ∧
      ¬ Collinear ℝ ({0, v, rhoNode1_p2 FF v} : Set V3) := by
  have hdart : (v, rhoNode1_p2 FF v) ∈ FF := (LOCAL_FAN_RHO_NODE_PROS h).1 v hv
  refine ⟨fun hcon => LOCAL_FAN_IN_FF_DISTINCT h hdart hcon.symm,
    LOCAL_FAN_IN_FF_IN_ORD_PAIRS h hdart, ?_⟩
  have hnc : ¬ Collinear ℝ ({0, (v, rhoNode1_p2 FF v).1, (v, rhoNode1_p2 FF v).2} : Set V3) :=
    LOCAL_FAN_IN_FF_NOT_COLLINEAR h hdart
  exact hnc

theorem graph2 (E : Set (Set V3)) : Graph E ↔ ∀ e ∈ E, e.Finite ∧ e.ncard = 2 :=
  ⟨fun h e he => let ⟨hf, hc⟩ := h e he; ⟨hf, by rwa [Set.ncard_eq_toFinset_card e hf]⟩,
   fun h e he => let ⟨hf, hc⟩ := h e he; ⟨hf, by rwa [← Set.ncard_eq_toFinset_card e hf]⟩⟩

theorem GRAPH_WITH_SET2 (h : Graph E) : ∀ a b : V3, ({a, b} : Set V3) ∈ E → a ≠ b :=
  fun a b he h0 => graph_not_singleton h (by simpa [h0] using he)

theorem FAN_V_TWO_ELMS_IN_E_DARTS2 {v1 v2 : V3} (hfan : FAN 0 V E)
    (hV : V = {v1, v2}) (he : ({v1, v2} : Set V3) ∈ E) :
    dartsOfHyp_p2 E V = ({(v1, v2), (v2, v1)} : Set (V3 × V3)) := by
  have hv2EE : v2 ∈ EE_p2 v1 E := he
  have hv1EE : v1 ∈ EE_p2 v2 E := by
    change ({v2, v1} : Set V3) ∈ E
    rwa [Set.pair_comm]
  have hselfE : selfPairs_p2 E V = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp => by
    have hpE := hp.2.2
    rcases (by simpa [hV] using hp.2.1 : p.1 = v1 ∨ p.1 = v2) with h1 | h1
    · rw [h1] at hpE; rw [hpE] at hv2EE; exact hv2EE
    · rw [h1] at hpE; rw [hpE] at hv1EE; exact hv1EE
  have hord : ordPairs_p2 E = ({(v1, v2), (v2, v1)} : Set (V3 × V3)) := by
    ext ⟨a, b⟩; constructor
    · intro ho
      have hsub : ({a, b} : Set V3) ⊆ {v1, v2} := hV ▸ (Set.subset_sUnion_of_mem ho).trans hfan.1
      have hne : a ≠ b := GRAPH_WITH_SET2 hfan.2.1 a b ho
      have ha : a = v1 ∨ a = v2 := hsub (by simp)
      have hb : b = v1 ∨ b = v2 := hsub (by simp)
      rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> simp_all
    · rintro (h | h)
      · rw [Prod.mk.injEq] at h; rw [h.1, h.2]; exact he
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
        rw [h.1, h.2]
        change ({v2, v1} : Set V3) ∈ E
        rwa [Set.pair_comm]
  change ordPairs_p2 E ∪ selfPairs_p2 E V = _
  rw [hselfE, Set.union_empty, hord]

theorem FAN_IN_E_DIFF (hfan : FAN 0 V E) : ∀ x y : V3, ({x, y} : Set V3) ∈ E → (x, y) ≠ (y, x) :=
  fun x y he h0 => GRAPH_WITH_SET2 hfan.2.1 x y he (Prod.mk.injEq .. ▸ h0).1

theorem LOCAL_FAN_NOT_TWO_V_IN_E (h : localFan_p2 V E FF) :
    ¬ ∃ v1 v2 : V3, V = {v1, v2} ∧ ({v1, v2} : Set V3) ∈ E := by
  have hkeep := h
  rintro ⟨v1, v2, rfl, he⟩
  obtain ⟨HS, hd, -, -, -, hfan, -, hdih⟩ := h
  have hne : v1 ≠ v2 := GRAPH_WITH_SET2 hfan.2.1 v1 v2 he
  have hcard : HS.darts.card = 2 := by
    rw [← Set.ncard_coe_finset, hd, FAN_V_TWO_ELMS_IN_E_DARTS2 hfan rfl he]; simp [hne]
  rw [hdih.1] at hcard; exact la5_not_face_card_one hkeep (by omega)

theorem LOCAL_FAN_ORBIT_MAP_V (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    orbitF_p2 (rhoNode1_p2 FF) v = V := WRGCVDR_ORBIT h v hv

theorem LOCAL_FAN_RHO_NODE_PROS2 (h : localFan_p2 V E FF) :
    (∀ x ∈ FF, x = (x.1, rhoNode1_p2 FF x.1)) ∧ ∀ x ∈ V, (x, rhoNode1_p2 FF x) ∈ FF :=
  ⟨(LOCAL_FAN_RHO_NODE_PROS h).2, (LOCAL_FAN_RHO_NODE_PROS h).1⟩

theorem FINTE_OF_N_FIRST_ELMS2 {α : Type*} (f : α → α) (x : α) (i : ℕ) :
    ({f^[n] x | n < i} : Set α).Finite :=
  (Set.finite_Iio i).image (fun n => f^[n] x)

theorem PLANE_AFFINE_HUL_INTER_P {P : Set V3} {x y z : V3} (hP : plane_p2 P)
    (hsub : ({x, y, z} : Set V3) ⊆ P) :
    ((affineSpan ℝ ({x, (WithLp.toLp 2 (crossProduct ((y - x : V3) : Fin 3 → ℝ)
      ((z - x : V3) : Fin 3 → ℝ)) : V3) + x} : Set V3) : Set V3) ∩ P) = {x} := by
  obtain ⟨u0, v0, w0, -, hPdef⟩ := hP
  set c : V3 := WithLp.toLp 2 (crossProduct ((y - x : V3) : Fin 3 → ℝ) ((z - x : V3) : Fin 3 → ℝ))
  ext q; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨haff, hqP⟩
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (SetLike.mem_coe.mp haff)
    have hu : q - x = r • c := by
      rw [← hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
        add_sub_cancel_right]
    have hcop : Coplanar ({x, y, z, q} : Set V3) :=
      ⟨u0, v0, w0, fun a ha => hPdef.subset (by
        rcases ha with rfl | rfl | rfl | rfl
        · exact hsub (by simp)
        · exact hsub (by simp)
        · exact hsub (by simp)
        · exact hqP)⟩
    have hd0 : c ⬝ᵥ (q - x) = 0 := COPLANAR_IFF_CROSS_DOT.mp hcop
    have hd1 : r * ((c : Fin 3 → ℝ) ⬝ᵥ (c : Fin 3 → ℝ)) = 0 := by
      have huPi : ((q - x : V3) : Fin 3 → ℝ) = r • (c : Fin 3 → ℝ) :=
        congrArg (fun w : V3 => (w : Fin 3 → ℝ)) hu
      change (c : Fin 3 → ℝ) ⬝ᵥ ((q - x : V3) : Fin 3 → ℝ) = 0 at hd0
      rw [huPi, dotProduct_smul, smul_eq_mul] at hd0; exact hd0
    rcases mul_eq_zero.mp hd1 with rfl | hcc
    · exact sub_eq_zero.mp (by simpa using hu)
    · have hc0 : c = 0 := WithLp.ofLp_injective 2 (dotProduct_self_eq_zero.mp hcc)
      exact sub_eq_zero.mp (by simpa [hc0] using hu)
  · rintro rfl
    exact ⟨mem_affineSpan _ (by simp), hsub (by simp)⟩

theorem FAN_IMP_V_DIFF {x : V3} (hfan : FAN x V E) : ∀ v ∈ V, v ≠ x :=
  fun _ hv he => hfan.2.2.2.1 (he ▸ hv)

theorem LOCAL_FAN_IMP_CYCLIC_SET (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} {U : Set V3}
    (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U) {P : Set V3} (hP : plane_p2 P)
    (h0 : (0 : V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    cyclicSet_p3 U 0 e := by
  have hchar := LOCAL_FAN_CHARACTER_OF_RHO_NODE h hv
  have horbit := LOCAL_FAN_ORBIT_MAP_V h hv
  have hfan := la5_FAN_of_localFan h
  have he0 : e ≠ 0 := fun hz =>
    hchar.2.2 (COLLINEAR_CROSS_0.mpr (by simpa [sub_zero, he] using hz))
  have hfin : U.Finite := hU ▸ (Set.finite_Iic l).image _
  have hdot : ∀ u ∈ U, (u : Fin 3 → ℝ) ⬝ᵥ (e : Fin 3 → ℝ) = 0 := by
    by_cases hl : l = 0
    · intro u hu
      obtain ⟨n, hn, rfl⟩ := hU.symm ▸ hu
      have : n = 0 := by omega
      subst this; rw [← he]; exact dot_self_cross _ _
    · intro u hu
      obtain ⟨a, b, c, -, hPdef⟩ := hP
      have hcop : Coplanar ({(0:V3), v, rhoNode1_p2 FF v, u} : Set V3) :=
        ⟨a, b, c, fun y hy => hPdef.subset (by
          rcases hy with rfl | rfl | rfl | rfl
          · exact h0
          · exact hsub (hU ▸ ⟨0, by omega, rfl⟩)
          · exact hsub (hU ▸ ⟨1, by omega, rfl⟩)
          · exact hsub hu)⟩
      have h2 := COPLANAR_IFF_CROSS_DOT.mp hcop
      rw [← he]; simpa [sub_zero, dotProduct_comm] using h2
  have hse : (e : Fin 3 → ℝ) ⬝ᵥ (e : Fin 3 → ℝ) ≠ 0 := fun hz =>
    he0 (WithLp.ofLp_injective 2 (dotProduct_self_eq_zero.mp hz))
  refine ORTHONORMAL_CYCLIC he0.symm hfin (fun u1 hu1 u2 hu2 => ?_) ?_
  · rw [WithLp.ofLp_zero 2, zero_sub, dotProduct_neg, WithLp.ofLp_sub 2, sub_dotProduct,
      hdot u1 hu1, hdot u2 hu2]
    ring
  · refine Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hyU, hyA⟩ => ?_
    obtain ⟨n, -, rfl⟩ := hU.symm ▸ hyU
    have hyne : (rhoNode1_p2 FF)^[n] v ≠ 0 :=
      FAN_IMP_V_DIFF hfan _ (horbit ▸ ⟨n, rfl⟩)
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hyA
    have hye : (rhoNode1_p2 FF)^[n] v = t • e := by rw [← ht, AffineMap.lineMap_apply]; simp
    have h5 := hdot _ hyU
    rw [hye] at h5
    have ht0 : t = 0 := (mul_eq_zero.mp (by simpa [dotProduct_smul] using h5)).resolve_right hse
    exact hyne (by simpa [ht0] using hye)

theorem LOCAL_FAN_ITER_RHO_NODE_IN_V (h : localFan_p2 V E FF) {v : V3}
    (hv : v ∈ V) : ∀ i : ℕ, (rhoNode1_p2 FF)^[i] v ∈ V :=
  fun i => LOCAL_FAN_ORBIT_MAP_V h hv ▸ ⟨i, rfl⟩

theorem ORD2_ORBIT_MAP {α : Type*} {f : α → α} {x : α} (h : f (f x) = x) :
    orbitF_p2 f x = ({x, f x} : Set α) := by
  have hiter : ∀ n : ℕ, f^[n] x = x ∨ f^[n] x = f x := fun n => by
    induction n with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rcases ih with h1 | h1
      · exact Or.inr (by rw [Function.iterate_succ_apply', h1])
      · exact Or.inl (by rw [Function.iterate_succ_apply', h1, h])
  ext y; constructor
  · rintro ⟨n, rfl⟩; exact hiter n
  · rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

theorem LOCAL_FAN_IMP_NOT_SEMI_IDE (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    rhoNode1_p2 FF (rhoNode1_p2 FF v) ≠ v := fun hcon =>
  LOCAL_FAN_NOT_TWO_V_IN_E h ⟨v, rhoNode1_p2 FF v,
    (ORD2_ORBIT_MAP hcon ▸ LOCAL_FAN_ORBIT_MAP_V h hv).symm,
    LOCAL_FAN_IN_FF_IN_ORD_PAIRS h ((LOCAL_FAN_RHO_NODE_PROS h).1 v hv)⟩

private theorem la5_pos_affSpan_origin {a b z : V3}
    (hz : z ∈ (affineSpan ℝ ({(0:V3), a, b} : Set V3) : Set V3)) :
    ∃ s t : ℝ, z = s • a + t • b := by
  have hle : affineSpan ℝ ({(0:V3), a, b} : Set V3) ≤
      (Submodule.span ℝ ({a, b} : Set V3)).toAffineSubspace :=
    affineSpan_le.mpr fun x hx => by
      rcases hx with rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
  obtain ⟨s, t, hs⟩ := Submodule.mem_span_pair.mp (hle hz)
  exact ⟨s, t, hs.symm⟩

private theorem affGe_origin_empty_eq_zero {z : V3} (hz : z ∈ affGe ({(0:V3)} : Set V3) ∅) :
    z = 0 := by
  obtain ⟨f, hfin, hval, -, hsum⟩ := hz
  have hTs : hfin.toFinset = {0} := by ext; simp
  rw [hTs, Finset.sum_singleton] at hval hsum
  simpa [hsum] using hval

theorem RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} {U : Set V3} (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U)
    {P : Set V3} (hP : plane_p2 P) (h0 : (0 : V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    ∀ i : ℕ, i < l →
      0 < ((WithLp.toLp 2 (crossProduct
          (((rhoNode1_p2 FF)^[i] v : V3) : Fin 3 → ℝ)
          (((rhoNode1_p2 FF)^[i + 1] v : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (e : V3)) := by
  have hmemV := LOCAL_FAN_ITER_RHO_NODE_IN_V h hv
  have hfan := la5_FAN_of_localFan h
  have hVne0 := FAN_IMP_V_DIFF hfan
  have hne0 : e ≠ 0 := fun hz => (LOCAL_FAN_CHARACTER_OF_RHO_NODE h hv).2.2
    (COLLINEAR_CROSS_0.mpr (by simpa [sub_zero, he] using hz))
  have hdotpos : 0 < (e : Fin 3 → ℝ) ⬝ᵥ (e : Fin 3 → ℝ) := (dot_self_pos_iff _).mpr
    (fun hz => hne0 (WithLp.ofLp_injective 2 hz))
  intro i
  induction i with
  | zero =>
    intro _
    change 0 < ((WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (e : V3))
    rw [he]; exact hdotpos
  | succ k ih =>
    intro hil
    set px : V3 := (rhoNode1_p2 FF)^[k] v
    set py : V3 := (rhoNode1_p2 FF)^[k + 1] v
    set pz : V3 := (rhoNode1_p2 FF)^[k + 2] v
    have hpyeq : rhoNode1_p2 FF px = py := (Function.iterate_succ_apply' _ k v).symm
    have hpzeq : rhoNode1_p2 FF py = pz := (Function.iterate_succ_apply' _ (k + 1) v).symm
    have hpx0 : px ≠ 0 := hVne0 px (hmemV k)
    have hpy0 : py ≠ 0 := hVne0 py (hmemV (k + 1))
    have hpz0 : pz ≠ 0 := hVne0 pz (hmemV (k + 2))
    have hch1 := LOCAL_FAN_CHARACTER_OF_RHO_NODE h (hmemV k)
    have hch2 := LOCAL_FAN_CHARACTER_OF_RHO_NODE h (hmemV (k + 1))
    rw [hpyeq] at hch1; rw [hpzeq] at hch2
    have hpxne2 : px ≠ pz := fun hcon =>
      LOCAL_FAN_IMP_NOT_SEMI_IDE h (hmemV k) (by rw [hpyeq, hpzeq]; exact hcon.symm)
    have hspan : affineSpan ℝ ({(0:V3), px, py} : Set V3) = P :=
      THREE_NOT_COLL_DETER_PLANE hP (fun z hz => by
        rcases hz with rfl | rfl | rfl
        · exact h0
        · exact hsub (hU ▸ ⟨k, by omega, rfl⟩)
        · exact hsub (hU ▸ ⟨k + 1, by omega, rfl⟩)) hch1.2.2
    have hpzP : pz ∈ (affineSpan ℝ ({(0:V3), px, py} : Set V3) : Set V3) := by
      rw [hspan]; exact hsub (by rw [← hU]; exact ⟨k + 2, by omega, rfl⟩)
    obtain ⟨s, w, hpzcombo⟩ := la5_pos_affSpan_origin hpzP
    have ihk : 0 < (crossProduct (px : Fin 3 → ℝ) (py : Fin 3 → ℝ)) ⬝ᵥ (e : Fin 3 → ℝ) :=
      ih (by omega)
    have hcross_eq : (crossProduct (py : Fin 3 → ℝ) (pz : Fin 3 → ℝ)) ⬝ᵥ (e : Fin 3 → ℝ) =
        (-s) * ((crossProduct (px : Fin 3 → ℝ) (py : Fin 3 → ℝ)) ⬝ᵥ (e : Fin 3 → ℝ)) := by
      rw [hpzcombo, WithLp.ofLp_add 2, WithLp.ofLp_smul 2, WithLp.ofLp_smul 2,
        map_add, map_smul, map_smul, add_dotProduct, smul_dotProduct, cross_self,
        smul_zero, zero_dotProduct, ← cross_anticomm (px : Fin 3 → ℝ) (py : Fin 3 → ℝ),
        neg_dotProduct]
      ring
    change 0 < (crossProduct (py : Fin 3 → ℝ) (pz : Fin 3 → ℝ)) ⬝ᵥ (e : Fin 3 → ℝ)
    rw [hcross_eq]
    have hsneg : s < 0 := by
      by_contra hsw; push Not at hsw
      by_cases hw : 0 ≤ w
      · have hdisj : Disjoint ({(0:V3)} : Set V3) {px, py} :=
          Set.disjoint_singleton_left.mpr (by simp [hpx0.symm, hpy0.symm])
        have hpzw : pz ∈ affGe {(0:V3)} {px, py} :=
          (mem_affGe_singleton_pair hdisj hch1.1.symm).mpr
            ⟨1 - s - w, s, w, hsw, hw, by ring, by simp [hpzcombo]⟩
        have hpzself : pz ∈ affGe {(0:V3)} {pz} :=
          (mem_affGe_singleton hpz0.symm).mpr ⟨0, 1, zero_le_one, by norm_num, by simp⟩
        have h7 := hfan.2.2.2.2.2 {px, py} (Set.mem_union_left _ hch1.2.1)
          {pz} (Set.mem_union_right _ ⟨pz, hmemV (k + 2), rfl⟩)
        have hemp : ({px, py} ∩ {pz} : Set V3) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun z ⟨h1, h2⟩ => by
            rcases h1 with rfl | rfl
            · exact hpxne2 h2
            · exact hch2.1 h2.symm
        exact hpz0 (affGe_origin_empty_eq_zero (hemp ▸ h7 ▸ ⟨hpzw, hpzself⟩))
      · have hdisj : Disjoint ({(0:V3)} : Set V3) {py, pz} :=
          Set.disjoint_singleton_left.mpr (by simp [hpy0.symm, hpz0.symm])
        have hspx1 : s • px ∈ affGe {(0:V3)} {py, pz} :=
          (mem_affGe_singleton_pair hdisj hch2.1.symm).mpr
            ⟨w, -w, 1, by linarith, zero_le_one, by ring, by simp [hpzcombo]⟩
        have hspx2 : s • px ∈ affGe {(0:V3)} {px} :=
          (mem_affGe_singleton hpx0.symm).mpr ⟨1 - s, s, hsw, by ring, by simp⟩
        have h7 := hfan.2.2.2.2.2 {py, pz} (Set.mem_union_left _ hch2.2.1)
          {px} (Set.mem_union_right _ ⟨px, hmemV k, rfl⟩)
        have hemp : ({py, pz} ∩ {px} : Set V3) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun z ⟨h1, h2⟩ => by
            rcases h1 with rfl | rfl
            · exact hch1.1 h2
            · exact hpxne2 h2.symm
        have hs0 : s = 0 := (smul_eq_zero.mp (affGe_origin_empty_eq_zero
          (hemp ▸ h7 ▸ ⟨hspx1, hspx2⟩))).resolve_right hpx0
        exact hch2.2.2 (collinear_triple_iff.mpr (Or.inl
          (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
          ⟨w, by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, sub_zero, add_zero,
            hpzcombo, hs0, zero_smul, zero_add]⟩)))
    exact mul_pos (neg_pos.mpr hsneg) ihk

theorem AZIM_RANGE (v w w1 w2 : V3) :
    0 ≤ azim v w w1 w2 ∧ azim v w w1 w2 < 2 * Real.pi :=
  ⟨azim_nonneg v w w1 w2, azim_lt_two_pi v w w1 w2⟩

theorem PI_TO_TWO_PI_NEG_SIN : ∀ x : ℝ, Real.pi < x → x < 2 * Real.pi → Real.sin x < 0 := by
  intro x h1 h2
  have h3 := Real.sin_pos_of_pos_of_lt_pi (x := x - Real.pi) (by linarith) (by linarith)
  rw [show Real.sin x = -Real.sin (x - Real.pi) by rw [Real.sin_sub]; simp]
  linarith

theorem MIXED_PROD_POS_IMP_RANGE_AZIM {u v w : V3}
    (h1 : ¬ Collinear ℝ ({0, u, v} : Set V3))
    (h2 : ¬ Collinear ℝ ({0, u, w} : Set V3))
    (h3 : 0 < (WithLp.toLp 2 (crossProduct ((u : V3) : Fin 3 → ℝ)
      ((v : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (w : V3)) :
    0 < azim 0 u v w ∧ azim 0 u v w < Real.pi := by
  obtain ⟨t, ht, hsin⟩ := JBDNJJB h1 h2
  have hpos : 0 < Real.sin (azim 0 u v w) := hsin ▸ mul_pos ht h3
  have hr := AZIM_RANGE 0 u v w
  have hne0 : azim 0 u v w ≠ 0 := fun h0 => by simp [h0] at hpos
  have hnepi : azim 0 u v w ≠ Real.pi := fun h0 => by simp [h0] at hpos
  refine ⟨lt_of_le_of_ne hr.1 hne0.symm, lt_of_not_ge fun hle => ?_⟩
  linarith [PI_TO_TWO_PI_NEG_SIN _ (lt_of_le_of_ne hle hnepi.symm) hr.2]

end Kepler.Text
end
