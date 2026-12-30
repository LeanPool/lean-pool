/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.PowTransfer
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Route
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Charge
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Copy
import LeanPool.FPPFluctuations.Lattice.PowMove
import LeanPool.FPPFluctuations.Lattice.PowRay
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.PowPatch.Arrival
import LeanPool.FPPFluctuations.Lattice.Exploration.Offers
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.Crude.Minima
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Ray exclusions and the transfer expense of a strict near-optimal route (pl:1399–1415).
The ray exclusions adapt the pointwise lattice transfer proof to `ForwardAt`. -/

public section

open MeasureTheory Set SimpleGraph
open scoped NNReal ENNReal BigOperators

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

private theorem loss_forward_excludes {u v : Vertex 1} {γ : (latticeGraph 1).Walk u v}
    {j m : ℕ} {β : ℝ} (hm : 8 ≤ m) (hβ : 0 < β) (hβm : 1 < β * ((m : ℝ) - 1))
    (hfor : ForwardAt γ j m β)
    {z : Vertex 1} (hz : z ∈ γ.support)
    (hcol : |z.1 - (γ.getVert j).1| ≤ 1) (hvert : (m : ℤ) - 1 ≤ |z.2 0 - (γ.getVert j).2 0|) :
    False := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hh := hfor i hi
  have hcol' : |((γ.getVert i).1 : ℝ) - (γ.getVert j).1| ≤ 1 := by exact_mod_cast hcol
  have hvert' : (m : ℝ) - 1 ≤ |((γ.getVert i).2 0 : ℝ) - (γ.getVert j).2 0| := by
    exact_mod_cast hvert
  let d := point (γ.getVert (max i j)) - point (γ.getVert (min i j))
  have hd₁ : |d.fst| ≤ 1 := by
    rcases le_total i j with hij | hji
    · simp only [d, max_eq_right hij, min_eq_left hij]
      change |((γ.getVert j).1 : ℝ) - (γ.getVert i).1| ≤ 1
      rwa [abs_sub_comm]
    · simp only [d, max_eq_left hji, min_eq_right hji]
      exact hcol'
  have hd₂ : (m : ℝ) - 1 ≤ |d.snd 0| := by
    rcases le_total i j with hij | hji
    · simp only [d, max_eq_right hij, min_eq_left hij]
      change (m : ℝ) - 1 ≤ |((γ.getVert j).2 0 : ℝ) - (γ.getVert i).2 0|
      rwa [abs_sub_comm]
    · simp only [d, max_eq_left hji, min_eq_right hji]
      exact hvert'
  have hm' : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hn := hd₂.trans (stripCompare_abs_snd_le_norm d)
  have hf : β * ‖d‖ ≤ d.fst := hh (by change (m : ℝ) / 4 ≤ ‖d‖; linarith only [hm', hn])
  exact (hβm.trans_le ((mul_le_mul_of_nonneg_left hn hβ.le).trans
    (hf.trans ((le_abs_self d.fst).trans hd₁)))).false

private theorem loss_donor_pair (m : ℕ) (move : Bool)
    {e e' : Edge 1} {x y : Vertex 1} (he : e.val = Sym2.mk x y)
    (hd : shiftDest (-(m : ℤ)) (!move) e' = shiftDest (-(m : ℤ)) move e) :
    let s := if move then -(m : ℤ) else (m : ℤ)
    e'.val = Sym2.mk (x + vtx 0 s) (y + vtx 0 s) := by
  cases move
  · have hh := congrArg (fun d : Edge 1 => Sym2.map (· + vtx 0 (m : ℤ)) d.val) hd
    change Sym2.map (· + vtx 0 (m : ℤ)) (Sym2.map (· + vtx 0 (-(m : ℤ))) e'.val) =
      Sym2.map (· + vtx 0 (m : ℤ)) e.val at hh
    have hc (z : Vertex 1) : z + vtx 0 (-(m : ℤ)) + vtx 0 (m : ℤ) = z := by
      exact Prod.ext (by simp [vtx]) (funext fun j => by simp [vtx, Pi.add_apply])
    rw [Sym2.map_map, show ((· + vtx 0 (m : ℤ)) ∘ (· + vtx 0 (-(m : ℤ)))) = id from funext hc,
      Sym2.map_id, he] at hh
    exact hh
  · exact (congrArg Subtype.val hd).trans
      (by simpa only [ite_true] using powTransfer_shiftDest_pair (-(m : ℤ)) true he)

private theorem loss_step_coords {x y : Vertex 1} (ha : (latticeGraph 1).Adj x y) :
    |y.1 - x.1| ≤ 1 ∧ |y.2 0 - x.2 0| ≤ 1 := by
  have hn := (norm_point_sub_point_of_adj ha).le
  rw [norm_sub_rev] at hn
  have h₁ := (stripCompare_abs_fst_le_norm (point y - point x)).trans hn
  have h₂ := (stripCompare_abs_snd_le_norm (point y - point x)).trans hn
  change |(y.1 : ℝ) - x.1| ≤ 1 at h₁
  change |(y.2 0 : ℝ) - x.2 0| ≤ 1 at h₂
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

private theorem loss_opposite_ray {n m : ℕ} (hn : 2 ≤ n) (hm : 8 ≤ m)
    {β : ℝ} (hβ : 0 < β) (hβm : 1 < β * ((m : ℝ) - 1))
    {μ : PtNorm 1} {κ lag : ℝ} {I J : Finset ℤ} {g₁ g₂ f : ℤ → ℝ} {ω : Config 1}
    (hord : PowOrderedOffers μ κ I J g₁ g₂ f) (hI : I.Nonempty) (hJ : J.Nonempty)
    (move : Bool) {i y : ℤ} (hi : i ∈ (if move then I else J))
    (γ : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)) (hγ : IsStripWalk 0 n γ)
    (hcost : (((if move then g₁ i else g₂ i + lag) + (walkCost ω γ : ℝ) + f y : ℝ) : EReal) ≤
      (powCompetition n I J g₁ g₂ f).U ω lag + 3)
    {x z : Vertex 1} (hx : x ∈ γ.support) (hxs : InStrip 0 n x) (hzs : InStrip 0 n z)
    (hstrict : ∀ w ∈ γ.support, if move then
      (powCompetition n I J g₁ g₂ f).A₁ ω w < (powCompetition n I J g₁ g₂ f).A₂ ω lag w
      else (powCompetition n I J g₁ g₂ f).A₂ ω lag w < (powCompetition n I J g₁ g₂ f).A₁ ω w)
    (hz : if !move then (powCompetition n I J g₁ g₂ f).A₁ ω z <
        (powCompetition n I J g₁ g₂ f).A₂ ω lag z
      else (powCompetition n I J g₁ g₂ f).A₂ ω lag z < (powCompetition n I J g₁ g₂ f).A₁ ω z)
    (hz₁ : |z.1 - x.1| ≤ 1)
    (hz₂ : if move then z.2 0 ≤ x.2 0 - (m : ℤ) + 1 else x.2 0 + (m : ℤ) - 1 ≤ z.2 0)
    (hgeo : ∀ u v : Vertex 1, InStrip 0 n u → InStrip 0 n v →
      ∃ γ : (latticeGraph 1).Walk u v, IsStripWalk 0 n γ ∧
        (walkCost ω γ : ℝ≥0∞) = stripTime 0 n ω u v)
    (hfwd : ∀ k ∈ (if move then I else J), ∀ (q : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)),
      PowNearTerminal n ω f k y q 3 → ∀ j ≤ q.length, q.getVert j = x → ForwardAt q j m β) :
    False := by
  classical
  let C := powCompetition n I J g₁ g₂ f
  have hne (b : Bool) : (if b then C.I₁ else C.I₂).Nonempty := by
    cases b
    · exact hJ
    · exact hI
  obtain ⟨k, hk, p, hp, hpmin, hpstart, hpstrict⟩ :=
    powTransfer_strict_prefix ω C rfl lag move (hne move) hxs (hstrict _ hx) hgeo
  obtain ⟨l, hl, r, hr, _, hrstart, hrstrict⟩ :=
    powTransfer_strict_prefix ω C rfl lag (!move) (hne (!move)) hzs hz hgeo
  let q := p.append (γ.dropUntil x hx)
  obtain ⟨hq, ⟨hj, hjx⟩, hqcost⟩ := powTransfer_replacePrefix ω lag move hi γ hγ hx p hp hpmin
  have hqstrict : ∀ w ∈ q.support, if move then C.A₁ ω w < C.A₂ ω lag w
      else C.A₂ ω lag w < C.A₁ ω w := by
    intro w hw
    have hw' : w ∈ p.support ∨ w ∈ (γ.dropUntil x hx).support := by
      simpa only [q, Walk.mem_support_append_iff] using hw
    exact hw'.elim (hpstrict w) (fun hw => hstrict w (γ.support_dropUntil_subset_support hx hw))
  have hdisj : Disjoint (↑q.support.toFinset : Set (Vertex 1)) (↑r.support.toFinset : Set (Vertex
    1)) := by
    apply Set.disjoint_left.mpr
    intro w hw hwr
    have hq' := hqstrict w (List.mem_toFinset.mp hw)
    have hr' := hrstrict w (List.mem_toFinset.mp hwr)
    cases move
    · exact (show C.A₂ ω lag w < C.A₁ ω w from hq').not_gt hr'
    · exact (show C.A₁ ω w < C.A₂ ω lag w from hq').not_gt hr'
  have hforward : ForwardAt q p.length m β :=
    hfwd k hk q (powTransfer_nearTerminal move q hk hq (hqcost.trans hcost)) _ hj hjx
  have hfind : ∃ w ∈ q.support, |w.1 - x.1| ≤ 1 ∧ (m : ℤ) - 1 ≤ |w.2 0 - x.2 0| := by
    cases move
    · have hlt : l < k := powPatch_lt_of_active_ordered_starts hord hl hk hrstart hpstart
      obtain ⟨w, hw, hw₁, hw₂⟩ := pow_upward_ray_meets_of_disjoint n hn k l y hlt z q r hq hr hdisj
      have hb : x.2 0 + (m : ℤ) - 1 ≤ z.2 0 := hz₂
      exact ⟨w, hw, hw₁.symm ▸ hz₁, (by omega : (m : ℤ) - 1 ≤ w.2 0 - x.2 0).trans (le_abs_self _)⟩
    · have hlt : k < l := powPatch_lt_of_active_ordered_starts hord hk hl hpstart hrstart
      obtain ⟨w, hw, hw₁, hw₂⟩ := pow_downward_ray_meets_of_disjoint n hn k l y hlt z q r hq hr
        hdisj
      have hb : z.2 0 ≤ x.2 0 - (m : ℤ) + 1 := hz₂
      exact ⟨w, hw, hw₁.symm ▸ hz₁, (by omega : (m : ℤ) - 1 ≤ -(w.2 0 - x.2 0)).trans (neg_le_abs
        _)⟩
  obtain ⟨w, hw, hw₁, hw₂⟩ := hfind
  exact loss_forward_excludes hm hβ hβm hforward hw (by rwa [hjx]) (by rwa [hjx])

private theorem loss_sum_range_le_tsum {u v : Vertex 1}
    (γ : (latticeGraph 1).Walk u v) (hcount : ∀ x : Vertex 1, γ.support.count x ≤ 2)
    (w : Vertex 1 → ℝ≥0∞) :
    ∑ j ∈ Finset.range γ.length, w (γ.getVert j) ≤ 2 * ∑' x, w x := by
  classical
  have hlist : ∑ j ∈ Finset.range γ.length, w (γ.getVert j) ≤ (γ.support.map w).sum := by
    induction γ with
    | nil => simp
    | @cons u v z h p ih =>
      have hc (x : Vertex 1) : p.support.count x ≤ 2 :=
        (List.Sublist.count_le x (List.sublist_cons_self _ _)).trans (hcount x)
      rw [Walk.length_cons, Finset.sum_range_succ', Walk.getVert_zero, Walk.support_cons,
        List.map_cons, List.sum_cons]
      simp only [Walk.getVert_cons_succ]
      rw [add_comm _ (w u)]
      exact add_le_add le_rfl (ih hc)
  refine hlist.trans ?_
  rw [Finset.sum_list_map_count]
  calc
    _ ≤ ∑ x ∈ γ.support.toFinset, 2 * w x := by
      exact Finset.sum_le_sum fun x _ => by
        rw [nsmul_eq_mul]
        exact mul_le_mul_left (by exact_mod_cast hcount x) _
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_right (sum_le_tsum _) _

private theorem loss_routeExpense_le_lossCharge {n m K : ℕ} (hn : 2 ≤ n) (hm : 8 ≤ m)
    {β : ℝ} (hβ : 0 < β) (hβm : 1 < β * ((m : ℝ) - 1))
    {μ : PtNorm 1} {κ A a lag : ℝ} {I J : Finset ℤ} {g₁ g₂ f : ℤ → ℝ} {ω : Config 1}
    (G : Set (Config 1)) (hord : PowOrderedOffers μ κ I J g₁ g₂ f) (hI : I.Nonempty) (hJ :
      J.Nonempty)
    {copy : Edge 1 → Option (Edge 1)} (hc : PowCopyTrace n m I J g₁ g₂ lag ω copy)
    (hnt : OfferNoTies 0 n ω (I.image (vtx 0)) (fun s => g₁ (s.2 0))
      (J.image (vtx 0)) (fun s => g₂ (s.2 0) + lag))
    (hgeo : ∀ u v : Vertex 1, InStrip 0 n u → InStrip 0 n v →
      ∃ γ : (latticeGraph 1).Walk u v, IsStripWalk 0 n γ ∧
        (walkCost ω γ : ℝ≥0∞) = stripTime 0 n ω u v)
    (hfwd : ω ∈ G → ∀ k ∈ I ∪ J, ∀ y : ℤ,
      ∀ q : (latticeGraph 1).Walk (vtx 0 k) (vtx n y),
        PowNearTerminal n ω f k y q 3 → ∀ j ≤ q.length,
          PowRegularFrom μ n (q.getVert j) K A a ((m : ℝ) / 100) ω → ForwardAt q j m β)
    (ξ : Config 1) (move : Bool) {i y : ℤ} (γ : (latticeGraph 1).Walk (vtx 0 i) (vtx n y))
    (hi : i ∈ (if move then I else J)) (hγ : IsStripWalk 0 n γ)
    (hcount : ∀ x : Vertex 1, γ.support.count x ≤ 2)
    (hstrict : ∀ x ∈ γ.support, if move then PowStrictFirst n I J g₁ g₂ lag ω x
      else PowStrictSecond n I J g₁ g₂ lag ω x)
    (hcost : (((if move then g₁ i else g₂ i + lag) + (walkCost ω γ : ℝ) + f y : ℝ) : EReal) ≤
      (powCompetition n I J g₁ g₂ f).U ω lag + 3) :
    (∑ j ∈ Finset.range γ.length, powEdgeExcess move m ω (powFill copy ω ξ)
      (γ.getVert j) (γ.getVert (j + 1))) ≤ powLossCharge μ n m K A a I J g₁ g₂ f G lag ω := by
  classical
  let C := powCompetition n I J g₁ g₂ f
  let h := fun x => powMoveCharge n m x ω
  let reg := fun x => PowRegularFrom μ n x K A a ((m : ℝ) / 100) ω
  let w : Vertex 1 → ℝ≥0∞ := fun x =>
    if C.IsContact ω lag (h x) x then ENNReal.ofReal (h x) *
      ((if reg x then 0 else 1) + (if ω ∈ G then 0 else 1)) else 0
  let S := I.image (vtx 0)
  let T := J.image (vtx 0)
  let o₁ := fun s : Vertex 1 => g₁ (s.2 0)
  let o₂ := fun s : Vertex 1 => g₂ (s.2 0) + lag
  let label := edgeLabel 0 n ω S o₁ T o₂
  have hoff (x : Vertex 1) : offerTime 0 n ω S o₁ x = C.A₁ ω x ∧
      offerTime 0 n ω T o₂ x = C.A₂ ω lag x :=
    powTransfer_offer_eq n I J g₁ g₂ f lag ω x
  have hstrict' (x : Vertex 1) (hx : x ∈ γ.support) : if move then C.A₁ ω x < C.A₂ ω lag x
      else C.A₂ ω lag x < C.A₁ ω x := by
    have hh : C.A₂ ω lag x = famArrival n ω J g₂ x + (lag : EReal) :=
      powPatch_famArrival_add_lag n ω J g₂ lag x
    cases move
    · change C.A₂ ω lag x < C.A₁ ω x
      rw [hh]
      exact hstrict x hx
    · change C.A₁ ω x < C.A₂ ω lag x
      rw [hh]
      exact hstrict x hx
  change _ ≤ 2 * ∑' x, w x
  refine (Finset.sum_le_sum fun j hj => ?_).trans (loss_sum_range_le_tsum γ hcount w)
  have hj' := Finset.mem_range.mp hj
  let x := γ.getVert j
  let v := γ.getVert (j + 1)
  let e : Edge 1 := ⟨Sym2.mk x v, γ.adj_getVert_succ hj'⟩
  have hxa := Walk.getVert_mem_support γ j
  have hva := Walk.getVert_mem_support γ (j + 1)
  have he : e ∈ stripEdgeSet 0 n := by
    have hd : j < γ.darts.length := by simpa only [Walk.length_darts] using hj'
    have hh := hγ (getElem γ.darts j hd) (List.getElem_mem hd)
    rwa [Walk.darts_getElem_eq_getVert] at hh
  have hxs : InStrip 0 n x := he.1 _ (Sym2.mem_mk_left _ _)
  have hlabel : label e = move := by
    apply powTransfer_label_eq
    intro z hz
    rw [(hoff z).1, (hoff z).2]
    exact (Sym2.mem_iff.mp hz).elim (fun h => h ▸ hstrict' x hxa) (fun h => h ▸ hstrict' v hva)
  change powEdgeExcess move m ω (powFill copy ω ξ) x v ≤ w x
  rw [powTransfer_edgeExcess_eq move m ω (powFill copy ω ξ) (e := e) rfl]
  obtain hsame | ⟨e', he', hne, hdest, hfill⟩ := powTransfer_copy_donor hc he ξ
  · change powFill copy ω ξ (shiftDest (-(m : ℤ)) (label e) e) = ω e at hsame
    rw [hlabel] at hsame
    rw [hsame, sub_self, ENNReal.ofReal_zero]
    exact bot_le
  change label e' ≠ label e at hne
  change shiftDest (-(m : ℤ)) (label e') e' = shiftDest (-(m : ℤ)) (label e) e at hdest
  change powFill copy ω ξ (shiftDest (-(m : ℤ)) (label e) e) = ω e' at hfill
  have hl' : label e' = !move := by
    rw [hlabel] at hne
    cases move <;> cases h : label e' <;> simp_all
  rw [hlabel, hl'] at hdest
  rw [hlabel] at hfill
  have hpair := loss_donor_pair m move (e := e) (e' := e') (x := x) (y := v) rfl hdest
  let s := if move then -(m : ℤ) else (m : ℤ)
  change e'.val = Sym2.mk (x + vtx 0 s) (v + vtx 0 s) at hpair
  obtain ⟨z, hze, hz⟩ := powTransfer_label_witness (e := e') (fun w hw =>
    hnt w w (he'.1 w hw) (he'.1 w hw))
  change (if label e' then offerTime 0 n ω S o₁ z < offerTime 0 n ω T o₂ z
    else offerTime 0 n ω T o₂ z < offerTime 0 n ω S o₁ z) at hz
  rw [hl', (hoff z).1, (hoff z).2] at hz
  have hzs := he'.1 z hze
  rw [hpair] at hze
  obtain ⟨hcol, hvert⟩ := loss_step_coords (x := x) (y := v) (γ.adj_getVert_succ hj')
  have hz₁ : |z.1 - x.1| ≤ 1 := by
    rcases Sym2.mem_iff.mp hze with rfl | rfl
    · change |x.1 + 0 - x.1| ≤ 1
      simp
    · change |v.1 + 0 - x.1| ≤ 1
      simpa only [add_zero] using hcol
  have hzv : |z.2 0 - x.2 0| ≤ (m : ℤ) + 1 ∧
      (if move then z.2 0 ≤ x.2 0 - (m : ℤ) + 1 else x.2 0 + (m : ℤ) - 1 ≤ z.2 0) := by
    have hh : (x + vtx 0 s).2 0 = x.2 0 + s := rfl
    have hh' : (v + vtx 0 s).2 0 = v.2 0 + s := rfl
    rcases Sym2.mem_iff.mp hze with rfl | rfl
    · rw [hh, add_sub_cancel_left]
      cases move <;> simp only [s, Bool.false_eq_true, ite_true, ite_false, abs_neg,
        abs_of_nonneg (Int.natCast_nonneg m)] <;> omega
    · rw [hh']
      have hb := abs_le.mp hvert
      cases move <;> simp only [s, Bool.false_eq_true, ite_true, ite_false] <;>
        exact ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩
  have hten := powTransfer_ten_le_charge n m x ω
  have htime := powTransfer_stripTime_le_charge hn ω hxs hzs hz₁ hzv.1
  have hself : stripTime 0 n ω x x ≤ ENNReal.ofReal (h x) := by rw [stripTime_self]; exact bot_le
  have hcon : C.IsContact ω lag (h x) x := by
    have hh := (powTransfer_competition_le_route ω lag move hi γ hγ hxa).trans hcost
    have hthree : (3 : ℝ) ≤ h x := (by norm_num : (3 : ℝ) ≤ 10).trans hten
    have he : (3 : EReal) ≤ (h x : EReal) := by
      exact EReal.coe_le_coe_iff.mpr hthree
    have hnear : C.D ω lag x + C.V ω x ≤ C.U ω lag + (h x : EReal) :=
      hh.trans (add_le_add le_rfl he)
    refine ⟨hnear, ?_, ?_⟩
    · cases move
      · exact ⟨z, htime, hz⟩
      · exact ⟨x, hself, hstrict' x hxa⟩
    · cases move
      · exact ⟨x, hself, hstrict' x hxa⟩
      · exact ⟨z, htime, hz⟩
  have hfail : ¬ (reg x ∧ ω ∈ G) := by
    rintro ⟨hr, hG⟩
    refine loss_opposite_ray hn hm hβ hβm hord hI hJ move hi γ hγ hcost hxa hxs hzs hstrict' hz
      hz₁ hzv.2 hgeo ?_
    intro k hk q hnear j hj hq
    have hk' : k ∈ I ∪ J := by
      cases move
      · exact Finset.mem_union_right _ hk
      · exact Finset.mem_union_left _ hk
    exact hfwd hG k hk' y q hnear j hj (hq ▸ hr)
  have hweight : (ω e' : ℝ) ≤ h x := by
    apply powTransfer_weight_le_charge ω he' hpair
    · change |x.1 + 0 - x.1| ≤ 3
      simp
    · change |x.2 0 + s - x.2 0| ≤ (m : ℤ) + 3
      rw [add_sub_cancel_left]
      cases move <;> simp only [s, Bool.false_eq_true, ite_false, ite_true, abs_neg,
        abs_of_nonneg (Int.natCast_nonneg m)] <;> omega
  have hle : (1 : ℝ≥0∞) ≤ (if reg x then 0 else 1) + (if ω ∈ G then 0 else 1) := by
    by_cases hr : reg x
    · simp only [hr, ite_true, show ω ∉ G from fun hG => hfail ⟨hr, hG⟩, ite_false, zero_add,
      le_rfl]
    · rw [ite_eq_right hr]
      exact le_self_add
  rw [hfill, show w x = ENNReal.ofReal (h x) *
    ((if reg x then 0 else 1) + (if ω ∈ G then 0 else 1)) from ite_eq_left hcon]
  have hdiff : (ω e' : ℝ) - (ω e : ℝ) ≤ h x :=
    (sub_le_self _ (NNReal.coe_nonneg (ω e))).trans hweight
  exact (ENNReal.ofReal_le_ofReal hdiff).trans
    (by simpa only [mul_one] using mul_le_mul_right hle (ENNReal.ofReal (h x)))

/-- Assemble the predictable copy coupling with the pathwise loss bound (pl:1399–1415). -/
theorem planarLoss_assemble (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {μ : PtNorm 1} {κ a A β : ℝ} {K : ℕ} (hβ : 0 < β)
    (n m : ℕ) (hn : 2 ≤ n) (hm : 8 ≤ m)
    (hβm : 1 < β * ((m : ℝ) - 1))
    (I J : Finset ℤ) (g₁ g₂ f : ℤ → ℝ) (hord : PowOrderedOffers μ κ I J g₁ g₂ f)
    (G : Set (Config 1))
    (hfwd : ∀ ω ∈ G, ∀ k ∈ I ∪ J, ∀ y : ℤ,
      ∀ q : (latticeGraph 1).Walk (vtx 0 k) (vtx n y),
        PowNearTerminal n ω f k y q 3 → ∀ j ≤ q.length,
          PowRegularFrom μ n (q.getVert j) K A a ((m : ℝ) / 100) ω → ForwardAt q j m β) :
    ∀ᵐ lag : ℝ ∂volume,
      ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
        (∀ᵐ ω ∂P, PowCopyTrace n m I J g₁ g₂ lag ω (copy ω)) ∧
        Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
        (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
        (∀ᵐ ω ∂P, ∀ ξ : Config 1,
          ∀ (move : Bool) (i y : ℤ) (γ : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)),
            i ∈ (if move then I else J) → IsStripWalk 0 n γ →
            (∀ x : Vertex 1, γ.support.count x ≤ 2) →
            (∀ x ∈ γ.support, if move then PowStrictFirst n I J g₁ g₂ lag ω x
              else PowStrictSecond n I J g₁ g₂ lag ω x) →
            (((if move then g₁ i else g₂ i + lag) + (walkCost ω γ : ℝ) + f y : ℝ) : EReal) ≤
              (powCompetition n I J g₁ g₂ f).U ω lag + 3 →
            (∑ j ∈ Finset.range γ.length, powEdgeExcess move m ω (powFill (copy ω) ω ξ)
              (γ.getVert j) (γ.getVert (j + 1))) ≤ powLossCharge μ n m K A a I J g₁ g₂ f G lag ω)
                := by
  classical
  have hcopy := pow_exists_predictableCopy F hU.exp_moment hU.assumptionW.2 P hP
  have hgeo := ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F hU.assumptionW.2 P hP
  have hIJ : I.Nonempty ∧ J.Nonempty := by
    rcases hord.2 with ⟨i, j, _, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, _, _, _⟩
    · exact ⟨Finset.singleton_nonempty _, Finset.singleton_nonempty _⟩
    · exact ⟨⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩, ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩⟩
  have hN : (0 : ℤ) + 2 ≤ n := by exact_mod_cast hn
  have hs (S : Finset ℤ) : ∀ x ∈ S.image (vtx 0), InStrip 0 n x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact crude_inStrip_vtx_left (by omega) i
  have hnt := ae_ae_offerNoTies P hN (I.image (vtx 0)) (J.image (vtx 0))
    (hIJ.1.image _) (hIJ.2.image _) (hs I) (hs J) (fun s => g₁ (s.2 0)) (fun s => g₂ (s.2 0))
  filter_upwards [hcopy n hn m (by omega) I J hIJ.1 hIJ.2 g₁ g₂, hnt] with lag hl hntl
  obtain ⟨copy, htrace, hmeas, hlaw⟩ := hl
  refine ⟨copy, htrace, hmeas, hlaw, ?_⟩
  filter_upwards [htrace, hntl, hgeo] with ω htr hntω hg
  intro ξ move i y γ hi hγ hcount hstrict hcost
  refine loss_routeExpense_le_lossCharge hn hm hβ hβm G hord hIJ.1 hIJ.2 htr hntω ?_
    (hfwd ω) ξ move γ hi hγ hcount hstrict hcost
  intro u v hu hv
  obtain ⟨p, hp, _, hpc⟩ := hg 0 n hN u v hu hv
  exact ⟨p, hp, hpc⟩

end FPPCurvature
