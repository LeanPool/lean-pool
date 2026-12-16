/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ApCells.Defs
public import LeanPool.FPPFluctuations.Lattice.BK.Defs
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency
import LeanPool.FPPFluctuations.Lattice.BK
public import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationRestricted
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanSkeleton
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! First-hit cuts in the aperture coordinates and finite-edge certificates for cheap paths. -/

public section

namespace FPPLattice

open CurvatureVariance
open scoped NNReal BigOperators

private theorem apLarge_adj_coords (μ : PtNorm 1) (c : ApertureChart) {x y : Vertex 1}
    (h : (latticeGraph 1).Adj x y) :
    |(c.coords μ y - c.coords μ x).1| ≤ 1 / c.length ∧
    |(c.coords μ y - c.coords μ x).2| ≤ max 1 |c.slope| / c.width μ := by
  have hxy := (latticeGraph_adj_iff y x).mp h.symm
  have hsum : |(y.1 : ℝ) - x.1| + |(vtxY y : ℝ) - vtxY x| = 1 := by exact_mod_cast hxy
  change |(y.1 : ℝ) / c.length - (x.1 : ℝ) / c.length| ≤ _ ∧
    |((vtxY y : ℝ) - c.slope * y.1) / c.width μ -
      ((vtxY x : ℝ) - c.slope * x.1) / c.width μ| ≤ _
  rw [← sub_div, abs_div, abs_of_pos c.length_pos, ← sub_div, abs_div,
    abs_of_pos (c.width_pos μ)]
  constructor
  · exact div_le_div_of_nonneg_right (by linarith only [hsum, abs_nonneg ((vtxY y : ℝ) - vtxY x)])
      c.length_pos.le
  · apply div_le_div_of_nonneg_right _ (c.width_pos μ).le
    rw [show (vtxY y : ℝ) - c.slope * y.1 - ((vtxY x : ℝ) - c.slope * x.1) =
        ((vtxY y : ℝ) - vtxY x) - c.slope * ((y.1 : ℝ) - x.1) by ring]
    calc
      _ ≤ |(vtxY y : ℝ) - vtxY x| + |c.slope| * |(y.1 : ℝ) - x.1| := by
        simpa only [sub_eq_add_neg, abs_neg, abs_mul] using abs_add_le
          ((vtxY y : ℝ) - vtxY x) (-(c.slope * ((y.1 : ℝ) - x.1)))
      _ ≤ max 1 |c.slope| * |(vtxY y : ℝ) - vtxY x| +
          max 1 |c.slope| * |(y.1 : ℝ) - x.1| := by
        nth_rw 1 [← one_mul (|(vtxY y : ℝ) - vtxY x|)]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      _ = _ := by rw [← mul_add, add_comm |(vtxY y : ℝ) - vtxY x|, hsum, mul_one]

private def apLargeCutStep (μ : PtNorm 1) (c : ApertureChart) (S R : ℝ) {x y : Vertex 1}
    (γ : (latticeGraph 1).Walk x y) (a b : ℕ) : Prop :=
  let dz := fun k => c.coords μ (γ.getVert k) - c.coords μ (γ.getVert a)
  (∀ k : ℕ, a ≤ k → k < b → |(dz k).1| < S ∧ |(dz k).2| < R) ∧
    (b = γ.length ∨ S ≤ |(dz b).1| ∨ R ≤ |(dz b).2|) ∧
    |(dz b).1| ≤ S + 1 / c.length ∧
    |(dz b).2| ≤ R + max 1 |c.slope| / c.width μ

private theorem apLarge_exists_next_cut (μ : PtNorm 1) (c : ApertureChart) {S R : ℝ}
    (hS : 0 < S) (hR : 0 < R) {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y)
    {a : ℕ} (ha : a < γ.length) :
    ∃ b, a < b ∧ b ≤ γ.length ∧ apLargeCutStep μ c S R γ a b := by
  classical
  let z := fun k => c.coords μ (γ.getVert k)
  let hit := fun k => k = γ.length ∨ S ≤ |(z k - z a).1| ∨ R ≤ |(z k - z a).2|
  have hex : ∃ k, a < k ∧ hit k := ⟨γ.length, ha, Or.inl rfl⟩
  let b := Nat.find hex
  have hb : a < b ∧ hit b := Nat.find_spec hex
  have hlen : b ≤ γ.length := Nat.find_min' hex ⟨ha, Or.inl rfl⟩
  have hbefore (k : ℕ) (hak : a ≤ k) (hkb : k < b) :
      |(z k - z a).1| < S ∧ |(z k - z a).2| < R := by
    rcases hak.eq_or_lt with rfl | hak
    · simpa only [sub_self, Prod.fst_zero, Prod.snd_zero, abs_zero] using And.intro hS hR
    · have hnot : ¬ hit k := fun hk => Nat.find_min hex hkb ⟨hak, hk⟩
      exact ⟨lt_of_not_ge (fun hk => hnot (Or.inr (Or.inl hk))),
        lt_of_not_ge (fun hk => hnot (Or.inr (Or.inr hk)))⟩
  let k := b - 1
  have hk : k + 1 = b := by dsimp [k]; omega
  have hkb : k < b := by omega
  have hp := hbefore k (by omega) hkb
  have he := apLarge_adj_coords μ c (γ.adj_getVert_succ (hkb.trans_le hlen))
  change |(z (k + 1) - z k).1| ≤ _ ∧ |(z (k + 1) - z k).2| ≤ _ at he
  rw [hk] at he
  refine ⟨b, hb.1, hlen, hbefore, hb.2, ?_, ?_⟩
  · exact (abs_sub_le (z b).1 (z k).1 (z a).1).trans (add_le_add he.1 hp.1.le) |>.trans_eq
      (add_comm _ _)
  · exact (abs_sub_le (z b).2 (z k).2 (z a).2).trans (add_le_add he.2 hp.2.le) |>.trans_eq
      (add_comm _ _)

private theorem apLarge_exists_cuts_from (μ : PtNorm 1) (c : ApertureChart) {S R : ℝ}
    (hS : 0 < S) (hR : 0 < R) {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y)
    (cap : ℕ) (a : ℕ) (ha : a ≤ γ.length) :
    ∃ m ≤ cap, ∃ cut : Fin (m + 1) → ℕ, StrictMono cut ∧ cut 0 = a ∧
      cut (Fin.last m) ≤ γ.length ∧ (m = cap ∨ cut (Fin.last m) = γ.length) ∧
      ∀ i : Fin m, apLargeCutStep μ c S R γ (cut i.castSucc) (cut i.succ) := by
  induction cap generalizing a with
  | zero =>
    refine ⟨0, le_rfl, fun _ => a, ?_, rfl, ha, Or.inl rfl, Fin.elim0⟩
    exact Fin.strictMono_iff_lt_succ.mpr Fin.elim0
  | succ cap ih =>
    rcases ha.eq_or_lt with he | ha
    · refine ⟨0, Nat.zero_le _, fun _ => a, ?_, rfl, he.le, Or.inr he, Fin.elim0⟩
      exact Fin.strictMono_iff_lt_succ.mpr Fin.elim0
    · obtain ⟨b, hab, hb, hstep⟩ := apLarge_exists_next_cut μ c hS hR γ ha
      obtain ⟨m, hm, cut, hmono, hzero, hlast, hstop, hsteps⟩ := ih b hb
      refine ⟨m + 1, Nat.succ_le_succ hm, Fin.cons a cut, ?_, Fin.cons_zero _ _, ?_, ?_, ?_⟩
      · apply Fin.strictMono_iff_lt_succ.mpr
        exact Fin.cases (by simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
          hzero] using hab)
          (fun i => by
            simpa only [Fin.castSucc_succ, Fin.cons_succ] using
              (hmono (Fin.castSucc_lt_succ (i := i))))
      · simpa only [← Fin.succ_last, Fin.cons_succ] using hlast
      · simpa only [← Fin.succ_last, Fin.cons_succ, Nat.succ_inj] using hstop
      · exact Fin.cases (by simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
        hzero] using hstep)
          (fun i => by simpa only [Fin.castSucc_succ, Fin.cons_succ] using hsteps i)

/-- First-hit cut interface. The final index is the endpoint unless the budget is exhausted.
The strict condition is on each intervening vertex, including for a short final piece. -/
theorem exists_aperture_cuts (μ : PtNorm 1) (c : ApertureChart) (S R : ℝ)
    (hS : 0 < S) (hR : 0 < R) (cap : ℕ) {x y : Vertex 1}
    (γ : (latticeGraph 1).Walk x y) :
    ∃ m ≤ cap, ∃ cut : Fin (m + 1) → ℕ, StrictMono cut ∧ cut 0 = 0 ∧
      cut (Fin.last m) ≤ γ.length ∧ (m = cap ∨ cut (Fin.last m) = γ.length) ∧
      ∀ i : Fin m,
        let a := cut i.castSucc
        let b := cut i.succ
        let dz := fun k => c.coords μ (γ.getVert k) - c.coords μ (γ.getVert a)
        (∀ k : ℕ, a ≤ k → k < b → |(dz k).1| < S ∧ |(dz k).2| < R) ∧
        (b = γ.length ∨ S ≤ |(dz b).1| ∨ R ≤ |(dz b).2|) ∧
        |(dz b).1| ≤ S + 1 / c.length ∧
        |(dz b).2| ≤ R + max 1 |c.slope| / c.width μ :=
  apLarge_exists_cuts_from μ c hS hR γ cap 0 (Nat.zero_le _)

open CurvatureVariance.Infra.FPP

private theorem apLarge_mem_walkEdgeFinset {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    (e : Edge 1) : e ∈ walkEdgeFinset p ↔ (e : Sym2 (Vertex 1)) ∈ p.edges := by
  classical
  simp only [walkEdgeFinset, SimpleGraph.Walk.edges, List.mem_toFinset, List.mem_map,
    Subtype.ext_iff]

/-- BK lower-tail event with endpoint cells and endpoint-dependent thresholds. -/
@[expose] noncomputable def apertureCheapWitness (X Y : Set (Vertex 1))
    (B : Vertex 1 → Vertex 1 → ℝ) : Set (Finset (Edge 1) × ℝ) :=
  {w | ∃ x ∈ X, ∃ y ∈ Y, ∃ γ : (latticeGraph 1).Walk x y,
    γ.IsPath ∧ (∀ e : Edge 1, e ∈ w.1 ↔ (e : Sym2 (Vertex 1)) ∈ γ.edges) ∧ w.2 = B x y}

theorem apertureCheapWitness_eq (X Y : Set (Vertex 1)) (B : Vertex 1 → Vertex 1 → ℝ) :
    witnessEvent (apertureCheapWitness X Y B) =
      {ω | ∃ x ∈ X, ∃ y ∈ Y, (passageTime ω x y : ℝ) < B x y} := by
  ext ω
  constructor
  · rintro ⟨w, ⟨x, hx, y, hy, p, hp, he, hB⟩, hw⟩
    have hset : w.1 = walkEdgeFinset p :=
      Finset.ext fun e => (he e).trans (apLarge_mem_walkEdgeFinset p e).symm
    rw [hset, hB, ← walkCost_eq_sum_walkEdgeFinset ω p hp] at hw
    exact ⟨x, hx, y, hy, lt_of_le_of_lt (by exact_mod_cast passageTime_le_walkCost ω p) hw⟩
  · rintro ⟨x, hx, y, hy, hc⟩
    classical
    let ε := Real.toNNReal (B x y - (passageTime ω x y : ℝ))
    have hε : 0 < B x y - (passageTime ω x y : ℝ) := sub_pos.mpr hc
    have he : 0 < ε := Real.toNNReal_pos.mpr hε
    obtain ⟨p, hp⟩ := exists_walkCost_lt ω x y he
    let q : (latticeGraph 1).Walk x y := p.toPath
    have hq : q.IsPath := p.toPath.property
    have hp' : (walkCost ω q : ℝ) <
        (passageTime ω x y : ℝ) + (ε : ℝ) := by
      exact_mod_cast (walkCost_toPath_le ω p).trans_lt hp
    rw [Real.coe_toNNReal _ hε.le, add_sub_cancel] at hp'
    exact ⟨(walkEdgeFinset q, B x y),
      ⟨x, hx, y, hy, q, hq, apLarge_mem_walkEdgeFinset q, rfl⟩,
      (walkCost_eq_sum_walkEdgeFinset ω q hq) ▸ hp'⟩


/-- The subwalk between two specified indices of the original walk. -/
def apertureWalkPiece {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    (a b : ℕ) (hab : a ≤ b) : (latticeGraph 1).Walk (p.getVert a) (p.getVert b) :=
  ((p.drop a).take (b - a)).copy rfl (by rw [p.drop_getVert, Nat.add_sub_of_le hab])

theorem apertureWalkPiece_isPath {x y : Vertex 1} {p : (latticeGraph 1).Walk x y}
    (hp : p.IsPath) {a b : ℕ} (hab : a ≤ b) : (apertureWalkPiece p a b hab).IsPath := by
  simpa only [apertureWalkPiece, SimpleGraph.Walk.isPath_copy] using (hp.drop a).take (b - a)

theorem apertureWalkPiece_cost_add {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    (ω : Config 1) {a b : ℕ} (hab : a ≤ b) :
    (walkCost ω (apertureWalkPiece p a b hab) : ℝ) + walkCost ω (p.drop b) =
      walkCost ω (p.drop a) := by
  have he : a + (b - a) = b := Nat.add_sub_of_le hab
  have h := walkCost_take_add_drop ω (p.drop a) (b - a)
  have he' := p.drop_add_eq a (b - a)
  have hd : walkCost ω (p.drop (a + (b - a))) = walkCost ω ((p.drop a).drop (b - a)) := by
    rw [he', CurvatureVariance.Infra.Geodesics.walkCost_copy]
  rw [he] at hd
  unfold apertureWalkPiece
  rw [CurvatureVariance.Infra.Geodesics.walkCost_copy, hd]
  exact_mod_cast h

theorem apertureWalkPiece_disjoint {x y : Vertex 1} {p : (latticeGraph 1).Walk x y}
    (hp : p.IsPath) {a b d e : ℕ} (hab : a ≤ b) (hbd : b ≤ d) (hde : d ≤ e) :
    List.Disjoint (apertureWalkPiece p a b hab).edges (apertureWalkPiece p d e hde).edges := by
  simp only [apertureWalkPiece, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_take,
    SimpleGraph.Walk.edges_drop]
  have h := hp.isTrail.edges_nodup
  have hsplit : ((p.edges.drop a).take (b - a) ++ (p.edges.drop a).drop (b - a)).Nodup := by
    rw [List.take_append_drop]
    exact h.sublist (List.drop_sublist _ _)
  have he : (p.edges.drop a).drop (b - a) = p.edges.drop b := by
    rw [List.drop_drop, Nat.add_sub_of_le hab]
  have he' : (p.edges.drop b).drop (d - b) = p.edges.drop d := by
    rw [List.drop_drop, Nat.add_sub_of_le hbd]
  rw [he] at hsplit
  rw [← he']
  intro f hf hg
  exact hsplit.disjoint hf ((List.drop_sublist _ _).subset ((List.take_sublist _ _).subset hg))

open MeasureTheory Set

/-- BK applied only to the indices on which a threshold test is imposed. -/
theorem measure_aperture_disjoint_pieces_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) {m : ℕ} (I : Fin m → Prop)
    [DecidablePred I] (X Y : Fin m → Set (Vertex 1)) (B : Fin m → Vertex 1 → Vertex 1 → ℝ) :
    P {ω | ∃ w : Fin m → Finset (Edge 1) × ℝ,
      Pairwise (fun i j => Disjoint (w i).1 (w j).1) ∧
        ∀ i, I i → w i ∈ apertureCheapWitness (X i) (Y i) (B i) ∧
          ∑ e ∈ (w i).1, (ω e : ℝ) < (w i).2} ≤
      ∏ i, if I i then P {ω | ∃ x ∈ X i, ∃ y ∈ Y i, (passageTime ω x y : ℝ) < B i x y}
        else 1 := by
  classical
  let f := Fintype.equivFin {i // I i}
  let idx := fun j => (f.symm j).val
  let W := fun i => apertureCheapWitness (X i) (Y i) (B i)
  have hinj : Function.Injective idx := Subtype.val_injective.comp f.symm.injective
  calc
    _ ≤ P (disjointWitnessEvent (W ∘ idx)) := by
      apply measure_mono
      rintro ω ⟨w, hw, hcheap⟩
      exact ⟨w ∘ idx, fun j => (hcheap _ (f.symm j).property).1,
        fun i j hij => hw (fun h => hij (hinj h)),
        fun j => (hcheap _ (f.symm j).property).2⟩
    _ ≤ ∏ j, P (witnessEvent (W (idx j))) := measure_disjointWitnessEvent_le hP _
    _ = _ := by
      let g := fun i => P {ω | ∃ x ∈ X i, ∃ y ∈ Y i, (passageTime ω x y : ℝ) < B i x y}
      simp only [W, apertureCheapWitness_eq]
      change (∏ j, g (idx j)) = _
      rw [Fintype.prod_equiv f.symm _ (fun i => g i.val) (fun _ => rfl),
        ← Finset.prod_subtype (Finset.univ.filter I) (by simp) g, Finset.prod_filter]

/-- Every self-avoiding piece gives the certificate for its own endpoint threshold. -/
theorem apertureCheapWitness_of_path {x y : Vertex 1} {X Y : Set (Vertex 1)}
    {B : Vertex 1 → Vertex 1 → ℝ} (p : (latticeGraph 1).Walk x y)
    (hp : p.IsPath) (hx : x ∈ X) (hy : y ∈ Y) :
    (walkEdgeFinset p, B x y) ∈ apertureCheapWitness X Y B :=
  ⟨x, hx, y, hy, p, hp, apLarge_mem_walkEdgeFinset p, rfl⟩

theorem apertureWalkPiece_disjoint_finset {x y : Vertex 1} {p : (latticeGraph 1).Walk x y}
    (hp : p.IsPath) {a b d e : ℕ} (hab : a ≤ b) (hbd : b ≤ d) (hde : d ≤ e) :
    Disjoint (walkEdgeFinset (apertureWalkPiece p a b hab))
      (walkEdgeFinset (apertureWalkPiece p d e hde)) := by
  rw [Finset.disjoint_left]
  intro f ha hd
  exact apertureWalkPiece_disjoint hp hab hbd hde
    ((apLarge_mem_walkEdgeFinset _ _).mp ha) ((apLarge_mem_walkEdgeFinset _ _).mp hd)

end FPPLattice
