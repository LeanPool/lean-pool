/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109PositiveLocus
public import LeanPool.WeightedClockIdentifiability.PartialWeightedObservations

/-! The weighted observation of equation (3) is the same stationary
experiment after positive source-row scaling. The original cycle product
and algebraic-open reference condition transport through this scaling. -/

@[expose] public section

open C109CycleReduction C109IsolatedIncidence C109ControlledOrigin
open C109PhysicalReadout C109PhysicalUniqueness C109PositiveLocus
open CXS6106n.PhysicalTransferExpressions
open CXS6106n.RationalCertificateClearing CXS6106n.SparseDeterminants
open scoped BigOperators

namespace C109WeightedReadout

noncomputable section

variable {n N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Here the gain carried by the original model is the numerator in (3). -/
def effective (x : Model n N E) (W : Fin (N + 1) → ℝ) (hW : ∀ i, 0 < W i) : Model n N E :=
  { x with
      f := fun e ↦ x.f e / W (x.src e)
      r := fun e ↦ x.r e / W (x.dst e)
      gain := x.gain / W 0
      hf := fun e ↦ div_pos (x.hf e) (hW _)
      hr := fun e ↦ div_pos (x.hr e) (hW _)
      hg := div_pos x.hg (hW 0) }

/-- Exact weighted occupation observation on the original graph. -/
def observe (x : Model n N E) (W : Fin (N + 1) → ℝ) (d : Control n → ℝ) : ℝ :=
  CXS6106n.PartialWeightedObservations.reading x.src x.dst x.f x.r W x.gain (lift x.layout.edge d)

omit [DecidableEq E] in
theorem observe_eq_effective (x : Model n N E) (W : Fin (N + 1) → ℝ) (hW : ∀ i, 0 < W i)
    (d : Control n → ℝ) (hd : ∀ i, 0 < 1 + d i) :
    observe x W d = C109PhysicalReadout.observe (effective x W hW) d :=
  CXS6106n.PartialWeightedObservations.reading_eq_effective x.src x.dst x.f x.r
    (lift x.layout.edge d) W x.gain x.hf x.hr hW (selected_positive x.layout.edge d hd) x.connected

private theorem product_endpoints (W : Vertex n → ℝ) :
    W 0 * ∏ i : Path n, W i.succ = W (Fin.last (n + 2)) * ∏ i : Path n, W i.castSucc := by
  rw [← Fin.prod_univ_succ W, mul_comm, ← Fin.prod_univ_castSucc W]

omit [Fintype E] [DecidableEq E] in
/-- The source-row weights telescope around the precise original cycle,
even though the two experiments may use different weights. -/
theorem effective_affinity (x : Model n N E) (W : Fin (N + 1) → ℝ) (hW : ∀ i, 0 < W i) :
    affinityRatio (effective x W hW) = affinityRatio x := by
  let V (i : Vertex n) := W (x.layout.vertex i).succ
  have hs : ∀ i : Path n, x.src (x.layout.edge (path i)) = (x.layout.vertex i.castSucc).succ :=
    fun i ↦ x.layout.source (path i)
  have ht : ∀ i : Path n, x.dst (x.layout.edge (path i)) = (x.layout.vertex i.succ).succ :=
    fun i ↦ x.layout.target (path i)
  have hsc : x.src (x.layout.edge c) = (x.layout.vertex 0).succ := x.layout.source c
  have htc : x.dst (x.layout.edge c) = (x.layout.vertex (Fin.last (n + 2))).succ :=
    x.layout.target c
  change (x.f (x.layout.edge c) / W (x.src (x.layout.edge c)) *
    (∏ i, x.r (x.layout.edge (path i)) / W (x.dst (x.layout.edge (path i))))) /
    ((x.r (x.layout.edge c) / W (x.dst (x.layout.edge c))) *
      ∏ i, x.f (x.layout.edge (path i)) / W (x.src (x.layout.edge (path i)))) = _
  simp only [hsc,htc,hs,ht,Finset.prod_div_distrib]
  have hV : ∀ i, V i ≠ 0 := fun i ↦ ne_of_gt (hW _)
  have hvs : (∏ i : Path n, V i.succ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hV i.succ)
  have hvc : (∏ i : Path n, V i.castSucc) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hV i.castSucc)
  have hfs : (∏ i : Path n, x.f (x.layout.edge (path i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ ↦ ne_of_gt (x.hf _))
  change (x.f (x.layout.edge c) / V 0 *
    ((∏ i, x.r (x.layout.edge (path i))) / ∏ i : Path n, V i.succ)) /
    (x.r (x.layout.edge c) / V (Fin.last (n + 2)) *
      ((∏ i, x.f (x.layout.edge (path i))) / ∏ i : Path n, V i.castSucc)) = affinityRatio x
  rw [div_mul_div_comm, div_mul_div_comm, product_endpoints V]
  unfold affinityRatio
  field_simp [hV, hvc, hfs, ne_of_gt (x.hr (x.layout.edge c))]


/-- The physical rate-coordinate factor used in positive source scaling. -/
def weights (src dst : E → Fin (N + 1)) (W : Fin (N + 1) → ℝ) (q : E × Bool) : ℝ :=
  if q.2 then W (dst q.1) else W (src q.1)

omit [Fintype E] [DecidableEq E] in
theorem weight_pos (src dst : E → Fin (N + 1)) (W : Fin (N + 1) → ℝ)
    (hW : ∀ i, 0 < W i) (q : E × Bool) : 0 < weights src dst W q := by
  rcases q with ⟨e,t⟩
  cases t <;> simp [weights, hW]

/-- Substitute the exact source-row normalization into a rate polynomial. -/
def scaledPolynomial (src dst : E → Fin (N + 1)) (W : Fin (N + 1) → ℝ) :
    Polynomial (E × Bool) →ₐ[ℝ] Polynomial (E × Bool) :=
  MvPolynomial.aeval fun q ↦ MvPolynomial.C (weights src dst W q)⁻¹ * MvPolynomial.X q

omit [Fintype E] [DecidableEq E] in
theorem scaledPolynomial_eval (src dst : E → Fin (N + 1)) (W : Fin (N + 1) → ℝ)
    (z : E × Bool → ℝ) (P : Polynomial (E × Bool)) :
    MvPolynomial.eval z (scaledPolynomial src dst W P) =
      MvPolynomial.eval (fun q ↦ z q / weights src dst W q) P := by
  unfold scaledPolynomial
  unfold MvPolynomial.eval
  rw [MvPolynomial.map_aeval, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_comp_C]
  have he : (fun q ↦ MvPolynomial.eval₂Hom (RingHom.id ℝ) z
      (MvPolynomial.C (weights src dst W q)⁻¹ * MvPolynomial.X q)) =
        fun q ↦ z q / weights src dst W q := by
    funext q
    change MvPolynomial.eval z _ = _
    simp [div_eq_mul_inv, mul_comm]
  rw [he]

omit [Fintype E] [DecidableEq E] in
theorem effective_assignment (x : Model n N E) (W : Fin (N + 1) → ℝ) (hW : ∀ i, 0 < W i) :
    rateAssignment (effective x W hW).f (effective x W hW).r =
      fun q ↦ rateAssignment x.f x.r q / weights x.src x.dst W q := by
  funext ⟨e,t⟩
  cases t <;> rfl

variable {N' : ℕ} {E' : Type*} [Fintype E']

/-- The same finite table of weighted readings identifies the full weighted
response and native affinity on the transformed algebraic chart. -/
theorem weighted_identification (x : Model n N E) (y : Model n N' E')
    (W : Fin (N + 1) → ℝ) (V : Fin (N' + 1) → ℝ) (hW : ∀ i, 0 < W i) (hV : ∀ i, 0 < V i)
    (hg : MvPolynomial.eval (rateAssignment x.f x.r)
      (scaledPolynomial x.src x.dst W (polynomial x.layout)) ≠ 0)
    (h0 : observe x W 0 = observe y V 0)
    (hs : ∀ i d, d = 1 ∨ d = 2 →
      observe x W (singletonIncrement i d) = observe y V (singletonIncrement i d))
    (hp : ∀ i k, i ≠ k → ∀ d, d = 1 ∨ d = 2 →
      observe x W (pairIncrement i k d) = observe y V (pairIncrement i k d)) :
    (∀ d, (∀ i, 0 < 1 + d i) → observe x W d = observe y V d) ∧
      Real.log (affinityRatio x) = Real.log (affinityRatio y) := by
  let x' := effective x W hW
  let y' := effective y V hV
  have hcheck (d : Control n → ℝ) (hd : ∀ i, 0 < 1 + d i) :
      observe x W d = observe y V d ↔
        C109PhysicalReadout.observe x' d = C109PhysicalReadout.observe y' d := by
    rw [observe_eq_effective x W hW d hd, observe_eq_effective y V hV d hd]
  have hobs : Agreement x' y' := by
    refine ⟨(hcheck 0 (by intro i; norm_num)).mp h0, ?_, ?_⟩
    · intro i d hd
      apply (hcheck _ _).mp (hs i d hd)
      intro e
      rcases hd with rfl | rfl <;> simp only [singletonIncrement] <;> split_ifs <;> norm_num
    · intro i k hik d hd
      apply (hcheck _ _).mp (hp i k hik d hd)
      intro e
      rcases hd with rfl | rfl <;> simp only [pairIncrement] <;> split_ifs <;> norm_num
  rw [scaledPolynomial_eval, ← effective_assignment x W hW] at hg
  have hmem : rateAssignment x'.f x'.r ∈ goodSet x'.layout := by
    refine ⟨?_, hg⟩
    intro ⟨e,t⟩
    cases t
    · exact x'.hf e
    · exact x'.hr e
  have hh := identify_on_locus x' y' hmem hobs
  refine ⟨fun d hd ↦ (hcheck d hd).mpr (hh.1 d hd), ?_⟩
  simpa only [x', y', effective_affinity] using hh.2

end

end C109WeightedReadout

end
