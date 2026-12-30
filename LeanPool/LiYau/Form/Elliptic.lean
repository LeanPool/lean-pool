/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Weak
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Local iterates of the weak Laplacian

The elliptic issue is continuity of the first component alone. No uniform
estimate, time regularity or heat comparison is included in this condition.
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] (D : FormData μ F) (O : Set X)

/-- Successive weak Laplacians in the local form domain, represented on O. -/
def chains : Submodule ℝ (ℕ → F) where
  carrier := {a | ∀ k : ℕ, ∀ φ, D.Test O φ →
    D.mass φ (a (k+1)) + D.energy (a k) φ = 0}
  zero_mem' := by intro k φ _; simp
  add_mem' := by
    intro a b ha hb k φ hφ
    change D.mass φ (a (k+1)+b (k+1)) + D.energy.flip φ (a k+b k) = 0
    rw [map_add,map_add]; simp only [ContinuousLinearMap.flip_apply]
    linarith [ha k φ hφ,hb k φ hφ]
  smul_mem' := by
    intro c a ha k φ hφ
    change D.mass φ (c • a (k+1)) + D.energy.flip φ (c • a k) = 0
    rw [map_smul,map_smul,← smul_add,ContinuousLinearMap.flip_apply,ha k φ hφ,smul_zero]

lemma closed_chains : IsClosed (D.chains O : Set (ℕ → F)) := by
  change IsClosed {a : ℕ → F | ∀ k : ℕ, ∀ φ, D.Test O φ →
    D.mass φ (a (k+1)) + D.energy (a k) φ = 0}
  simp only [ofPred_forall]
  exact isClosed_iInter fun k => isClosed_iInter fun φ => isClosed_iInter fun _ =>
    isClosed_eq (by fun_prop) continuous_const

/-- Spatial regularity question for all balls. -/
def EllipticContinuity : Prop :=
  ∀ z : X, ∀ R : ℝ, 0 < R → ∀ a ∈ D.chains (ball z R),
    ∃ v : X → ℝ, ContinuousOn v (ball z R) ∧
      ⇑(D.j (a 0)) =ᵐ[μ.restrict (ball z R)] v

variable {D O} [μ.IsOpenPosMeasure] {E : (ℕ → F) → X → ℝ}
  (ho : IsOpen O)
  (he : ∀ a ∈ D.chains O, ContinuousOn (E a) O ∧ ⇑(D.j (a 0)) =ᵐ[μ.restrict O] E a)

include ho he

lemma chain_affine {a b d : ℕ → F} (ha : a ∈ D.chains O) (hb : b ∈ D.chains O)
    (hd : d ∈ D.chains O) (c : ℝ) {x : X} (hx : x ∈ O) :
    E (d + c • (a-b)) x = E d x + c * (E a x - E b x) := by
  have hh := he _ ((D.chains O).add_mem hd ((D.chains O).smul_mem c ((D.chains O).sub_mem ha hb)))
  refine Measure.eqOn_of_ae_eq (μ := μ) ?_ hh.1
    ((he d hd).1.add (continuousOn_const.mul ((he a ha).1.sub (he b hb).1)))
    (by rw [ho.interior_eq]; exact subset_closure) hx
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,map_add,map_smul,map_sub] at hh
  filter_upwards [hh.2,(he a ha).2,(he b hb).2,(he d hd).2,
    ae_restrict_of_ae (Lp.coeFn_add (D.j (d 0)) (c • (D.j (a 0) - D.j (b 0)))),
    ae_restrict_of_ae (Lp.coeFn_smul c (D.j (a 0) - D.j (b 0))),
    ae_restrict_of_ae (Lp.coeFn_sub (D.j (a 0)) (D.j (b 0)))] with y h h₁ h₂ h₃ h₄ h₅ h₆
  rw [← h,h₄,Pi.add_apply,h₅,Pi.smul_apply,h₆,Pi.sub_apply,h₁,h₂,h₃,smul_eq_mul]
  rfl

variable [BorelSpace X] [ProperSpace X] [CompleteSpace F]

omit ho [ProperSpace X] in
/-- Baire gives a bound on a neighborhood of some chain. -/
lemma chain_bound {V : Set X} (hv : IsOpen V) (hk : IsCompact (closure V))
    (hs : closure V ⊆ O) :
    ∃ n : ℕ, ∃ d : D.chains O, ∀ᶠ a : D.chains O in 𝓝 d, ∀ x ∈ V, |E a x| ≤ n := by
  let S := D.chains O
  have : IsClosed (S : Set (ℕ → F)) := D.closed_chains O
  have : TopologicalSpace.IsCompletelyMetrizableSpace S := this.isCompletelyMetrizableSpace
  let B := fun n : ℕ => {a : S | ∀ x ∈ V, |E a x| ≤ n}
  have closed (n : ℕ) : IsClosed (B n) := by
    apply IsSeqClosed.isClosed
    intro f a hf ht
    have hj : Tendsto (fun i => D.j ((f i).val 0)) atTop (𝓝 (D.j (a.val 0))) :=
      (D.j.continuous.tendsto _).comp ((continuous_apply 0).continuousAt.tendsto.comp
        (continuous_subtypeVal.continuousAt.tendsto.comp ht))
    obtain ⟨p,_,hp⟩ := (tendstoInMeasure_of_tendsto_Lp hj).exists_seq_tendsto_ae
    have sub := subset_closure.trans hs
    have hle : ∀ᵐ x ∂μ.restrict V, |E a x| ≤ n := by
      filter_upwards [ae_restrict_of_ae hp,ae_restrict_mem hv.measurableSet,
        ae_restrict_of_ae_restrict_of_subset sub (he a a.property).2,
        ae_all_iff.mpr (fun i : ℕ => ae_restrict_of_ae_restrict_of_subset sub
          (he (f i) (f i).property).2)] with x hx hxv ha h
      rw [← ha]
      exact le_of_tendsto hx.abs (Eventually.of_forall fun i => by
        change |D.j ((f (p i)).val 0) x| ≤ _
        rw [h (p i)]
        exact hf (p i) x hxv)
    have hc := ((he a a.property).1.mono sub).abs
    have eq := Measure.eqOn_of_ae_eq (hle.mono fun _ h => min_eq_left h) (hc.inf continuousOn_const)
      hc (by rw [hv.interior_eq]; exact subset_closure)
    exact fun x hx => min_eq_left_iff.mp (eq hx)
  have cover : ⋃ n, B n = univ := by
    apply eq_univ_of_forall
    intro a
    obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn ((he a a.property).1.mono hs)
    obtain ⟨n,hn⟩ := exists_nat_gt M
    exact mem_iUnion.mpr ⟨n,fun x hx => (hM x (subset_closure hx)).trans hn.le⟩
  obtain ⟨n,d,hd⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  exact ⟨n,d,mem_interior_iff_mem_nhds.mp hd⟩

/-- Product convergence of the Laplacians implies locally uniform
convergence of the continuous versions, hence joint continuity. -/
theorem chain_tendsto {ι : Type*} {l : Filter ι} {a : ι → ℕ → F} {b : ℕ → F}
    (ha : ∀ᶠ i in l, a i ∈ D.chains O) (hb : b ∈ D.chains O)
    (ht : Tendsto a l (𝓝 b)) {y : ι → X} {x : X} (hx : x ∈ O) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => E (a i) (y i)) l (𝓝 (E b x)) := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho x hx
  have hk := (isCompact_closedBall x (r/2)).of_isClosed_subset isClosed_closure
    closure_ball_subset_closedBall
  obtain ⟨n,d,hd⟩ := chain_bound he isOpen_ball hk
    (closure_ball_subset_closedBall.trans ((closedBall_subset_ball (half_lt_self hr)).trans hs))
  have hd' := mem_of_mem_nhds hd
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let c := (4*n+1 : ℝ)/ε
  have hc : 0 < c := by unfold c; positivity
  have hlim : Tendsto (fun i => d.val + c • (a i - b)) l (𝓝 d.val) := by
    simpa using (tendsto_const_nhds (x := d.val)).add
      ((ht.sub (tendsto_const_nhds (x := b))).const_smul c)
  rw [nhds_subtype_eq_comap] at hd
  obtain ⟨W,hw,hw'⟩ := mem_comap.mp hd
  have hcont := ((he b hb).1.continuousAt (ho.mem_nhds hx)).tendsto.comp hy
  filter_upwards [ha,hy (ball_mem_nhds x (half_pos hr)),hlim hw,
    (Metric.tendsto_nhds.mp hcont) (ε/2) (half_pos hε)] with i hi hiy hiw hsmall
  have hio := hs (ball_subset_ball (half_le_self hr.le) hiy)
  have hmem := (D.chains O).add_mem d.property
    ((D.chains O).smul_mem c ((D.chains O).sub_mem hi hb))
  have h₁ := hw' (show (⟨_,hmem⟩ : D.chains O) ∈ Subtype.val ⁻¹' W from hiw) (y i) hiy
  have h₂ := hd' (y i) hiy
  change |E (d.val + c • (a i - b)) (y i)| ≤ (n:ℝ) at h₁
  rw [chain_affine ho he hi hb d.property c hio, abs_le] at h₁
  rw [abs_le] at h₂
  have hc' : c * (ε/2) = 2*n+1/2 := by unfold c; field_simp; ring
  apply lt_of_le_of_lt (dist_triangle _ (E b (y i)) _)
  have hdist : dist (E (a i) (y i)) (E b (y i)) < ε/2 := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> apply lt_of_mul_lt_mul_left _ hc.le <;> linarith
  exact (add_lt_add hdist hsmall).trans_eq (add_halves ε)

end LiYau.FormData
