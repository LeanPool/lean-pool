/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import LeanPool.LiYau.HilbertRows

/-! # Simultaneous continuous versions of point evaluations -/

@[expose] public section

open TopologicalSpace Set Filter Topology MeasureTheory
namespace LiYau
noncomputable section
variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]

variable (S : E →L[ℝ] Lp ℝ 2 μ) {C : X → ℝ}
omit [CompleteSpace E] in
theorem evaluation_continuous (c : ∀ x, 0 ≤ C x)
    (b : ∀ u, ∀ᵐ x ∂μ, |S u x| ≤ C x * ‖u‖) :
    ∃ ℓ : X → E → ℝ, (∀ x, Continuous (ℓ x)) ∧ ∀ u, ⇑(S u) =ᵐ[μ] fun x => ℓ x u := by
  let d := denseSeq E
  have j (n m : ℕ) : ∀ᵐ x ∂μ, dist (S (d n) x) (S (d m) x) ≤ C x * dist (d n) (d m) := by
    filter_upwards [b (d n-d m),Lp.coeFn_sub (S (d n)) (S (d m))] with x hx hy
    rw [map_sub,hy,Pi.sub_apply] at hx
    rwa [Real.dist_eq,dist_eq_norm]
  have e : ∀ᵐ x ∂μ, ∃ l : E → ℝ, Continuous l ∧ ∀ n, S (d n) x = l (d n) := by
    filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (j n))] with x hx
    let f := fun u => S u x
    have q : LipschitzOnWith ⟨C x,c x⟩ f (range d) := by
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩
      exact hx n m
    obtain ⟨l,a,r⟩ := q.extend_real
    exact ⟨l,a.continuous,fun n => r (mem_range_self n)⟩
  classical
  let P := fun x => ∃ l : E → ℝ, Continuous l ∧ ∀ n, S (d n) x = l (d n)
  let ℓ := fun x => if h : P x then h.choose else (fun _ => (0:ℝ))
  have a (x) : Continuous (ℓ x) := by
    unfold ℓ
    split
    · exact (‹P x›.choose_spec).1
    exact continuous_const
  refine ⟨ℓ,a,?_⟩
  intro u
  obtain ⟨k,i⟩ := dense_seq_limit u
  have inMeasure := tendstoInMeasure_of_tendsto_Lp ((S.continuous.tendsto _).comp i)
  obtain ⟨r, o, t⟩ := inMeasure.exists_seq_tendsto_ae
  filter_upwards [e,t] with x hx hy
  exact tendsto_nhds_unique hy (((a x).tendsto u).comp (i.comp o.tendsto_atTop) |>.congr
    fun n => by
      change ℓ x (d (k (r n))) = S (d (k (r n))) x
      rw [show ℓ x = hx.choose from dite_eq_left hx]
      exact (hx.choose_spec.2 _).symm)

theorem evaluation_rows (c : ∀ x, 0 ≤ C x)
    (b : ∀ u, ∀ᵐ x ∂μ, |S u x| ≤ C x * ‖u‖) :
    ∃ R : X → E, StronglyMeasurable R ∧
      ∀ u, ⇑(S u) =ᵐ[μ] fun x => inner ℝ u (R x) := by
  obtain ⟨ℓ,a,e⟩ := evaluation_continuous S c b
  let d := denseSeq E
  have i (u v) : ∀ᵐ x ∂μ, ℓ x (u+v) = ℓ x u + ℓ x v := by
    filter_upwards [e u,e v,e (u+v),Lp.coeFn_add (S u) (S v)] with x hu hv hw hx
    rw [← hw,map_add,hx,Pi.add_apply,hu,hv]
  have z : ∀ᵐ x ∂μ, ∃ y : E, ∀ u, ℓ x u = inner ℝ u y := by
    filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr fun m => i (d n) (d m))] with x hx
    have r : ∀ u v, ℓ x (u+v) = ℓ x u + ℓ x v :=
      (denseRange_denseSeq E).induction_on₂
        (p := fun u v => ℓ x (u+v) = ℓ x u + ℓ x v)
        (isClosed_eq ((a x).comp (continuous_fst.add continuous_snd))
          (((a x).comp continuous_fst).add ((a x).comp continuous_snd))) hx
    let l : E →+ ℝ := ⟨⟨ℓ x,by linarith [show ℓ x 0 = ℓ x 0 + ℓ x 0 by simpa using r 0 0]⟩,r⟩
    refine ⟨(InnerProductSpace.toDual ℝ E).symm (l.toRealLinearMap (a x)),fun u => ?_⟩
    rw [real_inner_comm,InnerProductSpace.toDual_symm_apply]
    rfl
  classical
  let R := fun x => if h : ∃ y : E, ∀ u, ℓ x u = inner ℝ u y then h.choose else 0
  have j (u) : ⇑(S u) =ᵐ[μ] fun x => inner ℝ u (R x) := by
    filter_upwards [z,e u] with x hx hy
    rw [hy,show R x = hx.choose from dite_eq_left hx,hx.choose_spec u]
  have m : AEStronglyMeasurable R μ :=
    hilbert_aeStronglyMeasurable fun u =>
      (Lp.stronglyMeasurable (S u)).aestronglyMeasurable.congr (j u)
  refine ⟨m.mk R,m.stronglyMeasurable_mk,fun u => ?_⟩
  filter_upwards [j u,m.ae_eq_mk] with x hx hy
  rw [hx,hy]

end
end LiYau
