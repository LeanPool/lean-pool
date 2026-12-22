/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Semigroup
public import LeanPool.LiYau.Form.KernelRows

/-! # Identification with the variational heat semigroup for all L² data -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff
open FormData.IsDirichlet
variable [NeZero N]

theorem compare (p : 2 ≤ N) (h : 0 < t) (a b : H N d)
    (e : ⇑b =ᵐ[μ N d] f) (l : LipschitzWith K f) :
    ‖(applyRow_mem p h a).toLp _ - b‖ ≤ ‖(dirichlet N d).heat t a - b‖ := by
  let c := (dirichlet N d).heat t a
  let w := (applyRow_mem p h a).toLp _
  rw [← eNorm_le_iff_norm_le,Lp.eNorm_def]
  apply Lp.eLpNorm_le_of_ae_tendsto
    (u := 𝓝[>] (0:ℝ)) (f := fun s => applyRow s (c-b)) _
    (fun s => (applyRow_meas s _).aestronglyMeasurable) (Lp.memLp _).aestronglyMeasurable
  · filter_upwards [Lp.coeFn_sub w b,(applyRow_mem p h a).coeFn_toLp,e] with x hx hw he
    change w x = applyRow t a x at hw
    change Tendsto _ _ (𝓝 ((w-b) x))
    rw [hx,Pi.sub_apply,hw,he]
    apply ((row_limit p h a x).sub (initial p e l x)).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [row_pair hs,row_pair hs,row_pair hs,inner_sub_right]
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact applyRow_bound p hs (c-b)

theorem represents (p : 2 ≤ N) (h : 0 < t) (a : H N d) :
    ⇑((dirichlet N d).heat t a) =ᵐ[μ N d] applyRow t a := by
  let c := (dirichlet N d).heat t a
  let w := (applyRow_mem p h a).toLp _
  have E (u : Space N d) : ‖w - (form N d).j u‖ ≤ ‖c - (form N d).j u‖ := by
    obtain ⟨v,m,l⟩ := seq u
    have y := ((form N d).j.continuous.tendsto u).comp l
    apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub y).norm)
      ((tendsto_const_nhds.sub y).norm)
    filter_upwards with n
    obtain ⟨f,⟨K,b⟩,_,e,_⟩ := m n
    exact compare p h a ((form N d).j (v n)) e b
  have B : ‖w-c‖ ≤ ‖c-c‖ := by
    refine closure_minimal ?_ (isClosed_le (continuous_const.sub continuous_id).norm
      (continuous_const.sub continuous_id).norm) ((dense N d) c)
    rintro _ ⟨u,rfl⟩
    exact E u
  have j : c = w := (sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using B : ‖w-c‖ ≤ 0))).symm
  change ⇑c =ᵐ[μ N d] _
  rw [j]
  exact (applyRow_mem p h a).coeFn_toLp

theorem isKernel (d : ℕ) (p : 2 ≤ N) : (dirichlet N d).Kernel heat :=
  ⟨fun _ h => heat_pos p h,fun t _ => heat_symm t,fun t _ => heat_cont t,
    fun _ a _ b => ck p a b,fun _ h => represents p h⟩

end
end LiYau.Book
