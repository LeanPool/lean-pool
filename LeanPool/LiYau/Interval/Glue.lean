/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Energy
public import LeanPool.LiYau.Oscillation

/-! # Patching interval form elements by Lipschitz cutoffs -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric

namespace LiYau.Interval

variable {f g : X → ℝ} {U : Set X}

lemma bounded_factor (hf : Continuous f) (w : H) :
    MemLp (fun x => f x * w x) 2 volume := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  apply ((Lp.memLp w).const_mul C).mono (hf.aestronglyMeasurable.mul
    (Lp.memLp w).aestronglyMeasurable)
  apply ae_of_all
  intro x
  rw [Pi.mul_apply,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right ((hC x (mem_univ _)).trans (le_abs_self C)) (norm_nonneg _)

theorem product_lift {u v : F} (hu : ⇑(form.j u) =ᵐ[volume] f)
    (hv : ⇑(form.j v) =ᵐ[volume] g) :
    (∃ w : F, ⇑(form.j w) =ᵐ[volume] (fun x => f x * g x)) ∧
    ∀ᵐ x ∂volume, slopeD (fun z => f z * g z) x =
      f x * slopeD g x + g x * slopeD f x := by
  obtain ⟨p,hp,ep,dp⟩ := representative u
  obtain ⟨q,hq,eq,dq⟩ := representative v
  have hm := (bounded_factor (acContinuous hp) (grad v)).add
    (bounded_factor (acContinuous hq) (grad u))
  have hd : ∀ᵐ (x : X) ∂volume, deriv (fun z => p z * q z) x = hm.toLp _ x := by
    filter_upwards [ac_deriv_ae hp,ac_deriv_ae hq,dp,dq,hm.coeFn_toLp] with x h k a b e
    rw [e,Pi.add_apply, (h.hasDerivAt.mul k.hasDerivAt).deriv (f := fun z => p z * q z),a,b]
    ring
  obtain ⟨w,hw,ew⟩ := of_ac (hp.fun_mul hq) hd
  have he : ⇑(form.j w) =ᵐ[volume] (fun x => f x * g x) := by
    filter_upwards [hw,hu,hv,ep,eq] with x h a b c d
    rw [h,← c,← d,a,b]
  refine ⟨⟨w,he⟩,?_⟩
  filter_upwards [slopeD_form he,slopeD_form hu,slopeD_form hv,hm.coeFn_toLp,ep,eq,hu,hv]
    with x h a b e c d i j
  rw [h,ew,e,Pi.add_apply,a,b,← c,← d,i,j]

private lemma glue {x : X} {r : ℝ} (hr : 0 < r) (ho : IsOpen U)
    (h : OnPatch U f) (h' : OnPatch (ball x (r + r)) f) : OnPatch (ball x r ∪ U) f := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  obtain ⟨c,hc⟩ := lipschitz_lift (cutoff_lip (o := x) (r := r) hr)
  have he : ⇑(form.j (v-u)) =ᵐ[volume] (fun z => form.j v z - form.j u z) := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  obtain ⟨w,hw⟩ := (product_lift hc he).1
  refine ⟨u+w,?_⟩
  unfold Filter.EventuallyEq at hu hv ⊢
  rw [map_add,ae_restrict_iff' (isOpen_ball.union ho).measurableSet]
  rw [ae_restrict_iff' ho.measurableSet] at hu
  rw [ae_restrict_iff' isOpen_ball.measurableSet] at hv
  filter_upwards [hu,hv,hw,Lp.coeFn_add (form.j u) (form.j w)] with y a b e d
  intro hy
  rw [d,Pi.add_apply,e]
  rcases hy with hy|hy
  · rw [cutoff_one hy,b (ball_subset_ball (le_add_of_nonneg_right hr.le) hy)]
    ring
  rw [a hy]
  by_cases hmem : y ∈ ball x (r+r)
  · simp [b hmem]
  have hz : cutoff x r r y = 0 := by
    by_contra hn
    exact hmem (support_cutoff hr hr hn)
  simp [hz]

theorem localForm_lift (hf : localForm univ f) : ∃ u : F, ⇑(form.j u) =ᵐ[volume] f := by
  have hh : ∀ x : X, ∃ r : ℝ, 0 < r ∧ OnPatch (ball x (r+r)) f := by
    intro x
    obtain ⟨U,ho,hx,h⟩ := hf (mem_univ x)
    obtain ⟨r,hr,hs⟩ := isOpen_iff.mp ho x hx
    exact ⟨r/2,half_pos hr,h.mono (by rw [add_halves]; exact hs)⟩
  choose r hr h using hh
  obtain ⟨s,hsub,hs⟩ := isCompact_univ.elim_nhds_subcover (fun x => ball x (r x))
    (fun x _ => ball_mem_nhds x (hr x))
  have H : OnPatch (⋃ x ∈ s, ball x (r x)) f := by
    clear hs hsub
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp [Filter.EventuallyEq]⟩
    | @insert x s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact glue (hr x) (isOpen_biUnion fun _ _ => isOpen_ball) ih (h x)
  obtain ⟨u,hu⟩ := H.mono hs
  exact ⟨u,by simpa using hu⟩

theorem localForm_iff : localForm univ f ↔ ∃ u : F, ⇑(form.j u) =ᵐ[volume] f :=
  ⟨localForm_lift,fun ⟨u,hu⟩ _ hx => ⟨_,isOpen_univ,hx,u,ae_restrict_of_ae hu⟩⟩

end LiYau.Interval
