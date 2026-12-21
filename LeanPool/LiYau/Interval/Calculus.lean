/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Glue

/-! # Local addition, normal contractions and the chain rule on the interval -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace LiYau.Interval

variable {U : Set X} {f g : X → ℝ}

lemma local_lin (a b : ℝ) (hf : localForm U f) (hg : localForm U g) :
    localForm U (fun x => a*f x + b*g x) := by
  intro x hx
  obtain ⟨V,hv,hxv,h⟩ := hf hx
  obtain ⟨W,hw,hxw,h'⟩ := hg hx
  exact ⟨_,hv.inter hw,⟨hxv,hxw⟩,(h.mono inter_subset_left).lin
    (h'.mono inter_subset_right) a b⟩

theorem slopeD_add (hf : localForm U f) (hg : localForm U g) :
    ∀ᵐ x ∂volume.restrict U, slopeD (fun z => f z + g z) x = slopeD f x + slopeD g x := by
  let P := fun x => slopeD (fun z => f z + g z) x = slopeD f x + slopeD g x
  have H : ∀ x : U, ∃ V : Set X, IsOpen V ∧ x.val ∈ V ∧ ∀ᵐ y ∂volume.restrict V, P y := by
    intro x
    obtain ⟨V,hv,hxv,u,hu⟩ := hf x.property
    obtain ⟨W,hw,hxw,v,hv'⟩ := hg x.property
    have ha : ⇑(form.j u) =ᵐ[volume.restrict (V ∩ W)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hu
    have hb : ⇑(form.j v) =ᵐ[volume.restrict (V ∩ W)] g :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right hv'
    have hc : ⇑(form.j (u+v)) =ᵐ[volume.restrict (V ∩ W)] (fun z => f z + g z) := by
      rw [map_add]
      exact EventuallyEq.trans (ae_restrict_of_ae (Lp.coeFn_add _ _)) (ha.add hb)
    have ho := hv.inter hw
    refine ⟨_,ho,⟨hxv,hxw⟩,?_⟩
    filter_upwards [slopeD_lift ho ha,slopeD_lift ho hb,slopeD_lift ho hc,
      ae_restrict_of_ae (Lp.coeFn_add (grad u) (grad v))] with y a b c e
    unfold P
    rw [a,b,c,map_add,e,Pi.add_apply]
  choose V ho hx hp using H
  obtain ⟨s,hs,he⟩ := TopologicalSpace.isOpen_iUnion_countable V ho
  have hsub : U ⊆ ⋃ x ∈ s, V x := by
    rw [he]
    exact fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx ⟨y,hy⟩⟩
  exact ae_restrict_of_ae_restrict_of_subset hsub
    ((ae_restrict_biUnion_iff V hs P).mpr fun x _ => hp x)

private lemma ac_version (hf : localForm univ f) :
    ∃ p : ℝ → ℝ, AbsolutelyContinuousOnInterval p 0 1 ∧
      (∀ᵐ (x : X) ∂volume, p x = f x) ∧ ∀ᵐ (x : X) ∂volume, deriv p x = slopeD f x := by
  obtain ⟨u,hu⟩ := localForm_lift hf
  obtain ⟨p,hp,he,hd⟩ := representative u
  exact ⟨p,hp,EventuallyEq.trans (EventuallyEq.symm he) hu,
    EventuallyEq.trans hd (slopeD_form hu).symm⟩

theorem gamma_contraction {T : ℝ → ℝ} (hl : LipschitzWith 1 T) (hf : localForm univ f) :
    localForm univ (T ∘ f) ∧ ∀ᵐ x ∂volume, gamma (T ∘ f) x ≤ gamma f x := by
  obtain ⟨u,hu⟩ := localForm_lift hf
  obtain ⟨v,hv,_⟩ := contraction u hl
  have h : localForm univ (T ∘ f) :=
    localForm_iff.mpr ⟨v,EventuallyEq.trans hv (hu.mono fun _ e => congrArg T e)⟩
  obtain ⟨p,hp,he,hd⟩ := ac_version hf
  have hq := hl.comp_absolutelyContinuousOnInterval hp
  have hs := slopeD_patch (p := T ∘ p) isOpen_univ
    (show OnPatch univ (T ∘ f) from by simpa [OnPatch] using localForm_lift h)
    (acContinuous hq) (ae_restrict_of_ae (he.mono fun _ e => congrArg T e))
  rw [Measure.restrict_univ] at hs
  refine ⟨h,?_⟩
  filter_upwards [ac_deriv_ae hp,ac_deriv_ae hq,hd,hs] with x a b c d
  rw [gamma,gamma,d,← c,← sq_abs,← sq_abs (deriv p _)]
  exact pow_le_pow_left₀ (abs_nonneg _) (contraction_deriv hl a b) _

theorem slopeD_chain {Φ Φ' : ℝ → ℝ} {I : Set ℝ} (hi : ∀ z, f z ∈ I)
    (hd : ∀ r ∈ I, HasDerivAt Φ (Φ' r) r) (hc : ContinuousOn Φ' I)
    (h : Continuous f) (hf : localForm univ f) :
    localForm univ (Φ ∘ f) ∧ ∀ᵐ x ∂volume, slopeD (Φ ∘ f) x = Φ' (f x) * slopeD f x := by
  obtain ⟨u,hu⟩ := localForm_lift hf
  obtain ⟨p,hp,he,dp⟩ := representative u
  have eq : (fun x : X => p x) = f := (Continuous.ae_eq_iff_eq volume (acContinuous hp) h).mp
    (EventuallyEq.trans (EventuallyEq.symm he) hu)
  have sub : range f ⊆ I := range_subset_iff.mpr hi
  obtain ⟨C,hC⟩ := (isCompact_range h).exists_bound_of_continuousOn (hc.mono sub)
  have hl : LipschitzOnWith C.toNNReal Φ (range f) :=
    (isPreconnected_range h).convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := Φ')
      (fun z hz => (hd z (sub hz)).hasDerivWithinAt)
      (fun z hz => show ‖Φ' z‖ ≤ (C.toNNReal:ℝ) from (hC z hz).trans (Real.le_coe_toNNReal _))
  have hm : MapsTo p (uIcc 0 1) (range f) := by
    rw [uIcc_of_le zero_le_one]
    exact fun z hz => ⟨⟨z,hz⟩,(congrFun eq ⟨z,hz⟩).symm⟩
  have ha := hl.comp_absolutelyContinuousOnInterval hm hp
  have hlp := bounded_factor (hc.comp_continuous h hi) (grad u)
  have e : ∀ᵐ (x : X) ∂volume, deriv (Φ ∘ p) x = hlp.toLp _ x := by
    filter_upwards [ac_deriv_ae hp,dp,hlp.coeFn_toLp] with x a b c
    have ex : p x = f x := congrFun eq x
    rw [((hd _ (ex.symm ▸ hi x : p x ∈ I)).comp (x:ℝ) a.hasDerivAt).deriv,c,b,ex]
    rfl
  obtain ⟨v,hv,ev⟩ := of_ac ha e
  have hv' : ⇑(form.j v) =ᵐ[volume] (Φ ∘ f) :=
    hv.mono fun x a => a.trans (congrArg Φ (congrFun eq x))
  refine ⟨localForm_iff.mpr ⟨v,hv'⟩,?_⟩
  filter_upwards [slopeD_form hu,slopeD_form hv',hlp.coeFn_toLp] with x a b c
  rw [a,b,ev,c]
  rfl

theorem gamma_chain {Φ Φ' : ℝ → ℝ} {I : Set ℝ} (hi : ∀ z, f z ∈ I)
    (hd : ∀ r ∈ I, HasDerivAt Φ (Φ' r) r) (hc : ContinuousOn Φ' I)
    (h : Continuous f) (hf : localForm univ f) :
    localForm univ (Φ ∘ f) ∧ ∀ᵐ x ∂volume, gamma (Φ ∘ f) x = Φ' (f x)^2 * gamma f x := by
  obtain ⟨hl,he⟩ := slopeD_chain hi hd hc h hf
  refine ⟨hl,?_⟩
  filter_upwards [he] with x hx
  rw [gamma,gamma,hx,mul_pow]

theorem gamma_smul (a : ℝ) (hf : localForm univ f) :
    localForm univ (fun z => a * f z) ∧
      ∀ᵐ z ∂volume, gamma (fun y => a * f y) z = a^2 * gamma f z := by
  obtain ⟨u,hu⟩ := localForm_lift hf
  have he : ⇑(form.j (a • u)) =ᵐ[volume] (fun z => a * f z) := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul a (form.j u),hu] with x h e
    rw [h,Pi.smul_apply,smul_eq_mul,e]
  refine ⟨localForm_iff.mpr ⟨_,he⟩,?_⟩
  filter_upwards [slopeD_form hu,slopeD_form he,Lp.coeFn_smul a (grad u)] with x h e b
  rw [gamma,gamma,h,e,map_smul,b,Pi.smul_apply,smul_eq_mul,mul_pow]

end LiYau.Interval
