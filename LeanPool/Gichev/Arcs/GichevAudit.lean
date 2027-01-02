/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Gichev.Smooth
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Counting unoriented tangents to smooth nodal arcs
-/

@[expose] public section

open Filter Topology Real
open scoped ContDiff
namespace ForgetDB.Harmonics.Signed.Gichev
noncomputable section

/-- Tangent lines of all regular smooth curves through a real nodal point.
This definition makes no choice of polar coordinates or vanishing order. -/
def nodalLines (f : Form) (z : Sphere) : Set (Submodule ℝ Space) :=
  {L | ∃ γ : ℝ → Sphere, ∃ v : Space,
    γ 0 = z ∧ v ≠ 0 ∧ HasDerivAt (fun t => (γ t).val) v 0 ∧
    (∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (fun t => (γ t).val) s ∧ value f (γ s) = 0) ∧
    L = ℝ ∙ v}

private theorem offLine {u v : Space} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ℝ ∙ u ≠ ℝ ∙ v) :
    ‖v‖^2 • u ≠ inner ℝ v u • v := by
  intro he
  have hn : ‖v‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
  have he' : u = ((‖v‖^2)⁻¹ * inner ℝ v u) • v := by
    rw [mul_smul, ← he, inv_smul_smul₀ hn]
  have hc : (‖v‖ ^ 2)⁻¹ * inner ℝ v u ≠ 0 := by
    intro hz; rw [hz, zero_smul] at he'; exact hu he'
  apply h
  rw [he', Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]

private theorem different_secants {u v z : Space} {a b : ℝ → Space}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : ℝ ∙ u ≠ ℝ ∙ v)
    (ha : HasDerivAt a u 0) (hb : HasDerivAt b v 0)
    (ha0 : a 0 = z) (hb0 : b 0 = z)
    {r : ℝ → ℝ} (hr : Tendsto r (𝓝[≠] 0) (𝓝[≠] 0)) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), a s ≠ b (r s) := by
  have ha' := hasDerivAt_iff_tendsto_slope.mp ha
  have hb' := (hasDerivAt_iff_tendsto_slope.mp hb).comp hr
  have he := (hb'.norm.pow 2).smul ha'
  have he' := (hb'.inner (𝕜 := ℝ) ha').smul hb'
  filter_upwards [(he.sub he').eventually_ne (sub_ne_zero.mpr (offLine hu hv h)),
    hr.eventually self_mem_nhdsWithin] with s hne hrs heq
  have hnr : r s ≠ 0 := hrs
  apply hne
  apply sub_eq_zero.mpr
  change ‖_root_.slope b 0 (r s)‖^2 • _root_.slope a 0 s = inner ℝ (_root_.slope b 0
    (r s)) (_root_.slope a 0 s) • _root_.slope b 0 (r s)
  have e : _root_.slope a 0 s = (s⁻¹ * r s) • _root_.slope b 0 (r s) := by
    rw [slope_def_module, slope_def_module, ha0, hb0, heq, sub_zero, sub_zero,
      mul_smul, smul_inv_smul₀ hnr]
  rw [e, inner_smul_right, real_inner_self_eq_norm_sq, smul_comm, ← mul_smul]

private theorem on_sphere (z : Sphere) : ‖z.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using z.property

private def rad (z w : Sphere) := arccos (inner ℝ z.val w.val)

private theorem at_radius (z w : Sphere) : inner ℝ z.val w.val = cos (rad z w) := by
  have hh := abs_real_inner_le_norm z.val w.val
  rw [on_sphere, on_sphere, one_mul] at hh
  exact (cos_arccos (abs_le.mp hh).1 (abs_le.mp hh).2).symm

private theorem to_radius {z : Sphere} {γ : ℝ → Sphere} {v : Space}
    (hγ : γ 0 = z) (hv : v ≠ 0) (hd : HasDerivAt (fun t => (γ t).val) v 0) :
    Tendsto (fun s => rad z (γ s)) (𝓝[≠] (0 : ℝ)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : ContinuousAt (fun s => rad z (γ s)) 0 :=
      continuous_arccos.continuousAt.comp (continuousAt_const.inner hd.continuousAt)
    have h₀ : rad z (γ 0) = 0 := by
      rw [hγ, rad, real_inner_self_eq_norm_sq, on_sphere, one_pow, arccos_one]
    exact (show Tendsto (fun s => rad z (γ s)) (𝓝 0) (𝓝 0) by
      simpa only [h₀] using hc.tendsto).mono_left nhdsWithin_le_nhds
  · filter_upwards [(hasDerivAt_iff_tendsto_slope.mp hd).eventually_ne hv] with s hs
    have he : z.val ≠ (γ s).val := by
      intro h; apply hs; simp [slope_def_module, hγ, h]
    have hn := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he))
    rw [norm_sub_sq_real, on_sphere, on_sphere] at hn
    exact arccos_pos.mpr (by linarith)

variable {f g : Form} {z : Sphere} {n : ℕ}

/-- The tangent line spanned by the direction `i` of a nodal branch at `z`. -/
def dirLine (i : Directions f z) : Submodule ℝ Space :=
  ℝ ∙ tangentOf z i.val

private theorem tan_ne (z : Sphere) (t : ℝ) : tangentOf z t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [tangent_norm]; norm_num)

private theorem tangent_separated {i j : Directions f z} {c : ℝ}
    (h : c • tangentOf z i.val = tangentOf z j.val) : i = j := by
  obtain ⟨hi, hj⟩ := And.intro i.property.1 j.property.1
  have hc := congrArg (fun w : Space => ‖w‖) h
  change ‖c • tangentOf z i.val‖ = ‖tangentOf z j.val‖ at hc
  rw [norm_smul, tangent_norm, tangent_norm, mul_one, Real.norm_eq_abs] at hc
  unfold tangentOf at h
  rw [← map_smul] at h
  have h₁ := (axesRotation Angular.Cartesian.frames z).symm.injective h
  rw [← map_smul] at h₁
  have he := coords.symm.injective h₁
  have hx : c * cos i.val = cos j.val := congrFun he 0
  have hy : c * sin i.val = sin j.val := congrFun he 1
  apply Subtype.ext
  rcases le_total 0 c with hpos|hneg
  · rw [abs_of_nonneg hpos] at hc
    rw [hc, one_mul] at hx hy
    exact (arrow_inj (a := true) (b := true) hi hj (Prod.ext hx hy)).1
  · rw [abs_of_nonpos hneg] at hc
    rw [show c = -1 by linarith, neg_one_mul] at hx hy
    exact (arrow_inj (a := false) (b := true) hi hj (Prod.ext hx hy)).1

theorem dirLine_inj : Function.Injective (dirLine (f := f) (z := z)) := by
  intro i j h
  obtain ⟨c, hc⟩ := Submodule.span_singleton_eq_span_singleton.mp h
  exact tangent_separated hc

private theorem graph_line (hf : Harmonic n f) (hfn : f ≠ 0) (hz : value f z = 0)
    (i : Directions f z) : dirLine i ∈ nodalLines f z := by
  obtain ⟨φ, hφ⟩ := i.property.2
  obtain ⟨ha, hd⟩ := regular_path hf hfn hz hφ
  refine ⟨fun s => ray z s (φ s), tangentOf z i.val, ray_zero _ _, tan_ne _ _, hd, ?_, rfl⟩
  filter_upwards [ha.eventually (by simp), graph_solution hφ] with s h hs
  refine ⟨h.analyticAt.contDiffAt, ?_⟩
  by_cases hn : s = 0
  · rw [hn, ray_zero]; exact hz
  exact hs hn

private theorem onSide {γ : ℝ → Sphere} (h : Tendsto (fun s => rad z (γ s)) (𝓝[≠] (0 : ℝ)) (𝓝[>] 0))
    (b : Bool) : Tendsto (fun s => side b (rad z (γ s))) (𝓝[≠] (0 : ℝ)) (𝓝[≠] 0) := by
  obtain ⟨he, hp⟩ := tendsto_nhdsWithin_iff.mp h
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · cases b
    · simpa [neg_zero, side] using he.neg
    · exact he
  filter_upwards [hp] with x hx
  have hh : rad z (γ x) ≠ 0 := (show 0 < rad z (γ x) from hx).ne'
  cases b <;> simp [side, hh]

/-- Every regular smooth nodal arc has the tangent of a counted graph.
Two different tangent lines would force disjoint punctured germs, contradicting
the simultaneous covering of sufficiently small circles by finitely many arcs. -/
theorem all_lines (hf : Harmonic n f) (hfn : f ≠ 0) (hz : value f z = 0) :
    Set.range (dirLine (f := f) (z := z)) = nodalLines f z := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i, rfl⟩; exact graph_line hf hfn hz i
  rintro _ ⟨γ, v, hγ, hv, hd, h0, rfl⟩
  let : Finite (Directions f z) := (branches_order hf hfn hz).1
  obtain ⟨φ, hφ, hc⟩ := full_cover hf hfn hz
  have hr := to_radius hγ hv hd
  by_contra hb
  have hsep : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ j : Directions f z × Bool,
      γ s ≠ halfArc φ (rad z (γ s)) j := by
    apply eventually_all.mpr
    rintro ⟨i, b⟩
    have hn : ℝ ∙ v ≠ ℝ ∙ tangentOf z i.val := fun he => hb ⟨i, he.symm⟩
    have h₁ := (regular_path hf hfn hz (hφ i)).2
    have h₂ : pathOf z (φ i) 0 = z.val := by rw [pathOf, ray_zero]
    have h₃ := different_secants hv (tan_ne _ _) hn hd h₁
      (congrArg Subtype.val hγ) h₂ (onSide hr b)
    exact h₃.mono fun _ hs he => hs (congrArg Subtype.val he)
  obtain ⟨s, hs, ⟨_, he⟩, _, hs'⟩ := (hsep.and ((h0.filter_mono nhdsWithin_le_nhds).and
    (hr.eventually hc))).exists
  have hm : γ s ∈ circleZeros f z (rad z (γ s)) := ⟨he, at_radius _ _⟩
  rw [← hs'] at hm
  obtain ⟨j, hj⟩ := hm
  exact hs j hj.symm

theorem line_count (hf : Harmonic n f) (hfn : f ≠ 0) (hz : value f z = 0) :
    (nodalLines f z).Finite ∧ Nat.card (nodalLines f z) = branches f z := by
  let : Finite (Directions f z) := (branches_order hf hfn hz).1
  rw [← all_lines hf hfn hz]
  exact ⟨Set.finite_range _, (Nat.card_congr (Equiv.ofInjective _ dirLine_inj)).symm⟩

/-- Count each pair of tangent lines to real smooth nodal arcs at each common
point. An infinite common set is explicitly allowed. -/
theorem gichev_intrinsic {n : ℕ} {f g : Form} (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g) :
    Infinite (SphereZero f g) ∨
    (Finite (SphereZero f g) ∧
     (∀ z : SphereZero f g, (nodalLines f z.val).Finite ∧ (nodalLines g z.val).Finite) ∧
     2 * n ≤ ∑ᶠ z : SphereZero f g, Nat.card (nodalLines f z.val) * Nat.card
       (nodalLines g z.val)) := by
  rcases finite_or_infinite (SphereZero f g) with h | h
  · obtain ⟨hnf, hng, _⟩ := harmonic_coprime hf hg hn
    have hu (z : SphereZero f g) := line_count hf hnf z.property.1
    have hv (z : SphereZero f g) := line_count hg hng z.property.2
    refine Or.inr ⟨h, fun z => ⟨(hu z).1, (hv z).1⟩, ?_⟩
    simp only [fun z => (hu z).2, fun z => (hv z).2]
    exact gichev hn hf hg
  · exact Or.inl h

end
end ForgetDB.Harmonics.Signed.Gichev
