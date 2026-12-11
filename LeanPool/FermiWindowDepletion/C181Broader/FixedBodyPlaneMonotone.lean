/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10FixedBody
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10FixedBody
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10ActionComparison
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Fixed Body Plane Monotone -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Function ContinuousLinearMap Finset
open scoped InnerProductSpace Pointwise ENNReal Topology

namespace C181Broader

/-- Exact spectral matching for comparable forms on one fixed Hilbert space.
The destination defects are no larger, without an additive budget or a
constant-loss comparison. -/
private theorem fixedBody_exact_prefix_order
    {X I J : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (P Q : X →L[ℂ] X) (pSym : P.IsSymmetric) (qSym : Q.IsSymmetric)
    (p : HilbertBasis I ℂ X) (q : HilbertBasis J ℂ X)
    (u : I → ℝ) (v : J → ℝ)
    (pEig : ∀ i, P (p i) = (u i : ℂ) • p i)
    (qEig : ∀ j, Q (q j) = (v j : ℂ) • q j)
    (order : ∀ x : X, (inner ℂ x (Q x)).re ≤ (inner ℂ x (P x)).re)
    (S : Finset I) : ∃ f : S → J, Injective f ∧ ∀ i : S, v (f i) ≤ u i.val := by
  classical
  refine S.strongInductionOn ?_
  intro t ih
  by_cases hne : t.Nonempty
  · obtain ⟨k, hk, hmax⟩ := t.exists_max_image u hne
    let e := t.erase k
    have hsub : e ⊂ t := Finset.erase_ssubset hk
    obtain ⟨f, hf, hpair⟩ := ih e hsub
    let gen : t → X := fun i => p i.val
    let V := Submodule.span ℂ (Set.range gen)
    have hV : Module.finrank ℂ V = t.card := by
      have hLI : LinearIndependent ℂ gen :=
        (p.orthonormal.comp (fun i : t => i.val) Subtype.val_injective).linearIndependent
      exact (finrank_span_eq_card hLI).trans (Fintype.card_coe _)
    have trial (x : X) (hx : x ∈ V) :
        (inner ℂ x (Q x)).re ≤ u k * ‖x‖^2 := by
      have zeroCoord (i : I) (hi : i ∉ t) : p.repr x i = 0 := by
        refine Submodule.span_induction (p := fun y _ => p.repr y i = 0)
          ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨a, rfl⟩
          change p.repr (p a.val) i = 0
          rw [p.repr_self]
          have hia : i ≠ a.val := by
            intro heq
            apply hi
            rw [heq]
            exact a.property
          rw [lp.single_apply, Pi.single_eq_of_ne hia]
        · simp
        · intro a b ha hb hza hzb
          rw [map_add]
          change p.repr a i + p.repr b i = 0
          rw [hza, hzb, add_zero]
        · intro c a ha hza
          rw [map_smul]
          change c • p.repr a i = 0
          rw [hza, smul_zero]
      exact (order x).trans (hasSum_le (fun i => by
        by_cases hi : i ∈ t
        · exact mul_le_mul_of_nonneg_right (hmax i hi) (sq_nonneg _)
        · simp only [zeroCoord i hi, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl])
        (C182Rank.spectral_energy_hasSum p P pSym u pEig x)
        ((C182Rank.spectral_mass_hasSum p x).mul_left (u k)))
    let used : Finset J := Finset.univ.image f
    have hcard : used.card < Module.finrank ℂ V := by
      rw [hV]
      calc
        used.card = e.card := by
          dsimp only [used]
          rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe]
        _ < t.card := Finset.card_lt_card hsub
    obtain ⟨j, hj, hjq⟩ := C182Rank.exists_new_low_mode q Q qSym v qEig (u k) V trial used hcard
    let old (i : t) (hi : i.val ≠ k) : e := ⟨i.val, Finset.mem_erase.mpr ⟨hi, i.property⟩⟩
    let pick (i : t) : J := if h : i.val = k then j else f (old i h)
    have fresh (i : e) : j ≠ f i := by
      intro heq
      exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)
    refine ⟨pick, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a.val = k <;> by_cases hb : b.val = k
      · exact Subtype.ext (ha.trans hb.symm)
      · exact False.elim (fresh (old b hb) (by simpa only [pick, dite_eq_left ha, dite_eq_right hb]
        using hab))
      · exact False.elim (fresh (old a ha) (by simpa only [pick, dite_eq_right ha, dite_eq_left hb]
        using hab.symm))
      · have hh : f (old a ha) = f (old b hb) :=
          by simpa only [pick, dite_eq_right ha, dite_eq_right hb] using hab
        exact Subtype.ext (congrArg (fun w : e => w.val) (hf hh))
    · intro i
      by_cases hi : i.val = k
      · simpa only [pick, dite_eq_left hi, hi] using hjq
      · simpa only [pick, dite_eq_right hi] using hpair (old i hi)
  · exact ⟨fun i => (hne ⟨i.val, i.property⟩).elim,
      fun a _ _ => (hne ⟨a.val, a.property⟩).elim,
      fun a => (hne ⟨a.val, a.property⟩).elim⟩

private theorem fixedBody_symm {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (G : X →L[ℂ] Y) : (ContinuousLinearMap.id ℂ X - (G.adjoint ∘L G)).IsSymmetric := by
  apply LinearMap.IsSymmetric.id.sub
  intro x y
  change inner ℂ (G.adjoint (G x)) y = inner ℂ x (G.adjoint (G y))
  rw [adjoint_inner_left, adjoint_inner_right]

private theorem fixedBody_defect {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (G : X →L[ℂ] Y) (x : X) :
    (inner ℂ x ((ContinuousLinearMap.id ℂ X - (G.adjoint ∘L G)) x)).re =
      ‖x‖^2 - ‖G x‖^2 := by
  change (inner ℂ x (x-(G.adjoint ∘L G) x)).re = _
  rw [inner_sub_right, Complex.sub_re]
  change RCLike.re (inner ℂ x x) - RCLike.re (inner ℂ x ((G.adjoint ∘L G) x)) = _
  rw [inner_self_eq_norm_sq, ← G.apply_norm_sq_eq_inner_adjoint_right x]

private theorem fixedBody_exact_hard_action_order
    {X Y₁ Y₂ I J : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℂ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℂ Y₂] [CompleteSpace Y₂]
    (G₁ : X →L[ℂ] Y₁) (G₂ : X →L[ℂ] Y₂)
    (b₁ : HilbertBasis I ℂ X) (b₂ : HilbertBasis J ℂ X)
    (l₁ : I → ℝ) (l₂ : J → ℝ)
    (e₁ : ∀ i, (G₁.adjoint ∘L G₁) (b₁ i) = (l₁ i : ℂ) • b₁ i)
    (e₂ : ∀ j, (G₂.adjoint ∘L G₂) (b₂ j) = (l₂ j : ℂ) • b₂ j)
    (z₁ : ∀ i, 0 ≤ l₁ i) (z₂ : ∀ j, 0 ≤ l₂ j)
    {δ₁ δ₂ : ℝ} (p₁ : 0 < δ₁) (p₂ : 0 < δ₂)
    (floor₁ : ∀ i, δ₁ ≤ 1 - l₁ i) (floor₂ : ∀ j, δ₂ ≤ 1 - l₂ j)
    (trace₂ : Summable l₂) (order : ∀ x : X, ‖G₁ x‖^2 ≤ ‖G₂ x‖^2) :
    (∑' i, eq10ModeAction 0 (l₁ i)) ≤ ∑' j, eq10ModeAction 0 (l₂ j) := by
  classical
  let D₁ := ContinuousLinearMap.id ℂ X - (G₁.adjoint ∘L G₁)
  let D₂ := ContinuousLinearMap.id ℂ X - (G₂.adjoint ∘L G₂)
  let d₁ := fun i => 1-l₁ i
  let d₂ := fun j => 1-l₂ j
  let c₁ := fun i => eq10ModeAction 0 (l₁ i)
  let c₂ := fun j => eq10ModeAction 0 (l₂ j)
  have ed₁ (i : I) : D₁ (b₁ i) = (d₁ i : ℂ) • b₁ i := by
    change b₁ i - (G₁.adjoint ∘L G₁) (b₁ i) = _
    rw [e₁ i]
    simp only [d₁, Complex.ofReal_sub, Complex.ofReal_one]
    simpa only [one_smul] using (sub_smul (1 : ℂ) (l₁ i : ℂ) (b₁ i)).symm
  have ed₂ (j : J) : D₂ (b₂ j) = (d₂ j : ℂ) • b₂ j := by
    change b₂ j - (G₂.adjoint ∘L G₂) (b₂ j) = _
    rw [e₂ j]
    simp only [d₂, Complex.ofReal_sub, Complex.ofReal_one]
    simpa only [one_smul] using (sub_smul (1 : ℂ) (l₂ j : ℂ) (b₂ j)).symm
  have od (x : X) : (inner ℂ x (D₂ x)).re ≤ (inner ℂ x (D₁ x)).re := by
    change (inner ℂ x ((ContinuousLinearMap.id ℂ X - (G₂.adjoint ∘L G₂)) x)).re ≤
      (inner ℂ x ((ContinuousLinearMap.id ℂ X - (G₁.adjoint ∘L G₁)) x)).re
    rw [fixedBody_defect G₂ x, fixedBody_defect G₁ x]
    exact sub_le_sub_left (order x) (‖x‖^2)
  have c₁0 (i) : 0 ≤ c₁ i := eq10ModeAction_nonneg le_rfl zero_le_one (z₁ i)
    (by linarith only [p₁, floor₁ i])
  have c₂0 (j) : 0 ≤ c₂ j := eq10ModeAction_nonneg le_rfl zero_le_one (z₂ j)
    (by linarith only [p₂, floor₂ j])
  have summ₂ : Summable c₂ := eq10ModeAction_summable zero_le_one le_rfl p₂ z₂ floor₂ trace₂
  change ∑' i, c₁ i ≤ ∑' j, c₂ j
  apply Real.tsum_le_of_sum_le c₁0
  intro t
  obtain ⟨f, finj, pair⟩ := fixedBody_exact_prefix_order D₁ D₂ (fixedBody_symm G₁) (fixedBody_symm
    G₂)
    b₁ b₂ d₁ d₂ ed₁ ed₂ od t
  have matchCost : (∑ i : t, c₁ i.val) ≤ (∑ i : t, c₂ (f i)) := by
    apply Finset.sum_le_sum
    intro i _
    have hl := Real.log_le_log (p₂.trans_le (floor₂ (f i))) (pair i)
    simpa only [c₁, c₂, eq10ModeAction, sub_zero, one_mul, zero_add] using neg_le_neg hl
  have once : (∑ i : t, c₂ (f i)) ≤ ∑' j, c₂ j := by
    let im := Finset.univ.image f
    rw [← Finset.sum_image (fun _ _ _ _ h => finj h)]
    exact summ₂.sum_le_tsum im (fun j _ => c₂0 j)
  rw [Finset.sum_coe_sort t c₁] at matchCost
  exact matchCost.trans once

private theorem fixedBody_plane_inside_sq_mono {d : ℕ} {F H J : Set (PhysicalSpace d)}
    (sub : H ⊆ J) (v : eq10PlaneBand F) : ‖eq10PlaneInside F H v‖^2 ≤ ‖eq10PlaneInside F J v‖^2
      := by
  let u := (v : PhysicalL2 d)
  have rH : ⇑(eq10PlaneInside F H v) =ᵐ[volume.restrict H] u :=
    LpToLpRestrictCLM_coeFn ℂ H u
  have rJ : ⇑(eq10PlaneInside F J v) =ᵐ[volume.restrict J] u :=
    LpToLpRestrictCLM_coeFn ℂ J u
  rw [C182TriadOp.normSq_of_rep _ rH, C182TriadOp.normSq_of_rep _ rJ]
  have hu : Integrable (fun x => ‖u x‖^2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  exact setIntegral_mono_set hu.integrableOn
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ h => sub h)

/-- The actual spatial hard Fredholm action exists and is monotone at all
real radii R≥1 for one fixed centered convex aperture body and one fixed
compact Fourier body. Each action refers to the same native plane-band
operator and its physical R·A restriction. No asymptotic interpolation is
part of this theorem. -/
theorem fixedBody_printed_plane_hard_action_monotone {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (cA : Convex ℝ A) (a0 : (0 : PhysicalSpace d) ∈ A) :
    ∃ a : ℝ → ℝ,
      (∀ R : ℝ, 1 ≤ R → IsEq10SpatialAction (eq10PlaneInside F (R • A)) 0 (a R) ∧ 0 ≤ a R) ∧
      MonotoneOn a (Ici 1) := by
  classical
  obtain ⟨MA, hMA⟩ := hA.isBounded.subset_closedBall (0 : PhysicalSpace d)
  obtain ⟨MF, hMF⟩ := hF.isBounded.subset_closedBall (0 : PhysicalSpace d)
  have pi₂ : 0 < 2 * Real.pi := by positivity
  let Amax := max 1 MA
  let M := max 1 (MF / (2 * Real.pi))
  have mA : 0 ≤ Amax := zero_le_one.trans (le_max_left _ _)
  have fb : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M := by
    intro p hp
    have z : ‖(2 * Real.pi) • p‖ ≤ MF := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hMF hp
    rw [norm_smul, Real.norm_of_nonneg pi₂.le] at z
    exact ((le_div_iff₀ pi₂).2 (by linarith only [z])).trans (le_max_right _ _)
  have fF : volume (eq10CycleBand F) ≠ ⊤ := by
    have he : eq10CycleBand F = ((2 * Real.pi)⁻¹ : ℝ) • F := by
      ext p
      change (2 * Real.pi) • p ∈ F ↔ p ∈ ((2 * Real.pi)⁻¹ : ℝ) • F
      rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero pi₂.ne'), inv_inv]
    rw [he]
    exact (hF.smul _).measure_lt_top.ne
  have ap (R : ℝ) (hr : 1 ≤ R) (x : PhysicalSpace d) (hx : x ∈ R • A) :
      ‖x‖ ≤ Amax * R := by
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hr), mul_comm Amax]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hr)
    exact (by simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hMA hy : ‖y‖ ≤
      MA).trans
      (le_max_right _ _)
  have data (R : ℝ) (hr : 1 ≤ R) := eq10GramFromTrace (eq10PlaneInside F (R • A))
    (eq10PlaneInside_norm_lt_one hd hF.measurableSet (hA.smul R).measurableSet
      (le_max_left _ _) mA hr fb (ap R hr))
    (fun v hv t => eq10PlaneInside_traceBudget hF.measurableSet fF
      (hA.smul R).measure_lt_top.ne v hv t)
  have actions (R : ℝ) (hr : 1 ≤ R) :
      ∃ aR, IsEq10SpatialAction (eq10PlaneInside F (R • A)) 0 aR ∧ 0 ≤ aR := by
    obtain ⟨I, b, l, δ, dpos, eig, h0, floor, hs, _⟩ := data R hr
    refine ⟨∑' i, eq10ModeAction 0 (l i), ?_, ?_⟩
    · intro J _ u
      exact eq10_spatial_determinant_action _ b l eig dpos le_rfl zero_le_one h0 floor hs u
    · exact tsum_nonneg fun i => eq10ModeAction_nonneg le_rfl zero_le_one (h0 i)
        (by linarith only [dpos, floor i])
  let a (R : ℝ) : ℝ := if hr : 1 ≤ R then Classical.choose (actions R hr) else 0
  have acts (R : ℝ) (hr : 1 ≤ R) :
      IsEq10SpatialAction (eq10PlaneInside F (R • A)) 0 (a R) ∧ 0 ≤ a R := by
    simpa only [a, dite_eq_left hr] using Classical.choose_spec (actions R hr)
  refine ⟨a, acts, ?_⟩
  intro R hR S hS RS
  change 1 ≤ R at hR
  change 1 ≤ S at hS
  have Rp : 0 < R := zero_lt_one.trans_le hR
  have Sp : 0 < S := zero_lt_one.trans_le hS
  have nest : R • A ⊆ S • A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
    have inside : (R / S) • y ∈ A := (cA.starConvex a0).smul_mem hy
      (div_nonneg Rp.le Sp.le) ((div_le_one Sp).2 RS)
    exact Set.mem_smul_set.mpr ⟨_, inside, by rw [smul_smul, mul_div_cancel₀ _ Sp.ne']⟩
  obtain ⟨I, b, l, δ, dpos, eig, h0, floor, hs, _⟩ := data R hR
  obtain ⟨J, v, m, ε, epos, vei, m0, mfloor, ms, _⟩ := data S hS
  obtain ⟨K₁, u₁, _⟩ := exists_hilbertBasis
    (𝕜:=ℂ) (E:=Lp ℂ 2 ((volume : Measure (PhysicalSpace d)).restrict (R • A)))
  obtain ⟨K₂, u₂, _⟩ := exists_hilbertBasis
    (𝕜:=ℂ) (E:=Lp ℂ 2 ((volume : Measure (PhysicalSpace d)).restrict (S • A)))
  have rEq : a R = ∑' i, eq10ModeAction 0 (l i) :=
    tendsto_nhds_unique ((acts R hR).1 u₁)
      (eq10_spatial_determinant_action _ b l eig dpos le_rfl zero_le_one h0 floor hs u₁)
  have sEq : a S = ∑' j, eq10ModeAction 0 (m j) :=
    tendsto_nhds_unique ((acts S hS).1 u₂)
      (eq10_spatial_determinant_action _ v m vei epos le_rfl zero_le_one m0 mfloor ms u₂)
  rw [rEq, sEq]
  exact fixedBody_exact_hard_action_order (eq10PlaneInside F (R • A))
    (eq10PlaneInside F (S • A)) b v l m eig vei h0 m0 dpos epos floor mfloor ms
      (fixedBody_plane_inside_sq_mono nest)

end C181Broader
