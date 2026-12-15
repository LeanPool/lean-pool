/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
import LeanPool.FPPFluctuations.Gate.Curves
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Measurability.SlabTime
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.Basic

/-! # Locality of strip costs and distances

The cost through the first visit to a closed perturbation region agrees in both frames.
Near-optimal curves then give the first-visit and detour bounds of §5.
-/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric MeasureTheory Filter

namespace FPPFluctuations.Gate

open Strip

private theorem gate_density_eq_of_agree {m M : ℝ} (Fr Fr' : Frame m M)
    (hn : Fr'.n = Fr.n) {x : Pt 1} (hx : Fr'.σ x = Fr.σ x) :
    (e1Slab 0 Fr'.n).density M Fr'.σ x = (e1Slab 0 Fr.n).density M Fr.σ x := by
  rw [hn]
  simp only [Slab.density, hx]

/-- Costs of initial arcs that stay off the changed set before their endpoint agree (l.97). -/
theorem arcCost_eq_of_agree {m M : ℝ} (Fr Fr' : Frame m M) (hn : Fr'.n = Fr.n)
    {S : Set (Pt 1)} (hagree : ∀ x ∉ S, Fr'.σ x = Fr.σ x) (γ : RectifiableCurve (Pt 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (havoid : ∀ s ∈ Ico (0 : ℝ) t, γ.toFun s ∉ S) :
    arcCost Fr' γ t = arcCost Fr γ t := by
  have he : (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = t :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  unfold arcCost curveCost
  congr 1
  rw [γ.cost_subcurve ((Slab.measurable_density _ _ Fr'.bounds.measurable).ennreal_ofReal),
    γ.cost_subcurve ((Slab.measurable_density _ _ Fr.bounds.measurable).ennreal_ofReal), he]
  apply lintegral_congr_ae
  have hnull : γ.arcLengthMeasure ({t} : Set ℝ) = 0 := by
    rw [← Icc_self, γ.arcLengthMeasure_Icc, sub_self, ENNReal.ofReal_zero]
  have hnull' : (γ.arcLengthMeasure.restrict (Icc 0 t)) ({t} : Set ℝ) = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton t)]
    exact measure_mono_null inter_subset_left hnull
  have hne : ∀ᵐ s ∂γ.arcLengthMeasure.restrict (Icc 0 t), s ≠ t := by
    simpa only [ae_iff, not_ne_iff, ofPred_eq_eq_singleton] using hnull'
  filter_upwards [ae_restrict_mem (μ := γ.arcLengthMeasure) (measurableSet_Icc (a := 0) (b := t)),
    hne] with s hs hst
  exact congrArg ENNReal.ofReal
    (gate_density_eq_of_agree Fr Fr' hn (hagree _ (havoid s ⟨hs.1, hs.2.lt_of_ne hst⟩)))

private theorem gate_exists_first_visit (γ : RectifiableCurve (Pt 1)) {S : Set (Pt 1)}
    (hS : IsClosed S) (h : ∃ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ S) :
    ∃ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ S ∧ ∀ s ∈ Ico 0 t, γ.toFun s ∉ S := by
  let T := Icc (0 : ℝ) 1 ∩ γ.toFun ⁻¹' S
  have hT : IsCompact T := by
    have heq : T = Icc (0 : ℝ) 1 ∩ γ.clamped ⁻¹' S := by
      ext t
      exact and_congr_right fun ht => by simp only [mem_preimage, γ.clamped_eq ht]
    rw [heq]
    exact isCompact_Icc.inter_right (hS.preimage γ.continuous_clamped)
  have hne : T.Nonempty := by
    obtain ⟨t, ht, hvisit⟩ := h
    exact ⟨t, ht, hvisit⟩
  obtain ⟨t, ht, hmin⟩ := hT.exists_isLeast hne
  exact ⟨t, ht.1, ht.2, fun s hs hvisit => hs.2.not_ge (hmin ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩,
    hvisit⟩)⟩

/-- First visit (l.97, l.603): the new distance is bounded below by the minimum of the old
distance and the old first-visit bound. -/
theorem min_stripDist_le_of_agree {m M : ℝ} (Fr Fr' : Frame m M) (hn : Fr'.n = Fr.n)
    {S : Set (Pt 1)} (hS : IsClosed S) (hagree : ∀ x ∉ S, Fr'.σ x = Fr.σ x) {u : Pt 1}
    (hu : u ∈ strip Fr.n) {T₀ : ℝ} (hT₀ : ∀ z ∈ S ∩ strip Fr.n, T₀ ≤ Fr.d u z)
    {x : Pt 1} (hx : x ∈ strip Fr.n) :
    min (Fr.d u x) T₀ ≤ Fr'.d u x := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨γ, h0, h1, hstrip', hcost⟩ :=
    exists_curve_le Fr' (hn.symm ▸ hu) (hn.symm ▸ hx) hε
  have hstrip : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ strip Fr.n := hn ▸ hstrip'
  by_cases h : ∃ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ S
  · obtain ⟨t, ht, hvisit, havoid⟩ := gate_exists_first_visit γ hS h
    have hd := arcCost_add_d_le Fr γ hstrip le_rfl ht.1 ht.2
    rw [arcCost_zero, zero_add, h0] at hd
    exact (min_le_right _ _).trans ((hT₀ _ ⟨hvisit, hstrip t ht⟩).trans
      (hd.trans (le_trans (arcCost_eq_of_agree Fr Fr' hn hagree γ ht havoid).ge
        ((arcCost_mono Fr' γ ht.2).trans (arcCost_one Fr' γ ▸ hcost)))))
  · have heq : curveCost Fr' γ = curveCost Fr γ := by
      rw [← arcCost_one Fr', ← arcCost_one Fr]
      exact arcCost_eq_of_agree Fr Fr' hn hagree γ (by simp)
        (fun s hs hv => h ⟨s, ⟨hs.1, hs.2.le⟩, hv⟩)
    have hd := d_le_curveCost Fr γ hstrip
    rw [h0, h1] at hd
    exact (min_le_left _ _).trans (hd.trans (heq.ge.trans hcost))

/-- Avoidance (l.611): a strictly positive detour penalty keeps near-optimal old curves away
from the changed set. -/
theorem stripDist_le_of_detour {m M : ℝ} (Fr Fr' : Frame m M) (hn : Fr'.n = Fr.n)
    {S : Set (Pt 1)} (_hS : IsClosed S) (hagree : ∀ x ∉ S, Fr'.σ x = Fr.σ x) {u v : Pt 1}
    (hu : u ∈ strip Fr.n) (hv : v ∈ strip Fr.n) {κ : ℝ} (hκ : 0 < κ)
    (hdet : ∀ z ∈ S ∩ strip Fr.n, Fr.d u v + κ ≤ Fr.d u z + Fr.d z v) :
    Fr'.d u v ≤ Fr.d u v := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let τ := min ε (κ / 2)
  have hτ : 0 < τ := lt_min hε (by linarith)
  obtain ⟨γ, h0, h1, hstrip, hcost⟩ := exists_curve_le Fr hu hv hτ
  have havoid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ.toFun t ∉ S := by
    intro hz
    have hd₀ := arcCost_add_d_le Fr γ hstrip le_rfl ht.1 ht.2
    have hd₁ := arcCost_add_d_le Fr γ hstrip ht.1 ht.2 le_rfl
    rw [arcCost_zero, zero_add, h0] at hd₀
    rw [arcCost_one, h1] at hd₁
    have hdetour := hdet _ ⟨hz, hstrip t ht⟩
    linarith only [hd₀, hd₁, hdetour, hcost, min_le_right ε (κ / 2), hκ]
  have heq : curveCost Fr' γ = curveCost Fr γ := by
    rw [← arcCost_one Fr', ← arcCost_one Fr]
    exact arcCost_eq_of_agree Fr Fr' hn hagree γ (by simp)
      (fun s hs => havoid s ⟨hs.1, hs.2.le⟩)
  have hd := d_le_curveCost Fr' γ (hn.symm ▸ hstrip)
  rw [h0, h1, heq] at hd
  exact hd.trans (hcost.trans (add_le_add_right (min_le_left _ _) _))

/-- Below the first-visit bound, the strip distance is unchanged. -/
theorem stripDist_eq_of_lt_of_agree {m M : ℝ} (Fr Fr' : Frame m M) (hn : Fr'.n = Fr.n)
    {S : Set (Pt 1)} (hS : IsClosed S) (hagree : ∀ x ∉ S, Fr'.σ x = Fr.σ x) {u : Pt 1}
    (hu : u ∈ strip Fr.n) {T₀ : ℝ} (hT₀ : ∀ z ∈ S ∩ strip Fr.n, T₀ ≤ Fr.d u z)
    {x : Pt 1} (hx : x ∈ strip Fr.n) (hlt : Fr.d u x < T₀) :
    Fr'.d u x = Fr.d u x := by
  apply le_antisymm
  · apply stripDist_le_of_detour Fr Fr' hn hS hagree hu hx (sub_pos.mpr hlt)
    intro z hz
    have hnn : 0 ≤ Fr.d z x :=
      (mul_nonneg Fr.bounds.pos.le dist_nonneg).trans (mul_dist_le_stripDist Fr.bounds hz.2 hx)
    linarith only [hT₀ z hz, hnn]
  · simpa only [min_eq_left hlt.le] using min_stripDist_le_of_agree Fr Fr' hn hS hagree hu hT₀ hx

private theorem gate_terminal_mem_strip {m M : ℝ} (Fr : Frame m M) (z : terminal Fr.n) :
    (z : Pt 1) ∈ strip Fr.n := by
  have hz : Pt.lon (z : Pt 1) = Fr.n := z.property
  exact ⟨hz.symm ▸ (zero_le_one.trans Fr.one_le_n), hz.le⟩

private theorem gate_V_le_d {m M : ℝ} (Fr : Frame m M) {x : Pt 1}
    (hx : x ∈ strip Fr.n) (z : terminal Fr.n) : Fr.V x ≤ Fr.d x z := by
  apply ciInf_le
  refine ⟨0, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (mul_nonneg Fr.bounds.pos.le dist_nonneg).trans
    (mul_dist_le_stripDist Fr.bounds hx (gate_terminal_mem_strip Fr y))

/-- Last visit (l.97, l.617): the first-visit bounds applied from terminal endpoints control the
new distance to the terminal line. -/
theorem toTerminal_of_agree {m M : ℝ} (Fr Fr' : Frame m M) (hn : Fr'.n = Fr.n)
    {S : Set (Pt 1)} (hS : IsClosed S) (hagree : ∀ x ∉ S, Fr'.σ x = Fr.σ x) {T₁ : ℝ}
    (hT₁ : ∀ z ∈ S ∩ strip Fr.n, T₁ ≤ Fr.V z) {x : Pt 1} (hx : x ∈ strip Fr.n) :
    min (Fr.V x) T₁ ≤ Fr'.V x ∧ (Fr.V x < T₁ → Fr'.V x = Fr.V x) := by
  let : Nonempty (terminal Fr.n) := ⟨⟨pt Fr.n 0, rfl⟩⟩
  let : Nonempty (terminal Fr'.n) := hn.symm ▸ (inferInstance : Nonempty (terminal Fr.n))
  have hs (F : Frame m M) {u v : Pt 1} (hu : u ∈ strip F.n) (hv : v ∈ strip F.n) :
      F.d u v = F.d v u := by
    rw [strip_eq_set] at hu hv
    unfold Frame.d stripDist
    rw [Infra.Slab.passTime_eq_passageTime_extDensity _ _ _ hu hv,
      Infra.Slab.passTime_eq_passageTime_extDensity _ _ _ hv hu]
    exact Proofs.Profiles.passageTime_comm (Infra.Slab.measurable_extDensity _ _
    F.bounds.measurable) _ _
  have hvisit (y : terminal Fr.n) (z : Pt 1) (hz : z ∈ S ∩ strip Fr.n) : T₁ ≤ Fr.d y z := by
    rw [hs Fr (gate_terminal_mem_strip Fr y) hz.2]
    exact (hT₁ z hz).trans (gate_V_le_d Fr hz.2 y)
  have hlow : min (Fr.V x) T₁ ≤ Fr'.V x := by
    apply le_ciInf
    intro y
    let z : terminal Fr.n := ⟨y, hn ▸ y.property⟩
    have hd := min_stripDist_le_of_agree Fr Fr' hn hS hagree
      (gate_terminal_mem_strip Fr z) (hvisit z) hx
    rw [hs Fr (gate_terminal_mem_strip Fr z) hx,
      hs Fr' (gate_terminal_mem_strip Fr' y) (hn.symm ▸ hx)] at hd
    exact (min_le_min (gate_V_le_d Fr hx z) le_rfl).trans hd
  refine ⟨hlow, fun hlt => le_antisymm ?_ (by simpa only [min_eq_left hlt.le] using hlow)⟩
  apply le_ciInf
  intro y
  let z : terminal Fr'.n := ⟨y, hn.symm ▸ y.property⟩
  by_cases hy : Fr.d x y < T₁
  · have hd := stripDist_eq_of_lt_of_agree Fr Fr' hn hS hagree
      (gate_terminal_mem_strip Fr y) (hvisit y) hx (by rwa [hs Fr (gate_terminal_mem_strip Fr y)
      hx])
    rw [hs Fr (gate_terminal_mem_strip Fr y) hx,
      hs Fr' (gate_terminal_mem_strip Fr' z) (hn.symm ▸ hx)] at hd
    exact (gate_V_le_d Fr' (hn.symm ▸ hx) z).trans hd.le
  · have hex : ∃ y₀ : terminal Fr.n, Fr.d x y₀ < T₁ := by
      by_contra! h
      exact hlt.not_ge (le_ciInf h)
    obtain ⟨y₀, hy₀⟩ := hex
    let z₀ : terminal Fr'.n := ⟨y₀, hn.symm ▸ y₀.property⟩
    have hd := stripDist_eq_of_lt_of_agree Fr Fr' hn hS hagree
      (gate_terminal_mem_strip Fr y₀) (hvisit y₀) hx (by rwa [hs Fr (gate_terminal_mem_strip Fr y₀)
      hx])
    rw [hs Fr (gate_terminal_mem_strip Fr y₀) hx,
      hs Fr' (gate_terminal_mem_strip Fr' z₀) (hn.symm ▸ hx)] at hd
    exact (gate_V_le_d Fr' (hn.symm ▸ hx) z₀).trans (hd.le.trans (hy₀.le.trans (le_of_not_gt hy)))

end FPPFluctuations.Gate
