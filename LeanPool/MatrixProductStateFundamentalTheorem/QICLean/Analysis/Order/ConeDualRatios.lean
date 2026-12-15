/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Order.ConeNormBound
public import Mathlib.Analysis.Convex.Cone.Dual

/-!
# Dual characterizations of projective order scales

Wolf's dual-functional ratios (8.59) give the attained lower order
scale and the extended upper order scale (8.60)–(8.61).
Only functionals with strictly positive denominator enter the ratio set.
Separation still detects an infinite upper scale at the boundary: a
positive functional that vanishes on the denominator can be added to
one that is strictly positive there.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace ProperCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : ProperCone ℝ E} {a b : E}

/-- Ratios from continuous real functionals nonnegative on the cone, with
the denominator required to be strictly positive. -/
def positiveDualRatios (C : ProperCone ℝ E) (a b : E) : Set ℝ :=
  {r | ∃ f : StrongDual ℝ E, (∀ x ∈ C, 0 ≤ f x) ∧ 0 < f b ∧ r = f a / f b}

/-- The extended upper order scale is infinite when there is no admissible
finite scale. -/
noncomputable def upperRatio (C : ProperCone ℝ E) (a b : E) : ℝ≥0∞ :=
  sInf {r | ∃ t : ℝ, 0 ≤ t ∧ t • b - a ∈ C ∧ r = ENNReal.ofReal t}

/-- Every nonzero cone vector has strictly positive value under at least
one nonnegative continuous functional. -/
theorem exists_positive_functional_of_salient
    (hs : (C : ConvexCone ℝ E).Salient) (hb : b ∈ C) (hb₀ : b ≠ 0) :
    ∃ f : StrongDual ℝ E, (∀ x ∈ C, 0 ≤ f x) ∧ 0 < f b := by
  obtain ⟨f, hf, hfb⟩ := C.hyperplane_separation_point (hs b hb hb₀)
  exact ⟨f, hf, by simpa only [map_neg, neg_lt_zero] using hfb⟩

/-- A scale is admissible from below exactly when it bounds
all dual ratios from below. -/
theorem sub_smul_mem_iff_le_positiveDualRatios (ha : a ∈ C) (hb : b ∈ C)
    {s : ℝ} :
    a - s • b ∈ C ↔ ∀ r ∈ C.positiveDualRatios a b, s ≤ r := by
  constructor
  · rintro h r ⟨f, hf, hfb, rfl⟩
    have h' := hf _ h
    rw [map_sub, map_smul, smul_eq_mul] at h'
    exact (le_div_iff₀ hfb).2 (sub_nonneg.mp h')
  · intro h
    by_contra hout
    obtain ⟨f, hf, hsep⟩ := C.hyperplane_separation_point hout
    rw [map_sub, map_smul, smul_eq_mul] at hsep
    have hfb : 0 < f b := by
      rcases (hf b hb).lt_or_eq with hpos | hz
      · exact hpos
      · rw [← hz, mul_zero, sub_zero] at hsep
        exact False.elim ((not_lt_of_ge (hf a ha)) hsep)
    have hscale := (le_div_iff₀ hfb).1 (h _ ⟨f, hf, hfb, rfl⟩)
    exact (not_lt_of_ge (sub_nonneg.mpr hscale)) hsep

/-- A nonnegative scale is admissible from above exactly when it bounds
all dual ratios from above. The proof includes separators vanishing on
the denominator. -/
theorem smul_sub_mem_iff_positiveDualRatios_le
    (hc : (C : ConvexCone ℝ E).Salient) (ha : a ∈ C) (hb : b ∈ C)
    (hb₀ : b ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    s • b - a ∈ C ↔ ∀ r ∈ C.positiveDualRatios a b, r ≤ s := by
  constructor
  · rintro h r ⟨f, hf, hfb, rfl⟩
    have h' := hf _ h
    rw [map_sub, map_smul, smul_eq_mul] at h'
    exact (div_le_iff₀ hfb).2 (sub_nonneg.mp h')
  · intro h
    by_contra hout
    obtain ⟨f, hf, hsep⟩ := C.hyperplane_separation_point hout
    rw [map_sub, map_smul, smul_eq_mul] at hsep
    rcases (hf b hb).lt_or_eq with hfb | hz
    · have hscale := (div_le_iff₀ hfb).1 (h _ ⟨f, hf, hfb, rfl⟩)
      exact (not_lt_of_ge (sub_nonneg.mpr hscale)) hsep
    · have hfa : 0 < f a := by linarith only [hsep, show s * f b = 0 by rw [← hz, mul_zero]]
      obtain ⟨g, hg, hgb⟩ := exists_positive_functional_of_salient hc hb hb₀
      let t := (s * g b + 1) / f a
      have ht : 0 ≤ t := div_nonneg (by positivity) hfa.le
      let k := g + t • f
      have hk x (hx : x ∈ C) : 0 ≤ k x := by
        change 0 ≤ g x + t * f x
        exact add_nonneg (hg _ hx) (mul_nonneg ht (hf _ hx))
      have hkb : k b = g b := by
        change g b + t * f b = g b
        rw [← hz, mul_zero, add_zero]
      have hka : k a = g a + (s * g b + 1) := by
        change g a + t * f a = _
        rw [div_mul_cancel₀ _ hfa.ne']
      have hscale := (div_le_iff₀ (hkb ▸ hgb)).1 (h _ ⟨k, hk, hkb ▸ hgb, rfl⟩)
      rw [hkb, hka] at hscale
      linarith only [hscale, hg _ ha]

/-- Wolf (8.59) and (8.61): the attained lower scale is the infimum of
the dual ratios. -/
theorem lowerRatio_eq_sInf_positiveDualRatios
    (hc : (C : ConvexCone ℝ E).Salient) (ha : a ∈ C) (hb : b ∈ C)
    (hb₀ : b ≠ 0) : C.lowerRatio a b = sInf (C.positiveDualRatios a b) := by
  obtain ⟨hm, hmem⟩ := lowerRatio_mem_of_salient hc ha hb hb₀
  suffices h : IsGLB (C.positiveDualRatios a b) (C.lowerRatio a b) by
    obtain ⟨f, hf, hfb⟩ := exists_positive_functional_of_salient hc hb hb₀
    exact (h.csInf_eq ⟨_, f, hf, hfb, rfl⟩).symm
  refine ⟨(sub_smul_mem_iff_le_positiveDualRatios ha hb).1 hmem, ?_⟩
  intro t ht
  by_cases htn : 0 ≤ t
  · exact le_csSup (lowerRatio_bddAbove_of_salient hc hb hb₀)
      ⟨htn, (sub_smul_mem_iff_le_positiveDualRatios ha hb).2 ht⟩
  · exact (le_of_not_ge htn).trans hm

/-- Wolf (8.59) and (8.60): the extended upper scale is the supremum of
the dual ratios, including when they are unbounded. -/
theorem upperRatio_eq_sSup_positiveDualRatios
    (hc : (C : ConvexCone ℝ E).Salient) (ha : a ∈ C) (hb : b ∈ C) (hb₀ : b ≠ 0) :
    C.upperRatio a b = sSup (ENNReal.ofReal '' C.positiveDualRatios a b) := by
  let v := sSup (ENNReal.ofReal '' C.positiveDualRatios a b)
  change C.upperRatio a b = v
  apply le_antisymm
  · by_cases hv : v = ⊤
    · rw [hv]
      exact le_top
    have hr r (h : r ∈ C.positiveDualRatios a b) : r ≤ v.toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hv).1 (le_sSup ⟨r, h, rfl⟩)
    exact sInf_le ⟨v.toReal, ENNReal.toReal_nonneg,
      (smul_sub_mem_iff_positiveDualRatios_le hc ha hb hb₀ ENNReal.toReal_nonneg).2 hr,
      (ENNReal.ofReal_toReal hv).symm⟩
  · apply le_sInf
    rintro _ ⟨t, ht, hmem, rfl⟩
    apply sSup_le
    rintro _ ⟨r, hr, rfl⟩
    exact ENNReal.ofReal_le_ofReal
      ((smul_sub_mem_iff_positiveDualRatios_le hc ha hb hb₀ ht).1 hmem r hr)

/-- The extended upper ratio is the inverse of the reverse lower ratio.
The extended inverse sends a zero lower ratio to infinity. -/
theorem upperRatio_eq_inv_lowerRatio
    (hc : (C : ConvexCone ℝ E).Salient) (ha : a ∈ C) (hb : b ∈ C)
    (ha₀ : a ≠ 0) :
    C.upperRatio a b = (ENNReal.ofReal (C.lowerRatio b a))⁻¹ := by
  have hpos {t : ℝ} (ht : 0 ≤ t) (hm : t • b - a ∈ C) : 0 < t := by
    apply lt_of_le_of_ne ht
    intro hz
    apply hc a ha ha₀
    change -a ∈ C
    simpa only [← hz, zero_smul, zero_sub] using hm
  have hn := (lowerRatio_mem_of_salient hc hb ha ha₀).1
  rcases hn.lt_or_eq with hr | hr
  · rw [← ENNReal.ofReal_inv_of_pos hr]
    obtain ⟨hmin, hleast⟩ := inv_lowerRatio_isLeast_upperScale_of_salient hc ha hb ha₀ hr
    apply le_antisymm
    · exact sInf_le ⟨_, hmin.1.le, hmin.2, rfl⟩
    · apply le_sInf
      rintro _ ⟨t, ht, hm, rfl⟩
      exact ENNReal.ofReal_le_ofReal (hleast ⟨hpos ht hm, hm⟩)
  · have hemp :
        {r : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ t • b - a ∈ C ∧ r = ENNReal.ofReal t} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨t, ht, hm, _⟩
      have hp := hpos ht hm
      have hs := C.smul_mem hm (inv_nonneg.mpr ht)
      have hcomp : b - t⁻¹ • a ∈ C := by
        simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hp.ne', one_smul] using hs
      have hle : t⁻¹ ≤ C.lowerRatio b a :=
        le_csSup (lowerRatio_bddAbove_of_salient hc ha ha₀) ⟨(inv_pos.mpr hp).le, hcomp⟩
      rw [← hr] at hle
      exact (not_le_of_gt (inv_pos.mpr hp)) hle
    rw [upperRatio, hemp, sInf_empty, ← hr, ENNReal.ofReal_zero, ENNReal.inv_zero]

/-- The product of the attained lower scales controls all two-functional
cross products, and conversely. This formulation makes sense at the
boundary without requiring that any particular dual ratio be attained. -/
theorem one_le_mul_lowerRatios_iff_dual_cross
    (hC : (C : ConvexCone ℝ E).Salient) (ha : a ∈ C) (ha₀ : a ≠ 0)
    (hb : b ∈ C) (hb₀ : b ≠ 0) {k : ℝ} (hk : 0 < k) :
    1 ≤ k * (C.lowerRatio a b * C.lowerRatio b a) ↔
      ∀ f g : StrongDual ℝ E, (∀ z ∈ C, 0 ≤ f z) → (∀ z ∈ C, 0 ≤ g z) →
        f a * g b ≤ k * (f b * g a) := by
  obtain ⟨hm, hma⟩ := lowerRatio_mem_of_salient hC ha hb hb₀
  obtain ⟨hn, hnb⟩ := lowerRatio_mem_of_salient hC hb ha ha₀
  constructor
  · intro h f g hf hg
    have hf' := hf _ hnb
    have hg' := hg _ hma
    rw [map_sub, map_smul, smul_eq_mul, sub_nonneg] at hf' hg'
    calc
      f a * g b ≤ (k * (C.lowerRatio a b * C.lowerRatio b a)) * (f a * g b) :=
        le_mul_of_one_le_left (mul_nonneg (hf _ ha) (hg _ hb)) h
      _ = k * ((C.lowerRatio b a * f a) * (C.lowerRatio a b * g b)) := by ring
      _ ≤ k * (f b * g a) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hf' hg' (mul_nonneg hm (hg _ hb)) (hf _ hb)) hk.le
  · intro h
    obtain ⟨f₀, hf₀, hf₀b⟩ := exists_positive_functional_of_salient hC hb hb₀
    obtain ⟨g₀, hg₀, hg₀a⟩ := exists_positive_functional_of_salient hC ha ha₀
    have hlo {r s : ℝ} (hr : r ∈ C.positiveDualRatios a b)
        (hs : s ∈ C.positiveDualRatios b a) : 1 ≤ k * (r * s) := by
      obtain ⟨f, hf, hfb, rfl⟩ := hr
      obtain ⟨g, hg, hga, rfl⟩ := hs
      rw [div_mul_div_comm, ← mul_div_assoc, le_div_iff₀ (mul_pos hfb hga), one_mul]
      simpa only [mul_comm] using h g f hg hf
    have hrnon : (C.positiveDualRatios a b).Nonempty := ⟨_, f₀, hf₀, hf₀b, rfl⟩
    have hsnon : (C.positiveDualRatios b a).Nonempty := ⟨_, g₀, hg₀, hg₀a, rfl⟩
    have bound_lowerRatio {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hy0 : y ≠ 0)
        (hnon : (C.positiveDualRatios x y).Nonempty) {c : ℝ} (hc : 0 < c)
        (hge : ∀ r ∈ C.positiveDualRatios x y, 1 ≤ c * r) :
        1 ≤ c * C.lowerRatio x y := by
      have hbnd : 1 / c ≤ C.lowerRatio x y := by
        rw [lowerRatio_eq_sInf_positiveDualRatios hC hx hy hy0]
        exact le_csInf hnon fun r hr =>
          (div_le_iff₀ hc).2 (by simpa only [mul_comm] using hge r hr)
      simpa only [mul_comm] using (div_le_iff₀ hc).1 hbnd
    have hp {s : ℝ} (hs : s ∈ C.positiveDualRatios b a) :
        1 ≤ k * (C.lowerRatio a b * s) := by
      have hspos : 0 < s := by
        have hsn : 0 ≤ s := by
          obtain ⟨g, hg, hga, rfl⟩ := hs
          exact div_nonneg (hg _ hb) hga.le
        rcases hsn.lt_or_eq with hspos' | hz
        · exact hspos'
        · have hf := hlo (r := f₀ a / f₀ b) ⟨f₀, hf₀, hf₀b, rfl⟩ hs
          rw [← hz, mul_zero, mul_zero] at hf
          linarith
      simpa only [mul_left_comm, mul_comm, mul_assoc] using
        bound_lowerRatio ha hb hb₀ hrnon (mul_pos hk hspos) fun r hr => by
          simpa only [mul_left_comm, mul_comm, mul_assoc] using hlo hr hs
    have hmpos : 0 < C.lowerRatio a b := by
      rcases hm.lt_or_eq with hp' | hz
      · exact hp'
      · have hh := hp (s := g₀ b / g₀ a) ⟨g₀, hg₀, hg₀a, rfl⟩
        rw [← hz, zero_mul, mul_zero] at hh
        linarith
    simpa only [mul_assoc] using
      bound_lowerRatio hb ha ha₀ hsnon (mul_pos hk hmpos) fun s hs => by
        simpa only [mul_assoc] using hp hs

/-- The universal two-functional cross inequalities define a closed set
of pairs. This closed set includes zero coordinates, but the order-scale
characterization is used only on nonzero cone vectors. -/
theorem isClosed_dual_cross (C : ProperCone ℝ E) (k : ℝ) :
    IsClosed {p : E × E | ∀ f g : StrongDual ℝ E,
      (∀ z ∈ C, 0 ≤ f z) → (∀ z ∈ C, 0 ≤ g z) →
      f p.1 * g p.2 ≤ k * (f p.2 * g p.1)} := by
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun f => isClosed_iInter fun g =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  apply isClosed_le <;> fun_prop

/-- A fixed finite projective bound passes to nonzero cone limits, even
when the limits lie on the boundary. The approximating pairs need not
stay a uniform distance from zero. -/
theorem one_le_mul_lowerRatios_of_tendsto
    (hC : (C : ConvexCone ℝ E).Salient) (ha : a ∈ C) (ha₀ : a ≠ 0)
    (hb : b ∈ C) (hb₀ : b ≠ 0) {k : ℝ} (hk : 0 < k)
    {ι : Type*} {l : Filter ι} [l.NeBot] {u v : ι → E}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (h : ∀ᶠ i in l, u i ∈ C ∧ u i ≠ 0 ∧ v i ∈ C ∧ v i ≠ 0 ∧
      1 ≤ k * (C.lowerRatio (u i) (v i) * C.lowerRatio (v i) (u i))) :
    1 ≤ k * (C.lowerRatio a b * C.lowerRatio b a) := by
  apply (one_le_mul_lowerRatios_iff_dual_cross hC ha ha₀ hb hb₀ hk).2
  apply (C.isClosed_dual_cross k).mem_of_tendsto (hu.prodMk_nhds hv)
  filter_upwards [h] with i hi
  exact (one_le_mul_lowerRatios_iff_dual_cross hC hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hk).1
    hi.2.2.2.2

end ProperCone
