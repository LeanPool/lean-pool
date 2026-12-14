/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options

/-! Comparing infima and class choices when option values agree below a threshold. -/

public section

namespace FPPCurvature

theorem equal_iInf_of_lt {ι : Type*} {f g : ι → EReal} {T : EReal}
    (h : ∀ i, f i < T ∨ g i < T → f i = g i)
    (hT : (⨅ i, f i) < T ∨ (⨅ i, g i) < T) :
    (⨅ i, f i) = ⨅ i, g i := by
  have oneWay {p q : ι → EReal} (hp : (⨅ i, p i) < T)
      (hpq : ∀ i, p i < T → p i = q i) : (⨅ i, q i) ≤ ⨅ i, p i := by
    by_contra! hlt
    have hex : (⨅ i, p i) < min T (⨅ i, q i) := lt_min hp hlt
    obtain ⟨i, hi⟩ := iInf_lt_iff.mp hex
    have he := hpq i (hi.trans_le (min_le_left _ _))
    exact (not_lt_of_ge (iInf_le q i)) (he ▸ hi.trans_le (min_le_right _ _))
  have hfg : ∀ i, f i < T → f i = g i := fun i hi => h i (Or.inl hi)
  have hgf : ∀ i, g i < T → g i = f i := fun i hi => (h i (Or.inr hi)).symm
  rcases hT with hf | hg
  · have hle := oneWay hf hfg
    exact (oneWay (hle.trans_lt hf) hgf).antisymm hle
  · have hle := oneWay hg hgf
    exact hle.antisymm (oneWay (hle.trans_lt hg) hfg)

private theorem equal_cap_eq {x x' T : EReal} (h : x < T ∨ x' < T → x = x') :
    min x T = min x' T := by
  by_cases hx : x < T ∨ x' < T
  · rw [h hx]
  · have h₁ : T ≤ x := le_of_not_gt fun h => hx (Or.inl h)
    have h₂ : T ≤ x' := le_of_not_gt fun h => hx (Or.inr h)
    rw [min_eq_right h₁, min_eq_right h₂]

private theorem equal_lt_iff_cap_lt {x y T : EReal} (h : min x y < T) :
    x < y ↔ min x T < min y T := by
  constructor
  · intro hxy
    rw [min_eq_left hxy.le] at h
    rw [min_eq_left h.le]
    exact lt_min hxy h
  · intro hxy
    apply lt_of_not_ge
    intro hyx
    exact (not_le_of_gt hxy) (min_le_min_right _ hyx)

theorem equal_min_and_label {A B A' B' T : EReal}
    (hA : A < T ∨ A' < T → A = A') (hB : B < T ∨ B' < T → B = B')
    (hT : min A B < T ∨ min A' B' < T) :
    min A B = min A' B' ∧ (A < B ↔ A' < B') := by
  have hcap : min (min A B) T = min (min A' B') T := by
    calc
      _ = min (min A T) (min B T) := by ac_rfl
      _ = min (min A' T) (min B' T) := by rw [equal_cap_eq hA, equal_cap_eq hB]
      _ = _ := by ac_rfl
  have hcapLt : ∀ {x : EReal}, min x T < T ↔ x < T := by
    intro x
    exact ⟨fun h => (min_lt_iff.mp h).resolve_right (lt_irrefl _),
      fun h => (min_le_left _ _).trans_lt h⟩
  have ht : min A B < T ∧ min A' B' < T := by
    rcases hT with h | h
    · exact ⟨h, hcapLt.mp (hcap ▸ hcapLt.mpr h)⟩
    · exact ⟨hcapLt.mp (hcap.symm ▸ hcapLt.mpr h), h⟩
  refine ⟨?_, ?_⟩
  · simpa only [min_eq_left ht.1.le, min_eq_left ht.2.le] using hcap
  · rw [equal_lt_iff_cap_lt ht.1, equal_lt_iff_cap_lt ht.2, equal_cap_eq hA, equal_cap_eq hB]

theorem equal_chargedInf_of_lt {ι : Type*} {f g : Cls → ι → Bool → EReal}
    {lab lab' : ι → Bool} {T : EReal}
    (h : ∀ J i e, f J i e < T ∨ g J i e < T → f J i e = g J i e)
    (hl : ∀ i e, (lab i = true ↔ f .A i e < f .B i e) ∧
      (lab' i = true ↔ g .A i e < g .B i e))
    (hT : (⨅ i, min (f .A i (lab i)) (f .B i (lab i))) < T ∨
      (⨅ i, min (g .A i (lab' i)) (g .B i (lab' i))) < T) :
    (⨅ i, min (f .A i (lab i)) (f .B i (lab i))) =
      ⨅ i, min (g .A i (lab' i)) (g .B i (lab' i)) := by
  refine equal_iInf_of_lt (fun i hi => ?_) hT
  have labels (e : Bool) (he : min (f .A i e) (f .B i e) < T ∨
      min (g .A i e) (g .B i e) < T) :=
    equal_min_and_label (h .A i e) (h .B i e) he
  rcases hi with hf | hg
  · have hh := labels (lab i) (Or.inl hf)
    have he : lab i = lab' i := Bool.eq_iff_iff.mpr
      ((hl i (lab i)).1.trans (hh.2.trans (hl i (lab i)).2.symm))
    exact hh.1.trans (by rw [he])
  · have hh := labels (lab' i) (Or.inr hg)
    have he : lab i = lab' i := Bool.eq_iff_iff.mpr
      ((hl i (lab' i)).1.trans (hh.2.trans (hl i (lab' i)).2.symm))
    exact (show min (f .A i (lab i)) (f .B i (lab i)) =
      min (f .A i (lab' i)) (f .B i (lab' i)) by rw [he]).trans hh.1

theorem equal_iInf_translate_int (f : ℤ → EReal) (s : ℤ) :
    (⨅ x : ℤ, f (x + s)) = ⨅ x : ℤ, f x := by
  exact (Equiv.addRight s).iInf_congr fun _ => rfl

end FPPCurvature
