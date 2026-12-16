/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Shift.Defs
import LeanPool.FPPFluctuations.Shift.Explore.Realization
import LeanPool.FPPFluctuations.Shift.Explore.Extend
import LeanPool.FPPFluctuations.Shift.Explore.Labels
import LeanPool.FPPFluctuations.Explore.CopyCoupling
import LeanPool.FPPFluctuations.Explore.Product
import LeanPool.FPPFluctuations.Array.Locality
import LeanPool.FPPFluctuations.Strip.Metric
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The exploration coupling in Proposition `shift`, `paper/growth.tex`, lines 132–138. -/

public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper Set MeasureTheory

namespace FPPFluctuations.Shift

open Strip

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem exploration_exhausts {I : Type*} (s : ℕ → I × Bool)
    (hinj : Function.Injective (Prod.fst ∘ s)) (f : I × Bool → ℝ)
    (hfin : ∀ t, {p | f p ≤ t}.Finite)
    (hmin : ∀ k p, (∀ l < k, (s l).1 ≠ p.1) → f (s k) ≤ f p)
    (i : I) : ∃ k, (s k).1 = i := by
  by_contra! h
  have hs : (range s).Finite := (hfin (f (i, true))).subset (by
    rintro _ ⟨k, rfl⟩
    exact hmin k (i, true) (fun l _ => h l))
  exact (infinite_range_of_injective (fun k l hkl => hinj (congrArg Prod.fst hkl))) hs

private theorem exploration_prefix_min (m M : ℝ) (X : Setting.{u} 1)
    (A : Array.SquareArray X.toNoiseModel) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b)
    (c : ℝ)
    (ht : ∀ᵐ ξ ∂(Measure.infinitePi fun _ : ℤ × ℤ => A.ν), ∀ i, relevantCell n i →
      explorationCellTime M (X.ρ (A.glue ξ)) n (pt 0 a) i ≠
        explorationCellTime M (X.ρ (A.glue ξ)) n (pt 0 b) i + c) :
    ∃ π : Measure ((ℤ × ℤ → A.Ξ) × (ℤ × ℤ → A.Ξ)),
      π.map Prod.fst = Measure.infinitePi (fun _ => A.ν) ∧
      π.map Prod.snd = Measure.infinitePi (fun _ => A.ν) ∧
      ∀ᵐ q ∂π, ∃ lab : ℤ × ℤ → Bool,
        (∀ i, relevantCell n i → lab i = true →
          ∃ x ∈ cellK n i, (frameOf X hm hX n a b hn hab (A.glue q.1)).IsTypeA c x) ∧
        (∀ i, relevantCell n i → lab i = false →
          ∃ x ∈ cellK n i, (frameOf X hm hX n a b hn hab (A.glue q.1)).IsTypeB c x) ∧
        (∀ i, relevantCell n i →
          q.2 (dest lab i) = q.1 i ∨ lab (i + (0, 1)) ≠ lab i ∨ lab (i - (0, 1)) ≠ lab i) := by
  classical
  let I := ExplorationIndex n
  let s : Set (ℤ × ℤ) := {i | relevantCell n i}
  have hn0 := zero_le_one.trans hn
  have : Infinite I := explorationIndex_infinite n hn0
  let enc : Encodable I := Encodable.ofCountable I
  have : Encodable I := enc
  let rank : I × Bool → ℕ := explorationRank
  have hr : Function.Injective rank := explorationRank_injective
  let μ := Measure.infinitePi fun _ : ℤ × ℤ => A.ν
  let μI := Measure.infinitePi fun _ : I => A.ν
  obtain ⟨ξ, hg⟩ := A.ae_good.exists
  let d := ξ (0, 0)
  have hd : d ∈ A.goodCell := hg (0, 0)
  let scores : ExplorationScores I A.Ξ := fun _ prev v =>
    explorationScore M (explorationDensity X A M d prev v) a b c
  have hs (k : ℕ) (prev : Fin k → I) (p : I × Bool) :
      AEMeasurable (fun v => scores k prev v p) (Measure.infinitePi fun _ : Fin k => A.ν) :=
    exploration_searchScore_aemeasurable X A hm hX hn0 d a b c k prev p
  let version : ExplorationScores I A.Ξ := fun k prev v p => (hs k prev p).mk _ v
  have hvm (k : ℕ) (prev : Fin k → I) (p : I × Bool) :
      Measurable (fun v => version k prev v p) := (hs k prev p).measurable_mk
  let step := explorationStep rank hr version
  let dst (p : I × Bool) : I :=
    ⟨if p.2 then p.1.val + (0, 1) else p.1.val, exploration_relevant_add_step p.1 p.2⟩
  let sel (k : ℕ) (v : Fin k → A.Ξ) : I × I := ((step k v).1, dst (step k v))
  have hsel (k : ℕ) (p : I × I) : MeasurableSet {v | sel k v = p} := by
    have he : {v | sel k v = p} =
        ⋃ r : I × Bool, {v | step k v = r} ∩ {v | (r.1, dst r) = p} := by
      ext v
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      constructor
      · exact fun h => ⟨step k v, rfl, h⟩
      · rintro ⟨r, hr', h⟩
        simpa only [sel, hr'] using h
    rw [he]
    exact MeasurableSet.iUnion fun r =>
      (explorationStep_measurableSet rank hr version hvm k r).inter (MeasurableSet.const _)
  have hfresh (k : ℕ) (v : Fin k → A.Ξ) (j : Fin k) :
      (sel k v).1 ≠ (sel j (fun l => v (Fin.castLE (le_of_lt j.isLt) l))).1 := by
    intro he
    exact explorationStep_fresh rank hr version k v ⟨j, he.symm⟩
  let R := Explore.oldRule sel hsel hfresh
  obtain ⟨πI, h₁, h₂, hc⟩ := Explore.exists_copy_coupling A.ν sel hsel hfresh
  obtain ⟨π, hπ₁, hπ₂, hπI⟩ := exploration_extend_coupling s A.ν πI h₁ h₂
  have hμ : MeasurePreserving Prod.fst π μ := ⟨measurable_fst, hπ₁⟩
  have hres : MeasurePreserving (s.domRestrict (π := fun _ => A.Ξ)) μ μI :=
    Explore.measurePreserving_array_project A.ν Subtype.val Subtype.val_injective
  have hmI : MeasurePreserving (Prod.map (s.domRestrict (π := fun _ => A.Ξ)) s.domRestrict) π πI :=
    ⟨hres.measurable.prodMap hres.measurable, hπI⟩
  have hv := exploration_ae_score_versions A.ν R scores version
    (fun k prev p => (hs k prev p).ae_eq_mk.symm)
  refine ⟨π, hπ₁, hπ₂, ?_⟩
  filter_upwards [hμ.quasiMeasurePreserving.ae A.ae_good, hμ.quasiMeasurePreserving.ae ht,
    (hres.comp hμ).quasiMeasurePreserving.ae hv, hmI.quasiMeasurePreserving.ae hc] with q hgood
      htie hver hcopy
  let W := s.domRestrict q.1
  let run (k : ℕ) := step k (Explore.readPrefix R W k)
  let Fr := frameOf X hm hX n a b hn hab (A.glue q.1)
  let lab := explorationLab Fr c
  have hprevious (k : ℕ) :
      explorationPrev rank hr version k (Explore.readPrefix R W k) = fun j : Fin k => (run j).1 :=
        rfl
  have hmin (k : ℕ) (p : I × Bool) (hp : ∀ l < k, (run l).1 ≠ p.1) :
      explorationScore M Fr.σ a b c (run k) ≤ explorationScore M Fr.σ a b c p := by
    have hp' : p.1 ∉ range (explorationPrev rank hr version k (Explore.readPrefix R W k)) := by
      rw [hprevious]
      rintro ⟨j, hj⟩
      exact hp j j.isLt hj
    exact explorationStep_original_min X A hm hX hn0 hd a b c rank hr version q.1 hgood k
      (Explore.readPrefix R W k) (exploration_readPrefix_eq R W k)
      (hver k (explorationPrev rank hr version k (Explore.readPrefix R W k))) p hp'
  have hinj : Function.Injective (Prod.fst ∘ run) := by
    intro k l he
    rcases lt_trichotomy k l with h | h | h
    · exact (Explore.readIndex_ne_of_lt R W h he.symm).elim
    · exact h
    · exact (Explore.readIndex_ne_of_lt R W h he).elim
  have hex (i : I) : ∃ k, (run k).1 = i :=
    exploration_exhausts run hinj _ (explorationScore_finite Fr.bounds hn0 a b c) hmin i
  have hlab (k : ℕ) : lab (run k).1 = (run k).2 := by
    apply explorationLab_eq_source Fr c (run k) (htie _ (run k).1.property)
    exact hmin k _ fun l hl h => Explore.readIndex_ne_of_lt R W hl h.symm
  have hdst (k : ℕ) : (dst (run k)).val = dest lab (run k).1 := by
    change (if (run k).2 then (run k).1.val + (0, 1) else (run k).1.val) = _
    rw [dest, hlab]
  refine ⟨lab, fun i hi h => explorationLab_typeA Fr c i hi h,
    fun i hi h => explorationLab_typeB Fr c i hi h (htie i hi), ?_⟩
  intro i hi
  obtain ⟨k, hk⟩ := hex ⟨i, hi⟩
  have hik : (run k).1.val = i := congrArg Subtype.val hk
  by_cases hf : ∀ l < k, dst (run l) ≠ dst (run k)
  · left
    have h := hcopy k hf
    change q.2 (dst (run k)).val = q.1 (run k).1.val at h
    rwa [hdst, hik] at h
  · right
    push Not at hf
    obtain ⟨l, hl, hle⟩ := hf
    have hne : (run l).1.val ≠ i := by
      intro he
      exact Explore.readIndex_ne_of_lt R W hl (Subtype.ext (hik.trans he.symm))
    refine exploration_dest_conflict lab hne ?_
    have he := congrArg Subtype.val hle
    rwa [hdst, hdst, hik] at he

theorem ae_exists_shift_coupling (m M : ℝ) (X : Setting.{u} 1) (A : Array.SquareArray
  X.toNoiseModel)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) :
    ∀ᵐ c, ∃ π : Measure ((ℤ × ℤ → A.Ξ) × (ℤ × ℤ → A.Ξ)),
      π.map Prod.fst = Measure.infinitePi (fun _ => A.ν) ∧
      π.map Prod.snd = Measure.infinitePi (fun _ => A.ν) ∧
      ∀ᵐ q ∂π, ∃ lab : ℤ × ℤ → Bool,
        (∀ i, relevantCell n i → lab i = true →
          ∃ x ∈ cellK n i, (frameOf X hm hX n a b hn hab (A.glue q.1)).IsTypeA c x) ∧
        (∀ i, relevantCell n i → lab i = false →
          ∃ x ∈ cellK n i, (frameOf X hm hX n a b hn hab (A.glue q.1)).IsTypeB c x) ∧
        (∀ i, relevantCell n i →
          q.2 (dest lab i) = q.1 i ∨ lab (i + (0, 1)) ≠ lab i ∨ lab (i - (0, 1)) ≠ lab i) := by
  let ρ := fun (ξ : ℤ × ℤ → A.Ξ) => X.ρ (A.glue ξ)
  have hρ : Measurable (Function.uncurry ρ) :=
    X.measurable_ρ.comp ((A.measurable_glue.comp measurable_fst).prodMk measurable_snd)
  have hb (ξ : ℤ × ℤ → A.Ξ) : DensityBounds m M (ρ ξ) :=
    (frameOf X hm hX n a b hn hab (A.glue ξ)).bounds
  have hn0 := zero_le_one.trans hn
  filter_upwards [exploration_ae_cellTime_ne (Measure.infinitePi fun _ : ℤ × ℤ => A.ν)
    hρ hb (pt 0 a) (pt 0 b) (pt_zero_mem_strip hn0 a) (pt_zero_mem_strip hn0 b)] with c ht
  exact exploration_prefix_min m M X A hm hX n a b hn hab c ht

end FPPFluctuations.Shift
