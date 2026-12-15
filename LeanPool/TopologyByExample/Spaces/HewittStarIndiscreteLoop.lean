/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import LeanPool.TopologyByExample.Spaces.Circle
import LeanPool.TopologyByExample.Theorems.ArcPathTools
public import LeanPool.TopologyByExample.Theorems.HasClosedPoint
public import LeanPool.TopologyByExample.Theorems.HewittBaseCondensation

/-!
# Hewitt star indiscrete loop

We first construct a regular, Hausdorff, strongly connected, arc-connected, locally path connected,
countably metacompact space `TopologyByExample.HewittStarIndiscreteLoop.BaseSpace`: the Hewitt
star condensation over `Circle` anchored at `base (-1)` in which every raw point outside
`{base 1, base (-1)}` is connected to `base (-1)` by three distinct copies of
`TopologyByExample.BernsteinNiemytzkiCorkscrew.Space` (no corkscrew end is attached to `base 1`).

We then form `TopologyByExample.HewittStarIndiscreteLoop` by blowing up the single point `base 1`
into an indiscrete pair `{of (base 1), twin}` via the induced topology along
`proj : HewittStarIndiscreteLoop → BaseSpace` (`of x ↦ x`, `twin ↦ base 1`).

* `of (base 1)` and `twin` are distinct inseparable points, so the space is not T₀.
* Pulling back the topology of the regular, countably metacompact space `BaseSpace` along the
  surjection `proj` preserves regularity, strong connectedness, local path connectedness, and
  countable metacompactness.
* The space is not completely regular, as it is strongly connected yet separates `of (base 1)` from
  the closed set `{of (base (-1))}` topologically.
* The blown-up pair `{of (base 1), twin}` is joined by an injective loop going once around `Circle`,
  and all other distinct pairs lift injective paths in `BaseSpace`, making the space arc connected.
* Because no corkscrew end is attached to `base 1`, inside `proj ⁻¹' W₀` (grown from the open right
  semicircle `Re(z) > 0`), any injective path from `of (base 1)` to `twin` must leave `base 1` and
  therefore cross some horizontal cut-point `base p_s` (`s ≠ 0`, unique preimage under `proj`)
  twice, so the space is not locally arc connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Cardinal unitInterval

namespace TopologyByExample

namespace HewittStarIndiscreteLoop

open HewittBaseCondensation DoubleJones

/-! ### The regular star-condensed circle base -/

/-- Raw points of the condensation over `Circle` outside `{base 1, base (-1)}`. -/
abbrev Attachable :=
  {x : RawPoint Circle // x ≠ .base (1 : Circle) ∧ x ≠ .base (-1 : Circle)}

/-- The attachable raw points have the same cardinality as `Circle ⊕ ℝ`. -/
theorem cardinal_attachable : #Attachable = #(Circle ⊕ ℝ) := by
  apply le_antisymm
  · exact (Cardinal.mk_subtype_le _).trans (cardinal_rawPoint Circle).le
  · exact Cardinal.mk_le_of_injective
      (f := fun i : Circle ⊕ ℝ ↦
        (⟨.cork i 0 (Niemytzki.axisPt 0),
          ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩⟩ : Attachable))
      fun _ _ h ↦ by
        have := congrArg Subtype.val h
        cases this
        rfl

/-- A fixed bijection attaching three distinct Bernstein–Niemytzki corkscrew copies to every
attachable raw point. -/
def starEnum : (Circle ⊕ ℝ) ≃ Fin 3 × Attachable :=
  Classical.choice (Cardinal.eq.mp (by
    have hc : 𝔠 ≤ #(Circle ⊕ ℝ) :=
      Cardinal.mk_real.symm.le.trans (Cardinal.mk_le_of_injective Sum.inr_injective)
    have hinf : ℵ₀ ≤ #(Circle ⊕ ℝ) :=
      Cardinal.aleph0_le_continuum.trans hc
    rw [Cardinal.mk_prod, cardinal_attachable]
    simp only [Cardinal.lift_uzero]
    have h3le : #(Fin 3) ≤ #(Circle ⊕ ℝ) := Cardinal.mk_le_aleph0.trans hinf
    exact (Cardinal.mul_eq_right hinf h3le (Cardinal.mk_ne_zero (Fin 3))).symm))

/-- The star attachment map: every corkscrew copy `i` joins `(starEnum i).2.val` at `.pos` to
`.base (-1)` at `.neg`, never touching `base 1`. -/
def starAttach (i : Circle ⊕ ℝ) : RawPoint Circle × RawPoint Circle :=
  ((starEnum i).2.val, .base (-1 : Circle))

/-- The underlying regular star-condensed circle before blowing up `base 1`. -/
abbrev BaseSpace : Type :=
  HewittBaseCondensation.Condensed Circle starAttach

/-- The anchor point `base starAttach (-1)` in `BaseSpace`. -/
def anchorPt : BaseSpace :=
  base starAttach (-1 : Circle)

/-- The unattached point `base starAttach 1` in `BaseSpace` that will be blown up. -/
def blownPt : BaseSpace :=
  base starAttach (1 : Circle)

private theorem blownPt_ne_anchorPt : blownPt ≠ anchorPt := fun h ↦
  TopologyByExample.Circle.one_ne_neg_one (base_injective h)

private theorem locallyPathConnectedSpace_base : LocallyPathConnectedSpace BaseSpace := by
  let _ : LocallyPathConnectedSpace Circle := TopologyByExample.Circle.locallyPathConnectedSpace
  infer_instance

private theorem countablyMetacompactSpace_base : CountablyMetacompactSpace BaseSpace :=
  countablyMetacompactSpace_condensed

private theorem stronglyConnectedSpace_base : StronglyConnectedSpace BaseSpace := by
  refine ⟨fun f x y ↦ ?_⟩
  have hnon1 (z : BaseSpace) (hz1 : z ≠ blownPt) : f z = f anchorPt := by
    by_cases hza : z = anchorPt
    · exact congrArg f hza
    · have hne1 : z.toRaw ≠ .base (1 : Circle) := fun h ↦ hz1 (Condensed.ext h)
      have hne2 : z.toRaw ≠ .base (-1 : Circle) := fun h ↦ hza (Condensed.ext h)
      let i := starEnum.symm (0, ⟨z.toRaw, hne1, hne2⟩)
      have h := BernsteinNiemytzkiCorkscrew.ideal_values_eq
        (f.comp ⟨copy starAttach i, continuous_copy i⟩)
      change f (copy starAttach i .neg) = f (copy starAttach i .pos) at h
      have hpos : copy starAttach i .pos = z := Condensed.ext (by
        change (starEnum i).2.val = z.toRaw
        simp [i])
      rw [hpos] at h
      exact h.symm
  have hblown : f blownPt = f anchorPt := by
    let a : ℕ → Circle := fun n ↦ Circle.exp (1 / ((n : ℝ) + 4))
    have ha_tend : Tendsto a atTop (𝓝 (1 : Circle)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 4) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 4)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp h1
      have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 4)) atTop (𝓝 0) :=
        hinv.congr fun n ↦ (one_div _).symm
      have h0 : Circle.exp (0 : ℝ) = (1 : Circle) := by simp
      rw [← h0]
      exact (Circle.exp.continuous.tendsto 0).comp hdiv
    have hfa : ∀ n : ℕ, f (base starAttach (a n)) = f anchorPt := by
      intro n
      apply hnon1
      intro hEq
      have ha1 : a n = 1 := base_injective hEq
      have hlt : (1 : ℝ) - 0 < 2 * Real.pi := by linarith [Real.two_le_pi]
      have hmem : 1 / ((n : ℝ) + 4) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
      have h0 : Circle.exp (0 : ℝ) = (1 : Circle) := by simp
      have heq := Circle.exp_injOn_Icc hlt hmem ⟨le_rfl, zero_le_one⟩ (ha1.trans h0.symm)
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
      linarith
    have ht1 : Tendsto (fun n ↦ f (base starAttach (a n))) atTop (𝓝 (f blownPt)) :=
      ((f.continuous.comp continuous_base).tendsto 1).comp ha_tend
    have ht2 : Tendsto (fun n ↦ f (base starAttach (a n))) atTop (𝓝 (f anchorPt)) := by
      simp [hfa]
    exact tendsto_nhds_unique ht1 ht2
  have hconst (z : BaseSpace) : f z = f anchorPt := by
    by_cases hz : z = blownPt
    · exact hz ▸ hblown
    · exact hnon1 z hz
  exact (hconst x).trans (hconst y).symm

private def CleanFor (i : Circle ⊕ ℝ) (z : BaseSpace) : Prop :=
  ∀ (k : ℤ) (w : Niemytzki), z.toRaw ≠ .cork i k w

private theorem exists_clean_copy (z : Attachable) (a b : BaseSpace) :
    ∃ i : Circle ⊕ ℝ, (starEnum i).2 = z ∧ CleanFor i a ∧ CleanFor i b := by
  classical
  let idxOf (x : BaseSpace) : Option (Circle ⊕ ℝ) :=
    match x.toRaw with
    | .base _ => none
    | .cork j _ _ => some j
  let f : Fin 3 → Circle ⊕ ℝ := fun c ↦ starEnum.symm (c, z)
  have hf_inj : Function.Injective f := fun c₁ c₂ h ↦
    congrArg Prod.fst (starEnum.symm.injective h)
  have hbad : ∃ c : Fin 3, some (f c) ≠ idxOf a ∧ some (f c) ≠ idxOf b := by
    by_contra hall
    push Not at hall
    let g : Fin 3 → Option (Circle ⊕ ℝ) := fun c ↦ some (f c)
    have hg_inj : Function.Injective g := fun c₁ c₂ h ↦ hf_inj (Option.some.inj h)
    have hsub : ∀ c : Fin 3, g c ∈ ({idxOf a, idxOf b} : Finset (Option (Circle ⊕ ℝ))) := by
      intro c
      by_cases h1 : g c = idxOf a
      · exact Finset.mem_insert.mpr (Or.inl h1)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (hall c h1)))
    have hcard : Fintype.card (Fin 3) ≤
        ({idxOf a, idxOf b} : Finset (Option (Circle ⊕ ℝ))).card := by
      calc Fintype.card (Fin 3) = (Finset.univ.image g).card :=
            (Finset.card_image_of_injective _ hg_inj).symm
        _ ≤ ({idxOf a, idxOf b} : Finset (Option (Circle ⊕ ℝ))).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr fun c _ ↦ hsub c)
    have hle2 : ({idxOf a, idxOf b} : Finset (Option (Circle ⊕ ℝ))).card ≤ 2 :=
      Finset.card_le_two
    simp at hcard
    omega
  obtain ⟨c, hca, hcb⟩ := hbad
  refine ⟨f c, by simp [f], ?_, ?_⟩
  · intro k w hEq; exact hca (by simp [idxOf, hEq])
  · intro k w hEq; exact hcb (by simp [idxOf, hEq])

private theorem copy_injective_of_clean {i : Circle ⊕ ℝ}
    (hclean : CleanFor i ⟨(starAttach i).1⟩) :
    Function.Injective (copy starAttach i) := by
  intro t₁ t₂ hEq
  cases t₁ with
  | neg =>
    cases t₂ with
    | neg => rfl
    | pos => exact ((starEnum i).2.property.2 (congrArg Condensed.toRaw hEq).symm).elim
    | point k w => have := congrArg Condensed.toRaw hEq; cases this
  | pos =>
    cases t₂ with
    | neg => exact ((starEnum i).2.property.2 (congrArg Condensed.toRaw hEq)).elim
    | pos => rfl
    | point k w => exact (hclean k w (congrArg Condensed.toRaw hEq)).elim
  | point k₁ w₁ =>
    cases t₂ with
    | neg => have := congrArg Condensed.toRaw hEq; cases this
    | pos => exact (hclean k₁ w₁ (congrArg Condensed.toRaw hEq).symm).elim
    | point k₂ w₂ => have := congrArg Condensed.toRaw hEq; cases this; rfl

private theorem arcConnectedSpace_base : ArcConnectedSpace BaseSpace := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have hneg_pos : (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos :=
    fun h ↦ by cases h
  obtain ⟨pUp, hpUp⟩ :=
    BernsteinNiemytzkiCorkscrew.arcConnectedSpace.exists_injective_path .neg .pos hneg_pos
  obtain ⟨pDown, hpDown⟩ :=
    BernsteinNiemytzkiCorkscrew.arcConnectedSpace.exists_injective_path .pos .neg hneg_pos.symm
  have hbase_to_cork (u : Circle) (j : Circle ⊕ ℝ) (k : ℤ) (w : Niemytzki) :
      ∃ p : Path (base starAttach u) ⟨.cork j k w⟩, Function.Injective p := by
    let z : BaseSpace := ⟨.cork j k w⟩
    have hz_att : z.toRaw ≠ .base 1 ∧ z.toRaw ≠ .base (-1) :=
      ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩
    obtain ⟨i, hi, hclean_z, _⟩ := exists_clean_copy ⟨z.toRaw, hz_att⟩ z z
    have hpos : copy starAttach i .pos = z :=
      Condensed.ext (show (starAttach i).1 = z.toRaw by rw [starAttach, hi])
    have hinj : Function.Injective (copy starAttach i) :=
      copy_injective_of_clean (by simpa [starAttach, hi] using hclean_z)
    let q₂ : Path anchorPt z := (pUp.map (continuous_copy i)).cast rfl hpos.symm
    have hq₂ : Function.Injective q₂ := hinj.comp hpUp
    by_cases hu : u = (-1 : Circle)
    · subst hu
      exact ⟨q₂, hq₂⟩
    · obtain ⟨c, hc⟩ := arcConnectedSpace_circle.exists_injective_path u (-1 : Circle) hu
      let q₁ : Path (base starAttach u) anchorPt := c.map continuous_base
      have hq₁ : Function.Injective q₁ := base_injective.comp hc
      have hmeet : ∀ s t : unitInterval, q₁ s = q₂ t → s = 1 ∧ t = 0 := by
        intro s t hEq
        change base starAttach (c s) = copy starAttach i (pUp t) at hEq
        have ht0 : pUp t = .neg := by
          cases ht : pUp t with
          | neg => rfl
          | pos =>
            rw [ht, hpos] at hEq
            have := congrArg Condensed.toRaw hEq
            cases this
          | point k' w' =>
            rw [ht] at hEq
            have := congrArg Condensed.toRaw hEq
            cases this
        have ht_zero : t = 0 := hpUp (ht0.trans pUp.source.symm)
        have hs_one : s = 1 := by
          rw [ht0] at hEq
          have hcs : c s = (-1 : Circle) := base_injective hEq
          exact hc (hcs.trans c.target.symm)
        exact ⟨hs_one, ht_zero⟩
      exact ⟨q₁.trans q₂, injective_path_trans q₁ q₂ hq₁ hq₂ hmeet⟩
  rcases x with ⟨rx⟩
  rcases y with ⟨ry⟩
  cases rx with
  | base u =>
    cases ry with
    | base v =>
      have huv : u ≠ v := fun h ↦ hxy (congrArg (base starAttach) h)
      obtain ⟨c, hc⟩ := arcConnectedSpace_circle.exists_injective_path u v huv
      exact ⟨c.map continuous_base, base_injective.comp hc⟩
    | cork j k w => exact hbase_to_cork u j k w
  | cork j₁ k₁ w₁ =>
    cases ry with
    | base v =>
      obtain ⟨p, hp⟩ := hbase_to_cork v j₁ k₁ w₁
      exact ⟨p.symm, fun s t h ↦ by simpa using congrArg unitInterval.symm (hp h)⟩
    | cork j₂ k₂ w₂ =>
      let x₀ : BaseSpace := ⟨.cork j₁ k₁ w₁⟩
      let y₀ : BaseSpace := ⟨.cork j₂ k₂ w₂⟩
      have hx_att : x₀.toRaw ≠ .base 1 ∧ x₀.toRaw ≠ .base (-1) :=
        ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩
      have hy_att : y₀.toRaw ≠ .base 1 ∧ y₀.toRaw ≠ .base (-1) :=
        ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩
      obtain ⟨i₁, hi₁, hclean₁x, hclean₁y⟩ := exists_clean_copy ⟨x₀.toRaw, hx_att⟩ x₀ y₀
      obtain ⟨i₂, hi₂, hclean₂x, hclean₂y⟩ := exists_clean_copy ⟨y₀.toRaw, hy_att⟩ x₀ y₀
      have hi_ne : i₁ ≠ i₂ := fun hEq ↦ hxy (by
        have h := congrArg (fun j ↦ (starEnum j).2.val) hEq
        rw [hi₁, hi₂] at h
        exact Condensed.ext h)
      have hpos₁ : copy starAttach i₁ .pos = x₀ :=
        Condensed.ext (show (starAttach i₁).1 = x₀.toRaw by rw [starAttach, hi₁])
      have hpos₂ : copy starAttach i₂ .pos = y₀ :=
        Condensed.ext (show (starAttach i₂).1 = y₀.toRaw by rw [starAttach, hi₂])
      have hinj₁ : Function.Injective (copy starAttach i₁) :=
        copy_injective_of_clean (by simpa [starAttach, hi₁] using hclean₁x)
      have hinj₂ : Function.Injective (copy starAttach i₂) :=
        copy_injective_of_clean (by simpa [starAttach, hi₂] using hclean₂y)
      let q₁ : Path x₀ anchorPt := (pDown.map (continuous_copy i₁)).cast hpos₁.symm rfl
      let q₂ : Path anchorPt y₀ := (pUp.map (continuous_copy i₂)).cast rfl hpos₂.symm
      have hmeet : ∀ s t : unitInterval, q₁ s = q₂ t → s = 1 ∧ t = 0 := by
        intro s t hEq
        change copy starAttach i₁ (pDown s) = copy starAttach i₂ (pUp t) at hEq
        have hboth_neg : pDown s = .neg ∧ pUp t = .neg := by
          cases h1 : pDown s with
          | neg =>
            cases h2 : pUp t with
            | neg => exact ⟨rfl, rfl⟩
            | pos =>
              rw [h1, h2, hpos₂] at hEq
              have := congrArg Condensed.toRaw hEq
              cases this
            | point k w =>
              rw [h1, h2] at hEq
              have := congrArg Condensed.toRaw hEq
              cases this
          | pos =>
            cases h2 : pUp t with
            | neg =>
              rw [h1, h2, hpos₁] at hEq
              have := congrArg Condensed.toRaw hEq
              cases this
            | pos =>
              rw [h1, h2, hpos₁, hpos₂] at hEq
              exact (hxy hEq).elim
            | point k w =>
              rw [h1, h2, hpos₁] at hEq
              exact (hclean₂x k w (congrArg Condensed.toRaw hEq)).elim
          | point k₁' w₁' =>
            cases h2 : pUp t with
            | neg =>
              rw [h1, h2] at hEq
              have := congrArg Condensed.toRaw hEq
              cases this
            | pos =>
              rw [h1, h2, hpos₂] at hEq
              exact (hclean₁y k₁' w₁' (congrArg Condensed.toRaw hEq).symm).elim
            | point k₂' w₂' =>
              rw [h1, h2] at hEq
              have := congrArg Condensed.toRaw hEq
              cases this
              exact (hi_ne rfl).elim
        exact ⟨hpDown (hboth_neg.1.trans pDown.target.symm),
          hpUp (hboth_neg.2.trans pUp.source.symm)⟩
      exact ⟨q₁.trans q₂, injective_path_trans q₁ q₂ (hinj₁.comp hpDown) (hinj₂.comp hpUp) hmeet⟩

end HewittStarIndiscreteLoop

/-! ### Blowing up `base 1` into an indiscrete pair -/

/-- The Hewitt star indiscrete loop: `HewittStarIndiscreteLoop.BaseSpace` with the unattached
point `base 1` blown up into an indiscrete pair `{of (base 1), twin}`. -/
inductive HewittStarIndiscreteLoop : Type where
  /-- A point of `BaseSpace`. -/
  | of (x : HewittStarIndiscreteLoop.BaseSpace)
  /-- The inseparable twin of `of (base 1)`. -/
  | twin

namespace HewittStarIndiscreteLoop

open HewittBaseCondensation DoubleJones

/-- Projection collapsing the indiscrete pair `{of blownPt, twin}` to `blownPt`. -/
def proj : HewittStarIndiscreteLoop → BaseSpace
  | .of x => x
  | .twin => blownPt

instance instTopologicalSpace : TopologicalSpace HewittStarIndiscreteLoop :=
  TopologicalSpace.induced proj inferInstance

instance : Nonempty HewittStarIndiscreteLoop := ⟨twin⟩

instance : Nontrivial HewittStarIndiscreteLoop := ⟨⟨of blownPt, twin, fun h ↦ by cases h⟩⟩

/-- `HewittStarIndiscreteLoop` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton HewittStarIndiscreteLoop :=
  not_subsingleton_iff_nontrivial.mpr inferInstance

theorem continuous_proj : Continuous proj := continuous_induced_dom

theorem continuous_of : Continuous of :=
  continuous_induced_rng.mpr continuous_id

theorem of_injective : Function.Injective of := fun _ _ h ↦ by cases h; rfl

theorem proj_surjective : Function.Surjective proj := fun x ↦ ⟨of x, rfl⟩

/-- `of blownPt` and `twin` are inseparable, so `HewittStarIndiscreteLoop` is not T₀. -/
theorem not_t0Space : ¬T0Space HewittStarIndiscreteLoop := by
  intro h
  have hinsep : Inseparable (of blownPt) twin := by
    rw [inseparable_iff_forall_isOpen]
    intro U hU
    obtain ⟨V, _, rfl⟩ := isOpen_induced_iff.mp hU
    rfl
  exact (fun hEq : of blownPt = twin ↦ by cases hEq) hinsep.eq

/-- `HewittStarIndiscreteLoop` is regular, inheriting regularity from `BaseSpace` via the induced
topology. -/
theorem regularSpace : RegularSpace HewittStarIndiscreteLoop :=
  IsInducing.regularSpace ⟨rfl⟩

/-- `HewittStarIndiscreteLoop` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace HewittStarIndiscreteLoop := by
  refine ⟨fun f x y ↦ ?_⟩
  have hbase : ∀ u v : BaseSpace, f (of u) = f (of v) :=
    stronglyConnectedSpace_base.apply_eq_apply (f.comp ⟨of, continuous_of⟩)
  have htwin : f twin = f (of blownPt) := by
    have hinsep : Inseparable twin (of blownPt) := by
      rw [inseparable_iff_forall_isOpen]
      intro U hU
      obtain ⟨V, _, rfl⟩ := isOpen_induced_iff.mp hU
      rfl
    exact (hinsep.map f.continuous).eq
  cases x with
  | of u =>
    cases y with
    | of v => exact hbase u v
    | twin => exact (hbase u blownPt).trans htwin.symm
  | twin =>
    cases y with
    | of v => exact htwin.trans (hbase blownPt v)
    | twin => rfl

/-- `HewittStarIndiscreteLoop` is not completely regular: it is strongly connected, yet
`of blownPt` does not belong to the closed set `{of anchorPt}`. -/
theorem not_completelyRegularSpace : ¬CompletelyRegularSpace HewittStarIndiscreteLoop := by
  intro hCR
  have hcl : IsClosed ({of anchorPt} : Set HewittStarIndiscreteLoop) := by
    have hEq : ({of anchorPt} : Set HewittStarIndiscreteLoop) = proj ⁻¹' {anchorPt} := by
      ext z
      cases z with
      | of x => simp [proj, of_injective.eq_iff]
      | twin => simp [proj, blownPt_ne_anchorPt]
    rw [hEq]
    exact isClosed_singleton.preimage continuous_proj
  have hnot : of blownPt ∉ ({of anchorPt} : Set HewittStarIndiscreteLoop) := fun h ↦
    blownPt_ne_anchorPt (of_injective h)
  obtain ⟨f, hf_cont, hf0, hf1⟩ := hCR.completely_regular (of blownPt) {of anchorPt} hcl hnot
  let g : C(HewittStarIndiscreteLoop, ℝ) := ⟨fun z ↦ (f z : ℝ), continuous_subtype_val.comp hf_cont⟩
  have heq := stronglyConnectedSpace.apply_eq_apply g (of blownPt) (of anchorPt)
  change (f (of blownPt) : ℝ) = (f (of anchorPt) : ℝ) at heq
  rw [hf0, hf1 rfl] at heq
  norm_num at heq

/-- `HewittStarIndiscreteLoop` is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace HewittStarIndiscreteLoop := by
  let _ := locallyPathConnectedSpace_base
  refine ⟨fun x ↦ hasBasis_self.mpr fun U hU ↦ ?_⟩
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.mp hU
  obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hO
  obtain ⟨V, ⟨hV_nhds, hV_pc⟩, hVW⟩ :=
    (LocallyPathConnectedSpace.path_connected_basis (proj x)).mem_iff.mp (hW_open.mem_nhds hxO)
  refine ⟨proj ⁻¹' V, continuous_proj.continuousAt.preimage_mem_nhds hV_nhds, ?_,
    (preimage_mono hVW).trans hOU⟩
  refine ⟨x, show proj x ∈ V from mem_of_mem_nhds hV_nhds, fun y hy ↦ ?_⟩
  obtain ⟨p, hp⟩ := hV_pc.joinedIn (proj x) (mem_of_mem_nhds hV_nhds) (proj y) hy
  let qFun : unitInterval → HewittStarIndiscreteLoop :=
    fun t ↦ if t = 0 then x else if t = 1 then y else of (p t)
  have hproj_q : proj ∘ qFun = p := by
    ext t
    dsimp only [Function.comp_def, qFun]
    by_cases h0 : t = 0
    · simp [h0]
    · by_cases h1 : t = 1
      · simp [h1]
      · simp [h0, h1, proj]
  have hq_cont : Continuous qFun := by
    rw [continuous_induced_rng]
    simpa only [hproj_q] using p.continuous
  let q : Path x y :=
    { toFun := qFun
      continuous_toFun := hq_cont
      source' := by simp [qFun]
      target' := by
        have h10 : (1 : unitInterval) ≠ 0 := one_ne_zero
        simp [qFun, h10] }
  refine ⟨q, fun t ↦ ?_⟩
  change proj (qFun t) ∈ V
  have : proj (qFun t) = p t := congrFun hproj_q t
  rw [this]
  exact hp t

/-- `HewittStarIndiscreteLoop` is arc connected: `of blownPt` and `twin` are joined by an injective
loop around `Circle`, and all other pairs lift injective paths in `BaseSpace`. -/
theorem arcConnectedSpace : ArcConnectedSpace HewittStarIndiscreteLoop := by
  have hloop : ∃ p : Path (of blownPt) twin, Function.Injective p := by
    let loopFun : unitInterval → HewittStarIndiscreteLoop :=
      fun t ↦ if t = 1 then twin else of (base starAttach (Circle.exp (2 * Real.pi * (t : ℝ))))
    have hproj_loop : proj ∘ loopFun =
        fun t : unitInterval ↦ base starAttach (Circle.exp (2 * Real.pi * (t : ℝ))) := by
      ext t
      dsimp only [Function.comp_def, loopFun]
      by_cases h1 : t = 1
      · subst h1
        have hcoe1 : ((1 : unitInterval) : ℝ) = 1 := rfl
        simp only [↓reduceIte]
        rw [hcoe1, mul_one, Circle.exp_two_pi]
        rfl
      · simp [h1, proj]
    have hcont : Continuous loopFun := by
      rw [continuous_induced_rng, hproj_loop]
      exact continuous_base.comp (Circle.exp.continuous.comp
        (continuous_const.mul continuous_subtype_val))
    let p : Path (of blownPt) twin :=
      { toFun := loopFun
        continuous_toFun := hcont
        source' := by
          have h01 : (0 : unitInterval) ≠ 1 := zero_ne_one
          simp [loopFun, h01, blownPt]
        target' := by simp [loopFun] }
    refine ⟨p, fun s t hEq ↦ ?_⟩
    by_cases hs : s = 1
    · by_cases ht : t = 1
      · exact hs.trans ht.symm
      · exfalso
        change loopFun s = loopFun t at hEq
        simp [loopFun, hs, ht] at hEq
    · by_cases ht : t = 1
      · exfalso
        change loopFun s = loopFun t at hEq
        simp [loopFun, hs, ht] at hEq
      · have h' : Circle.exp (2 * Real.pi * (s : ℝ)) = Circle.exp (2 * Real.pi * (t : ℝ)) := by
          change loopFun s = loopFun t at hEq
          simp only [loopFun, hs, ht, ↓reduceIte] at hEq
          exact base_injective (of_injective hEq)
        have hcexp : Complex.exp ((2 * Real.pi * (s : ℝ) : ℝ) * Complex.I) =
            Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I) := by
          simpa only [Circle.coe_exp] using congrArg Subtype.val h'
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hcexp
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.add_im,
          Complex.intCast_re, Complex.intCast_im, zero_mul, Complex.re_ofNat,
          Complex.im_ofNat, sub_zero] at him
        have hpi : 2 * Real.pi ≠ 0 := by positivity [Real.pi_pos]
        have hst : (s : ℝ) = (t : ℝ) + (k : ℝ) := by
          apply mul_left_cancel₀ hpi
          linarith
        have hs_lt : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun h ↦ hs (Subtype.ext h))
        have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h ↦ ht (Subtype.ext h))
        have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith [s.property.1]
        have hk_lt : (k : ℝ) < 1 := by linarith [t.property.1]
        have hk0 : k = 0 := by
          have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
          have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
          omega
        subst hk0
        exact Subtype.ext (by simpa using hst)
  refine ⟨fun x y hxy ↦ ?_⟩
  cases x with
  | of u =>
    cases y with
    | of v =>
      have huv : u ≠ v := fun h ↦ hxy (congrArg of h)
      obtain ⟨p, hp⟩ := arcConnectedSpace_base.exists_injective_path u v huv
      exact ⟨p.map continuous_of, of_injective.comp hp⟩
    | twin =>
      by_cases hu : u = blownPt
      · subst hu; exact hloop
      · obtain ⟨p, hp⟩ := arcConnectedSpace_base.exists_injective_path u blownPt hu
        let qFun : unitInterval → HewittStarIndiscreteLoop :=
          fun t ↦ if t = 1 then twin else of (p t)
        have hproj_q : proj ∘ qFun = p := by
          ext t
          dsimp only [Function.comp_def, qFun]
          by_cases h1 : t = 1
          · simp [h1, proj]
          · simp [h1, proj]
        have hcont : Continuous qFun := by
          rw [continuous_induced_rng, hproj_q]; exact p.continuous
        let q : Path (of u) twin :=
          { toFun := qFun
            continuous_toFun := hcont
            source' := by have h01 : (0 : unitInterval) ≠ 1 := zero_ne_one; simp [qFun, h01]
            target' := by simp [qFun] }
        refine ⟨q, fun s t hEq ↦ ?_⟩
        by_cases hs : s = 1
        · by_cases ht : t = 1
          · exact hs.trans ht.symm
          · exfalso; change qFun s = qFun t at hEq; simp [qFun, hs, ht] at hEq
        · by_cases ht : t = 1
          · exfalso; change qFun s = qFun t at hEq; simp [qFun, hs, ht] at hEq
          · change qFun s = qFun t at hEq
            simp only [qFun, hs, ht, ↓reduceIte] at hEq
            exact hp (of_injective hEq)
  | twin =>
    cases y with
    | twin => exact (hxy rfl).elim
    | of v =>
      by_cases hv : v = blownPt
      · subst hv
        obtain ⟨p, hp⟩ := hloop
        exact ⟨p.symm, fun s t h ↦ by simpa using congrArg unitInterval.symm (hp h)⟩
      · obtain ⟨p, hp⟩ := arcConnectedSpace_base.exists_injective_path blownPt v (Ne.symm hv)
        let qFun : unitInterval → HewittStarIndiscreteLoop :=
          fun t ↦ if t = 0 then twin else of (p t)
        have hproj_q : proj ∘ qFun = p := by
          ext t
          dsimp only [Function.comp_def, qFun]
          by_cases h0 : t = 0
          · simp [h0, proj]
          · simp [h0, proj]
        have hcont : Continuous qFun := by
          rw [continuous_induced_rng, hproj_q]; exact p.continuous
        let q : Path twin (of v) :=
          { toFun := qFun
            continuous_toFun := hcont
            source' := by simp [qFun]
            target' := by have h10 : (1 : unitInterval) ≠ 0 := one_ne_zero; simp [qFun, h10] }
        refine ⟨q, fun s t hEq ↦ ?_⟩
        by_cases hs : s = 0
        · by_cases ht : t = 0
          · exact hs.trans ht.symm
          · exfalso; change qFun s = qFun t at hEq; simp [qFun, hs, ht] at hEq
        · by_cases ht : t = 0
          · exfalso; change qFun s = qFun t at hEq; simp [qFun, hs, ht] at hEq
          · change qFun s = qFun t at hEq
            simp only [qFun, hs, ht, ↓reduceIte] at hEq
            exact hp (of_injective hEq)

/-- `HewittStarIndiscreteLoop` is countably metacompact: any countable open cover is the preimage
of a countable open cover of `BaseSpace`, whose point-finite open refinement pulls back directly. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace HewittStarIndiscreteLoop := by
  let _ := countablyMetacompactSpace_base
  refine ⟨fun U hUc hUo hUcov ↦ ?_⟩
  have hpre_eq : ∀ u ∈ U, proj ⁻¹' (of ⁻¹' u) = u := by
    intro u hu
    obtain ⟨w, _, rfl⟩ := isOpen_induced_iff.mp (hUo u hu)
    rfl
  let U' : Set (Set BaseSpace) := (fun u ↦ of ⁻¹' u) '' U
  have hU'c : U'.Countable := hUc.image _
  have hU'o : ∀ u' ∈ U', IsOpen u' := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hUo u hu).preimage continuous_of
  have hU'cov : ⋃₀ U' = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨u, hu, hyu⟩ := mem_sUnion.mp (hUcov ▸ mem_univ (of y))
    exact mem_sUnion.mpr ⟨of ⁻¹' u, ⟨u, hu, rfl⟩, hyu⟩
  obtain ⟨V', hV'o, hV'cov, hV'pf, hV'ref⟩ :=
    countablyMetacompactSpace_base.pointFinite_refinement U' hU'c hU'o hU'cov
  let V : Set (Set HewittStarIndiscreteLoop) := (fun w ↦ proj ⁻¹' w) '' V'
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hV'o w hw).preimage continuous_proj
  · apply eq_univ_of_forall
    intro x
    obtain ⟨w, hw, hxw⟩ := mem_sUnion.mp (hV'cov ▸ mem_univ (proj x))
    exact mem_sUnion.mpr ⟨proj ⁻¹' w, ⟨w, hw, rfl⟩, hxw⟩
  · intro x
    have hfin : {w : V' | proj x ∈ w.val}.Finite := hV'pf (proj x)
    have : Finite {w : V' | proj x ∈ w.val} := hfin.to_subtype
    let f : {v : V | x ∈ v.val} → {w : V' | proj x ∈ w.val} := fun v ↦
      ⟨⟨v.val.property.choose, v.val.property.choose_spec.1⟩, by
        have hv : proj ⁻¹' v.val.property.choose = v.val.val := v.val.property.choose_spec.2
        have hx : x ∈ v.val.val := v.property
        rwa [← hv] at hx⟩
    have hf_inj : Function.Injective f := by
      intro v₁ v₂ hEq
      have hw : v₁.val.property.choose = v₂.val.property.choose :=
        congrArg (fun z : {w : V' | proj x ∈ w.val} ↦ z.val.val) hEq
      apply Subtype.ext
      apply Subtype.ext
      rw [← v₁.val.property.choose_spec.2, ← v₂.val.property.choose_spec.2, hw]
    have : Finite {v : V | x ∈ v.val} := Finite.of_injective f hf_inj
    exact Set.toFinite _
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u', ⟨u, hu, rfl⟩, hwu⟩ := hV'ref w hw
    exact ⟨u, hu, by rw [← hpre_eq u hu]; exact preimage_mono hwu⟩

/-! ### Failure of local arc connectedness at `of blownPt` -/

private def starEndTail (b : Bool) : Set BernsteinNiemytzkiCorkscrew.Space :=
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  if b then h.choose_spec.choose else h.choose

private theorem isOpen_starEndTail (b : Bool) : IsOpen (starEndTail b) := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  cases b
  · exact h.choose_spec.choose_spec.1
  · exact h.choose_spec.choose_spec.2.1

private theorem disjoint_starEndTail : Disjoint (starEndTail false) (starEndTail true) := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  exact h.choose_spec.choose_spec.2.2.2.2

private theorem tip_mem_starEndTail_iff (b c : Bool) : tip c ∈ starEndTail b ↔ c = b := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  have hneg : tip false ∈ starEndTail false := h.choose_spec.choose_spec.2.2.1
  have hpos : tip true ∈ starEndTail true := h.choose_spec.choose_spec.2.2.2.1
  have hdisj := disjoint_starEndTail
  cases b <;> cases c
  · simp [hneg]
  · simp [disjoint_right.mp hdisj hpos]
  · simp [disjoint_left.mp hdisj hneg]
  · simp [hpos]

private def starTailGrow (V : Set Circle) : Set BaseSpace :=
  grow starAttach V (fun _ ↦ ∅) (fun _ ↦ starEndTail)

private theorem isOpen_starTailGrow {V : Set Circle} (hV : IsOpen V) :
    IsOpen (starTailGrow V) :=
  isOpen_grow (fun _ _ h ↦ h) (fun _ b c ↦ tip_mem_starEndTail_iff b c) hV
    (fun _ ↦ isOpen_empty) (fun _ b ↦ isOpen_starEndTail b)

private theorem mem_starTailGrow_iff {V : Set Circle} {x : BaseSpace} :
    x ∈ starTailGrow V ↔ ∃ b ∈ V, x ∈ starTailGrow {b} := by
  constructor
  · intro hx
    change Reached starAttach V (fun _ ↦ ∅) (fun _ ↦ starEndTail) x at hx
    induction hx with
    | baseSeed b hb => exact ⟨b, hb, Reached.baseSeed b rfl⟩
    | corkSeed _ _ _ h => exact False.elim h
    | child i k y c _ ht ih =>
      obtain ⟨b, hb, hrb⟩ := ih
      exact ⟨b, hb, Reached.child i k y c hrb ht⟩
  · rintro ⟨b, hb, hrb⟩
    exact grow_mono (singleton_subset_iff.mpr hb) (fun _ ↦ Subset.rfl) (fun _ _ ↦ Subset.rfl) hrb

private theorem eq_of_mem_starTailGrow_singleton {b₁ b₂ : Circle} {x : BaseSpace}
    (h₁ : x ∈ starTailGrow {b₁}) (h₂ : x ∈ starTailGrow {b₂}) : b₁ = b₂ := by
  change Reached starAttach {b₁} (fun _ ↦ ∅) (fun _ ↦ starEndTail) x at h₁
  induction h₁ with
  | baseSeed b hb =>
    have hb₁ : b = b₁ := hb
    cases (show Reached starAttach {b₂} (fun _ ↦ ∅) (fun _ ↦ starEndTail)
        (base starAttach b) from h₂) with
    | baseSeed _ hb₂ => exact hb₁.symm.trans hb₂
  | corkSeed _ _ _ h => exact False.elim h
  | child i k y c₁ _ ht₁ ih =>
    cases (show Reached starAttach {b₂} (fun _ ↦ ∅) (fun _ ↦ starEndTail)
        ⟨.cork i k y⟩ from h₂) with
    | corkSeed _ _ _ h => exact False.elim h
    | child _ _ _ c₂ hp₂ ht₂ =>
      have hc : c₁ = c₂ := by
        cases c₁ <;> cases c₂
        · rfl
        · exact False.elim (disjoint_left.mp disjoint_starEndTail ht₁ ht₂)
        · exact False.elim (disjoint_left.mp disjoint_starEndTail ht₂ ht₁)
        · rfl
      subst hc
      exact ih hp₂

private theorem starTailGrow_one_eq_singleton : starTailGrow {(1 : Circle)} = {blownPt} := by
  ext x
  constructor
  · intro hx
    change Reached starAttach {(1 : Circle)} (fun _ ↦ ∅) (fun _ ↦ starEndTail) x at hx
    induction hx with
    | baseSeed b hb =>
      have : b = 1 := hb
      exact congrArg (base starAttach) this
    | corkSeed _ _ _ h => exact False.elim h
    | child i k y c _ _ ih =>
      exfalso
      cases c
      · exact blownPt_ne_anchorPt ih.symm
      · exact (starEnum i).2.property.1 (congrArg Condensed.toRaw ih)
  · rintro rfl
    exact Reached.baseSeed 1 rfl

private theorem isOpen_starTailGrow_singleton_sdiff {b₀ : Circle} (hb₀ : b₀ ≠ (-1 : Circle)) :
    IsOpen (starTailGrow {b₀} \ {base starAttach b₀}) := by
  classical
  let S : Set BaseSpace := starTailGrow {b₀} \ {base starAttach b₀}
  refine isOpen_iff.mpr ⟨?_, fun i ↦ ?_⟩
  · have hpre : base starAttach ⁻¹' S = ∅ := by
      ext b
      simp only [S, preimage_sdiff, starTailGrow, preimage_base_grow, Set.mem_sdiff,
        mem_singleton_iff, mem_preimage, base_injective.eq_iff, and_not_self, mem_empty_iff_false]
    rw [hpre]
    exact isOpen_empty
  · have hanchor_not : anchor starAttach i false ∉ starTailGrow {b₀} := by
      intro hmem
      have : (-1 : Circle) ∈ base starAttach ⁻¹' starTailGrow {b₀} := hmem
      dsimp only [starTailGrow] at this
      rw [preimage_base_grow] at this
      exact hb₀ this.symm
    have hpre_grow : copy starAttach i ⁻¹' starTailGrow {b₀} =
        if anchor starAttach i true ∈ starTailGrow {b₀} then starEndTail true else ∅ := by
      dsimp only [starTailGrow]
      rw [preimage_copy_grow (S := fun _ ↦ ∅) (fun _ _ h ↦ h)
        (fun _ b c ↦ tip_mem_starEndTail_iff b c)]
      ext t
      simp only [empty_union, mem_iUnion]
      constructor
      · rintro ⟨b, hb, ht⟩
        cases b
        · exact (hanchor_not hb).elim
        · simpa [hb] using ht
      · intro ht
        by_cases hpos : anchor starAttach i true ∈
            grow starAttach {b₀} (fun _ ↦ ∅) (fun _ ↦ starEndTail)
        · simp only [hpos, ↓reduceIte] at ht
          exact ⟨true, hpos, ht⟩
        · simp only [hpos, ↓reduceIte] at ht
          exact ht.elim
    have hpre_pt : copy starAttach i ⁻¹' {base starAttach b₀} =
        if anchor starAttach i true = base starAttach b₀ then
          ({DoubleJones.Space.pos} : Set BernsteinNiemytzkiCorkscrew.Space)
        else ∅ := by
      ext t
      cases t with
      | neg =>
        simp only [mem_preimage, mem_singleton_iff]
        split_ifs
        · exact ⟨fun hEq ↦ (hb₀ (base_injective hEq).symm).elim, fun h ↦ by cases h⟩
        · exact ⟨fun hEq ↦ (hb₀ (base_injective hEq).symm).elim, False.elim⟩
      | pos =>
        change anchor starAttach i true = base starAttach b₀ ↔ _
        split_ifs with hEq <;> simp [hEq]
      | point k y =>
        simp only [mem_preimage, mem_singleton_iff]
        split_ifs
        · constructor
          · intro hEq; have := congrArg Condensed.toRaw hEq; cases this
          · intro h; cases h
        · constructor
          · intro hEq; have := congrArg Condensed.toRaw hEq; cases this
          · exact False.elim
    rw [preimage_sdiff, hpre_grow, hpre_pt]
    split_ifs
    · exact (isOpen_starEndTail true).sdiff isClosed_singleton
    · exact (isOpen_starEndTail true).sdiff isClosed_empty
    · exact isOpen_empty.sdiff isClosed_singleton
    · exact isOpen_empty.sdiff isClosed_empty

private def rightSemi : Set Circle :=
  {z | 0 < (z : ℂ).re}

private theorem isOpen_rightSemi : IsOpen rightSemi :=
  isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)

private theorem eq_of_re_pos_of_im_eq {z w : Circle} (hz : 0 < (z : ℂ).re) (hw : 0 < (w : ℂ).re)
    (him : (z : ℂ).im = (w : ℂ).im) : z = w := by
  have hsq₁ : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (z : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
    nlinarith
  have hsq₂ : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (w : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
    nlinarith
  have hfac : ((z : ℂ).re - (w : ℂ).re) * ((z : ℂ).re + (w : ℂ).re) = 0 := by
    rw [him] at hsq₁
    linarith
  have hre : (z : ℂ).re = (w : ℂ).re :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (by linarith))
  exact Subtype.ext (Complex.ext hre him)

private theorem exists_cut_point_of_cross {γH : unitInterval → BaseSpace}
    (hγH_cont : Continuous γH)
    {r : unitInterval → Circle}
    (hr_U₀ : ∀ t, r t ∈ rightSemi)
    (hr_reach : ∀ t, γH t ∈ starTailGrow {r t})
    (hr_eq : ∀ t b, γH t ∈ starTailGrow {b} → r t = b)
    {s : ℝ} (hs_lo : -1 < s) (hs_hi : s < 1)
    {a b : unitInterval} (hab : a ≤ b)
    (hcross : ((r a : ℂ).im < s ∧ s < (r b : ℂ).im) ∨ (s < (r a : ℂ).im ∧ (r b : ℂ).im < s)) :
    ∃ t ∈ Ioo a b, γH t = base starAttach (Circle.exp (Real.arcsin s)) := by
  let p_s : Circle := Circle.exp (Real.arcsin s)
  have hp_im : (p_s : ℂ).im = s := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_arcsin hs_lo.le hs_hi.le
  have hp_re : 0 < (p_s : ℂ).re := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arcsin]
    exact Real.sqrt_pos.mpr (by nlinarith)
  have hp_ne_neg : p_s ≠ (-1 : Circle) := fun hEq ↦ by
    have hre : (p_s : ℂ).re = (-1 : ℝ) := by
      have := congrArg (fun z : Circle ↦ (z : ℂ).re) hEq
      simpa using this
    linarith
  let L : Set Circle := {z ∈ rightSemi | (z : ℂ).im < s}
  let R : Set Circle := {z ∈ rightSemi | s < (z : ℂ).im}
  have hL_open : IsOpen L :=
    isOpen_rightSemi.inter (isOpen_lt (Complex.continuous_im.comp continuous_subtype_val)
      continuous_const)
  have hR_open : IsOpen R :=
    isOpen_rightSemi.inter (isOpen_lt continuous_const
      (Complex.continuous_im.comp continuous_subtype_val))
  let O_L : Set BaseSpace := starTailGrow L
  let O_R : Set BaseSpace := starTailGrow R
  let O_C : Set BaseSpace := starTailGrow {p_s} \ {base starAttach p_s}
  have hOL_open : IsOpen O_L := isOpen_starTailGrow hL_open
  have hOR_open : IsOpen O_R := isOpen_starTailGrow hR_open
  have hOC_open : IsOpen O_C := isOpen_starTailGrow_singleton_sdiff hp_ne_neg
  by_contra hno
  push Not at hno
  have hne_all : ∀ t ∈ Icc a b, γH t ≠ base starAttach p_s := by
    intro t ht hEq
    have hta : t ≠ a := by
      intro h; subst h
      have hrt : r t = p_s := hr_eq t _ (hEq ▸ Reached.baseSeed _ rfl)
      have hgt : (r t : ℂ).im = s := by rw [hrt, hp_im]
      rcases hcross with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have htb : t ≠ b := by
      intro h; subst h
      have hrt : r t = p_s := hr_eq t _ (hEq ▸ Reached.baseSeed _ rfl)
      have hgt : (r t : ℂ).im = s := by rw [hrt, hp_im]
      rcases hcross with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    exact hno t ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb⟩ hEq
  have hpart : ∀ t ∈ Icc a b, γH t ∈ O_L ∨ γH t ∈ O_R ∪ O_C := by
    intro t ht
    rcases lt_trichotomy (r t : ℂ).im s with hlt | heq | hgt
    · exact Or.inl (mem_starTailGrow_iff.mpr ⟨r t, ⟨hr_U₀ t, hlt⟩, hr_reach t⟩)
    · right; right
      have hrt_eq : r t = p_s := eq_of_re_pos_of_im_eq (hr_U₀ t) hp_re (heq.trans hp_im.symm)
      exact ⟨hrt_eq ▸ hr_reach t, hne_all t ht⟩
    · exact Or.inr (Or.inl (mem_starTailGrow_iff.mpr ⟨r t, ⟨hr_U₀ t, hgt⟩, hr_reach t⟩))
  have hdisj : Disjoint (γH ⁻¹' O_L) (γH ⁻¹' (O_R ∪ O_C)) := by
    rw [Set.disjoint_left]
    intro t htL htRC
    obtain ⟨b₁, hb₁, hr₁⟩ := mem_starTailGrow_iff.mp htL
    rcases htRC with htR | htC
    · obtain ⟨b₂, hb₂, hr₂⟩ := mem_starTailGrow_iff.mp htR
      have heq := eq_of_mem_starTailGrow_singleton hr₁ hr₂
      subst heq
      linarith [hb₁.2, hb₂.2]
    · have heq := eq_of_mem_starTailGrow_singleton hr₁ htC.1
      subst heq
      linarith [hb₁.2, hp_im]
  have ha_in : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb_in : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hne1 : (Icc a b ∩ γH ⁻¹' O_L).Nonempty := by
    rcases hcross with ⟨hga, _⟩ | ⟨_, hgb⟩
    · exact ⟨a, ha_in, mem_starTailGrow_iff.mpr ⟨r a, ⟨hr_U₀ a, hga⟩, hr_reach a⟩⟩
    · exact ⟨b, hb_in, mem_starTailGrow_iff.mpr ⟨r b, ⟨hr_U₀ b, hgb⟩, hr_reach b⟩⟩
  have hne2 : (Icc a b ∩ γH ⁻¹' (O_R ∪ O_C)).Nonempty := by
    rcases hcross with ⟨_, hgb⟩ | ⟨hga, _⟩
    · exact ⟨b, hb_in, Or.inl (mem_starTailGrow_iff.mpr ⟨r b, ⟨hr_U₀ b, hgb⟩, hr_reach b⟩)⟩
    · exact ⟨a, ha_in, Or.inl (mem_starTailGrow_iff.mpr ⟨r a, ⟨hr_U₀ a, hga⟩, hr_reach a⟩)⟩
  obtain ⟨t, -, ht1, ht2⟩ := isPreconnected_Icc (a := a) (b := b)
    (γH ⁻¹' O_L) (γH ⁻¹' (O_R ∪ O_C))
    (hOL_open.preimage hγH_cont) ((hOR_open.union hOC_open).preimage hγH_cont)
    (fun t ht ↦ hpart t ht) hne1 hne2
  exact hdisj.le_bot ⟨ht1, ht2⟩

/-- `HewittStarIndiscreteLoop` is not locally arc connected at `of blownPt`. -/
theorem not_locallyArcConnectedSpace : ¬LocallyArcConnectedSpace HewittStarIndiscreteLoop := by
  intro hLAC
  let W₀ : Set BaseSpace := starTailGrow rightSemi
  have hW₀_open : IsOpen W₀ := isOpen_starTailGrow isOpen_rightSemi
  have h1W₀ : blownPt ∈ W₀ := Reached.baseSeed (1 : Circle) (by simp [rightSemi])
  obtain ⟨V, hV_open, h1V, hVW₀, hV_arc⟩ :=
    hLAC.exists_open (of blownPt) (proj ⁻¹' W₀) (hW₀_open.preimage continuous_proj) h1W₀
  have htwinV : twin ∈ V := by
    obtain ⟨O, _, rfl⟩ := isOpen_induced_iff.mp hV_open
    exact h1V
  have hne : (⟨of blownPt, h1V⟩ : V) ≠ ⟨twin, htwinV⟩ := fun h ↦ by
    have := congrArg Subtype.val h
    cases this
  obtain ⟨γV, hγV_inj⟩ := hV_arc.exists_injective_path _ _ hne
  let γ : unitInterval → HewittStarIndiscreteLoop := fun t ↦ (γV t).val
  have hγ_inj : Function.Injective γ := fun s t h ↦ hγV_inj (Subtype.ext h)
  have hγ0 : γ 0 = of blownPt := congrArg Subtype.val γV.source
  have hγ1 : γ 1 = twin := congrArg Subtype.val γV.target
  let γH : unitInterval → BaseSpace := proj ∘ γ
  have hγH_cont : Continuous γH := continuous_proj.comp (continuous_subtype_val.comp γV.continuous)
  have hγH_W₀ : ∀ t, γH t ∈ W₀ := fun t ↦ hVW₀ (γV t).property
  let r : unitInterval → Circle := fun t ↦ (mem_starTailGrow_iff.mp (hγH_W₀ t)).choose
  have hr_U₀ : ∀ t, r t ∈ rightSemi := fun t ↦ (mem_starTailGrow_iff.mp (hγH_W₀ t)).choose_spec.1
  have hr_reach : ∀ t, γH t ∈ starTailGrow {r t} :=
    fun t ↦ (mem_starTailGrow_iff.mp (hγH_W₀ t)).choose_spec.2
  have hr_eq : ∀ t b, γH t ∈ starTailGrow {b} → r t = b :=
    fun t b hb ↦ eq_of_mem_starTailGrow_singleton (hr_reach t) hb
  have hr0 : r 0 = 1 := hr_eq 0 1 (by change proj (γ 0) ∈ _; rw [hγ0]; exact Reached.baseSeed 1 rfl)
  have hr1 : r 1 = 1 := hr_eq 1 1 (by change proj (γ 1) ∈ _; rw [hγ1]; exact Reached.baseSeed 1 rfl)
  let mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmid_ne0 : mid ≠ 0 := fun h ↦ by
    have : (1 : ℝ) / 2 = 0 := congrArg Subtype.val h
    norm_num at this
  have hmid_ne1 : mid ≠ 1 := fun h ↦ by
    have : (1 : ℝ) / 2 = 1 := congrArg Subtype.val h
    norm_num at this
  have hrmid_ne1 : r mid ≠ 1 := by
    intro hEq
    have hmem : γH mid ∈ starTailGrow {(1 : Circle)} := hEq ▸ hr_reach mid
    rw [starTailGrow_one_eq_singleton] at hmem
    cases hγm : γ mid with
    | of x =>
      have hx : x = blownPt := by
        have : proj (γ mid) = blownPt := hmem
        simpa [hγm, proj] using this
      exact hmid_ne0 (hγ_inj (hγm.trans ((congrArg of hx).trans hγ0.symm)))
    | twin =>
      exact hmid_ne1 (hγ_inj (hγm.trans hγ1.symm))
  have him_mid_ne0 : (r mid : ℂ).im ≠ 0 := fun h0 ↦
    hrmid_ne1 (eq_of_re_pos_of_im_eq (hr_U₀ mid) (by simp) (by simpa using h0))
  have him_mid_bounds : -1 < (r mid : ℂ).im ∧ (r mid : ℂ).im < 1 := by
    have hre : 0 < (r mid : ℂ).re := hr_U₀ mid
    have hsq : (r mid : ℂ).re ^ 2 + (r mid : ℂ).im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (r mid : ℂ)
      rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
      nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  let s : ℝ := (r mid : ℂ).im / 2
  have hs_ne0 : s ≠ 0 := div_ne_zero him_mid_ne0 two_ne_zero
  have hs_lo : -1 < s := by dsimp only [s]; linarith [him_mid_bounds.1]
  have hs_hi : s < 1 := by dsimp only [s]; linarith [him_mid_bounds.2]
  have hp_ne1 : Circle.exp (Real.arcsin s) ≠ (1 : Circle) := fun hEq ↦ hs_ne0 (by
    have := congrArg (fun z : Circle ↦ (z : ℂ).im) hEq
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arcsin hs_lo.le hs_hi.le] at this
    simpa using this)
  have hproj_unique : ∀ t : unitInterval,
      γH t = base starAttach (Circle.exp (Real.arcsin s)) →
      γ t = of (base starAttach (Circle.exp (Real.arcsin s))) := by
    intro t hEq
    cases hγt : γ t with
    | of x =>
      have : x = base starAttach (Circle.exp (Real.arcsin s)) := by
        change proj (γ t) = _ at hEq
        simpa [hγt, proj] using hEq
      exact congrArg of this
    | twin =>
      exfalso
      change proj (γ t) = _ at hEq
      rw [hγt] at hEq
      exact hp_ne1 (base_injective hEq).symm
  have h0im : (r 0 : ℂ).im = 0 := by rw [hr0]; simp
  have h1im : (r 1 : ℂ).im = 0 := by rw [hr1]; simp
  have hcross1 : ((r 0 : ℂ).im < s ∧ s < (r mid : ℂ).im) ∨
      (s < (r 0 : ℂ).im ∧ (r mid : ℂ).im < s) := by
    rw [h0im]
    rcases lt_or_gt_of_ne him_mid_ne0 with hlt | hgt
    · exact Or.inr ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
    · exact Or.inl ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
  have hcross2 : ((r mid : ℂ).im < s ∧ s < (r 1 : ℂ).im) ∨
      (s < (r mid : ℂ).im ∧ (r 1 : ℂ).im < s) := by
    rw [h1im]
    rcases lt_or_gt_of_ne him_mid_ne0 with hlt | hgt
    · exact Or.inl ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
    · exact Or.inr ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
  obtain ⟨t₁, ht₁, hγ₁⟩ := exists_cut_point_of_cross hγH_cont hr_U₀ hr_reach hr_eq
    hs_lo hs_hi mid.property.1 hcross1
  obtain ⟨t₂, ht₂, hγ₂⟩ := exists_cut_point_of_cross hγH_cont hr_U₀ hr_reach hr_eq
    hs_lo hs_hi mid.property.2 hcross2
  exact (ht₁.2.trans ht₂.1).ne
    (hγ_inj ((hproj_unique t₁ hγ₁).trans (hproj_unique t₂ hγ₂).symm))

/-- `HewittStarIndiscreteLoop` has a closed point, namely `of anchorPt`. -/
theorem hasClosedPoint : HasClosedPoint HewittStarIndiscreteLoop := by
  refine ⟨of anchorPt, ?_⟩
  have hpre : proj ⁻¹' ({anchorPt} : Set BaseSpace) = {of anchorPt} := by
    ext x
    cases x with
    | of y => simp [proj]
    | twin => simp [proj, blownPt_ne_anchorPt]
  rw [← hpre]
  exact isClosed_singleton.preimage continuous_induced_dom

end HewittStarIndiscreteLoop

end TopologyByExample
