/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.RecurrenceCountableAtlas
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Rank Zero Critical Countable

Support for the physical clock synchronization theorem. -/

public section

namespace C179Analytic.RankZeroCriticalCountable
open Set Module Filter Topology RecurrenceRegularJet RecurrenceCountableAtlas

-- The geometric and countable-union scaffolding is the same as in the
-- positive nine-minor proof. Here it is applied directly to arbitrary
-- real analytic scalar functions, not to manufactured winding labels.
private theorem scalar_regular_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {U : Set E} {x w : E} {g : E → ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (hg : AnalyticOnNhd ℝ g U)
    (hd : fderiv ℝ g x w ≠ 0) :
    ∃ m : ℕ, m + 1 = finrank ℝ E ∧ ∃ (V : Set E) (W : Set (Fin m → ℝ))
      (φ : (Fin m → ℝ) → E), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsOpen W ∧
      AnalyticOnNhd ℝ φ W ∧ φ '' W = {y ∈ V | g y = 0} := by
  classical
  let D := (fderiv ℝ g x).toLinearMap
  let K := LinearMap.ker D
  have hw : D w ≠ 0 := hd
  have hs : Function.Surjective D := by
    intro a
    refine ⟨(a / D w) • w, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
  obtain ⟨R, L, hL⟩ := surjectivePivotCompletion D hs
  let Rc := R.toContinuousLinearMap
  let F : E → ℝ × K := fun y => (g y, Rc y)
  have ha : AnalyticOnNhd ℝ F U := fun y hy => (hg y hy).prod (Rc.analyticAt y)
  have hder : fderiv ℝ F x = (fderiv ℝ g x).prod Rc :=
    ((hg x hx).differentiableAt.hasFDerivAt.prodMk (Rc.hasFDerivAt (x := x))).fderiv
  have hlinear (v : E) : fderiv ℝ F x v = L v := by
    rw [hder, hL]
    rfl
  obtain ⟨e, he, hxe, hse, h_inv⟩ := analyticPivotChartOfLinearEquivAt hU hx ha L hlinear
  have ef (y : E) : (e y).1 = g y := congrArg Prod.fst (congrFun he y)
  let m := finrank ℝ K
  let J : K ≃L[ℝ] (Fin m → ℝ) := (Module.finBasis ℝ K).equivFun.toContinuousLinearEquiv
  let ins : (Fin m → ℝ) → ℝ × K := fun z => (0, J.symm z)
  have hi : AnalyticOnNhd ℝ ins Set.univ := fun z _ =>
    analyticAt_const.prod (J.symm.toContinuousLinearMap.analyticAt z)
  let W := ins ⁻¹' e.target
  let φ := e.symm ∘ ins
  have hW : IsOpen W := e.open_target.preimage
    (continuous_const.prodMk J.symm.continuous)
  have hφ : AnalyticOnNhd ℝ φ W := fun z hz => (h_inv (ins z) hz).comp (hi z trivial)
  have hdim := L.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at hdim
  refine ⟨m, (Nat.add_comm _ _).trans hdim.symm, e.source, W, φ, e.open_source, hxe, hse,
    hW, hφ, ?_⟩
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨e.map_target hz, ?_⟩
    exact (ef _).symm.trans (congrArg Prod.fst (e.right_inv hz))
  · rintro ⟨hy, hgy⟩
    have h1 : (e y).1 = 0 := (ef y).trans hgy
    have hpair : ins (J (e y).2) = e y := by
      apply Prod.ext
      · exact h1.symm
      · exact J.symm_apply_apply _
    refine ⟨J (e y).2, ?_, ?_⟩
    · change ins _ ∈ e.target
      exact hpair.symm ▸ e.map_source hy
    · change e.symm (ins _) = y
      rw [hpair, e.left_inv hy]

private theorem covered_open {d} {V : Set (Coord d)} (h : IsOpen V) : Covered d V := by
  refine ⟨{V}, countable_singleton _, ?_, sUnion_singleton _⟩
  intro T hT
  have hTV : T = V := mem_singleton_iff.mp hT
  subst T
  exact ⟨d,le_rfl,V,fun y => y,h,analyticOnNhd_id,image_id' V⟩

private theorem covered_iUnion {d N} {I : Type*} [Countable I] (V : I → Set (Coord d))
    (h : ∀ i, Covered N (V i)) : Covered N (⋃ i, V i) := by
  classical
  choose A hc hr he using h
  refine ⟨⋃ i, A i, countable_iUnion hc, ?_, ?_⟩
  · intro T hT
    obtain ⟨i,hi⟩ := mem_iUnion.mp hT
    exact hr i T hi
  · ext x
    constructor
    · rintro ⟨T,ht,hx⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp ht
      exact mem_iUnion.mpr ⟨i, he i ▸ (show x ∈ ⋃₀ A i from ⟨T,hi,hx⟩)⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      rw [← he i] at hi
      obtain ⟨T,hT,hxT⟩ := hi
      exact ⟨T,mem_iUnion.mpr ⟨i,hT⟩,hxT⟩

private theorem covered_union {d N} {S T : Set (Coord d)}
    (hs : Covered N S) (ht : Covered N T) : Covered N (S ∪ T) := by
  obtain ⟨A, hA, hrepA,rfl⟩ := hs
  obtain ⟨B, hB, hrepB,rfl⟩ := ht
  refine ⟨A ∪ B,hA.union hB,?_,sUnion_union A B⟩
  intro t h
  exact h.elim (hrepA t) (hrepB t)

private theorem covered_image {m d N} {S W : Set (Coord m)} {φ : Coord m → Coord d}
    (hm : m ≤ N) (hS : Covered m S) (hSW : S ⊆ W) (hφ : AnalyticOnNhd ℝ φ W) :
    Covered N (φ '' S) := by
  obtain ⟨A,hA,hrep,rfl⟩ := hS
  refine ⟨Set.image φ '' A,hA.image _,?_,image_sUnion.symm⟩
  rintro _ ⟨T,hT,rfl⟩
  obtain ⟨j,hj,V,g,hV,hg,he⟩ := hrep T hT
  refine ⟨j,hj.trans hm,V,fun y => φ (g y),hV,?_,?_⟩
  · intro z hz
    have hz' : g z ∈ T := he ▸ (show g z ∈ g '' V from ⟨z,hz,rfl⟩)
    exact (hφ _ (hSW ⟨T,hT,hz'⟩)).comp (hg z hz)
  · rw [← he, image_image]

/-- Choose open chart neighborhoods *within one fixed zero-set cut*. The
intersection with S and the cut must be retained after selecting neighborhoods. -/
private theorem select_cut {d} (S Z : Set (Coord d)) :
    let L := {V : Set (Coord d) | IsOpen V ∧ Covered d ((V ∩ Z) ∩ S)}
    Covered d ((⋃₀ L ∩ Z) ∩ S) := by
  intro L
  obtain ⟨T,hTc,hTL,he⟩ := TopologicalSpace.isOpen_sUnion_countable L (fun V hV => hV.1)
  let : Countable T := hTc.to_subtype
  have h := covered_iUnion (fun V : T => ((V.val ∩ Z) ∩ S)) (fun V => (hTL V.property).2)
  have hEq : (⋃ V : T, (V.val ∩ Z) ∩ S) = (⋃₀ L ∩ Z) ∩ S := by
    rw [← he]
    ext x
    constructor
    · intro hx
      obtain ⟨V,hV⟩ := mem_iUnion.mp hx
      exact ⟨⟨⟨V.val,V.property,hV.1.1⟩,hV.1.2⟩,hV.2⟩
    · rintro ⟨⟨⟨V,hV,hxV⟩,hxZ⟩,hxS⟩
      exact mem_iUnion.mpr ⟨⟨V,hV⟩,⟨hxV,hxZ⟩,hxS⟩
  exact hEq ▸ h

/-- The zero set of any scalar analytic function has an exact countable
analytic parametrization cover, without an assumed regular value. -/
theorem scalar_zero_atlas (d : ℕ) {U : Set (Coord d)} (hU : IsOpen U)
    (f : Coord d → ℝ) (hf : AnalyticOnNhd ℝ f U) : Covered d {x ∈ U | f x = 0} := by
  classical
  induction d using Nat.strong_induction_on with
  | ind d IH =>
    let S := {x ∈ U | f x = 0}
    let Z (a : ℕ × ℕ) := {y | jet f a.1 a.2 y = 0}
    let L (a : ℕ × ℕ) := {V : Set (Coord d) | IsOpen V ∧ Covered d ((V ∩ Z a) ∩ S)}
    let B (a : ℕ × ℕ) := (⋃₀ (L a) ∩ Z a) ∩ S
    have hB : ∀ a, Covered d (B a) := fun a => select_cut S (Z a)
    have he : S = interior S ∪ ⋃ a, B a := by
      ext x
      constructor
      · intro hx
        by_cases hi : x ∈ interior S
        · exact Or.inl hi
        · have hfx : x ∈ U ∧ f x = 0 := hx
          have hn : ¬ f =ᶠ[𝓝 x] (fun _ => 0) := by
            intro hn
            apply hi
            apply mem_interior_iff_mem_nhds.mpr
            filter_upwards [hU.mem_nhds hfx.1,hn] with t ht heq
            exact ⟨ht,heq⟩
          obtain ⟨n,k,ha,h0,hd⟩ := regular_jet_at_nonflat_zero hf hfx.1 hfx.2 hn
          obtain ⟨m,hm,V,W,φ,hV,hxV,hVU,hW,hφ,him⟩ := scalar_regular_chart hU hfx.1 ha hd
          rw [Module.finrank_fin_fun] at hm
          have hmd : m < d := by omega
          let a : ℕ × ℕ := (n,k)
          have hmap {z} (hz : z ∈ W) : φ z ∈ V ∧ jet f n k (φ z) = 0 := by
            change φ z ∈ {u ∈ V | jet f n k u = 0}
            exact him ▸ (show φ z ∈ φ '' W from ⟨z,hz,rfl⟩)
          have hcomp : AnalyticOnNhd ℝ (f ∘ φ) W := fun z hz => (hf _ (hVU (hmap hz).1)).comp (hφ z
            hz)
          have hpart : φ '' {z ∈ W | f (φ z) = 0} = (V ∩ Z a) ∩ S := by
            ext y
            constructor
            · rintro ⟨z,⟨hz,hzf⟩,rfl⟩
              exact ⟨⟨(hmap hz).1,(hmap hz).2⟩,hVU (hmap hz).1,hzf⟩
            · rintro ⟨⟨hy,hj⟩,_,hfy⟩
              have hy' : y ∈ φ '' W := him.symm ▸ (show y ∈ {y ∈ V | jet f n k y = 0} from ⟨hy,hj⟩)
              obtain ⟨z,hz,rfl⟩ := hy'
              exact ⟨z,⟨hz,hfy⟩,rfl⟩
          have hsmall := IH m hmd hW (f ∘ φ) hcomp
          have hpush := covered_image hmd.le hsmall (fun z hz => hz.1) hφ
          have hVL : V ∈ L a := ⟨hV,hpart ▸ hpush⟩
          exact Or.inr (mem_iUnion.mpr ⟨a,⟨⟨V,hVL,hxV⟩,h0⟩,hx⟩)
      · rintro (hi | hb)
        · exact interior_subset hi
        · obtain ⟨a,ha⟩ := mem_iUnion.mp hb
          exact ha.2
    change Covered d S
    rw [he]
    exact covered_union (covered_open isOpen_interior) (covered_iUnion B hB)

/-- An analytic map with zero derivative on its whole open source
takes at most countably many values there. -/
private theorem countable_flat_image {m k} {W : Set (Coord m)} (hw : IsOpen W)
    {F : Coord m → Coord k} (hf : DifferentiableOn ℝ F W)
    (hz : W.EqOn (fderiv ℝ F) 0) : (F '' W).Countable := by
  apply (countable_range (fun n : ℕ => F (TopologicalSpace.denseSeq (Coord m) n))).mono
  rintro _ ⟨x,hx,rfl⟩
  have hO := hw.isOpen_inter_preimage_of_fderiv_eq_zero hf hz {F x}
  obtain ⟨n,hn⟩ := (TopologicalSpace.denseRange_denseSeq (Coord m)).exists_mem_open hO
    (⟨x,hx,mem_singleton _⟩ : (W ∩ F ⁻¹' {F x}).Nonempty)
  exact ⟨n,hn.2⟩

/-- The rank-zero critical image of an analytic map is actually countable
in every finite-dimensional Euclidean input and output dimension. All
derivative entries are computed for F, not for an ambient approximation. -/
theorem analytic_rank_zero_values_countable {d k} {U : Set (Coord d)} (hU : IsOpen U)
    (F : Coord d → Coord k) (hF : AnalyticOnNhd ℝ F U) :
    (F '' {x ∈ U | fderiv ℝ F x = 0}).Countable := by
  classical
  let b := Module.finBasis ℝ (Coord d)
  let entry (r : Fin (finrank ℝ (Coord d)) × Fin k) (x : Coord d) :=
    fderiv ℝ F x (b r.1) r.2
  let g (x : Coord d) := ∑ r, (entry r x)^2
  have hent (r : Fin (finrank ℝ (Coord d)) × Fin k) : AnalyticOnNhd ℝ (entry r) U := by
    intro x hx
    let e := ContinuousLinearMap.apply ℝ (Coord k) (b r.1)
    let p : Coord k →L[ℝ] ℝ := ContinuousLinearMap.proj r.2
    exact (p.analyticAt _).comp ((e.analyticAt _).comp (hF.fderiv x hx))
  have hg : AnalyticOnNhd ℝ g U := by
    intro x hx
    change AnalyticAt ℝ (fun t => ∑ i, entry i t ^ 2) x
    exact Finset.analyticAt_fun_sum _ (fun r _ => (hent r x hx).pow 2)
  have hg0 (x : Coord d) : g x = 0 ↔ fderiv ℝ F x = 0 := by
    constructor
    · intro hz
      have hzero : ∀ r, entry r x = 0 := by
        simpa only [g, Finset.sum_sq_eq_zero_iff, Finset.mem_univ, forall_true_left] using hz
      have hlinear : (fderiv ℝ F x).toLinearMap = 0 := by
        apply b.ext
        intro i
        funext j
        exact hzero (i,j)
      exact ContinuousLinearMap.ext (fun v => congrArg (fun M : Coord d →ₗ[ℝ] Coord k => M v)
        hlinear)
    · intro hz
      simp [g,entry,hz]
  have he : {x ∈ U | g x = 0} = {x ∈ U | fderiv ℝ F x = 0} := by
    ext x
    exact and_congr_right (fun _ => hg0 x)
  obtain ⟨A,hA,hrep,hunion⟩ := scalar_zero_atlas d hU g hg
  rw [← he, ← hunion, image_sUnion]
  apply (hA.image (Set.image F)).sUnion_iff.mpr
  rintro _ ⟨T,hT,rfl⟩
  obtain ⟨m,_,W,φ,hW,hφ,him⟩ := hrep T hT
  rw [← him, image_image]
  have hpt {z} (hz : z ∈ W) : φ z ∈ U ∧ fderiv ℝ F (φ z) = 0 := by
    have ht : φ z ∈ T := him ▸ (show φ z ∈ φ '' W from ⟨z,hz,rfl⟩)
    change φ z ∈ {t ∈ U | fderiv ℝ F t = 0}
    exact he ▸ (hunion ▸ (show φ z ∈ ⋃₀ A from ⟨T,hT,ht⟩))
  have hcomp : AnalyticOnNhd ℝ (F ∘ φ) W := fun z hz => (hF _ (hpt hz).1).comp (hφ z hz)
  apply countable_flat_image hW (fun z hz => (hcomp z hz).differentiableAt.differentiableWithinAt)
  intro z hz
  change fderiv ℝ (F ∘ φ) z = 0
  rw [fderiv_comp z (hF _ (hpt hz).1).differentiableAt (hφ z hz).differentiableAt, (hpt hz).2,
    ContinuousLinearMap.zero_comp]

/-- In particular this is the rank-zero piece of the very same 5–8
dimensional critical obstruction of the four lifted host coordinates. -/
theorem four_host_high_rank_zero_values_countable {I : Type*} [Countable I]
    (m : I → ℕ) (W : (i : I) → Set (Coord (m i))) (φ : (i : I) → Coord (m i) → Coord 8)
    (hW : ∀ i, IsOpen (W i)) (hφ : ∀ i, AnalyticOnNhd ℝ (φ i) (W i)) :
    let H := fun (x : Coord 8) (j : Fin 4) => x (Fin.castAdd 4 j)
    (⋃ i : {a : I // 4 < m a}, (H ∘ φ i.val) ''
      {z ∈ W i.val | fderiv ℝ (H ∘ φ i.val) z = 0}).Countable := by
  intro H
  apply countable_iUnion
  intro i
  apply analytic_rank_zero_values_countable (hW i.val) (H ∘ φ i.val)
  intro z hz
  apply AnalyticAt.comp _ (hφ i.val z hz)
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd 4 j) : Coord 8 →L[ℝ] ℝ).analyticAt _

end C179Analytic.RankZeroCriticalCountable
