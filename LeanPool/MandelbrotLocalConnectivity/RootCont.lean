/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SatRoot

/-! # The labelled cycle on the half-plane `Re s < log κ`

[Jas26b, Lemma 4.1(c), Sections 15.1 and 15.3].

Near `μ = 1` the cycle `W` is labelled by `SatRoot.labelled_turn`. By Lemma 4.1(c) it is a finite
covering of `D(0, 1+κ) ∖ {1}`, so the labels
continue to the half-plane `Re s < log κ`, `μ = 1 + e^s`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.RootCont
open MLC.FinOrb MLC.SatRoot MLC.Near

/-- A finite set that depends continuously on a point of a convex open set has a continuous
selection through every point. -/
theorem exists_section {Pm : Type*} [NormedAddCommGroup Pm] [NormedSpace ℝ Pm] {D : Set Pm}
    (hD : IsOpen D) (hDc : Convex ℝ D) {n : ℕ} {V : Pm → Set ℂ}
    (hloc : ∀ x ∈ D, ∃ (U : Set Pm) (u : Fin n → Pm → ℂ), IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧ (∀ i,
        ContinuousOn (u i) U) ∧
      (∀ s ∈ U, V s = range fun i => u i s) ∧ ∀ s ∈ U, ∀ i j, u i s = u j s → i = j)
    {x₀ : Pm} {z₀ : ℂ} (hx₀ : x₀ ∈ D) (hz₀ : z₀ ∈ V x₀) : ∃ w : Pm → ℂ, ContinuousOn w D ∧ w x₀ =
        z₀ ∧ ∀ s ∈ D, w s ∈ V s := by
  set E := {e : D × ℂ // e.2 ∈ V e.1}
  set p : E → D := fun e => e.val.1 with hp
  have hpc : Continuous p := continuous_fst.comp continuous_subtypeVal
  have hzc : Continuous fun e : E => e.val.2 := continuous_snd.comp continuous_subtypeVal
  -- the sheets are open
  have hsheet : ∀ (U : Set Pm) (u : Fin n → Pm → ℂ), IsOpen U → (∀ i, ContinuousOn (u i) U)
      → (∀ s ∈ U, V s = range fun i => u i s) →
      (∀ s ∈ U, ∀ i j, u i s = u j s → i = j) → ∀ i, IsOpen {e : E | (p e : Pm) ∈ U ∧ e.val.2 =
          u i (p e)} := by
    intro U u hU hc hV hinj i
    rw [isOpen_iff_mem_nhds]
    rintro e ⟨he, hei⟩
    have h1 : ∀ᶠ e' in 𝓝 e, (p e' : Pm) ∈ U := (continuous_subtypeVal.comp
        hpc).continuousAt.eventually (hU.mem_nhds he)
    have h2 : ∀ j, j ≠ i → ∀ᶠ e' in 𝓝 e, e'.val.2 ≠ u j (p e') := fun j hj => by
      have hcj : ContinuousAt (fun e' : E => u j (p e')) e :=
        ContinuousAt.comp (g := u j) (f := fun e' : E => ((p e' : D) : Pm)) ((hc j).continuousAt
            (hU.mem_nhds he)) (continuous_subtypeVal.comp hpc).continuousAt
      exact ((hzc.continuousAt.sub hcj).eventually_ne (sub_ne_zero.2 fun h => hj (hinj _ he _ _
          (by beta_reduce at h; rw [← h, hei])))).mono fun _ h => sub_ne_zero.1 h
    have h3 : ∀ᶠ e' in 𝓝 e, ∀ j, j ≠ i → e'.val.2 ≠ u j (p e') := eventually_all.2 fun j => by
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ h => absurd hj h
      · exact (h2 j hj).mono fun _ h _ => h
    filter_upwards [h1, h3] with e' a b
    refine ⟨a, ?_⟩
    have h4 := e'.property
    rw [hV _ a] at h4
    obtain ⟨j, hj⟩ := h4
    by_cases hji : j = i
    · rw [← hji]; exact hj.symm
    · exact absurd hj.symm (b j hji)
  -- `p` is a covering
  have hcov : IsCoveringMap p := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    refine IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn ?_ ?_ ?_
    · rw [isClosedMap_iff_comap_nhds_le]
      intro x O hO
      rw [mem_nhdsSet_iff_forall] at hO
      obtain ⟨U, u, hU, hxU, hUD, hc, hV, hinj⟩ := hloc x x.property
      have h1 : ∀ i, ∀ᶠ y : D in 𝓝 x, ∃ hy : (y : Pm) ∈ U, (⟨(y, u i y), by rw [hV y hy]; exact
          ⟨i, rfl⟩⟩ : E) ∈ O := fun i => by
        have h2 : (x : Pm) ∈ U := hxU
        set σ : {y : D // (y : Pm) ∈ U} → E := fun y => ⟨(y.val, u i y.val),
            by rw [hV _ y.property]; exact
            ⟨i, rfl⟩⟩
        have hσ : Continuous σ := by
          refine Continuous.subtype_mk (continuous_subtypeVal.prodMk ?_) _
          exact (hc i).comp_continuous (continuous_subtypeVal.comp continuous_subtypeVal)
              fun y => y.property
        have hopen : IsOpen {y : D | (y : Pm) ∈ U} := hU.preimage continuous_subtypeVal
        have h3 : σ ⁻¹' O ∈ 𝓝 (⟨x, h2⟩ : {y : D // (y : Pm) ∈ U}) :=
            hσ.continuousAt.preimage_mem_nhds (hO _ rfl)
        have h4 := hopen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds h3
        filter_upwards [h4] with y hy
        obtain ⟨y', hy', rfl⟩ := hy
        exact ⟨y'.property, hy'⟩
      have h2 : ∀ᶠ y : D in 𝓝 x, ∀ i, ∃ hy : (y : Pm) ∈ U, (⟨(y, u i y), by rw [hV y hy]; exact
          ⟨i, rfl⟩⟩ : E) ∈ O := eventually_all.2 h1
      have h3 : ∀ᶠ y : D in 𝓝 x, (y : Pm) ∈ U := continuous_subtypeVal.continuousAt.eventually
          (hU.mem_nhds hxU)
      refine mem_comap.2 ⟨_, h2.and h3, ?_⟩
      rintro ⟨⟨y, z⟩, hz⟩ ⟨hy, hyU⟩
      have hz' : z ∈ V y := hz
      rw [hV y hyU] at hz'
      obtain ⟨i, rfl⟩ := hz'
      obtain ⟨_, h4⟩ := hy i
      exact h4
    · intro x _
      obtain ⟨U, u, hU, hxU, hUD, hc, hV, hinj⟩ := hloc x x.property
      refine Set.Finite.subset (Set.finite_range fun i : Fin n => (⟨(x, u i x),
          by rw [hV x hxU]; exact ⟨i, rfl⟩⟩ : E)) ?_
      rintro ⟨⟨y, z⟩, hz⟩ rfl
      have hz' : z ∈ V y := hz
      rw [hV y hxU] at hz'
      obtain ⟨i, rfl⟩ := hz'
      exact ⟨i, rfl⟩
    · refine IsLocalHomeomorphOn.mk _ _ fun e _ => ?_
      obtain ⟨U, u, hU, hxU, hUD, hc, hV, hinj⟩ := hloc (p e) (p e).property
      have h1 := e.property
      rw [hV _ hxU] at h1
      obtain ⟨i, hi⟩ := h1
      classical
      refine ⟨{
        toFun := p
        invFun := fun y => if hy : (y : Pm) ∈ U then ⟨(y, u i y), by rw [hV y hy]; exact ⟨i, rfl⟩⟩
            else e
        source := {e : E | (p e : Pm) ∈ U ∧ e.val.2 = u i (p e)}
        target := {y : D | (y : Pm) ∈ U}
        map_source' := fun e he => he.1
        map_target' := fun y hy => by
          simp only [mem_ofPred_eq] at hy
          simp only [hy, dite_true]
          exact ⟨hy, rfl⟩
        left_inv' := fun e he => by
          rw [dite_eq_left he.1]
          exact Subtype.ext (Prod.ext rfl he.2.symm)
        right_inv' := fun y hy => by simp only [mem_ofPred_eq] at hy; simp only [hy, dite_true]; rfl
        open_source := hsheet U u hU hc hV hinj i
        open_target := hU.preimage continuous_subtypeVal
        continuousOn_toFun := hpc.continuousOn
        continuousOn_invFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          have : ({y : D | (y : Pm) ∈ U}.domRestrict fun y => if hy : (y : Pm) ∈ U then (⟨(y,
              u i y), by rw [hV y hy]; exact ⟨i, rfl⟩⟩ : E) else e) =
              fun y => ⟨(y.val, u i y.val), by rw [hV _ y.property]; exact ⟨i, rfl⟩⟩ := by
            funext y; exact dite_eq_left y.property
          rw [this]
          refine Continuous.subtype_mk (continuous_subtypeVal.prodMk ?_) _
          exact (hc i).comp_continuous (continuous_subtypeVal.comp continuous_subtypeVal)
              fun y => y.property }, ⟨hxU, hi.symm⟩, fun _ _ => rfl⟩
  have hct : ContractibleSpace D := hDc.contractibleSpace ⟨x₀, hx₀⟩
  have : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id D) ⟨x₀, hx₀⟩
      ⟨(⟨x₀, hx₀⟩, z₀), hz₀⟩ rfl
  classical
  refine ⟨fun s : Pm => if hs : s ∈ D then (F ⟨s, hs⟩).val.2 else 0, ?_, ?_, fun s hs => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (D.domRestrict fun s : Pm => if hs : s ∈ D then (F ⟨s, hs⟩).val.2 else 0) =
        fun s => (F s).val.2 := by
      funext s; exact dite_eq_left s.property
    rw [this]; exact hzc.comp F.continuous
  · simp only [hx₀, dite_true, h1]
  · simp only [hs, dite_true]
    have h3 := (F ⟨s, hs⟩).property
    have h4 : (F ⟨s, hs⟩).val.1 = ⟨s, hs⟩ := congrFun h2 ⟨s, hs⟩
    rwa [h4] at h3

/-- the local description of a finite set that depends continuously on `s ∈ D` -/
def Sheets {Pm : Type*} [TopologicalSpace Pm] (D : Set Pm) (n : ℕ) (V : Pm → Set ℂ) :
    Prop :=
  ∀ x ∈ D,
    ∃ (U : Set Pm) (u : Fin n → Pm → ℂ),
      IsOpen U ∧
        x ∈ U ∧
          U ⊆ D ∧
            (∀ i, ContinuousOn (u i) U) ∧
              (∀ s ∈ U, V s = range fun i => u i s) ∧ ∀ s ∈ U, ∀ i j, u i s = u j s → i = j

lemma sheet_near {U : Set ℂ} {n : ℕ} {V : ℂ → Set ℂ} {u : Fin n → ℂ → ℂ} (hU : IsOpen U)
    (hc : ∀ i, ContinuousOn (u i) U) (hV : ∀ s ∈ U, V s = range fun i => u i s)
    (hinj : ∀ s ∈ U, ∀ i j, u i s = u j s → i = j) {w : ℂ → ℂ} {x : ℂ} (hx : x ∈ U)
    (hw : ContinuousAt w x) (hwV : ∀ᶠ s in 𝓝 x, w s ∈ V s) {i : Fin n} (hi : w x = u i x) :
    ∀ᶠ s in 𝓝 x, w s = u i s :=
  by
  have h3 : ∀ᶠ s in 𝓝 x, ∀ j, j ≠ i → w s ≠ u j s :=
    eventually_all.2 fun j => by
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ h => absurd hj h
      · exact
          ((hw.sub ((hc j).continuousAt (hU.mem_nhds hx))).eventually_ne
                (sub_ne_zero.2 fun h => hj (hinj _ hx _ _ (by rw [← h, hi])))).mono
            fun _ h _ => sub_ne_zero.1 h
  filter_upwards [h3, hwV, hU.mem_nhds hx] with s a b c
  rw [hV s c] at b
  obtain ⟨j, hj⟩ := b
  by_cases hji : j = i
  · rw [← hji]; exact hj.symm
  · exact absurd hj.symm (a j hji)

/-- selections that agree at a point agree -/
theorem section_unique {D S : Set ℂ} {n : ℕ} {V : ℂ → Set ℂ} (hloc : Sheets D n V)
    (hS : IsOpen S) (hSc : IsPreconnected S) (hSD : S ⊆ D) {w w' : ℂ → ℂ}
    (hw : ContinuousOn w S) (hw' : ContinuousOn w' S) (h : ∀ s ∈ S, w s ∈ V s)
    (h' : ∀ s ∈ S, w' s ∈ V s) {x₀ : ℂ} (hx₀ : x₀ ∈ S) (h0 : w x₀ = w' x₀) : EqOn w w' S :=
  by
  have hA : IsOpen {s | s ∈ S ∧ w s = w' s} :=
    by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hxe⟩
    obtain ⟨U, u, hU, hxU, -, hc, hV, hinj⟩ := hloc x (hSD hx)
    have h1 := h x hx
    rw [hV x hxU] at h1
    obtain ⟨i, hi⟩ := h1
    have hSx := hS.mem_nhds hx
    filter_upwards [hSx,
      sheet_near hU hc hV hinj hxU (hw.continuousAt hSx)
        (by filter_upwards [hSx] with s hs using h s hs) hi.symm,
      sheet_near hU hc hV hinj hxU (hw'.continuousAt hSx)
        (by filter_upwards [hSx] with s hs using h' s hs) (hxe ▸ hi.symm)] with
      s a b c
    exact ⟨a, by rw [b, c]⟩
  have hB : IsOpen {s | s ∈ S ∧ w s ≠ w' s} :=
    by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hxe⟩
    have hSx := hS.mem_nhds hx
    filter_upwards [hSx,
      ((hw.continuousAt hSx).sub (hw'.continuousAt hSx)).eventually_ne
        (sub_ne_zero.2 hxe)] with
      s a b
    exact ⟨a, sub_ne_zero.1 b⟩
  have h1 :=
    hSc.subset_left_of_subset_union hA hB (Set.disjoint_left.2 fun s a b => b.2 a.2)
      (fun s hs => by by_cases e : w s = w' s; exacts [Or.inl ⟨hs, e⟩, Or.inr ⟨hs, e⟩])
      ⟨x₀, hx₀, hx₀, h0⟩
  exact fun s hs => (h1 hs).2

section
variable {κ : ℝ} {ψ : ℂ → ℂ} {n : ℕ}

lemma norm_lt {s : ℂ} (hκ : 0 < κ) (hs : s.re < Real.log κ) :
    ‖1 + exp s‖ < 1 + κ ∧ 1 + exp s ≠ 1 ∧ ‖exp s‖ < κ :=
  by
  have h1 : ‖exp s‖ < κ := by rw [norm_exp]; exact (Real.lt_log_iff_exp_lt hκ).1 hs
  refine ⟨(norm_add_le _ _).trans_lt (by rw [norm_one]; linarith), by simp, h1⟩

/-- the points of `W`, near a parameter -/
lemma local_sheets (h : Comp κ ψ n) (hκ : 0 < κ) {x : ℂ} (hx : x.re < Real.log κ) :
    ∃ (U : Set ℂ) (u : Fin n → ℂ → ℂ),
      IsOpen U ∧
        x ∈ U ∧
          U ⊆ {s | s.re < Real.log κ} ∧
            (∀ i, ∀ s ∈ U, AnalyticAt ℂ (u i) s) ∧
              (∀ s ∈ U, W ψ n (1 + exp s) = range fun i => u i s) ∧
                ∀ s ∈ U, ∀ i j, u i s = u j s → i = j :=
  by
  obtain ⟨hμ, hμ1, -⟩ := norm_lt hκ hx
  obtain ⟨v, hv, hvc⟩ := (lemma_4_1_c h hκ).1 _ hμ hμ1
  have hT : ContinuousAt (fun s => 1 + exp s) x := by fun_prop
  have h1 := hT.eventually (hvc.and hv.eventually_analyticAt)
  have h2 : ∀ᶠ s in 𝓝 x, s.re < Real.log κ :=
    (isOpen_lt continuous_re continuous_const).mem_nhds hx
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.1 (h1.and h2)
  refine
    ⟨U, fun i s => (f (ψ (1 + exp s)))^[i] (v (1 + exp s)), hUo, hxU, fun s hs => (hU hs).2,
      fun i s hs => ?_, fun s hs => ?_, fun s hs i j hij => ?_⟩
  · obtain ⟨⟨-, a2⟩, a3⟩ := hU hs
    have a4 := an_iter (h.analytic (norm_lt hκ a3).1) a2 i
    exact
      AnalyticAt.comp (g := fun μ => (f (ψ μ))^[i] (v μ)) (f := fun s => 1 + exp s) a4
        (by fun_prop)
  · obtain ⟨⟨a1, -⟩, -⟩ := hU hs
    rw [a1.2]; ext z;
    simp only [cyc, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio, mem_range]
    exact ⟨fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩, fun ⟨i, he⟩ => ⟨i, i.isLt, he⟩⟩
  · obtain ⟨⟨a1, -⟩, -⟩ := hU hs
    have := iter_inj a1.1 hij
    rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at this
    exact Fin.ext this

lemma sheets (h : Comp κ ψ n) (hκ : 0 < κ) :
    Sheets {s | s.re < Real.log κ} n fun s => W ψ n (1 + exp s) := fun x hx =>
  by
  obtain ⟨U, u, h1, h2, h3, h4, h5, h6⟩ := local_sheets h hκ hx
  exact
    ⟨U, u, h1, h2, h3, fun i s hs => (h4 i s hs).continuousAt.continuousWithinAt, h5, h6⟩

/-- a continuous selection of `W` is holomorphic -/
lemma section_an (h : Comp κ ψ n) (hκ : 0 < κ) {w : ℂ → ℂ}
    (hw : ContinuousOn w {s | s.re < Real.log κ})
    (hwV : ∀ s : ℂ, s.re < Real.log κ → w s ∈ W ψ n (1 + exp s)) {x : ℂ}
    (hx : x.re < Real.log κ) : AnalyticAt ℂ w x :=
  by
  have hD : IsOpen {s : ℂ | s.re < Real.log κ} := isOpen_lt continuous_re continuous_const
  obtain ⟨U, u, h1, h2, h3, h4, h5, h6⟩ := local_sheets h hκ hx
  have h7 := hwV x hx
  rw [h5 x h2] at h7
  obtain ⟨i, hi⟩ := h7
  refine (h4 i x h2).congr ?_
  filter_upwards [sheet_near h1 (fun i s hs => (h4 i s hs).continuousAt.continuousWithinAt)
      h5 h6 h2 (hw.continuousAt (hD.mem_nhds hx))
      (by filter_upwards [hD.mem_nhds hx] with s hs using hwV s hs) hi.symm] with
    s hs using hs.symm

/-- a point of `W` is a point of the cycle of multiplier `μ` -/
lemma cycle_of_mem (h : Comp κ ψ n) (hκ : 0 < κ) {s z : ℂ} (hs : s.re < Real.log κ)
    (hz : z ∈ W ψ n (1 + exp s)) :
    IsCycle (ψ (1 + exp s)) n z (1 + exp s) ∧ W ψ n (1 + exp s) = cyc (ψ (1 + exp s)) n z :=
  by
  obtain ⟨hμ, hμ1, -⟩ := norm_lt hκ hs
  obtain ⟨v, hv, hvc⟩ := (lemma_4_1_c h hκ).1 _ hμ hμ1
  obtain ⟨a1, a2⟩ := hvc.self_of_nhds
  rw [a2] at hz ⊢
  have hz' : z ∈ cyc (ψ (1 + exp s)) n (v (1 + exp s)) := hz
  refine ⟨?_, by rw [cyc_eq_of_mem a1 hz']⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz'
  exact isCycle_shift a1 i

/-- **The labels continue to the half-plane.** -/
theorem labelled_extend {Ψ : ℂ → ℂ} {p q : ℕ} {ξ α₀ : ℂ} {Λ : ℝ} {w : ℤ → ℂ → ℂ}
    (L : Labelled Ψ ψ p q ξ α₀ Λ w) (h : Comp κ ψ (p * q)) (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ w' : ℤ → ℂ → ℂ,
      Labelled Ψ ψ p q ξ α₀ (Real.log κ) w' ∧
        ∀ i s, s.re < Λ → s.re < Real.log κ → w' i s = w i s :=
  by
  set D : Set ℂ := {s | s.re < Real.log κ} with hDd
  have hD : IsOpen D := isOpen_lt continuous_re continuous_const
  have hDc : Convex ℝ D := convex_halfSpace_re_lt _
  have hn := h.n_pos
  set S : Set ℂ := {s | s.re < min Λ (Real.log κ)} with hSd
  have hS : IsOpen S := isOpen_lt continuous_re continuous_const
  have hSc : Convex ℝ S := convex_halfSpace_re_lt _
  have hSD : S ⊆ D := fun s hs =>
    (show s.re < min Λ (Real.log κ) from hs).trans_le (min_le_right _ _)
  have hSΛ : ∀ s ∈ S, s.re < Λ := fun s hs =>
    (show s.re < min Λ (Real.log κ) from hs).trans_le (min_le_left _ _)
  set x₀ : ℂ := ((min Λ (Real.log κ) - 1 : ℝ) : ℂ)
  have hx₀ : x₀ ∈ S := by
    change x₀.re < min Λ (Real.log κ); rw [show x₀.re = min Λ (Real.log κ) - 1 from ofReal_re _];
        exact sub_one_lt _
  have hWw : ∀ s ∈ S, ∀ i, w i s ∈ W ψ (p * q) (1 + exp s) := fun s hs i => by
    rw [labelled_eq_W L h hκ (hSΛ s hs) (norm_lt hκ (hSD hs)).1]; exact ⟨i, rfl⟩
  obtain ⟨w₀, h1, h2, h3⟩ := exists_section hD hDc (sheets h hκ) (hSD hx₀) (hWw x₀ hx₀ 0)
  have hcy : ∀ s ∈ D, IsCycle (ψ (1 + exp s)) (p * q) (w₀ s) (1 + exp s) := fun s hs =>
    (cycle_of_mem h hκ hs (h3 s hs)).1
  have hwcont : ∀ i, ContinuousOn (w i) S := fun i s hs =>
    (L.diff i s (hSΛ s hs)).continuousAt.continuousWithinAt
  have heq0 : EqOn w₀ (w 0) S :=
    section_unique (sheets h hκ) hS hSc.isPreconnected hSD (h1.mono hSD) (hwcont 0)
      (fun s hs => h3 s (hSD hs)) (fun s hs => hWw s hs 0) hx₀ h2
  set w' : ℤ → ℂ → ℂ := fun i s => lab (ψ (1 + exp s)) (p * q) (w₀ s) i with hw'
  have han : ∀ i, ∀ s ∈ D, AnalyticAt ℂ (w' i) s := fun i s hs =>
    by
    have a1 := section_an h hκ h1 h3 hs
    have a2 : AnalyticAt ℂ (fun s => ψ (1 + exp s)) s :=
      AnalyticAt.comp (g := ψ) (f := fun s => 1 + exp s) (h.analytic (norm_lt hκ hs).1)
        (by fun_prop)
    exact
      AnalyticAt.comp (g := fun v : ℂ × ℂ => (f v.1)^[(i % (p * q : ℕ)).toNat] v.2) (f :=
        fun s => (ψ (1 + exp s), w₀ s)) (FinOrb.contDiff_iter _).contDiffAt.analyticAt
        (AnalyticAt.prod a2 a1)
  have hiter : ∀ s ∈ S, ∀ m : ℕ, (f (ψ (1 + exp s)))^[m] (w 0 s) = w m s := by
    intro s hs m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Function.iterate_succ_apply', ih, L.dyn _ _ (hSΛ s hs)]
        push_cast
        rfl
  have hagree : ∀ i, ∀ s ∈ S, w' i s = w i s := fun i s hs =>
    by
    have hz : (0 : ℤ) < (p * q : ℕ) := by exact_mod_cast hn
    simp only [hw', lab]
    rw [heq0 hs, hiter s hs, Int.toNat_of_nonneg (Int.emod_nonneg i hz.ne')]
    have hp : ∀ i, w (i + (p * q : ℕ)) = w i := fun i => funext fun s => L.per i s
    have h1 := per_mul hp (i % (p * q : ℕ)) (i / (p * q : ℕ))
    rw [show i % ((p * q : ℕ) : ℤ) + i / ((p * q : ℕ) : ℤ) * ((p * q : ℕ) : ℤ) = i by
        rw [mul_comm (i / _)]; exact Int.emod_add_mul_ediv _ _] at h1
    rw [← h1]
  have hmem : ∀ i, ∀ s ∈ D, w' i s ∈ W ψ (p * q) (1 + exp s) := fun i s hs => by
    rw [(cycle_of_mem h hκ hs (h3 s hs)).2]; exact (hcy s hs).mem _
  refine
    ⟨w',
      ⟨L.base, fun i s => lab_per _ _ _ i, fun i s hs => (han i s hs).differentiableAt,
        fun i s hs => lab_step hn (hcy s hs).fix i, fun i s hs => ?_, fun i s hs =>
        lab_isCycle (hcy s hs) i, fun i j s hs hij he => hij (lab_inj (hcy s hs) he),
        fun ν' hν i s hs => ?_, fun i => ?_⟩,
      fun i s a b => hagree i s (lt_min a b)⟩
  · have a1 := lab_isCycle (hcy s hs) i
    refine a1.hasDerivAt (fun h0 => ?_) (a1.mem 0)
    have a2 := (norm_lt hκ hs).2.2
    have : exp s = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at a2; linarith
  · have hsh : ∀ s : ℂ, (s + 2 * π * I).re = s.re := fun s => by simp
    have hex : ∀ s : ℂ, exp (s + 2 * π * I) = exp s := fun s => by
      rw [exp_add, exp_two_pi_mul_I, mul_one]
    have a1 : EqOn (fun s => w' i (s + 2 * π * I)) (w' (i + (ν' * p : ℕ))) D :=
      by
      refine
        section_unique (sheets h hκ) hD hDc.isPreconnected subset_rfl (fun s hs => ?_)
          (fun s hs => (han _ s hs).continuousAt.continuousWithinAt) (fun s hs => ?_)
          (fun s hs => hmem _ s hs) (hSD hx₀) ?_
      · have e : s + 2 * π * I ∈ D := by
          change (s + 2 * π * I).re < Real.log κ; rw [hsh]
          exact hs
        exact
          (ContinuousAt.comp (g := w' i) (f := fun s => s + 2 * π * I)
              (han i _ e).continuousAt (by fun_prop)).continuousWithinAt
      · have e : s + 2 * π * I ∈ D := by
          change (s + 2 * π * I).re < Real.log κ; rw [hsh]
          exact hs
        have := hmem i _ e; rwa [hex] at this
      · have e : x₀ + 2 * π * I ∈ S := by
          change (x₀ + 2 * π * I).re < min Λ (Real.log κ)
          rw [hsh]; exact hx₀
        simp only [hagree _ _ e, hagree _ _ hx₀, L.turn ν' hν i x₀ (hSΛ _ hx₀)]
    exact a1 hs
  · refine (L.lim i).congr' ?_
    have : ∀ᶠ s : ℂ in left, s.re < min Λ (Real.log κ) := by
      rw [left]
      exact tendsto_comap.eventually (eventually_lt_atBot _)
    filter_upwards [this] with s hs using (hagree i s hs).symm

end

end MLC.RootCont
