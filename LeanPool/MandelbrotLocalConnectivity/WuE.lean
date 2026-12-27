/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WvR
public import LeanPool.MandelbrotLocalConnectivity.NcO

/-!
# `GapEx`, part 1

Package E2 (`notes-review/GapEx.md`).

* `Dyn.short_path` (F4): two rays that land at one point are joined close to it, on a given side;
  `Dyn.side` (F3): the sides of a ray and of its image;
* `outer` (F1): a petal that meets the petal `i` is on the outer side of the rays `e1`, `e2` at
  all places;
* `one_ray`: a curve over a ray is one ray; `Stg.isl_pet`, `Stg.isl_il`: the projections of the
  islands; **`Stg.ray`** (T): the lift at the time `s p` of a curve over a ray of the flower is
  one ray, and it lands in the island.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.StarRot

/-- two curves one after the other -/
lemma glue {f₁ f₂ : ℝ → ℂ} (h₁ : ContinuousOn f₁ (Icc 0 1)) (h₂ : ContinuousOn f₂ (Icc 0 1))
    (e : f₁ 1 = f₂ 0) :
    ∃ κ : ℝ → ℂ,
      ContinuousOn κ (Icc 0 1) ∧
        κ 0 = f₁ 0 ∧
          κ 1 = f₂ 1 ∧
            (∀ u ∈ Icc (0 : ℝ) 1,
                (∃ v ∈ Icc (0 : ℝ) 1, κ u = f₁ v) ∨ ∃ v ∈ Icc (0 : ℝ) 1, κ u = f₂ v) ∧
              ∀ u ∈ Ioo (0 : ℝ) 1,
                (∃ v ∈ Ioc (0 : ℝ) 1, κ u = f₁ v) ∨ ∃ v ∈ Ico (0 : ℝ) 1, κ u = f₂ v :=
  by
  refine
    ⟨fun u => if u ≤ 1 / 2 then f₁ (2 * u) else f₂ (2 * u - 1), ?_, by norm_num, by
      norm_num, fun u hu => ?_, fun u hu => ?_⟩
  · refine
      ContinuousOn.if (fun u hu => ?_) (h₁.comp (by fun_prop) fun u hu => ?_)
        (h₂.comp (by fun_prop) fun u hu => ?_)
    · have : u = 1 / 2 := frontier_le_subset_eq continuous_id continuous_const hu.2
      rw [this]; norm_num; exact e
    · have h : u ≤ 1 / 2 := closure_minimal (fun _ h => h) isClosed_Iic hu.2
      exact ⟨by linarith [hu.1.1], by linarith⟩
    · have h : 1 / 2 ≤ u := closure_minimal (fun v h => (not_le.1 h).le) isClosed_Ici hu.2
      exact ⟨by linarith, by linarith [hu.1.2]⟩
  · by_cases h : u ≤ 1 / 2
    · exact .inl ⟨2 * u, ⟨by linarith [hu.1], by linarith⟩, by simp only [ite_eq_left h]⟩
    · exact
        .inr ⟨2 * u - 1, ⟨by linarith, by linarith [hu.2]⟩, by simp only [ite_eq_right h]⟩
  · by_cases h : u ≤ 1 / 2
    · exact .inl ⟨2 * u, ⟨by linarith [hu.1], by linarith⟩, by simp only [ite_eq_left h]⟩
    · exact
        .inr ⟨2 * u - 1, ⟨by linarith, by linarith [hu.2]⟩, by simp only [ite_eq_right h]⟩

namespace Dyn
variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} (X : Dyn r K P g) {y y' : ℂ}
  {A B A' B' : ℝ}
include X

/-- **A short path from one ray to the other**, on the side of the arc `(B, A + 1)` (`GapEx.md`,
(F4)). From Janiszewski's theorem. -/
theorem short_path (hy : y ∈ K) (h0 : A < B) (h1 : B < A + 1) (hA : Ld r A y) (hB : Ld r B y)
    {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) :
    ∃ σ ∈ Ioo 0 τ, ∃ κ : ℝ → ℂ, ContinuousOn κ (Icc 0 1) ∧ κ 0 = r B σ ∧ κ 1 = r A σ ∧ (∀ u ∈ Icc
        (0 : ℝ) 1, κ u ∈ ball y ρ) ∧ ∀ u ∈ Ioo (0 : ℝ) 1, κ u ∈ Sec r y B (A + 1) := by
  obtain ⟨T₀, hT₀⟩ := X.inf _ (isBounded_ball (x := y) (r := ρ))
  set T := max T₀ 1 with hT
  have T0 : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hTb : ∀ θ t, 0 < t → r θ t ∈ ball y ρ → t < T := fun θ t ht h => by
    by_contra! hc; exact hT₀ θ t ((le_max_left _ _).trans hc) ht h
  -- the tails
  obtain ⟨σ₀, s0, hs⟩ : ∃ σ₀ > 0, ∀ t ∈ Ioo 0 σ₀, r A t ∈ ball y ρ ∧ r B t ∈ ball y ρ := by
    obtain ⟨u, hu, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((hA.eventually (ball_mem_nhds y
        hρ)).and (hB.eventually (ball_mem_nhds y hρ)))
    exact ⟨u, hu, fun t ht => h ht⟩
  have sT : σ₀ ≤ T := by
    by_contra! hc; exact (hTb A _ T0 (hs T ⟨T0, hc⟩).1).false
  set σ := min σ₀ τ / 2 with hσ
  have m0 : 0 < min σ₀ τ := lt_min s0 hτ
  have σ0 : 0 < σ := half_pos m0
  have σs : σ < σ₀ := (half_lt_self m0).trans_le (min_le_left _ _)
  have στ : σ < τ := (half_lt_self m0).trans_le (min_le_right _ _)
  have cθ : ∀ {t}, 0 < t → Continuous fun θ => r θ t := fun ht => continuousOn_univ.1 (X.cont.comp
      (f := fun θ : ℝ => (θ, _)) (by fun_prop) fun θ _ => ⟨mem_univ _, ht⟩)
  obtain ⟨ξ, x0, x1, hx⟩ : ∃ ξ > 0, ξ < A + 1 - B ∧ ∀ v ∈ Icc (0 : ℝ) 1, r (B + ξ * v)
      σ ∈ ball y ρ ∧ r (A + 1 - ξ * v) σ ∈ ball y ρ := by
    have e1 : ∀ᶠ ξ in 𝓝 (0 : ℝ), r (B + ξ) σ ∈ ball y ρ := ((cθ σ0).comp (by
        fun_prop : Continuous fun ξ : ℝ => B + ξ)).continuousAt.preimage_mem_nhds
        (by simp only [Function.comp, add_zero]; exact isOpen_ball.mem_nhds (hs σ ⟨σ0, σs⟩).2)
    have e2 : ∀ᶠ ξ in 𝓝 (0 : ℝ), r (A + 1 - ξ) σ ∈ ball y ρ := ((cθ σ0).comp (by fun_prop :
        Continuous fun ξ : ℝ => A + 1 - ξ)).continuousAt.preimage_mem_nhds
      (by have := X.add A 1 σ0; push_cast at this; simp only [Function.comp, sub_zero,
          this]; exact isOpen_ball.mem_nhds (hs σ ⟨σ0, σs⟩).1)
    obtain ⟨ε, ε0, he⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and e2)
    have p : 0 < min ε (A + 1 - B) := lt_min ε0 (by linarith)
    refine ⟨min ε (A + 1 - B) / 2, half_pos p, (half_lt_self p).trans_le (min_le_right _ _),
        fun v hv => he _ ?_⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by have := hv.1; positivity)]
    calc _ ≤ min ε (A + 1 - B) / 2 * 1 := by gcongr; exact hv.2
      _ < ε := by rw [mul_one]; exact (half_lt_self p).trans_le (min_le_left _ _)
  have i2 : B + ξ ∈ Ioo B (A + 1) := ⟨by linarith, by linarith⟩
  have i1 : A + 1 - ξ ∈ Ioo B (A + 1) := ⟨by linarith, by linarith⟩
  -- the two closed sets
  set arc := (fun θ => r θ T) '' Icc A B with harc
  set F := (ry r y A ∪ ry r y B) ∩ {w | g w ≤ T} ∪ arc with hF
  set J := r A '' Icc σ₀ T ∪ arc ∪ r B '' Icc σ₀ T with hJ
  have arcC : IsCompact arc := isCompact_Icc.image (cθ T0)
  have cI : ∀ θ, ContinuousOn (r θ) (Icc σ₀ T) := fun θ => (X.cray θ).mono fun t ht => s0.trans_le
      ht.1
  have Fc : IsClosed F := (((X.ry_closed hA).union (X.ry_closed hB)).inter (isClosed_le X.gc
      continuous_const)).union arcC.isClosed
  have Jc : IsClosed J := (((isCompact_Icc.image_of_continuousOn (cI A)).union arcC).union
      (isCompact_Icc.image_of_continuousOn (cI B))).isClosed
  have Gc : IsClosed ((ball y ρ)ᶜ ∪ J) := isOpen_ball.isClosed_compl.union Jc
  have Jg : ∀ w ∈ J, σ₀ ≤ g w := by
    rintro w ((⟨t, ht, rfl⟩ | ⟨θ, -, rfl⟩) | ⟨t, ht, rfl⟩)
    · rw [X.gr _ _ (s0.trans_le ht.1)]; exact ht.1
    · simp only; rw [X.gr _ _ T0]; exact sT
    · rw [X.gr _ _ (s0.trans_le ht.1)]; exact ht.1
  have FG : F ∩ ((ball y ρ)ᶜ ∪ J) = J := by
    refine Subset.antisymm ?_ fun w hw => ⟨?_, .inr hw⟩
    · rintro w ⟨hw, hw' | hw'⟩
      swap; · exact hw'
      rcases hw with ⟨(h | ⟨t, ht, rfl⟩) | (h | ⟨t, ht, rfl⟩), h2⟩ | h
      · exact absurd (by rw [h]; exact mem_ball_self hρ) hw'
      · have ht : 0 < t := ht
        have h2 : g (r A t) ≤ T := h2
        rw [X.gr _ _ ht] at h2
        exact .inl (.inl ⟨t, ⟨not_lt.1 fun h => hw' (hs t ⟨ht, h⟩).1, h2⟩, rfl⟩)
      · exact absurd (by rw [h]; exact mem_ball_self hρ) hw'
      · have ht : 0 < t := ht
        have h2 : g (r B t) ≤ T := h2
        rw [X.gr _ _ ht] at h2
        exact .inr ⟨t, ⟨not_lt.1 fun h => hw' (hs t ⟨ht, h⟩).2, h2⟩, rfl⟩
      · exact .inl (.inr h)
    · rcases hw with (⟨t, ht, rfl⟩ | h) | ⟨t, ht, rfl⟩
      · have t0 := s0.trans_le ht.1
        exact .inl ⟨.inl (.inr ⟨t, t0, rfl⟩), by simp only [mem_ofPred_eq]; rw [X.gr _ _ t0]; exact
          ht.2⟩
      · exact .inr h
      · have t0 := s0.trans_le ht.1
        exact .inl ⟨.inr (.inr ⟨t, t0, rfl⟩), by simp only [mem_ofPred_eq]; rw [X.gr _ _ t0]; exact
          ht.2⟩
  have Jp : IsPreconnected J := by
    have a1 : r A T ∈ arc := ⟨A, ⟨le_rfl, h0.le⟩, rfl⟩
    have a2 : r B T ∈ arc := ⟨B, ⟨h0.le, le_rfl⟩, rfl⟩
    have p : IsPreconnected arc := isPreconnected_Icc.image _ (cθ T0).continuousOn
    exact IsPreconnected.union (r B T) (.inr a2) ⟨T, ⟨sT, le_rfl⟩, rfl⟩ (IsPreconnected.union (r A
        T) ⟨T, ⟨sT, le_rfl⟩, rfl⟩ a1 (isPreconnected_Icc.image _ (cI A)) p)
        (isPreconnected_Icc.image _ (cI B))
  -- off `F`: over the angles of the arc
  have offF : Disjoint ((fun q : ℝ × ℝ => r q.1 q.2) '' (Ioo B (A + 1) ×ˢ Ioi 0)) F :=
      disjoint_left.2 fun w hw hw' => by
    obtain ⟨⟨θ, u⟩, ⟨hθ, hu⟩, rfl⟩ := hw
    have hu : 0 < u := hu
    have hθ : B < θ ∧ θ < A + 1 := hθ
    have no : ∀ θ' ∈ Icc A B, ∀ k : ℤ, θ' ≠ θ + k := fun θ' h k e => by
      rw [e] at h
      have g1 : (-1 : ℝ) < k := by linarith [h.1]
      have g2 : (k : ℝ) < 0 := by linarith [h.2]
      have g1 : (-1 : ℤ) < k := by exact_mod_cast g1
      have g2 : k < (0 : ℤ) := by exact_mod_cast g2
      omega
    rcases hw' with ⟨h | h, -⟩ | ⟨θ', h, e⟩
    · obtain ⟨k, hk⟩ := X.ray_mem_ry hy hu h; exact no A ⟨le_rfl, h0.le⟩ k hk
    · obtain ⟨k, hk⟩ := X.ray_mem_ry hy hu h; exact no B ⟨h0.le, le_rfl⟩ k hk
    · obtain ⟨-, k, hk⟩ := (X.inj θ θ' u T hu T0).1 e.symm; exact no θ' h k hk
  -- off `G`: along the tails
  have tail : ∀ θ, Ld r θ y → IsPreconnected ({y} ∪ r θ '' Ioo 0 σ₀) := fun θ hθ => by
    refine (isPreconnected_Ioo.image _ ((X.cray θ).mono fun t ht => ht.1)).subset_closure
        subset_union_right (union_subset (singleton_subset_iff.2 ?_) subset_closure)
    exact mem_closure_of_tendsto hθ (by
      filter_upwards [Ioo_mem_nhdsGT s0] with t ht using mem_image_of_mem _ ht)
  set D₁ := (fun v => r (A + 1 - ξ * v) σ) '' Icc (0 : ℝ) 1 with hD₁
  set D₂ := (fun v => r (B + ξ * v) σ) '' Icc (0 : ℝ) 1 with hD₂
  have cD₁ : Continuous fun v => r (A + 1 - ξ * v) σ := (cθ σ0).comp (by fun_prop)
  have cD₂ : Continuous fun v => r (B + ξ * v) σ := (cθ σ0).comp (by fun_prop)
  have eA : r (A + 1) σ = r A σ := by have := X.add A 1 σ0; push_cast at this; exact this
  have hD : IsPreconnected (({y} ∪ r A '' Ioo 0 σ₀ ∪ D₁) ∪ ({y} ∪ r B '' Ioo 0 σ₀ ∪ D₂)) := by
    refine IsPreconnected.union y (.inl (.inl rfl)) (.inl (.inl rfl)) ?_ ?_
    · exact IsPreconnected.union (r A σ) (.inr ⟨σ, ⟨σ0, σs⟩, rfl⟩) ⟨0, ⟨le_rfl, zero_le_one⟩,
        by simp [eA]⟩ (tail A hA) (isPreconnected_Icc.image _ cD₁.continuousOn)
    · exact IsPreconnected.union (r B σ) (.inr ⟨σ, ⟨σ0, σs⟩, rfl⟩) ⟨0, ⟨le_rfl, zero_le_one⟩,
        by simp⟩ (tail B hB) (isPreconnected_Icc.image _ cD₂.continuousOn)
  have offG : Disjoint (({y} ∪ r A '' Ioo 0 σ₀ ∪ D₁) ∪ ({y} ∪ r B '' Ioo 0 σ₀ ∪ D₂))
      ((ball y ρ)ᶜ ∪ J) := disjoint_left.2 fun w hw hw' => by
    have key : w ∈ ball y ρ ∧ g w < σ₀ := by
      rcases hw with ((h | ⟨t, ht, rfl⟩) | ⟨v, hv, rfl⟩) | ((h | ⟨t, ht, rfl⟩) | ⟨v, hv, rfl⟩)
      · rw [h]; exact ⟨mem_ball_self hρ, by rw [X.gK y hy]; exact s0⟩
      · exact ⟨(hs t ht).1, by rw [X.gr _ _ ht.1]; exact ht.2⟩
      · exact ⟨(hx v hv).2, by simp only; rw [X.gr _ _ σ0]; exact σs⟩
      · rw [h]; exact ⟨mem_ball_self hρ, by rw [X.gK y hy]; exact s0⟩
      · exact ⟨(hs t ht).2, by rw [X.gr _ _ ht.1]; exact ht.2⟩
      · exact ⟨(hx v hv).1, by simp only; rw [X.gr _ _ σ0]; exact σs⟩
    rcases hw' with h | h
    · exact h key.1
    · exact absurd (Jg w h) (not_le.2 key.2)
  have hsub : (F ∪ ((ball y ρ)ᶜ ∪ J))ᶜ ⊆ ball y ρ := fun w hw => by by_contra h; exact hw (.inr
      (.inl h))
  have m1 : r (A + 1 - ξ) σ ∈ connectedComponentIn (F ∪ ((ball y ρ)ᶜ ∪ J))ᶜ (r (B + ξ) σ) :=
    MilS.jan_closed Fc Gc (by rw [FG]; exact Jp) (X.box_conn B (A + 1)) hD offF offG ⟨(_, _), ⟨i2,
        σ0⟩, rfl⟩ ⟨(_, _), ⟨i1, σ0⟩, rfl⟩ (.inr (.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩))
        (.inl (.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩))
      (isBounded_ball.subset ((connectedComponentIn_subset _ _).trans hsub))
  set Q := connectedComponentIn (F ∪ ((ball y ρ)ᶜ ∪ J))ᶜ (r (B + ξ) σ) with hQ
  have m2 : r (B + ξ) σ ∈ Q := mem_connectedComponentIn fun h => h.elim (disjoint_left.1 offF ⟨(_,
      _), ⟨i2, σ0⟩, rfl⟩) (disjoint_left.1 offG (.inr (.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩)))
  have QB : Q ⊆ ball y ρ := (connectedComponentIn_subset _ _).trans hsub
  have Qo : IsOpen Q := (Fc.union Gc).isOpen_compl.connectedComponentIn
  have QS : Q ⊆ Sec r y B (A + 1) := by
    have h2 := X.mem_sec hy h1 (by linarith) i2 σ0
    unfold Sec at h2 ⊢
    rw [connectedComponentIn_eq h2]
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn m2 fun w hw hw' => ?_
    have hwB := QB hw
    refine connectedComponentIn_subset _ _ hw (.inl (.inl ⟨?_, ?_⟩))
    · rcases hw' with h | h
      · exact .inr h
      · have := X.ry_add (y := y) A 1; push_cast at this; rw [this] at h; exact .inl h
    · rcases hw' with (h | ⟨t, ht, rfl⟩) | (h | ⟨t, ht, rfl⟩)
      · rw [h, mem_ofPred_eq, X.gK y hy]; exact T0.le
      · rw [mem_ofPred_eq, X.gr _ _ ht]; exact (hTb _ _ ht hwB).le
      · rw [h, mem_ofPred_eq, X.gK y hy]; exact T0.le
      · rw [mem_ofPred_eq, X.gr _ _ ht]; exact (hTb _ _ ht hwB).le
  obtain ⟨γ, hγ⟩ := (Qo.isConnected_iff_isPathConnected.1 ⟨⟨_, m2⟩,
      isPreconnected_connectedComponentIn⟩).joinedIn _ m2 _ m1
  obtain ⟨κ₁, a1, a2, a3, a4, a5⟩ := glue cD₂.continuousOn (γ.continuous_extend.continuousOn (s :=
      Icc 0 1)) (by simp)
  have inQ : ∀ v, γ.extend v ∈ Q := fun v => hγ _
  obtain ⟨κ, b1, b2, b3, b4, b5⟩ := glue a1 (f₂ := fun v => r (A + 1 - ξ * (1 - v)) σ)
      (cD₁.comp (by fun_prop : Continuous fun v : ℝ => 1 - v)).continuousOn (by rw [a3]; simp)
  refine ⟨σ, ⟨σ0, στ⟩, κ, b1, by rw [b2, a2]; simp, by rw [b3]; simp [eA], fun u hu => ?_,
      fun u hu => ?_⟩
  · rcases b4 u hu with ⟨v, hv, e⟩ | ⟨v, hv, e⟩ <;> rw [e]
    · rcases a4 v hv with ⟨w, hw, e⟩ | ⟨w, hw, e⟩ <;> rw [e]
      exacts [(hx w hw).1, QB (inQ w)]
    · exact (hx (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩).2
  · rcases b5 u hu with ⟨v, hv, e⟩ | ⟨v, hv, e⟩ <;> rw [e]
    · have : (∃ w ∈ Ioc (0 : ℝ) 1, κ₁ v = r (B + ξ * w) σ) ∨ κ₁ v ∈ Q := by
        rcases hv.2.eq_or_lt with h | h
        · right; rw [h, a3]; exact inQ 1
        · rcases a5 v ⟨hv.1, h⟩ with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
          · exact .inl ⟨w, hw, e⟩
          · right; rw [e]; exact inQ w
      rcases this with ⟨w, hw, e⟩ | h
      · rw [e]; exact X.mem_sec hy h1 (by linarith) ⟨by linarith [mul_pos x0 hw.1],
          by nlinarith [hw.2]⟩ σ0
      · exact QS h
    · exact X.mem_sec hy h1 (by linarith) ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩ σ0

/--
**The sides of a ray and of its image** (`GapEx.md`, (F3)): near the ray `B'` what is mapped to
the side `(B, A + 1)` of the ray `B` is on the side `(B', A' + 1)`.
-/
theorem side (hJ : Fib.Janiszewski) (hy : y ∈ K) (hy' : y' ∈ K) (h0 : A < B)
    (h1 : B < A + 1) (hA : Ld r A y) (hB : Ld r B y) (h0' : A' < B')
    (h1' : B' < A' + 1) {m : ℕ} {k : ℤ} (hk : 2 ^ m * B' = B + k) {τ : ℝ}
    (hτ : 0 < τ) :
    ∀ᶠ z in 𝓝 (r B' τ), P^[m] z ∈ Sec r y B (A + 1) → z ∈ Sec r y' B' (A' + 1) :=
  by
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  set ε := min (A' + 1 - B') ((B - A) / 2 ^ m) with hε
  have ε0 : 0 < ε := lt_min (by linarith) (div_pos (by linarith) hp)
  have ho :=
    X.opn (Ioo (B' - ε) (B' + ε) ×ˢ Ioi 0) (prod_mono (subset_univ _) Subset.rfl)
      (isOpen_Ioo.prod isOpen_Ioi)
  filter_upwards [ho.mem_nhds
      ⟨(B', τ), ⟨⟨by simp only; linarith, by simp only; linarith⟩, hτ⟩, rfl⟩]
  rintro _ ⟨⟨θ, u⟩, ⟨hθ, hu⟩, rfl⟩ hz
  have hu : 0 < u := hu
  have hθ : B' - ε < θ ∧ θ < B' + ε := hθ
  simp only at hz ⊢
  rw [X.step_iter _ _ _ hu] at hz
  have hA1 : Ld r (A + 1) y := by have := X.ld_add 1 hA; push_cast at this; exact this
  obtain ⟨j, hj⟩ := X.angle_sec hJ hy h1 (by linarith) hB hA1 (by positivity) hz
  have e1 : ε ≤ A' + 1 - B' := min_le_left _ _
  have e2 : 2 ^ m * ε ≤ B - A := by
    have := min_le_right (A' + 1 - B') ((B - A) / 2 ^ m);
    rw [← hε, le_div_iff₀ hp] at this; linarith
  refine X.mem_sec hy' h1' (by linarith) ⟨?_, by linarith [hθ.2]⟩ hu
  by_contra! hc
  have g1 : 2 ^ m * θ ≤ B + k := by rw [← hk]; gcongr
  have g2 : B + k - (B - A) < 2 ^ m * θ :=
    by
    have : 2 ^ m * (B' - ε) < 2 ^ m * θ := by gcongr; exact hθ.1
    rw [mul_sub, hk] at this; linarith
  have g3 : (0 : ℝ) < ((j + k : ℤ) : ℝ) := by push_cast; linarith [hj.1]
  have g4 : ((j + k : ℤ) : ℝ) < 1 := by push_cast; linarith [hj.2]
  have g3 : (0 : ℤ) < j + k := by exact_mod_cast g3
  have g4 : j + k < (1 : ℤ) := by exact_mod_cast g4
  omega
end Dyn
end MLC.StarRot

namespace MLC.Wv
open MLC.CanonProof MLC.Funnel MLC.CoverFacts MLC.Surf MLC.Fl MLC.StarRot MLC.Prim MLC.Tw
  MLC.Btt MLC.Rg

/-- the numbers of the petals: `f^m (Kn) = f^i (K)` -/
lemma kn_img {c y y' : ℂ} {n : ℕ} {t t' : ℝ} {K : Set ℂ} (L : Lv c n t t' y y' K) {m i : ℕ}
    (hm : m < n) (hi : i < n) (h : (i + 1) % n = m) :
    (f c)^[m] '' Tun.Kn c n = (f c)^[i] '' K :=
  by
  have e : ∀ j, (f c)^[j + n] '' K = (f c)^[j] '' K := fun j => by
    rw [Function.iterate_add, image_comp, k_surj L]
  rw [L.kn, ← image_comp, ← Function.iterate_add]
  rcases Nat.lt_or_ge (i + 1) n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h
    rw [show m + (n - 1) = i + n by omega, e]
  · obtain rfl : i = n - 1 := by omega
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self] at h
    rw [← h, Nat.zero_add]

section levels
variable {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ} {x : ℕ → ℂ} {l : ℕ}

/-- **(F1)**: a petal that meets the petal `i` is on the outer side of the rays `e1`, `e2` at all
places -/
theorem outer (S : Nst c (l + 2) n t t' y y' K) (hl : 1 ≤ l) (Cn : Chn c l n t t' y K x)
    (C : Nc.Chain c l n t t' ρ y) {i i' : ℕ} (hi : i < n l) (hi' : i' < n l) (hne : i ≠ i')
    (hm : ((f c)^[i] '' K l ∩ (f c)^[i'] '' K l).Nonempty) (r : ℕ) : (f c)^[i'] '' K l ⊆ Sec (Rb
        c) ((f c)^[i] (x r)) (e2 l n t t' i r) (e1 l n t t' i r + 1) := by
  have H := cx_of S hl Cn
  have L := H.L
  have D := H.dy
  have hn := L.hn
  -- the common points
  have com : ∀ z, z ∈ (f c)^[i] '' K l → z ∈ (f c)^[i'] '' K l → z = (f c)^[i] (y l) :=
      fun z h1 h2 => by
    rw [← kn_img L (Nat.mod_lt _ hn) hi rfl] at h1
    rw [← kn_img L (Nat.mod_lt _ hn) hi' rfl] at h2
    have h3 : (i + 1) % n l ≠ (i' + 1) % n l := fun h => hne (by
      have h4 : i % n l = i' % n l := Nat.ModEq.add_right_cancel' 1 h
      rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h4)
    rw [(Rg.lit_meet C (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h3 h1 h2).2, iter_add]
    rcases Nat.lt_or_ge (i + 1) (n l) with h1 | h1
    · rw [Nat.mod_eq_of_lt h1, show i + 1 + (n l - 1) = i + n l by omega, ← iter_add, L.fix]
    · obtain rfl : i = n l - 1 := by omega
      rw [Nat.sub_add_cancel hn, Nat.mod_self, Nat.zero_add]
  obtain ⟨z, hz, hz'⟩ := hm
  obtain rfl := com z hz hz'
  have hqK : (f c)^[i] (x r) ∈ (f c)^[i] '' K l := mem_image_of_mem _ (H.mem r)
  have hqy : (f c)^[i] (y l) ≠ (f c)^[i] (x r) := fun h => by
    have h1 : ∀ r, (f c)^[n l * r] (x r) = x 0 := fun r => by
      induction r with
      | zero => rfl
      | succ r ih => rw [Nat.mul_succ, Function.iterate_add_apply, H.step, ih]
    have h2 := congrArg (f c)^[n l * r] h
    rw [iter_add, iter_add, Nat.add_comm (n l * r) i, Function.iterate_add_apply (f c) i (n l * r)
        (x r), h1, H.zero] at h2
    exact deep_off L H.L₂ H.h (mem_image_of_mem _ H.L₂.I.ymem) 0 _ h2.symm
  have hq' : (f c)^[i] (x r) ∉ (f c)^[i'] '' K l := fun h => hqy (com _ hqK h).symm
  obtain ⟨κ, k0, -, k1, k2, k3, k4, k5, k6⟩ := H.gi_ang hi r
  obtain ⟨h0, h1, h2⟩ := H.gi_ld i r
  have h1' : Ld (Rb c) (2 ^ i * hh (t l) (n l * (r + 1)) (t' (l + 1)) + 1) ((f c)^[i] (x r)) :=
      by have := D.ld_add 1 h1; push_cast at this; exact this
  have hKf : (f c)^[i'] '' K l ⊆ fill c := by rintro _ ⟨u, hu, rfl⟩; exact D.mem_iter (L.I.sub hu) _
  have ly : Ld (Rb c) (2 ^ i * t l + 1) ((f c)^[i] (y l)) :=
    by have := D.ld_add 1 (D.ld_iter L.I.crit.land i); push_cast at this; exact this
  unfold e1 e2; rw [k0]; rw [k0] at h2
  set E1 := 2 ^ i * hh (t l) (n l * (r + 1)) (t' (l + 1)) with hE1
  set E2 := 2 ^ i * hh (t' l) (n l * (r + 1)) (t (l + 1)) - (κ : ℝ) with hE2
  have o1 : E2 < 2 ^ i * t l + 1 := by linarith
  have o2 : 2 ^ i * t l + 1 < E1 + 1 := by linarith
  have o3 : E1 < E2 := by linarith
  -- the root is on the outer side
  have hin : (f c)^[i] (y l) ∈ Sec (Rb c) ((f c)^[i] (x r)) E2 (E1 + 1) := by
    refine comp_sub (D.avoid h0 (by linarith) (θ := (E2 + (E1 + 1)) / 2) ⟨by linarith,
        by linarith⟩ one_pos) (D.ry_conn ly) (fun w hw h => ?_) (.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)
        (D.mem_sec h0 (by linarith) (by linarith) ⟨o1, o2⟩ one_pos) (.inl rfl)
    rcases h with h | h
    · exact disjoint_left.1 (D.ry_disj (hKf hz') h0 ly h2 hqy) hw h
    · exact disjoint_left.1 (D.ry_disj (hKf hz') h0 ly h1' hqy) hw h
  have dis : ∀ θ, Disjoint ((f c)^[i'] '' K l) (ry (Rb c) ((f c)^[i] (x r)) θ) :=
      fun θ => disjoint_left.2 fun w hw h => hq' (D.mem_K_ry (hKf hw) h ▸ hw)
  exact sub_sec (L.I.conn.image _ (Pseudo.f_iter_diff c _).continuous.continuousOn)
      hz' hin (dis _) (dis _)
end levels

/-- **A curve over a ray is one ray.** -/
theorem one_ray {c : ℂ} (hc : c ∈ M) {m : ℕ} {θ ε : ℝ} (hε : 0 < ε) {w : ℝ → ℂ}
    (hw : ContinuousOn w (Ioo 0 ε)) (h : ∀ u ∈ Ioo 0 ε, (f c)^[m] (w u) = Rb c θ u) :
    ∃ θ', (∃ k : ℤ, 2 ^ m * θ' = θ + k) ∧ ∀ u ∈ Ioo 0 ε, w u = Rb c θ' (u / 2 ^ m) :=
  by
  have D := dynM hc
  have hp : (0 : ℝ) < 2 ^ m := by
    positivity
      -- each point is on a ray
  have pt :
    ∀ u ∈ Ioo 0 ε, ∃ θ', (∃ k : ℤ, 2 ^ m * θ' = θ + k) ∧ w u = Rb c θ' (u / 2 ^ m) :=
    fun u hu =>
    by
    have h0 : w u ∉ fill c := fun h1 => D.esc _ _ hu.1 (h u hu ▸ D.mem_iter h1 m)
    obtain ⟨θ', e⟩ := MLC.LitRen.ray_surj MilS.itf.boe MilS.itf.eq hc h0
    have g0 : 0 < MLC.FinOrb.Gr c (w u) :=
      by
      rcases lt_trichotomy (MLC.FinOrb.Gr c (w u)) 0 with h1 | h1 | h1
      · exact absurd h1 (not_lt.2 (MLC.FinOrb.Gr_nonneg _ _))
      · exact absurd (by rw [Tn.fill_eq]; exact h1) h0
      · exact h1
    have h2 := h u hu
    rw [e, D.step_iter _ _ _ g0] at h2
    obtain ⟨e1, k, e2⟩ := (D.inj _ _ _ _ (by positivity) hu.1).1 h2
    refine ⟨θ', ⟨-k, by push_cast; linarith⟩, ?_⟩
    have e3 : u / 2 ^ m = MLC.FinOrb.Gr c (w u) := by
      rw [div_eq_iff hp.ne', mul_comm]
      exact e1.symm
    rw [e3]; exact e
  let N : ℝ → Set ℂ := fun θ' =>
    (fun q : ℝ × ℝ => Rb c q.1 q.2) ''
      (Ioo (θ' - 1 / 2 / 2 ^ m) (θ' + 1 / 2 / 2 ^ m) ×ˢ Ioi 0)
  have No : ∀ θ', IsOpen (N θ') := fun θ' =>
    D.opn _ (prod_mono (subset_univ _) Subset.rfl) (isOpen_Ioo.prod isOpen_Ioi)
  have d0 : (0 : ℝ) < 1 / 2 / 2 ^ m := by positivity
  have Nm : ∀ θ', ∀ v > 0, Rb c θ' v ∈ N θ' := fun θ' v hv =>
    ⟨(θ', v), ⟨⟨by simp only; linarith, by simp only; linarith⟩, hv⟩, rfl⟩
  have key :
    ∀ θ',
      (∃ k : ℤ, 2 ^ m * θ' = θ + k) →
        ∀ u ∈ Ioo 0 ε, w u ∈ N θ' → w u = Rb c θ' (u / 2 ^ m) :=
    by
    rintro θ' ⟨k, hk⟩ u hu ⟨⟨θ₁, v⟩, ⟨hθ, hv⟩, e⟩
    have hv : 0 < v := hv
    have hθ : θ' - 1 / 2 / 2 ^ m < θ₁ ∧ θ₁ < θ' + 1 / 2 / 2 ^ m := hθ
    obtain ⟨θ₂, ⟨k₂, hk₂⟩, e₂⟩ := pt u hu
    simp only at e
    rw [e₂] at e ⊢
    obtain ⟨-, j, hj⟩ := (D.inj _ _ _ _ hv (div_pos hu.1 hp)).1 e
    have a1 : 2 ^ m * (1 / 2 / 2 ^ m : ℝ) = 1 / 2 := by field_simp
    have a2 : 2 ^ m * (θ' - 1 / 2 / 2 ^ m) < 2 ^ m * θ₁ := by gcongr; exact hθ.1
    have a3 : 2 ^ m * θ₁ < 2 ^ m * (θ' + 1 / 2 / 2 ^ m) := by gcongr; exact hθ.2
    rw [mul_sub, a1, hk] at a2; rw [mul_add, a1, hk] at a3
    have a4 : 2 ^ m * θ₁ = θ + k₂ - 2 ^ m * j := by rw [← hk₂, hj]; ring
    have a5 : ((k₂ - 2 ^ m * j - k : ℤ) : ℝ) < 1 := by push_cast; linarith
    have a6 : (-1 : ℝ) < ((k₂ - 2 ^ m * j - k : ℤ) : ℝ) := by push_cast; linarith
    have a5 : k₂ - 2 ^ m * j - k < (1 : ℤ) := by exact_mod_cast a5
    have a6 : (-1 : ℤ) < k₂ - 2 ^ m * j - k := by exact_mod_cast a6
    have a7 : k₂ - 2 ^ m * j = k := by omega
    have a8 : θ₁ = θ' :=
      by
      have : 2 ^ m * θ₁ = 2 ^ m * θ' := by rw [a4, hk, ← a7]; push_cast; ring
      exact mul_left_cancel₀ hp.ne' this
    rw [hj, a8]; exact D.add _ _ (div_pos hu.1 hp)
  have mid : ε / 2 ∈ Ioo 0 ε := ⟨by linarith, by linarith⟩
  obtain ⟨θ', hk, e⟩ := pt _ mid
  refine ⟨θ', hk, fun u hu => key θ' hk u hu ?_⟩
  have sub :=
    isPreconnected_Ioo.subset_of_closure_inter_subset
      (hw.isOpen_inter_preimage isOpen_Ioo (No θ'))
      ⟨_, mid, mid, by rw [mem_preimage, e]; exact Nm _ _ (div_pos mid.1 hp)⟩ fun v hv => ?_
  · exact (sub hu).2
  · obtain ⟨hv1, hv2⟩ := hv
    refine ⟨hv2, ?_⟩
    obtain ⟨θ₁, hk₁, e₁⟩ := pt v hv2
    obtain ⟨z, ⟨hz1, hz2⟩, hz3, hz4⟩ :=
      mem_closure_iff.1 hv1 _ (hw.isOpen_inter_preimage isOpen_Ioo (No θ₁))
        ⟨hv2, by rw [mem_preimage, e₁]; exact Nm _ _ (div_pos hv2.1 hp)⟩
    have e3 := key θ₁ hk₁ z hz1 hz2
    rw [key θ' hk z hz3 hz4] at e3
    obtain ⟨-, j, hj⟩ := (D.inj _ _ _ _ (div_pos hz1.1 hp) (div_pos hz1.1 hp)).1 e3
    rw [mem_preimage, e₁, hj, D.add _ _ (div_pos hv2.1 hp)]; exact Nm _ _ (div_pos hv2.1 hp)

section stage2
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  {x : ℕ → ℂ} {J l p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {a : Arc P h}
  {W δ : ℝ} {Φ : ℂ → ℂ} {X : Set ℝ} {i : ℕ}

/-- the number of a petal of the tower -/
lemma Stg.num (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    (e : ZMod p) : n (J - 1) * e.val < n l :=
  by
  have h1 := H.stage.per
  have h2 := ZMod.val_lt e
  have h3 : 0 < n (J - 1) :=
    Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at h1; have := H.i_lt; omega
  rw [← h1, Nat.mul_comm p]; exact Nat.mul_lt_mul_of_pos_left h2 h3

lemma Stg.cx (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i) :
    Cx c (y l) (y' l) (y (l + 1)) (y' (l + 1)) (n l) (n (l + 1)) (t l) (t' l) (t (l + 1))
      (t' (l + 1)) (K l) (K (l + 1)) x :=
  cx_of (nst_cut H.nst (by omega) (by omega)) H.stage.one_le H.chn

/-- **the projection of an island is in its petal** -/
theorem Stg.isl_pet (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    (s : ℕ) {e : ZMod p} {i' : ℕ} (hi' : i' < n l)
    (he : (i' + 1) % n l = n (J - 1) * e.val) :
    pr (s * p) '' Isl U C fs (s * p) e ⊆ (f c)^[i'] '' K l :=
  by
  have Z := H.stage
  have Hx := H.cx
  have hC := H.lvs.ch (l + 1) (by omega)
  obtain ⟨_, _, _, V₁⟩ := Z.proj.cover (s * p)
  have sU := Fl.isl_sub Z.tower Z.little (s * p) e
  have lit :
    ∀ w ∈ Isl U C fs (s * p) e, (f c)^[s * n l] (pr (s * p) w) ∈ PBw.Lit c (n (l + 1)) :=
    fun w hw => by
    have h1 := Fl.isl_maps Z.tower (s * p) e hw
    rw [Z.fl] at h1
    rw [H.turn s (sU hw)]
    exact Pt.bsh_lit hC _ h1.2
  refine
    in_petal Hx.L
      ((Fl.isl_conn Z.tower Z.little (s * p) e).isPreconnected.image _
        (V₁.holo.continuousOn.mono sU))
      ?_ ?_ hi' ?_
  · rintro _ ⟨w, hw, rfl⟩; exact (lit_off Hx.L Hx.L₂ Hx.h (lit w hw)).1
  · rintro _ ⟨w, hw, rfl⟩; exact (lit_off Hx.L Hx.L₂ Hx.h (lit w hw)).2
  · obtain ⟨w, hw⟩ := ((Z.tower.holes (s * p)).conn e).nonempty
    have h1 := Z.little.sub _ _ hw
    rw [Z.li, mem_inter_iff, mem_preimage, kn_img Hx.L (H.num e) hi' he] at h1
    exact ⟨_, mem_image_of_mem _ (Fl.sub_isl Z.tower Z.little _ _ hw), h1.2⟩

/-- the island of the start -/
theorem Stg.isl_il (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    (s : ℕ) : pr (s * p) '' Isl U C fs (s * p) a.e ⊆ Il c (n l) (n (l + 1)) (K l) i s :=
  by
  have he := H.i_eq
  rw [Nat.mod_eq_of_lt (H.num a.e)] at he
  refine subset_inter (H.isl_pet s H.i_lt he) ?_
  rintro _ ⟨w, hw, rfl⟩
  have Z := H.stage
  have sU := Fl.isl_sub Z.tower Z.little (s * p) a.e hw
  have h1 := Fl.isl_maps Z.tower (s * p) a.e hw
  rw [mem_preimage, H.turn s sU]
  refine (H.fl ?_).1 ?_
  · exact (Z.little.sub' 0 _ (Z.little.sub 0 _ h1))
  · simpa using h1

/--
**(T), first part**: the lift at the time `s p` of a curve over a ray of the flower is one ray,
and it lands in the island.
-/
theorem Stg.ray (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    {s : ℕ} {Pt : ℂ → ℂ} (HP : Lifted U C L fs (s * p) a Pt) {θ ε ξ : ℝ} {q : ℂ} {β : ℝ → ℂ}
    (hε : 0 < ε) (hβ : ContinuousOn β (Ioo 0 ε))
    (hm : ∀ u ∈ Ioo 0 ε, β u ∈ S (h a.e) ∧ pr 0 (P a.e (β u)) = Rb c θ u)
    (hl : Tendsto β (𝓝[>] 0) (𝓝 (ξ : ℂ))) (lq : Ld (Rb c) θ q) :
    ∃ θ',
      (∃ k : ℤ, 2 ^ (s * n l) * θ' = θ + k) ∧
        (∀ u ∈ Ioo 0 ε, pr (s * p) (Pt (β u)) = Rb c θ' (u / 2 ^ (s * n l))) ∧
          ∃ z ∈ Il c (n l) (n (l + 1)) (K l) i s, Ld (Rb c) θ' z :=
  by
  have Z := H.stage
  have hc := H.lvs.mem
  have D := dynM hc
  have hC := H.lvs.ch (l + 1) (by omega)
  obtain ⟨_, _, _, V₁⟩ := Z.proj.cover (s * p)
  obtain ⟨θ', ⟨k, hk⟩, e⟩ :=
    one_ray hc hε (m := s * n l) (θ := θ) (w := fun u => pr (s * p) (Pt (β u)))
      (V₁.holo.continuousOn.comp (HP.hol.continuousOn.comp hβ fun u hu => (hm u hu).1)
        fun u hu => (HP.maps (hm u hu).1).1)
      fun u hu => by
      rw [H.turn s (HP.maps (hm u hu).1).1, HP.comp _ (hm u hu).1, (hm u hu).2]
  refine ⟨θ', ⟨k, hk⟩, e, ?_⟩
  obtain ⟨v, -, hv⟩ :=
    Nc.ld_back D (x := θ') (s * n l) (z := q) (by rw [hk]; exact D.ld_add k lq)
  refine ⟨v, ?_, hv⟩
  by_contra hcon
  have hIc : IsCompact (Il c (n l) (n (l + 1)) (K l) i s) :=
    (H.cx.isl_conn (Nat.mul_div_cancel' (H.nst.dvd l (by omega))).symm H.i_lt s).1
  obtain ⟨O, O', o1, o2, o3, o4, o5⟩ :=
    SeparatedNhds.of_isCompact_isCompact hIc isCompact_singleton
      (disjoint_singleton_right.2 hcon)
  obtain ⟨ε₁, e1, e2⟩ :=
    HP.low (U (s * p) ∩ pr (s * p) ⁻¹' O)
      (V₁.holo.continuousOn.isOpen_inter_preimage (Z.tower.opn _) o1) fun w hw =>
      ⟨Fl.isl_sub Z.tower Z.little _ _ hw, o3 (H.isl_il s (mem_image_of_mem _ hw))⟩
  have h1 := (continuous_im.tendsto _).comp hl
  rw [ofReal_im] at h1
  have hp : (0 : ℝ) < 2 ^ (s * n l) := by positivity
  have h2 : Tendsto (fun u : ℝ => u / 2 ^ (s * n l)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨((continuous_id.div_const _).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with u hu using div_pos hu hp⟩
  obtain ⟨u, u1, u2, u3⟩ :=
    ((show ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 ε from Ioo_mem_nhdsGT hε).and
        ((h1.eventually (gt_mem_nhds e1)).and
          ((hv.comp h2).eventually (o2.mem_nhds (o4 rfl))))).exists
  refine disjoint_left.1 o5 (e2 _ (hm u u1).1 u2).2 ?_
  rw [e u u1]; exact u3
end stage2
end MLC.Wv
