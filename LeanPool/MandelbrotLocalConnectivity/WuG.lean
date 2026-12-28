/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WuF
public import LeanPool.MandelbrotLocalConnectivity.FlI

/-!
# `GapEx`, part 3: one mark for all times

`notes-review/GapEx.md`, section 4. `Stg.times`: the curve that is chosen at time 0 serves for all
times; **`gapEx`**: package E2 of `notes-review/WaveBd-blueprint.md`.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wv
open MLC.CanonProof MLC.Funnel MLC.CoverFacts MLC.Surf MLC.Fl MLC.StarRot MLC.Prim MLC.Tw
  MLC.Btt MLC.Rg

section stage5
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  {x : ℕ → ℂ} {J l p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {a : Arc P h}
  {W δ : ℝ} {Φ : ℂ → ℂ} {X : Set ℝ} {i : ℕ}

/-- a curve that ends at the other end of the class ends on the outer side, at all times -/
lemma Stg.fin (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i) {s : ℕ}
    {Pt : ℂ → ℂ} (HP : Lifted U C L fs (s * p) a Pt) {γ : ℝ → ℂ}
    (gm : ∀ v ∈ Ico (0 : ℝ) 1, γ v ∈ S (h a.e))
    (ge : Tendsto (fun v => (a.T (γ v)).im) (𝓝[<] 1) (𝓝 0)) (j : ℕ) :
    ∃ v ∈ Ioo (0 : ℝ) 1, pr (s * p) (Pt (γ v)) ∈ Ws c l n t t' x i j :=
  by
  have Z := H.stage
  obtain ⟨_, _, _, V₁⟩ := Z.proj.cover (s * p)
  obtain ⟨i', i1, i2, i3⟩ := H.nb
  obtain ⟨ε, e1, e2⟩ :=
    HP.far (U (s * p) ∩ pr (s * p) ⁻¹' Ws c l n t t' x i j)
      (V₁.holo.continuousOn.isOpen_inter_preimage (Z.tower.opn _) (H.op_ws j)) fun w hw =>
      ⟨Fl.isl_sub Z.tower Z.little _ _ hw, i3 j (H.isl_pet s i1 i2 (mem_image_of_mem _ hw))⟩
  obtain ⟨v, hv, hv'⟩ :=
    ((show ∀ᶠ v in 𝓝[<] (1 : ℝ), v ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsLT one_pos).and
        (ge.eventually (gt_mem_nhds e1))).exists
  exact ⟨v, hv, (e2 _ (gm v ⟨hv.1.le, hv.2⟩) hv').2⟩

/-- the outer side and the two rays do not meet the sector -/
lemma Stg.no_gs (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    (j : ℕ) {z : ℂ}
    (hz :
      z ∈ Ws c l n t t' x i j ∨
        ∃ d : Bool, ∃ u > 0, z = Rb c (if d then e2 l n t t' i j else e1 l n t t' i j) u) :
    z ∉ Gs c l n t t' x i j := fun h =>
  by
  rcases hz with h1 | ⟨d, u, hu, rfl⟩
  · exact disjoint_left.1 (H.gw j) h (subset_closure h1)
  · refine connectedComponentIn_subset _ _ h ?_
    cases d
    exacts [.inl (.inr ⟨u, hu, rfl⟩), .inr (.inr ⟨u, hu, rfl⟩)]

/-- **All times** (`GapEx.md`, section 4): one lift of the ray `e1` and one curve that starts on
it serve for all times. -/
theorem Stg.times (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i) :
    ∃ (β : ℝ → ℂ) (a₀ ε : ℝ), 0 < ε ∧ ContinuousOn β (Ioo 0 ε) ∧ (∀ u ∈ Ioo 0 ε, β u ∈ S (h a.e))
        ∧ Tendsto β (𝓝[>] 0) (𝓝 (a₀ : ℂ)) ∧
      ∃ γ : ℝ → ℂ, ContinuousOn γ (Ico 0 1) ∧ (∀ v ∈ Ico (0 : ℝ) 1, γ v ∈ S (h a.e))
          ∧ (∃ u ∈ Ioo 0 ε, γ 0 = β u) ∧ Tendsto (fun v => (a.T (γ v)).im) (𝓝[<] 1) (𝓝 0) ∧
        ∀ (s : ℕ) (Pt : ℂ → ℂ), Lifted U C L fs (s * p) a Pt → (∀ u ∈ Ioo 0 ε, pr (s * p)
            (Pt (β u)) = Rb c (e1 l n t t' i (s + 1)) (u / 2 ^ (s * n l))) ∧
          ∀ v ∈ Ico (0 : ℝ) 1, pr (s * p) (Pt (γ v)) ∉ Gs c l n t t' x i (s + 1) := by
  have Z := H.stage
  have A := Sd.ac_of (Z.tower.holes 0) H.cov a.e
  obtain ⟨β, ξ, ε, ε0, hβ, ⟨d, m, γ, γ1, γ2, ⟨u, hu, γ3⟩, γ4, γ5⟩, hκ⟩ := H.zero
  -- the translates of the two lifts
  have tr : ∀ (d : Bool) (m : ℤ), ContinuousOn (fun u => β d u + m) (Ioo 0 ε) ∧ (∀ u ∈ Ioo 0 ε,
      β d u + m ∈ S (h a.e) ∧ pr 0 (P a.e (β d u + m)) = Rb c (if d then e2 l n t t' i 1 else e1 l
      n t t' i 1) u) ∧
      Tendsto (fun u => β d u + m) (𝓝[>] 0) (𝓝 ((ξ d + m : ℝ) : ℂ)) := fun d m => by
    obtain ⟨b1, b2, b3⟩ := hβ d
    refine ⟨b1.add continuousOn_const, fun u hu => ⟨CanonProof.add_mem (b2 u hu).1 m,
        by rw [Pw.per_int A.period m _ (b2 u hu).1]; exact (b2 u hu).2⟩, ?_⟩
    have := b3.add_const (m : ℂ); push_cast; exact this
  have stp : ∀ (s : ℕ) (Pt : ℂ → ℂ), Lifted U C L fs (s * p) a Pt → (∀ u ∈ Ioo 0 ε, pr (s * p)
      (Pt (β d u + m)) = Rb c (if d then e2 l n t t' i (s + 1) else e1 l n t t' i (s + 1))
      (u / 2 ^ (s * n l))) ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, pr (s * p) (Pt (γ v)) ∈ Ws c l n t t' x i (s + 1) := fun s Pt HP =>
    H.step HP d (tr d m).1 (tr d m).2.1 (tr d m).2.2 γ1 γ2 hu γ3 γ4 (H.fin HP γ2 γ5 (s + 1))
  have pw : ∀ s, (0 : ℝ) < 2 ^ (s * n l) := fun s => by positivity
  cases d
  · refine ⟨_, _, ε, ε0, (tr false m).1, fun u hu => ((tr false m).2.1 u hu).1, (tr false m).2.2,
      γ, γ1, γ2, ⟨u, hu, γ3⟩, γ5, fun s Pt HP => ⟨by simpa using (stp s Pt HP).1,
      fun v hv => H.no_gs _ ?_⟩⟩
    rcases hv.1.eq_or_lt with h1 | h1
    · right; refine ⟨false, u / 2 ^ (s * n l), div_pos hu.1 (pw s), ?_⟩
      rw [← h1, γ3]; exact (stp s Pt HP).1 u hu
    · exact .inl ((stp s Pt HP).2 v ⟨h1, hv.2⟩)
  · -- from the second ray to the first one, along `β true` and the short curve
    obtain ⟨σ, hσ, m', κ, κ1, κ2, κ3, κ4, κ5⟩ := hκ m
    have pos : ∀ v ∈ Icc (0 : ℝ) 1, (1 - v) * σ + v * u ∈ Ioo 0 ε := fun v hv => by
      constructor
      · rcases hv.1.eq_or_lt with h1 | h1
        · rw [← h1]; simpa using hσ.1
        · nlinarith [mul_pos h1 hu.1, mul_nonneg (sub_nonneg.2 hv.2) hσ.1.le]
      · rcases hv.1.eq_or_lt with h1 | h1
        · rw [← h1]; simpa using hσ.2
        · nlinarith [mul_pos h1 (sub_pos.2 hu.2), mul_nonneg (sub_nonneg.2 hv.2) (sub_nonneg.2
            hσ.2.le)]
    obtain ⟨μ, μ1, μ2, μ3, μ4, -⟩ := glue (f₁ := κ) (f₂ := fun v => β true ((1 - v) * σ + v * u)
        + m) κ1 ((tr true m).1.comp (by fun_prop) pos) (by rw [κ4]; simp)
    obtain ⟨γ', g1, g2, g3⟩ := glue_ico (f₁ := μ) (f₂ := γ) μ1 γ1 (by rw [μ3, γ3]; simp)
    have μS : ∀ v ∈ Icc (0 : ℝ) 1, μ v ∈ S (h a.e) := fun v hv => by
      rcases μ4 v hv with ⟨w, hw, e⟩ | ⟨w, hw, e⟩ <;> rw [e]
      exacts [κ2 w hw, ((tr true m).2.1 _ (pos w hw)).1]
    refine ⟨_, _, ε, ε0, (tr false m').1, fun u hu => ((tr false m').2.1 u hu).1,
        (tr false m').2.2, γ', g1, fun v hv => ?_, ⟨σ, hσ, by rw [g2 0 (by norm_num), mul_zero,
        μ2, κ3]⟩, ?_, fun s Pt HP => ?_⟩
    · rcases le_total v (1 / 2) with h1 | h1
      · rw [g2 v h1]; exact μS _ ⟨by linarith [hv.1], by linarith⟩
      · rw [g3 v h1]; exact γ2 _ ⟨by linarith, by linarith [hv.2]⟩
    · refine (γ5.comp (to_one (k := 2) (d := -1) two_pos (by norm_num))).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with v hv
      simp only [Function.comp]
      rw [g3 v hv.1.le]; congr 3
    · obtain ⟨s1, s2⟩ := stp s Pt HP
      obtain ⟨_, _, _, V₁⟩ := Z.proj.cover (s * p)
      have D := dynM H.lvs.mem
      obtain ⟨h0, h1, h2, h3, h4⟩ := H.ang 1
      obtain ⟨h0', h1', h2', h3', h4'⟩ := H.ang (s + 1)
      have key : ∀ w ∈ S (h a.e), (f c)^[s * n l] (pr (s * p) (Pt w)) = pr 0 (P a.e w) :=
          fun w hw => by rw [H.turn s (HP.maps hw).1, HP.comp w hw]
      -- the short curve starts on the outer side of the second ray
      have near : ∃ v ∈ Ioo (0 : ℝ) 1, pr (s * p) (Pt (κ v)) ∈ Ws c l n t t' x i (s + 1) := by
        have zc : ContinuousOn (fun v => pr (s * p) (Pt (κ v))) (Icc 0 1) :=
            V₁.holo.continuousOn.comp (HP.hol.continuousOn.comp κ1 κ2) fun v hv => (HP.maps (κ2 v
            hv)).1
        have z1 : Tendsto (fun v => pr (s * p) (Pt (κ v))) (𝓝[<] 1) (𝓝 (Rb c (e2 l n t t' i (s +
            1)) (σ / 2 ^ (s * n l)))) := by
          have h5 := zc 1 ⟨zero_le_one, le_rfl⟩
          have h6 : pr (s * p) (Pt (κ 1)) = Rb c (e2 l n t t' i (s + 1)) (σ / 2 ^ (s * n l)) :=
              by rw [κ4]; simpa using s1 σ hσ
          rw [← h6]
          exact (h5.mono Ioo_subset_Icc_self).tendsto.mono_left (by rw [nhdsWithin_Ioo_eq_nhdsLT
              one_pos])
        obtain ⟨k, hk⟩ := H.tw true s
        have h7 := z1.eventually (D.side Tn.hyps.jan h0 h0' h3 h4 h1 h2 h3' h4' (m := s * n l)
            (k := k) (by simpa using hk) (div_pos hσ.1 (pw s)))
        obtain ⟨v, hv, hv'⟩ := ((show ∀ᶠ v in 𝓝[<] (1 : ℝ), v ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsLT
            one_pos).and h7).exists
        exact ⟨v, hv, hv' (by rw [key _ (κ2 v ⟨hv.1.le, hv.2.le⟩)]; exact κ5 v hv)⟩
      obtain ⟨t1, t2⟩ := H.step HP false (tr false m').1 (tr false m').2.1 (tr false m').2.2
          (κ1.mono Ico_subset_Icc_self) (fun v hv => κ2 v ⟨hv.1, hv.2.le⟩) hσ κ3 κ5 near
      refine ⟨by simpa using t1, fun v hv => H.no_gs _ ?_⟩
      have on2 : ∀ u ∈ Ioo 0 ε, ∃ d : Bool, ∃ v > 0, pr (s * p) (Pt (β true u + m)) =
          Rb c (if d then e2 l n t t' i (s + 1) else e1 l n t t' i (s + 1)) v := fun u hu =>
          ⟨true, _, div_pos hu.1 (pw s), s1 u hu⟩
      have onκ : ∀ v ∈ Icc (0 : ℝ) 1, pr (s * p) (Pt (κ v)) ∈ Ws c l n t t' x i (s + 1)
          ∨ ∃ d : Bool, ∃ u > 0, pr (s * p) (Pt (κ v)) = Rb c (if d then e2 l n t t' i (s + 1)
          else e1 l n t t' i (s + 1)) u := fun v hv => by
        rcases hv.1.eq_or_lt with h5 | h5
        · right; rw [← h5, κ3]; exact ⟨false, _, div_pos hσ.1 (pw s), t1 σ hσ⟩
        rcases hv.2.eq_or_lt with h6 | h6
        · right; rw [h6, κ4]; exact on2 σ hσ
        · exact .inl (t2 v ⟨h5, h6⟩)
      rcases le_total v (1 / 2) with h5 | h5
      · rw [g2 v h5]
        rcases μ4 (2 * v) ⟨by linarith [hv.1], by linarith⟩ with ⟨w, hw, e⟩ | ⟨w, hw, e⟩ <;> rw [e]
        exacts [onκ w hw, .inr (on2 _ (pos w hw))]
      · rw [g3 v h5]
        rcases h5.eq_or_lt with h6 | h6
        · right; rw [← h6, show (2 * (1 / 2 : ℝ) - 1) = 0 by norm_num, γ3]; exact on2 u hu
        · exact .inl (s2 _ ⟨by linarith, by linarith [hv.2]⟩)

/-- **E2: one mark serves for all times.** -/
theorem gapEx : GapEx b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i := by
  intro H
  have Z := H.stage
  have A := fun i => Sd.ac_of (Z.tower.holes 0) H.cov i
  obtain ⟨β, a₀, ε, ε0, b1, b2, b3, γ, g1, g2, ⟨u, hu, g3⟩, g4, g5⟩ := H.times
  -- the curve of the class
  have cv : ∃ g, Thr a g 0 1 ∧ Tendsto g (𝓝[>] 0) (𝓝 (a₀ : ℂ)) ∧ ∀ v ∈ Ioo (0 : ℝ) 1,
      (∃ w ∈ Ioo 0 ε, g v = β w) ∨ ∃ w ∈ Ico (0 : ℝ) 1, g v = γ w := by
    have inβ : ∀ v ∈ Ioc (0 : ℝ) (1 / 2), 2 * v * u ∈ Ioo 0 ε := fun v hv => ⟨by
        have := hv.1; have := hu.1; positivity, by nlinarith [hv.2, hv.1, hu.1, hu.2]⟩
    have e : ∀ v, (1 / 2 : ℝ) ≤ v → (if v ≤ 1 / 2 then β (2 * v * u) else γ (2 * v - 1)) =
        γ (2 * v - 1) := fun v hv => by
      rcases hv.eq_or_lt with h1 | h1
      · rw [← h1]; simp only [le_refl, ite_true]; norm_num; exact g3.symm
      · rw [ite_eq_right (not_le.2 h1)]
    have o0 : Tendsto (fun v : ℝ => if v ≤ 1 / 2 then β (2 * v * u) else γ (2 * v - 1)) (𝓝[>] 0)
        (𝓝 (a₀ : ℂ)) := by
      have h1 : Tendsto (fun v : ℝ => 2 * v * u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
          ⟨((by fun_prop : Continuous fun v : ℝ => 2 * v * u).tendsto' _ _ (by simp)).mono_left
          nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with v hv; have hv : 0 < v := hv; have :=
            hu.1; exact mem_Ioi.2 (by positivity)⟩
      refine (b3.comp h1).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with v hv
      simp only [Function.comp]; rw [ite_eq_left hv.2.le]
    refine ⟨fun v => if v ≤ 1 / 2 then β (2 * v * u) else γ (2 * v - 1), ⟨?_, fun v hv => ?_,
        by simpa [Function.comp_def] using (continuous_im.tendsto _).comp o0, ?_⟩, o0,
        fun v hv => ?_⟩
    · refine ContinuousOn.if (fun v hv => ?_) (b1.comp (by fun_prop) fun v hv => ?_)
        (g1.comp (by fun_prop) fun v hv => ?_)
      · have : v = 1 / 2 := frontier_le_subset_eq continuous_id continuous_const hv.2
        have h2 := e v this.ge; rwa [ite_eq_left this.le] at h2
      · exact inβ v ⟨hv.1.1, closure_minimal (fun _ h => h) isClosed_Iic hv.2⟩
      · have h : 1 / 2 ≤ v := closure_minimal (fun v h => (not_le.1 h).le) isClosed_Ici hv.2
        exact ⟨by linarith, by linarith [hv.1.2]⟩
    · rcases le_total v (1 / 2) with h1 | h1
      · simp only [ite_eq_left h1]; exact b2 _ (inβ v ⟨hv.1, h1⟩)
      · simp only; rw [e v h1]; exact g2 _ ⟨by linarith, by linarith [hv.2]⟩
    · refine (g4.comp (to_one (k := 2) (d := -1) two_pos (by norm_num))).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with v hv
      simp only [Function.comp]
      rw [e v hv.1.le]; congr 3
    · rcases le_total v (1 / 2) with h1 | h1
      · exact .inl ⟨_, inβ v ⟨hv.1, h1⟩, by simp only [ite_eq_left h1]⟩
      · exact .inr ⟨2 * v - 1, ⟨by linarith, by linarith [hv.2]⟩, e v h1⟩
  obtain ⟨g, k1, k2, k3⟩ := cv
  have all : ∀ (s : ℕ) (Pt : ℂ → ℂ), Lifted U C L fs (s * p) a Pt → Gap c n t t' x l i a (pr (s *
      p)) Pt (s + 1) a₀ := fun s Pt HP => by
    obtain ⟨m1, m2⟩ := g5 s Pt HP
    have q : (0 : ℝ) < 2 ^ (s * n l) := by positivity
    refine ⟨⟨ε / 2 ^ (s * n l), div_pos ε0 q, fun v => β (2 ^ (s * n l) * v), b1.comp (by
        fun_prop) fun v hv => ⟨mul_pos q hv.1, by have := (lt_div_iff₀ q).1 hv.2; linarith⟩,
        fun v hv => ?_, ?_⟩, g, k1, fun v hv => ?_, k2⟩
    · have h1 : 2 ^ (s * n l) * v ∈ Ioo 0 ε := ⟨mul_pos q hv.1,
      by have := (lt_div_iff₀ q).1 hv.2; linarith⟩
      exact ⟨b2 _ h1, by rw [m1 _ h1, mul_div_cancel_left₀ _ q.ne']⟩
    · refine b3.comp (tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun v : ℝ => 2 ^ (s * n
        l) * v).tendsto' _ _ (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with v hv using mul_pos q hv
    · rcases k3 v hv with ⟨w, hw, e⟩ | ⟨w, hw, e⟩ <;> rw [e]
      · exact H.no_gs _ (.inr ⟨false, _, div_pos hw.1 q, by simpa using m1 w hw⟩)
      · exact m2 w hw
  refine ⟨a₀, ?_, fun s _ Pt HP => all s Pt HP⟩
  have L0 : Lifted U C L fs (0 * p) a (P a.e) := by
    rw [zero_mul]
    exact lifted_mk Z.tower Z.little (by simp) A H.wave.ne (A a.e).diff (fun z hz => ((A a.e).maps
        hz).1) (fun z _ => rfl) H.wave.near.near
  have := all 0 _ L0
  simpa only [zero_mul, zero_add] using this
end stage5

end MLC.Wv
