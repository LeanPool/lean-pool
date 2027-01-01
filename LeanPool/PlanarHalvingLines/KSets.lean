/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.KSetsGeom
public import LeanPool.PlanarHalvingLines.Core

/-! # The planar k-set upper bound -/

@[expose] public section

namespace Halving

open Finset

namespace KSets

theorem card_marked_sdiff {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Sweep ι) {k r : ℕ}
    (hk : k ≤ Fintype.card ι) (hr : k ≤ r ∨ Fintype.card ι - k ≤ r) {s s' : ℝ}
    (hs : C.Generic s) (hs' : C.Generic s') :
    (C.marked k s \ C.marked k s').card ≤ r := by
  have h1 : (C.marked k s).card = k := by rw [C.card_marked hs]; exact min_eq_left hk
  have h2 : (C.marked k s').card = k := by rw [C.card_marked hs']; exact min_eq_left hk
  have e1 : (C.marked k s \ C.marked k s').card ≤ k := (card_le_card sdiff_subset).trans h1.le
  have e2 : (C.marked k s \ C.marked k s').card ≤ Fintype.card ι - k := by
    calc (C.marked k s \ C.marked k s').card ≤ (C.marked k s')ᶜ.card :=
          card_le_card fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
      _ = Fintype.card ι - k := by rw [card_compl, h2]
  omega

theorem generic_near {ι : Type*} [Fintype ι] (C : Sweep ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z ∈ tieSlopes C, ∀ z' ∈ tieSlopes C, z ≠ z' → 2 * δ ≤ |z - z'|) {z : ℝ}
    (hz : z ∈ tieSlopes C) {s : ℝ} (hs : |s - z| = δ) : C.Generic s := by
  apply generic_of_forall_ne
  intro i j _ hab
  have hne : sl C i j ≠ z := by
    intro e
    rw [← hab, e, sub_self, abs_zero] at hs
    linarith
  have := hsep _ (sl_mem_tieSlopes C i j) _ hz hne
  rw [hab, hs] at this
  linarith

theorem exists_threshold {ι : Type*} [Fintype ι] (C : Sweep ι) (k : ℕ) (s : ℝ) :
    ∃ θ : ℝ, ∀ i, θ < C.val i s ↔ i ∈ C.marked k s := by
  classical
  by_cases h : (C.marked k s)ᶜ.Nonempty
  · refine ⟨(C.marked k s)ᶜ.sup' h fun j => C.val j s, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · by_contra hc
      have : C.val i s ≤ (C.marked k s)ᶜ.sup' h fun j => C.val j s :=
        le_sup' (fun j => C.val j s) (mem_compl.mpr hc)
      linarith
    · rw [sup'_lt_iff]
      intro j hj
      exact C.lt_of_not_marked (mem_compl.mp hj) hi
  · refine ⟨-(1 + ∑ j, |C.val j s|), fun i => ⟨fun _ => ?_, fun _ => ?_⟩⟩
    · by_contra hc
      exact h ⟨i, mem_compl.mpr hc⟩
    · have h1 : |C.val i s| ≤ ∑ j, |C.val j s| :=
        single_le_sum (f := fun j => |C.val j s|) (fun j _ => abs_nonneg _) (mem_univ i)
      have h2 := neg_abs_le (C.val i s)
      linarith

private theorem exists_separated_tie_slopes {N : ℕ} (C : Sweep (Fin N)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ tieSlopes C, ∀ z' ∈ tieSlopes C, z ≠ z' → 2 * δ ≤ |z - z'| := by
  obtain ⟨ε₁, hε₁, hF⟩ := exists_sep (tieSlopes C)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε₁ / 2 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hsep : ∀ z ∈ tieSlopes C, ∀ z' ∈ tieSlopes C, z ≠ z' → 2 * δ ≤ |z - z'| := by
    intro z hz z' hz' hzz
    have h2δ : 2 * δ = ε₁ := by rw [hδdef]; ring
    rw [h2δ]
    exact hF z hz z' hz' hzz
  exact ⟨δ, hδ, hsep⟩

theorem card_transpositionSlopes_le (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ} (C : Sweep (Fin N)) {a r : ℕ}, a + 1 ≤ N →
      (a + 1 ≤ r ∨ N - (a + 1) ≤ r) → ((transpositionSlopes C a).card : ℝ) ≤ K * N *
          (r : ℝ) ^ ε := by
  have hq : 1 / dExp < 1 + ε := by rw [dExp_eq_one]; linarith
  obtain ⟨Cq, hCq, hsh⟩ := lemma2_2_shallow hq
  refine ⟨Cq * 2 ^ ε, by positivity, ?_⟩
  intro N C a r haN hr
  classical
  set H := transpositionSlopes C a
  set m := H.card with hm
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · rw [hm0, Nat.cast_zero]
    positivity
  obtain ⟨δ, hδ, hsep⟩ := exists_separated_tie_slopes C
  have hHF : ∀ σ ∈ H, σ ∈ tieSlopes C := by
    intro σ hσ
    obtain ⟨i, j, -, e⟩ := mem_transpositionSlopes.mp hσ
    rw [← e]
    exact sl_mem_tieSlopes C i j
  set Q : Finset ℝ := H.image (fun σ => σ - δ) ∪ H.image (fun σ => σ + δ)
  have hQmem : ∀ z ∈ Q, ∃ σ ∈ H, z = σ - δ ∨ z = σ + δ := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨σ, hσ, rfl⟩ := mem_image.mp h
      exact ⟨σ, hσ, Or.inl rfl⟩
    · obtain ⟨σ, hσ, rfl⟩ := mem_image.mp h
      exact ⟨σ, hσ, Or.inr rfl⟩
  have hlo : ∀ σ ∈ H, σ - δ ∈ Q := fun σ hσ => mem_union_left _ (mem_image_of_mem _ hσ)
  have hhi : ∀ σ ∈ H, σ + δ ∈ Q := fun σ hσ => mem_union_right _ (mem_image_of_mem _ hσ)
  have hQgen : ∀ z ∈ Q, C.Generic z := by
    intro z hz
    obtain ⟨σ, hσ, h | h⟩ := hQmem z hz
    · exact generic_near C hδ hsep (hHF σ hσ)
        (by rw [h, show σ - δ - σ = -δ by ring, abs_neg, abs_of_pos hδ])
    · exact generic_near C hδ hsep (hHF σ hσ)
        (by rw [h, show σ + δ - σ = δ by ring, abs_of_pos hδ])
  set n' := Q.card with hn'
  let e := Q.orderIsoOfFin hn'.symm
  let s : Fin n' → ℝ := fun t => (e t).val
  have hs : StrictMono s := fun t t' h => Subtype.coe_lt_coe.mpr (e.strictMono h)
  have hsQ : ∀ t, s t ∈ Q := fun t => (e t).property
  have hsgen : ∀ t, C.Generic (s t) := fun t => hQgen _ (hsQ t)
  let idx : ∀ z ∈ Q, Fin n' := fun z hz => e.symm ⟨z, hz⟩
  have hsidx : ∀ z (hz : z ∈ Q), s (idx z hz) = z := by
    intro z hz
    change (e (e.symm ⟨z, hz⟩)).val = z
    rw [e.apply_symm_apply]
  choose θ hθ using fun t => exists_threshold C (a + 1) (s t)
  let T : TSys (Fin N) n' := ⟨C.x, C.y, fun _ => 1, s, θ⟩
  have hMk : ∀ t i, T.Mk t i ↔ i ∈ C.marked (a + 1) (s t) := fun t i => hθ t i
  have hmarked : ∀ t, T.markedSet t = C.marked (a + 1) (s t) := by
    intro t
    ext i
    simp only [TSys.markedSet, mem_filter, mem_univ, true_and]
    exact hMk t i
  have hmass : ∀ U : Finset (Fin N), T.mass U = U.card := by
    intro U
    change ∑ i ∈ U, (1 : ℝ) = U.card
    simp
  have hv : T.Valid := ⟨C.hx, hs, fun _ => zero_le_one⟩
  have hrat : T.Rat := fun _ => ⟨1, by change (1 : ℝ) = ((1 : ℚ) : ℝ); simp⟩
  have hcardM : ∀ t, (C.marked (a + 1) (s t)).card = a + 1 := fun t => by
    rw [C.card_marked (hsgen t), Fintype.card_fin]
    exact min_eq_left haN
  have hrank : T.FixedRank := fun t t' => by
    rw [hmass, hmass, hmarked, hmarked, hcardM, hcardM]
  have hsd : ∀ t t', (C.marked (a + 1) (s t) \ C.marked (a + 1) (s t')).card ≤ r :=
    fun t t' => card_marked_sdiff C (by rw [Fintype.card_fin]; exact haN)
      (by rw [Fintype.card_fin]; exact hr) (hsgen t) (hsgen t')
  let σ : Fin m → ℝ := fun j => H.orderEmbOfFin hm.symm j
  have hσH : ∀ j, σ j ∈ H := fun j => H.orderEmbOfFin_mem hm.symm j
  have hσmono : StrictMono σ := fun j j' h => (H.orderEmbOfFin hm.symm).strictMono h
  let lo : Fin m → Fin n' := fun j => idx (σ j - δ) (hlo _ (hσH j))
  let hi : Fin m → Fin n' := fun j => idx (σ j + δ) (hhi _ (hσH j))
  have hslo : ∀ j, s (lo j) = σ j - δ := fun j => hsidx _ _
  have hshi : ∀ j, s (hi j) = σ j + δ := fun j => hsidx _ _
  have hle : ∀ j, lo j ≤ hi j := fun j => hs.le_iff_le.mp (by rw [hslo, hshi]; linarith)
  let I : SIntervals n' m :=
    { t₀ := lo
      t₁ := hi
      le := hle
      disj := fun j j' hjj => hs.le_iff_le.mp (by
        rw [hshi, hslo]
        have h1 := hσmono hjj
        have h2 := hsep _ (hHF _ (hσH j)) _ (hHF _ (hσH j')) (ne_of_lt h1)
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h1)] at h2
        linarith) }
  have hstep : ∀ j t, lo j ≤ t → t ≤ hi j → t = lo j ∨ t = hi j := by
    intro j t h1 h2
    have e1 : σ j - δ ≤ s t := by rw [← hslo]; exact hs.monotone h1
    have e2 : s t ≤ σ j + δ := by rw [← hshi]; exact hs.monotone h2
    obtain ⟨σ', hσ', h | h⟩ := hQmem _ (hsQ t)
    · by_cases hσσ : σ' = σ j
      · left
        apply hs.injective
        rw [hslo, h, hσσ]
      · right
        apply hs.injective
        rw [hshi, h]
        have h3 := hsep _ (hHF _ hσ') _ (hHF _ (hσH j)) hσσ
        rw [abs_of_nonneg (by linarith)] at h3
        linarith
    · by_cases hσσ : σ' = σ j
      · right
        apply hs.injective
        rw [hshi, h, hσσ]
      · left
        apply hs.injective
        rw [hslo, h]
        have h3 := hsep _ (hHF _ hσ') _ (hHF _ (hσH j)) hσσ
        rw [abs_of_nonpos (by linarith)] at h3
        linarith
  have hact_le : ∀ j, T.act (lo j) (hi j) ≤ 2 * (r : ℝ) := by
    intro j
    have hsub : univ.filter (T.ActiveOn (lo j) (hi j)) ⊆
        (C.marked (a + 1) (s (lo j)) \ C.marked (a + 1) (s (hi j))) ∪
          (C.marked (a + 1) (s (hi j)) \ C.marked (a + 1) (s (lo j))) := by
      intro i hi'
      obtain ⟨t, t', h1, h2, h3, h4, hm1, hm2⟩ := (mem_filter.mp hi').2
      rw [hMk] at hm1 hm2
      rcases hstep j t h1 h2 with rfl | rfl <;> rcases hstep j t' h3 h4 with rfl | rfl
      · exact absurd hm1 hm2
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hm1, hm2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hm1, hm2⟩)
      · exact absurd hm1 hm2
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have h6 := hsd (lo j) (hi j)
    have h7 := hsd (hi j) (lo j)
    have key : (univ.filter (T.ActiveOn (lo j) (hi j))).card ≤ 2 * r := by omega
    unfold TSys.act
    rw [hmass]
    exact_mod_cast key
  have hact_ge : ∀ j, 1 ≤ T.act (lo j) (hi j) := by
    intro j
    obtain ⟨i, i', hv', hsl⟩ := mem_transpositionSlopes.mp (hσH j)
    have hfl := hv'.flip hδ
      (fun r hr => hsep _ (sl_mem_tieSlopes C i r) _ (sl_mem_tieSlopes C i i') hr)
    rw [hsl] at hfl
    have hA : T.ActiveOn (lo j) (hi j) i := by
      by_cases h1 : i ∈ C.marked (a + 1) (σ j - δ)
      · have h2 : i ∉ C.marked (a + 1) (σ j + δ) := fun h2 => hfl ⟨fun _ => h2, fun _ => h1⟩
        refine ⟨lo j, hi j, le_rfl, hle j, hle j, le_rfl, ?_, ?_⟩
        · rw [hMk, hslo]
          exact h1
        · rw [hMk, hshi]
          exact h2
      · have h2 : i ∈ C.marked (a + 1) (σ j + δ) := by
          by_contra h2
          exact hfl ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        refine ⟨hi j, lo j, hle j, le_rfl, le_rfl, hle j, ?_, ?_⟩
        · rw [hMk, hshi]
          exact h2
        · rw [hMk, hslo]
          exact h1
    have hpos : 0 < (univ.filter (T.ActiveOn (lo j) (hi j))).card :=
      card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hA⟩⟩
    unfold TSys.act
    rw [hmass]
    exact_mod_cast Nat.succ_le_of_lt hpos
  have hn'pos : 0 < n' := by
    rw [hn']
    exact card_pos.mpr ⟨_, hlo _ (hσH ⟨0, hmpos⟩)⟩
  let t₀ : Fin n' := ⟨0, hn'pos⟩
  let t₁ : Fin n' := ⟨n' - 1, by omega⟩
  have h01 : t₀ ≤ t₁ := by
    change 0 ≤ n' - 1
    omega
  have hin : TSys.Inside I t₀ t₁ := fun j =>
    ⟨by change 0 ≤ ((lo j : Fin n') : ℕ); omega,
      by change ((hi j : Fin n') : ℕ) ≤ n' - 1; have := (hi j).isLt; omega⟩
  have hbig := hsh T hv hrat hrank I h01 hin (2 * (r : ℝ)) hact_le
  have hlow : (m : ℝ) ≤ ∑ j, T.act (I.t₀ j) (I.t₁ j) ^ (1 + ε) := by
    calc (m : ℝ) = ∑ _j : Fin m, (1 : ℝ) := by simp
      _ ≤ ∑ j, T.act (I.t₀ j) (I.t₁ j) ^ (1 + ε) :=
        sum_le_sum fun j _ => Real.one_le_rpow (hact_ge j) (by linarith)
  have hactN : T.act t₀ t₁ ≤ N := by
    unfold TSys.act
    rw [hmass]
    exact_mod_cast (card_filter_le _ _).trans (card_univ.trans (Fintype.card_fin N)).le
  have hdist : T.dist t₀ t₁ ≤ r := by
    unfold TSys.dist
    rw [hmass, hmarked, hmarked]
    exact_mod_cast hsd t₀ t₁
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hmax : max (T.dist t₀ t₁) (2 * (r : ℝ)) ^ (1 + ε - 1) ≤ (2 * (r : ℝ)) ^ ε := by
    rw [show 1 + ε - 1 = ε by ring]
    exact Real.rpow_le_rpow (le_max_of_le_right (by positivity)) (max_le (by linarith) le_rfl)
      hε.le
  have h2r : (2 * (r : ℝ)) ^ ε = 2 ^ ε * (r : ℝ) ^ ε := Real.mul_rpow (by norm_num) hr0
  have hM0 : 0 ≤ max (T.dist t₀ t₁) (2 * (r : ℝ)) ^ (1 + ε - 1) :=
    Real.rpow_nonneg (le_max_of_le_right (by positivity)) _
  calc (m : ℝ) ≤ Cq * T.act t₀ t₁ * max (T.dist t₀ t₁) (2 * (r : ℝ)) ^ (1 + ε - 1) :=
        hlow.trans hbig
    _ ≤ Cq * N * (2 * (r : ℝ)) ^ ε :=
        mul_le_mul (mul_le_mul_of_nonneg_left hactN hCq.le) hmax hM0 (by positivity)
    _ = Cq * 2 ^ ε * N * (r : ℝ) ^ ε := by rw [h2r]; ring

end KSets

open KSets in
theorem kSets_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Pt, NoThreeCollinear S → ∀ k : ℕ, 1 ≤ k → 2 * k ≤ S.card →
      ((kSets S k).card : ℝ) ≤ C * S.card * (k : ℝ) ^ ε := by
  obtain ⟨K, hK, hb⟩ := card_transpositionSlopes_le ε hε
  refine ⟨2 * K + 2, by positivity, fun S hS k hk1 hkn => ?_⟩
  have hn : 0 < S.card := by omega
  obtain ⟨C, hle⟩ := kSets_card_le hS k
  have h1 := hb C (a := k - 1) (r := k) (by omega) (by omega)
  have h2 := hb C (a := S.card - k - 1) (r := k) (by omega) (by omega)
  have hnk : (1 : ℝ) ≤ S.card * (k : ℝ) ^ ε :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn)
      (Real.one_le_rpow (by exact_mod_cast hk1) hε.le)
  have hle' : ((kSets S k).card : ℝ) ≤
      (transpositionSlopes C (k - 1)).card + 1 + ((transpositionSlopes C (S.card - k - 1)).card +
          1) := by
    exact_mod_cast hle
  nlinarith

end Halving
