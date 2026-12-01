/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Correspondence
public import LeanPool.BurnsideX.Proof.Turns.CorrespondenceOrder
public import LeanPool.BurnsideX.Proof.Turns.Isolation
public import LeanPool.BurnsideX.Proof.Turns.MaximalOrder
public import LeanPool.BurnsideX.Proof.Turns.PeriodicGap

/-! # Isolation after a turn with zero, one, or two interacting neighbours -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- An already isolated neighbour costs no letters of the retained periodic
seed. A neighbour of at least forty-seven periods costs at most sixteen
seed-periods. These two independent boundary allowances suffice to construct
an isolating gap in the actual output. All output witnesses share one turn
diagram and one maximal prolongation; no existence hypothesis is added. -/
theorem exists_gap_after_type_two_with_boundary_allowances (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B a b c p s d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (hD : IsCanonicalTriangle n (r - 1) d₁ d₂ d₃) (hE : IsCanonicalTriangle n (r - 1) e₁ e₂ e₃)
    (L₁ u₁ R₁ L₂ u₂ R₂ L₃ u₃ R₃ v' : List (Fin m × Bool)) (K₁ K₃ q l t : ℕ)
    (h₁ : IsMaximalRankOccurrence n r A L₁ u₁ R₁)
    (h₂ : IsMaximalRankOccurrence n r A L₂ u₂ R₂)
    (h₃ : IsMaximalRankOccurrence n r A L₃ u₃ R₃)
    (hp₁ : u₁ <+: (List.replicate K₁ a.toWord).flatten)
    (hp₂ : u₂ <+: (List.replicate n b.toWord).flatten)
    (hp₃ : u₃ <+: (List.replicate K₃ c.toWord).flatten)
    (horder₁ : L₁.length < L₂.length) (horder₂ : L₂.length < L₃.length)
    (hL : L₂ = p.toWord ++ d₁.toWord) (hR : R₂ = e₂.toWord ++ s.toWord)
    (hVword : ((b ^ n)⁻¹ * FreeGroup.mk u₂).toWord = d₂.toWord ++ v' ++ e₁.toWord)
    (hwordB : B.toWord = p.toWord ++ d₃.toWord ++ v' ++ e₃.toWord ++ s.toWord)
    (hulo : 16 * b.toWord.length ≤ u₂.length) (hvlong : 16 * b.toWord.length ≤ v'.length)
    (hleft : (l = 0 ∧ ∃ M : List (Fin m × Bool), ∃ d : FreeGroup (Fin m),
        d ^ n ∈ relators n r ∧ L₂ = L₁ ++ u₁ ++ M ∧ R₁ = M ++ u₂ ++ R₂ ∧
          (List.replicate 15 d.toWord).flatten <:+: M) ∨
      (l = 16 * b.toWord.length ∧ 47 * a.toWord.length ≤ u₁.length))
    (hright : (t = 0 ∧ ∃ M : List (Fin m × Bool), ∃ d : FreeGroup (Fin m),
        d ^ n ∈ relators n r ∧ L₃ = L₂ ++ u₂ ++ M ∧ R₂ = M ++ u₃ ++ R₃ ∧
          (List.replicate 15 d.toWord).flatten <:+: M) ∨
      (t = 16 * b.toWord.length ∧ 47 * c.toWord.length ≤ u₃.length))
    (hq : 0 < q) (hseed : q * b.toWord.length + l + t ≤ v'.length) :
    ∃ u₁' R₁' L₃' u₃' M : List (Fin m × Bool), ∃ d : FreeGroup (Fin m),
      IsMaximalRankOccurrence n r B L₁ u₁' R₁' ∧ IsMaximalRankOccurrence n r B L₃' u₃' R₃ ∧
      L₃' = L₁ ++ u₁' ++ M ∧ R₁' = M ++ u₃' ++ R₃ ∧
      d ^ n ∈ relators n r ∧ d.toWord.length = b.toWord.length ∧
      (List.replicate q d.toWord).flatten <:+: M := by
  have hbpos : 0 < b.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr b hb).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hwordA := ((isMaximalRankOccurrence_iff n r A L₂ u₂ R₂).mp h₂).2.1
  have hframeA : A.toWord = p.toWord ++ d₁.toWord ++ u₂ ++ e₂.toWord ++ s.toWord := by
    simpa only [hL, hR, List.append_assoc] using hwordA
  have hmiddle : IsMaximalRankOccurrence n r A (p.toWord ++ d₁.toWord) u₂ (e₂.toWord ++
      s.toWord) := by
    simpa only [hL, hR] using h₂
  obtain ⟨L₀, v₁, v₂, R₀, b', J₀, hcentral, hb', hp₀, hb'len, hcapL, hcapR, hv₁, hv₂, _, _⟩ :=
    exists_bounded_maximal_complement_prolongation m n hm hn hbound r hr hprev
      A B b ((b ^ n)⁻¹ * FreeGroup.mk u₂) p s d₁ d₂ d₃ e₁ e₂ e₃ hA hb hD hE u₂ v'
      hframeA hwordB hp₂ rfl hVword (by omega) hvlong
  have hcapLlen := congrArg List.length hcapL
  have hcapRlen := congrArg List.length hcapR
  simp only [List.length_append] at hcapLlen hcapRlen
  have leftOutput : ∃ u₁' R₁' : List (Fin m × Bool), ∃ J₁ : ℕ,
      IsMaximalRankOccurrence n r B L₁ u₁' R₁' ∧ u₁' <+: (List.replicate J₁ a.toWord).flatten ∧
      L₁.length + u₁'.length ≤ p.toWord.length + d₃.toWord.length + l := by
    rcases hleft with ⟨hl, M, d, hd, hLgap, hRgap, hgap⟩ | ⟨hl, hlong⟩
    · have hword₁ := ((isMaximalRankOccurrence_iff n r A L₁ u₁ R₁).mp h₁).2.1
      obtain ⟨S, _, _, hhead, hnew⟩ := exists_unchanged_occurrence_before_isolating_gap m n hm hn
          hbound r hr hprev
        A B d₁ d L₁ u₁ M (u₂ ++ R₂) p.toWord (d₃.toWord ++ v' ++ e₃.toWord ++ s.toWord)
        (by simpa only [hRgap, List.append_assoc] using hword₁)
        (by simpa only [List.append_assoc] using hwordB) (hL.symm.trans hLgap)
        (by simpa only [hRgap, List.append_assoc] using h₁) hD.free.1 hd hgap
      have hheadlen := congrArg List.length hhead
      simp only [List.length_append] at hheadlen
      exact ⟨u₁, S ++ (d₃.toWord ++ v' ++ e₃.toWord ++ s.toWord), K₁, hnew, hp₁, by rw [hl]; omega⟩
    · obtain ⟨u₁', R₁', J₁, x, hnew, hperiod, _, hx, hxlong, hxouter, _, _, _, _⟩ :=
        exists_left_corresponding_occurrence_of_type_two m n hm hn hbound r hr hprev
          A B b ((b ^ n)⁻¹ * FreeGroup.mk u₂) p s d₁ d₂ d₃ e₁ e₂ e₃ a hA hb ha hD hE
          u₂ v' L₁ u₁ R₁ K₁ hframeA hwordB hmiddle h₁ hp₂ hp₁ rfl hVword hulo hvlong hlong
          (by simpa only [← hL] using horder₁)
      have hbefore := hcentral.starts_before_of_long_prefix_before_short_cap m n hm hn hbound r hr
          hprev B
        L₀ (v₁ ++ v' ++ v₂) R₀ L₁ u₁' R₁' x hnew b' a hb' ha J₀ J₁ v₁.length hp₀ hperiod hx hxlong
        (by rw [hb'len]; omega) (by simp only [List.length_append]; omega) (by omega)
      have hend := (hnew.end_le_start_add_sixteen m n hm hn hbound r hr hprev B L₁ u₁' R₁'
        L₀ (v₁ ++ v' ++ v₂) R₀ hcentral a b' ha hb' J₁ J₀ hperiod hp₀ hbefore).2
      rw [hb'len] at hend
      exact ⟨u₁', R₁', J₁, hnew, hperiod, by rw [hl]; omega⟩
  obtain ⟨u₁', R₁', J₁, hnew₁, _, hleftEnd⟩ := leftOutput
  have rightOutput : ∃ L₃' u₃' : List (Fin m × Bool), ∃ c' : FreeGroup (Fin m), ∃ J₃ : ℕ,
      IsMaximalRankOccurrence n r B L₃' u₃' R₃ ∧ c' ^ n ∈ relators n r ∧
      u₃' <+: (List.replicate J₃ c'.toWord).flatten ∧
      p.toWord.length + d₃.toWord.length + v'.length ≤ L₃'.length + t := by
    rcases hright with ⟨ht, M, d, hd, hLgap, hRgap, hgap⟩ | ⟨ht, hlong⟩
    · obtain ⟨S, _, _, _, hnew⟩ := exists_unchanged_occurrence_beyond_isolating_gap m n hm hn
        hbound r hr hprev
        A B e₂ d (L₂ ++ u₂) (p.toWord ++ d₃.toWord ++ v' ++ e₃.toWord) M u₃ R₃ s.toWord
        (by simpa only [hRgap, List.append_assoc] using hwordA)
        (by simpa only [List.append_assoc] using hwordB) (hR.symm.trans hRgap)
        (by simpa only [hLgap] using h₃) hE.free.2.1 hd hgap
      refine ⟨p.toWord ++ d₃.toWord ++ v' ++ e₃.toWord ++ S, u₃, c, K₃, hnew, hc, hp₃, ?_⟩
      simp only [List.length_append, ht]
      omega
    · obtain ⟨L₃', u₃', c', J₃, x, hnew, hc', hc'len, hperiod, _, hx, hxlong, hxouter, _, _, _,
        _⟩ :=
        exists_right_corresponding_occurrence_of_type_two m n hm hn hbound r hr hprev
          A B b ((b ^ n)⁻¹ * FreeGroup.mk u₂) p s d₁ d₂ d₃ e₁ e₂ e₃ c hA hb hc hD hE
          u₂ v' L₃ u₃ R₃ K₃ hframeA hwordB hmiddle h₃ hp₂ hp₃ rfl hVword hulo hvlong hlong
          (by simpa only [← hL] using horder₂)
      have hend := hcentral.ends_after_of_long_suffix_after_short_cap m n hm hn hbound r hr hprev B
        L₀ (v₁ ++ v' ++ v₂) R₀ L₃' u₃' R₃ x hnew b' c' hb' hc' J₀ J₃ v₂.length hp₀ hperiod hx
        (by simpa only [hc'len] using hxlong) (by rw [hb'len]; omega)
        (by simp only [List.length_append]; omega) (by omega)
      have hbefore := hcentral.start_lt_of_end_lt B L₀ (v₁ ++ v' ++ v₂) R₀ L₃' u₃' R₃ hnew hend
      have hboundEnd := (hcentral.end_le_start_add_sixteen m n hm hn hbound r hr hprev B
        L₀ (v₁ ++ v' ++ v₂) R₀ L₃' u₃' R₃ hnew b' c' hb' hc' J₀ J₃ hp₀ hperiod hbefore).1
      simp only [List.length_append, hb'len] at hboundEnd
      exact ⟨L₃', u₃', c', J₃, hnew, hc', hperiod, by rw [ht]; omega⟩
  obtain ⟨L₃', u₃', c', J₃, hnew₃, _, _, hrightStart⟩ := rightOutput
  have hword₁ := ((isMaximalRankOccurrence_iff n r B L₁ u₁' R₁').mp hnew₁).2.1
  have hword₃ := ((isMaximalRankOccurrence_iff n r B L₃' u₃' R₃).mp hnew₃).2.1
  have hword₀ := ((isMaximalRankOccurrence_iff n r B L₀ (v₁ ++ v' ++ v₂) R₀).mp hcentral).2.1
  obtain ⟨M, d, hd, hdlen, hM, hR₁', hpower⟩ := exists_rank_power_in_gap_of_periodic_trace m n hm
      hn hbound r hr hprev
    B b' hb' L₁ u₁' R₁' L₀ (v₁ ++ v' ++ v₂) R₀ L₃' u₃' R₃ J₀ q (v₁.length + l) (v₂.length + t)
    hword₁ hword₀ hword₃ hp₀ hq (by simp only [hb'len, List.length_append]; omega)
      (by omega) (by simp only [List.length_append]; omega)
  exact ⟨u₁', R₁', L₃', u₃', M, d, hnew₁, hnew₃, hM, hR₁', hd, hdlen.trans hb'len, hpower⟩

end BurnsideX.Proof
