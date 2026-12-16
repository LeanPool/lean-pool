/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Setup
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Lower
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Completion
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Connections
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Geometry
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.Linarith

/-! The two-sided increment bound along an arbitrary schedule of strengths (pl:4507–4521). -/

public section

namespace FPPCurvature.TubeSetup

open CurvatureVariance FPPLattice SimpleGraph

variable {T : TubeSetup}

private theorem tubes_sqrt_nat_le (n : ℕ) : Real.sqrt n ≤ n := by
  cases n with
  | zero => simp
  | succ n =>
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    have hsq : ((n + 1 : ℕ) : ℝ) ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith only [hn]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))

private theorem tubes_find_cut {L : ℕ} (hL : 1 ≤ L) {i j k : ℤ} (hij : i ≤ j) (hjk : j ≤ k)
    {u v : Vertex 1} (hu : u.1 = i * L) (hv : v.1 = k * L)
    (π : (latticeGraph 1).Walk u v) (hπ : IsLayeredWalk L i k π) :
    ∃ (x : Vertex 1) (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk x v),
      π = p.append q ∧ IsLayeredWalk L i j p ∧ IsLayeredWalk L j k q ∧ x.1 = j * L := by
  have asCut (l : ℤ) (x : Vertex 1) (hx : x.1 = l * L) : cutSite L l (x.2 0) = x := by
    refine Prod.ext hx.symm ?_
    funext a
    rw [Subsingleton.elim a 0]
    rfl
  obtain ⟨y, rfl⟩ : ∃ y : ℤ, cutSite L i y = u := ⟨u.2 0, asCut i u hu⟩
  obtain ⟨z, rfl⟩ : ∃ z : ℤ, cutSite L k z = v := ⟨v.2 0, asCut k v hv⟩
  obtain ⟨p, q, he, hp, hq⟩ := exists_append_walkCutHeight hL hij hjk π hπ
  exact ⟨_, p, q, he, hp, hq, rfl⟩

private theorem tubes_prefix_lower (h : T.Fits) (hL : 2 ≤ T.L)
    (hs : ChannelSuccess T.μ T.t T.L T.i₀ T.ℓ T.y₀ T.K T.D T.c₁ T.PK T.w T.R
      T.Qs T.W T.H₁ T.B₁ T.B₂ T.Qm T.ω T.fresh)
    (h₁ : 0 ≤ T.c₁) (hPK : 0 ≤ T.PK) (hQs : 0 ≤ T.Qs)
    (hQm : ∀ m : ℕ, 1 ≤ m → m ≤ T.K → 0 ≤ T.Qm m ∧ T.Qm m ≤ Real.sqrt m * T.Qs)
    (hUnit : ∀ {x y : Vertex 1}, (latticeGraph 1).Adj x y →
      tangentLine T.μ T.t (deriv (slopeCost T.μ) T.t) (y - x) ≤ T.PK * T.Qs)
    (s : ℕ → Fin 2) {j : ℕ} (hj : j ≤ T.K) (u : ℕ → ℝ)
    (hu : ∀ a ≤ j, T.value s a = (u a : EReal))
    (hsave : ∀ a ≤ j, u j + (j - a : ℕ) * (T.PK * T.Qs) ≤ u a)
    {v : Vertex 1} (π : (latticeGraph 1).Walk (T.anchor 0) v)
    (hπ : IsLayeredWalk T.L (T.cut 0) (T.cut j) π) (ht : ∀ z ∈ π.support, T.inTube z) :
    u j - 3 * (T.PK * T.Qs) ≤ T.cost (T.field s j) π := by
  have hPQ := mul_nonneg hPK hQs
  have hstart := tubes_anchor_col h 0
  have hLc : 0 ≤ (T.L : ℤ) := Int.natCast_nonneg _
  have hcols (z : Vertex 1) (hz : z ∈ π.support) :
      T.cut 0 * T.L ≤ z.1 ∧ z.1 ≤ T.cut T.K * T.L := by
    obtain ⟨hl, hh⟩ := tubes_walk_support_cols h.layer_pos
      ⟨hstart.ge, hstart.le.trans (mul_le_mul_of_nonneg_right (T.tubes_cut_mono j.zero_le) hLc)⟩ hπ
        hz
    exact ⟨hl, hh.trans (mul_le_mul_of_nonneg_right (T.tubes_cut_mono hj) hLc)⟩
  by_cases hbox : ∃ d ∈ π.darts, ∃ i < j, tubesDartEdge d ∈ T.boxEdges i
  · obtain ⟨x, y, hxy, p, q, he, ⟨i, hi, hbox'⟩, hq⟩ := tubes_split_last π
      (fun d => ∃ i < j, tubesDartEdge d ∈ T.boxEdges i) hbox
    let a := p.append (Walk.nil.cons hxy)
    have he' : π = a.append q := by
      rw [he]
      simp only [a, ← Walk.append_assoc, Walk.cons_nil_append]
    have hl := tubes_box_layer h hbox'
    obtain ⟨ha', hq'⟩ := tubes_layered_split (he ▸ hπ)
    have ha : IsLayeredWalk T.L (T.cut 0) (T.cut (i + 1)) a := ha'.mono le_rfl (by omega)
    have hqL : IsLayeredWalk T.L (T.cut i) (T.cut j) q := hq'.mono hl.1 le_rfl
    have hat (z : Vertex 1) (hz : z ∈ a.support) : T.inTube z := by
      exact ht z (he'.symm ▸ Walk.support_subset_support_append_left _ _ hz)
    have hy : y ∈ π.support := he'.symm ▸ Walk.support_subset_support_append_right _ _
      (q.start_mem_support)
    have hpre := tubes_complete_before h hL hs hi hj s hxy p ha hat hbox' hPQ (hUnit hxy)
    rw [hu (i + 1) hi, EReal.coe_le_coe_iff] at hpre
    have hpost := tubes_old_segment_lower h hs.1 h₁ hPK hQm hi.le hj q hqL (hcols _ hy) (ht _ hy)
      (s := s) (n := j) (fun d hd k hk hk' => hq d hd ⟨k, hk, hk'⟩)
    have hc := mul_le_mul_of_nonneg_right (tubes_sqrt_nat_le (j - i)) hPQ
    have hnat : ((j - i : ℕ) : ℝ) = ((j - (i + 1) : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show j - i = j - (i + 1) + 1 by omega)
    rw [hnat, add_mul, one_mul] at hc
    rw [hnat] at hpost
    rw [he', T.tubes_cost_append]
    change u (i + 1) ≤ T.cost (T.field s j) a + 2 * (T.PK * T.Qs) at hpre
    linarith only [hpre, hpost, hc, hsave (i + 1) hi]
  · have hc := tubes_old_segment_lower h hs.1 h₁ hPK hQm j.zero_le hj π hπ
      (hcols _ π.start_mem_support) (ht _ π.start_mem_support) (s := s) (n := j)
      (fun d hd k hk hk' => hbox ⟨d, hd, k, hk, hk'⟩)
    have hsave' := hsave 0 j.zero_le
    have hzero : u 0 = 0 := EReal.coe_eq_coe_iff.mp ((hu 0 j.zero_le).symm.trans
      (T.tubes_value_zero h s))
    simp only [Nat.sub_zero, hzero] at hsave'
    simp only [Nat.sub_zero] at hc
    linarith only [hc, hsave', hPQ, mul_le_mul_of_nonneg_right (tubes_sqrt_nat_le j) hPQ]

private theorem tubes_next_lower (h : T.Fits) (hL : 2 ≤ T.L)
    (hs : ChannelSuccess T.μ T.t T.L T.i₀ T.ℓ T.y₀ T.K T.D T.c₁ T.PK T.w T.R
      T.Qs T.W T.H₁ T.B₁ T.B₂ T.Qm T.ω T.fresh)
    (h₁ : 0 ≤ T.c₁) (hPK : 0 ≤ T.PK) (hQs : 0 ≤ T.Qs)
    (hQm : ∀ m : ℕ, 1 ≤ m → m ≤ T.K → 0 ≤ T.Qm m ∧ T.Qm m ≤ Real.sqrt m * T.Qs)
    (hUnit : ∀ {x y : Vertex 1}, (latticeGraph 1).Adj x y →
      tangentLine T.μ T.t (deriv (slopeCost T.μ) T.t) (y - x) ≤ T.PK * T.Qs)
    (s : ℕ → Fin 2) {j : ℕ} (hj : j < T.K) (hB : 0 ≤ T.charge (s j)) (u : ℕ → ℝ)
    (hu : ∀ a ≤ j, T.value s a = (u a : EReal))
    (hsave : ∀ a ≤ j, u j + (j - a : ℕ) * (T.PK * T.Qs) ≤ u a) :
    ((u j - (T.charge (s j) + 5 * T.PK) * T.Qs : ℝ) : EReal) ≤ T.value s (j + 1) := by
  rw [tubes_value_eq]
  refine le_iInf₂ fun π ⟨hπ, ht⟩ => ?_
  rw [EReal.coe_le_coe_iff]
  obtain ⟨v, p, q, he, hp, hq, hv⟩ := tubes_find_cut h.layer_pos (T.tubes_cut_mono j.zero_le)
    (T.tubes_cut_mono (Nat.le_succ j)) (tubes_anchor_col h 0) (tubes_anchor_col h (j + 1)) π hπ
  have heq := tubes_cost_eq_of_darts T.μ T.t p (fun d hd =>
    tubes_field_agrees_prefix h s (Nat.le_succ j) (hp.1 d hd).2.2)
  change T.cost (T.field s (j + 1)) p = T.cost (T.field s j) p at heq
  have hpre := tubes_prefix_lower h hL hs h₁ hPK hQs hQm hUnit s hj.le u hu hsave p hp
    (fun z hz => ht z (he.symm ▸ Walk.support_subset_support_append_left _ _ hz))
  have hpost := tubes_current_lower h hj s hs h₁ hPK hQs hB hQm q hq
    ⟨hv.ge, hv.le.trans (mul_le_mul_of_nonneg_right (T.tubes_cut_mono (Nat.le_succ j))
      (Int.natCast_nonneg _))⟩
    (fun z hz => ht z (he.symm ▸ Walk.support_subset_support_append_right _ _ hz))
  rw [he, tubes_cost_append, heq]
  nlinarith only [hpre, hpost]

private theorem tubes_next_upper (h : T.Fits)
    (hs : ChannelSuccess T.μ T.t T.L T.i₀ T.ℓ T.y₀ T.K T.D T.c₁ T.PK T.w T.R
      T.Qs T.W T.H₁ T.B₁ T.B₂ T.Qm T.ω T.fresh)
    (s : ℕ → Fin 2) {j : ℕ} (hj : j < T.K) {u : ℝ} (hu : T.value s j = (u : EReal)) :
    T.value s (j + 1) ≤ ((u - (T.benefit (s j) - 2 * T.PK) * T.Qs : ℝ) : EReal) := by
  obtain ⟨q, hq, hqt, hqc⟩ := tubes_short_crossing h hj s hs
  have hc : ∀ ε : ℝ, 0 < ε → T.value s (j + 1) ≤
      ((u - (T.benefit (s j) - 2 * T.PK) * T.Qs + ε : ℝ) : EReal) := by
    intro ε hε
    have hu' : T.value s j < ((u + ε : ℝ) : EReal) := by
      rw [hu, EReal.coe_lt_coe_iff]; linarith only [hε]
    rw [tubes_value_eq, iInf_lt_iff] at hu'
    obtain ⟨p, hp⟩ := hu'
    rw [iInf_lt_iff] at hp
    obtain ⟨⟨hpl, hpt⟩, hpc⟩ := hp
    have hl := hpl.append (T.tubes_cut_mono j.zero_le) (T.tubes_cut_mono j.le_succ) hq
    have ht (z : Vertex 1) (hz : z ∈ (p.append q).support) : T.inTube z := by
      rw [Walk.support_append, List.mem_append] at hz
      exact hz.elim (hpt _) (fun hz => hqt _ (List.mem_of_mem_tail hz))
    refine (T.tubes_value_le s _ hl ht).trans ?_
    rw [EReal.coe_le_coe_iff, tubes_cost_append]
    have he := tubes_cost_eq_of_darts T.μ T.t p (fun d hd =>
      tubes_field_agrees_prefix h s (Nat.le_succ j) (hpl.1 d hd).2.2)
    change T.cost (T.field s (j + 1)) p = T.cost (T.field s j) p at he
    rw [he]
    rw [EReal.coe_lt_coe_iff] at hpc
    linarith only [hpc, hqc]
  let b := u - (T.benefit (s j) - 2 * T.PK) * T.Qs
  have htop : T.value s (j + 1) ≠ ⊤ := ne_of_lt ((hc 1 zero_lt_one).trans_lt (EReal.coe_lt_top _))
  have hreal (z : ℝ) (hz : b < z) : T.value s (j + 1) ≤ (z : EReal) := by
    convert hc (z - b) (sub_pos.mpr hz) using 2; ring
  by_contra! hlt
  have hbot : T.value s (j + 1) ≠ ⊥ := ((EReal.bot_lt_coe b).trans hlt).ne'
  let x := (T.value s (j + 1)).toReal
  have hx : (x : EReal) = T.value s (j + 1) := EReal.coe_toReal htop hbot
  change (b : EReal) < T.value s (j + 1) at hlt
  rw [← hx, EReal.coe_lt_coe_iff] at hlt
  have hf := hreal ((b + x) / 2) (by linarith only [hlt])
  rw [← hx, EReal.coe_le_coe_iff] at hf
  linarith only [hf, hlt]

theorem tubes_increments (h : T.Fits) (hL : 2 ≤ T.L)
    (hs : ChannelSuccess T.μ T.t T.L T.i₀ T.ℓ T.y₀ T.K T.D T.c₁ T.PK T.w T.R
      T.Qs T.W T.H₁ T.B₁ T.B₂ T.Qm T.ω T.fresh)
    (h₁ : 0 ≤ T.c₁) (hPK : 0 ≤ T.PK) (hQs : 0 ≤ T.Qs)
    (hQm : ∀ m : ℕ, 1 ≤ m → m ≤ T.K → 0 ≤ T.Qm m ∧ T.Qm m ≤ Real.sqrt m * T.Qs)
    (hUnit : ∀ {x y : Vertex 1}, (latticeGraph 1).Adj x y →
      tangentLine T.μ T.t (deriv (slopeCost T.μ) T.t) (y - x) ≤ T.PK * T.Qs)
    (hB : ∀ i, 0 ≤ T.charge i) (hH : ∀ i, 3 * T.PK ≤ T.benefit i) (s : ℕ → Fin 2) :
    let u := fun j => (T.value s j).toReal
    (∀ j ≤ T.K, T.value s j = (u j : EReal)) ∧
      (∀ j < T.K, -(T.charge (s j) + 5 * T.PK) * T.Qs ≤ u (j + 1) - u j ∧
        u (j + 1) - u j ≤ -(T.benefit (s j) - 2 * T.PK) * T.Qs) := by
  intro u
  have main (n : ℕ) (hn : n ≤ T.K) :
      (∀ j ≤ n, T.value s j = (u j : EReal)) ∧
      (∀ j < n, -(T.charge (s j) + 5 * T.PK) * T.Qs ≤ u (j + 1) - u j ∧
        u (j + 1) - u j ≤ -(T.benefit (s j) - 2 * T.PK) * T.Qs) := by
    induction n with
    | zero =>
      refine ⟨fun j hj => ?_, fun j hj => (Nat.not_lt_zero j hj).elim⟩
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      change T.value s 0 = ((T.value s 0).toReal : EReal)
      rw [T.tubes_value_zero h s, ← EReal.coe_zero, EReal.toReal_coe]
    | succ n ih =>
      have hn' : n < T.K := hn
      obtain ⟨hfin, hstep⟩ := ih hn'.le
      have hsave : ∀ a ≤ n, u n + (n - a : ℕ) * (T.PK * T.Qs) ≤ u a := by
        intro a ha
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ha
        have htel (k : ℕ) (hk : a + k ≤ n) : u (a + k) + (k : ℝ) * (T.PK * T.Qs) ≤ u a := by
          induction k with
          | zero => simp
          | succ k ihk =>
            have hs' := (hstep (a + k) (by omega)).2
            have hh := mul_le_mul_of_nonneg_right (hH (s (a + k))) hQs
            have hi := ihk (by omega)
            rw [Nat.add_succ, Nat.cast_succ, add_mul, one_mul]
            linarith only [hs', hh, hi]
        have hdiff : n - a = m := by omega
        rw [hdiff]
        simpa only [← hm] using htel m hm.ge
      have hlo := tubes_next_lower h hL hs h₁ hPK hQs hQm hUnit s hn' (hB (s n)) u hfin hsave
      have hhi := tubes_next_upper h hs s hn' (hfin n le_rfl)
      have hd : T.value s (n + 1) = (u (n + 1) : EReal) := (EReal.coe_toReal
        (ne_of_lt (hhi.trans_lt (EReal.coe_lt_top _)))
        (ne_of_gt ((EReal.bot_lt_coe _).trans_le hlo))).symm
      rw [hd, EReal.coe_le_coe_iff] at hlo hhi
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rcases Nat.eq_or_lt_of_le hj with rfl | hj
        · exact hd
        · exact hfin j (Nat.le_of_lt_succ hj)
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj
        · exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
        · exact hstep j hj
  exact main T.K le_rfl

end FPPCurvature.TubeSetup
