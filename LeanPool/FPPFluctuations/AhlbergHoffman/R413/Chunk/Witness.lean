/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.R413.Chunk.Decomp

/-!
# Witnesses in chunks

Fix the constants: `m₀ = μ(u)`, the one-sided derivatives `aL ≤ aR`, `a = (aL + aR) / 2`,
`c = (aR - aL) / 2`, `η ≤ c / 4`, `K`, and scales `L, s` satisfying the scale conditions. The block
events
`A_{i,z}` are given by two witness families (`famI`, `famII`): type (i) are simple segments in
the block `B_{i,z}` with `H_+ < -ηs` or `H_- < -ηs`; type (ii) are simple segments in the block
crossing from column `(i+1)L` to column `(i+2)L` inside the translate of `D(s, L)` at
`v_{i+1,z}` with cost below `m₀L + Ks`.

* `exists_chunk_witnesses`: a full chunk `Q` contains `w` disjoint witnesses of its block event
  with `H(Q) ≥ ηs - 4ηs w` (the cheap-chunk argument);
* `exists_rest_witnesses`: the final piece `R` contains `w` disjoint type (i) witnesses with
  `H(R) ≥ -ηs - 4ηs w`;
* `exists_witness_list`: all of them, labelled by their chunk, with
  `H(P) ≥ (N - 1)ηs - 4ηs W`.
-/

@[expose] public section

open Finset

namespace AhlbergHoffman.R413

variable (m₀ aL aR b : ℝ) (L s : ℕ) (η K : ℝ)

/-- A simple segment `[i, j]`, `i < j`, of a path, inside a set of vertices. -/
def SegIn (S : Set (ℤ × ℤ)) (z : ℕ → ℤ × ℤ) (n i j : ℕ) : Prop :=
  IsLPath z n ∧ IsSimpleOn z n ∧ i < j ∧ j ≤ n ∧ ∀ k, i ≤ k → k ≤ j → z k ∈ S

/-- Type (i) witnesses of the block event at `p`: `H_± < -ηs` inside the block. -/
def famI (p : ℤ × ℤ) : Set (Finset Edge × ℝ) :=
  {w | ∃ z n i j, SegIn (Block b L s p) z n i j ∧ w.1 = segEdges z i j ∧
    (w.2 = linZ m₀ aR b (z j) - linZ m₀ aR b (z i) - η * s ∨
      w.2 = linZ m₀ aL b (z j) - linZ m₀ aL b (z i) - η * s)}

/-- The region `v + D(s, L) = v + {-L ≤ x ≤ 2L, |r| ≤ 8s}` of the event `E(s, L)` at `v`. -/
def ERegion (v : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {y | -(L : ℤ) ≤ y.1 - v.1 ∧ y.1 - v.1 ≤ 2 * L ∧ |rc b y - rc b v| ≤ 8 * s}

/-- Type (ii) witnesses of the block event at `p`: crossings of `E(s, L)` at `v_{p + (1, 0)}`. -/
def famII (p : ℤ × ℤ) : Set (Finset Edge × ℝ) :=
  {w | ∃ z n i j, SegIn (Block b L s p ∩ ERegion b L s (vpos b L s (p + (1, 0)))) z n i j ∧
    (z i).1 = (p.1 + 1) * L ∧ (z j).1 = (p.1 + 2) * L ∧ w.1 = segEdges z i j ∧
    w.2 = m₀ * L + K * s}

/-- All witnesses of the block event at `p`. -/
def famBlock (p : ℤ × ℤ) : Set (Finset Edge × ℝ) :=
  famI m₀ aL aR b L s η p ∪ famII m₀ b L s K p

variable {m₀ aL aR b L s η K}

theorem linZ_aR (y : ℤ × ℤ) :
    linZ m₀ aR b y = linZ m₀ ((aL + aR) / 2) b y + (aR - aL) / 2 * rc b y := by
  simp only [linZ, rc]; ring

theorem linZ_aL (y : ℤ × ℤ) :
    linZ m₀ aL b y = linZ m₀ ((aL + aR) / 2) b y - (aR - aL) / 2 * rc b y := by
  simp only [linZ, rc]; ring

/-- A segment inside a block with `H < -ηs - c |Δr|` is a type (i) witness. -/
theorem famI_of_segDef {ω : Config} {z : ℕ → ℤ × ℤ} {n i j : ℕ} {p : ℤ × ℤ}
    (hseg : SegIn (Block b L s p) z n i j)
    (h : segDef ω (linZ m₀ ((aL + aR) / 2) b) z i j - (aR - aL) / 2 * |rc b (z j) - rc b (z i)|
      < -η * s) :
    ∃ w ∈ famI m₀ aL aR b L s η p, w.1 = segEdges z i j ∧ segCost ω z i j < w.2 := by
  rcases le_total 0 (rc b (z j) - rc b (z i)) with hr | hr
  · refine ⟨(segEdges z i j, linZ m₀ aR b (z j) - linZ m₀ aR b (z i) - η * s),
      ⟨z, n, i, j, hseg, rfl, Or.inl rfl⟩, rfl, ?_⟩
    rw [abs_of_nonneg hr] at h
    simp only [segDef] at h
    change segCost ω z i j < linZ m₀ aR b (z j) - linZ m₀ aR b (z i) - η * s
    rw [linZ_aR (aL := aL) (z j), linZ_aR (aL := aL) (z i)]
    linarith
  · refine ⟨(segEdges z i j, linZ m₀ aL b (z j) - linZ m₀ aL b (z i) - η * s),
      ⟨z, n, i, j, hseg, rfl, Or.inr rfl⟩, rfl, ?_⟩
    rw [abs_of_nonpos hr] at h
    simp only [segDef] at h
    change segCost ω z i j < linZ m₀ aL b (z j) - linZ m₀ aL b (z i) - η * s
    rw [linZ_aL (aR := aR) (z j), linZ_aL (aR := aR) (z i)]
    linarith

/-- The standing assumptions on the scales and constants. -/
structure ChunkHyp (m₀ aL aR b : ℝ) (L s : ℕ) (η K : ℝ) : Prop where
  hb : |b| ≤ 1
  hL : 1 ≤ L
  hs : 2 ≤ s
  hm₀ : 0 ≤ m₀
  hc : aL ≤ aR
  hη : 0 < η
  hηc : η ≤ (aR - aL) / 8
  hCf : max |m₀ - (aL + aR) / 2 * b| |(aL + aR) / 2| ≤ η * s
  hback : η * s < 2 * m₀ * L - |(aL + aR) / 2| * (s + 1)
  hK : 3 * η * s + 2 * |(aL + aR) / 2| * (s + 1) < K * s

variable {z : ℕ → ℤ × ℤ} {n : ℕ}

theorem ChunkHyp.step (H : ChunkHyp m₀ aL aR b L s η K) (ω : Config) (hz : IsLPath z n) :
    ∀ k, k < n → -(η * s) ≤ segDef ω (linZ m₀ ((aL + aR) / 2) b) z k (k + 1) :=
  fun k hk => le_trans (neg_le_neg H.hCf) (segDef_step_ge ω m₀ _ b (hz k hk))

/-- Greedy type (i) witnesses inside a set of indices contained in a block. -/
theorem exists_greedy_witnesses (H : ChunkHyp m₀ aL aR b L s η K) (ω : Config)
    (hz : IsLPath z n) (hsimp : IsSimpleOn z n) {p : ℤ × ℤ} {α β : ℕ} (hαβ : α ≤ β)
    (hβ : β ≤ n) (hblock : ∀ k, α ≤ k → k ≤ β → z k ∈ Block b L s p) :
    ∃ Lw : List (ℕ × ℕ), (∀ q ∈ Lw, α ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ β ∧
        ∃ w ∈ famI m₀ aL aR b L s η p, w.1 = segEdges z q.1 q.2 ∧ segCost ω z q.1 q.2 < w.2) ∧
      Lw.IsChain PieceLE ∧
      -(η * s) - 2 * (η * s) * Lw.length ≤ segDef ω (linZ m₀ ((aL + aR) / 2) b) z α β := by
  have hθ : 0 ≤ η * s := by have := H.hη; positivity
  obtain ⟨Lw, hLw, hch, hbd⟩ := exists_greedy (segDef ω (linZ m₀ ((aL + aR) / 2) b) z)
    (fun i j k hij hjk => segDef_add hij hjk) (fun i => segDef_self _ _ _ i) hθ
    (β := β) (fun k hk => H.step ω hz k (by omega)) α hαβ
  refine ⟨Lw, fun q hq => ?_, hch, hbd⟩
  obtain ⟨h1, h2, h3, h4⟩ := hLw q hq
  refine ⟨h1, h2, h3, famI_of_segDef ⟨hz, hsimp, h2, by omega, fun k hk hk' =>
    hblock k (by omega) (by omega)⟩ ?_⟩
  have : 0 ≤ (aR - aL) / 2 * |rc b (z q.2) - rc b (z q.1)| := by
    have := H.hc; positivity
  linarith

theorem step_fst_le' (hz : IsLPath z n) {k : ℕ} (hk : k < n) :
    |(z (k + 1)).1 - (z k).1| ≤ 1 := step_fst_le (hz k hk)

/-- The vertices of a full chunk lie in its block. -/
theorem chunk_mem_block (H : ChunkHyp m₀ aL aR b L s η K) (hz : IsLPath z n) {t : ℕ}
    (hfull : IsFull b L s z n t) {k : ℕ} (htk : t ≤ k) (hke : k ≤ chunkEnd b L s z n t) :
    z k ∈ Block b L s (cidx b L s (z t)) := by
  obtain ⟨h1, h2⟩ := abs_sub_le_of_mem_chunk H.hb hz H.hL (by have := H.hs; omega) hfull htk hke
  exact mem_block_of_near H.hL (by have := H.hs; omega) h1 h2

/-- **The cheap-chunk argument**: a full chunk with `H < ηs` contains a witness of its block
event. -/
theorem exists_cheap_witness (H : ChunkHyp m₀ aL aR b L s η K) (ω : Config) (hz : IsLPath z n)
    (hsimp : IsSimpleOn z n) {t : ℕ} (hfull : IsFull b L s z n t)
    (hD : segDef ω (linZ m₀ ((aL + aR) / 2) b) z t (chunkEnd b L s z n t) < η * s) :
    ∃ q : ℕ × ℕ, t ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ chunkEnd b L s z n t ∧
      ∃ w ∈ famBlock m₀ aL aR b L s η K (cidx b L s (z t)), w.1 = segEdges z q.1 q.2 ∧
        segCost ω z q.1 q.2 < w.2 := by
  set e := chunkEnd b L s z n t with he
  set p := cidx b L s (z t) with hp
  set f := linZ m₀ ((aL + aR) / 2) b with hf
  obtain ⟨hte, hen, hex, -⟩ := chunkEnd_spec hfull
  have hs1 : 1 ≤ s := by have := H.hs; omega
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast H.hs
  have hηs : 0 < η * s := by have := H.hη; positivity
  have hblock : ∀ k, t ≤ k → k ≤ e → z k ∈ Block b L s p :=
    fun k h1 h2 => chunk_mem_block H hz hfull h1 h2
  have hnear : ∀ k, t ≤ k → k ≤ e → |(z k).1 - (z t).1| ≤ 2 * L ∧
      |rc b (z k) - rc b (z t)| ≤ s + 1 :=
    fun k h1 h2 => abs_sub_le_of_mem_chunk H.hb hz H.hL hs1 hfull h1 h2
  have hc4 : 4 * η ≤ (aR - aL) / 2 := by have := H.hηc; linarith
  have hfam : ∀ i j, t ≤ i → i < j → j ≤ e →
      segDef ω f z i j - (aR - aL) / 2 * |rc b (z j) - rc b (z i)| < -η * s →
      ∃ w ∈ famBlock m₀ aL aR b L s η K p, w.1 = segEdges z i j ∧ segCost ω z i j < w.2 := by
    intro i j hi hij hj hlt
    obtain ⟨w, hw, h1, h2⟩ := famI_of_segDef (p := p)
      ⟨hz, hsimp, hij, by omega, fun k hk hk' => hblock k (by omega) (by omega)⟩ hlt
    exact ⟨w, Or.inl hw, h1, h2⟩
  have hnonneg : ∀ i j, 0 ≤ (aR - aL) / 2 * |rc b (z j) - rc b (z i)| := fun i j => by
    have := H.hc; positivity
  -- case A: transverse exit
  by_cases hA : (s : ℝ) ≤ |rc b (z e) - rc b (z t)|
  · refine ⟨(t, e), le_rfl, hte, le_rfl, hfam t e le_rfl hte le_rfl ?_⟩
    have : (aR - aL) / 2 * s ≤ (aR - aL) / 2 * |rc b (z e) - rc b (z t)| :=
      mul_le_mul_of_nonneg_left hA (by have := H.hc; linarith)
    nlinarith
  -- case B: longitudinal exit
  have hX : (2 * L : ℤ) ≤ |(z e).1 - (z t).1| := by
    rcases hex with h | h
    · exact h
    · exact absurd h hA
  push Not at hA
  have hfsub := linZ_sub m₀ ((aL + aR) / 2) b (z t) (z e)
  rcases le_or_gt ((z e).1 - (z t).1) 0 with hneg | hpos
  · -- backwards: impossible
    exfalso
    have hX' : (z e).1 - (z t).1 ≤ -(2 * L : ℤ) := by
      rw [abs_of_nonpos hneg] at hX; linarith
    have hXr : (((z e).1 - (z t).1 : ℤ) : ℝ) ≤ -(2 * L : ℝ) := by exact_mod_cast hX'
    have hcost := segCost_nonneg ω z t e
    have habs : (aL + aR) / 2 * (rc b (z e) - rc b (z t)) ≤ |(aL + aR) / 2| * (s + 1) := by
      calc (aL + aR) / 2 * (rc b (z e) - rc b (z t))
          ≤ |(aL + aR) / 2 * (rc b (z e) - rc b (z t))| := le_abs_self _
        _ = |(aL + aR) / 2| * |rc b (z e) - rc b (z t)| := abs_mul _ _
        _ ≤ |(aL + aR) / 2| * (s + 1) := by
            gcongr; linarith
    have hm := H.hm₀
    have hD' : segDef ω f z t e = segCost ω z t e - (f (z e) - f (z t)) := rfl
    have := H.hback
    nlinarith
  · -- forwards: find the crossing of the next column strip
    have hX' : (2 * L : ℤ) ≤ (z e).1 - (z t).1 := by rwa [abs_of_pos hpos] at hX
    set I := (z t).1 / L with hI
    obtain ⟨ex1, ex2⟩ := ediv_bounds H.hL (z t).1
    set c1 : ℤ := (I + 1) * L with hc1
    set c2 : ℤ := (I + 2) * L with hc2
    have hy : ∃ k, t ≤ k ∧ k ≤ e ∧ c2 ≤ (z k).1 := ⟨e, hte.le, le_rfl, by
      rw [hc2]; linarith⟩
    classical
    set yI := Nat.find hy with hyI
    obtain ⟨hy1, hy2, hy3⟩ := Nat.find_spec hy
    have hyt : t < yI := by
      rcases hy1.lt_or_eq with h | h
      · exact h
      · exfalso; rw [← h] at hy3; rw [hc2] at hy3; linarith
    have hyprev : (z (yI - 1)).1 < c2 := by
      have := Nat.find_min hy (show yI - 1 < yI by omega)
      push Not at this
      exact this (by omega) (by omega)
    have hyeq : (z yI).1 = c2 := by
      have := step_fst_le' hz (k := yI - 1) (by omega)
      rw [show yI - 1 + 1 = yI by omega] at this
      rw [abs_le] at this
      linarith
    have hbefore : ∀ k, t ≤ k → k < yI → (z k).1 < c2 := by
      intro k hk hk'
      have := Nat.find_min hy hk'
      push Not at this
      exact this hk (by omega)
    set xI := Nat.findGreatest (fun k => t ≤ k ∧ (z k).1 ≤ c1) yI with hxI
    have hxP : t ≤ xI ∧ (z xI).1 ≤ c1 :=
      Nat.findGreatest_spec (P := fun k => t ≤ k ∧ (z k).1 ≤ c1) hyt.le ⟨le_rfl, by
        rw [hc1]; linarith⟩
    have hxle : xI ≤ yI := Nat.findGreatest_le _
    have hxy : xI < yI := by
      rcases hxle.lt_or_eq with h | h
      · exact h
      · exfalso; have := hxP.2; rw [h, hyeq, hc1, hc2] at this
        have hL' : (0 : ℤ) < L := by exact_mod_cast H.hL
        linarith
    have hafter : ∀ k, xI < k → k ≤ yI → c1 < (z k).1 := by
      intro k hk hk'
      have := Nat.findGreatest_is_greatest (P := fun k => t ≤ k ∧ (z k).1 ≤ c1) hk hk'
      push Not at this
      exact this (by omega)
    have hxeq : (z xI).1 = c1 := by
      have h1 := hafter (xI + 1) (by omega) (by omega)
      have := step_fst_le' hz (k := xI) (by omega)
      rw [abs_le] at this
      linarith [hxP.2]
    have hxt : t < xI := by
      rcases hxP.1.lt_or_eq with h | h
      · exact h
      · exfalso; rw [← h] at hxeq; rw [hc1] at hxeq; linarith
    have hstrip : ∀ k, xI ≤ k → k ≤ yI → c1 ≤ (z k).1 ∧ (z k).1 ≤ c2 := by
      intro k hk hk'
      rcases hk.lt_or_eq with h | rfl
      · refine ⟨(hafter k h hk').le, ?_⟩
        rcases hk'.lt_or_eq with h' | rfl
        · exact (hbefore k (by omega) h').le
        · exact hyeq.le
      · have hL' : (0 : ℤ) ≤ L := by positivity
        exact ⟨hxeq.ge, by rw [hxeq, hc1, hc2]; linarith⟩
    -- the three pieces
    have hsplit : segDef ω f z t xI + segDef ω f z xI yI + segDef ω f z yI e =
        segDef ω f z t e := by
      rw [segDef_add hxP.1 hxle, segDef_add (hxP.1.trans hxle) hy2]
    by_cases hin : segDef ω f z t xI < -(η * s)
    · exact ⟨(t, xI), le_rfl, hxt, by omega, hfam t xI le_rfl hxt (by omega)
        (by linarith [hnonneg t xI])⟩
    by_cases hout : segDef ω f z yI e < -(η * s)
    · have hye : yI < e := by
        by_contra h'
        have h'' : yI = e := by omega
        rw [h'', segDef_self] at hout
        linarith
      exact ⟨(yI, e), hyt.le, hye, le_rfl, hfam yI e hyt.le hye le_rfl
        (by linarith [hnonneg yI e])⟩
    push Not at hin hout
    have hmid : segDef ω f z xI yI < 3 * (η * s) := by linarith
    -- the middle piece is a cheap crossing
    refine ⟨(xI, yI), hxP.1, hxy, hy2, ⟨(segEdges z xI yI, m₀ * L + K * s), Or.inr ?_, rfl, ?_⟩⟩
    · refine ⟨z, n, xI, yI, ⟨hz, hsimp, hxy, by omega, fun k hk hk' => ⟨hblock k (by omega)
        (by omega), ?_⟩⟩, ?_, ?_, rfl, rfl⟩
      · obtain ⟨hk1, hk2⟩ := hstrip k hk hk'
        obtain ⟨-, hr⟩ := hnear k (by omega) (by omega)
        obtain ⟨v1, v2⟩ := rc_vpos_mem (b := b) (L := L) (s := s) (p + (1, 0))
        obtain ⟨fr1, fr2⟩ := floor_div_bounds hs1 (rc b (z t))
        simp only [Prod.snd_add, add_zero] at v1 v2
        have hp2 : p.2 = ⌊rc b (z t) / s⌋ := rfl
        rw [← hp2] at fr1 fr2
        refine ⟨?_, ?_, ?_⟩
        · simp only [vpos, Prod.fst_add]
          have : (p.1 + 1) * (L : ℤ) = c1 := rfl
          rw [this]
          have hL' : (0 : ℤ) ≤ L := by positivity
          linarith
        · simp only [vpos, Prod.fst_add]
          have : (p.1 + 1) * (L : ℤ) = c1 := rfl
          rw [this]
          have hL' : (0 : ℤ) ≤ L := by positivity
          have hc21 : c2 = c1 + L := by rw [hc1, hc2]; ring
          linarith
        · rw [abs_le] at hr ⊢
          constructor <;> linarith
      · rw [hxeq]; rfl
      · rw [hyeq]; rfl
    · -- the cost bound
      have hfs := linZ_sub m₀ ((aL + aR) / 2) b (z xI) (z yI)
      have hD' : segDef ω f z xI yI = segCost ω z xI yI - (f (z yI) - f (z xI)) := rfl
      rw [hyeq, hxeq] at hfs
      have hcc : ((c2 - c1 : ℤ) : ℝ) = L := by rw [hc1, hc2]; push_cast; ring
      rw [hcc] at hfs
      obtain ⟨-, hr1⟩ := hnear xI hxP.1 (by omega)
      obtain ⟨-, hr2⟩ := hnear yI hy1 hy2
      have hrr : |rc b (z yI) - rc b (z xI)| ≤ 2 * (s + 1) := by
        calc |rc b (z yI) - rc b (z xI)|
            ≤ |rc b (z yI) - rc b (z t)| + |rc b (z xI) - rc b (z t)| := by
              rw [← sub_sub_sub_cancel_right (rc b (z yI)) (rc b (z xI)) (rc b (z t))]
              exact abs_sub _ _
          _ ≤ 2 * (s + 1) := by linarith
      have habs : (aL + aR) / 2 * (rc b (z yI) - rc b (z xI)) ≤ |(aL + aR) / 2| * (2 * (s + 1)) :=
      by
        calc (aL + aR) / 2 * (rc b (z yI) - rc b (z xI))
            ≤ |(aL + aR) / 2 * (rc b (z yI) - rc b (z xI))| := le_abs_self _
          _ = |(aL + aR) / 2| * |rc b (z yI) - rc b (z xI)| := abs_mul _ _
          _ ≤ |(aL + aR) / 2| * (2 * (s + 1)) := by gcongr
      have := H.hK
      change segCost ω z xI yI < m₀ * L + K * s
      nlinarith

/-- **Witnesses in a full chunk** (the cheap-chunk argument). -/
theorem exists_chunk_witnesses (H : ChunkHyp m₀ aL aR b L s η K) (ω : Config)
    (hz : IsLPath z n) (hsimp : IsSimpleOn z n) {t : ℕ} (hfull : IsFull b L s z n t) :
    ∃ Lw : List (ℕ × ℕ), (∀ q ∈ Lw, t ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ chunkEnd b L s z n t ∧
        ∃ w ∈ famBlock m₀ aL aR b L s η K (cidx b L s (z t)), w.1 = segEdges z q.1 q.2 ∧
          segCost ω z q.1 q.2 < w.2) ∧
      Lw.IsChain PieceLE ∧
      η * s - 4 * (η * s) * Lw.length ≤
        segDef ω (linZ m₀ ((aL + aR) / 2) b) z t (chunkEnd b L s z n t) := by
  obtain ⟨hte, hen, -, -⟩ := chunkEnd_spec hfull
  have hηs : 0 < η * s := by have := H.hη; have := H.hs; positivity
  obtain ⟨Lg, hLg, hch, hbd⟩ := exists_greedy_witnesses H ω hz hsimp
    (p := cidx b L s (z t)) hte.le hen fun k h1 h2 => chunk_mem_block H hz hfull h1 h2
  have hLg' : ∀ q ∈ Lg, t ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ chunkEnd b L s z n t ∧
      ∃ w ∈ famBlock m₀ aL aR b L s η K (cidx b L s (z t)), w.1 = segEdges z q.1 q.2 ∧
        segCost ω z q.1 q.2 < w.2 := by
    intro q hq
    obtain ⟨h1, h2, h3, w, hw, h4, h5⟩ := hLg q hq
    exact ⟨h1, h2, h3, w, Or.inl hw, h4, h5⟩
  cases Lg with
  | cons q Lg' =>
    refine ⟨q :: Lg', hLg', hch, ?_⟩
    simp only [List.length_cons] at hbd ⊢
    push_cast at hbd ⊢
    nlinarith
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, mul_zero, sub_zero] at hbd
    by_cases hD : η * s ≤ segDef ω (linZ m₀ ((aL + aR) / 2) b) z t (chunkEnd b L s z n t)
    · exact ⟨[], by simp, List.isChain_nil, by simpa using hD⟩
    · push Not at hD
      obtain ⟨q, h1, h2, h3, hw⟩ := exists_cheap_witness H ω hz hsimp hfull hD
      refine ⟨[q], fun q' hq' => ?_, List.isChain_singleton q, ?_⟩
      · rw [List.mem_singleton] at hq'
        subst hq'
        exact ⟨h1, h2, h3, hw⟩
      simp only [List.length_singleton, Nat.cast_one, mul_one]
      linarith

/-- **Witnesses in the final piece.** -/
theorem exists_rest_witnesses (H : ChunkHyp m₀ aL aR b L s η K) (ω : Config)
    (hz : IsLPath z n) (hsimp : IsSimpleOn z n) {t : ℕ} (htn : t ≤ n)
    (hnf : ¬ IsFull b L s z n t) :
    ∃ Lw : List (ℕ × ℕ), (∀ q ∈ Lw, t ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ n ∧
        ∃ w ∈ famBlock m₀ aL aR b L s η K (cidx b L s (z t)), w.1 = segEdges z q.1 q.2 ∧
          segCost ω z q.1 q.2 < w.2) ∧
      Lw.IsChain PieceLE ∧
      -(η * s) - 4 * (η * s) * Lw.length ≤ segDef ω (linZ m₀ ((aL + aR) / 2) b) z t n := by
  have hηs : 0 < η * s := by have := H.hη; have := H.hs; positivity
  have hs1 : 1 ≤ s := by have := H.hs; omega
  obtain ⟨Lg, hLg, hch, hbd⟩ := exists_greedy_witnesses H ω hz hsimp
    (p := cidx b L s (z t)) htn le_rfl fun k h1 h2 => by
      obtain ⟨a1, a2⟩ := abs_sub_lt_of_not_isFull H.hL hs1 hnf h1 h2
      exact mem_block_of_near H.hL hs1 a1.le (by linarith)
  refine ⟨Lg, fun q hq => ?_, hch, ?_⟩
  · obtain ⟨h1, h2, h3, w, hw, h4, h5⟩ := hLg q hq
    exact ⟨h1, h2, h3, w, Or.inl hw, h4, h5⟩
  · have : 0 ≤ (Lg.length : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- A labelled witness: chunk label, index range, and a witness of the block event of that
chunk. -/
def IsLabelledWitness (m₀ aL aR b : ℝ) (L s : ℕ) (η K : ℝ) (ω : Config) (z : ℕ → ℤ × ℤ)
    (n : ℕ) (q : ℕ × (ℕ × ℕ)) : Prop :=
  q.1 ≤ nFull b L s z n ∧ q.2.1 < q.2.2 ∧ q.2.2 ≤ n ∧
    ∃ w ∈ famBlock m₀ aL aR b L s η K (cidx b L s (z (bd b L s z n q.1))),
      w.1 = segEdges z q.2.1 q.2.2 ∧ segCost ω z q.2.1 q.2.2 < w.2

/-- Labelled witnesses come in order: labels increase and index ranges are ordered. -/
def LabelLE (q q' : ℕ × (ℕ × ℕ)) : Prop := q.1 ≤ q'.1 ∧ q.2.2 ≤ q'.2.1

/-- **Witnesses of all chunks**, with `H(P) ≥ (N - 1)ηs - 4ηs W`. -/
theorem exists_witness_list (H : ChunkHyp m₀ aL aR b L s η K) (ω : Config)
    (hz : IsLPath z n) (hsimp : IsSimpleOn z n) :
    ∃ Lall : List (ℕ × (ℕ × ℕ)),
      (∀ q ∈ Lall, IsLabelledWitness m₀ aL aR b L s η K ω z n q) ∧ Lall.Pairwise LabelLE ∧
      (nFull b L s z n : ℝ) * (η * s) - η * s - 4 * (η * s) * Lall.length ≤
        segDef ω (linZ m₀ ((aL + aR) / 2) b) z 0 n := by
  set N := nFull b L s z n with hN
  set f := linZ m₀ ((aL + aR) / 2) b with hf
  -- the full chunks
  have key : ∀ M, M ≤ N → ∃ Lacc : List (ℕ × (ℕ × ℕ)),
      (∀ q ∈ Lacc, q.1 < M ∧ q.2.2 ≤ bd b L s z n M ∧ IsLabelledWitness m₀ aL aR b L s η K ω z n q)
      ∧
      Lacc.Pairwise LabelLE ∧
      (M : ℝ) * (η * s) - 4 * (η * s) * Lacc.length ≤ segDef ω f z 0 (bd b L s z n M) := by
    intro M
    induction M with
    | zero => exact fun _ => ⟨[], by simp, List.Pairwise.nil, by simp [bd_zero]⟩
    | succ M ih =>
      intro hM
      obtain ⟨Lacc, hL1, hL2, hL3⟩ := ih (by omega)
      have hfull := isFull_of_lt_nFull (b := b) (L := L) (s := s) (z := z) (n := n)
        (m := M) (by omega)
      obtain ⟨Lw, hw1, hw2, hw3⟩ := exists_chunk_witnesses H ω hz hsimp hfull
      have hbdM : bd b L s z n (M + 1) = chunkEnd b L s z n (bd b L s z n M) := bd_succ M
      have hbdn : bd b L s z n (M + 1) ≤ n := bd_le_n (by omega)
      refine ⟨Lacc ++ Lw.map (fun q => (M, q)), ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨a1, a2, a3⟩ := hL1 q hq
          exact ⟨by omega, a2.trans (bd_mono (by omega) (by omega)), a3⟩
        · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
          obtain ⟨a1, a2, a3, a4⟩ := hw1 q' hq'
          refine ⟨by omega, by rw [hbdM]; exact a3, by omega, a2, ?_, a4⟩
          change q'.2 ≤ n
          rw [hbdM] at hbdn
          omega
      · rw [List.pairwise_append]
        refine ⟨hL2, ?_, ?_⟩
        · rw [List.pairwise_map]
          exact (pairwise_of_chain (fun q hq => (hw1 q hq).2.1) hw2).imp
            fun h => ⟨le_rfl, h⟩
        · intro q hq q' hq'
          obtain ⟨q'', hq'', rfl⟩ := List.mem_map.1 hq'
          exact ⟨(hL1 q hq).1.le, (hL1 q hq).2.1.trans (hw1 q'' hq'').1⟩
      · rw [List.length_append, List.length_map]
        have hadd := segDef_add (ω := ω) (g := f) (z := z) (Nat.zero_le (bd b L s z n M))
          (bd_mono (b := b) (L := L) (s := s) (z := z) (n := n) (Nat.le_succ M) hM)
        rw [hbdM] at hadd ⊢
        rw [← hadd]
        push_cast
        nlinarith
  obtain ⟨Lacc, hL1, hL2, hL3⟩ := key N le_rfl
  obtain ⟨Lw, hw1, hw2, hw3⟩ := exists_rest_witnesses H ω hz hsimp (bd_le_n le_rfl)
    (not_isFull_nFull (b := b) (L := L) (s := s) (z := z) (n := n))
  refine ⟨Lacc ++ Lw.map (fun q => (N, q)), ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact (hL1 q hq).2.2
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      obtain ⟨a1, a2, a3, a4⟩ := hw1 q' hq'
      exact ⟨le_rfl, a2, a3, a4⟩
  · rw [List.pairwise_append]
    refine ⟨hL2, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (pairwise_of_chain (fun q hq => (hw1 q hq).2.1) hw2).imp fun h => ⟨le_rfl, h⟩
    · intro q hq q' hq'
      obtain ⟨q'', hq'', rfl⟩ := List.mem_map.1 hq'
      exact ⟨(hL1 q hq).1.le, (hL1 q hq).2.1.trans (hw1 q'' hq'').1⟩
  · rw [List.length_append, List.length_map]
    rw [← segDef_add (Nat.zero_le _) (bd_le_n (b := b) (L := L) (s := s) (z := z) (n := n)
      le_rfl)]
    push_cast
    nlinarith

end AhlbergHoffman.R413
