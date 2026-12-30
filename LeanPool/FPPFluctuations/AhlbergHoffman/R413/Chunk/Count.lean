/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.R413.Chunk.Witness
public import LeanPool.FPPFluctuations.AhlbergHoffman.R413.WeightedBK.Config
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Disjoint witnesses along itineraries

If a simple path from `0` with `N` full chunks has `H(P) < Nηs/2`, then it carries at
least `⌊N/16⌋` disjoint witnesses, labelled by their chunks. The chunk indices form an itinerary
from `(0, 0)` with steps in `[-3, 3]²` (at most `49^N` itineraries), and the labels of the first
`⌊N/16⌋` witnesses form a monotone map into `{0, …, N}` (at most `4^N` of them). For each
itinerary and labelling, the weighted BK inequality bounds the disjoint occurrence by
`q^{⌊N/16⌋}` when every block event has probability at most `q`
(`measure_chunkEvent_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

variable {m₀ aL aR b : ℝ} {L s : ℕ} {η K : ℝ}

/-! ### Finiteness of the witness families -/

/-- The edges between vertices of a finite set. -/
noncomputable def edgesIn (S : Finset (ℤ × ℤ)) : Finset Edge :=
  open Classical in (S ×ˢ S).image fun xy => toEdge xy.1 xy.2

theorem segEdges_subset_edgesIn {S : Finset (ℤ × ℤ)} {z : ℕ → ℤ × ℤ} {i j : ℕ}
    (h : ∀ k, i ≤ k → k ≤ j → z k ∈ S) : segEdges z i j ⊆ edgesIn S := by
  classical
  intro e he
  simp only [segEdges, Finset.mem_image, Finset.mem_Ico] at he
  obtain ⟨k, hk, rfl⟩ := he
  simp only [edgesIn, Finset.mem_image, Finset.mem_product]
  exact ⟨(z k, z (k + 1)), ⟨h k hk.1 hk.2.le, h (k + 1) (by omega) (by omega)⟩, rfl⟩

variable (b L s) in
/-- The height of a box containing the block. -/
noncomputable def boxM (p : ℤ × ℤ) : ℤ :=
  ⌈|rc b (vpos b L s p)| + 4 * (s : ℝ) + |((p.1 * L : ℤ) : ℝ)| + 4 * (L : ℝ)⌉

variable (b L s) in
/-- A finite box containing the block. -/
noncomputable def boxB (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (p.1 * L - 4 * L, -boxM b L s p) (p.1 * L + 4 * L, boxM b L s p)

theorem block_subset_boxB (hb : |b| ≤ 1) (p : ℤ × ℤ) :
    Block b L s p ⊆ (boxB b L s p : Set (ℤ × ℤ)) := by
  rintro y ⟨hx, hr⟩
  rw [abs_le] at hx
  set M : ℝ := |rc b (vpos b L s p)| + 4 * s + |((p.1 * L : ℤ) : ℝ)| + 4 * L with hM
  have hy2 : |(y.2 : ℝ)| ≤ M := by
    have hyx : |(y.1 : ℝ) - (p.1 * L : ℤ)| ≤ 4 * L := by
      have : |y.1 - p.1 * L| ≤ 4 * (L : ℤ) := abs_le.2 hx
      exact_mod_cast this
    have h1 : |(y.1 : ℝ)| ≤ |((p.1 * L : ℤ) : ℝ)| + 4 * L := by
      calc |(y.1 : ℝ)| = |((y.1 : ℝ) - (p.1 * L : ℤ)) + (p.1 * L : ℤ)| := by ring_nf
        _ ≤ |(y.1 : ℝ) - (p.1 * L : ℤ)| + |((p.1 * L : ℤ) : ℝ)| := abs_add_le _ _
        _ ≤ _ := by linarith
    have h2 : |b * y.1| ≤ |(y.1 : ℝ)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hb
    have h3 : (y.2 : ℝ) = rc b y + b * y.1 := by simp [rc]
    have h4 : |rc b y| ≤ |rc b (vpos b L s p)| + 4 * s := by
      calc |rc b y| = |(rc b y - rc b (vpos b L s p)) + rc b (vpos b L s p)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by linarith
    rw [h3]
    calc |rc b y + b * y.1| ≤ |rc b y| + |b * y.1| := abs_add_le _ _
      _ ≤ M := by linarith
  have hceil : M ≤ (boxM b L s p : ℝ) := Int.le_ceil M
  rw [abs_le] at hy2
  rw [boxB, Finset.coe_Icc, Set.mem_Icc, Prod.le_def, Prod.le_def]
  refine ⟨⟨by simp only; linarith, ?_⟩, ⟨by simp only; linarith, ?_⟩⟩
  · have : -(boxM b L s p : ℝ) ≤ y.2 := by linarith
    simp only
    exact_mod_cast this
  · have : (y.2 : ℝ) ≤ boxM b L s p := by linarith
    simp only
    exact_mod_cast this

/-- The block witness families are finite. -/
theorem finite_famBlock (hb : |b| ≤ 1) (p : ℤ × ℤ) :
    (famBlock m₀ aL aR b L s η K p).Finite := by
  classical
  set S := boxB b L s p
  set vals : Finset ℝ := ((S ×ˢ S).image fun yy => linZ m₀ aR b yy.2 - linZ m₀ aR b yy.1 - η * s) ∪
    ((S ×ˢ S).image fun yy => linZ m₀ aL b yy.2 - linZ m₀ aL b yy.1 - η * s) ∪ {m₀ * L + K * s}
  refine Set.Finite.subset (Finset.finite_toSet ((edgesIn S).powerset ×ˢ vals)) ?_
  rintro w (⟨z, n, i, j, ⟨-, -, hij, -, hin⟩, h1, h2⟩ | ⟨z, n, i, j, ⟨-, -, hij, -, hin⟩, -, -, h1,
    h2⟩)
  · have hS : ∀ k, i ≤ k → k ≤ j → z k ∈ S := fun k hk hk' =>
      block_subset_boxB hb p (hin k hk hk')
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powerset]
    refine ⟨h1 ▸ segEdges_subset_edgesIn hS, ?_⟩
    simp only [vals, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_singleton]
    rcases h2 with h2 | h2
    · exact Or.inl (Or.inl ⟨(z i, z j), ⟨hS i le_rfl hij.le, hS j hij.le le_rfl⟩, h2.symm⟩)
    · exact Or.inl (Or.inr ⟨(z i, z j), ⟨hS i le_rfl hij.le, hS j hij.le le_rfl⟩, h2.symm⟩)
  · have hS : ∀ k, i ≤ k → k ≤ j → z k ∈ S := fun k hk hk' =>
      block_subset_boxB hb p (hin k hk hk').1
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powerset]
    refine ⟨h1 ▸ segEdges_subset_edgesIn hS, ?_⟩
    simp only [vals, Finset.mem_union, Finset.mem_singleton]
    exact Or.inr h2

/-! ### Itineraries -/

/-- The step encoded by `c ∈ {0, …, 6}²`. -/
def code (c : Fin 7 × Fin 7) : ℤ × ℤ := ((c.1 : ℤ) - 3, (c.2 : ℤ) - 3)

/-- The positions of an itinerary with steps `d`. -/
def pos {N : ℕ} (d : Fin N → Fin 7 × Fin 7) : ℕ → ℤ × ℤ
  | 0 => 0
  | m + 1 => pos d m + if h : m < N then code (d ⟨m, h⟩) else 0

/-- Every sequence of positions from `0` with steps in `[-3, 3]²` is an itinerary. -/
theorem exists_itinerary {N : ℕ} (P : ℕ → ℤ × ℤ) (h0 : P 0 = 0)
    (hstep : ∀ m < N, |(P (m + 1)).1 - (P m).1| ≤ 3 ∧ |(P (m + 1)).2 - (P m).2| ≤ 3) :
    ∃ d : Fin N → Fin 7 × Fin 7, ∀ m ≤ N, pos d m = P m := by
  refine ⟨fun k => (⟨((P (k + 1)).1 - (P k).1 + 3).toNat, ?_⟩,
    ⟨((P (k + 1)).2 - (P k).2 + 3).toNat, ?_⟩), fun m hm => ?_⟩
  · obtain ⟨h1, h2⟩ := hstep k k.isLt; rw [abs_le] at h1 h2; omega
  · obtain ⟨h1, h2⟩ := hstep k k.isLt; rw [abs_le] at h1 h2; omega
  · induction m with
    | zero => exact h0.symm
    | succ m ih =>
      rw [pos, ih (by omega), dite_eq_left_of_eq_true (eq_true (by omega))]
      have h := hstep m (by omega)
      rw [abs_le, abs_le] at h
      simp only [code]
      ext <;> simp <;> omega

/-! ### Monotone labellings -/

theorem card_monotone_le (T N : ℕ) [Fintype {m : Fin T → Fin (N + 1) // Monotone m}] :
    Fintype.card {m : Fin T → Fin (N + 1) // Monotone m} ≤ (N + T).choose T := by
  classical
  let f : {m : Fin T → Fin (N + 1) // Monotone m} → Sym (Fin (N + 1)) T :=
    fun m => ⟨(List.ofFn m.val : Multiset (Fin (N + 1))), by simp⟩
  have hf : Function.Injective f := by
    intro m₁ m₂ h
    have h' : ((List.ofFn m₁.val : Multiset (Fin (N + 1)))) = (List.ofFn m₂.val : Multiset _) :=
      congrArg Subtype.val h
    rw [Multiset.coe_eq_coe] at h'
    have s1 : (List.ofFn m₁.val).Pairwise (· ≤ ·) :=
      List.pairwise_ofFn.2 fun i j hij => m₁.property hij.le
    have s2 : (List.ofFn m₂.val).Pairwise (· ≤ ·) :=
      List.pairwise_ofFn.2 fun i j hij => m₂.property hij.le
    exact Subtype.ext (List.ofFn_injective (h'.eq_of_pairwise' s1 s2))
  calc Fintype.card {m : Fin T → Fin (N + 1) // Monotone m}
      ≤ Fintype.card (Sym (Fin (N + 1)) T) := Fintype.card_le_of_injective f hf
    _ = (N + T).choose T := by
        rw [Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
        congr 1
        omega

/-! ### The event of (8.6) -/

variable (m₀ aL aR b L s η) in
/-- The event that a simple path from `0` with `N` full chunks has `H(P) < Nηs/2`. -/
def chunkEvent (N : ℕ) : Set Config :=
  {ω | ∃ (z : ℕ → ℤ × ℤ) (n : ℕ), IsLPath z n ∧ IsSimpleOn z n ∧ z 0 = 0 ∧
    nFull b L s z n = N ∧ segDef ω (linZ m₀ ((aL + aR) / 2) b) z 0 n < N * (η * s) / 2}

/-- A path in the event of (8.6) carries `⌊N/16⌋` disjoint witnesses along an itinerary. -/
theorem chunkEvent_subset (H : ChunkHyp m₀ aL aR b L s η K) (N : ℕ) :
    chunkEvent m₀ aL aR b L s η N ⊆
      ⋃ d : Fin N → Fin 7 × Fin 7, ⋃ m : {m : Fin (N / 16) → Fin (N + 1) // Monotone m},
        disjPathEvent (fun j => famBlock m₀ aL aR b L s η K (pos d (m.val j))) := by
  rintro ω ⟨z, n, hz, hsimp, hz0, hN, hD⟩
  have hs1 : 1 ≤ s := by have := H.hs; omega
  have hηs : 0 < η * s := by have := H.hη; have := H.hs; positivity
  obtain ⟨Lall, hw, hpw, hbd⟩ := exists_witness_list H ω hz hsimp
  rw [hN] at hbd
  -- at least `⌊N/16⌋` witnesses
  have hlen : N / 16 ≤ Lall.length := by
    by_contra hlt
    push Not at hlt
    have h1 : 16 * (Lall.length + 1) ≤ N := by
      have := Nat.div_mul_le_self N 16
      have : Lall.length + 1 ≤ N / 16 := hlt
      omega
    have h2 : ((16 * (Lall.length + 1) : ℕ) : ℝ) ≤ N := by exact_mod_cast h1
    push_cast at h2
    nlinarith
  -- the itinerary of chunk indices
  set P : ℕ → ℤ × ℤ := fun m => cidx b L s (z (bd b L s z n m)) with hPdef
  have hP0 : P 0 = 0 := by simp only [hPdef, bd_zero, hz0, cidx_zero]
  have hPstep : ∀ m < N, |(P (m + 1)).1 - (P m).1| ≤ 3 ∧ |(P (m + 1)).2 - (P m).2| ≤ 3 := by
    intro m hm
    have hfull := isFull_of_lt_nFull (b := b) (L := L) (s := s) (z := z) (n := n) (m := m)
      (by omega)
    obtain ⟨h1, h2⟩ := abs_sub_le_of_mem_chunk H.hb hz H.hL hs1 hfull
      (chunkEnd_spec hfull).1.le le_rfl
    have := abs_cidx_sub_le H.hL hs1 h1 h2
    simp only [hPdef, bd_succ]
    exact this
  obtain ⟨d, hd⟩ := exists_itinerary P hP0 hPstep
  -- the first `⌊N/16⌋` witnesses
  set T := N / 16 with hT
  set Lt := Lall.take T with hLtdef
  have hLt : Lt.length = T := by
    rw [hLtdef, List.length_take]
    omega
  have hpt : Lt.Pairwise LabelLE := hpw.sublist (List.take_sublist _ _)
  have hwt : ∀ q ∈ Lt, IsLabelledWitness m₀ aL aR b L s η K ω z n q :=
    fun q hq => hw q (List.mem_of_mem_take hq)
  set q : Fin T → ℕ × (ℕ × ℕ) := fun j => Lt.get ⟨j, by rw [hLt]; exact j.isLt⟩ with hqdef
  have hqw : ∀ j, IsLabelledWitness m₀ aL aR b L s η K ω z n (q j) :=
    fun j => hwt _ (List.get_mem _ _)
  have hlab : ∀ j, (q j).1 ≤ N := fun j => hN ▸ (hqw j).1
  have hqle : ∀ i j : Fin T, i < j → LabelLE (q i) (q j) := fun i j hij =>
    hpt.rel_get_of_lt (a := ⟨i, by rw [hLt]; exact i.isLt⟩) (b := ⟨j,
        by rw [hLt]; exact j.isLt⟩) hij
  set m : Fin T → Fin (N + 1) := fun j => ⟨(q j).1, by have := hlab j; omega⟩ with hmdef
  have hmono : Monotone m := by
    intro i j hij
    rcases hij.lt_or_eq with h | rfl
    · exact (hqle i j h).1
    · exact le_rfl
  choose w hw1 hw2 hw3 using fun j => (hqw j).2.2.2
  refine mem_iUnion.2 ⟨d, mem_iUnion.2 ⟨⟨m, hmono⟩, w, fun j => ?_, fun i j hij => ?_,
    fun j => ?_⟩⟩
  · change w j ∈ famBlock m₀ aL aR b L s η K (pos d (m j))
    have : pos d (m j) = P (q j).1 := hd _ (hlab j)
    rw [this]
    exact hw1 j
  · change Disjoint (w i).1 (w j).1
    rw [hw2 i, hw2 j]
    rcases lt_or_gt_of_ne hij with h | h
    · exact disjoint_segEdges hz hsimp (hqw i).2.2.1 (hqw j).2.2.1 (Or.inl (hqle i j h).2)
    · exact disjoint_segEdges hz hsimp (hqw i).2.2.1 (hqw j).2.2.1 (Or.inr (hqle j i h).2)
  · rw [hw2 j, sum_segEdges hz hsimp ω (hqw j).2.2.1]
    exact hw3 j

/-- **Probability of the bad-path event.** If every block event has probability at most `q`, this
event has
probability at most `196^N q^{⌊N/16⌋}`. -/
theorem measure_chunkEvent_le (H : ChunkHyp m₀ aL aR b L s η K) {P : Measure Config}
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (hF : ∀ x, F {x} = 0)
    {q : ℝ≥0∞} (hq : ∀ p, P (pathEvent (famBlock m₀ aL aR b L s η K p)) ≤ q) (N : ℕ) :
    P (chunkEvent m₀ aL aR b L s η N) ≤ 196 ^ N * q ^ (N / 16) := by
  classical
  have hcard : (Fintype.card {m : Fin (N / 16) → Fin (N + 1) // Monotone m} : ℝ≥0∞) ≤ 4 ^ N := by
    have h1 := card_monotone_le (N / 16) N
    have h2 := Nat.choose_le_two_pow (N + N / 16) (N / 16)
    have h3 : 2 ^ (N + N / 16) ≤ 4 ^ N := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h1.trans (h2.trans h3)
  calc P (chunkEvent m₀ aL aR b L s η N)
      ≤ P (⋃ d : Fin N → Fin 7 × Fin 7, ⋃ m : {m : Fin (N / 16) → Fin (N + 1) // Monotone m},
          disjPathEvent (fun j => famBlock m₀ aL aR b L s η K (pos d (m.val j)))) :=
        measure_mono (chunkEvent_subset H N)
    _ ≤ ∑ d : Fin N → Fin 7 × Fin 7, ∑ m : {m : Fin (N / 16) → Fin (N + 1) // Monotone m},
          P (disjPathEvent (fun j => famBlock m₀ aL aR b L s η K (pos d (m.val j)))) :=
        (measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum fun d _ => measure_iUnion_fintype_le _ _)
    _ ≤ ∑ d : Fin N → Fin 7 × Fin 7, ∑ m : {m : Fin (N / 16) → Fin (N + 1) // Monotone m},
          q ^ (N / 16) := by
        refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun m _ => ?_
        refine (measure_disjPathEvent_le hP hF _ fun j => finite_famBlock H.hb _).trans ?_
        calc ∏ j, P (pathEvent (famBlock m₀ aL aR b L s η K (pos d (m.val j))))
            ≤ ∏ _j : Fin (N / 16), q := Finset.prod_le_prod fun j _ => hq _
          _ = q ^ (N / 16) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = 49 ^ N * Fintype.card {m : Fin (N / 16) → Fin (N + 1) // Monotone m} * q ^ (N / 16) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, nsmul_eq_mul,
          nsmul_eq_mul, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        push_cast
        ring
    _ ≤ 49 ^ N * 4 ^ N * q ^ (N / 16) := by gcongr
    _ = 196 ^ N * q ^ (N / 16) := by
        rw [← mul_pow]; norm_num

end AhlbergHoffman.R413
