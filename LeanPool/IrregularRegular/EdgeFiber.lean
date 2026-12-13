/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.BlockConvolution
public import LeanPool.IrregularRegular.ThresholdParameters
public import LeanPool.IrregularRegular.Hypergeometric
import Mathlib.Tactic

/-! The ordered pair of erased degrees at fixed endpoint labels. -/

@[expose] public section
open Finset MeasureTheory
open scoped ENNReal
namespace IrregularRegular

private theorem hits_union {V : Type*} [DecidableEq V] (S T : Finset V) (A : Set ℝ) (z : V → ℝ) :
    blockHits (S∪T) A z = blockHits S A z ∪ blockHits T A z := by
  classical
  simp only [blockHits, filter_union]

private theorem hits_mono {V : Type*} (S : Finset V) (A : Set ℝ) (z : V → ℝ) :
    blockHits S A z ⊆ S := by
  classical
  exact filter_subset _ _

private theorem allHits {V : Type*} [DecidableEq V] (S : Finset V) (A B : Set ℝ)
    {z : V → ℝ} (h : z ∈ blockPattern S S A B) : ∀ i ∈ S, z i ∈ A := by
  intro i hi
  exact (by simpa only [ite_eq_left hi] using h i hi)

private theorem membership_of_blockCount {V : Type*} [DecidableEq V] {S : Finset V} {A B : Set ℝ}
    {z : V → ℝ} {k : ℕ} (h : z ∈ blockCount S A B k) : ∀ i ∈ S, z i ∈ A ∨ z i ∈ B := by
  rw [blockCount, Set.mem_iUnion₂] at h
  obtain ⟨U, _, hU⟩ := h
  intro i hi
  by_cases h : i ∈ U
  · exact Or.inl (by simpa only [ite_eq_left h] using hU i hi)
  · exact Or.inr (by simpa only [ite_eq_right h] using hU i hi)

/-- A pattern on each of the private and already-successful common blocks,
and an exact count on the remaining two blocks. -/
def fiberPattern {V : Type*} [DecidableEq V] (C P Q U W : Finset V)
    (x y : ℝ) (k : ℕ) : Set (V → ℝ) :=
  let H : Set ℝ := {z | 1 ≤ x + z}
  let L : Set ℝ := {z | x + z < 1}
  let M : Set ℝ := {z | x + z < 1 ∧ 1 ≤ y + z}
  let N : Set ℝ := {z | y + z < 1}
  let J : Set ℝ := {z | 1 ≤ y + z}
  blockPattern U U H L ∩ (blockPattern P W H L ∩ blockSum (C\U) Q M N J N k)

private theorem disjoint_H_L (x : ℝ) : Disjoint {z : ℝ | 1 ≤ x + z} {z | x + z < 1} :=
  Set.disjoint_left.mpr fun z h h' => (not_lt_of_ge (show 1 ≤ x + z from h)) (show x + z < 1 from
    h')

private theorem disjoint_M_N (x y : ℝ) :
    Disjoint {z : ℝ | x + z < 1 ∧ 1 ≤ y + z} {z | y + z < 1} :=
  Set.disjoint_left.mpr fun _ h h' => (not_lt_of_ge h.2) h'

private theorem measurable_H (x : ℝ) : MeasurableSet {z : ℝ | 1 ≤ x + z} :=
  measurableSet_le measurable_const (measurable_const.add measurable_id)
private theorem measurable_L (x : ℝ) : MeasurableSet {z : ℝ | x + z < 1} :=
  measurableSet_lt (measurable_const.add measurable_id) measurable_const
private theorem measurable_M (x y : ℝ) : MeasurableSet {z : ℝ | x + z < 1 ∧ 1 ≤ y + z} :=
  (measurable_L x).inter (measurable_H y)

private theorem fiberPattern_measurable {V : Type*} [DecidableEq V]
    (C P Q U W : Finset V) (x y : ℝ) (k : ℕ) : MeasurableSet (fiberPattern C P Q U W x y k) :=
  (measurableSet_blockPattern U U (measurable_H x) (measurable_L x)).inter
    ((measurableSet_blockPattern P W (measurable_H x) (measurable_L x)).inter
      (measurableSet_blockSum (C\U) Q (measurable_M x y) (measurable_L y) (measurable_H y)
        (measurable_L y) k))

private theorem fiberPattern_hits {V : Type*} [DecidableEq V] {C P Q U W : Finset V}
    (hU : U ⊆ C) (hW : W ⊆ P) {x y : ℝ} (hxy : x ≤ y) (k : ℕ)
    {z : V → ℝ} (hz : z ∈ fiberPattern C P Q U W x y k) :
    blockHits C {r | 1 ≤ x + r} z = U ∧ blockHits P {r | 1 ≤ x + r} z = W ∧
    (blockHits (C\U) {r | 1 ≤ y + r} z).card + (blockHits Q {r | 1 ≤ y + r} z).card = k ∧
    blockHits U {r | 1 ≤ y + r} z = U := by
  classical
  let H : Set ℝ := {r | 1 ≤ x + r}
  let L : Set ℝ := {r | x + r < 1}
  let J : Set ℝ := {r | 1 ≤ y + r}
  let M : Set ℝ := {r | x + r < 1 ∧ 1 ≤ y + r}
  let N : Set ℝ := {r | y + r < 1}
  change z ∈ blockPattern U U H L ∩ (blockPattern P W H L ∩ blockSum (C\U) Q M N J N k) at hz
  obtain ⟨h₁, h₂, h₃⟩ := hz
  rw [blockSum, Set.mem_iUnion₂] at h₃
  obtain ⟨i, _, hi⟩ := h₃
  rw [Set.mem_iUnion₂] at hi
  obtain ⟨j, hj, hjz, hiz⟩ := hi
  have ha := allHits U H L h₁
  have hMN := membership_of_blockCount (B := N) hjz
  have hhit : blockHits C H z = U := by
    ext v
    simp only [blockHits, mem_filter]
    constructor
    · rintro ⟨hv, hx⟩
      by_contra hn
      rcases hMN v (mem_sdiff.mpr ⟨hv, hn⟩) with h | h
      · exact (not_lt_of_ge hx) h.1
      · change y + z v < 1 at h
        change 1 ≤ x + z v at hx
        linarith only [h, hx, hxy]
    · intro hv
      exact ⟨hU hv, ha v hv⟩
  have hJM : blockHits (C\U) J z = blockHits (C\U) M z := by
    ext v
    simp only [blockHits, mem_filter]
    refine and_congr_right fun hv => ⟨fun hy => ?_, fun h => h.2⟩
    rcases hMN v hv with h | h
    · exact h
    · exact ((not_lt_of_ge (show 1 ≤ y + z v from hy)) (show y + z v < 1 from h)).elim
  refine ⟨hhit, hits_of_blockPattern hW (disjoint_H_L x) h₂, ?_, ?_⟩
  · change (blockHits (C\U) J z).card + (blockHits Q J z).card = k
    rw [hJM, hits_card_of_blockCount (disjoint_M_N x y) hjz,
      hits_card_of_blockCount (disjoint_H_L y) hiz]
    exact (mem_filter.mp hj).2
  · change blockHits U J z = U
    ext v
    simp only [blockHits, mem_filter]
    refine ⟨And.left, fun hv => ⟨hv, ?_⟩⟩
    have hx := ha v hv
    change 1 ≤ x + z v at hx
    change 1 ≤ y + z v
    linarith only [hx, hxy]

private theorem fiberPattern_prob {V : Type*} [Fintype V] [DecidableEq V]
    (C P Q U W : Finset V) (hU : U ⊆ C) (hW : W ⊆ P)
    (hCP : Disjoint C P) (hCQ : Disjoint C Q) (hPQ : Disjoint P Q)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (hx1 : x < 1) (k : ℕ) :
    labelMeasure V (fiberPattern C P Q U W x y k) = ENNReal.ofReal
      (x ^ (U.card + W.card) * (1 - x) ^ (P.card - W.card + (C.card - U.card)) *
        convolutionMass (C.card - U.card) Q.card k ((y - x) / (1 - x)) y) := by
  let H : Set ℝ := {r | 1 ≤ x + r}
  let L : Set ℝ := {r | x + r < 1}
  let J : Set ℝ := {r | 1 ≤ y + r}
  let M : Set ℝ := {r | x + r < 1 ∧ 1 ≤ y + r}
  let N : Set ℝ := {r | y + r < 1}
  let p := (y - x) / (1 - x)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hx1.le)
  have hp1 : p ≤ 1 := (div_le_one (sub_pos.mpr hx1)).mpr (by linarith only [hy])
  have hy0 := hx.trans hxy
  have hxU : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx, hx1.le⟩
  have hyU : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy0, hy⟩
  have hmE : (1 - x) * p = y - x := by dsimp [p]; field_simp [(sub_pos.mpr hx1).ne']
  have hnE : (1 - x) * (1 - p) = 1 - y := by linarith only [hmE]
  have hC' : C\U ⊆ C := sdiff_subset
  have hDU : Disjoint U (C\U) := Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have hS : MeasurableSet (blockSum (C\U) Q M N J N k) :=
    measurableSet_blockSum _ _ (measurable_M x y) (measurable_L y) (measurable_H y) (measurable_L y)
      k
  have hPu := measurableSet_blockPattern P W (measurable_H x) (measurable_L x)
  have hUu := measurableSet_blockPattern U U (measurable_H x) (measurable_L x)
  have hpUse := uses_blockPattern P W H L
  have huUse := uses_blockPattern U U H L
  have hsUse := uses_blockSum (C\U) Q M N J N k
  have hA : Disjoint U (P ∪ ((C\U)∪Q)) := by
    rw [disjoint_union_right, disjoint_union_right]
    exact ⟨hCP.mono_left hU, hDU, hCQ.mono_left hU⟩
  have hB : Disjoint P ((C\U)∪Q) := by
    rw [disjoint_union_right]
    exact ⟨hCP.symm.mono_right hC', hPQ⟩
  change labelMeasure V (blockPattern U U H L ∩ (blockPattern P W H L ∩ blockSum (C\U) Q M N J N
    k)) = _
  rw [block_inter_prob hA hUu (hPu.inter hS) huUse (hpUse.inter hsUse),
    block_inter_prob hB hPu hS hpUse hsUse, prob_blockPattern (Subset.refl U), prob_blockPattern hW]
  rw [blockSum_prob (C\U) Q (hCQ.mono_left hC') (measurable_M x y) (measurable_L y)
    (measurable_H y) (measurable_L y) (disjoint_M_N x y) (disjoint_H_L y) k (1 - x) p y
    (sub_nonneg.mpr hx1.le) hp hp1 hy0 hy
    (hmE ▸ uniform_threshold_middle hx hy) (hnE ▸ uniform_threshold_miss y hyU)
    (uniform_threshold_hit y hyU) (uniform_threshold_miss y hyU)]
  change (uniformUnit H) ^ U.card * (uniformUnit L) ^ (U.card - U.card) * _ = _
  rw [show uniformUnit H = _ from uniform_threshold_hit x hxU,
    show uniformUnit L = _ from uniform_threshold_miss x hxU, card_sdiff_of_subset hU,
    Nat.sub_self, pow_zero, mul_one]
  rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hx _) (pow_nonneg (sub_nonneg.mpr hx1.le) _)),
    ENNReal.ofReal_mul (pow_nonneg hx _), ENNReal.ofReal_pow hx,
    ENNReal.ofReal_pow (sub_nonneg.mpr hx1.le)]
  rw [ENNReal.ofReal_mul (show 0 ≤ (1 - x) ^ (C.card - U.card) by positivity),
    ENNReal.ofReal_pow (sub_nonneg.mpr hx1.le)]
  simp only [pow_add, ← show p = (y - x) / (1 - x) from rfl, mul_assoc]

/-- The ordered erased-degree event at fixed endpoint labels. -/
def orderedFiber {V : Type*} [DecidableEq V] (S T : Finset V) (x y : ℝ) (a b : ℕ) :
    Set (V → ℝ) := {z | (blockHits S {r | 1 ≤ x + r} z).card = a ∧
      (blockHits T {r | 1 ≤ y + r} z).card = b}

/-- On every fiber in the rectangle from Lemma 3.3, the two erased degrees
have joint mass bounded below by an absolute constant times `(s+1)⁻²`. -/
theorem orderedFiber_bound : ∃ γ : ℝ, 0 < γ ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (S T : Finset V) (s a b : ℕ),
      S.card = s → T.card = s → 1 ≤ s → a ≤ b → b ≤ s → (a + b = s - 1 ∨ a + b = s) →
      ∀ x y : ℝ, (3 / 16 : ℝ) / (s : ℝ) ≤ x → (3 / 16 : ℝ) / (s : ℝ) ≤ y - x →
        (3 / 16 : ℝ) / (s : ℝ) ≤ 1 - y → |(s : ℝ) * x - a|+|(s : ℝ) * y - b| ≤ 2 →
      ENNReal.ofReal (γ / ((s + 1 : ℕ) : ℝ) ^ 2) ≤ labelMeasure V (orderedFiber S T x y a b) := by
  obtain ⟨γ₁, hγ₁, hbin⟩ := binomial_mass_near_mean (3 / 16) 2 (by norm_num)
  obtain ⟨γ₂, hγ₂, hconv⟩ := threshold_convolution_bound
  refine ⟨γ₁ * γ₂, mul_pos hγ₁ hγ₂, ?_⟩
  intro V _ _ S T s a b hS hT hs hab hb hsum x y hx hxy hy hdist
  classical
  let C := S ∩ T
  let P := S \ T
  let Q := T \ S
  have hSU : C ∪ P = S := by ext i; simp [C, P]
  have hTU : C ∪ Q = T := by ext i; simp [C, Q]; tauto
  have hCP : Disjoint C P := by
    rw [Finset.disjoint_left]; intro v hv hv'; exact (mem_sdiff.mp hv').2 (mem_inter.mp hv).2
  have hCQ : Disjoint C Q := by
    rw [Finset.disjoint_left]; intro v hv hv'; exact (mem_sdiff.mp hv').2 (mem_inter.mp hv).1
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]; intro v hv hv'; exact (mem_sdiff.mp hv).2 (mem_sdiff.mp hv').1
  have hCS : C.card + P.card = s := by rw [← card_union_of_disjoint hCP, hSU, hS]
  have hCT : C.card + Q.card = s := by rw [← card_union_of_disjoint hCQ, hTU, hT]
  have hPQcard : Q.card = s - C.card := by omega
  have hPcard : P.card = s - C.card := by omega
  obtain ⟨c, hca, hct, hcP, hnear, hMass⟩ := hypergeometric_mode C.card P.card a (by omega) (by
    omega)
  rw [hCS] at hnear hMass
  have hspos : (0 : ℝ) < s := by positivity
  have hδ : 0 < (3 / 16 : ℝ) / (s : ℝ) := by positivity
  have hx0 : 0 ≤ x := hδ.le.trans hx
  have hxy0 : x ≤ y := by linarith only [hδ, hxy]
  have hy1 : y ≤ 1 := by linarith only [hδ, hy]
  have hx1 : x < 1 := by linarith only [hδ, hxy, hy]
  let A := C.powersetCard c
  let B := P.powersetCard (a - c)
  let E (U W : Finset V) := fiberPattern C P Q U W x y (b - c)
  let F (U : Finset V) := ⋃ W ∈ B, E U W
  have hmem (U W : Finset V) (hu : U ∈ A) (hw : W ∈ B) {z : V → ℝ} (hz : z ∈ E U W) :=
    fiberPattern_hits (mem_powersetCard.mp hu).1 (mem_powersetCard.mp hw).1 hxy0 (b - c) hz
  have hsub : (⋃ U ∈ A, F U) ⊆ orderedFiber S T x y a b := by
    intro z hz
    obtain ⟨U, hu, hF⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨W, hw, hE⟩ := Set.mem_iUnion₂.mp hF
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hmem U W hu hw hE
    have hcW := (mem_powersetCard.mp hw).2
    have hcU := (mem_powersetCard.mp hu).2
    have hUC : U ⊆ C := (mem_powersetCard.mp hu).1
    have hDU : Disjoint U (C\U) := Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    have hUE : U ∪ (C\U) = C := by
      ext i
      by_cases hi : i ∈ U
      · simp [hi, hUC hi]
      · simp [hi]
    change (blockHits S {r | 1 ≤ x + r} z).card = a ∧ (blockHits T {r | 1 ≤ y + r} z).card = b
    constructor
    · rw [← hSU, hits_union, card_union_of_disjoint (hCP.mono (hits_mono _ _ _) (hits_mono _ _ _)),
      h₁, h₂]
      omega
    · rw [← hTU, hits_union, card_union_of_disjoint (hCQ.mono (hits_mono _ _ _) (hits_mono _ _ _)),
        ← hUE, hits_union, card_union_of_disjoint (hDU.mono (hits_mono _ _ _) (hits_mono _ _ _)),
          h₄]
      omega
  have hFm (U : Finset V) : MeasurableSet (F U) :=
    (finite_toSet B).measurableSet_biUnion fun W _ => fiberPattern_measurable C P Q U W x y (b - c)
  have hFd : (↑A : Set (Finset V)).PairwiseDisjoint F := by
    intro U hu U' hu' hne
    change Disjoint (F U) (F U')
    rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨W, hw, hE⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨W', hw', hE'⟩ := Set.mem_iUnion₂.mp hz'
    exact hne ((hmem U W hu hw hE).1.symm.trans (hmem U' W' hu' hw' hE').1)
  have hEd (U : Finset V) (hu : U ∈ A) : (↑B : Set (Finset V)).PairwiseDisjoint (E U) := by
    intro W hw W' hw' hne
    change Disjoint (E U W) (E U W')
    rw [Set.disjoint_left]
    intro z hz hz'
    exact hne ((hmem U W hu hw hz).2.1.symm.trans (hmem U W' hu hw' hz').2.1)
  let f := x ^ a * (1 - x) ^ (s - a)
  let g := convolutionMass (C.card - c) Q.card (b - c) ((y - x) / (1 - x)) y
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have hp (U W : Finset V) (hu : U ∈ A) (hw : W ∈ B) : labelMeasure V (E U W) = ENNReal.ofReal (f *
    g) := by
    have ⟨hU, hUc⟩ := mem_powersetCard.mp hu
    have ⟨hW, hWc⟩ := mem_powersetCard.mp hw
    change labelMeasure V (fiberPattern C P Q U W x y (b - c)) = _
    rw [fiberPattern_prob C P Q U W hU hW hCP hCQ hPQ hx0 hxy0 hy1 hx1,
      hUc, hWc, Nat.add_sub_of_le hca, show P.card - (a - c) + (C.card - c) = s - a by omega]
  have hFprob (U : Finset V) (hu : U ∈ A) : labelMeasure V (F U) =
      (B.card : ℝ≥0∞) * ENNReal.ofReal (f * g) := by
    change labelMeasure V (⋃ W ∈ B, E U W) = _
    rw [measure_biUnion_finset (hEd U hu) (fun W _ => fiberPattern_measurable C P Q U W x y (b -
      c)),
      sum_congr rfl (fun W hw => hp U W hu hw), sum_const, nsmul_eq_mul]
  have hprob : labelMeasure V (⋃ U ∈ A, F U) = ENNReal.ofReal ((hyperWeight C.card P.card a c : ℝ) *
    f * g) := by
    rw [measure_biUnion_finset hFd (fun U _ => hFm U), sum_congr rfl hFprob, sum_const,
      nsmul_eq_mul]
    change (C.powersetCard c).card * ((P.powersetCard (a - c)).card * ENNReal.ofReal (f * g)) = _
    rw [card_powersetCard, card_powersetCard, hyperWeight, Nat.cast_mul]
    conv_rhs =>
      simp only [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hbMass := hbin s a hs (hab.trans hb) x hx (by linarith only [hy, hxy, hδ])
    (by rw [abs_sub_comm]; linarith only [hdist, abs_nonneg ((s : ℝ) * y - b)])
  have hconv' := hconv s a b C.card c hs hab hb hsum (by omega) hca hct hnear x y hx hxy hy hdist
  rw [← hPQcard] at hconv'
  have hg : γ₂ / Real.sqrt ((s + 1 : ℕ) : ℝ) ≤ g := hconv'
  have hsp : (0 : ℝ) < (s + 1 : ℕ) := by positivity
  have hsq := Real.sq_sqrt hsp.le
  have hsq0 := (Real.sqrt_pos.2 hsp).ne'
  have hH : (s.choose a : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * (hyperWeight C.card P.card a c : ℝ) := by
    exact_mod_cast hMass
  have hHf := mul_le_mul_of_nonneg_right hH hf
  have hbMass' : γ₁ / Real.sqrt ((s + 1 : ℕ) : ℝ) ≤ (s.choose a : ℝ) * f := by
    unfold f
    rw [← mul_assoc]
    exact hbMass
  have hbLower : (γ₁ / Real.sqrt ((s + 1 : ℕ) : ℝ)) / ((s + 1 : ℕ) : ℝ) ≤
      (hyperWeight C.card P.card a c : ℝ) * f := by
    apply (div_le_iff₀ hsp).2
    exact hbMass'.trans (hHf.trans_eq (by ring))
  refine (le_trans (ENNReal.ofReal_le_ofReal ?_) (hprob ▸ measure_mono hsub))
  have hcProd := mul_le_mul hbLower hg (by positivity) (by positivity : 0 ≤ (hyperWeight C.card
    P.card a c : ℝ) * f)
  refine le_trans (le_of_eq ?_) hcProd
  field_simp [hsp.ne', hsq0]
  nlinarith only [hsq]

end IrregularRegular
