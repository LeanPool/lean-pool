/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3DriverOutputs
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch22PlainCompression
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch22Ratios
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Characterization of independent normal pairs

Álvarez, Becher and Carton (2019), Theorem 1. The coding and
finite-path estimates are explicit lemma-level premises. In particular
the converse lower bound must hold for accepting slice compressors,
not for arbitrary finite paths. The serial/mask ratio identification
is kept explicit.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology
open scoped ENNReal BigOperators

private theorem cursor_left_mono {a b : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b) :
    Monotone (fun t => (M.run x y t).left) := by
  apply monotone_nat_of_le_succ
  intro t
  change (M.run x y t).left ≤ (M.next x y (M.run x y t)).left
  cases ht : M.table (M.run x y t).state <;>
    simp [CompleteDriver.next,ht]

private theorem cursor_right_mono {a b : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b) :
    Monotone (fun t => (M.run x y t).right) := by
  apply monotone_nat_of_le_succ
  intro t
  change (M.run x y t).right ≤ (M.next x y (M.run x y t)).right
  cases ht : M.table (M.run x y t).state <;>
    simp [CompleteDriver.next,ht]

private theorem bounded_cursor_const (f : ℕ → ℕ) (hf : Monotone f) :
    ∀ B, (∀ t, f t ≤ B) → ∃ T, ∀ t ≥ T, f t = f T := by
  intro B
  induction B with
  | zero =>
      intro h
      exact ⟨0,fun t _ => by have h₀ := h 0; have ht := h t; omega⟩
  | succ B ih =>
      intro h
      by_cases he : ∃ T, f T = B+1
      · obtain ⟨T,hT⟩ := he
        refine ⟨T,fun t ht => ?_⟩
        have hm : f T ≤ f t := hf ht
        have hb := h t
        omega
      · apply ih
        intro t
        have hb := h t
        have hn : f t ≠ B+1 := fun e => he ⟨t,e⟩
        omega

/-- Nonproductive complete schedules eventually use only one tape. -/
theorem complete_starves {a b : ℕ} {Q : Type} (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (h : ¬ M.toSerial.Productive x y) :
    (∃ T, ∀ t ≥ T, (M.run x y t).left = (M.run x y T).left) ∨
      (∃ T, ∀ t ≥ T, (M.run x y t).right = (M.run x y T).right) := by
  classical
  by_cases hl : ∀ N, ∃ t, N ≤ (M.run x y t).left
  · by_cases hr : ∀ N, ∃ t, N ≤ (M.run x y t).right
    · exfalso
      apply h
      refine ⟨fun t => ?_,?_⟩
      · rw [CompleteDriver.toSerial_run]
        rfl
      · intro N
        obtain ⟨l,hle⟩ := hl N
        obtain ⟨r,hre⟩ := hr N
        exact ⟨max l r,M.run x y (max l r),CompleteDriver.toSerial_run M x y _,
          hle.trans (cursor_left_mono M x y (le_max_left _ _)),
          hre.trans (cursor_right_mono M x y (le_max_right _ _))⟩
    · obtain ⟨B,hB⟩ := not_forall.mp hr
      right
      exact bounded_cursor_const _ (cursor_right_mono M x y) B
        (fun t => Nat.le_of_lt (lt_of_not_ge (fun ht => hB ⟨t,ht⟩)))
  · obtain ⟨B,hB⟩ := not_forall.mp hl
    left
    exact bounded_cursor_const _ (cursor_left_mono M x y) B
      (fun t => Nat.le_of_lt (lt_of_not_ge (fun ht => hB ⟨t,ht⟩)))

private theorem right_stops_emission {a : ℕ} {Q : Type}
    (M : CompleteDriver a a Q) (x y : ℕ → Fin a) (T : ℕ)
    (h : ∀ t ≥ T, (M.run x y t).right = (M.run x y T).right) :
    (fun i => M.emission x y (T+i)) =
      (fun i => x ((M.run x y T).left+i)) := by
  funext i
  have hpos := M.run_consumption x y (T+i)
  have hbase := M.run_consumption x y T
  have hright := h (T+i) (Nat.le_add_right _ _)
  have hl : (M.run x y (T+i)).left = (M.run x y T).left+i := by omega
  cases ht : M.table (M.run x y (T+i)).state with
  | inl f =>
      change Sum.elim id id (M.readLabel x y (M.run x y (T+i))) = _
      simp [CompleteDriver.readLabel,ht,hl]
  | inr f =>
      have hn := h (T+i+1) (by omega)
      change (M.next x y (M.run x y (T+i))).right = _ at hn
      rw [CompleteDriver.next,ht] at hn
      change (M.run x y (T+i)).right+1 = (M.run x y T).right at hn
      omega

/-- A starving total copying emission is normal for normal
marginals, since a suffix is a suffix of the sole remaining tape. -/
theorem starving_emission_normal {a : ℕ} {Q : Type} (ha : 2 ≤ a)
    (M : CompleteDriver a a Q) (x y : ℕ → Fin a)
    (hx : IsNormal x) (hy : IsNormal y) (h : ¬ M.toSerial.Productive x y) :
    IsNormal (M.emission x y) := by
  have ha' : 0 < a := by omega
  rcases complete_starves M x y h with ⟨T,hT⟩ | ⟨T,hT⟩
  · have hs : ∀ t ≥ T, (M.exchange.run y x t).right = (M.exchange.run y x T).right := by
      intro t ht
      rw [CompleteDriver.exchange_run,CompleteDriver.exchange_run]
      exact hT t ht
    have he := right_stops_emission M.exchange y x T hs
    have hn := (Algthermo.selectorNormal_shift_iff ha' y
      ((M.exchange.run y x T).left)).mpr hy
    have hm : IsNormal (M.exchange.emission y x) :=
      (Algthermo.selectorNormal_shift_iff ha' _ T).mp (he.symm ▸ hn)
    rw [CompleteDriver.exchange_emission] at hm
    exact hm
  · have he := right_stops_emission M x y T hT
    have hn := (Algthermo.selectorNormal_shift_iff ha' x
      ((M.run x y T).left)).mpr hx
    exact (Algthermo.selectorNormal_shift_iff ha' _ T).mp (he.symm ▸ hn)

/-- On normal marginals the accepted-shuffler and total-copying
tests are equivalent, with starvation treated separately. -/
theorem totalEmissions_of_shuffles {a : ℕ} (ha : 2 ≤ a)
    (x y : ℕ → Fin a) (hx : IsNormal x) (hy : IsNormal y)
    (h : AllAcceptedShufflesNormal x y) : AllTotalEmissionsNormal x y := by
  classical
  intro q M
  by_cases hp : M.toSerial.Productive x y
  · exact h q (SerialTransducer.copying M) (SerialTransducer.copying_isShuffler M)
      (M.emission x y) (copying_computes_of_productive M x y hp)
  · exact starving_emission_normal ha M x y hx hy hp

/-- A strict local defect admits a slice-injective block compressor
in one orientation. This is the smoothing and prefix-code lemma
of the replacement proof of Theorem 1. -/
def ImbalanceCodingStatement : Prop :=
  ∀ a : ℕ, ∀ ha : 2 ≤ a, ∀ x y : ℕ → Fin a, IsNormal x → IsNormal y →
    ∀ q : ℕ, ∀ M : CompleteDriver a a (Fin q), ¬ M.LocalBalanced x y →
    ∃ d : ℕ, ∃ hd : 2 ≤ d, ∃ r : ℕ, ∃ C : SerialTransducer a a d (Fin r),
      C.SliceCompressor ∧
      ((C.Accepts x y ∧ C.normalizedRatio ha hd x y < 1) ∨
       (C.Accepts y x ∧ C.normalizedRatio ha hd y x < 1))

/-- The accepting-splice/counting lemma: every accepting serial
slice compressor has normalized ratio at least one on a locally
balanced pair. The quantified compressor may have a different
output alphabet. -/
def BalancedCodingStatement : Prop :=
  ∀ a : ℕ, ∀ ha : 2 ≤ a, ∀ x y : ℕ → Fin a, UniversalLocalBalance x y →
    ∀ d : ℕ, ∀ hd : 2 ≤ d, ∀ q : ℕ, ∀ C : SerialTransducer a a d (Fin q),
      C.SliceCompressor → C.Accepts x y → 1 ≤ C.normalizedRatio ha hd x y

/-- Finite path monitor law on disjoint r-transition blocks.
For a legal inverse path the conditional word probability is a^-r.
The same start weights work for every word and have total one.
This is the block-frequency lemma, not an independence assumption. -/
def AlignedPathLawStatement : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ x y : ℕ → Fin a, UniversalLocalBalance x y →
    ∀ q : ℕ, ∀ M : CompleteDriver a a (Fin q), ∀ r : ℕ, 0 < r →
    ∃ π : Fin q → ℝ, (∑ p, π p) = 1 ∧
      ∀ w : List (Fin a), w.length = r → ∀ p : Fin q,
      ∀ es, inverseTrace M.toSerial p w = some es →
        Tendsto (fun N : ℕ =>
          (((Finset.range N).filter (fun i =>
            (M.run x y (i*r)).state = p ∧
            prefixList (fun j => M.emission x y (i*r+j)) r = w)).card : ℝ) / (N : ℝ))
          atTop (𝓝 (π p * ((a : ℝ)^r)⁻¹))

/-- A local defect in a productive driver is exposed by keeping
one pre-read state, in the orientation of its scheduled tape. -/
def ProductiveSelectionDefectStatement : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ x y : ℕ → Fin a,
    ∀ q : ℕ, ∀ M : CompleteDriver a a (Fin q),
      M.toSerial.Productive x y → ¬ M.LocalBalanced x y →
      ∃ r : ℕ, ∃ C : SerialTransducer a a a (Fin r),
        C.IsObliviousSelector ∧ ∃ z : ℕ → Fin a, ¬ IsNormal z ∧
          (C.Computes x y z ∨ C.Computes y x z)

/-- One-input replay of the copying emission: if that emission is
normal then the original schedule is locally balanced. The proof
keeps only visits to a given pre-read state, using bounded counts
when that state's selected output is finite. -/
def EmissionBalanceStatement : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ x y : ℕ → Fin a,
    ∀ q : ℕ, ∀ M : CompleteDriver a a (Fin q),
      IsNormal (M.emission x y) → M.LocalBalanced x y

private theorem serialRho_le_ratio {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d)
    (x y : ℕ → Fin a) {q : ℕ} (C : SerialTransducer a a d (Fin q))
    (hC : C.SliceCompressor) (hacc : C.Accepts x y) :
    serialRhoCond ha ha x y ≤ C.normalizedRatio ha hd x y := by
  unfold serialRhoCond
  apply iInf_le_of_le d
  apply iInf_le_of_le hd
  apply iInf_le_of_le q
  apply iInf_le_of_le C
  apply iInf_le_of_le hC
  exact iInf_le _ hacc

/-- The common-alphabet compression characterization is assembled
from the two independent coding estimates. -/
theorem independent_iff_localBalance_of_coding
    (hserial : commonSerialRatioStatement) (hdefect : ImbalanceCodingStatement)
    (hbound : BalancedCodingStatement) {a : ℕ} (ha : 2 ≤ a)
    (x y : ℕ → Fin a) (hx : IsNormal x) (hy : IsNormal y) :
    FSIndependent x y ↔ UniversalLocalBalance x y := by
  have hrx := normal_rho_eq_one ha x hx
  have hry := normal_rho_eq_one ha y hy
  constructor
  · intro h q M
    by_contra hn
    obtain ⟨d,hd,r,C,hC,hshort⟩ := hdefect a ha x y hx hy q M hn
    rcases hshort with ⟨hacc,hlt⟩ | ⟨hacc,hlt⟩
    · have hle := serialRho_le_ratio ha hd x y C hC hacc
      rw [hserial a ha x y,h.1,hrx] at hle
      exact (not_lt_of_ge hle hlt)
    · have hle := serialRho_le_ratio ha hd y x C hC hacc
      rw [hserial a ha y x,h.2.1,hry] at hle
      exact (not_lt_of_ge hle hlt)
  · intro h
    have hl : 1 ≤ serialRhoCond ha ha x y := by
      unfold serialRhoCond
      exact le_iInf (fun d => le_iInf (fun hd => le_iInf (fun q =>
        le_iInf (fun C => le_iInf (fun hC => le_iInf (fun hacc =>
          hbound a ha x y h d hd q C hC hacc))))))
    have hr : 1 ≤ serialRhoCond ha ha y x := by
      unfold serialRhoCond
      exact le_iInf (fun d => le_iInf (fun hd => le_iInf (fun q =>
        le_iInf (fun C => le_iInf (fun hC => le_iInf (fun hacc =>
          hbound a ha y x (localBalance_exchange h) d hd q C hC hacc))))))
    rw [hserial a ha x y] at hl
    rw [hserial a ha y x] at hr
    have hxy : rhoCond x y = 1 := le_antisymm
      ((rhoCond_le_rho x y).trans hrx.le) hl
    have hyx : rhoCond y x = 1 := le_antisymm
      ((rhoCond_le_rho y x).trans hry.le) hr
    rw [FSIndependent,hrx,hry,hxy,hyx]
    simp

private theorem path_count_sum {a q : ℕ} (M : CompleteDriver a a (Fin q))
    (x y : ℕ → Fin a) (w : List (Fin a)) (N : ℕ) :
    (∑ p : Fin q, (((Finset.range N).filter (fun i =>
      (M.run x y (i*w.length)).state = p ∧
      prefixList (fun j => M.emission x y (i*w.length+j)) w.length = w)).card : ℝ)) =
        (stepBlockCount (M.emission x y) w w.length 0 N : ℝ) := by
  classical
  unfold stepBlockCount blockIndicator
  simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Nat.zero_add]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : prefixList (fun j => M.emission x y (i*w.length+j)) w.length = w
  · simp [h]
  · simp [h]

/-- The finite path law implies normality of all total copying
emissions, using the proved inverse-trace and aligned-count lemmas. -/
theorem totalEmissions_of_pathLaw (hlaw : AlignedPathLawStatement)
    {a : ℕ} (ha : 2 ≤ a) (x y : ℕ → Fin a) (h : UniversalLocalBalance x y) :
    AllTotalEmissionsNormal x y := by
  classical
  intro q M
  apply (alignedNormalStatement_holds a ha _).mpr
  intro w hw
  obtain ⟨π,hπ,hfreq⟩ := hlaw a ha x y h q M w.length hw
  have hEach (p : Fin q) : Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun i => (M.run x y (i*w.length)).state = p ∧
        prefixList (fun j => M.emission x y (i*w.length+j)) w.length = w)).card : ℝ) /
        (N : ℝ)) atTop (𝓝 (π p * ((a : ℝ)^w.length)⁻¹)) := by
    obtain ⟨es,he,_⟩ := finiteInverseTraceStatement_holds a ha q M p w
    exact hfreq w rfl p es he
  have hsum := tendsto_finsetSum Finset.univ (fun p _ => hEach p)
  rw [← Finset.sum_mul,hπ,one_mul] at hsum
  apply hsum.congr
  intro N
  rw [alignedCount_prefix_blocks _ w hw]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul,path_count_sum]

/-- The two orientations of selector normality exclude every
productive local defect. A starving driver is handled by replay
of its normal emitted suffix. -/
theorem localBalance_of_selections (hdet : ProductiveSelectionDefectStatement)
    (hreplay : EmissionBalanceStatement) {a : ℕ} (ha : 2 ≤ a)
    (x y : ℕ → Fin a) (hx : IsNormal x) (hy : IsNormal y)
    (h : AllSelectionsNormal x y ∧ AllSelectionsNormal y x) :
    UniversalLocalBalance x y := by
  classical
  intro q M
  by_cases hp : M.toSerial.Productive x y
  · by_contra hn
    obtain ⟨r,C,hC,z,hnz,hz⟩ := hdet a ha x y q M hp hn
    exact hnz (hz.elim (h.1 r C hC z) (h.2 r C hC z))
  · exact hreplay a ha x y q M (starving_emission_normal ha M x y hx hy hp)

/-- Theorem 1, with only the still-separate coding, path and
line-monitor lemmas as hypotheses. -/
theorem theoremOne_of_lemmas
    (hserial : commonSerialRatioStatement)
    (hstate : stateEdgeFairStatement)
    (hdefect : ImbalanceCodingStatement) (hbound : BalancedCodingStatement)
    (hpath : AlignedPathLawStatement)
    (hdet : ProductiveSelectionDefectStatement) (hreplay : EmissionBalanceStatement) :
    theoremOneStatement := by
  intro a ha x y hx hy
  have hlocal := independent_iff_localBalance_of_coding hserial hdefect hbound ha x y hx hy
  have hedge := universalEdgeFair_iff_localBalance ha ha x y
  have hst := (hstate a a ha ha x y).1
  have htotal : UniversalLocalBalance x y ↔ AllTotalEmissionsNormal x y :=
    ⟨totalEmissions_of_pathLaw hpath ha x y,
      fun h q M => hreplay a ha x y q M (h q M)⟩
  have hsel : AllTotalEmissionsNormal x y ↔
      AllSelectionsNormal x y ∧ AllSelectionsNormal y x :=
    ⟨fun h => ⟨selections_of_totalEmissions ha x y h,
      selections_of_totalEmissions ha y x (totalEmissions_exchange h)⟩,
      fun h => htotal.mp (localBalance_of_selections hdet hreplay ha x y hx hy h)⟩
  have hshuffle : AllTotalEmissionsNormal x y ↔ AllAcceptedShufflesNormal x y :=
    ⟨shuffles_of_totalEmissions ha x y,totalEmissions_of_shuffles ha x y hx hy⟩
  exact ⟨hlocal.trans (hedge.symm.trans hst.symm),hlocal.trans hedge.symm,hlocal,
    hlocal.trans (htotal.trans hsel),hlocal.trans (htotal.trans hshuffle),
    hlocal.trans htotal⟩


/-- The virtual copying emission is an ordinary infinite state-only
selection of a physical product schedule's copying emission. -/
def SelectionTransportStatement : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ x y z : ℕ → Fin a, ∀ q : ℕ,
    ∀ S : Agafonov.Selector (Fin a) (Fin q),
    S.InfiniteOutput y → S.Produces y z →
    ∀ r : ℕ, ∀ M : CompleteDriver a a (Fin r),
    ∃ d e : ℕ, ∃ D : CompleteDriver a a (Fin d),
      ∃ K : Agafonov.Selector (Fin a) (Fin e),
        K.InfiniteOutput (D.emission x y) ∧
        K.Produces (D.emission x y) (M.emission x z)

/-- Proposition 14, using the characterization and the product-schedule
transport. Infinite selection is sufficient; density is not required. -/
theorem propositionFourteen_of_lemmas
    (hcharacter : theoremOneStatement) (htransport : SelectionTransportStatement) :
    propositionFourteenStatement := by
  intro a ha x y hx hy hind q S z hi hp
  have hz := Agafonov.agafonov a ha q S y z hy hi hp
  have hall : AllTotalEmissionsNormal x y :=
    (hcharacter a ha x y hx hy).2.2.2.2.2.mp hind
  have htarget : AllTotalEmissionsNormal x z := by
    intro r M
    obtain ⟨d,e,D,K,hI,hP⟩ := htransport a ha x y z q S hi hp r M
    exact Agafonov.agafonov a ha e K (D.emission x y) (M.emission x z)
      (hall d D) hI hP
  exact ⟨hx,hz,(hcharacter a ha x z hx hz).2.2.2.2.2.mpr htarget⟩

end Agafonov.Becher.A3
