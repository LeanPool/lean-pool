/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierWitnessPadding
public import LeanPool.BeurlingHelson.FourierAppend

/-! # Termination bounds for mask-list states -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierListTermination
open MeasureTheory WeakVarianceCore WeakSelectionCore WeakMeasureCore StrongEntropySelector
open FourierMaskList FourierListCompression FourierWitnessPadding FourierAppend
    FourierJointSelector FourierMassDrop
open FourierMeasureTransfer FourierMeasureGates FourierReverseGates FourierHitCover
    RelativeSelector RelativeMeasureEntropy
open AdaptivePromotion FourierActualM10
open scoped BigOperators

/-- The number of possible levels, `⌊M / m8eta M⌋ + 1`. -/
def levelCap (M : ℝ) : ℕ:=⌊M/m8eta M⌋₊+1

/-- A good state: a good mask list with common witnesses and at most `R` rows at each level. -/
structure StateGood (ν : Measure ℝ) (base : ℝ → ℝ) (M c γ : ℝ) (R : ℕ)
    (L : List MaskRow) : Prop where
  masks : MaskListGood ν base M γ (m8eta M) L
  witnesses : CommonWitnessed ν M c L
  counts : ∀ j<levelCap M,levelCount L j≤R

/-- The integer in base `R + 1` whose digits are the level counts of `L`. -/
def listCode (M : ℝ) (R : ℕ) (L : List MaskRow) : ℕ :=
  encodedCount R (levelCap M) (levelCount L)

theorem state_empty (ν : Measure ℝ) (base : ℝ → ℝ) (M c γ : ℝ) (R : ℕ) :
    StateGood ν base M c γ R [] :=
  ⟨maskList_empty ν base M γ (m8eta M),common_witness_empty ν M c,by simp [levelCount]⟩

theorem level_count_sum (L : List MaskRow) (cap : ℕ) (hcap : ∀ e ∈ L, e.level < cap) :
    (∑ j∈Finset.range cap,levelCount L j)=L.length := by
  induction L with
  | nil => simp [levelCount]
  | cons e L ih =>
    have he : e.level<cap:=hcap _ (by simp)
    have hL : ∀ a∈L,a.level<cap:=fun a ha=>hcap a (by simp [ha])
    have heq (j : ℕ):levelCount (e::L) j=levelCount L j+(if e.level=j then 1 else 0):=by
      unfold levelCount
      rw [List.countP_cons]
      by_cases h:e.level=j <;> simp [h,add_comm]
    simp_rw [heq,Finset.sum_add_distrib]
    rw [ih hL]
    have hs : (∑ j∈Finset.range cap,if e.level=j then (1:ℕ) else 0)=1:=by
      simp [Finset.sum_ite_eq,he]
    rw [hs]
    simp

theorem state_length_bound (ν : Measure ℝ) (base : ℝ → ℝ) (M c γ : ℝ) (R : ℕ) (L : List MaskRow)
    (hL : StateGood ν base M c γ R L) : L.length≤levelCap M*R := by
  have hcap (e : MaskRow) (he : e∈L):e.level<levelCap M:=Nat.lt_succ_of_le (hL.masks.each e he).cap
  rw [←level_count_sum L (levelCap M) hcap]
  calc
    _≤∑ j∈Finset.range (levelCap M),R:=Finset.sum_le_sum
        (fun j hj=>hL.counts j (Finset.mem_range.mp hj))
    _=_:=by simp

theorem state_code_bound (ν : Measure ℝ) (base : ℝ → ℝ) (M c γ : ℝ) (R : ℕ) (L : List MaskRow)
    (hL : StateGood ν base M c γ R L) : listCode M R L+1≤(R+1)^(levelCap M) :=
  encodedCount_bound R (levelCap M) (levelCount L) hL.counts

theorem append_zero_count_progress (M : ℝ) (R : ℕ) (L : List MaskRow) (e : MaskRow)
    (he : e.level = 0) (hRoom : ∀ j < levelCap M, levelCount L j < R) :
    (∀ j<levelCap M,levelCount (L++[e]) j≤R) ∧ listCode M R L<listCode M R (L++[e]) := by
  have heq : compressAt L e=L++[e]:=by
    unfold compressAt retainAt
    rw [List.filter_eq_self.mpr (fun a _=>by simp [he])]
  rw [←heq]
  apply compressAt_count_mono L e R (levelCap M)
    (by rw [he];unfold levelCap;omega) (fun j hj=>(hRoom j hj).le)
  apply hRoom
  rw [he]
  unfold levelCap
  omega

section Append
variable {τ : Type} [Fintype τ] [DecidableEq τ]

omit [DecidableEq τ] in
theorem zero_row_witness (ν : Measure ℝ) (p : τ → ℝ) (s : τ → ℝ) (M c : ℝ)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hStrong : strongWeak ν p (fun t => χ (s t)) M ((c / M) ^ 2)) :
    RowWitness ν M c (⟨0,fun x=>‖witnessMean p s x‖^2⟩:MaskRow)
      (fun _ : Unit=>1) (fun _ : Unit=>p) (fun _ : Unit=>s) := by
  refine ⟨fun _=>by norm_num,by simp,(fun _=>hp),(fun _=>hp1),(fun _=>hStrong),?_,?_⟩
  · have h:=singleton_primitive_relative_zero ν (fun x=>‖witnessMean p s x‖^2) M
    simpa using h
  · funext x
    simp [primitiveMask,rmean,weightedMaskMean]

omit [DecidableEq τ] in
theorem append_witness_and_count (ν : Measure ℝ) (base : ℝ → ℝ) (M c γ : ℝ) (R : ℕ)
    (L : List MaskRow) (p : τ → ℝ) (s : τ → ℝ)
    (hL : StateGood ν base M c γ R L)
    (hRoom : ∀ j < levelCap M, levelCount L j < R)
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hStrong : strongWeak ν p (fun t => χ (s t)) M ((c / M) ^ 2))
    (hApp : MaskListGood ν base M γ (m8eta M) (L ++ [⟨0, fun x => ‖witnessMean p s x‖ ^ 2⟩])) :
    let e : MaskRow:=⟨0,fun x=>‖witnessMean p s x‖^2⟩
    StateGood ν base M c γ R (L++[e]) ∧ listCode M R L<listCode M R (L++[e]) := by
  let e : MaskRow:=⟨0,fun x=>‖witnessMean p s x‖^2⟩
  have hRow := zero_row_witness ν p s M c hp hp1 hStrong
  have hW := common_witness_append ν M c L e (fun _ : Unit=>1) (fun _ : Unit=>p) (fun _ : Unit=>s)
      hL.witnesses hRow
  obtain ⟨hCount,hMono⟩:=append_zero_count_progress M R L e rfl hRoom
  exact ⟨⟨hApp,hW,hCount⟩,hMono⟩

end Append

section Terminal
variable {H : Type} [Fintype H] [DecidableEq H] [Nonempty H]

/-- The append fraction `exp (-(jointC M (c/M) + jointD M (8K)) * M)`. -/
def appendFraction (M c : ℝ) (K : ℕ) : ℝ:=
  Real.exp (-(jointC M (c/M)+jointD M (8*(K:ℝ)))*M)

/-- The append capacity, the ceiling of `20 / appendFraction M c K`. -/
def appendCapacity (M c : ℝ) (K : ℕ) : ℕ:=⌈20/appendFraction M c K⌉₊

theorem appendCapacity_pos (M c : ℝ) (K : ℕ) : 0<appendCapacity M c K := by
  have h : 20/appendFraction M c K≤(appendCapacity M c K:ℝ):=Nat.le_ceil _
  have hp : 0<20/appendFraction M c K:=div_pos (by norm_num) (Real.exp_pos _)
  exact_mod_cast hp.trans_le h

theorem appendCapacity_size (M c : ℝ) (K : ℕ) : 20≤(appendCapacity M c K:ℝ)*appendFraction M c K :=
  (div_le_iff₀ (Real.exp_pos _)).mp (Nat.le_ceil _)

/-- There are `N` frequencies, each activating a gate in every row, pairwise separated by phase
defect above `2π`. -/
def SeparatedHitArray (ν : Measure ℝ) (θ : ℝ → ℂ) (q : ℝ → ℝ)
    (K : (L : List MaskRow) → Fin L.length → H → ℝ × ℝ → ℝ)
    (N : ℕ) (L : List MaskRow) : Prop :=
  ∃ s : Fin N→ℝ,
    (∀ t i,∃ k : H,1/100≤‖pairTest ν θ (s t) (K L i k)‖) ∧
    (∀ i j,i≠j→2*Real.pi<phaseDefect q (s i-s j))

omit [DecidableEq H] in
theorem complete_append_step (ν : Measure ℝ) [IsFiniteMeasure ν] (θ : ℝ → ℂ) (base : ℝ → ℝ)
    (q : ℝ → ℝ)
    (M c γ : ℝ) (R : ℕ) (L : List MaskRow)
    (K : Fin L.length → H → ℝ × ℝ → ℝ) (N : ℕ)
    (hN : 0 < N) (hSizeN : (20 : ℝ) ≤ (N : ℝ) * appendFraction M c (Fintype.card H))
    (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6) (hγ : γ ≤ 1 / 20) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hBaseM : Measurable base) (hBase : ∀ y, 0 ≤ base y ∧ base y ≤ 1)
    (hsup : ∀ v, ‖rawSignal ν θ base v‖ ≤ 2)
    (hq : Continuous q) (harg : ∀ y, rawSignal ν θ base y = (‖rawSignal ν θ base y‖ : ℂ) * phaseExp
        (q y))
    (hgood : ∀ y, 3 / 4 ≤ ‖rawSignal ν θ base y‖)
    (hL : StateGood ν base M c γ R L)
    (hRoom : ∀ j < levelCap M, levelCount L j < R)
    (hKm : ∀ i k, Measurable (K i k))
    (hKR : ∀ i k xy, |K i k xy| ≤ rowResidual M (L.get i) xy)
    (hHit : ∃ s : Fin N → ℝ, (∀ t i, ∃ k : H, 1 / 100 ≤ ‖pairTest ν θ (s t) (K i k)‖) ∧
      (∀ i j, i ≠ j → 2 * Real.pi < phaseDefect q (s i - s j))) :
    ∃ L' : List MaskRow,StateGood ν base M c γ R L' ∧ listCode M R L<listCode M R L' := by
  classical
  classical
  have hFin : Nonempty (Fin N):=⟨⟨0,hN⟩⟩
  let _ : Nonempty (Fin N):=hFin
  obtain ⟨s,hFail,hSep⟩:=hHit
  let S : Finset (Fin N):=Finset.univ
  have hS : S.Nonempty:=Finset.univ_nonempty
  have hSize : (20:ℝ)≤(S.card:ℝ)*Real.exp (-(jointC M (c/M)+jointD M (8*(Fintype.card H:ℝ)))*M):=by
    simp only [S,Finset.card_univ,Fintype.card_fin]
    exact hSizeN
  obtain ⟨T,hT,hsub,hT20,hStrong,hApp,hRaw⟩:=actual_level_zero_append ν θ base q M c γ (m8eta M)
    hM hc hc1 hγ hν hθm hθ hBaseM hBase hsup hq harg hgood L hL.masks K hKm hKR s S hS
    (fun t _ i=>hFail t i) (fun i _ j _ hij=>hSep i j hij) hSize
  let e : MaskRow:=⟨0,fun x=>‖witnessMean (uniformOn T) s x‖^2⟩
  have h := append_witness_and_count ν base M c γ R L (uniformOn T) s hL hRoom
    (uniformOn_nonneg _) (uniformOn_sum _ hT) hStrong hApp
  exact ⟨L++[e],h.1,h.2⟩

omit [DecidableEq H] in
theorem actual_terminal_mask_list (ν : Measure ℝ) [IsFiniteMeasure ν] (θ : ℝ → ℂ) (base : ℝ → ℝ)
    (q : ℝ → ℝ)
    (M c γ : ℝ) (R : ℕ) (K : (L : List MaskRow) → Fin L.length → H → ℝ × ℝ → ℝ)
    (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6) (hγ : γ ≤ 1 / 20) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hBaseM : Measurable base) (hBase : ∀ y, 0 ≤ base y ∧ base y ≤ 1)
    (hsup : ∀ v, ‖rawSignal ν θ base v‖ ≤ 2)
    (hq : Continuous q) (harg : ∀ y, rawSignal ν θ base y = (‖rawSignal ν θ base y‖ : ℂ) * phaseExp
        (q y))
    (hgood : ∀ y, 3 / 4 ≤ ‖rawSignal ν θ base y‖)
    (hR : compressionCapacity M c ≤ R)
    (hKm : ∀ L, StateGood ν base M c γ R L → ∀ i k, Measurable (K L i k))
    (hKR : ∀ L, StateGood ν base M c γ R L → ∀ i k xy, |K L i k xy| ≤ rowResidual M (L.get i) xy) :
    ∃ L : List MaskRow,StateGood ν base M c γ R L ∧ L.length≤levelCap M*R ∧
      ¬SeparatedHitArray ν θ q K (appendCapacity M c (Fintype.card H)) L := by
  classical
  classical
  let B := (R+1)^(levelCap M)
  let rem := fun L : List MaskRow=>B-listCode M R L
  let Done := fun L : List MaskRow=>StateGood ν base M c γ R L ∧ L.length≤levelCap M*R ∧
    ¬SeparatedHitArray ν θ q K (appendCapacity M c (Fintype.card H)) L
  have descend (L : List MaskRow) (hL : StateGood ν base M c γ R L) :
      Done L ∨ ∃ L',StateGood ν base M c γ R L' ∧ listCode M R L<listCode M R L' := by
    by_cases hFull:∃ j<levelCap M,R≤levelCount L j
    · obtain ⟨e,heG,hLG,hW,hC,hMono⟩:=complete_compression_step ν base M c γ L R hM hν hc hc1
          hBaseM hBase
        hL.masks hL.witnesses hR hFull hL.counts
      exact Or.inr ⟨compressAt L e,⟨hLG,hW,hC⟩,hMono⟩
    · by_cases hh:SeparatedHitArray ν θ q K (appendCapacity M c (Fintype.card H)) L
      · have hRoom : ∀ j<levelCap M,levelCount L j<R:=by
          intro j hj
          by_contra! hbad
          exact hFull ⟨j,hj,hbad⟩
        exact Or.inr (complete_append_step ν θ base q M c γ R L (K L)
            (appendCapacity M c (Fintype.card H))
          (appendCapacity_pos M c _) (appendCapacity_size M c _) hM hc hc1 hγ hν hθm hθ hBaseM hBase
          hsup hq harg hgood hL hRoom (hKm L hL) (hKR L hL) hh)
      · exact Or.inl ⟨hL,state_length_bound ν base M c γ R L hL,hh⟩
  have terminate (n : ℕ) (L : List MaskRow) (hL : StateGood ν base M c γ R L)
      (hn : rem L=n) : ∃ L',Done L' := by
    induction n using Nat.strong_induction_on generalizing L with
    | ind n ih =>
      rcases descend L hL with hDone|⟨L',hL',hMono⟩
      · exact ⟨L,hDone⟩
      · have hBound : listCode M R L'+1≤B:=state_code_bound ν base M c γ R L' hL'
        have hDec : rem L'<n:=by
          unfold rem at hn ⊢
          omega
        exact ih (rem L') hDec L' hL' rfl
  exact terminate (rem []) [] (state_empty ν base M c γ R) rfl

end Terminal

theorem appendFraction_antitone (M c : ℝ) (K T : ℕ)
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hKT : K ≤ T) :
    appendFraction M c T≤appendFraction M c K := by
  have hlog : Real.log (8*(K:ℝ))≤Real.log (8*(T:ℝ)) :=
    Real.log_le_log (by positivity : (0:ℝ)<8*(K:ℝ)) (by exact_mod_cast Nat.mul_le_mul_left 8 hKT)
  have hM0 : 0<M:=by linarith
  have hgap : 0<macroGap M:=by
    unfold macroGap
    have hlogM : 0<Real.log (2*M):=Real.log_pos (by linarith)
    positivity
  have hd : jointD M (8*(K:ℝ))≤jointD M (8*(T:ℝ)):=div_le_div_of_nonneg_right hlog hgap.le
  unfold appendFraction
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hd hM0.le]

theorem appendCapacity_dominates (M c : ℝ) (K T : ℕ) (hM : 1 ≤ M) (hK : 1 ≤ K) (hKT : K ≤ T) :
    20≤(appendCapacity M c T:ℝ)*appendFraction M c K :=
  (appendCapacity_size M c T).trans
      (mul_le_mul_of_nonneg_left (appendFraction_antitone M c K T hM hK hKT) (by positivity))

/-- `SeparatedHitArray` with a gate label type `H L` that depends on the mask list. -/
def DepSeparatedHitArray (ν : Measure ℝ) (θ : ℝ → ℂ) (q : ℝ → ℝ)
    (H : List MaskRow → Type)
    (K : (L : List MaskRow) → Fin L.length → H L → ℝ × ℝ → ℝ)
    (N : ℕ) (L : List MaskRow) : Prop :=
  ∃ s : Fin N→ℝ,
    (∀ t i,∃ k : H L,1/100≤‖pairTest ν θ (s t) (K L i k)‖) ∧
    (∀ i j,i≠j→2*Real.pi<phaseDefect q (s i-s j))

theorem actual_dependent_terminal_mask_list (ν : Measure ℝ) [IsFiniteMeasure ν] (θ : ℝ → ℂ)
    (base : ℝ → ℝ) (q : ℝ → ℝ)
    (M c γ : ℝ) (R Tcap : ℕ) (H : List MaskRow → Type)
    (fH : ∀ L, Fintype (H L)) (nH : ∀ L, Nonempty (H L))
    (K : (L : List MaskRow) → Fin L.length → H L → ℝ × ℝ → ℝ)
    (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6) (hγ : γ ≤ 1 / 20) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hBaseM : Measurable base) (hBase : ∀ y, 0 ≤ base y ∧ base y ≤ 1)
    (hsup : ∀ v, ‖rawSignal ν θ base v‖ ≤ 2)
    (hq : Continuous q) (harg : ∀ y, rawSignal ν θ base y = (‖rawSignal ν θ base y‖ : ℂ) * phaseExp
        (q y))
    (hgood : ∀ y, 3 / 4 ≤ ‖rawSignal ν θ base y‖)
    (hR : compressionCapacity M c ≤ R)
    (hCard : ∀ L, StateGood ν base M c γ R L → @Fintype.card (H L) (fH L) ≤ Tcap)
    (hKm : ∀ L, StateGood ν base M c γ R L → ∀ i k, Measurable (K L i k))
    (hKR : ∀ L, StateGood ν base M c γ R L → ∀ i k xy, |K L i k xy| ≤ rowResidual M (L.get i) xy) :
    ∃ L : List MaskRow,StateGood ν base M c γ R L ∧ L.length≤levelCap M*R ∧
      ¬DepSeparatedHitArray ν θ q H K (appendCapacity M c Tcap) L := by
  classical
  let B := (R+1)^(levelCap M)
  let rem := fun L : List MaskRow=>B-listCode M R L
  let Done := fun L : List MaskRow=>StateGood ν base M c γ R L ∧ L.length≤levelCap M*R ∧
    ¬DepSeparatedHitArray ν θ q H K (appendCapacity M c Tcap) L
  have descend (L : List MaskRow) (hL : StateGood ν base M c γ R L) :
      Done L ∨ ∃ L',StateGood ν base M c γ R L' ∧ listCode M R L<listCode M R L' := by
    by_cases hFull:∃ j<levelCap M,R≤levelCount L j
    · obtain ⟨e,heG,hLG,hW,hC,hMono⟩:=complete_compression_step ν base M c γ L R hM hν hc hc1
          hBaseM hBase
        hL.masks hL.witnesses hR hFull hL.counts
      exact Or.inr ⟨compressAt L e,⟨hLG,hW,hC⟩,hMono⟩
    · by_cases hh:DepSeparatedHitArray ν θ q H K (appendCapacity M c Tcap) L
      · have hRoom : ∀ j<levelCap M,levelCount L j<R:=by
          intro j hj
          by_contra! hbad
          exact hFull ⟨j,hj,hbad⟩
        let _ : Fintype (H L):=fH L
        let _ : Nonempty (H L):=nH L
        have hCpos : 1≤Fintype.card (H L):=Fintype.card_pos
        have hSize := appendCapacity_dominates M c (Fintype.card (H L)) Tcap hM hCpos (hCard L hL)
        exact Or.inr (complete_append_step ν θ base q M c γ R L (K L) (appendCapacity M c Tcap)
          (appendCapacity_pos M c _) hSize hM hc hc1 hγ hν hθm hθ hBaseM hBase
          hsup hq harg hgood hL hRoom (hKm L hL) (hKR L hL) hh)
      · exact Or.inl ⟨hL,state_length_bound ν base M c γ R L hL,hh⟩
  have terminate (n : ℕ) (L : List MaskRow) (hL : StateGood ν base M c γ R L)
      (hn : rem L=n) : ∃ L',Done L' := by
    induction n using Nat.strong_induction_on generalizing L with
    | ind n ih =>
      rcases descend L hL with hDone|⟨L',hL',hMono⟩
      · exact ⟨L,hDone⟩
      · have hBound : listCode M R L'+1≤B:=state_code_bound ν base M c γ R L' hL'
        have hDec : rem L'<n:=by
          unfold rem at hn ⊢
          omega
        exact ih (rem L') hDec L' hL' rfl
  exact terminate (rem []) [] (state_empty ν base M c γ R) rfl

end FourierListTermination

end
end FourierBank
