/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierMaskList

/-! # Compression of mask lists at a full level -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierListCompression
open MeasureTheory FourierMaskList FourierSmoothSelfCharge FourierAdaptiveCompression
    FourierActualM10
open FourierMeasureSelfCharge WeakSelectionCore WeakVarianceCore WeakMeasureCore
    StrongEntropySelector
open RelativeSelector RelativeMeasureEntropy FourierMeasureTransfer AdaptivePromotion
open scoped BigOperators
variable {τ ι : Type*} [Fintype τ] [Fintype ι]

/-- The potential increment per level, `1 / (100000 M)`. -/
def m8eta (M : ℝ) : ℝ:=1/(100000*M)
/-- The parameter `c^2 / M^3`. -/
def m8theta (M c : ℝ) : ℝ:=c^2/M^3
/-- The compression fraction `exp (-(8192 M / m8theta M c) * log ((M + m8eta M) / m8eta M))`. -/
def compressionFrac (M c : ℝ) : ℝ:=
  Real.exp (-(8192*M/m8theta M c)*Real.log ((M+m8eta M)/(m8eta M)))

/-- The uniform average of the masks indexed by the selected set `T` of rows at level `old`. -/
def selectedMask (L : List MaskRow) (old : ℕ) (T : Finset (LevelIndex L old)) : ℝ→ℝ :=
  rmean (uniformOn T) (fun i=>(L.get i.val).mask)

/-- The number of whole level increments by which the selected average's root potential exceeds
level `old`. -/
def selectedJump (L : List MaskRow) (old : ℕ) (T : Finset (LevelIndex L old))
    (ν : Measure ℝ) (M : ℝ) : ℕ :=
  ⌊(rootPotential ν (selectedMask L old T)-(old:ℝ)*m8eta M)/(m8eta M)⌋₊

/-- The row with the averaged mask and level raised from `old` by `selectedJump`. -/
def selectedRow (L : List MaskRow) (old : ℕ) (T : Finset (LevelIndex L old))
    (ν : Measure ℝ) (M : ℝ) : MaskRow :=
  ⟨old+selectedJump L old T ν M, selectedMask L old T⟩

theorem actual_list_compression (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℝ)
    (M c γ : ℝ) (L : List MaskRow) (old R : ℕ)
    (p : LevelIndex L old → τ → ℝ) (q : LevelIndex L old → τ → ι → ℝ)
        (s : LevelIndex L old → τ → ι → ℝ)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6)
    (hUm : Measurable U) (hUb : ∀ x, 0 ≤ U x ∧ U x ≤ 1)
    (hL : MaskListGood ν U M γ (m8eta M) L)
    (hsize : (20 : ℝ) ≤ (levelCount L old : ℝ) * compressionFrac M c)
    (hCounts : ∀ j < ⌊M / m8eta M⌋₊ + 1, levelCount L j ≤ R)
    (hRoom : ∀ j, old < j → j < ⌊M / m8eta M⌋₊ + 1 → levelCount L j < R)
    (hp : ∀ j t, 0 ≤ p j t) (hp1 : ∀ j, ∑ t, p j t = 1)
    (hq : ∀ j t i, 0 ≤ q j t i) (hq1 : ∀ j t, ∑ i, q j t i = 1)
    (hStrong : ∀ j t, strongWeak ν (q j t) (fun i => χ (s j t i)) M ((c / M) ^ 2))
    (hOld : ∀ j, relWeakComplex ν (p j) (fun t x => ‖witnessMean (q j t) (s j t) x‖ ^ 2) M
      (m8theta M c * (old : ℝ) * m8eta M))
    (hMasks : ∀ j, primitiveMask (p j) (q j) (s j) = (L.get j.val).mask) :
    ∃ T : Finset (LevelIndex L old),T.Nonempty ∧ 20≤T.card ∧
      compressionFrac M c≤(T.card:ℝ)/(levelCount L old:ℝ) ∧
      let e:=selectedRow L old T ν M
      let P:=joint (uniformOn T) p
      let Q:=fun jt:LevelIndex L old×τ=>q jt.1 jt.2
      let Z:=fun jt:LevelIndex L old×τ=>s jt.1 jt.2
      old<e.level ∧
      MaskGood ν U M γ (m8eta M) e ∧
      MaskListGood ν U M γ (m8eta M) (compressAt L e) ∧
      (∀ j<⌊M/m8eta M⌋₊+1,levelCount (compressAt L e) j≤R) ∧
      encodedCount R (⌊M/m8eta M⌋₊+1) (levelCount L)<
        encodedCount R (⌊M/m8eta M⌋₊+1) (levelCount (compressAt L e)) ∧
      primitiveMask P Q Z=e.mask ∧
      relWeakComplex ν P (fun jt x=>‖witnessMean (Q jt) (Z jt) x‖^2) M
          (m8theta M c*(e.level:ℝ)*m8eta M) ∧
      strongWeak ν (flatWeights P Q) (fun sti=>χ (flatShifts Z sti)) M (3*c^2/M^2) := by
  classical
  let A:=LevelIndex L old
  let η:=m8eta M
  let θ:=m8theta M c
  have hm : 0<M:=by linarith
  have hη : 0<η:=by unfold η m8eta;positivity
  have hθ : 0<θ:=by unfold θ m8theta;positivity
  have hnon : 0<Fintype.card A:=by
    by_contra! h
    have hzero : Fintype.card A=0:=by omega
    have hcount : levelCount L old=0:=(levelIndex_card L old).symm.trans hzero
    rw [hcount,Nat.cast_zero,zero_mul] at hsize
    linarith
  let _ : Nonempty A:=Fintype.card_pos_iff.mp hnon
  let w : A→ℝ→ℝ:=fun i=>(L.get i.val).mask
  let Rw : A→ℝ×ℝ→ℝ:=fun i=>rowResidual M (L.get i.val)
  have hrow (i : A) : MaskGood ν U M γ η (L.get i.val):=hL.each _ (List.get_mem _ _)
  have hwm (i : A) : Measurable (w i):=(hrow i).cont.measurable
  have hwb (i : A) (x : ℝ):0≤w i x ∧ w i x≤1:=(hrow i).bounds x
  have hR (i : A):Continuous (Rw i) ∧ (∀ xy,0≤Rw i xy ∧ Rw i xy≤1):=
    maskResidual_properties M (L.get i.val) hm (hrow i).cont (hrow i).bounds
  have hself (i : A) : rootNovelty ν (Rw i) (fun x=>Real.sqrt (w i x))≤1/10000:=(hrow i).self
  have hnew (i j : A) (hij : i<j):1/1000≤rootNovelty ν (Rw i) (fun x=>Real.sqrt (w j x)):=
    hL.novelty.rel_get_of_lt hij
  have hpot (i : A):(old:ℝ)*η≤rootPotential ν (w i):=by
    have h:((L.get i.val).level:ℝ)*η≤rootPotential ν (w i):=(hrow i).potential
    rw [i.property] at h
    exact h
  have hsize' : (20:ℝ)≤((Finset.univ : Finset A).card:ℝ)*Real.exp
      (-(8192*M/θ)*Real.log ((M+η)/η)):=by
    rw [Finset.card_univ,show Fintype.card A=levelCount L old from levelIndex_card L old]
    exact hsize
  obtain ⟨T,hT,hTsub,hT20,hk,hKcap,hKpot,hNew,hfrac⟩:=same_level_adaptive_promotion ν w Rw
      Finset.univ
    Finset.univ_nonempty M θ old hm hθ hν hwm hwb (fun t=>(hR t).1.measurable) (fun t=>(hR t).2)
    hself hnew hpot hsize'
  let W:=selectedMask L old T
  let k:=selectedJump L old T ν M
  let e:=selectedRow L old T ν M
  let P:=joint (uniformOn T) p
  let Q:=fun jt:A×τ=>q jt.1 jt.2
  let Z:=fun jt:A×τ=>s jt.1 jt.2
  have hkjump:1≤k:=hk
  have hCapNat : old+k≤⌊M/η⌋₊:=hKcap
  have hpotNew : ((old+k:ℕ):ℝ)*η≤rootPotential ν W:=hKpot
  have hWm : Measurable W:=rmean_measurable (uniformOn T) w hwm
  have hWb (x : ℝ):0≤W x ∧ W x≤1:=rmean_bounds (uniformOn T) w (uniformOn_nonneg _)
      (uniformOn_sum _ hT) hwb x
  have hcapReal : ((old+k:ℕ):ℝ)*η≤M:=hpotNew.trans (rootPotential_bounds ν W M hν hWm hWb).2
  have hNew' : relWeakComplex ν (uniformOn T) (fun j=>primitiveMask (p j) (q j) (s j)) M
      (θ*(k:ℝ)*η):=by
    have hh : (fun j=>primitiveMask (p j) (q j) (s j))=w:=funext hMasks
    rw [hh]
    exact hNew
  obtain ⟨hrel,hmean,hstrong,hweak,hroot⟩:=actual_adaptive_witness_promotion ν (uniformOn T) p q s
      M c η old k hm hν hc.le hη.le
    hcapReal (uniformOn_nonneg _) (uniformOn_sum _ hT) hp hp1 hq hq1 hStrong hOld hNew'
  have heMean : primitiveMask P Q Z=W:=by
    have hh : (fun j=>primitiveMask (p j) (q j) (s j))=w:=funext hMasks
    change primitiveMask P Q Z = rmean (uniformOn T) (fun j=>primitiveMask (p j) (q j) (s j))
        at hmean
    rw [hh] at hmean
    exact hmean
  have hP (jt : A×τ):0≤P jt:=mul_nonneg (uniformOn_nonneg _ _) (hp _ _)
  have hP1 : ∑ jt,P jt=1:=by
      simp [P,joint,Fintype.sum_prod_type,←Finset.mul_sum,hp1,uniformOn_sum _ hT]
  have hrel' : relWeakComplex ν P (fun jt x=>‖witnessMean (Q jt) (Z jt) x‖^2) M
      ((c^2/M^3)*(((old+k:ℕ):ℝ)*η)) := by
    rw [←mul_assoc]
    exact hrel
  have hh:=adaptive_smooth_mask_invariant ν P Q Z M c (((old+k:ℕ):ℝ)*η) hM hν hc.le hc1
    (by positivity) hcapReal hP hP1 (fun jt=>hq jt.1 jt.2) (fun jt=>hq1 jt.1 jt.2)
        (fun jt=>hStrong jt.1 jt.2) hrel'
  rw [heMean] at hh
  obtain ⟨hWc,hWbounds,hW0,hWmean,hWstrong,hWweak,hRc,hRb,hWself⟩:=hh
  have hdrop : γ≤massDrop ν U W:=compressed_row_drop ν U M γ η L hL T hT (fun i:A=>i.val) hUm hUb
  have heGood : MaskGood ν U M γ η e:=⟨hWc,hWbounds,hW0,hpotNew,hWself.le,hdrop,hCapNat⟩
  have hjump : old<e.level:=by change old<old+k;omega
  have hlist:=compressAt_preserves ν U M γ η hm L hL e heGood old hjump T hT (fun i:A=>i.val)
    (fun i _=>i.property) rfl
  have htarget : e.level<⌊M/η⌋₊+1:=by change old+k<_;omega
  obtain ⟨hcount',hmono⟩:=compressAt_count_mono L e R (⌊M/η⌋₊+1) htarget hCounts
      (hRoom _ hjump htarget)
  have hfrac' : compressionFrac M c≤(T.card:ℝ)/(levelCount L old:ℝ):=by
    unfold compressionFrac
    change Real.exp (-(8192*M/θ)*Real.log ((M+1/(100000*M))/(1/(100000*M))))≤_
    simpa only [Finset.card_univ,show Fintype.card A=levelCount L old from levelIndex_card L old]
        using hfrac
  exact ⟨T,hT,hT20,hfrac',hjump,heGood,hlist,hcount',hmono,heMean,hrel,hstrong⟩

/-- The compression capacity, the ceiling of `20 / compressionFrac M c`. -/
def compressionCapacity (M c : ℝ) : ℕ:=⌈20/compressionFrac M c⌉₊

theorem compression_capacity_positive (M c : ℝ) : 0<compressionCapacity M c := by
  have h : (20/compressionFrac M c:ℝ)≤compressionCapacity M c:=Nat.le_ceil _
  have hp : 0<20/compressionFrac M c:=div_pos (by norm_num) (Real.exp_pos _)
  exact_mod_cast hp.trans_le h

theorem full_level_size (M c : ℝ) (L : List MaskRow) (j R : ℕ)
    (hR : compressionCapacity M c ≤ R) (hFull : R ≤ levelCount L j) :
    (20:ℝ)≤(levelCount L j:ℝ)*compressionFrac M c := by
  have hp : 0<compressionFrac M c:=Real.exp_pos _
  have hC : 20/compressionFrac M c≤(compressionCapacity M c:ℝ):=Nat.le_ceil _
  have h1 : (compressionCapacity M c:ℝ)≤(R:ℝ):=by exact_mod_cast hR
  have h2 : (R:ℝ)≤(levelCount L j:ℝ):=by exact_mod_cast hFull
  exact (div_le_iff₀ hp).1 (hC.trans (h1.trans h2))

theorem highest_full_level (L : List MaskRow) (R Lmax : ℕ)
    (hFull : ∃ j < Lmax, R ≤ levelCount L j)
    (hBound : ∀ j < Lmax, levelCount L j ≤ R) :
    ∃ j<Lmax,levelCount L j=R ∧ ∀ i, j < i → i < Lmax → levelCount L i < R := by
  let S:=(Finset.range Lmax).filter (fun j=>R≤levelCount L j)
  obtain ⟨j,hj,hF⟩:=hFull
  have hjS : j∈S:=by simp [S,hj,hF]
  have hS : S.Nonempty:=⟨j,hjS⟩
  let k:=S.max' hS
  have hk : k∈S:=Finset.max'_mem _ _
  have hk' : k<Lmax ∧ R≤levelCount L k:=by simpa [S] using hk
  refine ⟨k,hk'.1,le_antisymm (hBound k hk'.1) hk'.2,?_⟩
  intro i hki hi
  by_contra! hbad
  have hiS : i∈S:=by simp [S,hi,hbad]
  exact (not_lt_of_ge (Finset.le_max' S i hiS)) hki

theorem safe_compression_level (M c : ℝ) (L : List MaskRow) (R : ℕ)
    (hR : compressionCapacity M c ≤ R)
    (hFull : ∃ j < ⌊M / m8eta M⌋₊ + 1, R ≤ levelCount L j)
    (hCount : ∀ j < ⌊M / m8eta M⌋₊ + 1, levelCount L j ≤ R) :
    ∃ j<⌊M/m8eta M⌋₊+1,levelCount L j=R ∧
      (20:ℝ)≤(levelCount L j:ℝ)*compressionFrac M c ∧
      ∀ i, j < i → i < ⌊M/m8eta M⌋₊ + 1 → levelCount L i < R := by
  obtain ⟨j,hj,hFull',hRoom⟩:=highest_full_level L R _ hFull hCount
  exact ⟨j,hj,hFull',full_level_size M c L j R hR hFull'.ge,hRoom⟩

end FourierListCompression

end
end FourierBank
