/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Interface.Ternary

public import LeanPool.C185WholeSquare.C185Interior.Uniform
public import LeanPool.C185WholeSquare.C185Interior.Collar

/-! The literal interior informative cells are exactly oriented trimmed
eight-collar labels plus an allowed start. No quotient identifies reversal
or removes recorded internal zeros. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Finset C185General C185Scan C185Native C185Changed C185Refill C185Square
open scoped NNReal Topology
namespace C185Interior

/-- An oriented ternary word of length at most eight, paired with its length. -/
abbrev ShortWord := Σ l : Fin 9, Cell l.val

/-- The short word has a nonzero first letter and a nonzero last letter. -/
def Ends (u : ShortWord) : Prop :=
  ∃ i j : Fin u.1.val, i.val=0 ∧ j.val+1=u.1.val ∧ u.2 i ≠ C185Ternary.blank ∧ u.2 j ≠
    C185Ternary.blank

/-- Short words with active endpoints whose eight-collared words are informative for `P`. -/
def Labels (P : Pair) :=
  {u : ShortWord // Ends u ∧ ¬ordinary P (radiusWord u.2 8)}

open scoped Classical in
/-- Finite enumeration of the labels with active endpoints and informative collars. -/
def labelsElements (P : Pair) : Finset (Labels P) :=
  (@Subtype.fintype ShortWord
    (fun u => Ends u ∧ ¬ordinary P (radiusWord u.2 8))
    (fun _ => inferInstance) inferInstance).elems

open scoped Classical in
theorem labelsElements_complete (P : Pair) (u : Labels P) : u ∈ labelsElements P :=
  (@Subtype.fintype ShortWord
    (fun v => Ends v ∧ ¬ordinary P (radiusWord v.2 8))
    (fun _ => inferInstance) inferInstance).complete u

instance labelsFintype (P : Pair) : Fintype (Labels P) :=
  Fintype.mk (labelsElements P) (labelsElements_complete P)

/-- Offsets at which the short word fits in `m` edges with eight edges available on each side. -/
abbrev Pos (m : ℕ) (u : ShortWord) := Fin (m+1-(16+u.1.val))

/-- Informative block marks with no active letter in either outer eight-edge strip. -/
abbrev Interior (P : Pair) (q : ℕ) := {i : Mark P q // ¬atBoundary P q i}

/-- Place the short word at edge offset `8 + t` and set all other letters to zero. -/
def place {m : ℕ} (u : ShortWord) (t : Pos m u) : Cell m := padAt (8+t.val) u.2

theorem positive_endpoints (u : ShortWord) (e : Ends u) : ∃ j,u.2 j≠0 := by
  obtain ⟨i,_,_,_,hi,_⟩ := e
  exact ⟨i,hi⟩

theorem placed_rare_and_rate (P : Pair) (M : submatch P) (u : ShortWord) (E : Ends u)
    {m d b : ℕ} (ha : 8 ≤ d) (hb : 8 ≤ b) (hf : d + u.1.val + b = m) :
    let y : Cell m := padAt d u.2
    let w := radiusWord u.2 8
    (¬ordinary P y ↔ ¬ordinary P w) ∧
      (¬ordinary P y → ∀ v : Bool, coeffAt P v y 4=coeffAt P v w 4) := by
  subst m
  intro y w
  have hz (v : Bool) := pad_eight_rare_iff u.2 (positive_endpoints u E) (P v).tail ha hb
  have f : lowBlank P y ↔ lowBlank P w := (hz true).1
  have Eq (h : lowBlank P y) (v : Bool) : coeffAt P v y 4=coeffAt P v w 4 :=
    (hz v).2 (fun j hj => (low_transfer P M v y j hj).symm.trans (h j hj))
  have K : (lowBlank P y ∧ coeffAt P true y 4≠coeffAt P false y 4) ↔
      (lowBlank P w ∧ coeffAt P true w 4≠coeffAt P false w 4) := by
    constructor
    · rintro ⟨h,n⟩
      exact ⟨f.mp h,by rwa [Eq h true,Eq h false] at n⟩
    · rintro ⟨h,n⟩
      have g := f.mpr h
      exact ⟨g,by rwa [Eq g true,Eq g false]⟩
  exact ⟨by simpa [ordinary],fun h=>Eq (Classical.not_not.mp h).1⟩

theorem pos_fits {m : ℕ} {u : ShortWord} (t : Pos m u) :
    8+t.val+u.1.val+8≤m := by
  have h := t.isLt
  omega

theorem place_rare_and_rate (P : Pair) (M : submatch P) (m : ℕ) (u : Labels P)
    (t : Pos m u.val) : (¬ordinary P (place u.val t)) ∧
      (∀ v : Bool, coeffAt P v (place u.val t) 4 = coeffAt P v (radiusWord u.val.2 8) 4) := by
  have fit := pos_fits t
  have eq := placed_rare_and_rate P M u.val u.property.1 (by omega : 8≤8+t.val)
    (by omega : 8≤m-(8+t.val+u.val.1.val)) (by omega :
      8+t.val+u.val.1.val+(m-(8+t.val+u.val.1.val))=m)
  have h := eq.1.mpr u.property.2
  exact ⟨h,eq.2 h⟩

theorem place_kept (P : Pair) (M : submatch P) (q : ℕ) (u : Labels P)
    (t : Pos (q - 1) u.val) :
    ¬atBoundary P q ⟨place u.val t,(place_rare_and_rate P M _ u t).1⟩ := by
  rintro ⟨j,hj,hn⟩
  have hj' := (mem_filter.mp hj).2
  have hh := pos_fits t
  apply hn
  exact padAt_outside u.val.2 j (by rcases hj' with l|r <;> omega)

/-- Turn a label and its placement into the corresponding interior informative mark. -/
def encode (P : Pair) (M : submatch P) (q : ℕ)
    (x : Σ u : Labels P, Pos (q - 1) u.val) : Interior P q :=
  ⟨⟨place x.1.val x.2,(place_rare_and_rate P M _ x.1 x.2).1⟩,
      place_kept P M q x.1 x.2⟩

theorem positive_in_interval {m L : ℕ} (u : Cell L) (d : ℕ) (i : Fin m)
    (hi : padAt d u i ≠ 0) : d ≤ i.val ∧ i.val < d+L := by
  by_contra! h
  exact hi (padAt_outside u i (by omega))

theorem padAt_interval_unique {m : ℕ} {u w : ShortWord} {a b : ℕ}
    (hu : Ends u) (hw : Ends w)
    (Ua : a + u.1.val ≤ m) (Wb : b + w.1.val ≤ m)
    (eq : (padAt a u.2 : Cell m) = padAt b w.2) :
    a=b ∧ u=w := by
  obtain ⟨i,j,hi,hj,ui,uj⟩ := hu
  obtain ⟨k,l,hk,hl,wk,wl⟩ := hw
  have rd {L : ℕ} (d : ℕ) (w' : Cell L) (h : d+L≤m) (t : Fin L) :
      (padAt d w' : Cell m) (eSlice d h t)=w' t := by
    have is := t.isLt
    rw [padAt_inside _ _ (by simp [eSlice]) (by simp [eSlice,is])]
    congr 1
    exact Fin.ext (by simp [eSlice])
  have ufirst : (padAt a u.2 : Cell m) (eSlice a Ua i)≠0 := (rd a u.2 Ua i) ▸ ui
  have ulast : (padAt a u.2 : Cell m) (eSlice a Ua j)≠0 := (rd a u.2 Ua j) ▸ uj
  have wfirst : (padAt b w.2 : Cell m) (eSlice b Wb k)≠0 := (rd b w.2 Wb k) ▸ wk
  have wlast : (padAt b w.2 : Cell m) (eSlice b Wb l)≠0 := (rd b w.2 Wb l) ▸ wl
  have fromu := positive_in_interval w.2 b _ (eq ▸ ufirst)
  have fromw := positive_in_interval u.2 a _ (eq.symm ▸ wfirst)
  have rightu := positive_in_interval w.2 b _ (eq ▸ ulast)
  have rightw := positive_in_interval u.2 a _ (eq.symm ▸ wlast)
  simp only [eSlice] at fromu fromw rightu rightw
  have eab : a=b := by omega
  have elen : u.1=w.1 := Fin.ext (by omega)
  refine ⟨eab,?_⟩
  subst b
  cases u with
  | mk U u =>
    cases w with
    | mk W w =>
      dsimp at elen
      subst W
      have e : u=w := by
        funext t
        simpa only [rd] using congrFun eq (eSlice a Ua t)
      subst w
      rfl

theorem encode_injective (P : Pair) (M : submatch P) (q : ℕ) :
    Function.Injective (encode P M q) := by
  rintro ⟨u,t⟩ ⟨w,s⟩ eq
  have e : (padAt (8+t.val) u.val.2 : Cell (q-1))=padAt (8+s.val) w.val.2 :=
    congrArg (fun x : Interior P q => x.val.val) eq
  have ft := pos_fits t
  have fs := pos_fits s
  have ⟨ab,uw⟩ := padAt_interval_unique u.property.1 w.property.1 (by omega) (by omega) e
  have eq₁ : u=w := Subtype.ext uw
  subst w
  have eq₂ : t=s := Fin.ext (by omega)
  subst s
  rfl

theorem all_zero_const (P : Pair) {m : ℕ} (y : Cell m) (z : ∀ j, y j = 0) :
    coeffAt P true y 0=1 := by
  let F := 𝓝[>] (0:ℝ)
  have H (w : Cell m) : Tendsto (fun s => cellMass m (P true).μ s w) F
      (𝓝 (coeffAt P true w 0)) := by
    simpa [F,coeffAt] using (leading_cell w (P true).tail 0 (by decide) (fun i hi => by omega))
  have h := tendsto_finsetSum univ (fun w (_:w∈univ) => H w)
  simp_rw [cell_normalized] at h
  have e := tendsto_nhds_unique h tendsto_const_nhds
  rw [sum_eq_single y] at e
  · exact e
  · intro w _ hw
    apply zero_constant_of_active_cell w _ (P true).tail
    by_contra! h0
    exact hw (funext (fun t => (h0 t).trans (z t).symm))
  · simp

/-- End-to-end canonical decomposition of an actual retained informative
block cell, using its extreme active indices and the B137 support theorem. -/
theorem encode_surjective (P : Pair) (M : submatch P) (q : ℕ) :
    Function.Surjective (encode P M q) := by
  classical
  intro x
  let y : Cell (q-1) := x.val.val
  have rare : lowBlank P y ∧ coeffAt P true y 4≠coeffAt P false y 4 := not_not.mp x.val.property
  have nz : ∃ j,y j≠0 := by
    by_contra! h
    exact one_ne_zero ((all_zero_const P y h).symm.trans (rare.1 0 (by decide)))
  let A := (univ : Finset (Fin (q-1))).filter fun j => y j≠0
  have nA : A.Nonempty := by obtain ⟨j,hj⟩ := nz; exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let i := A.min' nA
  let j := A.max' nA
  have hi := A.min'_mem nA
  have hj := A.max'_mem nA
  have hiy := (mem_filter.mp hi).2
  have hjy := (mem_filter.mp hj).2
  have ij : i.val≤j.val := A.min'_le j hj
  have span : ¬i.val+8≤j.val := fun g =>
    (sub_ne_zero.mpr rare.2) (distant_cells_same_fourth P M y hiy hjy g)
  have inner (t : Fin (q-1)) (hn : y t≠0) : 8≤t.val ∧ t.val+8<q-1 := by
    by_contra! H
    exact x.property ⟨t,mem_filter.mpr ⟨mem_univ _,by omega⟩,hn⟩
  have I := inner i hiy
  have J := inner j hjy
  let L := j.val+1-i.val
  have fit : i.val+L≤q-1 := by have := j.isLt; dsimp [L]; omega
  let u : ShortWord := ⟨⟨L,by dsimp [L];omega⟩,slice i.val fit y⟩
  have val : (padAt i.val u.2 : Cell (q-1))=y := by
    change (padAt i.val (slice i.val fit y) : Cell (q-1))=y
    funext t
    by_cases bet : i.val ≤ t.val ∧ t.val < i.val+L
    · rw [padAt_inside _ _ bet.1 bet.2]
      change y ⟨i.val+(t.val-i.val),by omega⟩=y t
      congr 1
      exact Fin.ext (show i.val+(t.val-i.val)=t.val by omega)
    · rw [padAt_outside _ _ (by omega)]
      by_contra h
      have ht : t∈A := mem_filter.mpr ⟨mem_univ _,Ne.symm h⟩
      have it : i.val≤t.val := A.min'_le t ht
      have tj : t.val≤j.val := A.le_max' t ht
      dsimp [L] at *
      omega
  have endu : Ends u := by
    dsimp [Ends,u]
    have lp : 0<L := by dsimp [L];omega
    refine ⟨⟨0,lp⟩,⟨L-1,by omega⟩,rfl,show L-1+1=L by omega,?_,?_⟩
    · exact hiy
    · change y ⟨i.val+(L-1),by omega⟩≠0
      have h : (⟨i.val+(L-1),by omega⟩:Fin (q-1))=j := Fin.ext (by dsimp [L];omega)
      rwa [h]
  have padCert := placed_rare_and_rate P M u endu I.1
    (by dsimp [u,L]; omega : 8≤q-1-(i.val+u.1.val))
    (by dsimp [u]; omega : i.val+u.1.val+(q-1-(i.val+u.1.val))=q-1)
  let U : Labels P := ⟨u,endu,padCert.1.mp (by rw [val];exact x.val.property)⟩
  let t : Pos (q-1) U.val := ⟨i.val-8,by dsimp [U,u,L];omega⟩
  refine ⟨⟨U,t⟩,Subtype.ext (Subtype.ext ?_)⟩
  change (padAt (8+(i.val-8)) u.2 : Cell (q-1))=y
  rwa [show 8+(i.val-8)=i.val by omega]

/-- The bijection between interior marks and pairs of a trimmed label and its placement. -/
def dictionary (P : Pair) (M : submatch P) (q : ℕ) :
    (Σ u : Labels P, Pos (q-1) u.val) ≃ Interior P q :=
  Equiv.ofBijective (encode P M q) ⟨encode_injective P M q,encode_surjective P M q⟩

end C185Interior
