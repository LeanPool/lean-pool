/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Construction
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Exhaustive radix enumeration and rational tests

Álvarez, Becher and Carton, *Finite-state independence and normal sequences*
(2019), Definition 15 and Algorithm 5.22. These lemmas establish coverage
of the specified executable enumeration and correctness of its integer
tests, independently of the probability estimates.
-/

@[expose] public section



namespace Agafonov.Becher.A3

/-- A low digit and a bounded high digit fit in their product radix. -/
private theorem joinRadix_lt {u v B C : ℕ} (hu : u < B) (hv : v < C) :
    u + B * v < B * C := by
  calc
    u + B*v < B+B*v := Nat.add_lt_add_right hu _
    _ = B*(v+1) := by ring
    _ ≤ B*C := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hv)

private theorem joinRadix_div {u v B : ℕ} (hB : 0 < B) (hu : u < B) :
    (u + B*v)/B = v := by
  rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hu, Nat.zero_add]

/-- Every prescribed sequence of finitely many digits occurs below
the corresponding radix power. Base one is allowed. -/
private theorem radix_digits (b : ℕ) (hb : 0 < b) (n : ℕ)
    (f : ℕ → Fin b) :
    ∃ c < b^n, ∀ i < n, (c/b^i)%b = (f i).val := by
  induction n generalizing f with
  | zero =>
      exact ⟨0, by simp, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
      obtain ⟨d,hd,he⟩ := ih (fun i => f (i+1))
      let c := (f 0).val + b*d
      refine ⟨c, ?_, ?_⟩
      · change (f 0).val + b*d < b^(n+1)
        rw [Nat.pow_succ']
        exact joinRadix_lt (f 0).isLt hd
      · intro i hi
        cases i with
        | zero =>
            change (((f 0).val+b*d)/b^0)%b = (f 0).val
            rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (f 0).isLt]
        | succ i =>
            have hc : c/b = d := joinRadix_div hb (f 0).isLt
            change (c/b^(i+1))%b = (f (i+1)).val
            rw [Nat.pow_succ',← Nat.div_div_eq_div_mul,hc]
            exact he i (by omega)

/-- The digit at any position below n is unaffected by adding a
multiple of b^n. -/
private theorem radix_low (b : ℕ) (hb : 0 < b) (n k u v : ℕ)
    (hk : k < n) :
    ((u+b^n*v)/b^k)%b = (u/b^k)%b := by
  have hn : n = k+1+(n-(k+1)) := by omega
  have hp : b^n = b^k * (b * b^(n-(k+1))) := by
    calc
      b^n = b^(k+1+(n-(k+1))) := congrArg (fun t => b^t) hn
      _ = _ := by rw [Nat.pow_add,Nat.pow_succ,Nat.mul_assoc]
  rw [hp,Nat.mul_assoc,Nat.add_mul_div_left _ _ (Nat.pow_pos hb)]
  rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]

/-- Prescribe digits at injectively indexed positions without
requiring the indexing set to fill all positions. -/
private theorem radix_indexed {I : Type} (b n : ℕ) (hb : 0 < b)
    (idx : I → ℕ) (hinj : Function.Injective idx) (hr : ∀ i, idx i < n)
    (f : I → Fin b) :
    ∃ c < b^n, ∀ i, (c/b^(idx i))%b = (f i).val := by
  classical
  let g : ℕ → Fin b := fun k =>
    if h : ∃ i, idx i = k then f (Classical.choose h) else ⟨0,hb⟩
  obtain ⟨c,hc,he⟩ := radix_digits b hb n g
  refine ⟨c,hc,fun i => ?_⟩
  rw [he (idx i) (hr i)]
  have h : ∃ j, idx j = idx i := ⟨i,rfl⟩
  have hg : g (idx i) = f i := by
    change (if h : ∃ j, idx j = idx i then f (Classical.choose h) else ⟨0,hb⟩) = f i
    rw [dite_eq_left h,hinj (Classical.choose_spec h)]
  rw [hg]

private def transitionIndex (a q : ℕ) (p : Fin (q + 1) × Fin a) : ℕ :=
  (q+1)*a-1-(p.1.val*a+p.2.val)

private theorem transitionIndex_in_range (a q : ℕ) (p : Fin (q + 1) × Fin a) :
    transitionIndex a q p < (q+1)*a := by
  have h : p.1.val*a+p.2.val < (q+1)*a := by
    have hmul := Nat.mul_le_mul_right a (Nat.succ_le_of_lt p.1.isLt)
    rw [Nat.succ_mul] at hmul
    omega
  unfold transitionIndex
  omega

private theorem transitionIndex_injective (a q : ℕ) (ha : 0 < a) :
    Function.Injective (transitionIndex a q) := by
  intro p r he
  have hp : p.1.val*a+p.2.val < (q+1)*a := by
    have h := Nat.mul_le_mul_right a (Nat.succ_le_of_lt p.1.isLt)
    rw [Nat.succ_mul] at h
    omega
  have hr : r.1.val*a+r.2.val < (q+1)*a := by
    have h := Nat.mul_le_mul_right a (Nat.succ_le_of_lt r.1.isLt)
    rw [Nat.succ_mul] at h
    omega
  unfold transitionIndex at he
  have heq : p.1.val*a+p.2.val = r.1.val*a+r.2.val := by omega
  have divEq (z : Fin (q+1) × Fin a) : (z.1.val*a+z.2.val)/a = z.1.val := by
    rw [Nat.mul_comm z.1.val a,Nat.mul_add_div ha,Nat.div_eq_of_lt z.2.isLt,Nat.add_zero]
  have modEq (z : Fin (q+1) × Fin a) : (z.1.val*a+z.2.val)%a = z.2.val := by
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt z.2.isLt]
  apply Prod.ext
  · apply Fin.ext
    exact (divEq p).symm.trans ((congrArg (fun n => n/a) heq).trans (divEq r))
  · apply Fin.ext
    exact (modEq p).symm.trans ((congrArg (fun n => n%a) heq).trans (modEq r))

private theorem driver_fields_eq {a b : ℕ} {Q : Type}
    (M N : CompleteDriver a b Q)
    (hs : M.start = N.start) (ht : M.table = N.table) : M = N := by
  cases M
  cases N
  cases hs
  cases ht
  rfl

/-- Definition 15 and Algorithm 5.22: every complete driver is represented by a code in its own
positive-state-count enumeration group. -/
theorem decodeDriver_surjective (a q : ℕ) (ha : 0 < a)
    (M : CompleteDriver a a (Fin (q + 1))) :
    ∃ c < codeGroupSize a q, decodeDriver a q c = M := by
  classical
  let B := (q+1)^((q+1)*a)
  let C := 2^(q+1)
  let f : Fin (q+1) × Fin a → Fin (q+1) :=
    fun p => (M.table p.1).elim (fun g => g p.2) (fun g => g p.2)
  let bit : Fin (q+1) → Fin 2 := fun p => if M.leftSide p then 0 else 1
  obtain ⟨u,hu,hud⟩ := radix_indexed (q+1) ((q+1)*a) (Nat.succ_pos q)
    (transitionIndex a q) (transitionIndex_injective a q ha)
    (transitionIndex_in_range a q) f
  obtain ⟨v,hv,hvd⟩ := radix_indexed 2 (q+1) (by decide)
    (fun p : Fin (q+1) => q-p.val)
    (by
      intro p r h
      change q - p.val = q - r.val at h
      apply Fin.ext
      have hp := p.isLt
      have hr := r.isLt
      omega)
    (fun p => by have hp := p.isLt; omega) bit
  let c := u+B*(v+C*M.start.val)
  have hB : 0 < B := Nat.pow_pos (Nat.succ_pos q)
  have hC : 0 < C := Nat.pow_pos (by decide)
  have hhi : v+C*M.start.val < C*(q+1) := joinRadix_lt hv M.start.isLt
  have hcB : c/B = v+C*M.start.val := joinRadix_div hB hu
  have hcBC : c/(C*B) = M.start.val := by
    rw [Nat.mul_comm C B,← Nat.div_div_eq_div_mul,hcB]
    exact joinRadix_div hC hv
  have htable (p : Fin (q+1)) (z : Fin a) :
      digit (q+1) (Nat.succ_pos q) c
        ((q+1)*a-1-(p.val*a+z.val)) = f (p,z) := by
    apply Fin.ext
    change (c/(q+1)^(transitionIndex a q (p,z)))%(q+1) = (f (p,z)).val
    change ((u+(q+1)^((q+1)*a)*(v+C*M.start.val))/
      (q+1)^(transitionIndex a q (p,z)))%(q+1) = _
    rw [radix_low (q+1) (Nat.succ_pos q) ((q+1)*a)
      (transitionIndex a q (p,z)) u (v+C*M.start.val) (transitionIndex_in_range a q (p,z))]
    exact hud (p,z)
  have hside (p : Fin (q+1)) : (c/B/2^(q-p.val))%2 = (bit p).val := by
    rw [hcB]
    change ((v+2^(q+1)*M.start.val)/2^(q-p.val))%2 = _
    rw [radix_low 2 (by decide) (q+1) (q-p.val) v M.start.val (by omega)]
    exact hvd p
  refine ⟨c, ?_, driver_fields_eq _ _ ?_ ?_⟩
  · change u+B*(v+C*M.start.val) < (q+1)*C*B
    calc
      _ < B*(C*(q+1)) := joinRadix_lt hu hhi
      _ = _ := by ring
  · apply Fin.ext
    change ((c/(C*B))/((q+1)^0))%(q+1) = M.start.val
    rw [hcBC,pow_zero,Nat.div_one,Nat.mod_eq_of_lt M.start.isLt]
  · funext p
    change (if (c/B/2^(q-p.val))%2=0 then
      Sum.inl (fun z : Fin a => digit (q+1) (Nat.succ_pos q) c
        ((q+1)*a-1-(p.val*a+z.val))) else
      Sum.inr (fun z : Fin a => digit (q+1) (Nat.succ_pos q) c
        ((q+1)*a-1-(p.val*a+z.val)))) = M.table p
    rw [hside]
    cases ht : M.table p with
    | inl g =>
        have hb : bit p = 0 := by simp [bit,CompleteDriver.leftSide,ht]
        rw [hb]
        change Sum.inl (fun z : Fin a => digit (q+1) (Nat.succ_pos q) c
          ((q+1)*a-1-(p.val*a+z.val))) = Sum.inl g
        apply congrArg Sum.inl
        funext z
        have hf : f (p,z) = g z := by simp [f,ht]
        exact (htable p z).trans hf
    | inr g =>
        have hb : bit p = 1 := by simp [bit,CompleteDriver.leftSide,ht]
        rw [hb]
        change Sum.inr (fun z : Fin a => digit (q+1) (Nat.succ_pos q) c
          ((q+1)*a-1-(p.val*a+z.val))) = Sum.inr g
        apply congrArg Sum.inr
        funext z
        have hf : f (p,z) = g z := by simp [f,ht]
        exact (htable p z).trans hf

private theorem group_pos (a q : ℕ) : 0 < codeGroupSize a q := by
  unfold codeGroupSize
  positivity

/-- There is a zero-based index locating any bounded group code.
The index itself pays for every preceding group, so its successor
provides sufficient search fuel. -/
private theorem locateCode_covers (a q : ℕ) :
    ∀ s c, c < codeGroupSize a (s+q) →
      ∃ i, q ≤ i ∧ ∀ fuel, q < fuel →
        locateCode a fuel s i = (s+q,c) := by
  induction q with
  | zero =>
      intro s c hc
      refine ⟨c,Nat.zero_le _,?_⟩
      intro fuel hf
      cases fuel with
      | zero => omega
      | succ fuel =>
          have hc' : c < codeGroupSize a s := hc
          simp [locateCode,hc']
  | succ q ih =>
      intro s c hc
      have hidx : s+1+q = s+(q+1) := by omega
      obtain ⟨i,hi,hall⟩ := ih (s+1) c (by rw [hidx]; exact hc)
      let B := codeGroupSize a s
      have hB : 0 < B := group_pos a s
      refine ⟨B+i,by omega,?_⟩
      intro fuel hf
      cases fuel with
      | zero => omega
      | succ fuel =>
          change (if B+i < B then (s,B+i)
            else locateCode a fuel (s+1) (B+i-B)) = (s+(q+1),c)
          rw [ite_eq_right (by omega : ¬ B+i < B),Nat.add_sub_cancel_left,
            hall fuel (by omega),hidx]

/-- Definition 15 and Algorithm 5.22: the specified enumeration, not an arbitrary enumeration of
finite
machines, covers every complete common-alphabet driver. -/
theorem enumerationStatement_holds : enumerationStatement := by
  intro a ha q M
  obtain ⟨c,hc,hM⟩ := decodeDriver_surjective a q (by omega) M
  obtain ⟨i,hi,hloc⟩ := locateCode_covers a q 0 c (by simpa only [Nat.zero_add] using hc)
  have hloc' : locateCode a (i+1) 0 i = (q,c) := by
    rw [hloc (i+1) (by omega),Nat.zero_add]
  refine ⟨i,?_⟩
  unfold enumerateDriver
  rw [hloc']
  exact congrArg (fun N : CompleteDriver a a (Fin (q+1)) => (⟨q,N⟩ :
    Σ q : ℕ, CompleteDriver a a (Fin (q+1)))) hM

/-- Algorithm 5.22: the finite radix words exhaust all words of the prescribed length. -/
theorem codedWord_surjective (a : ℕ) (ha : 0 < a) (u : List (Fin a)) :
    ∃ c < a^u.length, codedWord a ha u.length c = u := by
  obtain ⟨c,hc,hd⟩ := radix_indexed a u.length ha
    (fun i : Fin u.length => i.val) Fin.val_injective
    (fun i => i.isLt) (fun i => u[i.val])
  refine ⟨c,hc,?_⟩
  unfold codedWord prefixList
  apply List.ext_getElem
  · simp
  · intro i hi hu
    rw [List.getElem_ofFn]
    apply Fin.ext
    exact hd ⟨i,hu⟩

/-- Definition 15: the two natural inequalities in the implementation clear positive
denominators of the real absolute-deviation test. -/
theorem rationalTest_iff (a H l r O : ℕ) (ha : 0 < a) :
    rationalTest a H l r O = true ↔
      |(O : ℝ) - (H : ℝ)/(a : ℝ)^r| < ((a : ℝ)^l)⁻¹*(H : ℝ) := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hr : 0 < (a : ℝ)^r := pow_pos haR _
  have hl : 0 < (a : ℝ)^l := pow_pos haR _
  unfold rationalTest
  rw [decide_eq_true_eq,abs_lt]
  have hE : ((a : ℝ)^(r+l)) = (a : ℝ)^r*(a : ℝ)^l := pow_add _ _ _
  have hcast :
      (a^(r+l)*O < H*a^l+H*a^r ∧ H*a^l < a^(r+l)*O+H*a^r) ↔
      ((a : ℝ)^(r+l)*(O : ℝ) < (H : ℝ)*(a : ℝ)^l+(H : ℝ)*(a : ℝ)^r ∧
       (H : ℝ)*(a : ℝ)^l < (a : ℝ)^(r+l)*(O : ℝ)+(H : ℝ)*(a : ℝ)^r) := by
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  rw [hcast,hE]
  have hprod : 0 < (a : ℝ)^r*(a : ℝ)^l := mul_pos hr hl
  have hcancelR : ((H : ℝ)/(a : ℝ)^r)*((a : ℝ)^r*(a : ℝ)^l) =
      (H : ℝ)*(a : ℝ)^l := by
    field_simp [ne_of_gt hr]
  have hcancelL : (((a : ℝ)^l)⁻¹*(H : ℝ))*((a : ℝ)^r*(a : ℝ)^l) =
      (H : ℝ)*(a : ℝ)^r := by
    field_simp [ne_of_gt hl]
  constructor
  · rintro ⟨hup,hlo⟩
    constructor
    · refine lt_of_mul_lt_mul_right ?_ hprod.le
      rw [neg_mul,hcancelL,sub_mul,hcancelR]
      nlinarith only [hlo]
    · refine lt_of_mul_lt_mul_right ?_ hprod.le
      rw [sub_mul,hcancelR,hcancelL]
      nlinarith only [hup]
  · rintro ⟨hlo,hup⟩
    have hlo' := mul_lt_mul_of_pos_right hlo hprod
    have hup' := mul_lt_mul_of_pos_right hup hprod
    rw [neg_mul,hcancelL,sub_mul,hcancelR] at hlo'
    rw [sub_mul,hcancelR,hcancelL] at hup'
    exact ⟨by nlinarith only [hup'],by nlinarith only [hlo']⟩

/-- Definition 15 and Algorithm 5.22: the implemented rational test is exactly the good event, with
all nonempty patterns up to the prescribed length. -/
theorem rationalGoodSpecStatement_holds : rationalGoodSpecStatement := by
  intro a ha _ha s x y
  let H := a^s
  let l := s/4
  change (List.range H).all (fun i =>
    (List.range l).all (fun j =>
      (List.range (a^(j+1))).all (fun c => rationalTest a H l (j+1)
        (containedCount (codedWord a ha (j+1) c)
          ((enumerateDriver a i).2.emissionPrefix x y H))))) = true ↔
    (∀ i : ℕ, i < H → ∀ u : List (Fin a), 0 < u.length → u.length ≤ l →
      |(containedCount u ((enumerateDriver a i).2.emissionPrefix x y H) : ℝ) -
        (H : ℝ)/(a : ℝ)^u.length| < ((a : ℝ)^l)⁻¹*(H : ℝ))
  simp only [List.all_eq_true,List.mem_range]
  constructor
  · intro ht i hi u hu hul
    obtain ⟨c,hc,hword⟩ := codedWord_surjective a ha u
    have hj : u.length-1 < l := by omega
    have he : u.length-1+1 = u.length := by omega
    have h := ht i hi (u.length-1) hj
    rw [he] at h
    have hc' := h c hc
    rw [hword] at hc'
    exact (rationalTest_iff a H l u.length _ ha).mp hc'
  · intro hg i hi j hj c _hc
    let u := codedWord a ha (j+1) c
    have hlen : u.length = j+1 := codedWord_length a ha _ _
    have h := hg i hi u (by omega) (by omega)
    rw [hlen] at h
    exact (rationalTest_iff a H l (j+1) _ ha).mpr h

end Agafonov.Becher.A3
