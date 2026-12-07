/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformIndexEncoding
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.ComplexityStatement
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring

/-!
# Heap labels for L-uniform Boolean formulas

Holzer (2002), Theorem 8. The labels describe the formula tree,
not its evaluation on input data. The root has address one,
the left child of p is 2*p and the right child is 2*p+1.
A negation has only a left child. All nonexistent nodes have
label zero, including descendants of leaves and address zero.
-/

@[expose] public section



namespace Agafonov.Holzer

/-- The ordered children in the frozen formula grammar (Holzer, Theorem 8). -/
def holzerFormulaChild {n : ℕ} :
    HolzerFormula n → Bool → Option (HolzerFormula n)
  | .neg f,false => some f
  | .conj f _,false => some f
  | .conj _ g,true => some g
  | .disj f _,false => some f
  | .disj _ g,true => some g
  | _,_ => none

/-- Every existing child has strictly smaller formula depth. -/
theorem holzerFormulaChild_depth {n : ℕ} (F G : HolzerFormula n)
    (b : Bool) (h : holzerFormulaChild F b = some G) :
    G.depth+1 ≤ F.depth := by
  cases F <;> cases b <;> simp_all [holzerFormulaChild,HolzerFormula.depth]

/-- Follow the binary heap address by stripping its low bit.
The parent is computed first, so no traversal of siblings is needed. -/
def holzerFormulaAt {n : ℕ} (F : HolzerFormula n) (p : ℕ) :
    Option (HolzerFormula n) :=
  if p=0 then none
  else if p=1 then some F
  else (holzerFormulaAt F (p/2)).bind
    (fun G => holzerFormulaChild G (decide (p%2=1)))
termination_by p
decreasing_by omega

/-- Address zero is absent (Holzer, Theorem 8). -/
theorem holzerFormulaAt_zero {n : ℕ} (F : HolzerFormula n) :
    holzerFormulaAt F 0 = none := by
  rw [holzerFormulaAt]; simp

/-- The root is the supplied formula itself. -/
theorem holzerFormulaAt_one {n : ℕ} (F : HolzerFormula n) :
    holzerFormulaAt F 1 = some F := by
  rw [holzerFormulaAt]; simp

/-- A nonroot node is the specified child of its parent. -/
theorem holzerFormulaAt_step {n : ℕ} (F : HolzerFormula n) (p : ℕ)
    (h : 2 ≤ p) :
    holzerFormulaAt F p =
      (holzerFormulaAt F (p/2)).bind
        (fun G => holzerFormulaChild G (decide (p%2=1))) := by
  rw [holzerFormulaAt]
  simp only [ite_eq_right (show p≠0 by omega),ite_eq_right (show p≠1 by omega)]

/-- Left heap addresses have exactly the ordinary left-child semantics. -/
theorem holzerFormulaAt_left {n : ℕ} (F : HolzerFormula n) (p : ℕ)
    (hp : 0 < p) :
    holzerFormulaAt F (2*p) =
      (holzerFormulaAt F p).bind (fun G => holzerFormulaChild G false) := by
  rw [holzerFormulaAt_step F (2*p) (by omega)]
  have hd : (2*p)/2=p := by omega
  have hm : ¬ ((2*p)%2=1) := by omega
  simp only [hd,hm,decide_false]

/-- Right heap addresses have exactly the ordinary right-child semantics. -/
theorem holzerFormulaAt_right {n : ℕ} (F : HolzerFormula n) (p : ℕ)
    (hp : 0 < p) :
    holzerFormulaAt F (2*p+1) =
      (holzerFormulaAt F p).bind (fun G => holzerFormulaChild G true) := by
  rw [holzerFormulaAt_step F (2*p+1) (by omega)]
  have hd : (2*p+1)/2=p := by omega
  have hm : (2*p+1)%2=1 := by omega
  simp only [hd,hm,decide_true]

/-- The label codes of present nodes: false, true, negation,
conjunction, disjunction, and the zero-based variable index. -/
def holzerFormulaRootLabel {n : ℕ} : HolzerFormula n → ℕ
  | .const false => 1
  | .const true => 2
  | .neg _ => 3
  | .conj _ _ => 4
  | .disj _ _ => 5
  | .var i => 6+i.val

/-- The absent code is distinct from every present label. -/
theorem holzerFormulaRootLabel_pos {n : ℕ} (F : HolzerFormula n) :
    0<holzerFormulaRootLabel F := by
  cases F with
  | const b => cases b <;> simp [holzerFormulaRootLabel]
  | var i => change 0<6+i.val; omega
  | neg _ => simp [holzerFormulaRootLabel]
  | conj _ _ => simp [holzerFormulaRootLabel]
  | disj _ _ => simp [holzerFormulaRootLabel]

/-- Present label values are bounded linearly in the input length. -/
theorem holzerFormulaRootLabel_bound {n : ℕ} (F : HolzerFormula n) :
    holzerFormulaRootLabel F≤n+5 := by
  cases F with
  | const b =>
      cases b with
      | false => change 1≤n+5; omega
      | true => change 2≤n+5; omega
  | var i =>
      have hi := i.isLt
      change 6+i.val≤n+5
      omega
  | neg _ => change 3≤n+5; omega
  | conj _ _ => change 4≤n+5; omega
  | disj _ _ => change 5≤n+5; omega

/-- Convert an optional subtree to its numerical label. -/
def holzerFormulaOptionLabel {n : ℕ} : Option (HolzerFormula n) → ℕ
  | none => 0
  | some F => holzerFormulaRootLabel F

/-- Total canonical heap labelling, including absent addresses.
Only structure is labelled; no word or Boolean assignment is read. -/
def holzerFormulaLabel {n : ℕ} (F : HolzerFormula n) (p : ℕ) : ℕ :=
  holzerFormulaOptionLabel (holzerFormulaAt F p)

/-- Zero is precisely the absent label. -/
theorem holzerFormulaLabel_zero_iff {n : ℕ} (F : HolzerFormula n) (p : ℕ) :
    holzerFormulaLabel F p=0 ↔ holzerFormulaAt F p=none := by
  unfold holzerFormulaLabel
  cases holzerFormulaAt F p with
  | none => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | some G =>
      exact ⟨fun h => (Nat.ne_of_gt (holzerFormulaRootLabel_pos G) h).elim,
        fun h => (Option.some_ne_none G h).elim⟩

/-- Uniform numerical output bound, valid even at nonexistent addresses. -/
theorem holzerFormulaLabel_bound {n : ℕ} (F : HolzerFormula n) (p : ℕ) :
    holzerFormulaLabel F p≤n+5 := by
  unfold holzerFormulaLabel
  cases holzerFormulaAt F p with
  | none => exact Nat.zero_le _
  | some G => exact holzerFormulaRootLabel_bound G

/-- The address-depth invariant: an existing subtree at p has
enough remaining depth for a complete binary tree below p.
The stronger weighted inequality makes the parent induction exact. -/
theorem holzerFormulaAt_weight {n : ℕ} (F : HolzerFormula n) (p : ℕ) :
    ∀ G : HolzerFormula n, holzerFormulaAt F p=some G →
      (p+1)*2^G.depth≤2^(F.depth+1) := by
  refine Nat.strong_induction_on p ?_
  intro p ih G hG
  by_cases hz : p=0
  · subst p
    rw [holzerFormulaAt_zero] at hG
    cases hG
  by_cases ho : p=1
  · subst p
    rw [holzerFormulaAt_one] at hG
    have he := Option.some.inj hG
    subst G
    rw [pow_succ]
    exact le_of_eq (Nat.mul_comm _ _)
  have hp : 2≤p := by omega
  rw [holzerFormulaAt_step F p hp] at hG
  obtain ⟨Q,hQ,hchild⟩ := Option.bind_eq_some_iff.mp hG
  have hpar := ih (p/2) (by omega) Q hQ
  have hd := holzerFormulaChild_depth Q G _ hchild
  have hp' : p+1≤2*(p/2+1) := by omega
  calc
    (p+1)*2^G.depth ≤ (2*(p/2+1))*2^G.depth :=
      Nat.mul_le_mul_right _ hp'
    _ = (p/2+1)*2^(G.depth+1) := by rw [pow_succ]; ring
    _ ≤ (p/2+1)*2^Q.depth :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd)
    _ ≤ 2^(F.depth+1) := hpar

/-- All present nodes fit strictly below the full binary heap bound. -/
theorem holzerFormulaLabel_address {n : ℕ} (F : HolzerFormula n) (p : ℕ)
    (h : holzerFormulaLabel F p ≠ 0) : p<2^(F.depth+1) := by
  have hn : holzerFormulaAt F p≠none :=
    fun he => h ((holzerFormulaLabel_zero_iff F p).mpr he)
  obtain ⟨G,he⟩ := Option.ne_none_iff_exists'.mp hn
  have hw := holzerFormulaAt_weight F p G he
  have hpos : 1≤(2:ℕ)^G.depth := Nat.pow_pos (by decide)
  have hm := Nat.mul_le_mul_left (p+1) hpos
  rw [Nat.mul_one] at hm
  exact Nat.lt_of_succ_le (hm.trans hw)

/-- A logarithmic-depth family has polynomially bounded heap addresses,
including the empty-input case (Holzer, Theorem 8). -/
theorem holzerFormulaLabel_polynomial_address
    (F : (n : ℕ) → HolzerFormula n) (C : ℕ)
    (hF : ∀ n, (F n).depth ≤ C * (Nat.log 2 (n + 1) + 1))
    (n p : ℕ) (hp : holzerFormulaLabel (F n) p ≠ 0) :
    p<2^(C+1)*(n+1)^C := by
  have hd := Nat.add_le_add (hF n) (show 1≤1 from le_rfl)
  have hlog : 2^Nat.log 2 (n+1)≤n+1 :=
    Nat.pow_log_le_self 2 (by omega)
  calc
    p < 2^((F n).depth+1) := holzerFormulaLabel_address _ _ hp
    _ ≤ 2^(C*(Nat.log 2 (n+1)+1)+1) :=
      Nat.pow_le_pow_right (by decide) hd
    _ = 2^(C+1)*(2^Nat.log 2 (n+1))^C := by
      rw [show C*(Nat.log 2 (n+1)+1)+1 =
        (C+1)+Nat.log 2 (n+1)*C by ring,pow_add,pow_mul]
    _ ≤ 2^(C+1)*(n+1)^C :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog C)

/-- The polynomial-output conjunct of L-indexability holds for every
heap label function, even for a nonuniform family. Its logspace
graph conjunct is a separate and substantive condition. -/
theorem holzerFormulaLabel_polyBound (F : (n : ℕ) → HolzerFormula n) :
    HolzerPolyBound 2 (fun a => holzerFormulaLabel (F (a 0)) (a 1)) := by
  apply holzerPolyBound_mono
    (holzerPolyBound_add (holzerPolyBound_coordinate (r := 2) 0)
      (holzerPolyBound_const 2 5))
  intro a
  exact holzerFormulaLabel_bound _ _

/-- L-uniform NC-one in the sense of Holzer, Theorem 8.
The direct-connection label function has an actual graph language
in L using the frozen unary tuple encoding. The heap address bound
is automatic from the depth bound, as proved above. Uniformity
concerns only the length and structural address, not evaluation. -/
def HolzerUniformNCClass : Set (Set (List Bool)) :=
  {A | ∃ (F : (n : ℕ) → HolzerFormula n) (C : ℕ),
    (∀ n, (F n).depth≤C*(Nat.log 2 (n+1)+1)) ∧
    HolzerIndexedBinary (fun n p => holzerFormulaLabel (F n) p) ∧
    ∀ w, w∈A ↔ (F w.length).eval (HolzerBPInput w)=true}

/-- Forgetting the uniformity condition gives an ordinary
nonuniform NC-one formula family (Holzer, Theorem 8). -/
theorem holzerUniformNC_subset_nc :
    HolzerUniformNCClass ⊆ HolzerNCOneClass := by
  intro A hA
  obtain ⟨F,C,hdepth,_hindex,hLang⟩ := hA
  exact ⟨F,C,hdepth,hLang⟩

/-- The family witnessing membership may be equipped with an explicit
common polynomial address bound, not merely a bound on label values. -/
theorem holzerUniformNC_polynomial_addresses {A : Set (List Bool)}
    (hA : A ∈ HolzerUniformNCClass) :
    ∃ (F : (n : ℕ) → HolzerFormula n) (C : ℕ),
      (∀ n, (F n).depth≤C*(Nat.log 2 (n+1)+1)) ∧
      HolzerIndexedBinary (fun n p => holzerFormulaLabel (F n) p) ∧
      (∀ n p, holzerFormulaLabel (F n) p≠0 →
        p<2^(C+1)*(n+1)^C) ∧
      ∀ w, w∈A ↔ (F w.length).eval (HolzerBPInput w)=true := by
  obtain ⟨F,C,hdepth,hindex,hLang⟩ := hA
  exact ⟨F,C,hdepth,hindex,holzerFormulaLabel_polynomial_address F C hdepth,hLang⟩


end Agafonov.Holzer
