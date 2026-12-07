/-
Copyright (c) 2026 Chaos EMB. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chaos EMB
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Proof Complexity: Extended Resolution Soundness, PHP Width Lower Bound & BSW Size–Width

This module formalizes core results in propositional proof complexity:

1. **CNF, Resolution, RUP, and Extended Resolution Soundness:**
   - Defines `Literal`, `Clause`, `CNF`, `Assignment`, `evalCNF`, `resolveOn`, `RUPWitness`,
     `orExtClauses` (`d ↔ l₁ ∨ l₂`), and `xorExtClauses` (`d ↔ l₁ ⊕ l₂`).
   - Proves `pnp_10a_resolution_sound`, `pnp_10b_or_extension_equisat`,
     `pnp_10c_xor_extension_equisat`, and `pnp_10d_er_proof_soundness`
     (any valid Extended Resolution + RUP + Resolution derivation of `[]` proves `¬ Satisfiable F`).
2. **Pigeonhole Principle $\mathrm{PHP}_n^{n+1}$ Unsatisfiability & $\Omega(n)$ Width Bound:**
   - Defines `phpFormula (n : Nat) : CNF` (`n + 1` pigeons, `n` holes).
   - Proves `pnp_11a_php_unsat` for all `n : Nat`.
   - Proves `pnp_11b_php_resolution_width_lower_bound`: for every `n ≥ 3`, every Resolution
     refutation of `phpFormula n` contains a derived (non-axiom) clause of width `≥ n / 3 + 1`.
3. **Ben-Sasson–Wigderson Tree-Like Resolution Size–Width Tradeoff:**
   - Defines `TreeResWProof` (tree-like Resolution with weakening), `treeWSize`,
     and `treeWMaxWidth`.
   - Proves `pnp_12a_bsw_treelike_size_width`: if `F` has max axiom width `≤ w₀` and admits a
     tree-like Resolution refutation of size `< 2^d`, then `F` admits a tree-like Resolution
     refutation of width `≤ w₀ + d`.
-/

@[expose] public section

namespace ComplexityBarriers.ProofComplexity

/- ============================================================================
   SECTION 1 (`PNP-10`): CNF, RESOLUTION, RUP & EXTENDED RESOLUTION SOUNDNESS
   ============================================================================ -/

/-- Boolean literal: positive or negative occurrence of variable `v : Nat`. -/
inductive Literal where
  | pos (v : Nat)
  | neg (v : Nat)
  deriving DecidableEq, Repr

/-- Underlying variable index of a literal. -/
def Literal.var : Literal → Nat
  | .pos v => v
  | .neg v => v

/-- Negation (complement) of a literal. -/
def Literal.flip : Literal → Literal
  | .pos v => .neg v
  | .neg v => .pos v

@[simp] lemma Literal.flip_var (l : Literal) : l.flip.var = l.var := by
  cases l <;> rfl

@[simp] lemma Literal.flip_flip (l : Literal) : l.flip.flip = l := by
  cases l <;> rfl

/-- A clause is a disjunction of literals. -/
abbrev Clause := List Literal

/-- A CNF formula is a conjunction of clauses. -/
abbrev CNF := List Clause

/-- A truth assignment maps Boolean variable indices to `Bool`. -/
abbrev Assignment := Nat → Bool

/-- Evaluate a literal under an assignment `a`. -/
def evalLit (a : Assignment) : Literal → Bool
  | .pos v => a v
  | .neg v => !(a v)

@[simp] lemma evalLit_flip (a : Assignment) (l : Literal) :
    evalLit a l.flip = !(evalLit a l) := by
  cases l <;> simp [evalLit, Literal.flip]

/-- Evaluate a clause (disjunction of literals). -/
def evalClause (a : Assignment) : Clause → Bool
  | [] => false
  | l :: ls => evalLit a l || evalClause a ls

@[simp] lemma evalClause_nil (a : Assignment) : evalClause a [] = false := rfl

lemma evalClause_eq_true_iff (a : Assignment) (c : Clause) :
    evalClause a c = true ↔ ∃ l ∈ c, evalLit a l = true := by
  induction c with
  | nil => simp [evalClause]
  | cons l ls ih =>
    simp only [evalClause, Bool.or_eq_true, List.mem_cons, ih]
    constructor
    · rintro (hl | ⟨l', hl', ha⟩)
      · exact ⟨l, Or.inl rfl, hl⟩
      · exact ⟨l', Or.inr hl', ha⟩
    · rintro ⟨l', rfl | hl', ha⟩
      · exact Or.inl ha
      · exact Or.inr ⟨l', hl', ha⟩

lemma evalClause_append (a : Assignment) (c1 c2 : Clause) :
    evalClause a (c1 ++ c2) = (evalClause a c1 || evalClause a c2) := by
  induction c1 with
  | nil => simp [evalClause]
  | cons l ls ih => simp [evalClause, ih, Bool.or_assoc]

lemma evalClause_dedup (a : Assignment) (c : Clause) :
    evalClause a c.dedup = evalClause a c := by
  rw [Bool.eq_iff_iff, evalClause_eq_true_iff, evalClause_eq_true_iff]
  simp only [List.mem_dedup]

lemma evalClause_eq_true_of_filter (a : Assignment) (c : Clause) (x : Literal) :
    evalClause a c = true →
    evalLit a x = false →
    evalClause a (c.filter (· != x)) = true := by
  intro hc hx
  rw [evalClause_eq_true_iff] at hc ⊢
  rcases hc with ⟨l, hl, ha⟩
  refine ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, ha⟩
  simp only [bne_iff_ne, ne_eq]
  intro heq
  subst heq
  rw [ha] at hx
  cases hx

/-- Evaluate a CNF formula (conjunction of clauses). -/
def evalCNF (a : Assignment) (F : CNF) : Bool :=
  F.all (evalClause a)

lemma evalCNF_eq_true_iff (a : Assignment) (F : CNF) :
    evalCNF a F = true ↔ ∀ c ∈ F, evalClause a c = true := by
  simp [evalCNF, List.all_eq_true]

/-- Satisfiability of a CNF formula. -/
def Satisfiable (F : CNF) : Prop :=
  ∃ a : Assignment, evalCNF a F = true

/-- Resolution of `c1` and `c2` on variable `v`: removes `pos v` from `c1` and `neg v` from `c2`,
    and deduplicates the resulting clause. -/
def resolveOn (v : Nat) (c1 c2 : Clause) : Clause :=
  (c1.filter (· != Literal.pos v) ++ c2.filter (· != Literal.neg v)).dedup

/-- Theorem PNP-10a (Soundness of Propositional Resolution):
    If `a` satisfies `c1` and `c2`, then `a` satisfies `resolveOn v c1 c2`. -/
theorem pnp_10a_resolution_sound (a : Assignment) (v : Nat) (c1 c2 : Clause)
    (h1 : evalClause a c1 = true) (h2 : evalClause a c2 = true) :
    evalClause a (resolveOn v c1 c2) = true := by
  unfold resolveOn
  rw [evalClause_dedup, evalClause_append, Bool.or_eq_true]
  by_cases hv : a v = true
  · right
    apply evalClause_eq_true_of_filter a c2 (Literal.neg v) h2
    simp [evalLit, hv]
  · left
    have hvf : a v = false := Bool.eq_false_iff.mpr hv
    apply evalClause_eq_true_of_filter a c1 (Literal.pos v) h1
    simp [evalLit, hvf]

/-- Update an assignment at a single variable `d`. -/
def updateAssign (a : Assignment) (d : Nat) (val : Bool) : Assignment :=
  fun v => if v = d then val else a v

/-- Check whether variable `d` appears in clause `c`. -/
def clauseUsesVar (d : Nat) (c : Clause) : Bool :=
  c.any (fun l => l.var == d)

/-- Check whether variable `d` appears in CNF `F`. -/
def cnfUsesVar (d : Nat) (F : CNF) : Bool :=
  F.any (clauseUsesVar d)

lemma evalLit_update_ne (a : Assignment) (d : Nat) (val : Bool) (l : Literal)
    (hne : l.var ≠ d) :
    evalLit (updateAssign a d val) l = evalLit a l := by
  cases l with
  | pos v =>
    have : v ≠ d := hne
    simp [evalLit, updateAssign, this]
  | neg v =>
    have : v ≠ d := hne
    simp [evalLit, updateAssign, this]

lemma evalClause_update_unused (a : Assignment) (d : Nat) (val : Bool) (c : Clause)
    (hu : clauseUsesVar d c = false) :
    evalClause (updateAssign a d val) c = evalClause a c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp only [clauseUsesVar, List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hu
    simp only [evalClause, evalLit_update_ne a d val l hu.1, ih hu.2]

lemma evalCNF_update_unused (a : Assignment) (d : Nat) (val : Bool) (F : CNF)
    (hu : cnfUsesVar d F = false) :
    evalCNF (updateAssign a d val) F = evalCNF a F := by
  rw [Bool.eq_iff_iff, evalCNF_eq_true_iff, evalCNF_eq_true_iff]
  simp only [cnfUsesVar, List.any_eq_false] at hu
  constructor
  · intro h c hc
    have huc : clauseUsesVar d c = false := Bool.eq_false_iff.mpr (hu c hc)
    rw [← evalClause_update_unused a d val c huc]
    exact h c hc
  · intro h c hc
    have huc : clauseUsesVar d c = false := Bool.eq_false_iff.mpr (hu c hc)
    rw [evalClause_update_unused a d val c huc]
    exact h c hc

/-- Extended Resolution OR-definition clauses for `d ↔ (l1 ∨ l2)`:
    `(¬d ∨ l1 ∨ l2) ∧ (d ∨ ¬l1) ∧ (d ∨ ¬l2)`. -/
def orExtClauses (d : Nat) (l1 l2 : Literal) : CNF :=
  [ [Literal.neg d, l1, l2],
    [Literal.pos d, l1.flip],
    [Literal.pos d, l2.flip] ]

/-- Theorem PNP-10b (Equisatisfiability of Extended Resolution OR-Definitions):
    If `d` does not occur in `F`, `l1`, or `l2`, then `F ++ orExtClauses d l1 l2` is
    satisfiable if and only if `F` is satisfiable. -/
theorem pnp_10b_or_extension_equisat (F : CNF) (d : Nat) (l1 l2 : Literal)
    (hf : cnfUsesVar d F = false) (h1 : l1.var ≠ d) (h2 : l2.var ≠ d) :
    Satisfiable (F ++ orExtClauses d l1 l2) ↔ Satisfiable F := by
  constructor
  · rintro ⟨a, ha⟩
    rw [evalCNF_eq_true_iff] at ha
    refine ⟨a, (evalCNF_eq_true_iff a F).mpr ?_⟩
    intro c hc
    exact ha c (List.mem_append_left _ hc)
  · rintro ⟨a, ha⟩
    let a' := updateAssign a d (evalLit a l1 || evalLit a l2)
    have ha' : evalCNF a' F = true := by
      rw [evalCNF_update_unused a d (evalLit a l1 || evalLit a l2) F hf]
      exact ha
    refine ⟨a', (evalCNF_eq_true_iff a' _).mpr ?_⟩
    intro c hc
    rw [List.mem_append] at hc
    rcases hc with hcF | hcExt
    · exact (evalCNF_eq_true_iff a' F).mp ha' c hcF
    · have hl1 : evalLit a' l1 = evalLit a l1 := evalLit_update_ne a d _ l1 h1
      have hl2 : evalLit a' l2 = evalLit a l2 := evalLit_update_ne a d _ l2 h2
      have hd : a' d = (evalLit a l1 || evalLit a l2) := by simp [a', updateAssign]
      simp only [orExtClauses, List.mem_cons, List.not_mem_nil, or_false] at hcExt
      rcases hcExt with rfl | rfl | rfl
      · simp only [evalClause, hl1, hl2, Bool.or_false]
        cases hL1 : evalLit a l1 <;> cases hL2 : evalLit a l2 <;> simp_all [evalLit]
      · simp only [evalClause, evalLit_flip, hl1, Bool.or_false]
        cases hL1 : evalLit a l1 <;> cases hL2 : evalLit a l2 <;> simp_all [evalLit]
      · simp only [evalClause, evalLit_flip, hl2, Bool.or_false]
        cases hL1 : evalLit a l1 <;> cases hL2 : evalLit a l2 <;> simp_all [evalLit]

/-- Extended Resolution XOR-definition clauses for `d ↔ (l1 ⊕ l2)`:
    `(¬d ∨ l1 ∨ l2) ∧ (¬d ∨ ¬l1 ∨ ¬l2) ∧ (d ∨ ¬l1 ∨ l2) ∧ (d ∨ l1 ∨ ¬l2)`. -/
def xorExtClauses (d : Nat) (l1 l2 : Literal) : CNF :=
  [ [Literal.neg d, l1, l2],
    [Literal.neg d, l1.flip, l2.flip],
    [Literal.pos d, l1.flip, l2],
    [Literal.pos d, l1, l2.flip] ]

/-- Theorem PNP-10c (Equisatisfiability of Extended Resolution XOR-Definitions):
    If `d` does not occur in `F`, `l1`, or `l2`, then `F ++ xorExtClauses d l1 l2` is
    satisfiable if and only if `F` is satisfiable. -/
theorem pnp_10c_xor_extension_equisat (F : CNF) (d : Nat) (l1 l2 : Literal)
    (hf : cnfUsesVar d F = false) (h1 : l1.var ≠ d) (h2 : l2.var ≠ d) :
    Satisfiable (F ++ xorExtClauses d l1 l2) ↔ Satisfiable F := by
  constructor
  · rintro ⟨a, ha⟩
    rw [evalCNF_eq_true_iff] at ha
    refine ⟨a, (evalCNF_eq_true_iff a F).mpr ?_⟩
    intro c hc
    exact ha c (List.mem_append_left _ hc)
  · rintro ⟨a, ha⟩
    let a' := updateAssign a d (xor (evalLit a l1) (evalLit a l2))
    have ha' : evalCNF a' F = true := by
      rw [evalCNF_update_unused a d _ F hf]
      exact ha
    refine ⟨a', (evalCNF_eq_true_iff a' _).mpr ?_⟩
    intro c hc
    rw [List.mem_append] at hc
    rcases hc with hcF | hcExt
    · exact (evalCNF_eq_true_iff a' F).mp ha' c hcF
    · have hl1 : evalLit a' l1 = evalLit a l1 := evalLit_update_ne a d _ l1 h1
      have hl2 : evalLit a' l2 = evalLit a l2 := evalLit_update_ne a d _ l2 h2
      have hd : a' d = xor (evalLit a l1) (evalLit a l2) := by simp [a', updateAssign]
      simp only [xorExtClauses, List.mem_cons, List.not_mem_nil, or_false] at hcExt
      rcases hcExt with rfl | rfl | rfl | rfl
      · simp only [evalClause, hl1, hl2, Bool.or_false]
        cases hL1 : evalLit a l1 <;> cases hL2 : evalLit a l2 <;> simp_all [evalLit]
      · simp only [evalClause, evalLit_flip, hl1, hl2, Bool.or_false]
        cases hL1 : evalLit a l1 <;> cases hL2 : evalLit a l2 <;> simp_all [evalLit]
      · simp only [evalClause, evalLit_flip, hl1, hl2, Bool.or_false]
        cases hL1 : evalLit a l1 <;> cases hL2 : evalLit a l2 <;> simp_all [evalLit]
      · simp only [evalClause, evalLit_flip, hl1, hl2, Bool.or_false]
        cases hL1 : evalLit a l1 <;> cases hL2 : evalLit a l2 <;> simp_all [evalLit]

/-- Explicit unit-propagation / RUP witness:
    A clause `c` is a Reverse Unit Propagation (RUP) consequence of `db` if there is a finite
    sequence of unit-propagation steps starting from `db ++ c.map (fun l => [l.flip])`
    that derives the empty clause `[]`. -/
inductive RUPWitness : CNF → Prop where
  | empty (db : CNF) : [] ∈ db → RUPWitness db
  | unit (db : CNF) (l : Literal) : [l] ∈ db →
      RUPWitness (db.map (fun c => c.filter (· != l.flip))) → RUPWitness db

lemma rupWitness_unsat (db : CNF) (hw : RUPWitness db) : ¬ Satisfiable db := by
  induction hw with
  | empty db hmem =>
    rintro ⟨a, ha⟩
    rw [evalCNF_eq_true_iff] at ha
    have hfalse := ha [] hmem
    simp [evalClause] at hfalse
  | unit db l hunit _ ih =>
    rintro ⟨a, ha⟩
    rw [evalCNF_eq_true_iff] at ha
    have hl : evalLit a l = true := by
      have h := ha [l] hunit
      simpa [evalClause] using h
    have hflip : evalLit a l.flip = false := by
      simp [evalLit_flip, hl]
    apply ih
    refine ⟨a, (evalCNF_eq_true_iff a _).mpr ?_⟩
    intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨c0, hc0, rfl⟩
    exact evalClause_eq_true_of_filter a c0 l.flip (ha c0 hc0) hflip

lemma rup_step_sound (db : CNF) (c : Clause)
    (hw : RUPWitness (db ++ c.map (fun l => [l.flip]))) :
    ∀ a : Assignment, evalCNF a db = true → evalClause a c = true := by
  intro a hdb
  by_contra hc
  have hcf : evalClause a c = false := Bool.eq_false_iff.mpr hc
  apply rupWitness_unsat _ hw
  refine ⟨a, (evalCNF_eq_true_iff a _).mpr ?_⟩
  intro cl hcl
  rw [List.mem_append] at hcl
  rcases hcl with hcl_db | hcl_c
  · rw [evalCNF_eq_true_iff] at hdb
    exact hdb cl hcl_db
  · rw [List.mem_map] at hcl_c
    rcases hcl_c with ⟨l, hl, rfl⟩
    have hlf : evalLit a l = false := by
      by_contra hlt
      have : evalLit a l = true := by
        cases h : evalLit a l <;> simp_all
      have : evalClause a c = true := (evalClause_eq_true_iff a c).mpr ⟨l, hl, this⟩
      rw [this] at hcf
      cases hcf
    simp [evalClause, evalLit_flip, hlf]

/-- Inductive Extended Resolution (ER + RUP + Resolution) proof derivation from initial CNF `F`. -/
inductive ERProof (F : CNF) : CNF → Type where
  | base : ERProof F F
  | resolve {db : CNF} (v : Nat) (c1 c2 : Clause) :
      c1 ∈ db → c2 ∈ db → ERProof F db → ERProof F (resolveOn v c1 c2 :: db)
  | rup {db : CNF} (c : Clause) :
      RUPWitness (db ++ c.map (fun l => [l.flip])) → ERProof F db → ERProof F (c :: db)
  | orExt {db : CNF} (d : Nat) (l1 l2 : Literal) :
      cnfUsesVar d db = false → l1.var ≠ d → l2.var ≠ d →
      ERProof F db → ERProof F (db ++ orExtClauses d l1 l2)
  | xorExt {db : CNF} (d : Nat) (l1 l2 : Literal) :
      cnfUsesVar d db = false → l1.var ≠ d → l2.var ≠ d →
      ERProof F db → ERProof F (db ++ xorExtClauses d l1 l2)

private lemma erProof_sat_iff {F : CNF} :
    ∀ {db : CNF}, ERProof F db → (Satisfiable F ↔ Satisfiable db)
  | _, .base => Iff.rfl
  | _, .resolve v c1 c2 hc1 hc2 π => by
    rw [erProof_sat_iff π]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, (evalCNF_eq_true_iff a _).mpr ?_⟩
      intro c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hcdb
      · rw [evalCNF_eq_true_iff] at ha
        exact pnp_10a_resolution_sound a v c1 c2 (ha c1 hc1) (ha c2 hc2)
      · rw [evalCNF_eq_true_iff] at ha
        exact ha c hcdb
    · rintro ⟨a, ha⟩
      rw [evalCNF_eq_true_iff] at ha
      refine ⟨a, (evalCNF_eq_true_iff a _).mpr ?_⟩
      intro c hc
      exact ha c (List.mem_cons_of_mem _ hc)
  | _, .rup c hw π => by
    rw [erProof_sat_iff π]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, (evalCNF_eq_true_iff a _).mpr ?_⟩
      intro cl hcl
      rw [List.mem_cons] at hcl
      rcases hcl with rfl | hcdb
      · exact rup_step_sound _ cl hw a ha
      · rw [evalCNF_eq_true_iff] at ha
        exact ha cl hcdb
    · rintro ⟨a, ha⟩
      rw [evalCNF_eq_true_iff] at ha
      refine ⟨a, (evalCNF_eq_true_iff a _).mpr ?_⟩
      intro cl hcl
      exact ha cl (List.mem_cons_of_mem _ hcl)
  | _, .orExt d l1 l2 hf h1 h2 π => by
    rw [erProof_sat_iff π]
    exact (pnp_10b_or_extension_equisat _ d l1 l2 hf h1 h2).symm
  | _, .xorExt d l1 l2 hf h1 h2 π => by
    rw [erProof_sat_iff π]
    exact (pnp_10c_xor_extension_equisat _ d l1 l2 hf h1 h2).symm

/-- Theorem PNP-10d (Unconditional Soundness of Extended Resolution + RUP):
    For every CNF `F` and every `ERProof F db`, `Satisfiable F ↔ Satisfiable db`.
    In particular, if `[] ∈ db`, then `¬ Satisfiable F` (`F` is unsatisfiable). -/
theorem pnp_10d_er_proof_soundness {F db : CNF} (π : ERProof F db) :
    (Satisfiable F ↔ Satisfiable db) ∧ ([] ∈ db → ¬ Satisfiable F) := by
  have heq : Satisfiable F ↔ Satisfiable db := erProof_sat_iff π
  refine ⟨heq, ?_⟩
  intro hnil ⟨a, ha⟩
  have hsat_db : Satisfiable db := heq.mp ⟨a, ha⟩
  rcases hsat_db with ⟨a', ha'⟩
  rw [evalCNF_eq_true_iff] at ha'
  have hfalse := ha' [] hnil
  simp [evalClause] at hfalse

/- ============================================================================
   SECTION 2 (`PNP-11`): PIGEONHOLE PRINCIPLE `PHP_n^{n+1}` UNSAT & WIDTH LOWER BOUND
   ============================================================================ -/

/-- Variable encoding for Pigeonhole Principle `PHP_n^{n+1}`:
    pigeon `p < n + 1` in hole `h < n` has variable index `p * n + h`. -/
def phpVar (n p h : Nat) : Nat := p * n + h

/-- Pigeon axiom for pigeon `p`: `⋁_{h < n} x_{p, h}`. -/
def pigeonAxiom (n p : Nat) : Clause :=
  (List.range n).map (fun h => Literal.pos (phpVar n p h))

/-- Hole axioms for `PHP_n^{n+1}`: `¬x_{p1, h} ∨ ¬x_{p2, h}` for `p1 < p2 < n + 1`, `h < n`. -/
def holeAxioms (n : Nat) : CNF :=
  (List.range (n + 1)).flatMap fun p1 =>
    (List.range (n + 1)).flatMap fun p2 =>
      if p1 < p2 then
        (List.range n).map fun h =>
          [Literal.neg (phpVar n p1 h), Literal.neg (phpVar n p2 h)]
      else []

/-- Full Pigeonhole Principle CNF `PHP_n^{n+1}`. -/
def phpFormula (n : Nat) : CNF :=
  ((List.range (n + 1)).map (pigeonAxiom n)) ++ holeAxioms n

lemma mem_pigeonAxiom_iff (n p : Nat) (l : Literal) :
    l ∈ pigeonAxiom n p ↔ ∃ h < n, l = Literal.pos (phpVar n p h) := by
  simp [pigeonAxiom, eq_comm]

lemma evalClause_pigeonAxiom_iff (a : Assignment) (n p : Nat) :
    evalClause a (pigeonAxiom n p) = true ↔ ∃ h < n, a (phpVar n p h) = true := by
  rw [evalClause_eq_true_iff]
  constructor
  · rintro ⟨l, hl, ha⟩
    rcases (mem_pigeonAxiom_iff n p l).mp hl with ⟨h, hh, rfl⟩
    exact ⟨h, hh, ha⟩
  · rintro ⟨h, hh, ha⟩
    exact ⟨Literal.pos (phpVar n p h), (mem_pigeonAxiom_iff n p _).mpr ⟨h, hh, rfl⟩, ha⟩

/-- Finite-list pigeonhole principle: any function `f : Nat → Nat` mapping `k` elements into
    `< m` with `m < k` must collide on two distinct indices `i < j < k`. -/
private lemma nat_pigeonhole_list (f : Nat → Nat) (k m : Nat) (hm : m < k)
    (hf : ∀ i < k, f i < m) :
    ∃ i j, i < j ∧ j < k ∧ f i = f j := by
  induction k generalizing f m with
  | zero => omega
  | succ k ih =>
    by_cases hlast : ∃ i < k, f i = f k
    · rcases hlast with ⟨i, hi, heq⟩
      exact ⟨i, k, hi, Nat.lt_succ_self k, heq⟩
    · have hk_pos : 0 < m := by
        have := hf 0 (Nat.zero_lt_succ k)
        omega
      let f' : Nat → Nat := fun i => if f i < f k then f i else f i - 1
      have hfk : f k < m := hf k (Nat.lt_succ_self k)
      have hf' : ∀ i < k, f' i < m - 1 := by
        intro i hi
        have hfi : f i < m := hf i (Nat.lt_trans hi (Nat.lt_succ_self k))
        have hne : f i ≠ f k := fun h => hlast ⟨i, hi, h⟩
        dsimp [f']
        split_ifs with hlt
        · omega
        · omega
      have hm1 : m - 1 < k := by omega
      rcases ih f' (m - 1) hm1 hf' with ⟨i, j, hij, hjk, heq⟩
      have hni : f i ≠ f k := fun h => hlast ⟨i, Nat.lt_trans hij hjk, h⟩
      have hnj : f j ≠ f k := fun h => hlast ⟨j, hjk, h⟩
      have heqf : f i = f j := by
        dsimp [f'] at heq
        split_ifs at heq with h1 h2 <;> omega
      exact ⟨i, j, hij, Nat.lt_trans hjk (Nat.lt_succ_self k), heqf⟩

/-- Theorem PNP-11a (Unsatisfiability of `PHP_n^{n+1}` for All `n : Nat`):
    For every `n : Nat`, `phpFormula n` is unsatisfiable. -/
theorem pnp_11a_php_unsat (n : Nat) : ¬ Satisfiable (phpFormula n) := by
  rintro ⟨a, ha⟩
  rw [evalCNF_eq_true_iff] at ha
  have hpig : ∀ p < n + 1, ∃ h < n, a (phpVar n p h) = true := by
    intro p hp
    have hmem : pigeonAxiom n p ∈ phpFormula n :=
      List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩)
    exact (evalClause_pigeonAxiom_iff a n p).mp (ha _ hmem)
  choose hole hhole_lt hhole_true using hpig
  let f : Nat → Nat := fun p => if hp : p < n + 1 then hole p hp else 0
  have hf : ∀ p < n + 1, f p < n := by
    intro p hp
    simp only [f, hp, ↓reduceDIte]
    exact hhole_lt p hp
  rcases nat_pigeonhole_list f (n + 1) n (Nat.lt_succ_self n) hf with ⟨p1, p2, hp12, hp2, heq⟩
  have hp1 : p1 < n + 1 := Nat.lt_trans hp12 hp2
  have h1 : f p1 = hole p1 hp1 := by simp [f, hp1]
  have h2 : f p2 = hole p2 hp2 := by simp [f, hp2]
  rw [h1, h2] at heq
  let h := hole p1 hp1
  have hmem_hole : [Literal.neg (phpVar n p1 h), Literal.neg (phpVar n p2 h)] ∈ phpFormula n := by
    apply List.mem_append_right
    simp only [holeAxioms, List.mem_flatMap, List.mem_range]
    refine ⟨p1, hp1, p2, hp2, ?_⟩
    simp only [hp12, ↓reduceIte, List.mem_map, List.mem_range]
    exact ⟨h, hhole_lt p1 hp1, rfl⟩
  have hsat := ha _ hmem_hole
  have ha1 : a (phpVar n p1 h) = true := hhole_true p1 hp1
  have ha2 : a (phpVar n p2 h) = true := by
    dsimp [h]
    rw [heq]
    exact hhole_true p2 hp2
  simp [evalClause, evalLit, ha1, ha2] at hsat

/-- Resolution proof derivations from a base CNF `F`. -/
inductive ResProof (F : CNF) : Clause → Type where
  | axiomClause {c : Clause} : c ∈ F → ResProof F c
  | resolve {c1 c2 : Clause} (v : Nat) :
      ResProof F c1 → ResProof F c2 → ResProof F (resolveOn v c1 c2)

/-- Maximum clause width in a `ResProof`. -/
def resMaxWidth {F : CNF} : {c : Clause} → ResProof F c → Nat
  | c, .axiomClause _ => c.length
  | _, @ResProof.resolve _ c1 c2 v π1 π2 =>
      max (resolveOn v c1 c2).length (max (resMaxWidth π1) (resMaxWidth π2))

/-- Semantic implication from a subset `S` of pigeons + all hole axioms of `PHP_n^{n+1}`. -/
def impliedByPigeons (n : Nat) (S : List Nat) (c : Clause) : Prop :=
  ∀ a : Assignment,
    (∀ cl ∈ holeAxioms n, evalClause a cl = true) →
    (∀ p ∈ S, evalClause a (pigeonAxiom n p) = true) →
    evalClause a c = true

private lemma impliedByPigeons_hole (n : Nat) {cl : Clause} (hcl : cl ∈ holeAxioms n) :
    impliedByPigeons n [] cl := by
  intro a ha _
  exact ha cl hcl

private lemma impliedByPigeons_pigeon (n p : Nat) :
    impliedByPigeons n [p] (pigeonAxiom n p) := by
  intro a _ hp
  exact hp p (List.mem_singleton_self p)

private lemma impliedByPigeons_resolve (n : Nat) {S1 S2 : List Nat} {c1 c2 : Clause} (v : Nat)
    (h1 : impliedByPigeons n S1 c1) (h2 : impliedByPigeons n S2 c2) :
    impliedByPigeons n (S1 ++ S2) (resolveOn v c1 c2) := by
  intro a ha hs
  apply pnp_10a_resolution_sound a v c1 c2
  · exact h1 a ha (fun p hp => hs p (List.mem_append_left _ hp))
  · exact h2 a ha (fun p hp => hs p (List.mem_append_right _ hp))

private lemma impliedByPigeons_dedup (n : Nat) {S : List Nat} {c : Clause}
    (h : impliedByPigeons n S c) :
    impliedByPigeons n S.dedup c := by
  intro a ha hs
  apply h a ha
  intro p hp
  exact hs p (List.mem_dedup.mpr hp)

private def listIdxOf {α : Type*} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if y = x then 0 else 1 + listIdxOf x ys

private lemma listIdxOf_lt_length {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (x : α), x ∈ l → listIdxOf x l < l.length
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    simp only [listIdxOf, List.length_cons]
    by_cases hyx : y = x
    · simp [hyx]
    · simp only [hyx, ↓reduceIte]
      have hx : x ∈ ys := (List.mem_cons.mp h).resolve_left (fun heq => hyx heq.symm)
      have := listIdxOf_lt_length ys x hx
      omega

private lemma listIdxOf_inj {α : Type*} [DecidableEq α] :
    ∀ (l : List α) {x y : α}, x ∈ l → y ∈ l → listIdxOf x l = listIdxOf y l → x = y
  | [], _, _, hx, _, _ => by simp at hx
  | z :: zs, x, y, hx, hy, heq => by
    simp only [listIdxOf] at heq
    by_cases hzx : z = x <;> by_cases hzy : z = y
    · subst hzx; subst hzy; rfl
    · rw [ite_eq_left hzx, ite_eq_right hzy] at heq; omega
    · rw [ite_eq_right hzx, ite_eq_left hzy] at heq; omega
    · rw [ite_eq_right hzx, ite_eq_right hzy] at heq
      have hx' : x ∈ zs := (List.mem_cons.mp hx).resolve_left (fun h => hzx h.symm)
      have hy' : y ∈ zs := (List.mem_cons.mp hy).resolve_left (fun h => hzy h.symm)
      exact listIdxOf_inj zs hx' hy' (by omega)

private lemma phpVar_inj (n : Nat) (h1 h2 p1 p2 : Nat) (hh1 : h1 < n) (hh2 : h2 < n)
    (heq : phpVar n p1 h1 = phpVar n p2 h2) :
    p1 = p2 ∧ h1 = h2 := by
  unfold phpVar at heq
  have hp : p1 = p2 := by
    induction p1 generalizing p2 with
    | zero =>
      cases p2 with
      | zero => rfl
      | succ p2 =>
        have : (p2 + 1) * n = p2 * n + n := Nat.succ_mul p2 n
        omega
    | succ p1 ih =>
      cases p2 with
      | zero =>
        have : (p1 + 1) * n = p1 * n + n := Nat.succ_mul p1 n
        omega
      | succ p2 =>
        have h1' : (p1 + 1) * n = p1 * n + n := Nat.succ_mul p1 n
        have h2' : (p2 + 1) * n = p2 * n + n := Nat.succ_mul p2 n
        exact congrArg Nat.succ (ih p2 (by omega))
  subst hp
  exact ⟨rfl, by omega⟩

private lemma not_impliedByPigeons_nil (n : Nat) {S : List Nat} (hlen : S.length ≤ n) :
    ¬ impliedByPigeons n S [] := by
  intro himp
  let a : Assignment := fun v =>
    if _ : n = 0 then false
    else
      let p := v / n
      let h := v % n
      p ∈ S && h == listIdxOf p S
  have ha_holes : ∀ cl ∈ holeAxioms n, evalClause a cl = true := by
    intro cl hcl
    simp only [holeAxioms, List.mem_flatMap, List.mem_range] at hcl
    rcases hcl with ⟨p1, _, p2, _, hcond⟩
    split_ifs at hcond with hp12
    · rw [List.mem_map] at hcond
      rcases hcond with ⟨h, hh, rfl⟩
      rw [List.mem_range] at hh
      have hn0 : n ≠ 0 := by omega
      have hdiv_mod : ∀ p, phpVar n p h / n = p ∧ phpVar n p h % n = h := by
        intro p
        unfold phpVar
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hh, Nat.zero_add,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hh]
        exact ⟨rfl, rfl⟩
      have ha1 : a (phpVar n p1 h) = true → p1 ∈ S ∧ h = listIdxOf p1 S := by
        intro ht
        simp only [a, hn0, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
          (hdiv_mod p1).1, (hdiv_mod p1).2] at ht
        exact ht
      have ha2 : a (phpVar n p2 h) = true → p2 ∈ S ∧ h = listIdxOf p2 S := by
        intro ht
        simp only [a, hn0, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
          (hdiv_mod p2).1, (hdiv_mod p2).2] at ht
        exact ht
      by_cases h1t : a (phpVar n p1 h) = true
      · by_cases h2t : a (phpVar n p2 h) = true
        · rcases ha1 h1t with ⟨hp1S, hidx1⟩
          rcases ha2 h2t with ⟨hp2S, hidx2⟩
          have hp_eq := listIdxOf_inj S hp1S hp2S (by omega)
          omega
        · have h2f : a (phpVar n p2 h) = false := Bool.eq_false_iff.mpr h2t
          simp [evalClause, evalLit, h2f]
      · have h1f : a (phpVar n p1 h) = false := Bool.eq_false_iff.mpr h1t
        simp [evalClause, evalLit, h1f]
    · simp at hcond
  have ha_pigs : ∀ p ∈ S, evalClause a (pigeonAxiom n p) = true := by
    intro p hp
    have hidx : listIdxOf p S < n := lt_of_lt_of_le (listIdxOf_lt_length S p hp) hlen
    have hn0 : n ≠ 0 := by omega
    rw [evalClause_pigeonAxiom_iff]
    refine ⟨listIdxOf p S, hidx, ?_⟩
    simp only [a, hn0, ↓reduceDIte, phpVar, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hidx, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hidx]
    exact ⟨hp, rfl⟩
  have hnil := himp a ha_holes ha_pigs
  simp [evalClause] at hnil

/-- A clause `c'` is a derived (non-axiom) clause of a Resolution proof `π` if it occurs
    as the resolvent of some `resolve` step in `π` (excluding input axiom leaves). -/
def DerivedInResProof {F : CNF} : {c : Clause} → ResProof F c → Clause → Prop
  | _, .axiomClause _, _ => False
  | _, @ResProof.resolve _ c1 c2 v π1 π2, c' =>
      c' = resolveOn v c1 c2 ∨ DerivedInResProof π1 c' ∨ DerivedInResProof π2 c'

private lemma exists_clause_in_resProof_mid_pigeons {n : Nat} (hn : 3 ≤ n)
    {c : Clause} (π : ResProof (phpFormula n) c)
    (hnot : ¬ ∃ S : List Nat, S.length ≤ n / 3 ∧ impliedByPigeons n S c) :
    ∃ (c' : Clause) (S : List Nat),
      DerivedInResProof π c' ∧
      n / 3 < S.length ∧
      S.length ≤ 2 * (n / 3) ∧
      impliedByPigeons n S c' ∧
      ∀ S' : List Nat, impliedByPigeons n S' c' → S.length ≤ S'.length := by
  induction π with
  | @axiomClause c hmem =>
    exfalso
    apply hnot
    rw [phpFormula, List.mem_append] at hmem
    rcases hmem with hpig | hhole
    · rw [List.mem_map] at hpig
      rcases hpig with ⟨p, _, rfl⟩
      exact ⟨[p], by simp; omega, impliedByPigeons_pigeon n p⟩
    · exact ⟨[], by simp, impliedByPigeons_hole n hhole⟩
  | @resolve c1 c2 v π1 π2 ih1 ih2 =>
    by_cases h1 : ∃ S1 : List Nat, S1.length ≤ n / 3 ∧ impliedByPigeons n S1 c1
    · by_cases h2 : ∃ S2 : List Nat, S2.length ≤ n / 3 ∧ impliedByPigeons n S2 c2
      · rcases h1 with ⟨S1, hS1_len, hS1⟩
        rcases h2 with ⟨S2, hS2_len, hS2⟩
        have hcomb : impliedByPigeons n (S1 ++ S2).dedup (resolveOn v c1 c2) :=
          impliedByPigeons_dedup n (impliedByPigeons_resolve n v hS1 hS2)
        have hcomb_len : (S1 ++ S2).dedup.length ≤ 2 * (n / 3) := by
          have hd : (S1 ++ S2).dedup.length ≤ (S1 ++ S2).length :=
            List.Sublist.length_le (List.dedup_sublist _)
          rw [List.length_append] at hd
          omega
        have hex : ∃ k, k ≤ 2 * (n / 3) ∧
            ∃ S : List Nat, S.length = k ∧ impliedByPigeons n S (resolveOn v c1 c2) :=
          ⟨(S1 ++ S2).dedup.length, hcomb_len, (S1 ++ S2).dedup, rfl, hcomb⟩
        classical
        let kMin := Nat.find hex
        have hkMin_spec := Nat.find_spec hex
        rcases hkMin_spec.2 with ⟨Smin, hSmin_len, hSmin_imp⟩
        have hkMin_gt : n / 3 < Smin.length := by
          by_contra hle
          apply hnot
          exact ⟨Smin, by omega, hSmin_imp⟩
        refine ⟨resolveOn v c1 c2, Smin, Or.inl rfl, hkMin_gt, by omega, hSmin_imp, ?_⟩
        intro S' hS'
        by_contra hlt
        have hlt' : S'.length < kMin := by omega
        have hfalse := Nat.find_min hex hlt'
        apply hfalse
        exact ⟨by omega, S', rfl, hS'⟩
      · rcases ih2 h2 with ⟨c', S, hder, hgt, hle, himp, hmin⟩
        exact ⟨c', S, Or.inr (Or.inr hder), hgt, hle, himp, hmin⟩
    · rcases ih1 h1 with ⟨c', S, hder, hgt, hle, himp, hmin⟩
      exact ⟨c', S, Or.inr (Or.inl hder), hgt, hle, himp, hmin⟩

private lemma nodup_length_le_of_subset {α : Type*} :
    ∀ (A B : List α), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => by simp
  | x :: xs, B, hnodup, hsub => by
    classical
    rw [List.nodup_cons] at hnodup
    have hx_B : x ∈ B := hsub x (List.mem_cons_self)
    have hxs_sub : ∀ y ∈ xs, y ∈ B.erase x := by
      intro y hy
      rw [List.mem_erase_of_ne]
      · exact hsub y (List.mem_cons_of_mem x hy)
      · intro heq; subst heq; exact hnodup.1 hy
    have hlen_erase : (B.erase x).length + 1 = B.length := by
      have h1 := List.length_erase_of_mem hx_B
      have h2 : 0 < B.length := List.length_pos_of_mem hx_B
      omega
    have ih := nodup_length_le_of_subset xs (B.erase x) hnodup.2 hxs_sub
    simp only [List.length_cons]
    omega

private lemma php_hole_cover_of_min_pigeons (n : Nat) (c : Clause) (p : Nat) (Sp : List Nat)
    (himp : impliedByPigeons n (p :: Sp) c)
    (a : Assignment)
    (ha_holes : ∀ cl ∈ holeAxioms n, evalClause a cl = true)
    (h_of : ∀ q ∈ Sp, Nat)
    (hh_lt : ∀ q (hq : q ∈ Sp), h_of q hq < n)
    (hh_true : ∀ q (hq : q ∈ Sp), a (phpVar n q (h_of q hq)) = true)
    (hc_false : evalClause a c = false) :
    ∀ h ∈ List.range n,
      (∃ (q : Nat) (hq : q ∈ Sp), h = h_of q hq) ∨
      (∃ l ∈ c, (l = Literal.pos (phpVar n p h)) ∨ (∃ q, l = Literal.neg (phpVar n q h))) := by
  classical
  let a' : Assignment := fun v =>
    if Literal.neg v ∈ c then a v
    else if (∃ (q : Nat) (hq : q ∈ Sp), v = phpVar n q (h_of q hq)) then true
    else false
  have ha'_le : ∀ v, a' v = true → a v = true := by
    intro v hv
    dsimp [a'] at hv
    split_ifs at hv with hneg hex
    · exact hv
    · rcases hex with ⟨q, hq, rfl⟩
      exact hh_true q hq
  have ha'_holes : ∀ cl ∈ holeAxioms n, evalClause a' cl = true := by
    intro cl hcl
    have hcl_a := ha_holes cl hcl
    simp only [holeAxioms, List.mem_flatMap, List.mem_range] at hcl
    rcases hcl with ⟨p1, _, p2, _, hcond⟩
    split_ifs at hcond with hp12
    · rw [List.mem_map] at hcond
      rcases hcond with ⟨h, _, rfl⟩
      by_cases h1 : a' (phpVar n p1 h) = true
      · by_cases h2 : a' (phpVar n p2 h) = true
        · have ha1 := ha'_le _ h1
          have ha2 := ha'_le _ h2
          simp [evalClause, evalLit, ha1, ha2] at hcl_a
        · have h2f : a' (phpVar n p2 h) = false := Bool.eq_false_iff.mpr h2
          simp [evalClause, evalLit, h2f]
      · have h1f : a' (phpVar n p1 h) = false := Bool.eq_false_iff.mpr h1
        simp [evalClause, evalLit, h1f]
    · simp at hcond
  have ha'_c : evalClause a' c = false := by
    by_contra hct
    have hct' : evalClause a' c = true := by cases h : evalClause a' c <;> simp_all
    rw [evalClause_eq_true_iff] at hct'
    rcases hct' with ⟨l, hl, hla'⟩
    cases l with
    | pos v =>
      have hav := ha'_le v hla'
      have : evalClause a c = true := (evalClause_eq_true_iff a c).mpr ⟨Literal.pos v, hl, hav⟩
      rw [this] at hc_false
      cases hc_false
    | neg v =>
      have ha'v : a' v = a v := by
        dsimp [a']
        simp [hl]
      have : evalClause a c = true :=
        (evalClause_eq_true_iff a c).mpr ⟨Literal.neg v, hl, by simpa [evalLit, ha'v] using hla'⟩
      rw [this] at hc_false
      cases hc_false
  intro h hh
  rw [List.mem_range] at hh
  by_cases hneg_mem : ∃ q, Literal.neg (phpVar n q h) ∈ c
  · rcases hneg_mem with ⟨q, hq⟩
    exact Or.inr ⟨Literal.neg (phpVar n q h), hq, Or.inr ⟨q, rfl⟩⟩
  · by_cases h_in_Sp : ∃ (q : Nat) (hq : q ∈ Sp), h = h_of q hq
    · rcases h_in_Sp with ⟨q, hq, heqh⟩
      exact Or.inl ⟨q, hq, heqh⟩
    · let a'' : Assignment := updateAssign a' (phpVar n p h) true
      have ha''_holes : ∀ cl ∈ holeAxioms n, evalClause a'' cl = true := by
        intro cl hcl
        have hcl_a := ha'_holes cl hcl
        simp only [holeAxioms, List.mem_flatMap, List.mem_range] at hcl
        rcases hcl with ⟨p1, _, p2, _, hcond⟩
        split_ifs at hcond with hp12
        · rw [List.mem_map] at hcond
          rcases hcond with ⟨h', hh', rfl⟩
          rw [List.mem_range] at hh'
          by_cases heq1 : phpVar n p1 h' = phpVar n p h
          · rcases phpVar_inj n h' h p1 p hh' hh heq1 with ⟨rfl, rfl⟩
            have h2f : a' (phpVar n p2 h') = false := by
              by_contra h2t
              have h2t' : a' (phpVar n p2 h') = true := by
                cases h0 : a' (phpVar n p2 h') <;> simp_all
              dsimp [a'] at h2t'
              split_ifs at h2t' with hneg2 hex2
              · exact hneg_mem ⟨p2, hneg2⟩
              · rcases hex2 with ⟨q, hq, heqv⟩
                rcases phpVar_inj n h' (h_of q hq) p2 q hh' (hh_lt q hq) heqv with ⟨rfl, heqh⟩
                exact h_in_Sp ⟨p2, hq, heqh⟩
            have h2f'' : a'' (phpVar n p2 h') = false := by
              have hne : phpVar n p2 h' ≠ phpVar n p1 h' := by
                intro hcon
                rcases phpVar_inj n h' h' p2 p1 hh' hh' hcon with ⟨rfl, _⟩
                omega
              simpa [a'', updateAssign, hne] using h2f
            simp [evalClause, evalLit, h2f'']
          · by_cases heq2 : phpVar n p2 h' = phpVar n p h
            · rcases phpVar_inj n h' h p2 p hh' hh heq2 with ⟨rfl, rfl⟩
              have h1f : a' (phpVar n p1 h') = false := by
                by_contra h1t
                have h1t' : a' (phpVar n p1 h') = true := by
                  cases h0 : a' (phpVar n p1 h') <;> simp_all
                dsimp [a'] at h1t'
                split_ifs at h1t' with hneg1 hex1
                · exact hneg_mem ⟨p1, hneg1⟩
                · rcases hex1 with ⟨q, hq, heqv⟩
                  rcases phpVar_inj n h' (h_of q hq) p1 q hh' (hh_lt q hq) heqv with ⟨rfl, heqh⟩
                  exact h_in_Sp ⟨p1, hq, heqh⟩
              have h1f'' : a'' (phpVar n p1 h') = false := by
                have hne : phpVar n p1 h' ≠ phpVar n p2 h' := by
                  intro hcon
                  rcases phpVar_inj n h' h' p1 p2 hh' hh' hcon with ⟨rfl, _⟩
                  omega
                simpa [a'', updateAssign, hne] using h1f
              simp [evalClause, evalLit, h1f'']
            · simp only [evalClause, evalLit, a'', updateAssign, heq1, heq2, ↓reduceIte] at hcl_a ⊢
              exact hcl_a
        · simp at hcond
      have ha''_S : ∀ q ∈ p :: Sp, evalClause a'' (pigeonAxiom n q) = true := by
        intro q hq
        rw [List.mem_cons] at hq
        rcases hq with rfl | hqSp
        · rw [evalClause_pigeonAxiom_iff]
          exact ⟨h, hh, by simp [a'', updateAssign]⟩
        · rw [evalClause_pigeonAxiom_iff]
          refine ⟨h_of q hqSp, hh_lt q hqSp, ?_⟩
          have hq_true : a' (phpVar n q (h_of q hqSp)) = true := by
            dsimp [a']
            split_ifs with hneg hex
            · exact hh_true q hqSp
            · rfl
            · exfalso; exact hex ⟨q, hqSp, rfl⟩
          by_cases heq : phpVar n q (h_of q hqSp) = phpVar n p h
          · simp [a'', updateAssign, heq]
          · simp [a'', updateAssign, heq, hq_true]
      have hc_true := himp a'' ha''_holes ha''_S
      rw [evalClause_eq_true_iff] at hc_true
      rcases hc_true with ⟨l, hl, hla''⟩
      by_cases hl_eq : l.var = phpVar n p h
      · cases l with
        | pos v =>
          dsimp [Literal.var] at hl_eq
          subst hl_eq
          exact Or.inr ⟨Literal.pos (phpVar n p h), hl, Or.inl rfl⟩
        | neg v =>
          dsimp [Literal.var] at hl_eq
          subst hl_eq
          simp [a'', updateAssign, evalLit] at hla''
      · have hla' : evalLit a' l = true := by
          rw [evalLit_update_ne a' (phpVar n p h) true l hl_eq] at hla''
          exact hla''
        have : evalClause a' c = true := (evalClause_eq_true_iff a' c).mpr ⟨l, hl, hla'⟩
        rw [this] at ha'_c
        cases ha'_c

private lemma clause_width_ge_of_hole_cover (n : Nat) (c : Clause) (p : Nat) (Sp : List Nat)
    (h_of : ∀ q ∈ Sp, Nat)
    (hhole_cover : ∀ h ∈ List.range n,
      (∃ (q : Nat) (hq : q ∈ Sp), h = h_of q hq) ∨
      (∃ l ∈ c, (l = Literal.pos (phpVar n p h)) ∨ (∃ q, l = Literal.neg (phpVar n q h)))) :
    n ≤ Sp.length + c.length := by
  classical
  let uncovered := (List.range n).filter
    (fun h => !Sp.any (fun q => if hq : q ∈ Sp then h == h_of q hq else false))
  have huncov_len : n ≤ Sp.length + uncovered.length := by
    have hsum : ∀ (L : List Nat),
        L.length ≤
          (L.filter (fun h =>
            Sp.any (fun q => if hq : q ∈ Sp then h == h_of q hq else false))).length +
          (L.filter (fun h =>
            !Sp.any (fun q => if hq : q ∈ Sp then h == h_of q hq else false))).length := by
      intro L
      induction L with
      | nil => simp
      | cons x xs ih =>
        by_cases hx : Sp.any (fun q => if hq : q ∈ Sp then x == h_of q hq else false) = true
        · simp [hx]; omega
        · have hxf : Sp.any (fun q => if hq : q ∈ Sp then x == h_of q hq else false) = false :=
            Bool.eq_false_iff.mpr hx
          simp [hxf]; omega
    have hcov_le :
        ((List.range n).filter (fun h =>
          Sp.any (fun q => if hq : q ∈ Sp then h == h_of q hq else false))).length ≤
        Sp.length := by
      let cov := (List.range n).filter (fun h =>
        Sp.any (fun q => if hq : q ∈ Sp then h == h_of q hq else false))
      let img := Sp.attach.map (fun ⟨q, hq⟩ => h_of q hq)
      have hsub : ∀ h ∈ cov, h ∈ img := by
        intro h hh
        rw [List.mem_filter] at hh
        simp only [List.any_eq_true] at hh
        rcases hh.2 with ⟨q, hq, heq⟩
        simp only [hq, ↓reduceDIte, beq_iff_eq] at heq
        simp only [img, List.mem_map, List.mem_attach, true_and, Subtype.exists]
        exact ⟨q, hq, heq.symm⟩
      have hnodup : cov.Nodup := List.nodup_range.filter _
      have hlen_le : cov.length ≤ img.length := nodup_length_le_of_subset cov img hnodup hsub
      have himg_len : img.length = Sp.length := by simp [img]
      exact le_trans hlen_le (le_of_eq himg_len)
    have htot := hsum (List.range n)
    rw [List.length_range] at htot
    change n ≤ ((List.range n).filter _).length + uncovered.length at htot
    omega
  have huncov_le_c : uncovered.length ≤ c.length := by
    have hnodup_u : uncovered.Nodup := List.nodup_range.filter _
    have hmap_in : ∀ h ∈ uncovered, h ∈ c.map (fun l => l.var % n) := by
      intro h hh
      rw [List.mem_filter] at hh
      have hmem_r := hh.1
      have hnot_cov := hh.2
      rcases hhole_cover h hmem_r with ⟨q, hq, heq⟩ | ⟨l, hl, hpos | ⟨q, hneg⟩⟩
      · exfalso
        have hfalse : Sp.any (fun q => if hq : q ∈ Sp then h == h_of q hq else false) = false :=
          Bool.eq_false_iff.mpr (by intro ht; simp [ht] at hnot_cov)
        rw [List.any_eq_false] at hfalse
        have := hfalse q hq
        simp [hq, heq] at this
      · subst hpos
        rw [List.mem_map]
        refine ⟨Literal.pos (phpVar n p h), hl, ?_⟩
        rw [List.mem_range] at hmem_r
        simp only [Literal.var, phpVar]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmem_r]
      · subst hneg
        rw [List.mem_map]
        refine ⟨Literal.neg (phpVar n q h), hl, ?_⟩
        rw [List.mem_range] at hmem_r
        simp only [Literal.var, phpVar]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmem_r]
    let imgs := c.map (fun l => l.var % n)
    have hlen_le : uncovered.length ≤ imgs.length :=
      nodup_length_le_of_subset uncovered imgs hnodup_u hmap_in
    have himgs_len : imgs.length = c.length := by simp [imgs]
    omega
  omega

private lemma clause_width_ge_of_mid_pigeons (n : Nat) (_hn : 3 ≤ n) (c : Clause)
    (S : List Nat) (hS_pos : 0 < S.length) (_hS_le : S.length ≤ n)
    (himp : impliedByPigeons n S c)
    (hmin : ∀ S' : List Nat, impliedByPigeons n S' c → S.length ≤ S'.length) :
    n ≤ (S.length - 1) + c.length := by
  classical
  obtain ⟨p, Sp, hS_eq⟩ : ∃ p Sp, S = p :: Sp := by
    cases S with
    | nil => simp at hS_pos
    | cons p Sp => exact ⟨p, Sp, rfl⟩
  have hnot_Sp : ¬ impliedByPigeons n Sp c := by
    intro hSp
    have := hmin Sp hSp
    rw [hS_eq] at this
    simp at this
  simp only [impliedByPigeons, not_forall, Bool.not_eq_true] at hnot_Sp
  rcases hnot_Sp with ⟨a, ha_holes, ha_Sp, hc_false⟩
  have hSp_witness : ∀ q ∈ Sp, ∃ h < n, a (phpVar n q h) = true :=
    fun q hq => (evalClause_pigeonAxiom_iff a n q).mp (ha_Sp q hq)
  choose h_of hh_lt hh_true using hSp_witness
  have himp' : impliedByPigeons n (p :: Sp) c := hS_eq ▸ himp
  have hhole_cover :=
    php_hole_cover_of_min_pigeons n c p Sp himp' a ha_holes h_of hh_lt hh_true hc_false
  have hbound := clause_width_ge_of_hole_cover n c p Sp h_of hhole_cover
  rw [hS_eq]
  simp only [List.length_cons, Nat.add_sub_cancel]
  omega

/-- Theorem PNP-11b (Derived-Clause $\Omega(n)$ Resolution Width Lower Bound for `PHP_n^{n+1}`):
    For every `n ≥ 3`, any Resolution refutation `π : ResProof (phpFormula n) []`
    contains a derived (non-axiom) clause `c'` of width `≥ n / 3 + 1`. -/
theorem pnp_11b_php_resolution_width_lower_bound (n : Nat) (hn : 3 ≤ n)
    (π : ResProof (phpFormula n) []) :
    ∃ c', DerivedInResProof π c' ∧ n / 3 + 1 ≤ c'.length := by
  have hnot : ¬ ∃ S : List Nat, S.length ≤ n / 3 ∧ impliedByPigeons n S [] := by
    rintro ⟨S, hlen, himp⟩
    exact not_impliedByPigeons_nil n (by omega) himp
  rcases exists_clause_in_resProof_mid_pigeons hn π hnot with
    ⟨c', S, hder, hgt, hle, himp, hmin⟩
  have hc_bound :=
    clause_width_ge_of_mid_pigeons n hn c' S (by omega) (by omega) himp hmin
  exact ⟨c', hder, by omega⟩

/- ============================================================================
   SECTION 3 (`PNP-12`): BEN-SASSON–WIGDERSON TREE-LIKE RESOLUTION SIZE–WIDTH
   ============================================================================ -/

/-- Tree-like Resolution with weakening from base CNF `F`. -/
inductive TreeResWProof (F : CNF) : Clause → Type where
  | leaf {c : Clause} : c ∈ F → TreeResWProof F c
  | weaken {c c' : Clause} : (∀ l ∈ c, l ∈ c') → TreeResWProof F c → TreeResWProof F c'
  | node {c1 c2 : Clause} (v : Nat) :
      TreeResWProof F c1 → TreeResWProof F c2 → TreeResWProof F (resolveOn v c1 c2)

/-- Leaf count of `TreeResWProof`. -/
def treeWSize {F : CNF} : {c : Clause} → TreeResWProof F c → Nat
  | _, .leaf _ => 1
  | _, .weaken _ π => treeWSize π
  | _, .node _ π1 π2 => treeWSize π1 + treeWSize π2

/-- Maximum clause width of `TreeResWProof`. -/
def treeWMaxWidth {F : CNF} : {c : Clause} → TreeResWProof F c → Nat
  | c, .leaf _ => c.length
  | c', .weaken _ π => max c'.length (treeWMaxWidth π)
  | _, @TreeResWProof.node _ c1 c2 v π1 π2 =>
      max (resolveOn v c1 c2).length (max (treeWMaxWidth π1) (treeWMaxWidth π2))

private lemma treeWSize_pos {F : CNF} {c : Clause} (π : TreeResWProof F c) : 0 < treeWSize π := by
  induction π with
  | leaf _ => exact Nat.zero_lt_one
  | weaken _ _ ih => exact ih
  | node _ _ _ ih1 ih2 => simp [treeWSize]; omega

/-- Restrict a clause by setting `v = val`. -/
def restrictClause (v : Nat) (val : Bool) (c : Clause) : Option Clause :=
  let hitLit := if val then Literal.pos v else Literal.neg v
  let dropLit := if val then Literal.neg v else Literal.pos v
  if hitLit ∈ c then none else some (c.filter (· != dropLit))

/-- Restrict a CNF `F` by setting `v = val`. -/
def restrictCNF (v : Nat) (val : Bool) (F : CNF) : CNF :=
  F.filterMap (restrictClause v val)

private lemma restrictClause_length_le (v : Nat) (val : Bool) (c c' : Clause)
    (h : restrictClause v val c = some c') : c'.length ≤ c.length := by
  cases val
  · simp only [restrictClause, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hhit : Literal.neg v ∈ c
    · simp [hhit] at h
    · simp only [hhit, ↓reduceIte, Option.some.injEq] at h
      rw [← h]
      exact List.Sublist.length_le (List.filter_sublist)
  · simp only [restrictClause, ↓reduceIte] at h
    by_cases hhit : Literal.pos v ∈ c
    · simp [hhit] at h
    · simp only [hhit, ↓reduceIte, Option.some.injEq] at h
      rw [← h]
      exact List.Sublist.length_le (List.filter_sublist)

private lemma dedup_length_le_cons {α : Type*} [DecidableEq α] (d : α) (L1 L2 : List α) :
    (L1 ++ L2).dedup.length ≤ 1 + ((L1.filter (· != d)) ++ (L2.filter (· != d))).dedup.length := by
  let A := (L1 ++ L2).dedup
  let B := d :: ((L1.filter (· != d)) ++ (L2.filter (· != d))).dedup
  have hsub : ∀ x ∈ A, x ∈ B := by
    intro x hx
    rw [List.mem_dedup, List.mem_append] at hx
    by_cases hxd : x = d
    · subst hxd; exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      rw [List.mem_dedup, List.mem_append]
      rcases hx with hx1 | hx2
      · left; exact List.mem_filter.mpr ⟨hx1, by simp [bne_iff_ne, hxd]⟩
      · right; exact List.mem_filter.mpr ⟨hx2, by simp [bne_iff_ne, hxd]⟩
  have hlen := nodup_length_le_of_subset A B (List.nodup_dedup _) hsub
  simpa [A, B, List.length_cons, Nat.add_comm] using hlen

/-- Lift a proof from `restrictCNF v val F` back to `F` by adding `dropLit` to every clause. -/
private noncomputable def liftRestrictedProof {F : CNF} (v : Nat) (val : Bool) :
    {c : Clause} → TreeResWProof (restrictCNF v val F) c →
    TreeResWProof F ((if val then Literal.neg v else Literal.pos v) :: c)
  | c, .leaf hmem => by
    have hmem' : ∃ c0 ∈ F, restrictClause v val c0 = some c := List.mem_filterMap.mp hmem
    let c0 := Classical.choose hmem'
    have hc0 : c0 ∈ F ∧ restrictClause v val c0 = some c := Classical.choose_spec hmem'
    refine .weaken ?_ (.leaf hc0.1)
    intro l hl
    have hrc := hc0.2
    cases val
    · simp only [restrictClause, Bool.false_eq_true, ↓reduceIte] at hrc
      by_cases hhit : Literal.neg v ∈ c0
      · rw [ite_eq_left hhit] at hrc; simp at hrc
      · rw [ite_eq_right hhit] at hrc
        simp only [Option.some.injEq] at hrc
        by_cases hld : l = Literal.pos v
        · subst hld; exact List.mem_cons_self
        · apply List.mem_cons_of_mem
          rw [← hrc, List.mem_filter]
          exact ⟨hl, by simp [bne_iff_ne, hld]⟩
    · simp only [restrictClause, ↓reduceIte] at hrc
      by_cases hhit : Literal.pos v ∈ c0
      · rw [ite_eq_left hhit] at hrc; simp at hrc
      · rw [ite_eq_right hhit] at hrc
        simp only [Option.some.injEq] at hrc
        by_cases hld : l = Literal.neg v
        · subst hld; exact List.mem_cons_self
        · apply List.mem_cons_of_mem
          rw [← hrc, List.mem_filter]
          exact ⟨hl, by simp [bne_iff_ne, hld]⟩
  | c', .weaken hsub π => by
    let dropLit := if val then Literal.neg v else Literal.pos v
    refine .weaken ?_ (liftRestrictedProof v val π)
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hlc
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub l hlc)
  | _, .node w π1 π2 => by
    let dropLit := if val then Literal.neg v else Literal.pos v
    have h1 := liftRestrictedProof v val π1
    have h2 := liftRestrictedProof v val π2
    refine .weaken ?_ (.node w h1 h2)
    intro l hl
    unfold resolveOn at hl ⊢
    rw [List.mem_dedup, List.mem_append] at hl
    rcases hl with hl1 | hl2
    · rw [List.mem_filter] at hl1
      rcases hl1 with ⟨hl1_mem, hl1_ne⟩
      rcases List.mem_cons.mp hl1_mem with rfl | hlc1
      · exact List.mem_cons_self
      · apply List.mem_cons_of_mem
        rw [List.mem_dedup, List.mem_append]
        exact Or.inl (List.mem_filter.mpr ⟨hlc1, hl1_ne⟩)
    · rw [List.mem_filter] at hl2
      rcases hl2 with ⟨hl2_mem, hl2_ne⟩
      rcases List.mem_cons.mp hl2_mem with rfl | hlc2
      · exact List.mem_cons_self
      · apply List.mem_cons_of_mem
        rw [List.mem_dedup, List.mem_append]
        exact Or.inr (List.mem_filter.mpr ⟨hlc2, hl2_ne⟩)

private lemma liftRestrictedProof_width {F : CNF} (v : Nat) (val : Bool)
    (w0 : Nat) (hw0 : ∀ c0 ∈ F, c0.length ≤ w0) :
    {c : Clause} → (π : TreeResWProof (restrictCNF v val F) c) →
    (W : Nat) → w0 ≤ W + 1 → treeWMaxWidth π ≤ W →
    treeWMaxWidth (liftRestrictedProof v val π) ≤ W + 1
  | c, .leaf hmem, W, hw0_le, hW => by
    simp only [liftRestrictedProof, treeWMaxWidth]
    have hc0 : (Classical.choose (List.mem_filterMap.mp hmem)) ∈ F :=
      (Classical.choose_spec (List.mem_filterMap.mp hmem)).1
    have hc0_len := le_trans (hw0 _ hc0) hw0_le
    simp only [treeWMaxWidth] at hW
    have hle : ((if val then Literal.neg v else Literal.pos v) :: c).length ≤ W + 1 := by
      simp [List.length_cons]; omega
    exact max_le hle hc0_len
  | c', .weaken hsub π, W, hw0_le, hW => by
    simp only [liftRestrictedProof, treeWMaxWidth] at hW ⊢
    have hle : ((if val then Literal.neg v else Literal.pos v) :: c').length ≤ W + 1 := by
      simp [List.length_cons]; omega
    exact max_le hle
      (liftRestrictedProof_width v val w0 hw0 π W hw0_le (le_trans (le_max_right _ _) hW))
  | _, @TreeResWProof.node _ c1 c2 w π1 π2, W, hw0_le, hW => by
    simp only [liftRestrictedProof, treeWMaxWidth] at hW ⊢
    have h1 := liftRestrictedProof_width v val w0 hw0 π1 W hw0_le
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hW))
    have h2 := liftRestrictedProof_width v val w0 hw0 π2 W hw0_le
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hW))
    have hres_le : (resolveOn w ((if val then Literal.neg v else Literal.pos v) :: c1)
        ((if val then Literal.neg v else Literal.pos v) :: c2)).length ≤ W + 1 := by
      let dropLit := if val then Literal.neg v else Literal.pos v
      unfold resolveOn
      have hsub_len : (((dropLit :: c1).filter (· != Literal.pos w) ++
                        (dropLit :: c2).filter (· != Literal.neg w)).dedup).length ≤
          1 + (resolveOn w c1 c2).length := by
        let A := ((dropLit :: c1).filter (· != Literal.pos w) ++
                  (dropLit :: c2).filter (· != Literal.neg w)).dedup
        let B := dropLit :: resolveOn w c1 c2
        have hsub : ∀ x ∈ A, x ∈ B := by
          intro x hx
          rw [List.mem_dedup, List.mem_append] at hx
          rcases hx with hx1 | hx2
          · rw [List.mem_filter] at hx1
            rcases List.mem_cons.mp hx1.1 with rfl | hxc1
            · exact List.mem_cons_self
            · apply List.mem_cons_of_mem
              unfold resolveOn
              rw [List.mem_dedup, List.mem_append]
              exact Or.inl (List.mem_filter.mpr ⟨hxc1, hx1.2⟩)
          · rw [List.mem_filter] at hx2
            rcases List.mem_cons.mp hx2.1 with rfl | hxc2
            · exact List.mem_cons_self
            · apply List.mem_cons_of_mem
              unfold resolveOn
              rw [List.mem_dedup, List.mem_append]
              exact Or.inr (List.mem_filter.mpr ⟨hxc2, hx2.2⟩)
        have hlen := nodup_length_le_of_subset A B (List.nodup_dedup _) hsub
        simpa [A, B, List.length_cons, Nat.add_comm] using hlen
      have hbase : (resolveOn w c1 c2).length ≤ W := le_trans (le_max_left _ _) hW
      change (resolveOn w (dropLit :: c1) (dropLit :: c2)).length ≤
        1 + (resolveOn w c1 c2).length at hsub_len
      change (resolveOn w (dropLit :: c1) (dropLit :: c2)).length ≤ W + 1
      omega
    have hcons_le :
        ((if val then Literal.neg v else Literal.pos v) :: resolveOn w c1 c2).length ≤ W + 1 := by
      have hbase : (resolveOn w c1 c2).length ≤ W := le_trans (le_max_left _ _) hW
      simp [List.length_cons]; omega
    exact max_le hcons_le (max_le hres_le (max_le h1 h2))

/-- Replace `restrictCNF v val F` leaves in a refutation using a unit derivation
    `π_unit : TreeResWProof F [hitLit]`. -/
private noncomputable def spliceUnitProof {F : CNF} (v : Nat) (val : Bool)
    (π_unit : TreeResWProof F [if val then Literal.pos v else Literal.neg v]) :
    {c : Clause} → TreeResWProof (restrictCNF v val F) c → TreeResWProof F c
  | c, .leaf hmem => by
    have hmem' : ∃ c0 ∈ F, restrictClause v val c0 = some c := List.mem_filterMap.mp hmem
    let c0 := Classical.choose hmem'
    have hc0 : c0 ∈ F ∧ restrictClause v val c0 = some c := Classical.choose_spec hmem'
    have hrc := hc0.2
    cases val
    · simp only [restrictClause, Bool.false_eq_true, ↓reduceIte] at hrc
      have hnot_hit : Literal.neg v ∉ c0 := by
        intro hhit; rw [ite_eq_left hhit] at hrc; simp at hrc
      rw [ite_eq_right hnot_hit] at hrc
      simp only [Option.some.injEq] at hrc
      refine .weaken ?_ (.node v (.leaf hc0.1) π_unit)
      intro l hl
      unfold resolveOn at hl
      rw [List.mem_dedup, List.mem_append] at hl
      rcases hl with hl1 | hl2
      · rw [← hrc]; exact hl1
      · rw [List.mem_filter] at hl2
        simp only [List.mem_singleton, bne_iff_ne, ne_eq] at hl2
        exact absurd hl2.1 hl2.2
    · simp only [restrictClause, ↓reduceIte] at hrc
      have hnot_hit : Literal.pos v ∉ c0 := by
        intro hhit; rw [ite_eq_left hhit] at hrc; simp at hrc
      rw [ite_eq_right hnot_hit] at hrc
      simp only [Option.some.injEq] at hrc
      refine .weaken ?_ (.node v π_unit (.leaf hc0.1))
      intro l hl
      unfold resolveOn at hl
      rw [List.mem_dedup, List.mem_append] at hl
      rcases hl with hl1 | hl2
      · rw [List.mem_filter] at hl1
        simp only [List.mem_singleton, bne_iff_ne, ne_eq] at hl1
        exact absurd hl1.1 hl1.2
      · rw [← hrc]; exact hl2
  | _, .weaken hsub π => .weaken hsub (spliceUnitProof v val π_unit π)
  | _, .node w π1 π2 => .node w (spliceUnitProof v val π_unit π1) (spliceUnitProof v val π_unit π2)

private lemma spliceUnitProof_width {F : CNF} (v : Nat) (val : Bool)
    (π_unit : TreeResWProof F [if val then Literal.pos v else Literal.neg v])
    (w0 W : Nat) (hw0 : ∀ c0 ∈ F, c0.length ≤ w0) (hw0_le : w0 ≤ W)
    (hunit : treeWMaxWidth π_unit ≤ W)
    {c : Clause} (π : TreeResWProof (restrictCNF v val F) c) (hπ : treeWMaxWidth π ≤ W) :
    treeWMaxWidth (spliceUnitProof v val π_unit π) ≤ W := by
  induction π with
  | @leaf c hmem =>
    let hmem' : ∃ c0 ∈ F, restrictClause v val c0 = some c := List.mem_filterMap.mp hmem
    let c0 := Classical.choose hmem'
    have hc0 : c0 ∈ F ∧ restrictClause v val c0 = some c := Classical.choose_spec hmem'
    have hc0_len := hw0 _ hc0.1
    cases val
    · simp only [spliceUnitProof, treeWMaxWidth] at hπ ⊢
      dsimp at hunit
      have hres : (resolveOn v c0 [Literal.neg v]).length ≤ w0 := by
        unfold resolveOn
        have hsub :
            ∀ l ∈ (c0.filter (· != Literal.pos v) ++
              [Literal.neg v].filter (· != Literal.neg v)).dedup,
            l ∈ c0.filter (· != Literal.pos v) := by
          intro l hl
          rw [List.mem_dedup, List.mem_append] at hl
          rcases hl with hl1 | hl2
          · exact hl1
          · rw [List.mem_filter] at hl2
            simp only [List.mem_singleton, bne_iff_ne, ne_eq] at hl2
            exact absurd hl2.1 hl2.2
        have hlen1 := nodup_length_le_of_subset _ _ (List.nodup_dedup _) hsub
        have hfilt : (c0.filter (· != Literal.pos v)).length ≤ w0 :=
          le_trans (List.Sublist.length_le List.filter_sublist) hc0_len
        omega
      change max c.length
        (max (resolveOn v c0 [Literal.neg v]).length
          (max c0.length (treeWMaxWidth π_unit))) ≤ W
      omega
    · simp only [spliceUnitProof, treeWMaxWidth] at hπ ⊢
      dsimp at hunit
      have hres : (resolveOn v [Literal.pos v] c0).length ≤ w0 := by
        unfold resolveOn
        have hsub :
            ∀ l ∈ ([Literal.pos v].filter (· != Literal.pos v) ++
              c0.filter (· != Literal.neg v)).dedup,
            l ∈ c0.filter (· != Literal.neg v) := by
          intro l hl
          rw [List.mem_dedup, List.mem_append] at hl
          rcases hl with hl1 | hl2
          · rw [List.mem_filter] at hl1
            simp only [List.mem_singleton, bne_iff_ne, ne_eq] at hl1
            exact absurd hl1.1 hl1.2
          · exact hl2
        have hlen1 := nodup_length_le_of_subset _ _ (List.nodup_dedup _) hsub
        have hfilt : (c0.filter (· != Literal.neg v)).length ≤ w0 :=
          le_trans (List.Sublist.length_le List.filter_sublist) hc0_len
        omega
      change max c.length
        (max (resolveOn v [Literal.pos v] c0).length
          (max (treeWMaxWidth π_unit) c0.length)) ≤ W
      omega
  | weaken hsub π ih =>
    simp only [spliceUnitProof, treeWMaxWidth] at hπ ⊢
    exact max_le (le_trans (le_max_left _ _) hπ) (ih (le_trans (le_max_right _ _) hπ))
  | node w π1 π2 ih1 ih2 =>
    simp only [spliceUnitProof, treeWMaxWidth] at hπ ⊢
    exact max_le (le_trans (le_max_left _ _) hπ)
      (max_le (ih1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hπ)))
              (ih2 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hπ))))

/-- Restrict a `TreeResWProof F c` under `v = val` whenever `hitLit ∉ c`. -/
private noncomputable def restrictTreeWProof {F : CNF} (v : Nat) (val : Bool) :
    {c : Clause} → (π : TreeResWProof F c) →
    (if val then Literal.pos v else Literal.neg v) ∉ c →
    Σ' (π' : TreeResWProof (restrictCNF v val F)
      (c.filter (· != (if val then Literal.neg v else Literal.pos v)))),
      treeWSize π' ≤ treeWSize π
  | c, .leaf hmem, hnot => by
    let hitLit := if val then Literal.pos v else Literal.neg v
    let dropLit := if val then Literal.neg v else Literal.pos v
    have hrc : restrictClause v val c = some (c.filter (· != dropLit)) := by
      unfold restrictClause
      simp [dropLit, hnot]
    exact ⟨.leaf (List.mem_filterMap.mpr ⟨c, hmem, hrc⟩), le_refl _⟩
  | c', .weaken hsub π, hnot => by
    let hitLit := if val then Literal.pos v else Literal.neg v
    let dropLit := if val then Literal.neg v else Literal.pos v
    have hnot_c : hitLit ∉ _ := fun h => hnot (hsub hitLit h)
    obtain ⟨π', hsz⟩ := restrictTreeWProof v val π hnot_c
    refine ⟨.weaken ?_ π', ?_⟩
    · intro l hl
      rw [List.mem_filter] at hl ⊢
      exact ⟨hsub l hl.1, hl.2⟩
    · exact hsz
  | _, @TreeResWProof.node _ c1 c2 w π1 π2, hnot => by
    let hitLit := if val then Literal.pos v else Literal.neg v
    let dropLit := if val then Literal.neg v else Literal.pos v
    by_cases hwv : w = v
    · subst hwv
      cases val
      · have hnot1 : Literal.neg w ∉ c1 := by
          intro hneg1
          apply hnot
          unfold resolveOn
          rw [List.mem_dedup, List.mem_append]
          exact Or.inl (List.mem_filter.mpr ⟨hneg1, by simp⟩)
        obtain ⟨π1', hsz1⟩ := restrictTreeWProof w false π1 hnot1
        refine ⟨.weaken ?_ π1', ?_⟩
        · intro l hl
          rw [List.mem_filter] at hl ⊢
          unfold resolveOn
          rw [List.mem_dedup, List.mem_append]
          exact ⟨Or.inl (List.mem_filter.mpr ⟨hl.1, hl.2⟩), hl.2⟩
        · simp only [treeWSize]; omega
      · have hnot2 : Literal.pos w ∉ c2 := by
          intro hpos2
          apply hnot
          unfold resolveOn
          rw [List.mem_dedup, List.mem_append]
          exact Or.inr (List.mem_filter.mpr ⟨hpos2, by simp⟩)
        obtain ⟨π2', hsz2⟩ := restrictTreeWProof w true π2 hnot2
        refine ⟨.weaken ?_ π2', ?_⟩
        · intro l hl
          rw [List.mem_filter] at hl ⊢
          unfold resolveOn
          rw [List.mem_dedup, List.mem_append]
          exact ⟨Or.inr (List.mem_filter.mpr ⟨hl.1, hl.2⟩), hl.2⟩
        · simp only [treeWSize]; omega
    · have hnot1 : hitLit ∉ c1 := by
        intro h1
        apply hnot
        unfold resolveOn
        rw [List.mem_dedup, List.mem_append]
        refine Or.inl (List.mem_filter.mpr ⟨h1, ?_⟩)
        cases val <;> simp [bne_iff_ne, Ne.symm hwv]
      have hnot2 : hitLit ∉ c2 := by
        intro h2
        apply hnot
        unfold resolveOn
        rw [List.mem_dedup, List.mem_append]
        refine Or.inr (List.mem_filter.mpr ⟨h2, ?_⟩)
        cases val <;> simp [bne_iff_ne, Ne.symm hwv]
      obtain ⟨π1', hsz1⟩ := restrictTreeWProof v val π1 hnot1
      obtain ⟨π2', hsz2⟩ := restrictTreeWProof v val π2 hnot2
      refine ⟨.weaken ?_ (.node w π1' π2'), ?_⟩
      · intro l hl
        unfold resolveOn at hl ⊢
        rw [List.mem_dedup, List.mem_append] at hl
        rw [List.mem_filter, List.mem_dedup, List.mem_append]
        rcases hl with hl1 | hl2
        · rw [List.mem_filter, List.mem_filter] at hl1
          exact ⟨Or.inl (List.mem_filter.mpr ⟨hl1.1.1, hl1.2⟩), hl1.1.2⟩
        · rw [List.mem_filter, List.mem_filter] at hl2
          exact ⟨Or.inr (List.mem_filter.mpr ⟨hl2.1.1, hl2.2⟩), hl2.1.2⟩
      · simp only [treeWSize]; omega

private lemma restrictCNF_maxWidth {F : CNF} (v : Nat) (val : Bool) (w0 : Nat)
    (hw0 : ∀ c0 ∈ F, c0.length ≤ w0) :
    ∀ c0' ∈ restrictCNF v val F, c0'.length ≤ w0 := by
  intro c0' hc0'
  rw [restrictCNF, List.mem_filterMap] at hc0'
  rcases hc0' with ⟨c0, hc0, hrc⟩
  exact le_trans (restrictClause_length_le v val c0 c0' hrc) (hw0 c0 hc0)

private lemma bsw_treelike_aux :
    ∀ (M : Nat) (d : Nat) (F : CNF) (w0 : Nat),
      (∀ c0 ∈ F, c0.length ≤ w0) →
      (π : TreeResWProof F []) →
      d + treeWSize π ≤ M →
      treeWSize π < 2 ^ d →
      ∃ σ : TreeResWProof F [], treeWMaxWidth σ ≤ w0 + d := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ihM =>
    intro d F w0 hw0 π hM hlt
    cases d with
    | zero =>
      exfalso
      have hpos := treeWSize_pos π
      simp at hlt
      omega
    | succ d =>
      have stripWeaken : ∀ {c : Clause} (π0 : TreeResWProof F c), c = [] →
          (∀ {c0 : Clause}, c0 ∈ F → c0 = [] →
            ∃ σ : TreeResWProof F [], treeWMaxWidth σ ≤ w0 + (d + 1)) →
          (∃ (c1 c2 : Clause) (v : Nat) (π1 : TreeResWProof F c1) (π2 : TreeResWProof F c2),
            resolveOn v c1 c2 = [] ∧ treeWSize π1 + treeWSize π2 ≤ treeWSize π0) ∨
          (∃ σ : TreeResWProof F [], treeWMaxWidth σ ≤ w0 + (d + 1)) := by
        intro c π0 hc hleaf
        induction π0 with
        | leaf hmem => exact Or.inr (hleaf hmem hc)
        | weaken hsub π1 ih1 =>
          subst hc
          have hc1 : _ = [] :=
            List.eq_nil_iff_forall_not_mem.mpr (fun l hl => by simpa using hsub l hl)
          rcases ih1 hc1 with ⟨c1, c2, v, p1, p2, hres, hsz⟩ | hex
          · exact Or.inl ⟨c1, c2, v, p1, p2, hres, by simpa [treeWSize] using hsz⟩
          · exact Or.inr hex
        | node v π1 π2 =>
          exact Or.inl ⟨_, _, v, π1, π2, hc, le_refl _⟩
      have hleaf : ∀ {c0 : Clause}, c0 ∈ F → c0 = [] →
          ∃ σ : TreeResWProof F [], treeWMaxWidth σ ≤ w0 + (d + 1) := by
        intro c0 hmem hc0
        subst hc0
        refine ⟨.leaf hmem, ?_⟩
        simp only [treeWMaxWidth, List.length_nil]
        exact Nat.zero_le _
      rcases stripWeaken π rfl hleaf with ⟨c1, c2, v, π1, π2, hres, hsz⟩ | hex
      · have hnot1 : Literal.neg v ∉ c1 := by
          intro hneg1
          have hmem : Literal.neg v ∈ resolveOn v c1 c2 := by
            unfold resolveOn
            rw [List.mem_dedup, List.mem_append]
            exact Or.inl (List.mem_filter.mpr ⟨hneg1, by simp⟩)
          rw [hres] at hmem
          simp at hmem
        have hnot2 : Literal.pos v ∉ c2 := by
          intro hpos2
          have hmem : Literal.pos v ∈ resolveOn v c1 c2 := by
            unfold resolveOn
            rw [List.mem_dedup, List.mem_append]
            exact Or.inr (List.mem_filter.mpr ⟨hpos2, by simp⟩)
          rw [hres] at hmem
          simp at hmem
        have hc1_nil : c1.filter (· != Literal.pos v) = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro l hl
          have hmem : l ∈ resolveOn v c1 c2 := by
            unfold resolveOn
            rw [List.mem_dedup, List.mem_append]
            exact Or.inl hl
          rw [hres] at hmem
          simp at hmem
        have hc2_nil : c2.filter (· != Literal.neg v) = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro l hl
          have hmem : l ∈ resolveOn v c1 c2 := by
            unfold resolveOn
            rw [List.mem_dedup, List.mem_append]
            exact Or.inr hl
          rw [hres] at hmem
          simp at hmem
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        by_cases h1 : treeWSize π1 < 2 ^ d
        · obtain ⟨π1', hsz1'⟩ := restrictTreeWProof v false π1 hnot1
          have hπ1'_nil :
              c1.filter (· != (if false then Literal.neg v else Literal.pos v)) = [] := by
            simpa using hc1_nil
          let π1'' : TreeResWProof (restrictCNF v false F) [] :=
            TreeResWProof.weaken (fun l hl => by rw [hπ1'_nil] at hl; exact hl) π1'
          have hsz1'' : treeWSize π1'' ≤ treeWSize π1 := hsz1'
          have hM1 : d + treeWSize π1'' < M := by
            have := treeWSize_pos π2
            omega
          obtain ⟨σ1, hσ1⟩ := ihM (d + treeWSize π1'') hM1 d (restrictCNF v false F) w0
            (restrictCNF_maxWidth v false w0 hw0) π1'' (le_refl _) (by omega)
          let π_pos := liftRestrictedProof v false σ1
          have hπ_pos_w : treeWMaxWidth π_pos ≤ w0 + d + 1 :=
            liftRestrictedProof_width v false w0 hw0 σ1 (w0 + d) (by omega) hσ1
          obtain ⟨π2', hsz2'⟩ := restrictTreeWProof v true π2 hnot2
          have hπ2'_nil :
              c2.filter (· != (if true then Literal.neg v else Literal.pos v)) = [] := by
            simpa using hc2_nil
          let π2'' : TreeResWProof (restrictCNF v true F) [] :=
            TreeResWProof.weaken (fun l hl => by rw [hπ2'_nil] at hl; exact hl) π2'
          have hsz2'' : treeWSize π2'' ≤ treeWSize π2 := hsz2'
          have hM2 : (d + 1) + treeWSize π2'' < M := by
            have := treeWSize_pos π1
            omega
          obtain ⟨σ2, hσ2⟩ := ihM ((d + 1) + treeWSize π2'') hM2 (d + 1) (restrictCNF v true F) w0
            (restrictCNF_maxWidth v true w0 hw0) π2'' (le_refl _) (by omega)
          refine ⟨spliceUnitProof v true π_pos σ2, ?_⟩
          have hw0_le : w0 ≤ w0 + d + 1 := by omega
          exact spliceUnitProof_width v true π_pos w0 (w0 + d + 1) hw0 hw0_le hπ_pos_w σ2 hσ2
        · have h2 : treeWSize π2 < 2 ^ d := by omega
          obtain ⟨π2', hsz2'⟩ := restrictTreeWProof v true π2 hnot2
          have hπ2'_nil :
              c2.filter (· != (if true then Literal.neg v else Literal.pos v)) = [] := by
            simpa using hc2_nil
          let π2'' : TreeResWProof (restrictCNF v true F) [] :=
            TreeResWProof.weaken (fun l hl => by rw [hπ2'_nil] at hl; exact hl) π2'
          have hsz2'' : treeWSize π2'' ≤ treeWSize π2 := hsz2'
          have hM2 : d + treeWSize π2'' < M := by
            have := treeWSize_pos π1
            omega
          obtain ⟨σ2, hσ2⟩ := ihM (d + treeWSize π2'') hM2 d (restrictCNF v true F) w0
            (restrictCNF_maxWidth v true w0 hw0) π2'' (le_refl _) (by omega)
          let π_neg := liftRestrictedProof v true σ2
          have hπ_neg_w : treeWMaxWidth π_neg ≤ w0 + d + 1 :=
            liftRestrictedProof_width v true w0 hw0 σ2 (w0 + d) (by omega) hσ2
          obtain ⟨π1', hsz1'⟩ := restrictTreeWProof v false π1 hnot1
          have hπ1'_nil :
              c1.filter (· != (if false then Literal.neg v else Literal.pos v)) = [] := by
            simpa using hc1_nil
          let π1'' : TreeResWProof (restrictCNF v false F) [] :=
            TreeResWProof.weaken (fun l hl => by rw [hπ1'_nil] at hl; exact hl) π1'
          have hsz1'' : treeWSize π1'' ≤ treeWSize π1 := hsz1'
          have hM1 : (d + 1) + treeWSize π1'' < M := by
            have := treeWSize_pos π2
            omega
          obtain ⟨σ1, hσ1⟩ := ihM ((d + 1) + treeWSize π1'') hM1 (d + 1) (restrictCNF v false F) w0
            (restrictCNF_maxWidth v false w0 hw0) π1'' (le_refl _) (by omega)
          refine ⟨spliceUnitProof v false π_neg σ1, ?_⟩
          have hw0_le : w0 ≤ w0 + d + 1 := by omega
          exact spliceUnitProof_width v false π_neg w0 (w0 + d + 1) hw0 hw0_le hπ_neg_w σ1 hσ1
      · exact hex

/-- Theorem PNP-12a (Ben-Sasson–Wigderson Tree-Like Resolution Size–Width Tradeoff):
    If every clause in `F` has width `≤ w₀` and `F` admits a tree-like Resolution refutation `π`
    of size `< 2^d`, then `F` admits a tree-like Resolution refutation `σ` of width `≤ w₀ + d`.
    (Contrapositive: if every tree-like refutation of `F` requires width `> w₀ + d`, then every
    tree-like refutation of `F` has size `≥ 2^d`.) -/
theorem pnp_12a_bsw_treelike_size_width (F : CNF) (w0 d : Nat)
    (hw0 : ∀ c0 ∈ F, c0.length ≤ w0)
    (π : TreeResWProof F []) (hlt : treeWSize π < 2 ^ d) :
    ∃ σ : TreeResWProof F [], treeWMaxWidth σ ≤ w0 + d :=
  bsw_treelike_aux (d + treeWSize π) d F w0 hw0 π (le_refl _) hlt

end ComplexityBarriers.ProofComplexity
