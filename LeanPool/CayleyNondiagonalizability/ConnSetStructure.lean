/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.CayleyNondiagonalizability.PSL2Action

/-!
# The Cayley connection set

Decomposes the connection set into subclasses and proves their action formulas.
-/

@[expose] public section

namespace Razafimahatratra2612

section UnipotentParam

variable {F : Type*} [Field F]

/-- The unipotent determinant-one matrix with exponent-scaled parameters. -/
def uMatPow (r a c : F) : SL2 F :=
  ⟨!![1 - r * a * c, r * a ^ 2; -(r * c ^ 2), 1 + r * a * c], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring⟩

/-- The projective special linear class of the exponent-scaled unipotent matrix. -/
def uElemPow (r a c : F) : PSL2 F :=
  QuotientGroup.mk (uMatPow r a c)

/-- The unipotent class representative determined by the two field parameters. -/
def uElem (a c : F) : PSL2 F :=
  uElemPow 1 a c

lemma uMatPow_zero (a c : F) : uMatPow 0 a c = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [uMatPow]

lemma uMatPow_add (r s a c : F) : uMatPow (r + s) a c = uMatPow r a c * uMatPow s a c := by
  apply Subtype.ext
  ext i j
  change (uMatPow (r + s) a c).val i j = ((uMatPow r a c).val * (uMatPow s a c).val) i j
  fin_cases i <;> fin_cases j <;>
    simp [uMatPow, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma uMatPow_neg (r a c : F) : (uMatPow r a c)⁻¹ = uMatPow (-r) a c := by
  apply inv_eq_of_mul_eq_one_right
  rw [← uMatPow_add, add_neg_cancel, uMatPow_zero]

lemma uElemPow_zero (a c : F) : uElemPow 0 a c = 1 := by
  rw [uElemPow, uMatPow_zero]; rfl

lemma uElemPow_add (r s a c : F) : uElemPow (r + s) a c = uElemPow r a c * uElemPow s a c := by
  rw [uElemPow, uElemPow, uElemPow, uMatPow_add]; rfl

lemma uElemPow_neg (r a c : F) : (uElemPow r a c)⁻¹ = uElemPow (-r) a c := by
  rw [uElemPow, uElemPow, ← QuotientGroup.mk_inv, uMatPow_neg]

lemma uElemPow_npow (n : ℕ) (a c : F) : (uElem a c) ^ n = uElemPow (n : F) a c := by
  induction n with
  | zero => simp [uElemPow_zero]
  | succ k ih =>
    rw [pow_succ, ih, uElem, ← uElemPow_add, Nat.cast_succ]

lemma uElemPow_zpow (n : ℤ) (a c : F) : (uElem a c) ^ n = uElemPow (n : F) a c := by
  cases n with
  | ofNat k => simpa using uElemPow_npow k a c
  | negSucc k => simp only [zpow_negSucc, uElemPow_npow, uElemPow_neg, Int.cast_negSucc]

lemma conj_hPowSL (M : SL2 F) (r : F) :
    M * hPowSL r * M⁻¹ = uMatPow r (M.val 0 0) (M.val 1 0) := by
  have hd := det_sl2 M
  have hinv := sl2_inv_val M
  have hpow : (hPowSL r).val = !![1, r; 0, 1] := rfl
  apply Subtype.ext
  ext i j
  change ((M.val * (hPowSL r).val) * (M⁻¹).val) i j = (uMatPow r (M.val 0 0) (M.val 1 0)).val i j
  fin_cases i <;> fin_cases j <;>
    simp [hinv, hpow, uMatPow, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hd
  · ring
  · ring
  · linear_combination hd

lemma conj_hElem (M : SL2 F) :
    (QuotientGroup.mk M : PSL2 F) * hElem F * (QuotientGroup.mk M)⁻¹ =
      uElem (M.val 0 0) (M.val 1 0) := by
  rw [hElem, ← hPowSL_one, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, conj_hPowSL, uElem, uElemPow]

lemma exists_sl2_first_col {a c : F} (h : a ≠ 0 ∨ c ≠ 0) :
    ∃ M : SL2 F, M.val 0 0 = a ∧ M.val 1 0 = c := by
  by_cases ha : a = 0
  · have hc : c ≠ 0 := h.resolve_left (not_not.mpr ha)
    refine ⟨⟨!![0, -c⁻¹; c, 0], by simp [Matrix.det_fin_two, inv_mul_cancel₀ hc]⟩, ?_, ?_⟩
    · simp [ha]
    · simp
  · refine ⟨⟨!![a, 0; c, a⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ ha]⟩, ?_, ?_⟩
    · simp
    · simp

/-- The conjugacy class `𝒰 = h^{G_q}` of `hElem F` in `PSL₂(F)`. -/
def unipClass (F : Type*) [Field F] : Set (PSL2 F) :=
  { x | ∃ g : PSL2 F, x = g * hElem F * g⁻¹ }

lemma mem_unipClass_iff (x : PSL2 F) :
    x ∈ unipClass F ↔ ∃ a c : F, (a ≠ 0 ∨ c ≠ 0) ∧ x = uElem a c := by
  constructor
  · rintro ⟨g, rfl⟩
    rcases QuotientGroup.mk_surjective g with ⟨M, rfl⟩
    rw [conj_hElem]
    refine ⟨M.val 0 0, M.val 1 0, ?_, rfl⟩
    by_contra h0
    push Not at h0
    have hd := det_sl2 M
    rw [h0.1, h0.2] at hd
    simp at hd
  · rintro ⟨a, c, hac, rfl⟩
    rcases exists_sl2_first_col hac with ⟨M, hM0, hM1⟩
    refine ⟨QuotientGroup.mk M, ?_⟩
    rw [conj_hElem, hM0, hM1]

lemma uElemPow_eq_iff (h2 : (2 : F) ≠ 0) {r : F} (hr : r ≠ 0) (a c a' c' : F) :
    uElemPow r a c = uElemPow r a' c' ↔ (a' = a ∧ c' = c) ∨ (a' = -a ∧ c' = -c) := by
  rw [uElemPow, uElemPow, psl2_mk_eq_iff]
  constructor
  · rintro (h | h)
    · have h01 : r * a ^ 2 = r * a' ^ 2 := congrArg (fun X : SL2 F => X.val 0 1) h
      have h10 : -(r * c ^ 2) = -(r * c' ^ 2) := congrArg (fun X : SL2 F => X.val 1 0) h
      have h00 : 1 - r * a * c = 1 - r * a' * c' := congrArg (fun X : SL2 F => X.val 0 0) h
      have ha2 : a' ^ 2 = a ^ 2 := (mul_left_cancel₀ hr h01).symm
      have hc2 : c' ^ 2 = c ^ 2 := (mul_left_cancel₀ hr (neg_inj.mp h10)).symm
      have hac : a' * c' = a * c := by
        have : r * (a' * c') = r * (a * c) := by linear_combination h00
        exact mul_left_cancel₀ hr this
      have ha_cases : a' = a ∨ a' = -a := by
        have : (a' - a) * (a' + a) = 0 := by linear_combination ha2
        rcases mul_eq_zero.mp this with h1 | h2'
        · left; exact sub_eq_zero.mp h1
        · right; exact eq_neg_of_add_eq_zero_left h2'
      have hc_cases : c' = c ∨ c' = -c := by
        have : (c' - c) * (c' + c) = 0 := by linear_combination hc2
        rcases mul_eq_zero.mp this with h1 | h2'
        · left; exact sub_eq_zero.mp h1
        · right; exact eq_neg_of_add_eq_zero_left h2'
      rcases ha_cases with rfl | rfl <;> rcases hc_cases with rfl | rfl
      · left; exact ⟨rfl, rfl⟩
      · have h2ac : (2 : F) * (a' * c) = 0 := by linear_combination -hac
        rcases mul_eq_zero.mp ((mul_eq_zero.mp h2ac).resolve_left h2) with ha0 | hc0
        · right; simp [ha0]
        · left; simp [hc0]
      · have h2ac : (2 : F) * (a * c') = 0 := by linear_combination -hac
        rcases mul_eq_zero.mp ((mul_eq_zero.mp h2ac).resolve_left h2) with ha0 | hc0
        · left; simp [ha0]
        · right; simp [hc0]
      · right; exact ⟨rfl, rfl⟩
    · exfalso
      have h00 : 1 - r * a * c = -(1 - r * a' * c') := congrArg (fun X : SL2 F => X.val 0 0) h
      have h11 : 1 + r * a * c = -(1 + r * a' * c') := congrArg (fun X : SL2 F => X.val 1 1) h
      have h4 : (2 : F) * (2 : F) = 0 := by linear_combination h00 + h11
      exact h2 ((mul_eq_zero.mp h4).elim id id)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · left; rfl
    · left
      ext i j; fin_cases i <;> fin_cases j <;> simp [uMatPow]

lemma uElemPow_eq_one_iff (h2 : (2 : F) ≠ 0) {r a c : F} (hac : a ≠ 0 ∨ c ≠ 0) :
    uElemPow r a c = 1 ↔ r = 0 := by
  constructor
  · intro h
    rw [uElemPow, show (1 : PSL2 F) = QuotientGroup.mk 1 from rfl, psl2_mk_eq_iff] at h
    rcases h with h | h
    · have h01 : r * a ^ 2 = 0 := congrArg (fun X : SL2 F => X.val 0 1) h
      have h10 : -(r * c ^ 2) = 0 := congrArg (fun X : SL2 F => X.val 1 0) h
      rcases hac with ha | hc
      · exact (mul_eq_zero.mp h01).resolve_right (pow_ne_zero 2 ha)
      · exact (mul_eq_zero.mp (neg_eq_zero.mp h10)).resolve_right (pow_ne_zero 2 hc)
    · exfalso
      have h00 : 1 - r * a * c = -1 := congrArg (fun X : SL2 F => X.val 0 0) h
      have h11 : 1 + r * a * c = -1 := congrArg (fun X : SL2 F => X.val 1 1) h
      have h4 : (2 : F) * (2 : F) = 0 := by linear_combination h00 + h11
      exact h2 ((mul_eq_zero.mp h4).elim id id)
  · rintro rfl
    exact uElemPow_zero a c

lemma unip_pow_three_eq_one_iff (h2 : (2 : F) ≠ 0) {x : PSL2 F} (hx : x ∈ unipClass F) :
    x ^ (3 : ℤ) = 1 ↔ (3 : F) = 0 := by
  rcases (mem_unipClass_iff x).mp hx with ⟨a, c, hac, rfl⟩
  rw [uElemPow_zpow]
  simpa using uElemPow_eq_one_iff h2 (r := (3 : F)) hac

lemma pslPerm_uElemPow_none [DecidableEq F] (r a c : F) :
    pslPerm F (uElemPow r a c) none =
      if r * c ^ 2 = 0 then none else some ((1 - r * a * c) / (-(r * c ^ 2))) := by
  rw [uElemPow, pslPerm_mk]
  simp [slAct, uMatPow]

end UnipotentParam

section ConnSetBranches

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
lemma mem_connSet_iff_unip (g k : PSL2 F) :
    (g, k) ∈ connSet F ↔
      ∃ x ∈ unipClass F,
        (g, k) = (x, x⁻¹) ∨ (g, k) = (x, x ^ (2 : ℤ)) ∨ (g, k) = (x ^ (-2 : ℤ), x⁻¹) := by
  have horb : ∀ x : PSL2 F,
      (x * hElem F * x⁻¹, x * (hElem F)⁻¹ * x⁻¹) =
        (x * hElem F * x⁻¹, (x * hElem F * x⁻¹)⁻¹) := fun x =>
    Prod.ext rfl (by group)
  have hpsi1 : ∀ u : PSL2 F, psi (u, u⁻¹) = (u, u ^ (2 : ℤ)) := fun u => by
    simp only [psi, inv_inv, Prod.mk.injEq, true_and]
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq]
  have hpsi2 : ∀ u : PSL2 F, psi (psi (u, u⁻¹)) = (u ^ (-2 : ℤ), u⁻¹) := fun u => by
    rw [hpsi1]
    simp only [psi, Prod.mk.injEq]
    constructor
    · rw [zpow_neg]
    · group
  simp only [connSet, orbitO, unipClass, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image,
    Function.comp_apply]
  constructor
  · rintro ((⟨x, h⟩ | ⟨p, ⟨x, rfl⟩, h⟩) | ⟨p, ⟨x, rfl⟩, h⟩)
    · refine ⟨x * hElem F * x⁻¹, ⟨x, rfl⟩, Or.inl ?_⟩
      rwa [horb] at h
    · refine ⟨x * hElem F * x⁻¹, ⟨x, rfl⟩, Or.inr (Or.inl ?_)⟩
      rw [horb, hpsi1] at h; exact h.symm
    · refine ⟨x * hElem F * x⁻¹, ⟨x, rfl⟩, Or.inr (Or.inr ?_)⟩
      rw [horb, hpsi2] at h; exact h.symm
  · rintro ⟨u, ⟨x, rfl⟩, h | h | h⟩
    · left; left; refine ⟨x, ?_⟩; rwa [horb]
    · left; right; refine ⟨(x * hElem F * x⁻¹, x * (hElem F)⁻¹ * x⁻¹), ⟨x, rfl⟩, ?_⟩
      rw [horb, hpsi1]; exact h.symm
    · right; refine ⟨(x * hElem F * x⁻¹, x * (hElem F)⁻¹ * x⁻¹), ⟨x, rfl⟩, ?_⟩
      rw [horb, hpsi2]; exact h.symm

omit [Fintype F] [DecidableEq F] in
lemma connSet_swap_inv (u v : PSL2 F) :
    (u, v) ∈ connSet F ↔ (v⁻¹, u⁻¹) ∈ connSet F := by
  have fwd : ∀ a b : PSL2 F, (a, b) ∈ connSet F → (b⁻¹, a⁻¹) ∈ connSet F := by
    intro a b hab
    rw [mem_connSet_iff_unip] at hab ⊢
    rcases hab with ⟨x, hx, h | h | h⟩
    · rcases Prod.mk.inj h with ⟨ha, hb⟩
      rw [ha, hb]
      exact ⟨x, hx, Or.inl (by simp)⟩
    · rcases Prod.mk.inj h with ⟨ha, hb⟩
      rw [ha, hb]
      refine ⟨x, hx, Or.inr (Or.inr ?_)⟩
      simp [zpow_neg]
    · rcases Prod.mk.inj h with ⟨ha, hb⟩
      rw [ha, hb]
      refine ⟨x, hx, Or.inr (Or.inl ?_)⟩
      simp [zpow_neg]
  exact ⟨fwd u v, fun h => by simpa using fwd v⁻¹ u⁻¹ h⟩

omit [Fintype F] [DecidableEq F] in
lemma connSet_conj (g u v : PSL2 F) :
    (u, v) ∈ connSet F → (g * u * g⁻¹, g * v * g⁻¹) ∈ connSet F := by
  intro h
  rw [mem_connSet_iff_unip] at h ⊢
  rcases h with ⟨x, ⟨y, rfl⟩, h | h | h⟩
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    refine ⟨(g * y) * hElem F * (g * y)⁻¹, ⟨g * y, rfl⟩, Or.inl ?_⟩
    exact Prod.ext (by group) (by group)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    refine ⟨(g * y) * hElem F * (g * y)⁻¹, ⟨g * y, rfl⟩, Or.inr (Or.inl ?_)⟩
    refine Prod.ext (by group) ?_
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, zpow_natCast, sq, sq]
    group
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    refine ⟨(g * y) * hElem F * (g * y)⁻¹, ⟨g * y, rfl⟩, Or.inr (Or.inr ?_)⟩
    refine Prod.ext ?_ (by group)
    rw [zpow_neg, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, zpow_natCast, sq, sq]
    group

/-- The branch exponent list `ℬ` from Lemma 2(2) of the pinned research note. -/
def branches (F : Type*) [Field F] [DecidableEq F] : List (ℤ × ℤ) :=
  if (3 : F) = 0 then [(1, -1)] else [(1, -1), (1, 2), (-2, -1)]

omit [Fintype F] in
lemma mem_branches_cases {α β : ℤ} (hab : (α, β) ∈ branches F) :
    (α = 1 ∧ β = -1) ∨ (α = 1 ∧ β = 2) ∨ (α = -2 ∧ β = -1) := by
  unfold branches at hab
  split_ifs at hab
  · exact Or.inl (by simpa using hab)
  · simpa using hab

omit [Fintype F] in
lemma branch_exponents_distinct {α β : ℤ} (hab : (α, β) ∈ branches F) (h2 : (2 : F) ≠ 0) :
    (α : F) ≠ 0 ∧ (β : F) ≠ 0 ∧ (α : F) ≠ (β : F) := by
  rcases mem_branches_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast
  · exact ⟨one_ne_zero, neg_ne_zero.mpr one_ne_zero, fun h => h2 (by linear_combination h)⟩
  · exact ⟨one_ne_zero, h2, fun h => one_ne_zero (by linear_combination -h)⟩
  · exact ⟨neg_ne_zero.mpr h2, neg_ne_zero.mpr one_ne_zero,
      fun h => one_ne_zero (by linear_combination -h)⟩

/-- Number of distinct branches of the connection set in the given characteristic. -/
def branchCount (F : Type*) [Field F] [DecidableEq F] : ℕ :=
  (branches F).length

omit [Fintype F] in
lemma branchCount_pos : 0 < branchCount F := by
  unfold branchCount branches
  split_ifs <;> simp

omit [Fintype F] in
lemma branchCount_ne_zero_rat : (branchCount F : ℚ) ≠ 0 := by
  exact_mod_cast branchCount_pos (F := F) |>.ne'

/-- The unipotent conjugacy class of the distinguished element as a finite set. -/
noncomputable def unipFinset (F : Type*) [Field F] [Fintype (PSL2 F)] : Finset (PSL2 F) :=
  open scoped Classical in Finset.univ.filter (fun x : PSL2 F => x ∈ unipClass F)

/-- The Cayley connection set as a finite set. -/
noncomputable def connFinset (F : Type*) [Field F] [Fintype (PSL2 F)] :
    Finset (PSL2 F × PSL2 F) :=
  open scoped Classical in Finset.univ.filter (fun p : PSL2 F × PSL2 F => p ∈ connSet F)

omit [Fintype F] [DecidableEq F] in
lemma mem_unipFinset [Fintype (PSL2 F)] {x : PSL2 F} :
    x ∈ unipFinset F ↔ x ∈ unipClass F := by
  classical simp [unipFinset]

omit [Fintype F] [DecidableEq F] in
lemma mem_connFinset [Fintype (PSL2 F)] {p : PSL2 F × PSL2 F} :
    p ∈ connFinset F ↔ p ∈ connSet F := by
  classical simp [connFinset]

lemma two_mul_sum_unip (hq : Fintype.card F % 4 = 3)
    [Fintype (PSL2 F)] (f : PSL2 F → ℚ) :
    2 * ∑ x ∈ unipFinset F, f x =
      ∑ p ∈ Finset.univ.erase ((0 : F), (0 : F)), f (uElem p.1 p.2) := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_mod4 hq
  set U := unipFinset F
  set D := Finset.univ.erase ((0 : F), (0 : F))
  have hpart : ∑ p ∈ D, f (uElem p.1 p.2) =
      ∑ x ∈ U, ∑ p ∈ D.filter (fun p => uElem p.1 p.2 = x), f (uElem p.1 p.2) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, D, U, mem_unipFinset, Finset.mem_erase,
        Finset.mem_univ, and_true]
      constructor
      · intro hp
        have hne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
          by_contra h0; push Not at h0; exact hp (Prod.ext h0.1 h0.2)
        exact ⟨uElem p.1 p.2, (mem_unipClass_iff _).mpr ⟨p.1, p.2, hne, rfl⟩, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    · intro x₁ _ x₂ _ hne
      exact Finset.disjoint_filter.mpr fun p _ h1 h2 => hne (h1.symm.trans h2)
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x ∈ unipClass F := mem_unipFinset.mp hx
  rcases (mem_unipClass_iff x).mp hx' with ⟨a, c, hac, rfl⟩
  have hfib : D.filter (fun p => uElem p.1 p.2 = uElem a c) = {(a, c), (-a, -c)} := by
    ext ⟨a', c'⟩
    simp only [D, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, uElem,
      uElemPow_eq_iff h2 one_ne_zero]
    constructor
    · rintro ⟨_, h⟩
      rcases h with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · left; exact ⟨h1.symm, h2'.symm⟩
      · right; exact ⟨by linear_combination h1, by linear_combination h2'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨fun h => by rcases Prod.mk.inj h with ⟨h1, h2'⟩; exact hac.elim (· h1) (· h2'),
          Or.inl ⟨rfl, rfl⟩⟩
      · refine ⟨fun h => ?_, Or.inr ⟨by ring, by ring⟩⟩
        rcases Prod.mk.inj h with ⟨h1, h2'⟩
        exact hac.elim (· (neg_eq_zero.mp h1)) (· (neg_eq_zero.mp h2'))
  have hpair : (a, c) ≠ (-a, -c) := by
    intro h
    rcases Prod.mk.inj h with ⟨ha, hc⟩
    rcases hac with ha0 | hc0
    · have : (2 : F) * a = 0 := by linear_combination ha
      exact ha0 ((mul_eq_zero.mp this).resolve_left h2)
    · have : (2 : F) * c = 0 := by linear_combination hc
      exact hc0 ((mul_eq_zero.mp this).resolve_left h2)
  rw [hfib, Finset.sum_pair hpair]
  have hneg_eq : uElem (-a) (-c) = uElem a c :=
    (uElemPow_eq_iff h2 one_ne_zero (-a) (-c) a c).mpr (Or.inr ⟨by ring, by ring⟩)
  rw [hneg_eq]
  ring

omit [DecidableEq F] in
lemma card_unipClass_rat (hq : Fintype.card F % 4 = 3)
    [Fintype (PSL2 F)] :
    ((unipFinset F).card : ℚ) =
      ((Fintype.card F : ℚ) ^ 2 - 1) / 2 := by
  classical
  have h := two_mul_sum_unip hq (fun _ : PSL2 F => (1 : ℚ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ ((0 : F), (0 : F))),
    Finset.card_univ, Fintype.card_prod] at h
  have h1 : 1 ≤ Fintype.card F * Fintype.card F := by
    have := card_ge_three hq; nlinarith
  rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_one] at h
  linarith

lemma sum_connSet_eq (hq : Fintype.card F % 4 = 3)
    [Fintype (PSL2 F)] (f : PSL2 F × PSL2 F → ℚ) :
    ∑ p ∈ connFinset F, f p =
      ((branches F).map (fun ab =>
        ∑ x ∈ unipFinset F, f (x ^ ab.1, x ^ ab.2))).sum := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_mod4 hq
  set U := unipFinset F
  set C := connFinset F
  set S1 := U.image (fun x => (x ^ (1 : ℤ), x ^ (-1 : ℤ)))
  set S2 := U.image (fun x => (x ^ (1 : ℤ), x ^ (2 : ℤ)))
  set S3 := U.image (fun x => (x ^ (-2 : ℤ), x ^ (-1 : ℤ)))
  have hC_eq : C = S1 ∪ S2 ∪ S3 := by
    ext ⟨g, k⟩
    simp only [C, S1, S2, S3, U, mem_connFinset, mem_unipFinset,
      Finset.mem_union, Finset.mem_image, mem_connSet_iff_unip, zpow_one, zpow_neg_one]
    constructor
    · rintro ⟨x, hx, h | h | h⟩
      · left; left; exact ⟨x, hx, h.symm⟩
      · left; right; exact ⟨x, hx, h.symm⟩
      · right; exact ⟨x, hx, h.symm⟩
    · rintro ((⟨x, hx, h⟩ | ⟨x, hx, h⟩) | ⟨x, hx, h⟩)
      · exact ⟨x, hx, Or.inl h.symm⟩
      · exact ⟨x, hx, Or.inr (Or.inl h.symm)⟩
      · exact ⟨x, hx, Or.inr (Or.inr h.symm)⟩
  have hinj1 : Set.InjOn (fun x : PSL2 F => (x ^ (1 : ℤ), x ^ (-1 : ℤ))) U := fun x _ y _ h => by
    simpa using (Prod.mk.inj h).1
  have hinj2 : Set.InjOn (fun x : PSL2 F => (x ^ (1 : ℤ), x ^ (2 : ℤ))) U := fun x _ y _ h => by
    simpa using (Prod.mk.inj h).1
  have hinj3 : Set.InjOn (fun x : PSL2 F => (x ^ (-2 : ℤ), x ^ (-1 : ℤ))) U := fun x _ y _ h => by
    exact inv_injective (by simpa using (Prod.mk.inj h).2)
  unfold branches
  by_cases h3 : (3 : F) = 0
  · simp only [h3, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hS2 : S2 = S1 := by
      ext p; simp only [S1, S2, Finset.mem_image, U, mem_unipFinset]
      refine exists_congr fun x => and_congr_right fun hx => ?_
      have hx3 : x ^ (3 : ℤ) = 1 := (unip_pow_three_eq_one_iff h2 hx).mpr h3
      have h2m1 : x ^ (2 : ℤ) = x ^ (-1 : ℤ) := by
        calc x ^ (2 : ℤ) = x ^ (3 : ℤ) * x ^ (-1 : ℤ) := by rw [← zpow_add]; norm_num
          _ = 1 * x ^ (-1 : ℤ) := by rw [hx3]
          _ = x ^ (-1 : ℤ) := one_mul _
      rw [h2m1]
    have hS3 : S3 = S1 := by
      ext p; simp only [S1, S3, Finset.mem_image, U, mem_unipFinset]
      refine exists_congr fun x => and_congr_right fun hx => ?_
      have hx3 : x ^ (3 : ℤ) = 1 := (unip_pow_three_eq_one_iff h2 hx).mpr h3
      have hm2 : x ^ (-2 : ℤ) = x ^ (1 : ℤ) := by
        calc x ^ (-2 : ℤ) = x ^ (-3 : ℤ) * x ^ (1 : ℤ) := by rw [← zpow_add]; norm_num
          _ = (x ^ (3 : ℤ))⁻¹ * x ^ (1 : ℤ) := by rw [zpow_neg]
          _ = 1⁻¹ * x ^ (1 : ℤ) := by rw [hx3]
          _ = x ^ (1 : ℤ) := by simp
      rw [hm2]
    rw [hC_eq, hS2, hS3, Finset.union_self, Finset.union_self]
    exact Finset.sum_image hinj1
  · simp only [h3, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨y, hy, hxy⟩
      rcases Prod.mk.inj hxy with ⟨h1, h2'⟩
      simp only [zpow_one] at h1
      subst h1
      have hx3 : y ^ (3 : ℤ) = 1 := by
        calc y ^ (3 : ℤ) = y ^ (2 : ℤ) * (y ^ (-1 : ℤ))⁻¹ := by
              rw [← zpow_neg, ← zpow_add]; norm_num
          _ = y ^ (-1 : ℤ) * (y ^ (-1 : ℤ))⁻¹ := by rw [h2']
          _ = 1 := mul_inv_cancel _
      exact h3 ((unip_pow_three_eq_one_iff h2 (mem_unipFinset.mp hy)).mp hx3)
    have hd13 : Disjoint S1 S3 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp3
      rcases Finset.mem_image.mp hp1 with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hp3 with ⟨y, hy, hxy⟩
      rcases Prod.mk.inj hxy with ⟨h1, h2'⟩
      have hxy_eq : y = x := inv_injective (by simpa using h2')
      subst hxy_eq
      have hx3 : y ^ (3 : ℤ) = 1 := by
        calc y ^ (3 : ℤ) = y ^ (1 : ℤ) * (y ^ (-2 : ℤ))⁻¹ := by
              rw [← zpow_neg, ← zpow_add]; norm_num
          _ = y ^ (-2 : ℤ) * (y ^ (-2 : ℤ))⁻¹ := by rw [← h1]
          _ = 1 := mul_inv_cancel _
      exact h3 ((unip_pow_three_eq_one_iff h2 (mem_unipFinset.mp hy)).mp hx3)
    have hd23 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]
      intro p hp2 hp3
      rcases Finset.mem_image.mp hp2 with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hp3 with ⟨y, hy, hxy⟩
      rcases Prod.mk.inj hxy with ⟨h1, h2'⟩
      simp only [zpow_one] at h1
      have hy3 : y ^ (3 : ℤ) = 1 := by
        have h4 : y ^ (-4 : ℤ) = y ^ (-1 : ℤ) := by
          calc y ^ (-4 : ℤ) = (y ^ (-2 : ℤ)) ^ (2 : ℤ) := by rw [← zpow_mul]; norm_num
            _ = x ^ (2 : ℤ) := by rw [h1]
            _ = y ^ (-1 : ℤ) := h2'.symm
        calc y ^ (3 : ℤ) = y ^ (-1 : ℤ) * (y ^ (-4 : ℤ))⁻¹ := by
              rw [← zpow_neg, ← zpow_add]; norm_num
          _ = y ^ (-1 : ℤ) * (y ^ (-1 : ℤ))⁻¹ := by rw [h4]
          _ = 1 := mul_inv_cancel _
      exact h3 ((unip_pow_three_eq_one_iff h2 (mem_unipFinset.mp hy)).mp hy3)
    rw [hC_eq, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.sum_union hd12, Finset.sum_image hinj1, Finset.sum_image hinj2,
      Finset.sum_image hinj3, add_assoc]

end ConnSetBranches

end Razafimahatratra2612

end
