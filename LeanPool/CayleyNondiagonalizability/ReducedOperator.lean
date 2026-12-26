/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.CayleyNondiagonalizability.ConnSetStructure

/-!
# The reduced adjacency operator

Reduces group convolution to an operator on pairs of projective-line points.
-/

@[expose] public section

namespace Razafimahatratra2612

/-- Rational-valued functions on ordered pairs of projective-line points. -/
abbrev WSpace (F : Type*) : Type _ := PG1 F × PG1 F → ℚ

section OperatorsAndOrbits

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Inner product on `W = ℚ^{PG₁(q) × PG₁(q)}`. -/
def ip (φ₁ φ₂ : WSpace F) : ℚ :=
  ∑ p : PG1 F × PG1 F, φ₁ p * φ₂ p

/-- Coordinate swap involution `(τ φ)(P, Q) = φ(Q, P)`. -/
def tauOp (φ : WSpace F) : WSpace F :=
  fun p => φ (p.2, p.1)

/-- Diagonal left action `(Δ(g) φ)(P, Q) = φ(g⁻¹ • P, g⁻¹ • Q)`. -/
noncomputable def diagAct (g : PSL2 F) (φ : WSpace F) : WSpace F :=
  fun p => φ (pslPerm F g⁻¹ p.1, pslPerm F g⁻¹ p.2)

/-- Branch operator `T_{(α, β)}`. -/
noncomputable def branchOperator [Fintype (PSL2 F)]
    (α β : ℤ) (φ : WSpace F) : WSpace F :=
  fun p => ∑ x ∈ unipFinset F,
    φ (pslPerm F (x ^ α) p.1, pslPerm F (x ^ β) p.2)

/-- Full reduced operator `T`. -/
noncomputable def TOp [Fintype (PSL2 F)]
    (φ : WSpace F) : WSpace F :=
  fun p => ∑ uv ∈ connFinset F,
    φ (pslPerm F uv.1 p.1, pslPerm F uv.2 p.2)

omit [Field F] [DecidableEq F] in
lemma ip_comm (φ₁ φ₂ : WSpace F) : ip φ₁ φ₂ = ip φ₂ φ₁ := by
  unfold ip
  refine Finset.sum_congr rfl fun p _ => mul_comm _ _

omit [Field F] [DecidableEq F] in
lemma ip_add_left (φ₁ φ₂ ψ : WSpace F) :
    ip (fun p => φ₁ p + φ₂ p) ψ = ip φ₁ ψ + ip φ₂ ψ := by
  unfold ip
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => add_mul _ _ _

omit [Field F] [DecidableEq F] in
lemma ip_smul_left (c : ℚ) (φ ψ : WSpace F) :
    ip (fun p => c * φ p) ψ = c * ip φ ψ := by
  unfold ip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => mul_assoc _ _ _

omit [Field F] [DecidableEq F] in
lemma ip_tauOp (φ₁ φ₂ : WSpace F) : ip (tauOp φ₁) (tauOp φ₂) = ip φ₁ φ₂ := by
  unfold ip tauOp
  exact Equiv.sum_comp (Equiv.prodComm (PG1 F) (PG1 F)) (fun p => φ₁ p * φ₂ p)

omit [Field F] [DecidableEq F] [Fintype F] in
lemma tauOp_tauOp (φ : WSpace F) : tauOp (tauOp φ) = φ := by
  funext ⟨P, Q⟩; rfl

lemma ip_diagAct (g : PSL2 F) (φ₁ φ₂ : WSpace F) :
    ip (diagAct g φ₁) φ₂ = ip φ₁ (diagAct g⁻¹ φ₂) := by
  unfold ip diagAct
  let e : PG1 F × PG1 F ≃ PG1 F × PG1 F :=
    Equiv.prodCongr (pslPerm F g⁻¹) (pslPerm F g⁻¹)
  calc ∑ p : PG1 F × PG1 F, φ₁ (pslPerm F g⁻¹ p.1, pslPerm F g⁻¹ p.2) * φ₂ p
      = ∑ p : PG1 F × PG1 F, φ₁ (e p) * φ₂ (e.symm (e p)) := by
          refine Finset.sum_congr rfl fun ⟨P, Q⟩ _ => by rw [Equiv.symm_apply_apply]; rfl
    _ = ∑ q : PG1 F × PG1 F, φ₁ q * φ₂ (e.symm q) :=
          Equiv.sum_comp e (fun q => φ₁ q * φ₂ (e.symm q))
    _ = ∑ q : PG1 F × PG1 F, φ₁ q * φ₂ (pslPerm F g⁻¹⁻¹ q.1, pslPerm F g⁻¹⁻¹ q.2) := by
          refine Finset.sum_congr rfl fun ⟨P, Q⟩ _ => ?_
          simp [e, map_inv, Equiv.Perm.inv_def]

omit [Fintype F] in
lemma diagAct_one (φ : WSpace F) : diagAct (1 : PSL2 F) φ = φ := by
  funext ⟨P, Q⟩; simp [diagAct]

omit [Fintype F] in
lemma diagAct_mul (g₁ g₂ : PSL2 F) (φ : WSpace F) :
    diagAct (g₁ * g₂) φ = diagAct g₁ (diagAct g₂ φ) := by
  funext ⟨P, Q⟩
  simp [diagAct, mul_inv_rev, map_mul, Equiv.Perm.mul_apply]

omit [Fintype F] in
lemma diagAct_tauOp (g : PSL2 F) (φ : WSpace F) :
    diagAct g (tauOp φ) = tauOp (diagAct g φ) := by
  funext ⟨P, Q⟩; rfl

lemma TOp_eq_sum_branches (hq : Fintype.card F % 4 = 3)
    [Fintype (PSL2 F)] (φ : WSpace F) (p : PG1 F × PG1 F) :
    TOp φ p = ((branches F).map (fun ab => branchOperator ab.1 ab.2 φ p)).sum := by
  unfold TOp branchOperator
  exact sum_connSet_eq hq (fun uv => φ (pslPerm F uv.1 p.1, pslPerm F uv.2 p.2))

/-- The adjoint identity `T^* = τ T τ`, derived after Lemma 2 in §2 of the pinned note. -/
lemma ip_TOp_eq [Fintype (PSL2 F)] (φ₁ φ₂ : WSpace F) :
    ip (TOp φ₁) φ₂ = ip φ₁ (tauOp (TOp (tauOp φ₂))) := by
  unfold ip TOp tauOp
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  set C := connFinset F
  have h1 : ∀ uv : PSL2 F × PSL2 F,
      ∑ p : PG1 F × PG1 F, φ₁ (pslPerm F uv.1 p.1, pslPerm F uv.2 p.2) * φ₂ p =
        ∑ q : PG1 F × PG1 F, φ₁ q * φ₂ (pslPerm F uv.1⁻¹ q.1, pslPerm F uv.2⁻¹ q.2) := by
    intro uv
    let e : PG1 F × PG1 F ≃ PG1 F × PG1 F :=
      Equiv.prodCongr (pslPerm F uv.1) (pslPerm F uv.2)
    calc ∑ p : PG1 F × PG1 F, φ₁ (e p) * φ₂ p
        = ∑ p : PG1 F × PG1 F, φ₁ (e p) * φ₂ (e.symm (e p)) := by
            refine Finset.sum_congr rfl fun ⟨P, Q⟩ _ => by rw [Equiv.symm_apply_apply]
      _ = ∑ q : PG1 F × PG1 F, φ₁ q * φ₂ (e.symm q) :=
            Equiv.sum_comp e (fun q => φ₁ q * φ₂ (e.symm q))
      _ = ∑ q : PG1 F × PG1 F, φ₁ q * φ₂ (pslPerm F uv.1⁻¹ q.1, pslPerm F uv.2⁻¹ q.2) := by
            refine Finset.sum_congr rfl fun ⟨P, Q⟩ _ => by simp [e, map_inv, Equiv.Perm.inv_def]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨P, Q⟩ _ => ?_
  refine Finset.sum_bij (fun uv _ => (uv.2⁻¹, uv.1⁻¹)) ?_ ?_ ?_ ?_
  · intro ⟨u, v⟩ huv
    simp only [C, mem_connFinset] at huv ⊢
    exact (connSet_swap_inv u v).mp huv
  · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
    rcases Prod.mk.inj h with ⟨hv, hu⟩
    exact Prod.ext (inv_injective hu) (inv_injective hv)
  · intro ⟨u, v⟩ huv
    simp only [C, mem_connFinset] at huv
    refine ⟨(v⁻¹, u⁻¹), ?_, by simp⟩
    simp only [C, mem_connFinset]
    exact (connSet_swap_inv u v).mp huv
  · intro ⟨u, v⟩ _
    simp

omit [Fintype F] in
lemma diagAct_T_ab_comm [Fintype (PSL2 F)]
    (g : PSL2 F) (α β : ℤ) (φ : WSpace F) :
    diagAct g (branchOperator α β φ) = branchOperator α β (diagAct g φ) := by
  funext ⟨P, Q⟩
  unfold diagAct branchOperator
  refine Finset.sum_bij (fun x _ => g * x * g⁻¹) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_unipFinset, unipClass, Set.mem_ofPred_eq] at hx ⊢
    rcases hx with ⟨y, rfl⟩
    exact ⟨g * y, by group⟩
  · intro x₁ _ x₂ _ h
    exact mul_left_cancel (mul_right_cancel h)
  · intro y hy
    simp only [mem_unipFinset, unipClass, Set.mem_ofPred_eq] at hy
    rcases hy with ⟨z, rfl⟩
    refine ⟨g⁻¹ * (z * hElem F * z⁻¹) * g, ?_, by group⟩
    simp only [mem_unipFinset, unipClass, Set.mem_ofPred_eq]
    exact ⟨g⁻¹ * z, by group⟩
  · intro x _
    have hpow : ∀ n : ℤ, (g * x * g⁻¹) ^ n = g * x ^ n * g⁻¹ := fun n => by
      rw [conj_zpow]
    have hact : ∀ (n : ℤ) (R : PG1 F),
        pslPerm F g⁻¹ (pslPerm F ((g * x * g⁻¹) ^ n) R) =
          pslPerm F (x ^ n) (pslPerm F g⁻¹ R) := by
      intro n R
      rw [hpow n, ← Equiv.Perm.mul_apply, ← map_mul, ← Equiv.Perm.mul_apply, ← map_mul]
      congr 2; group
    dsimp only
    rw [hact α P, hact β Q]

omit [Fintype F] in
lemma diagAct_TOp_comm [Fintype (PSL2 F)]
    (g : PSL2 F) (φ : WSpace F) :
    diagAct g (TOp φ) = TOp (diagAct g φ) := by
  funext ⟨P, Q⟩
  unfold diagAct TOp
  refine Finset.sum_bij (fun uv _ => (g * uv.1 * g⁻¹, g * uv.2 * g⁻¹)) ?_ ?_ ?_ ?_
  · intro ⟨u, v⟩ huv
    simp only [mem_connFinset] at huv ⊢
    exact connSet_conj g u v huv
  · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (mul_left_cancel (mul_right_cancel h1)) (mul_left_cancel (mul_right_cancel h2))
  · intro ⟨u, v⟩ huv
    simp only [mem_connFinset] at huv
    refine ⟨(g⁻¹ * u * g, g⁻¹ * v * g), ?_, Prod.ext (by group) (by group)⟩
    simp only [mem_connFinset]
    simpa [inv_inv] using connSet_conj g⁻¹ u v huv
  · intro ⟨u, v⟩ _
    have hact : ∀ (w : PSL2 F) (R : PG1 F),
        pslPerm F g⁻¹ (pslPerm F (g * w * g⁻¹) R) = pslPerm F w (pslPerm F g⁻¹ R) := by
      intro w R
      rw [← Equiv.Perm.mul_apply, ← map_mul, ← Equiv.Perm.mul_apply, ← map_mul]
      congr 2; group
    dsimp only
    rw [hact u P, hact v Q]

/-- Subspace `M = V₁ ⊗ V₁`: zero row sums and zero column sums. -/
def InM (φ : WSpace F) : Prop :=
  (∀ Q : PG1 F, ∑ P : PG1 F, φ (P, Q) = 0) ∧
  (∀ P : PG1 F, ∑ Q : PG1 F, φ (P, Q) = 0)

omit [Field F] [DecidableEq F] in
lemma InM_tauOp {φ : WSpace F} (h : InM φ) : InM (tauOp φ) :=
  ⟨fun Q => h.2 Q, fun P => h.1 P⟩

lemma InM_diagAct (g : PSL2 F) {φ : WSpace F} (h : InM φ) : InM (diagAct g φ) := by
  constructor
  · intro Q
    exact (Equiv.sum_comp (pslPerm F g⁻¹) (fun P => φ (P, pslPerm F g⁻¹ Q))).trans (h.1 _)
  · intro P
    exact (Equiv.sum_comp (pslPerm F g⁻¹) (fun Q => φ (pslPerm F g⁻¹ P, Q))).trans (h.2 _)

lemma InM_TOp [Fintype (PSL2 F)] {φ : WSpace F} (h : InM φ) :
    InM (TOp φ) := by
  constructor
  · intro Q
    unfold TOp
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun uv _ => ?_
    exact (Equiv.sum_comp (pslPerm F uv.1) (fun P => φ (P, pslPerm F uv.2 Q))).trans (h.1 _)
  · intro P
    unfold TOp
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun uv _ => ?_
    exact (Equiv.sum_comp (pslPerm F uv.2) (fun Q => φ (pslPerm F uv.1 P, Q))).trans (h.2 _)

/-- Classification of `(P, Q) ∈ PG₁(q)²` into the 6 `B_∞`-orbits `𝒪₀, ..., 𝒪₅`. -/
noncomputable def orbIdx (p : PG1 F × PG1 F) : Fin 6 :=
  match p.1, p.2 with
  | none, none => 0
  | none, some _ => 1
  | some _, none => 2
  | some x, some y => if x = y then 3 else if IsSquare (y - x) then 4 else 5

/-- The involution on orbit labels induced by exchanging the two points. -/
def swapIdx : Fin 6 → Fin 6
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 3
  | 4 => 5
  | 5 => 4

lemma orbIdx_swap (hq : Fintype.card F % 4 = 3) (p : PG1 F × PG1 F) :
    orbIdx (p.2, p.1) = swapIdx (orbIdx p) := by
  rcases p with ⟨P, Q⟩
  cases P with
  | none =>
    cases Q with
    | none => rfl
    | some y => rfl
  | some x =>
    cases Q with
    | none => rfl
    | some y =>
      simp only [orbIdx]
      by_cases hxy : x = y
      · simp [hxy, swapIdx]
      · have hyx : y ≠ x := Ne.symm hxy
        have hsub : y - x ≠ 0 := sub_ne_zero.mpr hyx
        have hsq : IsSquare (x - y) ↔ ¬ IsSquare (y - x) := by
          rw [show x - y = -(y - x) by ring]
          exact isSquare_neg_iff hq hsub
        simp only [hxy, hyx, ↓reduceIte]
        by_cases hs : IsSquare (y - x)
        · have hns : ¬ IsSquare (x - y) := fun h => (hsq.mp h) hs
          simp [hs, hns, swapIdx]
        · have hs' : IsSquare (x - y) := hsq.mpr hs
          simp [hs, hs', swapIdx]

lemma orbIdx_bElem (a : Fˣ) (b : F) (p : PG1 F × PG1 F) :
    orbIdx (pslPerm F (bElem a b) p.1, pslPerm F (bElem a b) p.2) = orbIdx p := by
  rcases p with ⟨P, Q⟩
  cases P with
  | none =>
    cases Q with
    | none => simp [pslPerm_bElem_none, orbIdx]
    | some y => simp [pslPerm_bElem_none, pslPerm_bElem_some, orbIdx]
  | some x =>
    cases Q with
    | none => simp [pslPerm_bElem_none, pslPerm_bElem_some, orbIdx]
    | some y =>
      simp only [pslPerm_bElem_some, orbIdx]
      have ha2 : (a : F) ^ 2 ≠ 0 := pow_ne_zero 2 (Units.ne_zero a)
      have heq : (a : F) ^ 2 * x + (a : F) * b = (a : F) ^ 2 * y + (a : F) * b ↔ x = y := by
        constructor
        · intro h
          have : (a : F) ^ 2 * (x - y) = 0 := by linear_combination h
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha2)
        · rintro rfl; rfl
      have hdiff : ((a : F) ^ 2 * y + (a : F) * b) - ((a : F) ^ 2 * x + (a : F) * b) =
          (a : F) ^ 2 * (y - x) := by ring
      simp only [hdiff, isSquare_mul_sq_iff (Units.ne_zero a)]
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy, heq.not.mpr hxy]

lemma orbIdx_BInf {g : PSL2 F} (hg : pslPerm F g none = none) (p : PG1 F × PG1 F) :
    orbIdx (pslPerm F g p.1, pslPerm F g p.2) = orbIdx p := by
  rcases (mem_BInf_iff g).mp hg with ⟨a, b, rfl⟩
  exact orbIdx_bElem a b p

/-- Sum over `PG₁(q)²` of any function depending only on the 6 `B_∞`-orbits. -/
lemma sum_orbIdx (hq : Fintype.card F % 4 = 3) (c : Fin 6 → ℚ) :
    ∑ p : PG1 F × PG1 F, c (orbIdx p) =
      c 0 + (Fintype.card F : ℚ) * c 1 + (Fintype.card F : ℚ) * c 2 +
        (Fintype.card F : ℚ) * c 3 +
        ((Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1) / 2) * c 4 +
        ((Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1) / 2) * c 5 := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  have hnone : ∑ Q : PG1 F, c (orbIdx (none, Q)) = c 0 + (Fintype.card F : ℚ) * c 1 := by
    rw [Fintype.sum_option]
    simp [orbIdx]
  have hsome : ∀ x : F, ∑ Q : PG1 F, c (orbIdx (some x, Q)) =
      c 2 + c 3 + (((Fintype.card F : ℚ) - 1) / 2) * c 4 +
        (((Fintype.card F : ℚ) - 1) / 2) * c 5 := by
    intro x
    rw [Fintype.sum_option]
    have hshift : ∑ y : F, c (orbIdx (some x, some y)) =
        ∑ d : F, c (if d = 0 then 3 else if IsSquare d then 4 else 5) := by
      refine (Equiv.sum_comp (Equiv.addLeft x) (fun y => c (orbIdx (some x, some y)))).symm.trans ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [orbIdx]
      by_cases hd : d = 0
      · simp [hd]
      · have hxne : x ≠ x + d := fun h => hd (by linear_combination -h)
        simp [hd, hxne]
    rw [hshift]
    have h0 : ∑ d : F, c (if d = 0 then 3 else if IsSquare d then 4 else 5) =
        c 3 + ∑ d ∈ Finset.univ.erase (0 : F), (if IsSquare d then c 4 else c 5) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
      simp only [↓reduceIte, add_right_inj]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
      simp only [hd0, ↓reduceIte]
      split_ifs <;> rfl
    rw [h0]
    have hsplit : ∑ d ∈ Finset.univ.erase (0 : F), (if IsSquare d then c 4 else c 5) =
        ((Finset.univ.filter (fun d : F => d ≠ 0 ∧ IsSquare d)).card : ℚ) * c 4 +
        ((Finset.univ.filter (fun d : F => d ≠ 0 ∧ ¬ IsSquare d)).card : ℚ) * c 5 := by
      classical
      rw [Finset.sum_ite]
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hS : (Finset.univ.erase (0 : F)).filter (fun d : F => IsSquare d) =
          Finset.univ.filter (fun d : F => d ≠ 0 ∧ IsSquare d) := by
        ext d; simp [Finset.mem_erase, and_comm]
      have hN : (Finset.univ.erase (0 : F)).filter (fun d : F => ¬ IsSquare d) =
          Finset.univ.filter (fun d : F => d ≠ 0 ∧ ¬ IsSquare d) := by
        ext d; simp [Finset.mem_erase, and_comm]
      rw [hS, hN]
    rw [hsplit, card_isSquare_nz_rat hq, card_not_isSquare_nz_rat hq]
    simp only [orbIdx]
    ring
  rw [hnone]
  simp_rw [hsome, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Every `B_∞`-invariant function on `PG₁(q)²` is constant on the 6 orbits. -/
lemma eq_comp_orbIdx_of_BInf_inv (hq : Fintype.card F % 4 = 3) {φ : WSpace F}
    (hinv : ∀ g : PSL2 F, pslPerm F g none = none → diagAct g φ = φ) :
    ∃ c : Fin 6 → ℚ, ∀ p : PG1 F × PG1 F, φ p = c (orbIdx p) := by
  let c : Fin 6 → ℚ := ![φ (none, none), φ (none, some 0), φ (some 0, none),
    φ (some 0, some 0), φ (some 0, some 1), φ (some 0, some (-1))]
  refine ⟨c, fun ⟨P, Q⟩ => ?_⟩
  have happly : ∀ (a : Fˣ) (b : F) (r : PG1 F × PG1 F),
      φ (pslPerm F (bElem a b) r.1, pslPerm F (bElem a b) r.2) = φ r := by
    intro a b r
    have hg := congrFun (hinv (bElem a b)⁻¹ (by
      rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      exact (pslPerm_bElem_none a b).symm)) r
    simpa [diagAct] using hg
  cases P with
  | none =>
    cases Q with
    | none => simp [orbIdx, c]
    | some y =>
      have h := happly 1 y (none, some 0)
      simp [pslPerm_bElem_none, pslPerm_bElem_some] at h
      simpa [orbIdx, c] using h
  | some x =>
    cases Q with
    | none =>
      have h := happly 1 x (some 0, none)
      simp [pslPerm_bElem_none, pslPerm_bElem_some] at h
      simpa [orbIdx, c] using h
    | some y =>
      simp only [orbIdx]
      by_cases hxy : x = y
      · subst hxy
        have h := happly 1 x (some 0, some 0)
        simp [pslPerm_bElem_some] at h
        simpa [c] using h
      · simp only [hxy, ↓reduceIte]
        have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
        by_cases hs : IsSquare (y - x)
        · rcases hs with ⟨s, hs⟩
          have hs0 : s ≠ 0 := fun h0 => hne (by rw [hs, h0, mul_zero])
          let a : Fˣ := Units.mk0 s hs0
          have h := happly a (s⁻¹ * x) (some 0, some 1)
          simp only [pslPerm_bElem_some, a, Units.val_mk0, mul_zero, zero_add, mul_one] at h
          have h1 : s * (s⁻¹ * x) = x := by field_simp
          have h2 : s ^ 2 + s * (s⁻¹ * x) = y := by
            rw [h1, sq, ← hs]; ring
          rw [h2, h1] at h
          simpa [hs, c, show IsSquare (y - x) from ⟨s, hs⟩] using h
        · have hns : IsSquare (-(y - x)) := (isSquare_neg_iff hq hne).mpr hs
          rcases hns with ⟨s, hsn⟩
          have hs0 : s ≠ 0 := fun h0 => neg_ne_zero.mpr hne (by rw [hsn, h0, mul_zero])
          let a : Fˣ := Units.mk0 s hs0
          have h := happly a (s⁻¹ * x) (some 0, some (-1))
          simp only [pslPerm_bElem_some, a, Units.val_mk0, mul_zero, zero_add, mul_neg, mul_one]
            at h
          have h1 : s * (s⁻¹ * x) = x := by field_simp
          have h2 : -(s ^ 2) + s * (s⁻¹ * x) = y := by
            rw [h1, sq, ← hsn]; ring
          rw [h2, h1] at h
          simpa [hs, c] using h

end OperatorsAndOrbits

section ExplicitBasis

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The values of the diagonal test vector on the six ordered-pair orbit classes. -/
noncomputable def uDiagVal (F : Type*) [Fintype F] : Fin 6 → ℚ
  | 0 => (Fintype.card F : ℚ)
  | 1 => -1
  | 2 => -1
  | 3 => (Fintype.card F : ℚ)
  | 4 => -1
  | 5 => -1

/-- The values of the symmetric test vector on the six ordered-pair orbit classes. -/
noncomputable def ePlusVal (F : Type*) [Fintype F] : Fin 6 → ℚ
  | 0 => (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1) / ((Fintype.card F : ℚ) + 1)
  | 1 => (1 - (Fintype.card F : ℚ)) / ((Fintype.card F : ℚ) + 1)
  | 2 => (1 - (Fintype.card F : ℚ)) / ((Fintype.card F : ℚ) + 1)
  | 3 => (1 - (Fintype.card F : ℚ)) / ((Fintype.card F : ℚ) + 1)
  | 4 => 2 / ((Fintype.card F : ℚ) + 1)
  | 5 => 2 / ((Fintype.card F : ℚ) + 1)

/-- The values of the antisymmetric test vector on the six ordered-pair orbit classes. -/
def eMinusVal : Fin 6 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => -1

/-- The zero-marginal test vector supported by the diagonal contrast. -/
noncomputable def uDiag (F : Type*) [Field F] [Fintype F] [DecidableEq F] : WSpace F :=
  fun p => uDiagVal F (orbIdx p)

/-- The symmetric invariant vector obtained from its orbit-class values. -/
noncomputable def ePlus (F : Type*) [Field F] [Fintype F] [DecidableEq F] : WSpace F :=
  fun p => ePlusVal F (orbIdx p)

/-- The antisymmetric invariant vector obtained from its orbit-class values. -/
noncomputable def eMinus (F : Type*) [Field F] [Fintype F] [DecidableEq F] : WSpace F :=
  fun p => eMinusVal (orbIdx p)

lemma uDiag_eq_ite (p : PG1 F × PG1 F) :
    uDiag F p = if p.1 = p.2 then (Fintype.card F : ℚ) else -1 := by
  rcases p with ⟨P, Q⟩
  cases P with
  | none =>
    cases Q with
    | none => simp [uDiag, orbIdx, uDiagVal]
    | some y => simp [uDiag, orbIdx, uDiagVal]
  | some x =>
    cases Q with
    | none => simp [uDiag, orbIdx, uDiagVal]
    | some y =>
      simp only [uDiag, orbIdx, Option.some.injEq]
      by_cases hxy : x = y
      · simp [hxy, uDiagVal]
      · simp only [hxy, ↓reduceIte]
        split_ifs <;> rfl

lemma diagAct_uDiag (g : PSL2 F) : diagAct g (uDiag F) = uDiag F := by
  funext ⟨P, Q⟩
  simp only [diagAct, uDiag_eq_ite]
  simp

lemma diagAct_ePlus_BInf {g : PSL2 F} (hg : pslPerm F g none = none) :
    diagAct g (ePlus F) = ePlus F := by
  have hg' : pslPerm F g⁻¹ none = none := by
    rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hg.symm
  funext p
  simp only [diagAct, ePlus, orbIdx_BInf hg']

lemma diagAct_eMinus_BInf {g : PSL2 F} (hg : pslPerm F g none = none) :
    diagAct g (eMinus F) = eMinus F := by
  have hg' : pslPerm F g⁻¹ none = none := by
    rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hg.symm
  funext p
  simp only [diagAct, eMinus, orbIdx_BInf hg']

lemma tauOp_uDiag : tauOp (uDiag F) = uDiag F := by
  funext ⟨P, Q⟩
  simp only [tauOp, uDiag_eq_ite, eq_comm]

lemma tauOp_ePlus (hq : Fintype.card F % 4 = 3) : tauOp (ePlus F) = ePlus F := by
  funext p
  simp only [tauOp, ePlus, orbIdx_swap hq]
  generalize orbIdx p = i
  fin_cases i <;> rfl

lemma tauOp_eMinus (hq : Fintype.card F % 4 = 3) :
    tauOp (eMinus F) = fun p => -(eMinus F p) := by
  funext p
  simp only [tauOp, eMinus, orbIdx_swap hq]
  generalize orbIdx p = i
  fin_cases i <;> simp [swapIdx, eMinusVal]

lemma InM_uDiag : InM (uDiag F) := by
  have hrow : ∀ P : PG1 F, ∑ Q : PG1 F, uDiag F (P, Q) = 0 := by
    intro P
    simp_rw [uDiag_eq_ite]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P)]
    simp only [↓reduceIte]
    have hne : ∀ Q ∈ Finset.univ.erase P, (if P = Q then (Fintype.card F : ℚ) else -1) = -1 := by
      intro Q hQ
      have : P ≠ Q := (Finset.mem_erase.mp hQ).1.symm
      simp [this]
    rw [Finset.sum_congr rfl hne, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ P),
      Finset.card_univ, Fintype.card_option, Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  refine ⟨fun Q => ?_, hrow⟩
  simpa only [uDiag_eq_ite, eq_comm] using hrow Q

lemma sum_row_comp_orbIdx (hq : Fintype.card F % 4 = 3) (c : Fin 6 → ℚ) :
    (∑ Q : PG1 F, c (orbIdx (none, Q)) = c 0 + (Fintype.card F : ℚ) * c 1) ∧
    (∀ x : F, ∑ Q : PG1 F, c (orbIdx (some x, Q)) =
      c 2 + c 3 + (((Fintype.card F : ℚ) - 1) / 2) * c 4 +
        (((Fintype.card F : ℚ) - 1) / 2) * c 5) := by
  constructor
  · rw [Fintype.sum_option]; simp [orbIdx]
  · intro x
    rw [Fintype.sum_option]
    have hshift : ∑ y : F, c (orbIdx (some x, some y)) =
        ∑ d : F, c (if d = 0 then 3 else if IsSquare d then 4 else 5) := by
      refine (Equiv.sum_comp (Equiv.addLeft x) (fun y => c (orbIdx (some x, some y)))).symm.trans ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [orbIdx]
      by_cases hd : d = 0
      · simp [hd]
      · have hxne : x ≠ x + d := fun h => hd (by linear_combination -h)
        simp [hd, hxne]
    rw [hshift, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
    simp only [↓reduceIte]
    have hsplit : ∑ d ∈ Finset.univ.erase (0 : F),
          c (if d = 0 then 3 else if IsSquare d then 4 else 5) =
        ((Finset.univ.filter (fun d : F => d ≠ 0 ∧ IsSquare d)).card : ℚ) * c 4 +
        ((Finset.univ.filter (fun d : F => d ≠ 0 ∧ ¬ IsSquare d)).card : ℚ) * c 5 := by
      classical
      have hcongr : ∑ d ∈ Finset.univ.erase (0 : F),
            c (if d = 0 then 3 else if IsSquare d then 4 else 5) =
          ∑ d ∈ Finset.univ.erase (0 : F), if IsSquare d then c 4 else c 5 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
        simp only [hd0, ↓reduceIte]
        split_ifs <;> rfl
      rw [hcongr, Finset.sum_ite]
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hS : (Finset.univ.erase (0 : F)).filter (fun d : F => IsSquare d) =
          Finset.univ.filter (fun d : F => d ≠ 0 ∧ IsSquare d) := by
        ext d; simp [Finset.mem_erase, and_comm]
      have hN : (Finset.univ.erase (0 : F)).filter (fun d : F => ¬ IsSquare d) =
          Finset.univ.filter (fun d : F => d ≠ 0 ∧ ¬ IsSquare d) := by
        ext d; simp [Finset.mem_erase, and_comm]
      rw [hS, hN]
    rw [hsplit, card_isSquare_nz_rat hq, card_not_isSquare_nz_rat hq]
    simp only [orbIdx]
    ring

lemma InM_ePlus (hq : Fintype.card F % 4 = 3) : InM (ePlus F) := by
  have hq1 : (Fintype.card F : ℚ) + 1 ≠ 0 := card_add_one_ne_zero_rat hq
  have hrow : ∀ P : PG1 F, ∑ Q : PG1 F, ePlus F (P, Q) = 0 := by
    intro P
    cases P with
    | none =>
      unfold ePlus
      rw [(sum_row_comp_orbIdx hq (ePlusVal F)).1]
      simp only [ePlusVal]
      field_simp; ring
    | some x =>
      unfold ePlus
      rw [(sum_row_comp_orbIdx hq (ePlusVal F)).2 x]
      simp only [ePlusVal]
      field_simp; ring
  refine ⟨fun Q => ?_, hrow⟩
  have htau := tauOp_ePlus (F := F) hq
  calc ∑ P : PG1 F, ePlus F (P, Q)
      = ∑ P : PG1 F, tauOp (ePlus F) (P, Q) := by rw [htau]
    _ = ∑ P : PG1 F, ePlus F (Q, P) := rfl
    _ = 0 := hrow Q

lemma InM_eMinus (hq : Fintype.card F % 4 = 3) : InM (eMinus F) := by
  have hrow : ∀ P : PG1 F, ∑ Q : PG1 F, eMinus F (P, Q) = 0 := by
    intro P
    cases P with
    | none =>
      unfold eMinus
      rw [(sum_row_comp_orbIdx hq eMinusVal).1]
      simp [eMinusVal]
    | some x =>
      unfold eMinus
      rw [(sum_row_comp_orbIdx hq eMinusVal).2 x]
      simp [eMinusVal]
  refine ⟨fun Q => ?_, hrow⟩
  have htau := tauOp_eMinus (F := F) hq
  calc ∑ P : PG1 F, eMinus F (P, Q)
      = ∑ P : PG1 F, -(tauOp (eMinus F) (P, Q)) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [htau]; ring
    _ = -(∑ P : PG1 F, eMinus F (Q, P)) := by rw [Finset.sum_neg_distrib]; rfl
    _ = 0 := by rw [hrow Q, neg_zero]

lemma ip_ePlus_ePlus (hq : Fintype.card F % 4 = 3) :
    ip (ePlus F) (ePlus F) = (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1) := by
  have hq1 : (Fintype.card F : ℚ) + 1 ≠ 0 := card_add_one_ne_zero_rat hq
  have h := sum_orbIdx hq (fun i => ePlusVal F i * ePlusVal F i)
  change ∑ p : PG1 F × PG1 F, ePlusVal F (orbIdx p) * ePlusVal F (orbIdx p) = _
  rw [h]
  simp only [ePlusVal]
  field_simp; ring

lemma ip_eMinus_eMinus (hq : Fintype.card F % 4 = 3) :
    ip (eMinus F) (eMinus F) = (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1) := by
  have h := sum_orbIdx hq (fun i => eMinusVal i * eMinusVal i)
  change ∑ p : PG1 F × PG1 F, eMinusVal (orbIdx p) * eMinusVal (orbIdx p) = _
  rw [h]
  simp only [eMinusVal]; ring

lemma ip_uDiag_uDiag (hq : Fintype.card F % 4 = 3) :
    ip (uDiag F) (uDiag F) = (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) + 1) ^ 2 := by
  have h := sum_orbIdx hq (fun i => uDiagVal F i * uDiagVal F i)
  change ∑ p : PG1 F × PG1 F, uDiagVal F (orbIdx p) * uDiagVal F (orbIdx p) = _
  rw [h]
  simp only [uDiagVal]; ring

lemma ip_ePlus_eMinus (hq : Fintype.card F % 4 = 3) :
    ip (ePlus F) (eMinus F) = 0 := by
  have h := sum_orbIdx hq (fun i => ePlusVal F i * eMinusVal i)
  change ∑ p : PG1 F × PG1 F, ePlusVal F (orbIdx p) * eMinusVal (orbIdx p) = _
  rw [h]
  simp only [ePlusVal, eMinusVal]; ring

lemma ip_ePlus_uDiag (hq : Fintype.card F % 4 = 3) :
    ip (ePlus F) (uDiag F) = 0 := by
  have hq1 : (Fintype.card F : ℚ) + 1 ≠ 0 := card_add_one_ne_zero_rat hq
  have h := sum_orbIdx hq (fun i => ePlusVal F i * uDiagVal F i)
  change ∑ p : PG1 F × PG1 F, ePlusVal F (orbIdx p) * uDiagVal F (orbIdx p) = _
  rw [h]
  simp only [ePlusVal, uDiagVal]
  field_simp; ring

lemma ip_eMinus_uDiag (hq : Fintype.card F % 4 = 3) :
    ip (eMinus F) (uDiag F) = 0 := by
  have h := sum_orbIdx hq (fun i => eMinusVal i * uDiagVal F i)
  change ∑ p : PG1 F × PG1 F, eMinusVal (orbIdx p) * uDiagVal F (orbIdx p) = _
  rw [h]
  simp only [eMinusVal, uDiagVal]; ring

/-- Every `G_q`-invariant function in `M` is a scalar multiple of `uDiag`. -/
lemma eq_smul_uDiag_of_G_inv {φ : WSpace F} (hM : InM φ)
    (hinv : ∀ g : PSL2 F, diagAct g φ = φ) :
    ∀ p : PG1 F × PG1 F, φ p = (-φ (none, some 0)) * uDiag F p := by
  have hval : ∀ p : PG1 F × PG1 F,
      φ p = if p.1 = p.2 then φ (none, none) else φ (none, some 0) := by
    intro ⟨P, Q⟩
    by_cases hPQ : P = Q
    · subst hPQ
      rcases psl2_transitive P with ⟨g, hg⟩
      have h := congrFun (hinv g⁻¹) (none, none)
      simp only [diagAct, inv_inv, hg] at h
      simp [h]
    · rcases psl2_two_transitive (P₁ := none) (P₂ := some 0) (Q₁ := P) (Q₂ := Q)
        (by simp) hPQ with ⟨g, hg1, hg2⟩
      have h := congrFun (hinv g⁻¹) (none, some 0)
      simp only [diagAct, inv_inv, hg1, hg2] at h
      simp [hPQ, h]
  have hrow : φ (none, none) + (Fintype.card F : ℚ) * φ (none, some 0) = 0 := by
    have h0 := hM.2 none
    rw [Fintype.sum_option] at h0
    have hrest : ∀ y : F, φ (none, some y) = φ (none, some 0) := by
      intro y; rw [hval (none, some y)]; simp
    simp_rw [hrest, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h0
    exact h0
  intro p
  rw [hval p, uDiag_eq_ite p]
  by_cases hPQ : p.1 = p.2
  · simp only [hPQ, ↓reduceIte]; linarith
  · simp only [hPQ, ↓reduceIte]; ring

/-- Every `B_∞`-invariant function in `M` lies in `span(uDiag, ePlus, eMinus)`. -/
lemma decomp_in_M_BInf (hq : Fintype.card F % 4 = 3) {φ : WSpace F} (hM : InM φ)
    (hinv : ∀ g : PSL2 F, pslPerm F g none = none → diagAct g φ = φ) :
    ∀ p : PG1 F × PG1 F,
      φ p = (ip φ (uDiag F) / ((Fintype.card F : ℚ) * ((Fintype.card F : ℚ) + 1) ^ 2)) * uDiag F p +
            (ip φ (ePlus F) / ((Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1))) * ePlus F p +
            (ip φ (eMinus F) / ((Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1))) * eMinus F p
              := by
  rcases eq_comp_orbIdx_of_BInf_inv hq hinv with ⟨c, hc⟩
  set q : ℚ := (Fintype.card F : ℚ)
  have hq0 : q ≠ 0 := (card_pos_rat hq).ne'
  have hq1 : q + 1 ≠ 0 := card_add_one_ne_zero_rat hq
  have hqm1 : q - 1 ≠ 0 := card_sub_one_ne_zero_rat hq
  have hr0 : c 0 + q * c 1 = 0 := by
    have h := hM.2 none
    simp_rw [hc] at h
    rwa [(sum_row_comp_orbIdx hq c).1] at h
  have hc0 : c 0 + q * c 2 = 0 := by
    have h := hM.1 none
    simp_rw [hc] at h
    rw [Fintype.sum_option] at h
    simpa [orbIdx] using h
  have hr1 : c 2 + c 3 + ((q - 1) / 2) * c 4 + ((q - 1) / 2) * c 5 = 0 := by
    have h := hM.2 (some 0)
    simp_rw [hc] at h
    rwa [(sum_row_comp_orbIdx hq c).2 0] at h
  have hip_u : ip φ (uDiag F) =
      c 0 * q + q * c 1 * (-1) + q * c 2 * (-1) + q * c 3 * q +
        (q * (q - 1) / 2) * c 4 * (-1) + (q * (q - 1) / 2) * c 5 * (-1) := by
    change ∑ p : PG1 F × PG1 F, φ p * uDiagVal F (orbIdx p) = _
    simp_rw [hc]
    have h := sum_orbIdx hq (fun i => c i * uDiagVal F i)
    rw [h]; simp only [uDiagVal]; dsimp only [q]; ring
  have hip_p : ip φ (ePlus F) =
      c 0 * (q * (q - 1) / (q + 1)) + q * c 1 * ((1 - q) / (q + 1)) +
        q * c 2 * ((1 - q) / (q + 1)) + q * c 3 * ((1 - q) / (q + 1)) +
        (q * (q - 1) / 2) * c 4 * (2 / (q + 1)) + (q * (q - 1) / 2) * c 5 * (2 / (q + 1)) := by
    change ∑ p : PG1 F × PG1 F, φ p * ePlusVal F (orbIdx p) = _
    simp_rw [hc]
    have h := sum_orbIdx hq (fun i => c i * ePlusVal F i)
    rw [h]; simp only [ePlusVal]; dsimp only [q]; ring
  have hip_m : ip φ (eMinus F) = (q * (q - 1) / 2) * (c 4 - c 5) := by
    change ∑ p : PG1 F × PG1 F, φ p * eMinusVal (orbIdx p) = _
    simp_rw [hc]
    have h := sum_orbIdx hq (fun i => c i * eMinusVal i)
    rw [h]; simp only [eMinusVal]; dsimp only [q]; ring
  intro p
  rw [hc p, hip_u, hip_p, hip_m]
  change c (orbIdx p) =
      _ * uDiagVal F (orbIdx p) + _ * ePlusVal F (orbIdx p) + _ * eMinusVal (orbIdx p)
  generalize orbIdx p = i
  have hc12 : c 2 = c 1 := by
    have : q * (c 2 - c 1) = 0 := by linear_combination hc0 - hr0
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hq0)
  have hc0eq : c 0 = -q * c 1 := by linear_combination hr0
  have hc45 : c 4 + c 5 = -2 * (c 1 + c 3) / (q - 1) := by
    rw [hc12] at hr1
    field_simp
    linear_combination 2 * hr1
  have hc5eq : c 5 = -2 * (c 1 + c 3) / (q - 1) - c 4 := by
    linear_combination hc45
  fin_cases i <;>
    norm_num [uDiagVal, ePlusVal, eMinusVal] <;>
    rw [hc0eq, hc12, hc5eq] <;>
    dsimp only [q] at hq0 hq1 hqm1 ⊢ <;>
    field_simp <;>
    ring

end ExplicitBasis

section InvarianceAndLemma4

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable [Fintype (PSL2 F)] [DecidableEq (PSL2 F)]

omit [DecidableEq (PSL2 F)] in
/-- `TOp` preserves the 2-dimensional subspace `U₂ = span(ePlus, eMinus)`. -/
lemma TOp_on_ePlus_eMinus (hq : Fintype.card F % 4 = 3) :
    let q : ℚ := (Fintype.card F : ℚ)
    let a := ip (TOp (ePlus F)) (ePlus F) / (q * (q - 1))
    let c' := ip (TOp (ePlus F)) (eMinus F) / (q * (q - 1))
    let b := ip (TOp (eMinus F)) (ePlus F) / (q * (q - 1))
    let d := ip (TOp (eMinus F)) (eMinus F) / (q * (q - 1))
    (∀ p, TOp (ePlus F) p = a * ePlus F p + c' * eMinus F p) ∧
    (∀ p, TOp (eMinus F) p = b * ePlus F p + d * eMinus F p) := by
  have hTstar_u : ∀ p, tauOp (TOp (tauOp (uDiag F))) p =
      (-(tauOp (TOp (tauOp (uDiag F))) (none, some 0))) * uDiag F p := by
    refine eq_smul_uDiag_of_G_inv ?_ ?_
    · exact InM_tauOp (InM_TOp (InM_tauOp InM_uDiag))
    · intro g
      rw [diagAct_tauOp, diagAct_TOp_comm, diagAct_tauOp, diagAct_uDiag]
  have horth : ∀ φ : WSpace F, ip φ (uDiag F) = 0 → ip (TOp φ) (uDiag F) = 0 := by
    intro φ hφ
    rw [ip_TOp_eq]
    have hfun : tauOp (TOp (tauOp (uDiag F))) =
        fun p => (-(tauOp (TOp (tauOp (uDiag F))) (none, some 0))) * uDiag F p :=
      funext hTstar_u
    rw [hfun, ip_comm, ip_smul_left, ip_comm, hφ, mul_zero]
  have hB_ePlus : ∀ g : PSL2 F, pslPerm F g none = none →
      diagAct g (TOp (ePlus F)) = TOp (ePlus F) := by
    intro g hg; rw [diagAct_TOp_comm, diagAct_ePlus_BInf hg]
  have hB_eMinus : ∀ g : PSL2 F, pslPerm F g none = none →
      diagAct g (TOp (eMinus F)) = TOp (eMinus F) := by
    intro g hg; rw [diagAct_TOp_comm, diagAct_eMinus_BInf hg]
  constructor
  · intro p
    have hd := decomp_in_M_BInf hq (InM_TOp (InM_ePlus hq)) hB_ePlus p
    rw [horth (ePlus F) (ip_ePlus_uDiag hq), zero_div, zero_mul, zero_add] at hd
    exact hd
  · intro p
    have hd := decomp_in_M_BInf hq (InM_TOp (InM_eMinus hq)) hB_eMinus p
    rw [horth (eMinus F) (ip_eMinus_uDiag hq), zero_div, zero_mul, zero_add] at hd
    exact hd

omit [DecidableEq (PSL2 F)] in
/-- Evaluating each branch operator `T_{(α, β)}` on `ePlus` and `eMinus` at `(∞, ∞)`. -/
lemma T_ab_eval_inf (hq : Fintype.card F % 4 = 3) {α β : ℤ}
    (hab : (α, β) ∈ branches F) :
    let q : ℚ := (Fintype.card F : ℚ)
    branchOperator α β (ePlus F) (none, none) = ((q + 1) / 2) * ePlus F (none, none) ∧
    branchOperator α β (eMinus F) (none, none) = eps F * ((q + 1) / 2) * ePlus F (none, none) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_mod4 hq
  have hα0 : (α : F) ≠ 0 ∧ (β : F) ≠ 0 ∧ IsSquare (((β : F) - (α : F)) / ((α : F) * (β : F)) / 2)
    := by
    unfold branches at hab
    by_cases h3 : (3 : F) = 0
    · simp only [h3, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩
      push_cast
      refine ⟨one_ne_zero, neg_ne_zero.mpr one_ne_zero, ⟨1, ?_⟩⟩
      field_simp; ring
    · simp only [h3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · push_cast
        refine ⟨one_ne_zero, neg_ne_zero.mpr one_ne_zero, ⟨1, ?_⟩⟩
        field_simp; ring
      · push_cast
        refine ⟨one_ne_zero, h2, ⟨(2 : F)⁻¹, ?_⟩⟩
        field_simp; ring
      · push_cast
        refine ⟨neg_ne_zero.mpr h2, neg_ne_zero.mpr one_ne_zero, ⟨(2 : F)⁻¹, ?_⟩⟩
        field_simp; ring
  rcases hα0 with ⟨hα, hβ, hratio_sq⟩
  have hdiff_eta : ∀ (c : F), c ≠ 0 →
      eta F (((β : F) - (α : F)) / ((α : F) * (β : F)) / c ^ 2) = eps F := by
    intro c hc
    rcases hratio_sq with ⟨s, hs⟩
    have hne : ((β : F) - (α : F)) / ((α : F) * (β : F)) ≠ 0 := by
      -- Since it equals 2 * s^2 and actually s ≠ 0 (check directly)
      intro h0
      rw [h0, zero_div] at hs
      unfold branches at hab
      by_cases h3 : (3 : F) = 0
      · simp only [h3, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩
        push_cast at h0
        have : (-1 : F) - 1 = 0 := (div_eq_zero_iff.mp h0).resolve_right (by norm_num)
        exact h2 (by linear_combination -this)
      · simp only [h3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · push_cast at h0
          have : (-1 : F) - 1 = 0 := (div_eq_zero_iff.mp h0).resolve_right (by norm_num)
          exact h2 (by linear_combination -this)
        · push_cast at h0
          have : (2 : F) - 1 = 0 := (div_eq_zero_iff.mp h0).resolve_right (by simp [h2])
          exact one_ne_zero (by linear_combination this)
        · push_cast at h0
          have : (-1 : F) - (-2 : F) = 0 := (div_eq_zero_iff.mp h0).resolve_right (by simp [h2])
          exact one_ne_zero (by linear_combination this)
    have hs0 : s ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hs
      exact hne ((div_eq_zero_iff.mp hs).resolve_right h2)
    have hval : ((β : F) - (α : F)) / ((α : F) * (β : F)) / c ^ 2 = (s / c) ^ 2 * 2 := by
      have h1 : ((β : F) - (α : F)) / ((α : F) * (β : F)) = 2 * (s * s) := by
        rw [← hs, mul_div_cancel₀ _ h2]
      rw [h1]; field_simp
    rw [hval, eta_mul, eta_sq_of_ne_zero (div_ne_zero hs0 hc), one_mul]; rfl
  have heval_pair : ∀ (a c : F),
      (c = 0 →
        pslPerm F ((uElem a c) ^ α) none = none ∧ pslPerm F ((uElem a c) ^ β) none = none) ∧
      (c ≠ 0 →
        ePlus F (pslPerm F ((uElem a c) ^ α) none, pslPerm F ((uElem a c) ^ β) none) =
          2 / ((Fintype.card F : ℚ) + 1) ∧
        eMinus F (pslPerm F ((uElem a c) ^ α) none, pslPerm F ((uElem a c) ^ β) none) = eps F) := by
    intro a c
    constructor
    · intro hc
      subst hc
      simp [uElemPow_zpow, pslPerm_uElemPow_none]
    · intro hc
      rw [uElemPow_zpow, uElemPow_zpow, pslPerm_uElemPow_none, pslPerm_uElemPow_none]
      have hαc : (α : F) * c ^ 2 ≠ 0 := mul_ne_zero hα (pow_ne_zero 2 hc)
      have hβc : (β : F) * c ^ 2 ≠ 0 := mul_ne_zero hβ (pow_ne_zero 2 hc)
      simp only [hαc, hβc, ↓reduceIte]
      set P' := (1 - (α : F) * a * c) / -((α : F) * c ^ 2)
      set Q' := (1 - (β : F) * a * c) / -((β : F) * c ^ 2)
      have hQP : Q' - P' = ((β : F) - (α : F)) / ((α : F) * (β : F)) / c ^ 2 := by
        simp only [P', Q']
        field_simp
        ring
      have heta_eq : eta F (Q' - P') = eps F := by rw [hQP, hdiff_eta c hc]
      have hne : P' ≠ Q' := by
        intro hPQ
        have : eta F (Q' - P') = 0 := by rw [hPQ, sub_self, eta_zero]
        rw [heta_eq] at this
        have hsq := eps_sq (F := F) hq
        rw [this] at hsq; norm_num at hsq
      constructor
      · simp only [ePlus, orbIdx, hne, ↓reduceIte]
        split_ifs <;> rfl
      · simp only [eMinus, orbIdx, hne, ↓reduceIte]
        by_cases hs : IsSquare (Q' - P')
        · simp only [hs, ↓reduceIte, eMinusVal]
          have h1 := (eta_eq_one_iff (sub_ne_zero.mpr (Ne.symm hne))).mpr hs
          linarith
        · simp only [hs, ↓reduceIte, eMinusVal]
          have h1 := eta_eq_neg_one_iff.mpr hs
          linarith
  have hsum_split : ∀ (φ : WSpace F),
      (∀ (a c : F), c = 0 → φ (pslPerm F ((uElem a c) ^ α) none, pslPerm F ((uElem a c) ^ β) none) =
        φ (none, none)) →
      ∀ (v : ℚ),
      (∀ (a c : F), c ≠ 0 → φ (pslPerm F ((uElem a c) ^ α) none, pslPerm F ((uElem a c) ^ β) none)
        = v) →
      2 * branchOperator α β φ (none, none) =
        ((Fintype.card F : ℚ) - 1) * φ (none, none) +
        (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1) * v := by
    intro φ h0 v hv
    unfold branchOperator
    rw [two_mul_sum_unip hq]
    set D := Finset.univ.erase ((0 : F), (0 : F))
    rw [← Finset.sum_filter_add_sum_filter_not D (fun p : F × F => p.2 = 0)]
    have hD1 : (D.filter (fun p : F × F => p.2 = 0)).card = Fintype.card F - 1 := by
      have hbij : (D.filter (fun p : F × F => p.2 = 0)).card =
          (Finset.univ.erase (0 : F)).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro ⟨a, c⟩ hp
          simp only [D, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hp ⊢
          intro ha0; exact hp.1 (Prod.ext ha0 hp.2)
        · intro ⟨a₁, c₁⟩ h1 ⟨a₂, c₂⟩ h2 h
          have hc1 : c₁ = 0 := (Finset.mem_filter.mp h1).2
          have hc2 : c₂ = 0 := (Finset.mem_filter.mp h2).2
          exact Prod.ext h (hc1.trans hc2.symm)
        · intro a ha
          have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
          refine ⟨(a, 0), ?_, rfl⟩
          simp [D, ha0]
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    have hD2 : (D.filter (fun p : F × F => ¬ p.2 = 0)).card =
        Fintype.card F * (Fintype.card F - 1) := by
      have hset : D.filter (fun p : F × F => ¬ p.2 = 0) =
          Finset.univ ×ˢ (Finset.univ.erase (0 : F)) := by
        ext ⟨a, c⟩
        simp only [D, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_product, true_and]
        exact ⟨fun h => h.2, fun hc => ⟨fun h => hc (Prod.mk.inj h).2, hc⟩⟩
      rw [hset, Finset.card_product, Finset.card_univ,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    have hs1 : ∑ p ∈ D.filter (fun p : F × F => p.2 = 0),
          φ (pslPerm F (uElem p.1 p.2 ^ α) none, pslPerm F (uElem p.1 p.2 ^ β) none) =
        ((Fintype.card F : ℚ) - 1) * φ (none, none) := by
      have hcongr : ∀ p ∈ D.filter (fun p : F × F => p.2 = 0),
          φ (pslPerm F (uElem p.1 p.2 ^ α) none, pslPerm F (uElem p.1 p.2 ^ β) none) =
            φ (none, none) := fun p hp => h0 p.1 p.2 (Finset.mem_filter.mp hp).2
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hD1, nsmul_eq_mul]
      have h1 : 1 ≤ Fintype.card F := by have := card_ge_three hq; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    have hs2 : ∑ p ∈ D.filter (fun p : F × F => ¬ p.2 = 0),
          φ (pslPerm F (uElem p.1 p.2 ^ α) none, pslPerm F (uElem p.1 p.2 ^ β) none) =
        (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1) * v := by
      have hcongr : ∀ p ∈ D.filter (fun p : F × F => ¬ p.2 = 0),
          φ (pslPerm F (uElem p.1 p.2 ^ α) none, pslPerm F (uElem p.1 p.2 ^ β) none) = v :=
        fun p hp => hv p.1 p.2 (Finset.mem_filter.mp hp).2
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hD2, nsmul_eq_mul]
      have h1 : 1 ≤ Fintype.card F := by have := card_ge_three hq; omega
      rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
    rw [hs1, hs2]
  have hq1 : (Fintype.card F : ℚ) + 1 ≠ 0 := card_add_one_ne_zero_rat hq
  dsimp only
  constructor
  · have h := hsum_split (ePlus F)
      (fun a c hc => by rcases (heval_pair a c).1 hc with ⟨h1, h2'⟩; rw [h1, h2'])
      (2 / ((Fintype.card F : ℚ) + 1))
      (fun a c hc => ((heval_pair a c).2 hc).1)
    have heP : ePlus F (none, none) =
        (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1) / ((Fintype.card F : ℚ) + 1) := rfl
    have hT : branchOperator α β (ePlus F) (none, none) =
        (((Fintype.card F : ℚ) - 1) * ePlus F (none, none) +
          (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1) *
            (2 / ((Fintype.card F : ℚ) + 1))) / 2 := by linarith
    rw [hT, heP]
    field_simp
    ring
  · have h := hsum_split (eMinus F)
      (fun a c hc => by rcases (heval_pair a c).1 hc with ⟨h1, h2'⟩; rw [h1, h2'])
      (eps F)
      (fun a c hc => ((heval_pair a c).2 hc).2)
    have heM : eMinus F (none, none) = 0 := rfl
    have heP : ePlus F (none, none) =
        (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1) / ((Fintype.card F : ℚ) + 1) := rfl
    have hT : branchOperator α β (eMinus F) (none, none) =
        ((Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1) * eps F) / 2 := by
      rw [heM, mul_zero, zero_add] at h; linarith
    rw [hT, heP]
    field_simp

omit [DecidableEq (PSL2 F)] in
/-- Entries `a`, `b`, and `c' = -b` of `T|_{U₂}` from the proof of Theorem 1 in the archived note. -/
lemma lemma4_entries (hq : Fintype.card F % 4 = 3) :
    let q : ℚ := (Fintype.card F : ℚ)
    let m : ℚ := (branchCount F : ℚ)
    ip (TOp (ePlus F)) (ePlus F) / (q * (q - 1)) = m * (q + 1) / 2 ∧
    ip (TOp (eMinus F)) (ePlus F) / (q * (q - 1)) = eps F * m * (q + 1) / 2 ∧
    ip (TOp (ePlus F)) (eMinus F) / (q * (q - 1)) = -(eps F * m * (q + 1) / 2) := by
  set q : ℚ := (Fintype.card F : ℚ)
  set m : ℚ := (branchCount F : ℚ)
  have hq0 : q ≠ 0 := (card_pos_rat hq).ne'
  have hq1 : q + 1 ≠ 0 := card_add_one_ne_zero_rat hq
  have hqm1 : q - 1 ≠ 0 := card_sub_one_ne_zero_rat hq
  have heP_ne : ePlus F (none, none) ≠ 0 := by
    change q * (q - 1) / (q + 1) ≠ 0
    exact div_ne_zero (mul_ne_zero hq0 hqm1) hq1
  have heM_zero : eMinus F (none, none) = 0 := rfl
  rcases TOp_on_ePlus_eMinus hq with ⟨hTp, hTm⟩
  have hTp_inf : TOp (ePlus F) (none, none) = m * ((q + 1) / 2) * ePlus F (none, none) := by
    rw [TOp_eq_sum_branches hq]
    have hmap : (branches F).map (fun ab => branchOperator ab.1 ab.2 (ePlus F) (none, none)) =
        (branches F).map (fun _ => ((q + 1) / 2) * ePlus F (none, none)) :=
      List.map_congr_left fun ab hab => (T_ab_eval_inf hq hab).1
    rw [hmap, List.map_const', List.sum_replicate, nsmul_eq_mul]
    simp only [m, branchCount]; ring
  have hTm_inf : TOp (eMinus F) (none, none) =
      eps F * m * ((q + 1) / 2) * ePlus F (none, none) := by
    rw [TOp_eq_sum_branches hq]
    have hmap : (branches F).map (fun ab => branchOperator ab.1 ab.2 (eMinus F) (none, none)) =
        (branches F).map (fun _ => eps F * ((q + 1) / 2) * ePlus F (none, none)) :=
      List.map_congr_left fun ab hab => (T_ab_eval_inf hq hab).2
    rw [hmap, List.map_const', List.sum_replicate, nsmul_eq_mul]
    simp only [m, branchCount]; ring
  have ha : ip (TOp (ePlus F)) (ePlus F) / (q * (q - 1)) = m * (q + 1) / 2 := by
    have h1 := hTp (none, none)
    rw [hTp_inf, heM_zero, mul_zero, add_zero] at h1
    have h2 := mul_right_cancel₀ heP_ne h1
    linarith
  have hb : ip (TOp (eMinus F)) (ePlus F) / (q * (q - 1)) = eps F * m * (q + 1) / 2 := by
    have h1 := hTm (none, none)
    rw [hTm_inf, heM_zero, mul_zero, add_zero] at h1
    have h2 := mul_right_cancel₀ heP_ne h1
    linarith
  have hc' : ip (TOp (ePlus F)) (eMinus F) / (q * (q - 1)) = -(eps F * m * (q + 1) / 2) := by
    have hskew : ip (TOp (ePlus F)) (eMinus F) = -(ip (TOp (eMinus F)) (ePlus F)) := by
      rw [ip_TOp_eq, tauOp_eMinus hq]
      have hneg : TOp (fun p => -(eMinus F p)) = fun p => -(TOp (eMinus F) p) := by
        funext p; unfold TOp; rw [Finset.sum_neg_distrib]
      rw [hneg]
      have htau_neg : tauOp (fun p => -(TOp (eMinus F) p)) =
          fun p => -(tauOp (TOp (eMinus F)) p) := rfl
      rw [htau_neg]
      have h1 : ip (ePlus F) (fun p => -(tauOp (TOp (eMinus F)) p)) =
          -(ip (ePlus F) (tauOp (TOp (eMinus F)))) := by
        unfold ip; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [h1, ← ip_tauOp (ePlus F), tauOp_ePlus hq, tauOp_tauOp, ip_comm]
    rw [hskew, neg_div, hb]
  exact ⟨ha, hb, hc'⟩

end InvarianceAndLemma4

section TraceFormula

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable [Fintype (PSL2 F)] [DecidableEq (PSL2 F)]

/-- Orthogonal projection `P_M : W → M`. -/
def projM (φ : WSpace F) : WSpace F :=
  fun p =>
    φ p
    - (1 / ((Fintype.card F : ℚ) + 1)) * ∑ P' : PG1 F, φ (P', p.2)
    - (1 / ((Fintype.card F : ℚ) + 1)) * ∑ Q' : PG1 F, φ (p.1, Q')
    + (1 / (((Fintype.card F : ℚ) + 1) ^ 2)) * ∑ r : PG1 F × PG1 F, φ r

/-- Orthogonal projection `Q : W → W^{B_∞}`. -/
noncomputable def projB (φ : WSpace F) : WSpace F :=
  fun p =>
    (1 / ((Finset.univ.filter (fun g : PSL2 F => pslPerm F g none = none)).card : ℚ)) *
      ∑ b ∈ Finset.univ.filter (fun g : PSL2 F => pslPerm F g none = none), diagAct b φ p

/-- Orthogonal projection `P₀ : W → W^{G_q}`. -/
noncomputable def projG (φ : WSpace F) : WSpace F :=
  fun p =>
    (1 / (Fintype.card (PSL2 F) : ℚ)) * ∑ k : PSL2 F, diagAct k φ p

/-- The coordinate basis vector of the indicated ordered pair. -/
def deltaW (p₀ : PG1 F × PG1 F) : WSpace F :=
  fun p => if p = p₀ then 1 else 0

/-- The trace computed by summing diagonal coefficients in the coordinate basis. -/
def opTrace (L : WSpace F → WSpace F) : ℚ :=
  ∑ p : PG1 F × PG1 F, L (deltaW p) p

omit [DecidableEq (PSL2 F)] [DecidableEq F] [Fintype (PSL2 F)] in
lemma InM_projM (hq : Fintype.card F % 4 = 3) (φ : WSpace F) : InM (projM φ) := by
  set q : ℚ := (Fintype.card F : ℚ)
  have hq1 : q + 1 ≠ 0 := card_add_one_ne_zero_rat hq
  have hcard : (Fintype.card (PG1 F) : ℚ) = q + 1 := by
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]
  constructor
  · intro Q
    unfold projM
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, hcard]
    have hsum2 : ∑ P : PG1 F, ∑ Q' : PG1 F, φ (P, Q') = ∑ r : PG1 F × PG1 F, φ r :=
      (Fintype.sum_prod_type φ).symm
    rw [hsum2]
    field_simp; ring
  · intro P
    unfold projM
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, hcard]
    have hsum1 : ∑ Q : PG1 F, ∑ P' : PG1 F, φ (P', Q) = ∑ r : PG1 F × PG1 F, φ r := by
      rw [Finset.sum_comm]; exact (Fintype.sum_prod_type φ).symm
    rw [hsum1]
    field_simp; ring

omit [Field F] [DecidableEq (PSL2 F)] [DecidableEq F] [Fintype (PSL2 F)] in
lemma projM_of_InM {φ : WSpace F} (hM : InM φ) : projM φ = φ := by
  funext ⟨P, Q⟩
  unfold projM
  have htot : ∑ r : PG1 F × PG1 F, φ r = 0 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun P' _ => hM.2 P'
  rw [hM.1 Q, hM.2 P, htot]
  ring

omit [Field F] [DecidableEq (PSL2 F)] [DecidableEq F] [Fintype (PSL2 F)] in
lemma ip_projM_symm (φ₁ φ₂ : WSpace F) : ip (projM φ₁) φ₂ = ip φ₁ (projM φ₂) := by
  unfold ip projM
  set q1 : ℚ := (Fintype.card F : ℚ) + 1
  have hA : ∑ p : PG1 F × PG1 F, (∑ P' : PG1 F, φ₁ (P', p.2)) * φ₂ p =
      ∑ p : PG1 F × PG1 F, φ₁ p * (∑ P' : PG1 F, φ₂ (P', p.2)) := by
    simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    calc ∑ P : PG1 F, ∑ Q : PG1 F, ∑ P' : PG1 F, φ₁ (P', Q) * φ₂ (P, Q)
        = ∑ Q : PG1 F, ∑ P : PG1 F, ∑ P' : PG1 F, φ₁ (P', Q) * φ₂ (P, Q) := Finset.sum_comm
      _ = ∑ Q : PG1 F, ∑ P' : PG1 F, ∑ P : PG1 F, φ₁ (P', Q) * φ₂ (P, Q) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ P' : PG1 F, ∑ Q : PG1 F, ∑ P : PG1 F, φ₁ (P', Q) * φ₂ (P, Q) := Finset.sum_comm
  have hB : ∑ p : PG1 F × PG1 F, (∑ Q' : PG1 F, φ₁ (p.1, Q')) * φ₂ p =
      ∑ p : PG1 F × PG1 F, φ₁ p * (∑ Q' : PG1 F, φ₂ (p.1, Q')) := by
    simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_comm
  have hC : ∑ p : PG1 F × PG1 F, (∑ r : PG1 F × PG1 F, φ₁ r) * φ₂ p =
      ∑ p : PG1 F × PG1 F, φ₁ p * (∑ r : PG1 F × PG1 F, φ₂ r) := by
    rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [add_mul, sub_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_assoc]
  have hA' : ∑ p : PG1 F × PG1 F, (1 / q1) * ((∑ P' : PG1 F, φ₁ (P', p.2)) * φ₂ p) =
      ∑ p : PG1 F × PG1 F, φ₁ p * ((1 / q1) * ∑ P' : PG1 F, φ₂ (P', p.2)) := by
    rw [← Finset.mul_sum, hA]
    simp_rw [← mul_left_comm (1 / q1), ← Finset.mul_sum]
  have hB' : ∑ p : PG1 F × PG1 F, (1 / q1) * ((∑ Q' : PG1 F, φ₁ (p.1, Q')) * φ₂ p) =
      ∑ p : PG1 F × PG1 F, φ₁ p * ((1 / q1) * ∑ Q' : PG1 F, φ₂ (p.1, Q')) := by
    rw [← Finset.mul_sum, hB]
    simp_rw [← mul_left_comm (1 / q1), ← Finset.mul_sum]
  have hC' : ∑ p : PG1 F × PG1 F, (1 / q1 ^ 2) * ((∑ r : PG1 F × PG1 F, φ₁ r) * φ₂ p) =
      ∑ p : PG1 F × PG1 F, φ₁ p * ((1 / q1 ^ 2) * ∑ r : PG1 F × PG1 F, φ₂ r) := by
    rw [← Finset.mul_sum, hC]
    simp_rw [← mul_left_comm (1 / q1 ^ 2), ← Finset.mul_sum]
  linarith

omit [DecidableEq (PSL2 F)] [Fintype (PSL2 F)] in
lemma diagAct_projM_comm (g : PSL2 F) (φ : WSpace F) :
    diagAct g (projM φ) = projM (diagAct g φ) := by
  funext ⟨P, Q⟩
  unfold diagAct projM
  have h1 : ∑ P' : PG1 F, φ (pslPerm F g⁻¹ P', pslPerm F g⁻¹ Q) =
      ∑ P' : PG1 F, φ (P', pslPerm F g⁻¹ Q) :=
    Equiv.sum_comp (pslPerm F g⁻¹) (fun P' => φ (P', pslPerm F g⁻¹ Q))
  have h2 : ∑ Q' : PG1 F, φ (pslPerm F g⁻¹ P, pslPerm F g⁻¹ Q') =
      ∑ Q' : PG1 F, φ (pslPerm F g⁻¹ P, Q') :=
    Equiv.sum_comp (pslPerm F g⁻¹) (fun Q' => φ (pslPerm F g⁻¹ P, Q'))
  have h3 : ∑ r : PG1 F × PG1 F, φ (pslPerm F g⁻¹ r.1, pslPerm F g⁻¹ r.2) =
      ∑ r : PG1 F × PG1 F, φ r :=
    Equiv.sum_comp (Equiv.prodCongr (pslPerm F g⁻¹) (pslPerm F g⁻¹)) φ
  rw [h1, h2, h3]

omit [DecidableEq (PSL2 F)] [Fintype F] in
lemma projB_BInf_inv {g : PSL2 F} (hg : pslPerm F g none = none) (φ : WSpace F) :
    diagAct g (projB φ) = projB φ := by
  funext p
  unfold diagAct projB
  congr 1
  set B := Finset.univ.filter (fun k : PSL2 F => pslPerm F k none = none)
  have hmul : ∀ b ∈ B, diagAct b φ (pslPerm F g⁻¹ p.1, pslPerm F g⁻¹ p.2) =
      diagAct (g * b) φ p := fun b _ => by
    rw [diagAct_mul]; rfl
  rw [Finset.sum_congr rfl hmul]
  refine Finset.sum_bij (fun b _ => g * b) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rw [map_mul, Equiv.Perm.mul_apply, hb, hg]
  · intro b₁ _ b₂ _ h; exact mul_left_cancel h
  · intro k hk
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨g⁻¹ * k, ?_, by group⟩
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [map_mul, Equiv.Perm.mul_apply, hk, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    exact hg.symm
  · intro _ _; rfl

omit [DecidableEq (PSL2 F)] [Fintype F] in
lemma projG_G_inv (g : PSL2 F) (φ : WSpace F) :
    diagAct g (projG φ) = projG φ := by
  funext p
  unfold diagAct projG
  congr 1
  have hmul : ∀ k : PSL2 F, diagAct k φ (pslPerm F g⁻¹ p.1, pslPerm F g⁻¹ p.2) =
      diagAct (g * k) φ p := fun k => by rw [diagAct_mul]; rfl
  simp_rw [hmul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun k => diagAct k φ p)

omit [DecidableEq (PSL2 F)] in
lemma ip_projB_symm (φ₁ φ₂ : WSpace F) : ip (projB φ₁) φ₂ = ip φ₁ (projB φ₂) := by
  unfold ip projB
  set B := Finset.univ.filter (fun g : PSL2 F => pslPerm F g none = none)
  have hpullL : ∑ p : PG1 F × PG1 F, ((1 / (B.card : ℚ)) * ∑ b ∈ B, diagAct b φ₁ p) * φ₂ p =
      (1 / (B.card : ℚ)) * ∑ p : PG1 F × PG1 F, ∑ b ∈ B, diagAct b φ₁ p * φ₂ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by rw [mul_assoc, Finset.sum_mul]
  have hpullR : ∑ p : PG1 F × PG1 F, φ₁ p * ((1 / (B.card : ℚ)) * ∑ b ∈ B, diagAct b φ₂ p) =
      (1 / (B.card : ℚ)) * ∑ p : PG1 F × PG1 F, ∑ b ∈ B, φ₁ p * diagAct b φ₂ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by rw [mul_left_comm, Finset.mul_sum]
  rw [hpullL, hpullR]
  congr 1
  rw [Finset.sum_comm]
  have hstep : ∀ b ∈ B,
      ∑ p : PG1 F × PG1 F, diagAct b φ₁ p * φ₂ p =
        ∑ p : PG1 F × PG1 F, φ₁ p * diagAct b⁻¹ φ₂ p := fun b _ => ip_diagAct b φ₁ φ₂
  rw [Finset.sum_congr rfl hstep]
  have hinv : ∑ b ∈ B, ∑ p : PG1 F × PG1 F, φ₁ p * diagAct b⁻¹ φ₂ p =
      ∑ b ∈ B, ∑ p : PG1 F × PG1 F, φ₁ p * diagAct b φ₂ p := by
    refine Finset.sum_bij (fun b _ => b⁻¹) ?_ ?_ ?_ ?_
    · intro b hb
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hb.symm
    · intro b₁ _ b₂ _ h; exact inv_injective h
    · intro b hb
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨b⁻¹, ?_, inv_inv b⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hb.symm
    · intro _ _; rfl
  rw [hinv, Finset.sum_comm]

omit [DecidableEq (PSL2 F)] in
lemma ip_projG_symm (φ₁ φ₂ : WSpace F) : ip (projG φ₁) φ₂ = ip φ₁ (projG φ₂) := by
  unfold ip projG
  have hpullL : ∑ p : PG1 F × PG1 F, ((1 / (Fintype.card (PSL2 F) : ℚ)) * ∑ k : PSL2 F,
    diagAct k φ₁ p) * φ₂ p =
      (1 / (Fintype.card (PSL2 F) : ℚ)) * ∑ p : PG1 F × PG1 F, ∑ k : PSL2 F, diagAct k φ₁ p * φ₂ p
        := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by rw [mul_assoc, Finset.sum_mul]
  have hpullR : ∑ p : PG1 F × PG1 F, φ₁ p * ((1 / (Fintype.card (PSL2 F) : ℚ)) * ∑ k : PSL2 F,
    diagAct k φ₂ p) =
      (1 / (Fintype.card (PSL2 F) : ℚ)) * ∑ p : PG1 F × PG1 F, ∑ k : PSL2 F, φ₁ p * diagAct k φ₂ p
        := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by rw [mul_left_comm, Finset.mul_sum]
  rw [hpullL, hpullR]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [show ∀ k : PSL2 F, ∑ p : PG1 F × PG1 F, diagAct k φ₁ p * φ₂ p =
      ∑ p : PG1 F × PG1 F, φ₁ p * diagAct k⁻¹ φ₂ p from fun k => ip_diagAct k φ₁ φ₂]
  exact (Equiv.sum_comp (Equiv.inv (PSL2 F))
    (fun k => ∑ p : PG1 F × PG1 F, φ₁ p * diagAct k φ₂ p)).trans Finset.sum_comm

omit [DecidableEq (PSL2 F)] in
lemma projB_of_BInf_inv (hq : Fintype.card F % 4 = 3) {φ : WSpace F}
    (hinv : ∀ g : PSL2 F, pslPerm F g none = none → diagAct g φ = φ) :
    projB φ = φ := by
  funext p
  unfold projB
  set B := Finset.univ.filter (fun g : PSL2 F => pslPerm F g none = none)
  have hBne : (B.card : ℚ) ≠ 0 := by
    rw [card_BInf_rat hq]
    have hq0 := (card_pos_rat hq).ne'
    have hqm1 := card_sub_one_ne_zero_rat hq
    exact div_ne_zero (mul_ne_zero hq0 hqm1) two_ne_zero
  have hcongr : ∀ b ∈ B, diagAct b φ p = φ p := fun b hb =>
    congrFun (hinv b (Finset.mem_filter.mp hb).2) p
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  field_simp

omit [DecidableEq (PSL2 F)] in
lemma projG_of_G_inv (hq : Fintype.card F % 4 = 3) {φ : WSpace F}
    (hinv : ∀ g : PSL2 F, diagAct g φ = φ) :
    projG φ = φ := by
  have hGne : (Fintype.card (PSL2 F) : ℚ) ≠ 0 := by
    rw [card_psl2_rat hq]
    have hq0 := (card_pos_rat hq).ne'
    have hq1 := card_add_one_ne_zero_rat hq
    have hqm1 := card_sub_one_ne_zero_rat hq
    have hsq : (Fintype.card F : ℚ) ^ 2 - 1 ≠ 0 := by
      have : (Fintype.card F : ℚ) ^ 2 - 1 = ((Fintype.card F : ℚ) - 1) * ((Fintype.card F : ℚ) +
        1) := by
        ring
      rw [this]; exact mul_ne_zero hqm1 hq1
    exact div_ne_zero (mul_ne_zero hq0 hsq) two_ne_zero
  funext p
  unfold projG
  simp_rw [fun k : PSL2 F => congrFun (hinv k) p]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

omit [DecidableEq (PSL2 F)] in
/-- Explicit rank-2 projection identity: `(Q - P₀) P_M = (e_+ e_+^T + e_- e_-^T) / (q(q - 1))`. -/
lemma projB_sub_projG_projM (hq : Fintype.card F % 4 = 3) (φ : WSpace F) (p : PG1 F × PG1 F) :
    projB (projM φ) p - projG (projM φ) p =
      (ip φ (ePlus F) / ((Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1))) * ePlus F p +
      (ip φ (eMinus F) / ((Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1))) * eMinus F p := by
  have hBM : InM (projB (projM φ)) := by
    constructor
    · intro Q
      unfold projB; rw [← Finset.mul_sum, Finset.sum_comm]
      have : ∀ b ∈ Finset.univ.filter (fun g : PSL2 F => pslPerm F g none = none),
          ∑ P : PG1 F, diagAct b (projM φ) (P, Q) = 0 :=
        fun b _ => (InM_diagAct b (InM_projM hq φ)).1 Q
      rw [Finset.sum_congr rfl this, Finset.sum_const_zero, mul_zero]
    · intro P
      unfold projB; rw [← Finset.mul_sum, Finset.sum_comm]
      have : ∀ b ∈ Finset.univ.filter (fun g : PSL2 F => pslPerm F g none = none),
          ∑ Q : PG1 F, diagAct b (projM φ) (P, Q) = 0 :=
        fun b _ => (InM_diagAct b (InM_projM hq φ)).2 P
      rw [Finset.sum_congr rfl this, Finset.sum_const_zero, mul_zero]
  have hGM : InM (projG (projM φ)) := by
    constructor
    · intro Q
      unfold projG; rw [← Finset.mul_sum, Finset.sum_comm]
      have : ∀ k : PSL2 F, ∑ P : PG1 F, diagAct k (projM φ) (P, Q) = 0 :=
        fun k => (InM_diagAct k (InM_projM hq φ)).1 Q
      simp_rw [this, Finset.sum_const_zero, mul_zero]
    · intro P
      unfold projG; rw [← Finset.mul_sum, Finset.sum_comm]
      have : ∀ k : PSL2 F, ∑ Q : PG1 F, diagAct k (projM φ) (P, Q) = 0 :=
        fun k => (InM_diagAct k (InM_projM hq φ)).2 P
      simp_rw [this, Finset.sum_const_zero, mul_zero]
  have hdB := decomp_in_M_BInf hq hBM (fun g hg => projB_BInf_inv hg (projM φ)) p
  have hdG := decomp_in_M_BInf hq hGM (fun g _ => projG_G_inv g (projM φ)) p
  have hBu : ip (projB (projM φ)) (uDiag F) = ip φ (uDiag F) := by
    rw [ip_projB_symm, projB_of_BInf_inv hq (fun g _ => diagAct_uDiag g), ip_projM_symm,
      projM_of_InM InM_uDiag]
  have hBp : ip (projB (projM φ)) (ePlus F) = ip φ (ePlus F) := by
    rw [ip_projB_symm, projB_of_BInf_inv hq (fun g hg => diagAct_ePlus_BInf hg), ip_projM_symm,
      projM_of_InM (InM_ePlus hq)]
  have hBm : ip (projB (projM φ)) (eMinus F) = ip φ (eMinus F) := by
    rw [ip_projB_symm, projB_of_BInf_inv hq (fun g hg => diagAct_eMinus_BInf hg), ip_projM_symm,
      projM_of_InM (InM_eMinus hq)]
  have hGu : ip (projG (projM φ)) (uDiag F) = ip φ (uDiag F) := by
    rw [ip_projG_symm, projG_of_G_inv hq (fun g => diagAct_uDiag g), ip_projM_symm,
      projM_of_InM InM_uDiag]
  have hGp : ip (projG (projM φ)) (ePlus F) = 0 := by
    have hsmul := eq_smul_uDiag_of_G_inv hGM (fun g => projG_G_inv g (projM φ))
    have hfun : projG (projM φ) = fun r => (-(projG (projM φ) (none, some 0))) * uDiag F r :=
      funext hsmul
    rw [hfun, ip_smul_left, ip_comm, ip_ePlus_uDiag hq, mul_zero]
  have hGm : ip (projG (projM φ)) (eMinus F) = 0 := by
    have hsmul := eq_smul_uDiag_of_G_inv hGM (fun g => projG_G_inv g (projM φ))
    have hfun : projG (projM φ) = fun r => (-(projG (projM φ) (none, some 0))) * uDiag F r :=
      funext hsmul
    rw [hfun, ip_smul_left, ip_comm, ip_eMinus_uDiag hq, mul_zero]
  rw [hBu, hBp, hBm] at hdB
  rw [hGu, hGp, hGm] at hdG
  rw [hdB, hdG]
  ring

omit [DecidableEq (PSL2 F)] [Fintype (PSL2 F)] in
lemma opTrace_conj_diagAct (g : PSL2 F) (L : WSpace F → WSpace F) :
    opTrace (fun φ => diagAct g (L (diagAct g⁻¹ φ))) = opTrace L := by
  unfold opTrace
  let e : PG1 F × PG1 F ≃ PG1 F × PG1 F := Equiv.prodCongr (pslPerm F g⁻¹) (pslPerm F g⁻¹)
  have hdelta : ∀ p : PG1 F × PG1 F, diagAct g⁻¹ (deltaW p) = deltaW (e p) := by
    intro ⟨P, Q⟩
    funext ⟨R, S⟩
    simp only [diagAct, deltaW, inv_inv, e, Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq]
    have h1 : pslPerm F g R = P ↔ R = pslPerm F g⁻¹ P := by
      rw [map_inv, Equiv.Perm.inv_def, Equiv.eq_symm_apply]
    have h2 : pslPerm F g S = Q ↔ S = pslPerm F g⁻¹ Q := by
      rw [map_inv, Equiv.Perm.inv_def, Equiv.eq_symm_apply]
    simp [h1, h2]
  calc ∑ p : PG1 F × PG1 F, diagAct g (L (diagAct g⁻¹ (deltaW p))) p
      = ∑ p : PG1 F × PG1 F, L (deltaW (e p)) (e p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hdelta p]; rfl
    _ = ∑ q : PG1 F × PG1 F, L (deltaW q) q := Equiv.sum_comp e (fun q => L (deltaW q) q)

omit [DecidableEq (PSL2 F)] [Fintype (PSL2 F)] in
lemma opTrace_shift_projM (hq : Fintype.card F % 4 = 3) (u v : PSL2 F) :
    opTrace (fun φ => fun p => projM φ (pslPerm F u p.1, pslPerm F v p.2)) =
      ((fixCount u : ℚ) - 1) * ((fixCount v : ℚ) - 1) := by
  have hq1 : (Fintype.card F : ℚ) + 1 ≠ 0 := card_add_one_ne_zero_rat hq
  have hfix : ∀ (w : PSL2 F),
      (∑ P : PG1 F, if pslPerm F w P = P then (1 : ℚ) else 0) = (fixCount w : ℚ) := by
    intro w; unfold fixCount; rw [Finset.sum_boole]
  unfold opTrace projM deltaW
  set q : ℚ := (Fintype.card F : ℚ)
  have hterm : ∀ P Q : PG1 F,
      (if (pslPerm F u P, pslPerm F v Q) = (P, Q) then (1 : ℚ) else 0)
      - (1 / (q + 1)) * ∑ P' : PG1 F, (if (P', pslPerm F v Q) = (P, Q) then (1 : ℚ) else 0)
      - (1 / (q + 1)) * ∑ Q' : PG1 F, (if (pslPerm F u P, Q') = (P, Q) then (1 : ℚ) else 0)
      + (1 / (q + 1) ^ 2) * ∑ r : PG1 F × PG1 F, (if r = (P, Q) then (1 : ℚ) else 0) =
      (if pslPerm F u P = P then (1 : ℚ) else 0) * (if pslPerm F v Q = Q then (1 : ℚ) else 0)
      - (1 / (q + 1)) * (if pslPerm F v Q = Q then (1 : ℚ) else 0)
      - (1 / (q + 1)) * (if pslPerm F u P = P then (1 : ℚ) else 0)
      + (1 / (q + 1) ^ 2) := by
    intro P Q
    have h1 : (if (pslPerm F u P, pslPerm F v Q) = (P, Q) then (1 : ℚ) else 0) =
        (if pslPerm F u P = P then (1 : ℚ) else 0) * (if pslPerm F v Q = Q then (1 : ℚ) else 0)
          := by
      simp only [Prod.mk.injEq]; split_ifs <;> simp_all
    have h2 : ∑ P' : PG1 F, (if (P', pslPerm F v Q) = (P, Q) then (1 : ℚ) else 0) =
        if pslPerm F v Q = Q then (1 : ℚ) else 0 := by
      by_cases hv : pslPerm F v Q = Q
      · simp [hv]
      · simp [hv]
    have h3 : ∑ Q' : PG1 F, (if (pslPerm F u P, Q') = (P, Q) then (1 : ℚ) else 0) =
        if pslPerm F u P = P then (1 : ℚ) else 0 := by
      by_cases hu : pslPerm F u P = P
      · simp [hu]
      · simp [hu]
    have h4 : ∑ r : PG1 F × PG1 F, (if r = (P, Q) then (1 : ℚ) else 0) = 1 := by
      simp
    rw [h1, h2, h3, h4, mul_one]
  rw [Fintype.sum_prod_type]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hfix, Finset.sum_const, Finset.card_univ, Fintype.card_option, nsmul_eq_mul]
  dsimp only [q]
  push_cast
  field_simp
  rw [← Finset.mul_sum, hfix]
  ring

omit [DecidableEq (PSL2 F)] in
private lemma opTrace_T_ab_projB_projM (α β : ℤ)
    (hGne : (Fintype.card (PSL2 F) : ℚ) ≠ 0)
    (hBne : (((Finset.univ.filter (fun g : PSL2 F => pslPerm F g none = none)).card) : ℚ) ≠ 0) :
    opTrace (fun φ : WSpace F => branchOperator α β (projB (projM φ))) =
    (1 / (Fintype.card (PSL2 F) : ℚ)) *
      ∑ k : PSL2 F, (fixCount k : ℚ) * opTrace (fun φ : WSpace F => branchOperator α β (diagAct k
        (projM φ))) := by
  let B := Finset.univ.filter (fun g : PSL2 F => pslPerm F g none = none)
  change (B.card : ℚ) ≠ 0 at hBne
  have hconj : ∀ g : PSL2 F,
      opTrace (fun φ : WSpace F => branchOperator α β (projB (projM φ))) =
        (1 / (B.card : ℚ)) *
          ∑ b ∈ B, opTrace (fun φ : WSpace F =>
            branchOperator α β (diagAct (g * b * g⁻¹) (projM φ))) := by
    intro g
    rw [← opTrace_conj_diagAct g (fun φ : WSpace F => branchOperator α β (projB (projM φ)))]
    have hcomm : ∀ φ : WSpace F,
        diagAct g (branchOperator α β (projB (projM (diagAct g⁻¹ φ)))) =
          fun p => (1 / (B.card : ℚ)) *
            ∑ b ∈ B, branchOperator α β (diagAct (g * b * g⁻¹) (projM φ)) p := by
      intro φ
      rw [diagAct_T_ab_comm, ← diagAct_projM_comm]
      have hproj : diagAct g (projB (diagAct g⁻¹ (projM φ))) =
          fun p => (1 / (B.card : ℚ)) * ∑ b ∈ B, diagAct (g * b * g⁻¹) (projM φ) p := by
        funext p
        unfold diagAct projB
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        have h1 := congrFun (diagAct_mul g (b * g⁻¹) (projM φ)) p
        have h2 := congrFun (diagAct_mul b g⁻¹ (projM φ)) (pslPerm F g⁻¹ p.1, pslPerm F g⁻¹ p.2)
        rw [mul_assoc]
        exact (h1.trans (by simp [diagAct])).symm
      rw [hproj]
      funext p
      unfold branchOperator
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    unfold opTrace
    simp_rw [hcomm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  -- Average hconj over all g : PSL2 F
  have havg : (Fintype.card (PSL2 F) : ℚ) * opTrace (fun φ : WSpace F => branchOperator α β (projB
    (projM φ))) =
      (1 / (B.card : ℚ)) *
        ∑ g : PSL2 F, ∑ b ∈ B,
          opTrace (fun φ : WSpace F => branchOperator α β (diagAct (g * b * g⁻¹) (projM φ))) := by
    have hsum := Finset.sum_congr rfl fun g (_ : g ∈ Finset.univ) => hconj g
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    exact hsum
  -- Group pairs (g, b) by k = g * b * g⁻¹: fiber size is B.card * fixCount k
  have hgroup :
      ∑ g : PSL2 F, ∑ b ∈ B,
          opTrace (fun φ : WSpace F => branchOperator α β (diagAct (g * b * g⁻¹) (projM φ))) =
        ∑ k : PSL2 F,
          ((B.card : ℚ) * (fixCount k : ℚ)) *
            opTrace (fun φ : WSpace F => branchOperator α β (diagAct k (projM φ))) := by
    set f : PSL2 F → ℚ := fun k =>
      opTrace (fun φ : WSpace F => branchOperator α β (diagAct k (projM φ)))
    have hprod : ∑ g : PSL2 F, ∑ b ∈ B, f (g * b * g⁻¹) =
        ∑ gb ∈ Finset.univ ×ˢ B, f (gb.1 * gb.2 * gb.1⁻¹) :=
      (Finset.sum_product (Finset.univ : Finset (PSL2 F)) B (fun gb => f (gb.1 * gb.2 *
        gb.1⁻¹))).symm
    rw [hprod]
    have hpart : ∑ gb ∈ Finset.univ ×ˢ B, f (gb.1 * gb.2 * gb.1⁻¹) =
        ∑ k : PSL2 F,
          ∑ gb ∈ (Finset.univ ×ˢ B).filter (fun gb : PSL2 F × PSL2 F => gb.1 * gb.2 * gb.1⁻¹ = k),
            f (gb.1 * gb.2 * gb.1⁻¹) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext gb; simp
      · intro k₁ _ k₂ _ hne
        exact Finset.disjoint_filter.mpr fun gb _ h1 h2 => hne (h1.symm.trans h2)
    rw [hpart]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcongr : ∀ gb ∈ (Finset.univ ×ˢ B).filter (fun gb : PSL2 F × PSL2 F =>
      gb.1 * gb.2 * gb.1⁻¹ = k),
        f (gb.1 * gb.2 * gb.1⁻¹) = f k := fun gb hgb => congrArg f (Finset.mem_filter.mp hgb).2
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Count {(g, b) ∈ G × B : g * b * g⁻¹ = k} = B.card * fixCount k
    have hfib_eq :
        ((Finset.univ ×ˢ B).filter (fun gb : PSL2 F × PSL2 F => gb.1 * gb.2 * gb.1⁻¹ = k)).card =
          (Finset.univ.filter (fun g : PSL2 F => pslPerm F k (pslPerm F g none) = pslPerm F g
            none)).card := by
      refine Finset.card_bij (fun gb _ => gb.1) ?_ ?_ ?_
      · intro ⟨g, b⟩ hgb
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, B] at hgb ⊢
        have hkb : g⁻¹ * k * g = b := by
          calc g⁻¹ * k * g = g⁻¹ * (g * b * g⁻¹) * g := by rw [← hgb.2]
            _ = b := by group
        have h1 : pslPerm F (g⁻¹ * k * g) none = none := by rw [hkb]; exact hgb.1
        simp only [map_mul, Equiv.Perm.mul_apply] at h1
        have h2 := congrArg (pslPerm F g) h1
        rwa [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
          Equiv.Perm.one_apply] at h2
      · intro ⟨g₁, b₁⟩ h1 ⟨g₂, b₂⟩ h2 hg
        dsimp only at hg
        subst hg
        have hk1 : g₁ * b₁ * g₁⁻¹ = k := (Finset.mem_filter.mp h1).2
        have hk2 : g₁ * b₂ * g₁⁻¹ = k := (Finset.mem_filter.mp h2).2
        exact Prod.ext rfl (mul_left_cancel (mul_right_cancel (hk1.trans hk2.symm)))
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        refine ⟨(g, g⁻¹ * k * g), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, B]
        refine ⟨?_, by group⟩
        simp only [map_mul, Equiv.Perm.mul_apply, hg]
        rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [hfib_eq]
    -- Partition {g : k • (g • ∞) = g • ∞} by P = g • ∞
    have hpartP :
        (Finset.univ.filter (fun g : PSL2 F => pslPerm F k (pslPerm F g none) = pslPerm F g
          none)).card =
          ∑ P ∈ Finset.univ.filter (fun P : PG1 F => pslPerm F k P = P),
            (Finset.univ.filter (fun g : PSL2 F => pslPerm F g none = P)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext g
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hg; exact ⟨pslPerm F g none, hg, rfl⟩
        · rintro ⟨P, hP, rfl⟩; exact hP
      · intro P₁ _ P₂ _ hne
        exact Finset.disjoint_filter.mpr fun g _ h1 h2 => hne (h1.symm.trans h2)
    rw [hpartP, Finset.sum_congr rfl (fun P _ => card_pslPerm_none_fiber P),
      Finset.sum_const, smul_eq_mul]
    unfold fixCount
    push_cast; ring
  rw [hgroup] at havg
  have hsimp : (1 / (B.card : ℚ)) *
      ∑ k : PSL2 F, ((B.card : ℚ) * (fixCount k : ℚ)) *
        opTrace (fun φ : WSpace F => branchOperator α β (diagAct k (projM φ))) =
      ∑ k : PSL2 F, (fixCount k : ℚ) *
        opTrace (fun φ : WSpace F => branchOperator α β (diagAct k (projM φ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  rw [hsimp] at havg
  have hdiv := congrArg (fun z => (1 / (Fintype.card (PSL2 F) : ℚ)) * z) havg
  field_simp at hdiv ⊢
  linarith

omit [DecidableEq (PSL2 F)] in
/-- Elementary extension of Lemma 2(c) of the archived note to arbitrary integer exponents. -/
lemma trace_T_ab_U2 (hq : Fintype.card F % 4 = 3) (α β : ℤ) :
    let q : ℚ := (Fintype.card F : ℚ)
    (ip (branchOperator α β (ePlus F)) (ePlus F) +
      ip (branchOperator α β (eMinus F)) (eMinus F)) / (q * (q - 1)) =
      (((unipFinset F).card : ℚ) /
        (Fintype.card (PSL2 F) : ℚ)) *
      ∑ k : PSL2 F,
        ((fixCount k : ℚ) - 1) *
        ((fixCount ((hElem F) ^ α * k) : ℚ) - 1) *
        ((fixCount ((hElem F) ^ β * k) : ℚ) - 1) := by
  set q : ℚ := (Fintype.card F : ℚ)
  set U := unipFinset F
  set B := Finset.univ.filter (fun g : PSL2 F => pslPerm F g none = none)
  have hGne : (Fintype.card (PSL2 F) : ℚ) ≠ 0 := by
    rw [card_psl2_rat hq]
    have hq0 := (card_pos_rat hq).ne'
    have hq1 := card_add_one_ne_zero_rat hq
    have hqm1 := card_sub_one_ne_zero_rat hq
    have hsq : q ^ 2 - 1 = (q - 1) * (q + 1) := by ring
    rw [hsq]; exact div_ne_zero (mul_ne_zero hq0 (mul_ne_zero hqm1 hq1)) two_ne_zero
  have hBne : (B.card : ℚ) ≠ 0 := by
    rw [card_BInf_rat hq]
    exact div_ne_zero (mul_ne_zero (card_pos_rat hq).ne' (card_sub_one_ne_zero_rat hq)) two_ne_zero
  -- Express the two inner products as a difference of traces.
  have hLHS :
      (ip (branchOperator α β (ePlus F)) (ePlus F) +
      ip (branchOperator α β (eMinus F)) (eMinus F)) / (q * (q - 1)) =
        opTrace (fun φ : WSpace F => branchOperator α β (projB (projM φ))) -
        opTrace (fun φ : WSpace F => branchOperator α β (projG (projM φ))) := by
    have hTlin : ∀ (φ : WSpace F) (p : PG1 F × PG1 F),
        branchOperator α β (projB (projM φ)) p - branchOperator α β (projG (projM φ)) p =
          (ip φ (ePlus F) / (q * (q - 1))) * branchOperator α β (ePlus F) p +
          (ip φ (eMinus F) / (q * (q - 1))) * branchOperator α β (eMinus F) p := by
      intro φ p
      unfold branchOperator
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact projB_sub_projG_projM hq φ (pslPerm F (x ^ α) p.1, pslPerm F (x ^ β) p.2)
    have hip_delta : ∀ (p₀ : PG1 F × PG1 F) (ψ : WSpace F), ip (deltaW p₀) ψ = ψ p₀ := by
      intro p₀ ψ; unfold ip deltaW; simp
    unfold opTrace
    rw [← Finset.sum_sub_distrib]
    simp_rw [hTlin, hip_delta, Finset.sum_add_distrib]
    unfold ip
    simp_rw [div_eq_mul_inv, mul_right_comm _ (q * (q - 1))⁻¹, ← Finset.sum_mul,
      mul_comm (ePlus F _), mul_comm (eMinus F _)]
    ring
  -- Step 2: Express opTrace (branchOperator ∘ projB ∘ projM) via averaging over G_q
  have htrB := opTrace_T_ab_projB_projM α β hGne hBne
  -- Step 3: Express opTrace (branchOperator ∘ projG ∘ projM)
  have htrG : opTrace (fun φ : WSpace F => branchOperator α β (projG (projM φ))) =
      (1 / (Fintype.card (PSL2 F) : ℚ)) *
        ∑ k : PSL2 F, opTrace (fun φ : WSpace F => branchOperator α β (diagAct k (projM φ))) := by
    unfold opTrace branchOperator projG
    simp_rw [← Finset.mul_sum]
    congr 1
    calc ∑ p : PG1 F × PG1 F, ∑ x ∈ U, ∑ k : PSL2 F,
            diagAct k (projM (deltaW p)) (pslPerm F (x ^ α) p.1, pslPerm F (x ^ β) p.2)
        = ∑ p : PG1 F × PG1 F, ∑ k : PSL2 F, ∑ x ∈ U,
            diagAct k (projM (deltaW p)) (pslPerm F (x ^ α) p.1, pslPerm F (x ^ β) p.2) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k : PSL2 F, ∑ p : PG1 F × PG1 F, ∑ x ∈ U,
            diagAct k (projM (deltaW p)) (pslPerm F (x ^ α) p.1, pslPerm F (x ^ β) p.2) :=
          Finset.sum_comm
  -- Step 4: Evaluate opTrace (branchOperator ∘ diagAct k ∘ projM)
  have htrK : ∀ k : PSL2 F,
      opTrace (fun φ : WSpace F => branchOperator α β (diagAct k (projM φ))) =
        ∑ x ∈ U,
          ((fixCount (k⁻¹ * x ^ α) : ℚ) - 1) * ((fixCount (k⁻¹ * x ^ β) : ℚ) - 1) := by
    intro k
    have hstep : opTrace (fun φ : WSpace F => branchOperator α β (diagAct k (projM φ))) =
        ∑ x ∈ U, opTrace (fun φ : WSpace F => fun p =>
          projM φ (pslPerm F (k⁻¹ * x ^ α) p.1, pslPerm F (k⁻¹ * x ^ β) p.2)) := by
      unfold opTrace branchOperator diagAct
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_congr rfl fun ⟨P, Q⟩ _ => ?_
      simp [map_mul]
    rw [hstep]
    refine Finset.sum_congr rfl fun x _ => opTrace_shift_projM hq (k⁻¹ * x ^ α) (k⁻¹ * x ^ β)
  -- Step 5: Combine Steps 1-4 and use conjugacy of U to hElem F
  dsimp only
  rw [hLHS, htrB, htrG, ← mul_sub, ← Finset.sum_sub_distrib]
  have hsub : ∀ k : PSL2 F,
      (fixCount k : ℚ) * opTrace (fun φ : WSpace F => branchOperator α β (diagAct k (projM φ))) -
        opTrace (fun φ : WSpace F => branchOperator α β (diagAct k (projM φ))) =
      ∑ x ∈ U,
        ((fixCount k : ℚ) - 1) *
        ((fixCount (k⁻¹ * x ^ α) : ℚ) - 1) *
        ((fixCount (k⁻¹ * x ^ β) : ℚ) - 1) := by
    intro k
    rw [htrK k]
    have : (fixCount k : ℚ) *
        (∑ x ∈ U, ((fixCount (k⁻¹ * x ^ α) : ℚ) - 1) * ((fixCount (k⁻¹ * x ^ β) : ℚ) - 1)) -
        (∑ x ∈ U, ((fixCount (k⁻¹ * x ^ α) : ℚ) - 1) * ((fixCount (k⁻¹ * x ^ β) : ℚ) - 1)) =
      ((fixCount k : ℚ) - 1) *
        (∑ x ∈ U, ((fixCount (k⁻¹ * x ^ α) : ℚ) - 1) * ((fixCount (k⁻¹ * x ^ β) : ℚ) - 1)) := by
      ring
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  simp_rw [hsub]
  rw [Finset.sum_comm]
  have hconst_x : ∀ x ∈ U,
      ∑ k : PSL2 F,
          ((fixCount k : ℚ) - 1) *
          ((fixCount (k⁻¹ * x ^ α) : ℚ) - 1) *
          ((fixCount (k⁻¹ * x ^ β) : ℚ) - 1) =
        ∑ k : PSL2 F,
          ((fixCount k : ℚ) - 1) *
          ((fixCount ((hElem F) ^ α * k) : ℚ) - 1) *
          ((fixCount ((hElem F) ^ β * k) : ℚ) - 1) := by
    intro x hx
    have hx' : x ∈ unipClass F := mem_unipFinset.mp hx
    rcases hx' with ⟨c, rfl⟩
    -- Reindex k ↦ (c * k' * c⁻¹)⁻¹ = c * k'⁻¹ * c⁻¹
    let e : PSL2 F ≃ PSL2 F :=
      { toFun := fun k => c * k⁻¹ * c⁻¹
        invFun := fun k => (c⁻¹ * k * c)⁻¹
        left_inv := fun k => by group
        right_inv := fun k => by group }
    calc ∑ k : PSL2 F,
            ((fixCount k : ℚ) - 1) *
            ((fixCount (k⁻¹ * (c * hElem F * c⁻¹) ^ α) : ℚ) - 1) *
            ((fixCount (k⁻¹ * (c * hElem F * c⁻¹) ^ β) : ℚ) - 1)
        = ∑ k : PSL2 F,
            ((fixCount (e k) : ℚ) - 1) *
            ((fixCount ((e k)⁻¹ * (c * hElem F * c⁻¹) ^ α) : ℚ) - 1) *
            ((fixCount ((e k)⁻¹ * (c * hElem F * c⁻¹) ^ β) : ℚ) - 1) :=
          (Equiv.sum_comp e _).symm
      _ = ∑ k : PSL2 F,
            ((fixCount k : ℚ) - 1) *
            ((fixCount ((hElem F) ^ α * k) : ℚ) - 1) *
            ((fixCount ((hElem F) ^ β * k) : ℚ) - 1) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hek : e k = c * k⁻¹ * c⁻¹ := rfl
          have hek_inv : (e k)⁻¹ = c * k * c⁻¹ := by rw [hek]; group
          have hf0 : fixCount (e k) = fixCount k := by
            rw [hek, fixCount_conj, fixCount_inv]
          have hf1 : ∀ n : ℤ,
              fixCount ((e k)⁻¹ * (c * hElem F * c⁻¹) ^ n) = fixCount ((hElem F) ^ n * k) := by
            intro n
            rw [hek_inv, conj_zpow]
            have hmul : c * k * c⁻¹ * (c * (hElem F) ^ n * c⁻¹) =
                c * (k * (hElem F) ^ n) * c⁻¹ := by group
            rw [hmul, fixCount_conj, fixCount_mul_comm]
          rw [hf0, hf1 α, hf1 β]
  rw [Finset.sum_congr rfl hconst_x, Finset.sum_const, nsmul_eq_mul]
  ring

end TraceFormula

end Razafimahatratra2612

end
