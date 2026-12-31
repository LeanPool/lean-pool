/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.MinimalSubshift.Defs
public import LeanPool.MinimalSubshift.ThompsonV
public import LeanPool.MinimalSubshift.ThompsonSFT
public import Mathlib.Basic.Countable.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.SemidirectProduct

-- Modified by Lean Pool contributors for this port.

/-! # The wandering subgroup and the semidirect product -/

@[expose] public section

namespace MinimalSubshift

/-! ### Part 1: Ping-Pong Embedding `F_2 →* V` and Disjoint-Support Commutator

The upstream Lean proof adapts Le's Proposition 4(1) to a free-group action. The
disjoint-support commutator is the argument in Proposition 4(3).
-/

/-- The cylinder used as the wandering set of the ping-pong action. -/
def U₀ : Set Cantor := cyl [false, false, false]

/-- The base word for the cylinder attached to a ping-pong generator or its inverse. -/
def ppWord : Bool × Bool → List Bool
  | (false, true) => [false, false, true]
  | (false, false) => [false, true]
  | (true, true) => [true, false]
  | (true, false) => [true, true]

/-- The prefix substitution table for a ping-pong generator or its inverse. -/
def ppTable : Bool × Bool → List (List Bool × List Bool)
  | (false, true) => pingPongAlphaTable
  | (false, false) => swapTable pingPongAlphaTable
  | (true, true) => pingPongBetaTable
  | (true, false) => swapTable pingPongBetaTable

/-- The Thompson permutation realizing the chosen ping-pong table. -/
def ppEval (p : Bool × Bool) : ↥V :=
  let g := if p.1 then pingPongBeta else pingPongAlpha
  cond p.2 g g⁻¹

lemma ppEval_apply (p : Bool × Bool) (ξ : Cantor) :
    (ppEval p).val ξ = evalTable (ppTable p) ξ := by
  rcases p with ⟨a, s⟩
  cases a <;> cases s <;> rfl

/-- Checks disjointness of two cylinders on prefixes of length three. -/
def checkDisjWords (u v : List Bool) : Bool :=
  (wordsOfLen 3).all fun w => !(w.take u.length == u && w.take v.length == v)

lemma disjoint_cyl_of_check {u v : List Bool} (hu : u.length ≤ 3) (hv : v.length ≤ 3)
    (h : checkDisjWords u v = true) :
    Disjoint (cyl u) (cyl v) := by
  rw [Set.disjoint_left]
  intro ξ hξu hξv
  let w := takePrefix 3 ξ
  have hw : w ∈ wordsOfLen 3 := mem_wordsOfLen_iff.mpr (length_takePrefix 3 ξ)
  have hall := List.all_eq_true.mp h w hw
  have htu : w.take u.length = u := by
    rw [take_takePrefix u.length 3 hu ξ]
    exact (mem_cyl_iff_takePrefix u ξ).mp hξu
  have htv : w.take v.length = v := by
    rw [take_takePrefix v.length 3 hv ξ]
    exact (mem_cyl_iff_takePrefix v ξ).mp hξv
  simp [htu, htv] at hall

lemma ppWord_length_le_3 (p : Bool × Bool) : (ppWord p).length ≤ 3 := by
  rcases p with ⟨a, s⟩
  cases a <;> cases s <;> decide

lemma disjoint_U0_ppWord (p : Bool × Bool) : Disjoint U₀ (cyl (ppWord p)) := by
  apply disjoint_cyl_of_check (by decide) (ppWord_length_le_3 p)
  rcases p with ⟨a, s⟩
  cases a <;> cases s <;> decide

lemma disjoint_ppWord_of_ne {p q : Bool × Bool} (hne : p ≠ q) :
    Disjoint (cyl (ppWord p)) (cyl (ppWord q)) := by
  apply disjoint_cyl_of_check (ppWord_length_le_3 p) (ppWord_length_le_3 q)
  rcases p with ⟨a₁, s₁⟩
  rcases q with ⟨a₂, s₂⟩
  cases a₁ <;> cases s₁ <;> cases a₂ <;> cases s₂ <;> first | exact (hne rfl).elim | decide

/-- Checks the ping-pong inclusion on prefixes of length five. -/
def checkPP (p : Bool × Bool) : Bool :=
  let src := ppWord (p.1, !p.2)
  let dst := ppWord p
  (wordsOfLen 5).all fun w =>
    if w.take src.length == src then true
    else match evalWord (ppTable p) w with
      | some out => dst.length ≤ out.length && out.take dst.length == dst
      | none => false

lemma checkPP_true (p : Bool × Bool) : checkPP p = true := by
  rcases p with ⟨a, s⟩
  cases a <;> cases s <;> decide

lemma ppEval_maps_compl (p : Bool × Bool) {ξ : Cantor}
    (hξ : ξ ∉ cyl (ppWord (p.1, !p.2))) :
    (ppEval p).val ξ ∈ cyl (ppWord p) := by
  let src := ppWord (p.1, !p.2)
  let dst := ppWord p
  let w := takePrefix 5 ξ
  let η := dropPrefixN 5 ξ
  have hw_len : w.length = 5 := length_takePrefix 5 ξ
  have hw_mem : w ∈ wordsOfLen 5 := mem_wordsOfLen_iff.mpr hw_len
  have hsrc_le : src.length ≤ 5 :=
    Nat.le_trans (ppWord_length_le_3 (p.1, !p.2)) (by decide)
  have hnot_src : (w.take src.length == src) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    apply hξ
    rw [mem_cyl_iff_takePrefix, ← take_takePrefix src.length 5 hsrc_le ξ]
    exact heq
  have hall := List.all_eq_true.mp (checkPP_true p) w hw_mem
  change (if w.take src.length == src then true
    else match evalWord (ppTable p) w with
      | some out => dst.length ≤ out.length && out.take dst.length == dst
      | none => false) = true at hall
  rw [hnot_src] at hall
  simp only [Bool.false_eq_true, ↓reduceIte] at hall
  rcases hm : evalWord (ppTable p) w with _ | out
  · rw [hm] at hall; simp at hall
  · rw [hm] at hall
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
    obtain ⟨hdst_le, htake_dst⟩ := hall
    have heval : (ppEval p).val ξ = prepend out η := by
      rw [ppEval_apply, ← prepend_takePrefix_dropPrefixN 5 ξ]
      exact evalWord_sound (ppTable p) w out hm η
    rw [heval, mem_cyl_iff_takePrefix, ← take_takePrefix dst.length out.length hdst_le,
      takePrefix_prepend]
    exact htake_dst

/-- The free-group homomorphism induced by the two ping-pong permutations. -/
def pingPongHom : FreeGroup Bool →* ↥V :=
  FreeGroup.lift (fun b : Bool => if b then pingPongBeta else pingPongAlpha)

lemma ppEval_word_mem (p : Bool × Bool) (tl : List (Bool × Bool))
    (hred : ∀ L₂ x b L₃, p :: tl ≠ L₂ ++ (x, b) :: (x, !b) :: L₃)
    {ξ : Cantor} (hξ : ξ ∈ U₀) :
    (((p :: tl).map ppEval).prod).val ξ ∈ cyl (ppWord p) := by
  induction tl generalizing p with
  | nil =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    apply ppEval_maps_compl p
    exact Set.disjoint_left.mp (disjoint_U0_ppWord (p.1, !p.2)) hξ
  | cons q tl' ih =>
    have hred_tl : ∀ L₂ x b L₃, q :: tl' ≠ L₂ ++ (x, b) :: (x, !b) :: L₃ := by
      intro L₂ x b L₃ h
      exact hred (p :: L₂) x b L₃ (by simp [h])
    have hη : (((q :: tl').map ppEval).prod).val ξ ∈ cyl (ppWord q) := ih q hred_tl
    have hqp_ne : q ≠ (p.1, !p.2) := by
      rintro rfl
      exact hred [] p.1 p.2 tl' rfl
    have hnot : (((q :: tl').map ppEval).prod).val ξ ∉ cyl (ppWord (p.1, !p.2)) :=
      Set.disjoint_left.mp (disjoint_ppWord_of_ne hqp_ne) hη
    simp only [List.map_cons, List.prod_cons, V_mul_apply]
    exact ppEval_maps_compl p hnot

/-- Every non-identity element of `F_2` maps `U₀` disjointly from `U₀`.
This is the upstream Lean free-group adaptation of Le's Proposition 4(1). -/
theorem pi_F2_disjoint {w : FreeGroup Bool} (hw : w ≠ 1) :
    Disjoint ((pingPongHom w).val '' U₀) U₀ := by
  have hne_nil : w.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hw
  rcases hword : w.toWord with _ | ⟨p, tl⟩
  · exact False.elim (hne_nil hword)
  · have hred : ∀ L₂ x b L₃, p :: tl ≠ L₂ ++ (x, b) :: (x, !b) :: L₃ := by
      intro L₂ x b L₃ h
      exact FreeGroup.reduce.not ((FreeGroup.reduce_toWord w).trans (hword.trans h))
    have hpi : pingPongHom w = ((p :: tl).map ppEval).prod := by
      conv_lhs => rw [← FreeGroup.mk_toWord (x := w), hword]
      rw [pingPongHom, FreeGroup.lift_mk]
      rfl
    rw [Set.disjoint_left]
    rintro _ ⟨ξ, hξ, rfl⟩ h_in
    rw [hpi] at h_in
    have hp := ppEval_word_mem p tl hred hξ
    exact Set.disjoint_left.mp (disjoint_U0_ppWord p) h_in hp

/-- Checks that a prefix substitution fixes the complement of the wandering cylinder. -/
def checkSuppU0 (T : List (List Bool × List Bool)) : Bool :=
  (wordsOfLen 5).all fun w =>
    match evalWord T w with
    | some out =>
        if w.take 3 == [false, false, false] then
          3 ≤ out.length && out.take 3 == [false, false, false]
        else
          out == w
    | none => false

lemma suppU0_of_check {T : List (List Bool × List Bool)} (hT : checkSuppU0 T = true) :
    (∀ ξ : Cantor, ξ ∉ U₀ → evalTable T ξ = ξ) ∧
    (∀ ξ : Cantor, ξ ∈ U₀ → evalTable T ξ ∈ U₀) := by
  constructor
  · intro ξ hξ
    let w := takePrefix 5 ξ
    let η := dropPrefixN 5 ξ
    have hw : w ∈ wordsOfLen 5 := mem_wordsOfLen_iff.mpr (length_takePrefix 5 ξ)
    have hall := List.all_eq_true.mp hT w hw
    have hnot : (w.take 3 == [false, false, false]) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      apply hξ
      rw [U₀, mem_cyl_iff_takePrefix]
      change takePrefix 3 ξ = [false, false, false]
      rw [← take_takePrefix 3 5 (by decide) ξ]
      exact heq
    rcases hm : evalWord T w with _ | out
    · rw [hm] at hall; simp at hall
    · rw [hm, hnot] at hall
      simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hall
      rw [← prepend_takePrefix_dropPrefixN 5 ξ, evalWord_sound T w out hm η, hall]
  · intro ξ hξ
    let w := takePrefix 5 ξ
    let η := dropPrefixN 5 ξ
    have hw : w ∈ wordsOfLen 5 := mem_wordsOfLen_iff.mpr (length_takePrefix 5 ξ)
    have hall := List.all_eq_true.mp hT w hw
    have hyes : (w.take 3 == [false, false, false]) = true := by
      rw [beq_iff_eq, take_takePrefix 3 5 (by decide) ξ]
      exact (mem_cyl_iff_takePrefix [false, false, false] ξ).mp hξ
    rcases hm : evalWord T w with _ | out
    · rw [hm] at hall; simp at hall
    · rw [hm, hyes] at hall
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
      rw [← prepend_takePrefix_dropPrefixN 5 ξ, evalWord_sound T w out hm η,
        U₀, mem_cyl_iff_takePrefix]
      change takePrefix 3 (prepend out η) = [false, false, false]
      rw [← take_takePrefix 3 out.length hall.1, takePrefix_prepend]
      exact hall.2

lemma v_imp_supp : (∀ ξ ∉ U₀, impulseLeft.val ξ = ξ) ∧ (∀ ξ ∈ U₀, impulseLeft.val ξ ∈ U₀) :=
  suppU0_of_check (by decide)

lemma v_imp_inv_supp : (∀ ξ ∉ U₀, impulseLeft⁻¹.val ξ = ξ) ∧ (∀ ξ ∈ U₀, impulseLeft⁻¹.val ξ ∈ U₀) :=
  suppU0_of_check (by decide)

lemma u_imp_supp : (∀ ξ ∉ U₀, impulseRight.val ξ = ξ) ∧ (∀ ξ ∈ U₀, impulseRight.val ξ ∈ U₀) :=
  suppU0_of_check (by decide)

lemma u_imp_inv_supp : (∀ ξ ∉ U₀, impulseRight⁻¹.val ξ = ξ) ∧
    (∀ ξ ∈ U₀, impulseRight⁻¹.val ξ ∈ U₀) :=
  suppU0_of_check (by decide)

/-- If `g(U₀)` is disjoint from `U₀`, then `[g impulseLeft g⁻¹, impulseRight] = 1`
(Le, proof of Proposition 4(3)). -/
theorem comm_eq_one_of_disjoint (g : ↥V) (hdisj : Disjoint (g.val '' U₀) U₀) :
    (g * impulseLeft * g⁻¹) * impulseRight * (g * impulseLeft * g⁻¹)⁻¹ * impulseRight⁻¹ = 1 := by
  let v' : ↥V := g * impulseLeft * g⁻¹
  have hv'_inv_eq : v'⁻¹ = g * impulseLeft⁻¹ * g⁻¹ := by
    simp only [v', mul_inv_rev, inv_inv, mul_assoc]
  have hv'_fix : ∀ η : Cantor, η ∉ g.val '' U₀ → v'.val η = η := by
    intro η hη
    have hginv : g⁻¹.val η ∉ U₀ := fun hin => hη (mem_image_V_iff.mpr hin)
    simp only [v', V_mul_apply]
    rw [v_imp_supp.1 _ hginv, V_apply_inv_self]
  have hv'_inv_fix : ∀ η : Cantor, η ∉ g.val '' U₀ → v'⁻¹.val η = η := by
    intro η hη
    have hginv : g⁻¹.val η ∉ U₀ := fun hin => hη (mem_image_V_iff.mpr hin)
    rw [hv'_inv_eq]
    simp only [V_mul_apply]
    rw [v_imp_inv_supp.1 _ hginv, V_apply_inv_self]
  have hv'_inv_mem : ∀ η : Cantor, η ∈ g.val '' U₀ → v'⁻¹.val η ∈ g.val '' U₀ := by
    intro η hη
    have hginv : g⁻¹.val η ∈ U₀ := mem_image_V_iff.mp hη
    rw [hv'_inv_eq]
    exact ⟨impulseLeft⁻¹.val (g⁻¹.val η), v_imp_inv_supp.2 _ hginv, rfl⟩
  apply Subtype.ext; apply Equiv.ext; intro ξ
  change (v' * impulseRight * v'⁻¹ * impulseRight⁻¹).val ξ = ξ
  simp only [V_mul_apply]
  by_cases hξU : ξ ∈ U₀
  · have hu_inv : impulseRight⁻¹.val ξ ∈ U₀ := u_imp_inv_supp.2 ξ hξU
    have hu_not_g : impulseRight⁻¹.val ξ ∉ g.val '' U₀ :=
      fun hin => Set.disjoint_left.mp hdisj hin hu_inv
    have hξ_not_g : ξ ∉ g.val '' U₀ :=
      fun hin => Set.disjoint_left.mp hdisj hin hξU
    rw [hv'_inv_fix _ hu_not_g, V_apply_inv_self, hv'_fix _ hξ_not_g]
  · by_cases hξg : ξ ∈ g.val '' U₀
    · rw [u_imp_inv_supp.1 ξ hξU]
      have hv_in : v'⁻¹.val ξ ∈ g.val '' U₀ := hv'_inv_mem ξ hξg
      have hv_not_U : v'⁻¹.val ξ ∉ U₀ := Set.disjoint_left.mp hdisj hv_in
      rw [u_imp_supp.1 _ hv_not_U, V_apply_inv_self]
    · rw [u_imp_inv_supp.1 ξ hξU, hv'_inv_fix ξ hξg, u_imp_supp.1 ξ hξU, hv'_fix ξ hξg]

/-! ### Part 2: Non-Finitely-Generated Subgroup `D ≤ F_2` (Adaptation of Le, Proposition 4(1)) -/

/-- The homomorphism to the infinite cyclic group counting one generator with sign. -/
def χ : FreeGroup Bool →* Multiplicative ℤ :=
  FreeGroup.lift (fun b : Bool => if b then Multiplicative.ofAdd (1 : ℤ) else 1)

/-- The kernel of the map counting one free generator with sign. -/
def D : Subgroup (FreeGroup Bool) := χ.ker

lemma countable_freeGroup {α : Type*} [Countable α] : Countable (FreeGroup α) := by
  have hsurj : Function.Surjective (FreeGroup.mk : List (α × Bool) → FreeGroup α) :=
    Quot.exists_rep
  exact hsurj.countable

instance countable_D : Countable ↥D :=
  haveI : Countable (FreeGroup Bool) := countable_freeGroup
  Subtype.countable

/-- The lattice permutation shifting the second coordinate on the column at zero. -/
def permX : Equiv.Perm (ℤ × ℤ) where
  toFun p := (p.1, if p.1 = 0 then p.2 + 1 else p.2)
  invFun p := (p.1, if p.1 = 0 then p.2 - 1 else p.2)
  left_inv p := by rcases p with ⟨k, m⟩; by_cases h : k = 0 <;> simp [h]
  right_inv p := by rcases p with ⟨k, m⟩; by_cases h : k = 0 <;> simp [h]

/-- The lattice permutation translating the first coordinate. -/
def permY : Equiv.Perm (ℤ × ℤ) where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv p := by rcases p with ⟨k, m⟩; simp
  right_inv p := by rcases p with ⟨k, m⟩; simp

/-- The action of the two-generator free group on the integer lattice. -/
def θ : FreeGroup Bool →* Equiv.Perm (ℤ × ℤ) :=
  FreeGroup.lift (fun b : Bool => if b then permY else permX)

lemma theta_fst (w : FreeGroup Bool) :
    ∀ k m : ℤ, (θ w (k, m)).1 = k + Multiplicative.toAdd (χ w) := by
  refine FreeGroup.induction_on
    (motive := fun u => ∀ k m : ℤ, (θ u (k, m)).1 = k + Multiplicative.toAdd (χ u))
    w ?_ ?_ ?_ ?_
  · intro k m; simp
  · intro b k m; cases b <;> simp [θ, χ, permX, permY]
  · intro b _ k m; cases b <;> simp [θ, χ, permX, permY]; omega
  · intro u v ihu ihv k m
    simp only [map_mul, Equiv.Perm.mul_apply, toAdd_mul]
    have hv_eq : θ v (k, m) = ((θ v (k, m)).1, (θ v (k, m)).2) := rfl
    rw [hv_eq, ihu, ihv]
    omega

lemma theta_snd_shift (w : FreeGroup Bool) :
    ∀ k m : ℤ, (θ w (k, m)).2 = m + (θ w (k, 0)).2 := by
  refine FreeGroup.induction_on
    (motive := fun u => ∀ k m : ℤ, (θ u (k, m)).2 = m + (θ u (k, 0)).2)
    w ?_ ?_ ?_ ?_
  · intro k m; simp
  · intro b k m
    cases b
    · simp only [θ, FreeGroup.lift_apply_of, Bool.false_eq_true, ↓reduceIte]
      change (if k = 0 then m + 1 else m) = m + (if k = 0 then 0 + 1 else 0)
      split_ifs <;> omega
    · simp [θ, permY]
  · intro b _ k m
    cases b
    · simp only [θ, map_inv, FreeGroup.lift_apply_of, Bool.false_eq_true, ↓reduceIte]
      change (if k = 0 then m - 1 else m) = m + (if k = 0 then 0 - 1 else 0)
      split_ifs <;> omega
    · simp [θ, permY]
  · intro u v ihu ihv k m
    simp only [map_mul, Equiv.Perm.mul_apply]
    have hfst : (θ v (k, m)).1 = (θ v (k, 0)).1 := by rw [theta_fst, theta_fst]
    have hv1 : θ v (k, m) = ((θ v (k, 0)).1, (θ v (k, m)).2) := Prod.ext hfst rfl
    have hv0 : θ v (k, 0) = ((θ v (k, 0)).1, (θ v (k, 0)).2) := rfl
    rw [hv1, ihu, ihv, hv0, ihu ((θ v (k, 0)).1) ((θ v (k, 0)).2)]
    simp only
    omega

lemma theta_snd_bound (w : FreeGroup Bool) :
    ∃ B : ℕ, ∀ k : ℤ, (B : ℤ) ≤ k → (θ w (k, 0)).2 = 0 := by
  refine FreeGroup.induction_on
    (motive := fun u => ∃ B : ℕ, ∀ k : ℤ, (B : ℤ) ≤ k → (θ u (k, 0)).2 = 0)
    w ?_ ?_ ?_ ?_
  · exact ⟨0, fun k _ => by simp⟩
  · intro b
    cases b
    · refine ⟨1, fun k hk => ?_⟩
      have hne : k ≠ 0 := by omega
      simp [θ, permX, hne]
    · exact ⟨0, fun k _ => by simp [θ, permY]⟩
  · intro b _
    cases b
    · refine ⟨1, fun k hk => ?_⟩
      have hne : k ≠ 0 := by omega
      simp [θ, permX, hne]
    · exact ⟨0, fun k _ => by simp [θ, permY]⟩
  · rintro u v ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩
    let z : ℤ := Multiplicative.toAdd (χ v)
    refine ⟨max B₂ (B₁ + z.natAbs), fun k hk => ?_⟩
    have hk2 : (B₂ : ℤ) ≤ k := le_trans (by exact_mod_cast le_max_left _ _) hk
    have hk1_raw : ((B₁ + z.natAbs : ℕ) : ℤ) ≤ k :=
      le_trans (by exact_mod_cast le_max_right _ _) hk
    have hk1 : (B₁ : ℤ) ≤ k + z := by omega
    simp only [map_mul, Equiv.Perm.mul_apply]
    have hv_eq : θ v (k, 0) = (k + z, 0) := Prod.ext (theta_fst v k 0) (hB₂ k hk2)
    rw [hv_eq]
    exact hB₁ (k + z) hk1

/-- The homomorphism measuring the vertical displacement on one column. -/
def coordD (n : ℕ) : ↥D →* Multiplicative ℤ where
  toFun d := Multiplicative.ofAdd ((θ d.val (n, 0)).2)
  map_one' := rfl
  map_mul' d₁ d₂ := by
    have hd₂ : Multiplicative.toAdd (χ d₂.val) = 0 := by
      have hker : χ d₂.val = 1 := d₂.property
      rw [hker, toAdd_one]
    have hfst : (θ d₂.val (n, 0)).1 = (n : ℤ) := by
      rw [theta_fst, hd₂, add_zero]
    have hd2_eq : θ d₂.val (n, 0) = ((n : ℤ), (θ d₂.val (n, 0)).2) := Prod.ext hfst rfl
    rw [Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply, hd2_eq, theta_snd_shift,
      add_comm, ofAdd_add]

lemma permY_pow_apply (n : ℕ) (k m : ℤ) : (permY ^ n) (k, m) = (k + n, m) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, permY]
    ext
    · simp; omega
    · rfl

lemma permY_inv_pow_apply (n : ℕ) (k m : ℤ) : ((permY⁻¹) ^ n) (k, m) = (k - n, m) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change (k - ↑n - 1, m) = (k - ↑(n + 1), m)
    ext
    · simp; omega
    · rfl

/-- `D` is not finitely generated in the upstream Lean adaptation of Le's Proposition 4(1). -/
theorem not_fg_D : ¬ Group.FG ↥D := by
  intro hfg
  rw [Group.fg_iff] at hfg
  obtain ⟨S, hcl, hfin⟩ := hfg
  classical
  let F : Finset ↥D := hfin.toFinset
  choose b hb using fun d : ↥D => theta_snd_bound d.val
  let N : ℕ := F.sup b
  have hS_ker : S ⊆ (coordD N).ker := by
    intro d hd
    have hdF : d ∈ F := hfin.mem_toFinset.mpr hd
    have hle : (b d : ℤ) ≤ (N : ℤ) := by exact_mod_cast Finset.le_sup hdF
    change Multiplicative.ofAdd ((θ d.val (N, 0)).2) = 1
    rw [hb d N hle]
    rfl
  have htop_le : (⊤ : Subgroup ↥D) ≤ (coordD N).ker := by
    rw [← hcl, Subgroup.closure_le]
    exact hS_ker
  let wN : FreeGroup Bool :=
    (FreeGroup.of true) ^ N * FreeGroup.of false * ((FreeGroup.of true) ^ N)⁻¹
  have hwN_mem : wN ∈ D := by
    change χ wN = 1
    simp [wN, χ]
  have hmem : (⟨wN, hwN_mem⟩ : ↥D) ∈ (coordD N).ker := htop_le trivial
  change Multiplicative.ofAdd ((θ wN (N, 0)).2) = 1 at hmem
  have heval : θ wN (N, 0) = ((N : ℤ), 1) := by
    simp only [wN, map_mul, map_pow, map_inv, θ, FreeGroup.lift_apply_of,
      ↓reduceIte, Bool.false_eq_true]
    rw [← inv_pow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      permY_inv_pow_apply N (N : ℤ) 0, sub_self]
    have hx : permX (0, 0) = (0, 1) := by simp [permX]
    rw [hx, permY_pow_apply N 0 1, zero_add]
  rw [heval] at hmem
  have hzero : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd hmem
  omega

/-! ### Part 3: Finitely Generated Group `K ≤ V^D`, `N₁`, and `G = K ⋊ D`

The group `K` and the evaluation kernel follow Le's Proposition 4(2)–(4). The semidirect
product is used in the proof of Theorem 1 in §4.
-/

/-- The diagonal embedding twisted by conjugation in each coordinate. -/
def diagConj : ↥V →* (↥D → ↥V) where
  toFun g d := pingPongHom d.val * g * (pingPongHom d.val)⁻¹
  map_one' := by funext d; simp
  map_mul' a b := by funext d; simp [Pi.mul_apply, mul_assoc]

/-- The constant diagonal embedding of Thompson's group. -/
def constV : ↥V →* (↥D → ↥V) where
  toFun g _ := g
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The finite list of generators of the subgroup of the power of `V`. -/
def productGenerators : List (↥D → ↥V) :=
  thompsonGenerators.map diagConj ++
    [constV pingPongAlpha, constV pingPongBeta, constV impulseRight]

/-- The subgroup generated by the diagonal and impulse permutations. -/
def K : Subgroup (↥D → ↥V) :=
  Subgroup.closure {x | x ∈ productGenerators}

theorem fg_K : Group.FG ↥K := by
  rw [Group.fg_iff]
  let S_sub : Set ↥K := {k | k.val ∈ productGenerators}
  have hfin : S_sub.Finite := by
    have hmap : S_sub = {k : ↥K | k ∈ (productGenerators.attach.map fun x =>
        (⟨x.val, Subgroup.subset_closure x.property⟩ : ↥K))} := by
      ext k
      simp only [S_sub, Set.mem_ofPred_eq, List.mem_map, List.mem_attach, true_and, Subtype.ext_iff]
      constructor
      · intro hk; exact ⟨⟨k.val, hk⟩, rfl⟩
      · rintro ⟨x, hx⟩; rw [← hx]; exact x.property
    rw [hmap]
    exact List.finite_toSet _
  refine ⟨S_sub, ?_, hfin⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  have himg : Subgroup.map K.subtype (Subgroup.closure S_sub) = K := by
    rw [MonoidHom.map_closure]
    congr 1
    ext y
    constructor
    · rintro ⟨⟨z, _⟩, hz, rfl⟩; exact hz
    · intro hy; exact ⟨⟨y, Subgroup.subset_closure hy⟩, hy, rfl⟩
  have hx_map : x ∈ Subgroup.map K.subtype (Subgroup.closure S_sub) := himg.symm ▸ hx
  obtain ⟨k', hk', heq⟩ := hx_map
  have hk_eq : k' = ⟨x, hx⟩ := Subtype.ext heq
  exact hk_eq ▸ hk'

instance countable_K : Countable ↥K := by
  obtain ⟨S, hcl, hfin⟩ := Group.fg_iff.mp fg_K
  classical
  let F : Finset ↥K := hfin.toFinset
  have : Countable F := Finset.countable_toSet F
  have : Countable (FreeGroup F) := countable_freeGroup
  let liftF : FreeGroup F →* ↥K := FreeGroup.lift Subtype.val
  have hsurj : Function.Surjective liftF := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hcl, Subgroup.closure_le]
    intro k hk
    exact ⟨FreeGroup.of ⟨k, hfin.mem_toFinset.mpr hk⟩, by simp [liftF]⟩
  exact hsurj.countable

lemma diagConj_mem_K (g : ↥V) : diagConj g ∈ K := by
  have hg : g ∈ Subgroup.closure thompsonGeneratorSet := by rw [closure_SV_eq_top]; trivial
  have hle : Subgroup.closure thompsonGeneratorSet ≤ K.comap diagConj := by
    rw [Subgroup.closure_le]
    intro s hs
    apply Subgroup.subset_closure
    exact List.mem_append_left _ (List.mem_map_of_mem hs)
  exact hle hg

lemma constV_pi_mem_K (w : FreeGroup Bool) : constV (pingPongHom w) ∈ K := by
  refine FreeGroup.induction_on (motive := fun u => constV (pingPongHom u) ∈ K) w ?_ ?_ ?_ ?_
  · simp [K.one_mem]
  · intro b
    cases b
    · apply Subgroup.subset_closure
      simp [productGenerators, pingPongHom]
    · apply Subgroup.subset_closure
      simp [productGenerators, pingPongHom]
  · intro _ ih
    simpa using K.inv_mem ih
  · intro _ _ ihu ihv
    simpa using K.mul_mem ihu ihv

/-- Left translation of the index in the group of functions from `D` to `V`. -/
def shiftDV (e : ↥D) (γ : ↥D → ↥V) : ↥D → ↥V :=
  fun d => γ (e⁻¹ * d)

lemma shiftDV_one (γ : ↥D → ↥V) : shiftDV 1 γ = γ := by
  funext d; simp [shiftDV]

lemma shiftDV_mul (e₁ e₂ : ↥D) (γ : ↥D → ↥V) :
    shiftDV (e₁ * e₂) γ = shiftDV e₁ (shiftDV e₂ γ) := by
  funext d; simp [shiftDV, mul_assoc]

lemma shiftDV_mem_K (e : ↥D) {γ : ↥D → ↥V} (hγ : γ ∈ K) : shiftDV e γ ∈ K := by
  refine Subgroup.closure_induction
    (fun x hx => ?_)
    K.one_mem
    (fun a b _ _ iha ihb => K.mul_mem iha ihb)
    (fun a _ iha => K.inv_mem iha)
    hγ
  simp only [productGenerators, Set.mem_ofPred_eq, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with ⟨s, _, rfl⟩ | rfl | rfl | rfl
  · have heq : shiftDV e (diagConj s) =
        (constV (pingPongHom e.val))⁻¹ * diagConj s * constV (pingPongHom e.val) := by
      funext d
      simp only [shiftDV, diagConj, constV, MonoidHom.coe_mk, OneHom.coe_mk,
        Pi.mul_apply, Pi.inv_apply, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv,
        mul_inv_rev, inv_inv, mul_assoc]
    rw [heq]
    exact K.mul_mem (K.mul_mem (K.inv_mem (constV_pi_mem_K e.val)) (diagConj_mem_K s))
      (constV_pi_mem_K e.val)
  · change constV pingPongAlpha ∈ K; exact Subgroup.subset_closure (by simp [productGenerators])
  · change constV pingPongBeta ∈ K; exact Subgroup.subset_closure (by simp [productGenerators])
  · change constV impulseRight ∈ K; exact Subgroup.subset_closure (by simp [productGenerators])

/-- The permutation of `K` induced by shifting indices by an element of `D`. -/
def shiftProductAut (e : ↥D) : MulAut ↥K where
  toFun k := ⟨shiftDV e k.val, shiftDV_mem_K e k.property⟩
  invFun k := ⟨shiftDV e⁻¹ k.val, shiftDV_mem_K e⁻¹ k.property⟩
  left_inv k := Subtype.ext (by dsimp only; rw [← shiftDV_mul, inv_mul_cancel, shiftDV_one])
  right_inv k := Subtype.ext (by dsimp only; rw [← shiftDV_mul, mul_inv_cancel, shiftDV_one])
  map_mul' _ _ := rfl

/-- The action by automorphisms used in the semidirect product. -/
def shiftProduct : ↥D →* MulAut ↥K where
  toFun := shiftProductAut
  map_one' := MulEquiv.ext fun k => Subtype.ext (shiftDV_one k.val)
  map_mul' e₁ e₂ := MulEquiv.ext fun k => Subtype.ext (shiftDV_mul e₁ e₂ k.val)

@[simp] lemma sigma_K_apply (e : ↥D) (k : ↥K) (d : ↥D) :
    (shiftProduct e k).val d = k.val (e⁻¹ * d) := rfl

/-- The function with the given value at one coordinate and identity elsewhere. -/
noncomputable def singleDV (e : ↥D) (a : ↥V) (d : ↥D) : ↥V :=
  open Classical in if d = e then a else 1

@[simp] lemma singleDV_same (e : ↥D) (a : ↥V) : singleDV e a e = a := by
  classical simp [singleDV]

lemma singleDV_of_ne {e d : ↥D} (a : ↥V) (h : d ≠ e) : singleDV e a d = 1 := by
  classical simp [singleDV, h]

/-- The homomorphism inserting a Thompson element at one coordinate. -/
noncomputable def singleDVHom (e : ↥D) : ↥V →* (↥D → ↥V) where
  toFun a := singleDV e a
  map_one' := by funext d; classical simp [singleDV]
  map_mul' a b := by
    funext d
    classical
    by_cases h : d = e <;> simp [singleDV, h]

/-- `K` contains each single-coordinate subgroup, hence the full direct sum `⨁_{d ∈ D} V`
(Le, Proposition 4(3)). -/
theorem singleDV_mem_K (e : ↥D) (a : ↥V) : singleDV e a ∈ K := by
  have hw₀_mem :
      diagConj impulseLeft * constV impulseRight *
        (diagConj impulseLeft)⁻¹ * (constV impulseRight)⁻¹ ∈ K := by
    have hu : constV impulseRight ∈ K := Subgroup.subset_closure (by simp [productGenerators])
    exact K.mul_mem (K.mul_mem (K.mul_mem (diagConj_mem_K impulseLeft) hu)
      (K.inv_mem (diagConj_mem_K impulseLeft))) (K.inv_mem hu)
  have hw₀_eq :
      diagConj impulseLeft * constV impulseRight *
        (diagConj impulseLeft)⁻¹ * (constV impulseRight)⁻¹ =
      singleDV 1 c₃ := by
    funext d
    classical
    by_cases hd : d = 1
    · subst hd
      simp [diagConj, constV, c₃]
    · have hd_val : d.val ≠ 1 := fun h => hd (Subtype.ext h)
      rw [singleDV_of_ne c₃ hd]
      exact comm_eq_one_of_disjoint (pingPongHom d.val) (pi_F2_disjoint hd_val)
  have hc3_one : singleDV 1 c₃ ∈ K := hw₀_eq ▸ hw₀_mem
  have hc3_e : singleDV e c₃ ∈ K := by
    have hsh : shiftDV e (singleDV 1 c₃) = singleDV e c₃ := by
      funext d
      classical
      simp only [shiftDV, singleDV, inv_mul_eq_one, eq_comm]
    exact hsh ▸ shiftDV_mem_K e hc3_one
  let M : Subgroup ↥V := K.comap (singleDVHom e)
  have hM_norm : M.Normal := by
    refine ⟨fun x hx g => ?_⟩
    change singleDV e (g * x * g⁻¹) ∈ K
    let γ := shiftDV e (diagConj g)
    have hγ : γ ∈ K := shiftDV_mem_K e (diagConj_mem_K g)
    have hconj : γ * singleDV e x * γ⁻¹ = singleDV e (g * x * g⁻¹) := by
      funext d
      classical
      by_cases hd : d = e
      · subst hd
        simp [γ, shiftDV, diagConj]
      · simp [singleDV, hd]
    rw [← hconj]
    exact K.mul_mem (K.mul_mem hγ hx) (K.inv_mem hγ)
  have hsub : ({c₃} : Set ↥V) ⊆ (M : Set ↥V) := by
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact hc3_e
  have htop : (⊤ : Subgroup ↥V) ≤ M := by
    rw [← normalClosure_c3_eq_top]
    exact @Subgroup.normalClosure_le_normal _ _ _ M hM_norm hsub
  exact htop trivial

/-- The section of evaluation at the identity coordinate. -/
noncomputable def secK : ↥V →* ↥K where
  toFun v := ⟨singleDV 1 v, singleDV_mem_K 1 v⟩
  map_one' := Subtype.ext (singleDVHom 1).map_one
  map_mul' a b := Subtype.ext ((singleDVHom 1).map_mul a b)

/-- Evaluation at the identity coordinate of the power of `V`. -/
def evalOne : ↥K →* ↥V where
  toFun k := k.val 1
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma evalOne_secK (v : ↥V) : evalOne (secK v) = v := by
  change singleDV 1 v 1 = v
  exact singleDV_same 1 v

lemma secK_injective : Function.Injective secK :=
  Function.LeftInverse.injective evalOne_secK

/-- The homomorphism projecting to the kernel of identity-coordinate evaluation. -/
noncomputable def projN1 : ↥K →* ↥K where
  toFun k := (secK (evalOne k))⁻¹ * k
  map_one' := by simp
  map_mul' k₁ k₂ := by
    apply Subtype.ext; funext d
    classical
    by_cases hd : d = 1
    · subst hd
      change (singleDV 1 (k₁.val 1 * k₂.val 1) 1)⁻¹ * (k₁.val 1 * k₂.val 1) =
        ((singleDV 1 (k₁.val 1) 1)⁻¹ * k₁.val 1) * ((singleDV 1 (k₂.val 1) 1)⁻¹ * k₂.val 1)
      simp
    · change (singleDV 1 (k₁.val 1 * k₂.val 1) d)⁻¹ * (k₁.val d * k₂.val d) =
        ((singleDV 1 (k₁.val 1) d)⁻¹ * k₁.val d) * ((singleDV 1 (k₂.val 1) d)⁻¹ * k₂.val d)
      simp [singleDV_of_ne _ hd]

/-- The generators of `K` as elements of the subgroup. -/
def productGeneratorsInK : List ↥K :=
  productGenerators.attach.map fun x => ⟨x.val, Subgroup.subset_closure x.property⟩

/-- The projected list of generators for the kernel of evaluation. -/
noncomputable def kernelGenerators : List ↥K :=
  productGeneratorsInK.map projN1

lemma evalOne_mem_S_N1List {n : ↥K} (hn : n ∈ kernelGenerators) : evalOne n = 1 := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hn
  simp [projN1]

/-- Every `k ∈ K` with `k(1) = 1` lies in the subgroup generated by `kernelGenerators`,
the projected generators of `K` from the proof of Le's Proposition 4(4). -/
theorem mem_closure_S_N1List_of_evalOne_eq_one {k : ↥K} (hk : evalOne k = 1) :
    k ∈ Subgroup.closure {n | n ∈ kernelGenerators} := by
  have hk_cl : k ∈ Subgroup.closure {g | g ∈ productGeneratorsInK} := by
    have himg : Subgroup.map K.subtype (Subgroup.closure {g | g ∈ productGeneratorsInK}) = K := by
      rw [MonoidHom.map_closure]
      congr 1
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
        exact x.property
      · intro hy
        exact ⟨⟨y, Subgroup.subset_closure hy⟩,
          List.mem_map.mpr ⟨⟨y, hy⟩, List.mem_attach _ _, rfl⟩, rfl⟩
    have hx_map : k.val ∈ Subgroup.map K.subtype
        (Subgroup.closure {g | g ∈ productGeneratorsInK}) :=
      himg.symm ▸ k.property
    obtain ⟨k', hk', heq⟩ := hx_map
    have hk_eq : k' = k := Subtype.ext heq
    exact hk_eq ▸ hk'
  have hproj_mem : projN1 k ∈ Subgroup.closure {n | n ∈ kernelGenerators} := by
    have hle : Subgroup.closure {g | g ∈ productGeneratorsInK} ≤
        (Subgroup.closure {n | n ∈ kernelGenerators}).comap projN1 := by
      rw [Subgroup.closure_le]
      intro g hg
      apply Subgroup.subset_closure
      exact List.mem_map_of_mem hg
    exact hle hk_cl
  have hproj_eq : projN1 k = k := by
    simp [projN1, hk]
  rwa [hproj_eq] at hproj_mem

/-- The semidirect product carrying the minimal subshift. -/
abbrev G : Type := ↥K ⋊[shiftProduct] ↥D

instance countable_G : Countable G :=
  Function.Injective.countable SemidirectProduct.equivProd.injective

theorem not_fg_G : ¬ Group.FG G := by
  intro hG
  have projection : Function.Surjective (SemidirectProduct.rightHom : G →* ↥D) := by
    intro d
    exact ⟨(SemidirectProduct.inr d : G), rfl⟩
  exact not_fg_D (Group.fg_of_surjective projection)

end MinimalSubshift
