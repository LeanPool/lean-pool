/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Janson.Poisson

/-!
# Janson's formula for the `d`-regular configuration model

We specialise the Poisson limit to the configuration model on the stubs `Fin n × Fin d`
(ordered lexicographically, with vertex map `Prod.fst`). Here `L = n · C(d, 2)`, so
`λ = L / (nd) = (d - 1)/2` and `λ + λ² = (d² - 1)/4`. A pairing has no bad structures iff it
is simple, hence

  `P(a uniform pairing is simple) → exp (-(d² - 1)/4)`  as `n → ∞` with `nd` even.
-/

@[expose] public section


namespace SharpSingularity

open Finset Filter Topology

/-! ### The number of loop labels -/

section General

variable {α V : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
  [Fintype V] [DecidableEq V] [LinearOrder V] (f : α → V)

omit [DecidableEq α] [LinearOrder V] in
/-- `2 L + N = ∑_v deg(v)²`. -/
theorem two_mul_numLoops_add :
    2 * numLoops f + Fintype.card α = ∑ v, (univ.filter fun x => f x = v).card ^ 2 := by
  classical
  set E : Finset (α × α) := univ.filter fun p => f p.1 = f p.2 with hEdef
  have hE : E.card = ∑ v, (univ.filter fun x => f x = v).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1) (t := univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun v _ => ?_
    rw [sq, ← card_product]
    congr 1
    ext ⟨x, y⟩
    simp only [E, mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm.trans h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
  have h1 := card_filter_add_card_filter_not (s := E) (fun p : α × α => p.1 < p.2)
  have h2 := card_filter_add_card_filter_not (s := E.filter fun p => ¬ p.1 < p.2)
    (fun p : α × α => p.2 < p.1)
  have hA : (E.filter fun p => p.1 < p.2).card = numLoops f := by
    rw [numLoops, loopLabels, filter_filter]
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and]
    exact and_comm
  have hB : ((E.filter fun p => ¬ p.1 < p.2).filter fun p => p.2 < p.1).card = numLoops f := by
    rw [← hA]
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [E, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨hp.1.1.symm, hp.2⟩
    · rintro ⟨x, y⟩ hp
      simp only [E, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.symm, not_lt.mpr hp.2.le⟩, hp.2⟩
    · intro p _; exact Prod.swap_swap p
    · intro p _; exact Prod.swap_swap p
  have hC : ((E.filter fun p => ¬ p.1 < p.2).filter fun p => ¬ p.2 < p.1).card =
      Fintype.card α := by
    rw [← card_univ]
    refine card_nbij' Prod.fst (fun x => (x, x)) ?_ ?_ ?_ ?_
    · intro p _; exact mem_coe.mpr (mem_univ _)
    · intro x _
      simp only [E, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, lt_irrefl,
        not_false_eq_true, and_self]
    · rintro ⟨x, y⟩ hp
      simp only [E, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      have : x = y := le_antisymm (not_lt.mp hp.2) (not_lt.mp hp.1.2)
      subst this
      rfl
    · intro x _; rfl
  omega

end General

/-! ### The configuration model with lexicographically ordered stubs -/

/-- Stubs of the configuration model, ordered lexicographically. -/
abbrev Stub (n d : ℕ) := Lex (Fin n × Fin d)

/-- The vertex of a stub. -/
def stubVertex {n d : ℕ} (x : Stub n d) : Fin n := (ofLex x).1

variable {n d : ℕ}

theorem card_stub : Fintype.card (Stub n d) = n * d := by
  rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem card_fiber_stubVertex (v : Fin n) :
    (univ.filter fun x : Stub n d => stubVertex x = v).card = d := by
  refine Eq.trans ?_ (Finset.card_fin d)
  refine card_nbij' (fun x => (ofLex x).2) (fun j => toLex (v, j)) ?_ ?_ ?_ ?_
  · intro x _; exact mem_coe.mpr (mem_univ _)
  · intro j _
    rw [mem_coe, mem_filter]
    exact ⟨mem_univ _, rfl⟩
  · intro x hx
    rw [mem_coe, mem_filter] at hx
    rw [← hx.2]
    rfl
  · intro j _; rfl

theorem numLoops_stubVertex :
    2 * numLoops (stubVertex (n := n) (d := d)) + n * d = n * d ^ 2 := by
  have h := two_mul_numLoops_add (stubVertex (n := n) (d := d))
  simp only [card_fiber_stubVertex, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    card_stub] at h
  rw [h]

/-- A pairing of `Fin n × Fin d` viewed on the lexicographically ordered stubs. -/
def lexPerm (σ : Equiv.Perm (Fin n × Fin d)) : Equiv.Perm (Stub n d) :=
  (toLex : Fin n × Fin d ≃ Stub n d).permCongr σ

theorem lexPerm_apply (σ : Equiv.Perm (Fin n × Fin d)) (x : Stub n d) :
    lexPerm σ x = toLex (σ (ofLex x)) := rfl

theorem isFPFInv_lexPerm_iff {σ : Equiv.Perm (Fin n × Fin d)} :
    IsFPFInv (lexPerm σ) ↔ IsPairing σ := by
  constructor
  · intro h x
    have := h (toLex x)
    simp only [lexPerm_apply, ofLex_toLex] at this
    refine ⟨toLex.injective this.1, fun e => this.2 (by rw [e])⟩
  · intro h x
    simp only [lexPerm_apply, ofLex_toLex]
    refine ⟨by rw [(h _).1, toLex_ofLex], fun e => (h (ofLex x)).2 ?_⟩
    have := congrArg ofLex e
    simpa using this

theorem isPairOf_mk_iff {β : Type*} {τ : Equiv.Perm β} (hτ : IsFPFInv τ) {a b : β} :
    IsPairOf τ s(a, b) ↔ τ a = b := by
  constructor
  · intro h
    rw [h a (Sym2.mem_mk_left a b)]
    exact Sym2.congr_right.mp (Sym2.other_spec _)
  · intro h x hx
    rcases Sym2.mem_iff.mp hx with hxa | hxb
    · subst hxa
      rw [h]
      exact (Sym2.congr_right.mp (Sym2.other_spec hx)).symm
    · subst hxb
      have := (Sym2.other_spec hx).trans Sym2.eq_swap
      rw [Sym2.congr_right.mp this, ← h, (hτ a).1]

theorem containsPairs_singleton {β : Type*} {τ : Equiv.Perm β} {e : Sym2 β} :
    ContainsPairs τ {e} ↔ IsPairOf τ e := by
  simp [ContainsPairs]

theorem containsPairs_pair {β : Type*} [DecidableEq β] {τ : Equiv.Perm β} {e e' : Sym2 β} :
    ContainsPairs τ {e, e'} ↔ IsPairOf τ e ∧ IsPairOf τ e' := by
  simp [ContainsPairs]

theorem toLex_lt_toLex_iff {u : Fin n} {i j : Fin d} :
    (toLex (u, i) : Stub n d) < toLex (u, j) ↔ i < j := by
  rw [Prod.Lex.toLex_lt_toLex]
  simp

section Bridge

variable {σ : Equiv.Perm (Fin n × Fin d)}

theorem badCount_eq_zero_iff_forall (τ : Equiv.Perm (Stub n d)) :
    badCount stubVertex τ = 0 ↔ ∀ b ∈ badLabels (stubVertex (n := n) (d := d)),
      ¬ ContainsPairs τ (req b) := by
  classical
  unfold badCount
  rw [card_eq_zero, filter_eq_empty_iff]

theorem pairAdj_gt_one {u v : Fin n} {x x' y y' : Stub n d} (hx : stubVertex x = u)
    (hx' : stubVertex x' = u) (hy : stubVertex y = v) (hy' : stubVertex y' = v) (hne : x ≠ x')
    (h1 : lexPerm σ x = y) (h2 : lexPerm σ x' = y') : 1 < pairAdj σ u v := by
  classical
  unfold pairAdj
  rw [one_lt_card]
  have e1 : σ (ofLex x) = ofLex y := by rw [← h1, lexPerm_apply, ofLex_toLex]
  have e2 : σ (ofLex x') = ofLex y' := by rw [← h2, lexPerm_apply, ofLex_toLex]
  refine ⟨((ofLex x).2, (ofLex y).2), ?_, ((ofLex x').2, (ofLex y').2), ?_, ?_⟩
  · simp only [mem_filter, mem_univ, true_and]
    rw [← hx, ← hy]
    exact e1
  · simp only [mem_filter, mem_univ, true_and]
    rw [← hx', ← hy']
    exact e2
  · intro he
    apply hne
    have h2' := congrArg Prod.fst he
    simp only at h2'
    apply ofLex.injective
    exact Prod.ext (hx.trans hx'.symm) h2'

theorem loop_label_of (hσ : IsPairing σ) {u : Fin n} {i j : Fin d} (h : σ (u, i) = (u, j)) :
    ∃ b ∈ badLabels (stubVertex (n := n) (d := d)), ContainsPairs (lexPerm σ) (req b) := by
  have hτ := isFPFInv_lexPerm_iff.mpr hσ
  have hij : i ≠ j := by
    rintro rfl
    exact (hσ _).2 h
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨Sum.inl (toLex (u, i), toLex (u, j)),
      mem_badLabels.mpr (Or.inl ⟨_, mem_loopLabels.mpr ⟨toLex_lt_toLex_iff.mpr hlt, rfl⟩, rfl⟩),
      ?_⟩
    rw [req_inl, containsPairs_singleton, isPairOf_mk_iff hτ, lexPerm_apply, ofLex_toLex, h]
  · refine ⟨Sum.inl (toLex (u, j), toLex (u, i)),
      mem_badLabels.mpr (Or.inl ⟨_, mem_loopLabels.mpr ⟨toLex_lt_toLex_iff.mpr hlt, rfl⟩, rfl⟩),
      ?_⟩
    rw [req_inl, containsPairs_singleton, isPairOf_mk_iff hτ, lexPerm_apply, ofLex_toLex, ← h,
      (hσ _).1]

theorem double_label_of (hσ : IsPairing σ) {u v : Fin n} (huv : u < v) {i i' j j' : Fin d}
    (hi : i < i') (hj : j ≠ j') (h1 : σ (u, i) = (v, j)) (h2 : σ (u, i') = (v, j')) :
    ∃ b ∈ badLabels (stubVertex (n := n) (d := d)), ContainsPairs (lexPerm σ) (req b) := by
  have hτ := isFPFInv_lexPerm_iff.mpr hσ
  rcases lt_or_gt_of_ne hj with hlt | hlt
  · refine ⟨Sum.inr ((toLex (u, i), toLex (u, i')), (toLex (v, j), toLex (v, j')), false),
      mem_badLabels.mpr (Or.inr ⟨_, mem_doubleLabels.mpr
        ⟨mem_loopLabels.mpr ⟨toLex_lt_toLex_iff.mpr hi, rfl⟩,
          mem_loopLabels.mpr ⟨toLex_lt_toLex_iff.mpr hlt, rfl⟩,
          (show stubVertex (toLex (u, i) : Stub n d) < stubVertex (toLex (v, _) : Stub n d)
            from huv)⟩, rfl⟩), ?_⟩
    change ContainsPairs _ {s(_, _), s(_, _)}
    rw [containsPairs_pair, isPairOf_mk_iff hτ, isPairOf_mk_iff hτ, lexPerm_apply,
      lexPerm_apply, ofLex_toLex, ofLex_toLex, h1, h2]
    exact ⟨rfl, rfl⟩
  · refine ⟨Sum.inr ((toLex (u, i), toLex (u, i')), (toLex (v, j'), toLex (v, j)), true),
      mem_badLabels.mpr (Or.inr ⟨_, mem_doubleLabels.mpr
        ⟨mem_loopLabels.mpr ⟨toLex_lt_toLex_iff.mpr hi, rfl⟩,
          mem_loopLabels.mpr ⟨toLex_lt_toLex_iff.mpr hlt, rfl⟩,
          (show stubVertex (toLex (u, i) : Stub n d) < stubVertex (toLex (v, _) : Stub n d)
            from huv)⟩, rfl⟩), ?_⟩
    change ContainsPairs _ {s(_, _), s(_, _)}
    rw [containsPairs_pair, isPairOf_mk_iff hτ, isPairOf_mk_iff hτ, lexPerm_apply,
      lexPerm_apply, ofLex_toLex, ofLex_toLex, h1, h2]
    exact ⟨rfl, rfl⟩

/-- **No bad structures iff simple.** -/
theorem badCount_lexPerm_eq_zero_iff (hσ : IsPairing σ) :
    badCount stubVertex (lexPerm σ) = 0 ↔ IsSimplePairing σ := by
  classical
  have hτ := isFPFInv_lexPerm_iff.mpr hσ
  rw [badCount_eq_zero_iff_forall]
  constructor
  · intro hB
    have hloop : ∀ u i j, σ (u, i) ≠ (u, j) := by
      intro u i j h
      obtain ⟨b, hb, hc⟩ := loop_label_of hσ h
      exact hB b hb hc
    refine ⟨fun u => ?_, fun u v => ?_⟩
    · by_contra hne
      have hpos := Nat.pos_of_ne_zero hne
      unfold pairAdj at hpos
      obtain ⟨⟨i, j⟩, hij⟩ := card_pos.mp hpos
      simp only [mem_filter, mem_univ, true_and] at hij
      exact hloop u i j hij
    · by_contra hgt
      rw [not_le] at hgt
      unfold pairAdj at hgt
      rw [one_lt_card] at hgt
      obtain ⟨⟨i, j⟩, h1, ⟨i', j'⟩, h2, hne⟩ := hgt
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      have hii : i ≠ i' := by
        rintro rfl
        rw [h1] at h2
        simp only [Prod.mk.injEq, true_and] at h2
        exact hne (by rw [h2])
      have hjj : j ≠ j' := by
        rintro rfl
        rw [← h2] at h1
        have := σ.injective h1
        simp only [Prod.mk.injEq, true_and] at this
        exact hii this
      rcases lt_trichotomy u v with huv | rfl | huv
      · rcases lt_or_gt_of_ne hii with hlt | hlt
        · obtain ⟨b, hb, hc⟩ := double_label_of hσ huv hlt hjj h1 h2
          exact hB b hb hc
        · obtain ⟨b, hb, hc⟩ := double_label_of hσ huv hlt hjj.symm h2 h1
          exact hB b hb hc
      · exact hloop u i j h1
      · have h1' : σ (v, j) = (u, i) := by rw [← h1, (hσ _).1]
        have h2' : σ (v, j') = (u, i') := by rw [← h2, (hσ _).1]
        rcases lt_or_gt_of_ne hjj with hlt | hlt
        · obtain ⟨b, hb, hc⟩ := double_label_of hσ huv hlt hii h1' h2'
          exact hB b hb hc
        · obtain ⟨b, hb, hc⟩ := double_label_of hσ huv hlt hii.symm h2' h1'
          exact hB b hb hc
  · rintro hS b hb hc
    rcases mem_badLabels.mp hb with ⟨p, hp, rfl⟩ | ⟨⟨p, q, c⟩, ht, rfl⟩
    · rw [mem_loopLabels] at hp
      rw [req_inl, containsPairs_singleton, isPairOf_mk_iff hτ] at hc
      have e : σ (ofLex p.1) = ofLex p.2 := by rw [← hc, lexPerm_apply, ofLex_toLex]
      have e' : σ ((ofLex p.1).1, (ofLex p.1).2) = ((ofLex p.1).1, (ofLex p.2).2) := by
        rw [show ((ofLex p.1).1, (ofLex p.2).2) = ofLex p.2 from Prod.ext hp.2 rfl]
        exact e
      exact absurd (hS.1 _) (pairAdj_pos_of_eq e').ne'
    · have h := doubleData_of_mem ht
      cases c
      · change ContainsPairs _ {s(_, _), s(_, _)} at hc
        rw [containsPairs_pair, isPairOf_mk_iff hτ, isPairOf_mk_iff hτ] at hc
        exact absurd (hS.2 _ _) (not_le.mpr (pairAdj_gt_one rfl h.fp.symm rfl h.fq.symm
          (ne_of_lt h.hp) hc.1 hc.2))
      · change ContainsPairs _ {s(_, _), s(_, _)} at hc
        rw [containsPairs_pair, isPairOf_mk_iff hτ, isPairOf_mk_iff hτ] at hc
        exact absurd (hS.2 _ _) (not_le.mpr (pairAdj_gt_one rfl h.fp.symm h.fq.symm rfl
          (ne_of_lt h.hp) hc.1 hc.2))

end Bridge

theorem pairProb_simple_eq (n d : ℕ) :
    pairProb n d IsSimplePairing =
      (((allPairings (Stub n d)).filter fun τ => badCount stubVertex τ = 0).card : ℝ) /
        (allPairings (Stub n d)).card := by
  classical
  unfold pairProb
  rw [card_allPairings, card_pairings, card_stub]
  congr 2
  refine card_nbij' lexPerm (fun τ => (toLex : Fin n × Fin d ≃ Stub n d).permCongr.symm τ)
    ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [coe_filter, Set.mem_ofPred_eq] at hσ ⊢
    have hP := isPairing_of_mem hσ.1
    refine ⟨?_, (badCount_lexPerm_eq_zero_iff hP).mpr hσ.2⟩
    unfold allPairings
    exact mem_filter.mpr ⟨mem_univ _, isFPFInv_lexPerm_iff.mpr hP⟩
  · intro τ hτ
    simp only [coe_filter, Set.mem_ofPred_eq] at hτ ⊢
    have hl : lexPerm ((toLex : Fin n × Fin d ≃ Stub n d).permCongr.symm τ) = τ :=
      Equiv.apply_symm_apply _ τ
    have hF : IsFPFInv τ := by
      unfold allPairings at hτ
      exact (mem_filter.mp hτ.1).2
    rw [← hl] at hF hτ
    have hP := isFPFInv_lexPerm_iff.mp hF
    exact ⟨mem_pairings hP, (badCount_lexPerm_eq_zero_iff hP).mp hτ.2⟩
  · intro σ _
    exact Equiv.symm_apply_apply _ σ
  · intro τ _
    exact Equiv.apply_symm_apply _ τ

/-- **Janson's formula for regular graphs.** For fixed `d ≥ 1`, the probability that a uniform
pairing of `Fin n × Fin d` is simple tends to `exp (-(d² - 1)/4)` as `n → ∞` with `nd` even. -/
theorem tendsto_pairProb_simple (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun n => pairProb n d IsSimplePairing) (evenAtTop d)
      (𝓝 (Real.exp (-(((d : ℝ) ^ 2 - 1) / 4)))) := by
  have hlim : Tendsto (fun i : {n // Even (n * d)} => Fintype.card (Stub i.val d))
      (comap Subtype.val atTop) atTop := by
    refine tendsto_atTop_mono (fun i => ?_) tendsto_comap
    rw [card_stub]
    exact Nat.le_mul_of_pos_right _ hd
  have hL : Tendsto (fun i : {n // Even (n * d)} =>
      (numLoops (stubVertex (n := i.val) (d := d)) : ℝ) / Fintype.card (Stub i.val d))
      (comap Subtype.val atTop) (𝓝 (((d : ℝ) - 1) / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_comap.eventually (eventually_ge_atTop 1)] with i hi
    have h := numLoops_stubVertex (n := i.val) (d := d)
    have h' : (2 * numLoops (stubVertex (n := i.val) (d := d)) : ℝ) + i.val * d =
        i.val * d ^ 2 := by
      exact_mod_cast h
    rw [card_stub]
    have hn : (0 : ℝ) < i.val := by exact_mod_cast hi
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd
    push_cast
    rw [eq_div_iff (by positivity)]
    nlinarith
  have key := tendsto_prob_badCount_eq_zero (ι := {n // Even (n * d)})
    (l := comap Subtype.val atTop) (α := fun i => Stub i.val d) (V := fun i => Fin i.val)
    (fun i => stubVertex) d (fun i v => (card_fiber_stubVertex v).le)
    (fun i => by rw [card_stub]; exact i.property) hlim _ hL
  have hexp : -((((d : ℝ) - 1) / 2) + (((d : ℝ) - 1) / 2) ^ 2) = -(((d : ℝ) ^ 2 - 1) / 4) := by
    ring
  rw [hexp] at key
  unfold evenAtTop
  rw [show {n : ℕ | Even (n * d)} = Set.range (Subtype.val : {n // Even (n * d)} → ℕ) from
    Subtype.range_coe_subtype.symm, ← Filter.map_comap, tendsto_map'_iff]
  refine key.congr fun i => ?_
  exact (pairProb_simple_eq i.val d).symm

end SharpSingularity
