/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alegonca
-/
module

public import LeanPool.ModK.Main


@[expose] public section
/-!
# Sharpness for two-degenerate graphs

Theorem 2 of arXiv 2612.35798, in the form: for every `k ≥ 3` there is a `2`-degenerate graph with
no `1 mod k` edge colouring using `k + 1` colours.
-/

open Finset

namespace ModK

section Abstract

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At a vertex of degree at most three, a valid colouring is proper. -/
public lemma low_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 3 ≤ k) {C : Type*}
    [DecidableEq C] (c : Sym2 V → C) (v : V)
    (hv : ∀ a, Ok k (univ.filter (fun u => G.Adj v u ∧ c s(v, u) = a)).card)
    (hdeg : (univ.filter (fun u => G.Adj v u)).card ≤ 3) :
    ∀ u u', G.Adj v u → G.Adj v u' → u ≠ u' → c s(v, u) ≠ c s(v, u') := by
  intro u u' hu hu' hne heq
  have h := hv (c s(v, u))
  have h2 : 2 ≤ (univ.filter (fun z => G.Adj v z ∧ c s(v, z) = c s(v, u))).card := by
    have hsub : ({u, u'} : Finset V) ⊆ univ.filter (fun z => G.Adj v z ∧ c s(v, z) = c s(v, u)) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨mem_univ _, hu, rfl⟩
      · rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨mem_univ _, hu', heq.symm⟩
    have := card_le_card hsub
    rwa [card_pair hne] at this
  have h3 : (univ.filter (fun z => G.Adj v z ∧ c s(v, z) = c s(v, u))).card ≤ 3 :=
    (card_le_card (fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.1⟩)).trans hdeg
  rcases h with h | h
  · omega
  · rcases Nat.lt_or_ge (univ.filter (fun z => G.Adj v z ∧ c s(v, z) = c s(v, u))).card k
      with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have hk' : (univ.filter (fun z => G.Adj v z ∧ c s(v, z) = c s(v, u))).card = k := by omega
      rw [hk', Nat.mod_self] at h; omega

omit [DecidableEq V] in
/-- At a vertex of degree `k + 2`, a valid colouring with `k + 1` colours gives the same colour to
all edges but one. -/
public lemma hub_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (c : Sym2 V → Fin (k + 1)) (v : V)
    (hv : ∀ a, Ok k (univ.filter (fun u => G.Adj v u ∧ c s(v, u) = a)).card)
    (hdeg : (univ.filter (fun u => G.Adj v u)).card = k + 2) :
    ∃ e M, ∀ u, G.Adj v u → u ≠ e → c s(v, u) = M := by
  obtain ⟨N, hN⟩ : ∃ N : Finset V, N = univ.filter (fun u => G.Adj v u) := ⟨_, rfl⟩
  have hNmem : ∀ u, u ∈ N ↔ G.Adj v u := by intro u; simp [hN]
  rw [← hN] at hdeg
  have hfib : ∀ a, univ.filter (fun u => G.Adj v u ∧ c s(v, u) = a)
      = N.filter (fun u => c s(v, u) = a) := by
    intro a; ext u; simp [hN]
  have hsum : N.card = ∑ a : Fin (k + 1), (N.filter (fun u => c s(v, u) = a)).card :=
    card_eq_sum_card_fiberwise (fun u _ => mem_univ _)
  obtain ⟨M, hM⟩ : ∃ M, 2 ≤ (N.filter (fun u => c s(v, u) = M)).card := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ a : Fin (k + 1), (N.filter (fun u => c s(v, u) = a)).card
        ≤ ∑ _a : Fin (k + 1), 1 :=
      sum_le_sum (fun a _ => by have := hcon a; omega)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have hMk : k + 1 ≤ (N.filter (fun u => c s(v, u) = M)).card := by
    have h := hv M
    rw [hfib] at h
    rcases h with h | h
    · omega
    · by_contra hlt
      push Not at hlt
      rcases Nat.lt_or_ge (N.filter (fun u => c s(v, u) = M)).card k with h1 | h1
      · rw [Nat.mod_eq_of_lt h1] at h; omega
      · have hk' : (N.filter (fun u => c s(v, u) = M)).card = k := by omega
        rw [hk', Nat.mod_self] at h; omega
  have hrest : (N.filter (fun u => ¬ c s(v, u) = M)).card ≤ 1 := by
    have := card_filter_add_card_filter_not (s := N) (p := fun u => c s(v, u) = M)
    omega
  by_cases hne : (N.filter (fun u => ¬ c s(v, u) = M)).Nonempty
  · obtain ⟨e, he⟩ := hne
    refine ⟨e, M, fun u hu hue => ?_⟩
    by_contra hcu
    exact hue (card_le_one.mp hrest u (mem_filter.mpr ⟨(hNmem u).mpr hu, hcu⟩) e he)
  · refine ⟨v, M, fun u hu _ => ?_⟩
    by_contra hcu
    exact hne ⟨u, mem_filter.mpr ⟨(hNmem u).mpr hu, hcu⟩⟩

omit [DecidableEq V] in
/-- A graph with a rank function in which every vertex has at most `d` neighbours of rank at
least its own is `d`-degenerate. -/
public lemma isDegenerate_of_rank (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (r : V → ℕ)
    (h : ∀ v, (univ.filter (fun u => G.Adj v u ∧ r v ≤ r u)).card ≤ d) : IsDegenerate G d := by
  intro S hS
  obtain ⟨v, hvS, hmin⟩ := exists_min_image S r hS
  refine ⟨v, hvS, (card_le_card ?_).trans (h v)⟩
  intro u hu
  obtain ⟨huS, hadj⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨mem_univ _, hadj, hmin u huS⟩

end Abstract

/-- The colour argument inside one lobe of the paper's graph. -/
public lemma lobe {V C : Type*} (f : V → V → C) (hf : ∀ u v, f u v = f v u) (adj : V → V → Prop)
    (S : ∀ u v, adj u v → adj v u) (a b c q x y w : V)
    (hab : a ≠ b) (hac : a ≠ c) (haq : a ≠ q) (haw : a ≠ w) (hay : a ≠ y) (hbc : b ≠ c)
    (hbw : b ≠ w) (hbx : b ≠ x) (hcq : c ≠ q) (hcw : c ≠ w) (hyq : y ≠ q) (hqw : q ≠ w)
    (hyw : y ≠ w) (hqx : q ≠ x) (hxy : x ≠ y)
    (Aab : adj a b) (Aac : adj a c) (Aaq : adj a q) (Aax : adj a x) (Abc : adj b c)
    (Abq : adj b q) (Abw : adj b w) (Aby : adj b y) (Acx : adj c x) (Acy : adj c y)
    (Aqw : adj q w)
    (hubA : ∃ e M, ∀ u, adj a u → u ≠ e → f a u = M)
    (hubB : ∃ e M, ∀ u, adj b u → u ≠ e → f b u = M)
    (hubC : ∃ e M, ∀ u, adj c u → u ≠ e → f c u = M)
    (lowQ : ∀ u u', adj q u → adj q u' → u ≠ u' → f q u ≠ f q u')
    (lowX : ∀ u u', adj x u → adj x u' → u ≠ u' → f x u ≠ f x u')
    (lowY : ∀ u u', adj y u → adj y u' → u ≠ u' → f y u ≠ f y u') :
    f b w ≠ f q w := by
  intro h
  have q1 : f q b ≠ f q w := lowQ b w (S _ _ Abq) Aqw hbw
  have q2 : f q a ≠ f q w := lowQ a w (S _ _ Aaq) Aqw haw
  have q3 : f q a ≠ f q b := lowQ a b (S _ _ Aaq) (S _ _ Abq) hab
  obtain ⟨e, M, hB⟩ := hubB
  have step1 : f a q ≠ f a b ∧ f b c = f b y := by
    by_cases heq : e = q
    · have e1 := hB a (S _ _ Aab) (by rw [heq]; exact haq)
      have e2 := hB c Abc (by rw [heq]; exact hcq)
      have e3 := hB y Aby (by rw [heq]; exact hyq)
      have e4 := hB w Abw (by rw [heq]; exact hqw.symm)
      refine ⟨?_, e2.trans e3.symm⟩
      rw [hf a q, hf a b, e1, ← e4, h]; exact q2
    · by_cases hew : e = w
      · have e1 := hB a (S _ _ Aab) (by rw [hew]; exact haw)
        have e2 := hB c Abc (by rw [hew]; exact hcw)
        have e3 := hB y Aby (by rw [hew]; exact hyw)
        have e4 := hB q Abq (by rw [hew]; exact hqw)
        refine ⟨?_, e2.trans e3.symm⟩
        rw [hf a q, hf a b, e1, ← e4, hf b q]; exact q3
      · exfalso
        have e4 := hB q Abq (Ne.symm heq)
        have e5 := hB w Abw (Ne.symm hew)
        exact q1 (by rw [hf q b, e4, ← e5, h])
  obtain ⟨s1, s2⟩ := step1
  obtain ⟨e', M', hA⟩ := hubA
  have step2 : f a c = f a x := by
    by_cases h1 : e' = q
    · exact (hA c Aac (by rw [h1]; exact hcq)).trans (hA x Aax (by rw [h1]; exact hqx.symm)).symm
    · by_cases h2 : e' = b
      · exact (hA c Aac (by rw [h2]; exact hbc.symm)).trans
          (hA x Aax (by rw [h2]; exact hbx.symm)).symm
      · exact absurd ((hA q Aaq (Ne.symm h1)).trans (hA b Aab (Ne.symm h2)).symm) s1
  have x1 : f x a ≠ f x c := lowX a c (S _ _ Aax) (S _ _ Acx) hac
  have y1 : f y b ≠ f y c := lowY b c (S _ _ Aby) (S _ _ Acy) hbc
  have c1 : f c a ≠ f c x := by rw [hf c a, step2, hf a x, hf c x]; exact x1
  have c2 : f c b ≠ f c y := by rw [hf c b, s2, hf b y, hf c y]; exact y1
  obtain ⟨e'', M'', hC⟩ := hubC
  by_cases g1 : e'' = a
  · exact c2 ((hC b (S _ _ Abc) (by rw [g1]; exact hab.symm)).trans
      (hC y Acy (by rw [g1]; exact hay.symm)).symm)
  · by_cases g2 : e'' = x
    · exact c2 ((hC b (S _ _ Abc) (by rw [g2]; exact hbx)).trans
        (hC y Acy (by rw [g2]; exact hxy.symm)).symm)
    · exact c1 ((hC a (S _ _ Aac) (Ne.symm g1)).trans (hC x Acx (Ne.symm g2)).symm)

/-! ## The graph -/

/-- The thirteen core vertices: the centre `w` and, for each of the two lobes, `a b c q x y`. -/
public inductive Core
  | w | a (i : Bool) | b (i : Bool) | c (i : Bool) | q (i : Bool) | x (i : Bool) | y (i : Bool)
  deriving DecidableEq, Fintype

/-- The eleven edges of each lobe, in one direction. -/
public def coreR : Core → Core → Bool
  | .a i, .b j => i == j
  | .a i, .c j => i == j
  | .b i, .c j => i == j
  | .a i, .q j => i == j
  | .b i, .q j => i == j
  | .q _, .w => true
  | .b _, .w => true
  | .x i, .a j => i == j
  | .x i, .c j => i == j
  | .y i, .b j => i == j
  | .y i, .c j => i == j
  | _, _ => false

/-- Adjacency among core vertices. -/
public def coreAdj (u v : Core) : Bool := decide (u ≠ v) && (coreR u v || coreR v u)

/-- Number of pendant vertices attached to each core vertex. -/
public def pend (k : ℕ) : Core → ℕ
  | .w => k - 2
  | .a _ => k - 2
  | .c _ => k - 2
  | .b _ => k - 3
  | _ => 0

/-- Position of a core vertex in the elimination order. -/
public def rho : Core → ℕ
  | .x _ => 1
  | .y _ => 1
  | .c _ => 2
  | .a _ => 3
  | .q _ => 4
  | .b _ => 5
  | .w => 6

/-- Vertices of the graph `G_k`: core vertices and pendant vertices. -/
public abbrev Vert (k : ℕ) := Core ⊕ (Σ h : Core, Fin (pend k h))

/-- The generating relation of `G_k`. -/
public def rel (k : ℕ) : Vert k → Vert k → Prop
  | .inl u, .inl v => coreR u v = true
  | .inl h, .inr p => h = p.1
  | _, _ => False

/-- The graph `G_k` of the paper. -/
public def Gk (k : ℕ) : SimpleGraph (Vert k) := SimpleGraph.fromRel (rel k)

noncomputable instance (k : ℕ) : DecidableRel (Gk k).Adj := Classical.decRel _

public lemma adj_core (k : ℕ) (u v : Core) :
    (Gk k).Adj (Sum.inl u) (Sum.inl v) ↔ coreAdj u v = true := by
  simp [Gk, rel, coreAdj]

public lemma adj_pend (k : ℕ) (h : Core) (p : Σ h : Core, Fin (pend k h)) :
    (Gk k).Adj (Sum.inl h) (Sum.inr p) ↔ h = p.1 := by
  simp [Gk, rel]

public lemma adj_pend' (k : ℕ) (h : Core) (p : Σ h : Core, Fin (pend k h)) :
    (Gk k).Adj (Sum.inr p) (Sum.inl h) ↔ h = p.1 := by
  simp [Gk, rel]

public lemma not_adj_pend (k : ℕ) (p p' : Σ h : Core, Fin (pend k h)) :
    ¬ (Gk k).Adj (Sum.inr p) (Sum.inr p') := by
  simp [Gk, rel]

public lemma deg_core (k : ℕ) (h : Core) :
    (univ.filter (fun u => (Gk k).Adj (Sum.inl h) u)).card
      = (univ.filter (fun v => coreAdj h v = true)).card + pend k h := by
  rw [card_filter, Fintype.sum_sum_type]
  congr 1
  · rw [card_filter]
    exact sum_congr rfl (fun v _ => by by_cases hh : coreAdj h v = true <;> simp [adj_core, hh])
  · rw [Fintype.sum_sigma]
    have hin : ∀ h' : Core, (∑ i : Fin (pend k h'),
        if (Gk k).Adj (Sum.inl h) (Sum.inr ⟨h', i⟩) then 1 else 0)
        = if h = h' then pend k h' else 0 := by
      intro h'
      by_cases hh : h = h' <;> simp [adj_pend, hh]
    simp only [hin]
    simp

public lemma core_deg : ∀ h : Core, (univ.filter (fun v => coreAdj h v = true)).card =
    match h with
    | .w => 4 | .a _ => 4 | .b _ => 5 | .c _ => 4 | .q _ => 3 | .x _ => 2 | .y _ => 2 := by
  decide

public lemma core_later : ∀ h : Core,
    (univ.filter (fun v => coreAdj h v = true ∧ rho h ≤ rho v)).card ≤ 2 := by
  decide

public lemma rho_pos : ∀ h : Core, 1 ≤ rho h := by decide

public lemma Gk_degenerate (k : ℕ) : IsDegenerate (Gk k) 2 := by
  refine isDegenerate_of_rank (Gk k) 2 (fun v => Sum.elim rho (fun _ => 0) v) ?_
  rintro (h | p)
  · refine (card_le_card (t := (univ.filter
      (fun v => coreAdj h v = true ∧ rho h ≤ rho v)).image Sum.inl) ?_).trans
      (card_image_le.trans (core_later h))
    intro u hu
    obtain ⟨-, hadj, hle⟩ := mem_filter.mp hu
    rcases u with v | p
    · exact mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, (adj_core k h v).mp hadj, hle⟩, rfl⟩
    · have := rho_pos h
      simp only [Sum.elim_inl, Sum.elim_inr] at hle
      omega
  · refine (card_le_card (t := {Sum.inl p.1}) ?_).trans (by simp)
    intro u hu
    obtain ⟨-, hadj, -⟩ := mem_filter.mp hu
    rcases u with v | p'
    · rw [(adj_pend' k v p).mp hadj]; exact mem_singleton_self _
    · exact absurd hadj (not_adj_pend k p p')

public lemma univ_core : (univ : Finset Core) = {.w, .a true, .a false, .b true, .b false, .c true,
    .c false, .q true, .q false, .x true, .x false, .y true, .y false} := by
  decide

/-- The graph `G_k` has `7k - 3` vertices, as stated in the paper. -/
public lemma card_vert (k : ℕ) (hk : 3 ≤ k) : Fintype.card (Vert k) = 7 * k - 3 := by
  have h13 : Fintype.card Core = 13 := by decide
  have hsum : ∑ h : Core, pend k h = 5 * (k - 2) + 2 * (k - 3) := by
    rw [univ_core]
    simp [pend]
    omega
  rw [Fintype.card_sum, Fintype.card_sigma, h13]
  simp only [Fintype.card_fin]
  rw [hsum]
  omega

/-- **Theorem 2 of arXiv 2612.35798, colouring part.** For `k ≥ 3` the paper's graph `G_k` has no
`1 mod k` edge colouring using `k + 1` colours. (The paper also states that `G_k` is outerplanar;
that is not formalized here, only that it is `2`-degenerate, see `Gk_degenerate`.) -/
public theorem Gk_no_colouring (k : ℕ) (hk : 3 ≤ k) :
    ¬ ∃ c : Sym2 (Vert k) → Fin (k + 1), ∀ v a,
        (univ.filter (fun u => (Gk k).Adj v u ∧ c s(v, u) = a)).card = 0 ∨
        (univ.filter (fun u => (Gk k).Adj v u ∧ c s(v, u) = a)).card % k = 1 := by
  rintro ⟨c, hc⟩
  have hf : ∀ u v : Vert k, c s(u, v) = c s(v, u) := fun u v => by rw [Sym2.eq_swap]
  have A : ∀ u v : Core, coreAdj u v = true → (Gk k).Adj (Sum.inl u) (Sum.inl v) :=
    fun u v h => (adj_core k u v).mpr h
  have hub : ∀ h : Core, (univ.filter (fun v => coreAdj h v = true)).card + pend k h = k + 2 →
      ∃ e M, ∀ u, (Gk k).Adj (Sum.inl h) u → u ≠ e → c s(Sum.inl h, u) = M :=
    fun h hh => hub_vertex (Gk k) k c (Sum.inl h) (hc _) (by rw [deg_core, hh])
  have low : ∀ h : Core, (univ.filter (fun v => coreAdj h v = true)).card + pend k h ≤ 3 →
      ∀ u u', (Gk k).Adj (Sum.inl h) u → (Gk k).Adj (Sum.inl h) u' → u ≠ u' →
        c s(Sum.inl h, u) ≠ c s(Sum.inl h, u') :=
    fun h hh => low_vertex (Gk k) k hk c (Sum.inl h) (hc _) (by rw [deg_core]; exact hh)
  have hlobe : ∀ i : Bool,
      c s(Sum.inl (Core.b i), Sum.inl Core.w) ≠ c s(Sum.inl (Core.q i), Sum.inl Core.w) := by
    intro i
    refine lobe (fun u v => c s(u, v)) hf (Gk k).Adj (fun u v h => h.symm)
      (Sum.inl (Core.a i)) (Sum.inl (Core.b i)) (Sum.inl (Core.c i)) (Sum.inl (Core.q i))
      (Sum.inl (Core.x i)) (Sum.inl (Core.y i)) (Sum.inl Core.w)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (A _ _ (by cases i <;> rfl)) (A _ _ (by cases i <;> rfl)) (A _ _ (by cases i <;> rfl))
      (A _ _ (by cases i <;> rfl)) (A _ _ (by cases i <;> rfl)) (A _ _ (by cases i <;> rfl))
      (A _ _ (by cases i <;> rfl)) (A _ _ (by cases i <;> rfl)) (A _ _ (by cases i <;> rfl))
      (A _ _ (by cases i <;> rfl)) (A _ _ (by cases i <;> rfl))
      (hub _ (by rw [core_deg]; simp only [pend]; omega))
      (hub _ (by rw [core_deg]; simp only [pend]; omega))
      (hub _ (by rw [core_deg]; simp only [pend]; omega))
      (low _ (by rw [core_deg]; simp [pend]))
      (low _ (by rw [core_deg]; simp [pend]))
      (low _ (by rw [core_deg]; simp [pend]))
  obtain ⟨e, M, hW⟩ := hub Core.w (by rw [core_deg]; simp only [pend]; omega)
  have Awb : ∀ i, (Gk k).Adj (Sum.inl Core.w) (Sum.inl (Core.b i)) :=
    fun i => A _ _ (by cases i <;> rfl)
  have Awq : ∀ i, (Gk k).Adj (Sum.inl Core.w) (Sum.inl (Core.q i)) :=
    fun i => A _ _ (by cases i <;> rfl)
  have two : ∀ i, e ≠ Sum.inl (Core.b i) → e ≠ Sum.inl (Core.q i) → False := by
    intro i h1 h2
    refine hlobe i ?_
    rw [hf (Sum.inl (Core.b i)), hf (Sum.inl (Core.q i)),
      hW _ (Awb i) (Ne.symm h1), hW _ (Awq i) (Ne.symm h2)]
  by_cases g1 : e = Sum.inl (Core.b true)
  · exact two false (by rw [g1]; simp) (by rw [g1]; simp)
  · by_cases g2 : e = Sum.inl (Core.q true)
    · exact two false (by rw [g2]; simp) (by rw [g2]; simp)
    · exact two true g1 g2

/-- **Theorem 2 of arXiv 2612.35798 (sharpness), in the weaker form without outerplanarity.** For
every `k ≥ 3` there is a `2`-degenerate graph with no `1 mod k` edge colouring using `k + 1`
colours. Together with `modk_chromatic_index_degenerate` for `d = 2`, the bound `k + 2` is best
possible for `2`-degenerate graphs. The witness is the paper's graph `Gk k`. -/
public theorem modk_sharp (k : ℕ) (hk : 3 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj), IsDegenerate G 2 ∧
      ¬ ∃ c : Sym2 V → Fin (k + 1), ∀ v a,
        (univ.filter (fun u => G.Adj v u ∧ c s(v, u) = a)).card = 0 ∨
        (univ.filter (fun u => G.Adj v u ∧ c s(v, u) = a)).card % k = 1 :=
  ⟨Vert k, inferInstance, inferInstance, Gk k, inferInstance, Gk_degenerate k,
    Gk_no_colouring k hk⟩

end ModK
