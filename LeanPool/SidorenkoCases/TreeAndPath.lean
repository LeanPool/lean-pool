/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Lean Pool adapted the imports and updated the code for its Lean and Mathlib version. -/

module

public import LeanPool.SidorenkoCases.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The Blakley–Roy inequality for paths

Start a random tree homomorphism at a degree-biased host vertex and extend it
uniformly to each new leaf. The marginal stays degree-biased, so each leaf adds
the same conditional entropy. Bounding the entropy by the logarithm of the
number of homomorphisms gives the tree bound, which applies to every nonempty path.
-/

@[expose] public section

open Finset SimpleGraph TauCeti.DenseGraphLimits

namespace TreeEntropy

theorem entropy_le_log_card {X : Type} [Fintype X] (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h₁ : ∑ x, p x = 1) :
    ∑ x, Real.negMulLog (p x) ≤ Real.log (Fintype.card X) := by
  classical
  have : Nonempty X := by
    by_contra! h
    simp at h₁
  let n : ℝ := Fintype.card X
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have h := sum_le_sum (s := (univ : Finset X)) fun x _ =>
    Real.negMulLog_le_one_sub_self (mul_nonneg hn.le (hp x))
  simp only [Real.negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum,
    sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, h₁, one_mul] at h
  change Real.negMulLog n + n * _ ≤ n - n at h
  unfold Real.negMulLog at h ⊢
  change _ ≤ Real.log n
  nlinarith

variable {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- The total degree of the target graph. -/
noncomputable def mass : ℝ := ∑ w, (G.degree w : ℝ)

/-- The stationary distribution of the random walk when total degree is positive. -/
noncomputable def law (w : W) : ℝ := G.degree w / mass G

/-- The expected log degree under the stationary distribution. -/
noncomputable def growth : ℝ := ∑ w, law G w * Real.log (G.degree w)

theorem law_sum (hm : 0 < mass G) : ∑ w, law G w = 1 := by
  simp only [law, ← sum_div]
  exact div_self hm.ne'

theorem law_entropy (hm : 0 < mass G) :
    ∑ w, Real.negMulLog (law G w) = Real.log (mass G) - growth G := by
  unfold growth
  rw [← one_mul (Real.log (mass G)), ← law_sum G hm, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  by_cases h : G.degree w = 0
  · simp [law, h]
  · simp only [Real.negMulLog, law, Real.log_div (Nat.cast_ne_zero.mpr h) hm.ne']
    ring

theorem sum_neighbors (b : W → ℝ) :
    ∑ w, ∑ y : G.neighborSet w, b y = ∑ y, (G.degree y : ℝ) * b y := by
  classical
  have expand (w : W) (a : W → ℝ) :
      ∑ y : G.neighborSet w, a y = ∑ y : W, if G.Adj w y then a y else 0 := by
    rw [Finset.sum_set_coe (f := a) (G.neighborSet w)]
    change ∑ y ∈ G.neighborFinset w, a y = _
    rw [neighborFinset_eq_filter, sum_filter]
  simp_rw [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp_rw [G.adj_comm _ y]
  rw [← expand y (fun _ => b y)]
  simp only [sum_const, card_univ, nsmul_eq_mul, card_neighborSet_eq_degree]

theorem stationary (b : W → ℝ) :
    ∑ w, law G w * ((∑ y : G.neighborSet w, b y) / G.degree w) =
      ∑ w, law G w * b w := by
  calc
    _ = ∑ w, (∑ y : G.neighborSet w, b y) / mass G := by
      apply sum_congr rfl
      intro w _
      by_cases h : G.degree w = 0
      · have : IsEmpty (G.neighborSet w) := Fintype.card_eq_zero_iff.mp
          ((card_neighborSet_eq_degree G w).trans h)
        simp
      · unfold law
        field_simp
    _ = _ := by
      rw [← sum_div, sum_neighbors, sum_div]
      apply sum_congr rfl
      intro w _
      unfold law
      ring

section Leaf
variable {V W : Type*} [DecidableEq V]
variable (H : SimpleGraph V) (G : SimpleGraph W) (v : V)
variable (u : ↑(({v} : Set V)ᶜ)) (hu : H.Adj v u) (huniq : ∀ w, H.Adj v w → w = ↑u)

include huniq in
/-- Extend a homomorphism over a leaf by choosing an image adjacent to its neighbor. -/
def treeLeafExtend (f : H.induce ({v} : Set V)ᶜ →g G)
    (y : G.neighborSet (f u)) : H →g G where
  toFun x := if h : x = v then y.val else f ⟨x, h⟩
  map_rel' := by
    intro a b hab
    by_cases ha : a = v
    · subst a
      have hb : b = ↑u := huniq b hab
      subst b
      simpa [show (↑u : V) ≠ v from u.property] using
        (show G.Adj (f u) y from y.property).symm
    · by_cases hb : b = v
      · subst b
        have hau : a = ↑u := huniq a hab.symm
        subst a
        simpa [ha] using (show G.Adj (f u) y from y.property)
      · simpa only [dite_eq_right ha, dite_eq_right hb] using
          (f.map_adj (show (H.induce ({v} : Set V)ᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab))

/-- Separate a homomorphism into its restriction off the leaf and the image of the leaf. -/
def treeLeafEquiv : (H →g G) ≃ Σ f : H.induce ({v} : Set V)ᶜ →g G,
    G.neighborSet (f u) where
  toFun F := ⟨⟨fun x => F x.val, fun h => F.map_adj h⟩, F v, F.map_adj hu.symm⟩
  invFun p := treeLeafExtend H G v u huniq p.1 p.2
  left_inv F := by
    ext x
    by_cases h : x = v <;> simp [treeLeafExtend, h]
  right_inv := by
    rintro ⟨f, y⟩
    apply Sigma.ext
    · ext x
      exact dite_eq_right (show x.val ≠ v from x.property)
    · apply (Subtype.heq_iff_coe_eq ?_).mpr
      · simp [treeLeafExtend]
      · intro z
        simp [treeLeafExtend, show (u : V) ≠ v from u.property]

theorem treeLeafEquiv_symm_leaf (p : Σ f : H.induce ({v} : Set V)ᶜ →g G,
    G.neighborSet (f u)) :
    (treeLeafEquiv H G v u hu huniq).symm p v = p.2.val := by
  simp [treeLeafEquiv, treeLeafExtend]

theorem treeLeafEquiv_symm_keep (p : Σ f : H.induce ({v} : Set V)ᶜ →g G,
    G.neighborSet (f u)) (x : ↑(({v} : Set V)ᶜ)) :
    (treeLeafEquiv H G v u hu huniq).symm p x.val = p.1 x := by
  simp [treeLeafEquiv, treeLeafExtend, show x.val ≠ v from x.property]
end Leaf

variable {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- A law on the tree homomorphisms with degree-biased marginals and the entropy
obtained by adding the conditional neighbor entropy at each leaf attachment. -/
def HasLaw : Prop :=
  ∃ p : (H →g G) → ℝ, (∀ f, 0 ≤ p f) ∧
    (∀ f x, G.degree (f x) = 0 → p f = 0) ∧
    (∀ x (b : W → ℝ), ∑ f, p f * b (f x) = ∑ w, law G w * b w) ∧
    ∑ f, Real.negMulLog (p f) =
      Real.log (mass G) + ((Fintype.card V : ℝ) - 2) * growth G

/-- A homomorphism from a single vertex is determined by its image. -/
def evalEquiv [Subsingleton V] (r : V) : (H →g G) ≃ W where
  toFun f := f r
  invFun w := ⟨fun _ => w, fun {x y} h => (h.ne (Subsingleton.elim x y)).elim⟩
  left_inv f := by ext x; exact congrArg f (Subsingleton.elim r x)
  right_inv _ := rfl

theorem law_singleton [Subsingleton V] [Nonempty V] (hm : 0 < mass G) :
    HasLaw G H := by
  classical
  let r : V := Classical.arbitrary V
  let : Unique V := ⟨⟨r⟩, fun _ => Subsingleton.elim _ _⟩
  let e := evalEquiv G H r
  refine ⟨fun f => law G (e f), fun f => div_nonneg (Nat.cast_nonneg _) hm.le, ?_, ?_, ?_⟩
  · intro f x hx
    rw [Subsingleton.elim x r] at hx
    change (G.degree (f r) : ℝ) / mass G = 0
    simp [hx]
  · intro x b
    rw [Subsingleton.elim x r]
    exact e.sum_comp (fun w => law G w * b w)
  · rw [e.sum_comp (fun w => Real.negMulLog (law G w)), law_entropy G hm,
      @Fintype.card_unique V]
    push_cast
    ring

theorem split_mass (a : ℝ) (d : ℕ) (h : d = 0 → a = 0) :
    (d : ℝ) * (a / d) = a := by
  by_cases hz : d = 0
  · simp [hz, h hz]
  · field_simp

theorem split_entropy (a : ℝ) (d : ℕ) (h : d = 0 → a = 0) :
    (d : ℝ) * Real.negMulLog (a / d) = Real.negMulLog a + a * Real.log d := by
  by_cases ha : a = 0
  · simp [ha]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fun hd => ha (h hd))
  rw [Real.negMulLog, Real.negMulLog, Real.log_div ha hd]
  field_simp
  ring

theorem law_attach (v : V) (u : ↑(({v} : Set V)ᶜ))
    (hu : H.Adj v u) (hun : ∀ w, H.Adj v w → w = ↑u)
    (hc : Fintype.card ↑(({v} : Set V)ᶜ) + 1 = Fintype.card V)
    (ih : HasLaw G (H.induce ({v} : Set V)ᶜ)) : HasLaw G H := by
  classical
  let J := H.induce ({v} : Set V)ᶜ
  let e := treeLeafEquiv H G v u hu hun
  obtain ⟨p, hp, hz, hM, hE⟩ := ih
  let q (z : Σ f : J →g G, G.neighborSet (f u)) : ℝ := p z.1 / G.degree (z.1 u)
  have transport (b : (H →g G) → ℝ) :
      ∑ f, b f = ∑ f : J →g G, ∑ y : G.neighborSet (f u), b (e.symm ⟨f, y⟩) := by
    rw [← Fintype.sum_sigma (fun z => b (e.symm z))]
    exact (e.symm.sum_comp b).symm
  refine ⟨fun f => q (e f), fun f => div_nonneg (hp _) (Nat.cast_nonneg _), ?_, ?_, ?_⟩
  · intro f x hd
    by_cases hx : x = v
    · subst x
      exact ((f.map_adj hu).degree_pos_left.ne' hd).elim
    · change p (e f).1 / _ = 0
      rw [hz (e f).1 ⟨x, hx⟩ hd, zero_div]
  · intro x b
    rw [transport]
    simp only [e.apply_symm_apply]
    by_cases hx : x = v
    · subst x
      simp only [e, treeLeafEquiv_symm_leaf, q]
      calc
        _ = ∑ f : J →g G, p f * ((∑ y : G.neighborSet (f u), b y) / G.degree (f u)) := by
          apply sum_congr rfl
          intro f _
          change (∑ y : G.neighborSet (f u), (p f / G.degree (f u)) * b y.val) = _
          rw [← Finset.mul_sum univ (fun y : G.neighborSet (f u) => b y.val)]
          ring
        _ = _ := (hM u _).trans (stationary G b)
    · let x' : ↑(({v} : Set V)ᶜ) := ⟨x, hx⟩
      calc
        _ = ∑ f : J →g G, p f * b (f x') := by
          apply sum_congr rfl
          intro f _
          change (∑ y : G.neighborSet (f u), _ * b (e.symm ⟨f, y⟩ x'.val)) = _
          simp only [e, treeLeafEquiv_symm_keep, q]
          change (∑ _ : G.neighborSet (f u), p f / G.degree (f u) * b (f x')) = _
          simp only [sum_const, card_univ,
            nsmul_eq_mul, card_neighborSet_eq_degree]
          rw [← mul_assoc, split_mass _ _ (hz f u)]
        _ = _ := hM x' b
  · rw [transport]
    simp only [e.apply_symm_apply, q]
    change (∑ f : J →g G, ∑ _ : G.neighborSet (f u), Real.negMulLog (p f / G.degree (f u))) = _
    simp only [sum_const, card_univ,
      nsmul_eq_mul, card_neighborSet_eq_degree]
    have split (f : J →g G) := split_entropy _ _ (hz f u)
    simp_rw [split]
    rw [sum_add_distrib, hE, hM u (fun w => Real.log (G.degree w))]
    change _ + growth G = _
    have hc' : (Fintype.card ↑(({v} : Set V)ᶜ) : ℝ) + 1 = Fintype.card V := by exact_mod_cast hc
    rw [← hc']
    ring

theorem law_tree (hm : 0 < mass G) {A : Type} [Fintype A] [DecidableEq A]
    (T : SimpleGraph A) [DecidableRel T.Adj] (ht : T.IsTree) : HasLaw G T := by
  have := ht.nonempty
  cases subsingleton_or_nontrivial A with
  | inl hs => exact law_singleton G T hm
  | inr hn =>
    obtain ⟨v, u, hu, hun, ht', hc⟩ := SidorenkoConjecture.treeRemoveLeaf ht
    exact law_attach G T v u hu hun hc (law_tree hm _ ht')
termination_by Fintype.card A
decreasing_by omega


omit [DecidableRel G.Adj] [DecidableEq V] in
theorem tree_bound [Nonempty W] (ht : H.IsTree) :
    homDensityFin (completeGraph (Fin 2)) G ^ H.edgeFinset.card ≤ homDensityFin H G := by
  classical
  have := ht.nonempty
  cases subsingleton_or_nontrivial V with
  | inl hs => exact SidorenkoConjecture.sidorenko_tree_subsingleton H G
  | inr hn =>
    let n : ℝ := Fintype.card W
    have hnpos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hv := ht.card_edgeFinset
    have he : 0 < H.edgeFinset.card := by
      have := Fintype.one_lt_card (α := V)
      omega
    have edge : homDensityFin (completeGraph (Fin 2)) G = mass G / n ^ 2 := by
      simpa only [mass, n] using SidorenkoConjecture.edgeDensity_eq_sum_degrees G
    rw [edge]
    by_cases h₀ : mass G = 0
    · rw [h₀, zero_div, zero_pow he.ne']
      rw [homDensityFin_def]
      positivity
    have hm : 0 < mass G :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Ne.symm h₀)
    obtain ⟨p, hp, _, marg, ent⟩ := law_tree G hm H ht
    have p₁ : ∑ f, p f = 1 := by
      simpa [law_sum G hm] using marg (Classical.arbitrary V) (fun _ => 1)
    have hh := entropy_le_log_card p hp p₁
    rw [ent] at hh
    have hπ := entropy_le_log_card (law G) (fun w => div_nonneg (Nat.cast_nonneg _) hm.le)
      (law_sum G hm)
    rw [law_entropy G hm] at hπ
    have : Nonempty (H →g G) := by
      by_contra! h
      simp at p₁
    have hcount : 0 < (Fintype.card (H →g G) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    change Real.log (mass G) - growth G ≤ Real.log n at hπ
    rw [homDensityFin_def, Nat.card_eq_fintype_card]
    apply (Real.log_le_log_iff (pow_pos (div_pos hm (pow_pos hnpos _)) _)
      (div_pos hcount (pow_pos hnpos _))).mp
    simp only [Real.log_pow, Real.log_div hm.ne' (pow_ne_zero _ hnpos.ne'),
      Real.log_div hcount.ne' (pow_ne_zero _ hnpos.ne'), Real.log_pow]
    have hv' : (H.edgeFinset.card : ℝ) + 1 = Fintype.card V := by exact_mod_cast hv
    have he' : (1 : ℝ) ≤ H.edgeFinset.card := by exact_mod_cast he
    rw [← hv'] at hh ⊢
    push_cast
    linarith only [hh, mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr hπ)]

end TreeEntropy
