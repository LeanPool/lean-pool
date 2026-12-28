/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.JulExtB
public import LeanPool.MandelbrotLocalConnectivity.RayLD

/-!
# The cut: an invariant connected set at `y` fixes all rays at `y`

Let `F` be a map with a system of rays (`StarRot.Dyn`), `y` a fixed point of `F^n`, and `S` a
connected set in the filled Julia set, without `y` but with `y` in its closure, such that `F^n(S)
⊆ S` (for example an attracting
petal at a parabolic point). `S` lies in one gap of each finite set of rays at `y`, so the rays at
`y` have a linear order, which `F^n` keeps; since `F^n` is expanding on the angles, every ray at
`y` is fixed by `F^n`.

* `Cut r y S a b`: `S` lies in the arc from the ray `a` to the ray `b` at `y`;
* `Cut.uniq`, `cut_or`, `Cut.trans`: the linear order;
* `Cut.step`: `F` keeps the order;
* `cut_fixed`: **every ray that lands at `y` is fixed by `F^n`**. (No periodicity of the ray is
  assumed.)

The proof is written out in `notes-review/RaysLand-proof.md`, step 6.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.RayL
open MLC.StarRot MLC.HypJ

/-! ## 1. Angles modulo one -/

lemma fr_sub (a p q : ℝ) :
    (Int.fract (q - a) ≤ Int.fract (p - a) →
        Int.fract (p - q) = Int.fract (p - a) - Int.fract (q - a)) ∧
      (Int.fract (p - a) < Int.fract (q - a) →
        Int.fract (p - q) = Int.fract (p - a) - Int.fract (q - a) + 1) :=
  by
  have h1 := Int.fract_nonneg (p - a); have h2 := Int.fract_lt_one (p - a)
  have h3 := Int.fract_nonneg (q - a); have h4 := Int.fract_lt_one (q - a)
  have e1 := Int.floor_add_fract (p - a); have e2 := Int.floor_add_fract (q - a)
  constructor <;> intro h
  · rw [fr_congr (y := Int.fract (p - a) - Int.fract (q - a))
        ⟨⌊p - a⌋ - ⌊q - a⌋, by push_cast; linarith⟩]
    exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  · rw [fr_congr (y := Int.fract (p - a) - Int.fract (q - a) + 1)
        ⟨⌊p - a⌋ - ⌊q - a⌋ - 1, by push_cast; linarith⟩]
    exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩

lemma fr_self (a : ℝ) : Int.fract (a - a) = 0 := by rw [sub_self, Int.fract_zero]

/-- the arc from `b` to `a`, seen from `a` -/
lemma fr_out {a b β : ℝ} (h1 : 0 < Int.fract (β - b))
    (h2 : Int.fract (β - b) < Int.fract (a - b)) :
    0 < Int.fract (b - a) ∧ Int.fract (b - a) < Int.fract (β - a) :=
  by
  have e1 := fr_sub a β b; have e2 := fr_sub a a b
  rw [fr_self] at e2
  have h3 := Int.fract_nonneg (β - a); have h4 := Int.fract_nonneg (b - a)
  have h5 : 0 < Int.fract (b - a) := by
    by_contra! h
    have := e2.1 h; linarith
  refine ⟨h5, ?_⟩
  by_contra! h
  have h6 := e2.2 h5
  rcases h.lt_or_eq with h | h
  · have := e1.2 h; linarith
  · have := e1.1 h.ge; linarith

lemma fr_in {a b β : ℝ} (h1 : 0 < Int.fract (b - a))
    (h2 : Int.fract (b - a) < Int.fract (β - a)) :
    0 < Int.fract (β - b) ∧ Int.fract (β - b) < Int.fract (a - b) :=
  by
  have e1 := (fr_sub a β b).1 h2.le; have e2 := (fr_sub a a b).2 (by rwa [fr_self])
  rw [fr_self] at e2
  have h3 := Int.fract_lt_one (β - a)
  constructor <;> linarith

/-! ## 2. The arc that contains `S` -/

variable {r : ℝ → ℝ → ℂ} {K S : Set ℂ} {F : ℂ → ℂ} {g : ℂ → ℝ} {y : ℂ} {a b : ℝ}

/--
`S` lies in the arc from the ray `a` to the ray `b` at `y`: a connected set that misses the two
rays meets `S` and a ray with an angle in the arc.
-/
def Cut (r : ℝ → ℝ → ℂ) (y : ℂ) (S : Set ℂ) (a b : ℝ) : Prop :=
  ∃ C : Set ℂ,
    IsPreconnected C ∧
      C ⊆ (ry r y a ∪ ry r y b)ᶜ ∧
        (C ∩ S).Nonempty ∧
          ∃ α t,
            0 < t ∧
              r α t ∈ C ∧ 0 < Int.fract (α - a) ∧ Int.fract (α - a) < Int.fract (b - a)

/-- a connected set in the filled Julia set that accumulates at `y` -/
structure Pet (K : Set ℂ) (y : ℂ) (S : Set ℂ) : Prop where
  conn : IsPreconnected S
  sub : S ⊆ K
  notMem : y ∉ S
  cl : y ∈ closure S

lemma Cut.mono {S' : Set ℂ} (h : Cut r y S a b) (hS : S ⊆ S') : Cut r y S' a b := by
  obtain ⟨C, h1, h2, h3, h4⟩ := h
  exact ⟨C, h1, h2, h3.mono (inter_subset_inter_right _ hS), h4⟩

section
variable (X : Dyn r K F g)
include X

lemma r_fr (a α : ℝ) {t : ℝ} (ht : 0 < t) : r α t = r (a + Int.fract (α - a)) t := by
  have := X.add (a + Int.fract (α - a)) ⌊α - a⌋ ht
  rw [← this]; congr 1; have := Int.floor_add_fract (α - a); linarith

lemma ry_fr (a α : ℝ) : ry r y α = ry r y (a + Int.fract (α - a)) := by
  have := X.ry_add (y := y) (a + Int.fract (α - a)) ⌊α - a⌋
  rw [← this]; congr 1; have := Int.floor_add_fract (α - a); linarith

lemma ld_fr (a : ℝ) {α : ℝ} (h : Ld r α y) : Ld r (a + Int.fract (α - a)) y :=
  by
  have := X.ld_add (-⌊α - a⌋) h
  rwa [show α + ((-⌊α - a⌋ : ℤ) : ℝ) = a + Int.fract (α - a) by
      have := Int.floor_add_fract (α - a); push_cast; linarith] at
    this

/-- a ray that misses the ray `a` has another angle -/
lemma fr_pos {α t : ℝ} (ht : 0 < t) (h : r α t ∉ ry r y a) : 0 < Int.fract (α - a) := by
  refine lt_of_le_of_ne (Int.fract_nonneg _) fun e => h ?_
  rw [r_fr X a α ht, ← e, add_zero]; exact Or.inr ⟨t, ht, rfl⟩

/-- `StarRot.Ex.sep` with angles modulo one -/
lemma sepf (hJ : Fib.Janiszewski) (hy : y ∈ K) (ha : Ld r a y) (hb : Ld r b y)
    {α β s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') {C : Set ℂ} (hC : IsPreconnected C)
    (hd : C ⊆ (ry r y a ∪ ry r y b)ᶜ) (h1 : r α s ∈ C) (h2 : r β s' ∈ C)
    (hα : 0 < Int.fract (α - a)) (hα' : Int.fract (α - a) < Int.fract (b - a))
    (hβ : Int.fract (b - a) < Int.fract (β - a)) : False :=
  by
  rw [r_fr X a α hs] at h1; rw [r_fr X a β hs'] at h2; rw [ry_fr X a b] at hd
  exact
    X.sep hJ ha (ld_fr X a hb) (X.ray_ne hy) (by linarith)
      (by linarith [Int.fract_lt_one (b - a)]) (α := a + Int.fract (α - a)) (β :=
      a + Int.fract (β - a)) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith [Int.fract_lt_one (β - a)]⟩ hs hs' hC h1 h2 hd

lemma pet_ry (hS : Pet K y S) (a : ℝ) : ∀ z ∈ S, z ∉ ry r y a := by
  rintro z hz (rfl | ⟨t, ht, rfl⟩)
  exacts [hS.notMem hz, X.esc _ _ ht (hS.sub hz)]

/-- **Uniqueness**: `S` is not in both arcs. -/
theorem Cut.uniq (hJ : Fib.Janiszewski) (hy : y ∈ K) (hS : Pet K y S) (ha : Ld r a y)
    (hb : Ld r b y) (h : Cut r y S a b) (h' : Cut r y S b a) : False :=
  by
  obtain ⟨C, h1, h2, ⟨p, p1, p2⟩, α, t, ht, h3, h4, h5⟩ := h
  obtain ⟨C', h1', h2', ⟨p', p1', p2'⟩, α', t', ht', h3', h4', h5'⟩ := h'
  refine
    sepf X hJ hy ha hb ht ht' (C := (C ∪ S) ∪ C')
      ((h1.union p p1 p2 hS.conn).union p' (Or.inr p2') p1' h1') ?_ (Or.inl (Or.inl h3))
      (Or.inr h3') h4 h5 (fr_out h4' h5').2
  rintro z ((hz | hz) | hz)
  · exact h2 hz
  · rintro (h | h); exacts [pet_ry X hS _ z hz h, pet_ry X hS _ z hz h]
  · rw [union_comm]; exact h2' hz

/--
**Existence**: the component of `S` in the complement of finitely many rays at `y` contains points
of rays.
-/
theorem exists_comp (hsur : ∀ z ∉ K, ∃ θ t, 0 < t ∧ z = r θ t) (hS : Pet K y S) {Q : Set ℂ}
    (hQ : IsClosed Q) (hyQ : y ∈ Q) (hQr : ∀ z ∈ Q, z = y ∨ ∃ θ t, 0 < t ∧ z = r θ t) :
    ∃ C : Set ℂ, IsPreconnected C ∧ C ⊆ Qᶜ ∧ (C ∩ S).Nonempty ∧ ∃ α t, 0 < t ∧ r α t ∈ C :=
  by
  obtain ⟨s, hs⟩ : S.Nonempty := closure_nonempty_iff.1 ⟨y, hS.cl⟩
  have hsQ : s ∈ Qᶜ := fun h =>
    by
    rcases hQr s h with rfl | ⟨θ, t, ht, rfl⟩
    exacts [hS.notMem hs, X.esc _ _ ht (hS.sub hs)]
  set W := connectedComponentIn Qᶜ s with hW
  have hWQ : W ⊆ Qᶜ := connectedComponentIn_subset _ _
  have hsW : s ∈ W := mem_connectedComponentIn hsQ
  refine ⟨W, isPreconnected_connectedComponentIn, hWQ, ⟨s, hsW, hs⟩, ?_⟩
  by_contra! hcon
  have hWK : W ⊆ K := fun z hz => by
    by_contra h
    obtain ⟨θ, t, ht, rfl⟩ := hsur z h
    exact hcon θ t ht hz
  have hWo : IsOpen W := hQ.isOpen_compl.connectedComponentIn
  have h1 : closure W ⊆ {z | g z = 0} :=
    closure_minimal (fun z hz => X.gK z (hWK hz)) (isClosed_eq X.gc continuous_const)
  have h2 : ({ y }ᶜ : Set ℂ) ⊆ W :=
    by
    refine
      (isConnected_compl_singleton_of_one_lt_rank (by simp)
            y).isPreconnected.subset_of_closure_inter_subset
        hWo ⟨s, fun h => hS.notMem (h ▸ hs), hsW⟩ ?_
    rintro z ⟨hz, hzy⟩
    by_cases hzQ : z ∈ Q
    · rcases hQr z hzQ with rfl | ⟨θ, t, ht, rfl⟩
      · exact absurd rfl hzy
      · have h3 : g (r θ t) = 0 := h1 hz
        rw [X.gr _ _ ht] at h3; exact absurd h3 ht.ne'
    · have h3 : IsPreconnected (insert z W) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
          (insert_subset hz subset_closure)
      exact
        h3.subset_connectedComponentIn (mem_insert_of_mem _ hsW) (insert_subset hzQ hWQ)
          (mem_insert _ _)
  have h3 : r 0 1 ∈ W :=
    h2 fun h =>
      X.esc 0 1 one_pos
        (by
          have h4 := X.gr 0 1 one_pos
          have h5 : g y = 0 := h1 (closure_mono (fun z hz => ?_) hS.cl)
          · rw [h, h5] at h4; exact absurd h4 zero_ne_one
          · exact h2 fun e => hS.notMem (e ▸ hz))
  exact X.esc _ _ one_pos (hWK h3)

omit X in
lemma ry_or {θ : ℝ} : ∀ z ∈ ry r y θ, z = y ∨ ∃ θ t, 0 < t ∧ z = r θ t := by
  rintro z (h | ⟨t, ht, rfl⟩); exacts [Or.inl h, Or.inr ⟨θ, t, ht, rfl⟩]

/-- `S` is in one of the two arcs -/
theorem cut_or (hsur : ∀ z ∉ K, ∃ θ t, 0 < t ∧ z = r θ t) (hS : Pet K y S) (ha : Ld r a y)
    (hb : Ld r b y) (hab : 0 < Int.fract (b - a)) : Cut r y S a b ∨ Cut r y S b a :=
  by
  obtain ⟨C, h1, h2, h3, α, t, ht, h4⟩ :=
    exists_comp X hsur hS (Q := ry r y a ∪ ry r y b)
      ((X.ry_closed ha).union (X.ry_closed hb)) (Or.inl (Or.inl rfl))
      (by rintro z (h | h); exacts [ry_or z h, ry_or z h])
  have h5 := fr_pos X ht fun h => h2 h4 (Or.inl h)
  have h6 := fr_pos X ht fun h => h2 h4 (Or.inr h)
  rcases lt_trichotomy (Int.fract (α - a)) (Int.fract (b - a)) with h | h | h
  · exact Or.inl ⟨C, h1, h2, h3, α, t, ht, h4, h5, h⟩
  · have := (fr_sub a α b).1 h.ge; linarith
  · exact Or.inr ⟨C, h1, by rwa [union_comm], h3, α, t, ht, h4, fr_in hab h⟩

/--
**The order is transitive**, and it is the order of the angles. ("`q` before `p`" is `Cut r y S p
q`.)
-/
theorem Cut.trans (hJ : Fib.Janiszewski) (hsur : ∀ z ∉ K, ∃ θ t, 0 < t ∧ z = r θ t)
    (hy : y ∈ K) (hS : Pet K y S) {q₀ q₁ q₂ : ℝ} (l0 : Ld r q₀ y) (l1 : Ld r q₁ y)
    (l2 : Ld r q₂ y) (h : Cut r y S q₁ q₀) (h' : Cut r y S q₂ q₁) :
    Cut r y S q₂ q₀ ∧
      0 < Int.fract (q₁ - q₀) ∧ Int.fract (q₁ - q₀) < Int.fract (q₂ - q₀) :=
  by
  have u1 : 0 < Int.fract (q₁ - q₀) := by
    obtain ⟨-, -, -, -, α, t, -, -, h1, h2⟩ := h; exact (fr_out h1 h2).1
  have u2 : 0 < Int.fract (q₁ - q₂) := by
    obtain ⟨-, -, -, -, α, t, -, -, h1, h2⟩ := h';
    exact h1.trans h2
  obtain ⟨C, h1, h2, h3, α, t, ht, h4⟩ :=
    exists_comp X hsur hS (Q := (ry r y q₀ ∪ ry r y q₁) ∪ ry r y q₂)
      (((X.ry_closed l0).union (X.ry_closed l1)).union (X.ry_closed l2))
      (Or.inl (Or.inl (Or.inl rfl)))
      (by rintro z ((h | h) | h); exacts [ry_or z h, ry_or z h, ry_or z h])
  have v0 := fr_pos X ht fun h => h2 h4 (Or.inl (Or.inl h))
  have v1 := fr_pos X ht fun h => h2 h4 (Or.inl (Or.inr h))
  have v2 := fr_pos X ht fun h => h2 h4 (Or.inr h)
  have m01 : C ⊆ (ry r y q₀ ∪ ry r y q₁)ᶜ := fun z hz h => h2 hz (Or.inl h)
  have m12 : C ⊆ (ry r y q₁ ∪ ry r y q₂)ᶜ := fun z hz h =>
    h2 hz (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  have m20 : C ⊆ (ry r y q₂ ∪ ry r y q₀)ᶜ := fun z hz h =>
    h2 hz (h.elim Or.inr fun h => Or.inl (Or.inl h))
  have w1 : Int.fract (q₁ - q₀) < Int.fract (α - q₀) :=
    by
    by_contra! hc
    rcases hc.lt_or_eq with hc | hc
    · exact Cut.uniq X hJ hy hS l0 l1 ⟨C, h1, m01, h3, α, t, ht, h4, v0, hc⟩ h
    · have := (fr_sub q₀ α q₁).1 hc.ge; linarith
  have e1 := (fr_sub q₀ α q₁).1 w1.le
  have w2 : Int.fract (q₁ - q₀) < Int.fract (q₂ - q₀) :=
    by
    by_contra! hc
    rcases hc.lt_or_eq with hc | hc
    · have e2 := (fr_sub q₀ q₂ q₁).2 hc
      exact
        Cut.uniq X hJ hy hS l1 l2
          ⟨C, h1, m12, h3, α, t, ht, h4, v1, by
            rw [e1, e2]
            linarith [Int.fract_nonneg (q₂ - q₀), Int.fract_lt_one (α - q₀)]⟩
          h'
    · have := (fr_sub q₀ q₁ q₂).1 hc.le; linarith
  refine ⟨?_, u1, w2⟩
  have e2 := (fr_sub q₀ q₂ q₁).1 w2.le
  rcases lt_trichotomy (Int.fract (α - q₀)) (Int.fract (q₂ - q₀)) with hc | hc | hc
  · exact
      absurd h' fun h' =>
        Cut.uniq X hJ hy hS l1 l2
          ⟨C, h1, m12, h3, α, t, ht, h4, v1, by rw [e1, e2]; linarith⟩ h'
  · have := (fr_sub q₀ α q₂).1 hc.ge; linarith
  · exact ⟨C, h1, m20, h3, α, t, ht, h4, fr_in (u1.trans w2) hc⟩

/-! ## 3. The map keeps the order -/

lemma ry_image (θ : ℝ) : ∀ z ∈ ry r y θ, F z ∈ ry r (F y) (2 * θ) := by
  rintro z (h | ⟨t, ht, rfl⟩)
  · exact Or.inl (congrArg F h)
  · have ht' : 0 < t := ht
    exact Or.inr ⟨2 * t, mem_Ioi.2 (by positivity), (X.step θ t ht).symm⟩

lemma ry_pre (h2 : ∀ z w, F z = F w → z = w ∨ z = -w) (θ : ℝ) {z : ℂ}
    (h : F z ∈ ry r (F y) (2 * θ)) : z ∈ ry r y θ ∨ z ∈ ry r (-y) (θ + 1 / 2) :=
  by
  rcases h with h | ⟨t, ht, h⟩
  · exact (h2 z y h).imp Or.inl Or.inl
  · have ht' : 0 < t / 2 := half_pos ht
    have h3 := X.step θ (t / 2) ht'
    rw [mul_div_cancel₀ t two_ne_zero, h] at h3
    refine
      (h2 _ _ h3.symm).imp (fun e => Or.inr ⟨_, ht', e.symm⟩) fun e => Or.inr ⟨_, ht', ?_⟩
    show r (θ + 1 / 2) (t / 2) = z
    rw [X.neg _ _ ht', e]

/-- **One step of the map keeps the arc that contains `S`.** -/
theorem Cut.step (hJ : Fib.Janiszewski) (hsur : ∀ z ∉ K, ∃ θ t, 0 < t ∧ z = r θ t) (h2 : ∀ z w,
    F z = F w → z = w ∨ z = -w) (hFo : IsOpenMap F) (hFc : IsClosedMap F) (hy : y ∈ K) (h0 : y ≠ 0)
    (hS : Pet K y S) (hS' : Pet K (F y) (F '' S)) (ha : Ld r a y) (hb : Ld r b y)
        (h : Cut r y S a b) : Cut r (F y) (F '' S) (2 * a) (2 * b) := by
  have hne : y ≠ -y := fun h => h0 (by have h4 : (2 : ℂ) * y = 0 := by linear_combination h
                                       exact (mul_eq_zero.1 h4).resolve_left two_ne_zero)
  have hn := X.nK y hy
  have h' := h
  obtain ⟨C, c1, c2, ⟨p, p1, p2⟩, α, t, ht, c3, c4, c5⟩ := h
  set u := Int.fract (b - a) with hu
  have u1 : u < 1 := Int.fract_lt_one _
  have hur : u ≠ 1 / 2 := fun e => hne (tendsto_nhds_unique (ld_fr X a hb)
      (by rw [← hu, e]; exact X.ld_neg ha))
  -- the rays at `-y`
  have dis : ∀ θ θ', Ld r θ y → Ld r θ' y → ∀ z ∈ ry r (-y) (θ + 1 / 2), z ∉ ry r y θ' :=
      fun θ θ' h h' z hz hz' => disjoint_left.1 (X.ry_disj hy hn h' (X.ld_neg h) hne) hz' hz
  have dis2 : ∀ θ, Ld r θ y → ry r (-y) (θ + 1 / 2) ⊆ (ry r y a ∪ ry r y b)ᶜ := fun θ h z hz => by
      rintro (h' | h'); exacts [dis θ a h ha z hz h', dis θ b h hb z hz h']
  have fa : Int.fract (a + 1 / 2 - a) = 1 / 2 :=
    by rw [add_sub_cancel_left]; exact Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
  have dbl : ∀ x : ℝ, Int.fract (2 * x - 2 * a) = Int.fract (2 * Int.fract (x - a)) :=
      fun x => fr_congr ⟨2 * ⌊x - a⌋, by have := Int.floor_add_fract (x - a); push_cast; linarith⟩
  have hla := X.ld_step ha; have hlb := X.ld_step hb
  rcases lt_or_gt_of_ne hur with hc | hc
  · -- the short arc: take the image of `C`
    have fb : Int.fract (b + 1 / 2 - a) = u + 1 / 2 := by
      rw [fr_congr (y := u + 1 / 2) ⟨⌊b - a⌋, by have := Int.floor_add_fract (b - a); linarith⟩];
          exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    have miss : ∀ θ, Ld r θ y → u < Int.fract (θ + 1 / 2 - a) → ∀ z ∈ C, z ∉ ry r (-y) (θ + 1 / 2)
        := fun θ hθ hθ' z hz hz' =>
      sepf X hJ hy ha hb ht one_pos (C := C ∪ ry r (-y) (θ + 1 / 2)) (c1.union z hz hz' (X.ry_conn
          (X.ld_neg hθ))) (union_subset c2 (dis2 θ hθ)) (Or.inl c3) (Or.inr (Or.inr ⟨1,
          mem_Ioi.2 one_pos, rfl⟩)) c4 c5 hθ'
    refine ⟨F '' C, c1.image _ X.Pc.continuousOn, ?_, ⟨F p, mem_image_of_mem _ p1,
        mem_image_of_mem _ p2⟩, 2 * α, 2 * t, by positivity, ⟨_, c3, X.step α t ht⟩, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ (h | h)
      · rcases ry_pre X h2 a h with h | h
        exacts [c2 hz (Or.inl h), miss a ha (by rw [fa]; exact hc) z hz h]
      · rcases ry_pre X h2 b h with h | h
        exacts [c2 hz (Or.inr h), miss b hb (by rw [fb]; linarith) z hz h]
    · rw [dbl, dbl, ← hu, Int.fract_eq_self.2 (⟨by linarith, by linarith⟩ : 0 ≤ 2 * Int.fract (α -
        a) ∧ _), Int.fract_eq_self.2 (⟨by linarith, by linarith⟩ : 0 ≤ 2 * u ∧ _)]
      constructor <;> linarith
  · -- the long arc: exclude the image of the short one
    have e1 : Int.fract (2 * b - 2 * a) = 2 * u - 1 := by
      rw [dbl, ← hu, fr_congr (y := 2 * u - 1) ⟨1, by push_cast; ring⟩]; exact Int.fract_eq_self.2
          ⟨by linarith, by linarith⟩
    refine (cut_or X hsur hS' hla hlb (by rw [e1]; linarith)).resolve_right ?_
    rintro ⟨C', d1, d2, ⟨q, q1, q2⟩, α', t', ht', d3, d4, d5⟩
    have e2 : Int.fract (2 * a - 2 * b) = 2 - 2 * u := by
      have := (fr_sub (2 * a) (2 * a) (2 * b)).2 (by rw [fr_self, e1]; linarith)
      rw [this, fr_self, e1]; ring
    rw [e2] at d5
    set v := Int.fract (α' - 2 * b) with hv
    -- a point over the ray `α'`
    set β := b + v / 2 with hβ
    have ht2 : 0 < t' / 2 := by positivity
    have hFβ : F (r β (t' / 2)) = r α' t' := by
      rw [X.step _ _ ht2, r_fr X (2 * b) α' ht', ← hv]; congr 1
      · rw [hβ]; ring
      · ring
    have hβa : Int.fract (β - a) = u + v / 2 := by
      rw [fr_congr (y := u + v / 2) ⟨⌊b - a⌋, by
        have hfloor := Int.floor_add_fract (b - a)
        simp only [hβ]
        linarith⟩]
      exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    set Q := ry r y a ∪ ry r y b with hQ
    have hQc : IsClosed Q := (X.ry_closed ha).union (X.ry_closed hb)
    have hβQ : r β (t' / 2) ∈ Qᶜ := by
      have key : ∀ θ, 0 < Int.fract (β - θ) → r β (t' / 2) ∉ ry r y θ := by
        rintro θ h (h' | ⟨s, hs, h'⟩)
        · exact X.ray_ne hy _ _ ht2 h'
        · obtain ⟨-, k, hk⟩ := (X.inj _ _ _ _ hs ht2).1 h'
          rw [hk, add_sub_cancel_left, Int.fract_intCast] at h; exact lt_irrefl _ h
      rintro (h | h)
      · exact key a (by rw [hβa]; linarith) h
      · exact key b (by rw [(fr_sub a β b).1 (by rw [hβa]; linarith), hβa]; linarith) h
    set W := connectedComponentIn Qᶜ (r β (t' / 2)) with hW
    have hWQ : W ⊆ Qᶜ := connectedComponentIn_subset _ _
    have hWp : IsPreconnected W := isPreconnected_connectedComponentIn
    have hβW : r β (t' / 2) ∈ W := mem_connectedComponentIn hβQ
    have hWo : IsOpen W := hQc.isOpen_compl.connectedComponentIn
    have hWcl : ∀ z ∈ closure W, z ∉ Q → z ∈ W := fun z hz hzQ =>
      (hWp.subset_closure (subset_insert z W) (insert_subset hz
          subset_closure)).subset_connectedComponentIn (mem_insert_of_mem _ hβW) (insert_subset
          hzQ hWQ) (mem_insert _ _)
    -- `S` is in the image of `W`
    have h3 : C' ∪ F '' S ⊆ F '' W := by
      refine (d1.union q q1 q2 hS'.conn).subset_of_closure_inter_subset (hFo _ hWo) ⟨r α' t',
          Or.inl d3, _, hβW, hFβ⟩ ?_
      rintro z ⟨hz, hz'⟩
      obtain ⟨w, hw, rfl⟩ := hFc.closure_image_subset W hz
      refine ⟨w, hWcl w hw fun hwQ => ?_, rfl⟩
      have h4 : F w ∈ ry r (F y) (2 * b) ∪ ry r (F y) (2 * a) := hwQ.elim (fun h => Or.inr
          (ry_image X a w h)) fun h => Or.inl (ry_image X b w h)
      rcases hz' with h5 | h5
      · exact d2 h5 h4
      · rcases h4 with h4 | h4; exacts [pet_ry X hS' _ _ h5 h4, pet_ry X hS' _ _ h5 h4]
    have h4 : ∀ s ∈ S, -s ∈ W := fun s hs => by
      obtain ⟨w, hw, e⟩ := h3 (Or.inr ⟨s, hs, rfl⟩)
      rcases h2 _ _ e with rfl | rfl
      · refine absurd h' fun h' => Cut.uniq X hJ hy hS ha hb h' ⟨W, hWp, by rw [union_comm]; exact
          hWQ, ⟨w, hw, hs⟩, β, _, ht2, hβW, fr_in (by linarith) (by rw [hβa]; linarith)⟩
      · exact hw
    have h5 : -y ∈ closure W := map_mem_closure continuous_neg hS.cl h4
    have hyr : -y ∈ ry r (-y) (a + 1 / 2) := Or.inl rfl
    have h6 : -y ∈ W := hWcl _ h5 (dis2 a ha hyr)
    exact sepf X hJ hy ha hb one_pos ht2 (C := W ∪ ry r (-y) (a + 1 / 2)) (hWp.union _ h6 hyr
        (X.ry_conn (X.ld_neg ha))) (union_subset hWQ (dis2 a ha)) (α := a + 1 / 2)
        (Or.inr (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)) (Or.inl hβW)
      (by rw [fa]; norm_num) (by rw [fa]; exact hc) (by rw [hβa]; linarith)

/-! ## 4. The rays are fixed -/

/-- **An invariant connected set at `y` fixes all rays at `y`.** -/
theorem cut_fixed (hJ : Fib.Janiszewski) (hsur : ∀ z ∉ K, ∃ θ t, 0 < t ∧ z = r θ t) (h2 : ∀ z w,
    F z = F w → z = w ∨ z = -w) (hFo : IsOpenMap F) (hFc : IsClosedMap F) (hy : y ∈ K) {n : ℕ}
    (hn : 0 < n)
    (hfix : F^[n] y = y) (h0 : ∀ j, F^[j] y ≠ 0) (hS : Pet K y S) (hinv : F^[n] '' S ⊆ S) {θ : ℝ}
        (h : Ld r θ y) : ∃ k : ℤ, 2 ^ n * θ = θ + k := by
  -- the images of `S`
  have hSi : ∀ i ≤ n, Pet K (F^[i] y) (F^[i] '' S) := fun i hi =>
    { conn := hS.conn.image _ (X.Pc.iterate i).continuousOn
      sub := by rintro _ ⟨z, hz, rfl⟩; exact X.mem_iter (hS.sub hz) i
      notMem := by
        rintro ⟨z, hz, e⟩
        have e2 := congrArg F^[n - i] e
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hi,
            hfix] at e2
        exact hS.notMem (hinv ⟨z, hz, e2⟩)
      cl := map_mem_closure (X.Pc.iterate i) hS.cl fun z hz => mem_image_of_mem _ hz }
  have step : ∀ {a b : ℝ}, Ld r a y → Ld r b y → Cut r y S a b → Cut r y S (2 ^ n * a) (2 ^ n * b)
      := fun {a b} ha hb hc => by
    have key : ∀ i ≤ n, Cut r (F^[i] y) (F^[i] '' S) (2 ^ i * a) (2 ^ i * b) := fun i => by
      induction i with
      | zero => intro _; simpa using hc
      | succ i ih =>
        intro hi
        have e : F^[i + 1] '' S = F '' (F^[i] '' S) :=
          by rw [image_image]; exact image_congr fun z _ => Function.iterate_succ_apply' F i z
        have h3 := hSi (i + 1) hi
        rw [e, Function.iterate_succ_apply'] at h3
        have := Cut.step X hJ hsur h2 hFo hFc (X.mem_iter hy i) (h0 i) (hSi i (by omega))
            h3 (X.ld_iter ha i) (X.ld_iter hb i) (ih (by omega))
        rw [e, Function.iterate_succ_apply', pow_succ', mul_assoc, mul_assoc]; exact this
    have := key n le_rfl
    rw [hfix] at this; exact this.mono hinv
  -- the orbit of the ray
  let q : ℕ → ℝ := fun j => (2 ^ n) ^ j * θ
  have qs : ∀ j, q (j + 1) = 2 ^ n * q j := fun j => by simp only [q]; ring
  have q0 : q 0 = θ := by simp [q]
  have ql : ∀ j, Ld r (q j) y := fun j => by
    induction j with
    | zero => rwa [q0]
    | succ j ih => rw [qs]; have := X.ld_iter ih n; rwa [hfix] at this
  rcases (Int.fract_nonneg (q 1 - q 0)).eq_or_lt with h1 | h1
  · refine ⟨⌊q 1 - q 0⌋, ?_⟩
    have := Int.floor_add_fract (q 1 - q 0)
    rw [← h1, qs, q0] at this; rw [qs, q0]; linarith
  exfalso
  have nm := not_mono (Nat.one_lt_pow hn.ne' one_lt_two) θ
  push_cast at nm
  rcases cut_or X hsur hS (ql 0) (ql 1) h1 with hc | hc
  · -- decreasing
    have h3 : ∀ j, Cut r y S (q j) (q (j + 1)) := fun j => by
      induction j with
      | zero => exact hc
      | succ j ih => rw [qs j, qs (j + 1)]; exact step (ql _) (ql _) ih
    have h4 : ∀ j, Cut r y S (q 0) (q (j + 1)) := fun j => by
      induction j with
      | zero => exact hc
      | succ j ih => exact (Cut.trans X hJ hsur hy hS (ql _) (ql _) (ql _) (h3 (j + 1)) ih).1
    refine nm.2 fun i => ?_
    have h5 := (Cut.trans X hJ hsur hy hS (ql _) (ql _) (ql _) (h3 (i + 1)) (h4 i)).2
    have e : ∀ j, (2 ^ n) ^ j * θ - θ = q j - q 0 := fun j => by rw [q0]
    rw [e, e]
    exact (fr_out h5.1 h5.2).2
  · -- increasing
    have h3 : ∀ j, Cut r y S (q (j + 1)) (q j) := fun j => by
      induction j with
      | zero => exact hc
      | succ j ih => rw [qs j, qs (j + 1)]; exact step (ql _) (ql _) ih
    have h4 : ∀ j, Cut r y S (q (j + 1)) (q 0) := fun j => by
      induction j with
      | zero => exact hc
      | succ j ih => exact (Cut.trans X hJ hsur hy hS (ql _) (ql _) (ql _) ih (h3 (j + 1))).1
    refine nm.1 fun i => ?_
    have h5 := (Cut.trans X hJ hsur hy hS (ql _) (ql _) (ql _) (h4 i) (h3 (i + 1))).2
    have e : ∀ j, (2 ^ n) ^ j * θ - θ = q j - q 0 := fun j => by rw [q0]
    rw [e, e]
    exact h5.2

end

end MLC.RayL
