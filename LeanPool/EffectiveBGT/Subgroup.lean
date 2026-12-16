/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Statement
/-! # Global subgroup consequences of local approximate-group structure -/

@[expose] public section
namespace BGT.Local
variable {G : Type} (L : Local G) {H : Set G}

theorem Product.cut {w : List G} {z} (h : L.Product w z) (l r : List G)
    (hw : w = l ++ r) : ∃ a b, L.Product l a ∧ L.Product r b ∧ L.mul a b z := by
  obtain ⟨v, e, s, rfl, m⟩ := h
  subst w
  refine ⟨v l, v r, ⟨v, e, s, rfl,?_⟩, ⟨v, e, s, rfl,?_⟩, m [] l r [] (by simp)⟩
  · intro a b c d h
    exact m a b c (d ++ r) (by rw [← List.append_assoc, h])
  · intro a b c d h
    exact m (l ++ a) b c d (by simp only [List.append_assoc] at h ⊢; rw [h])

theorem Product.nil {x} (h : L.Product [] x) : x = L.e := by
  obtain ⟨_, e, _, rfl, _⟩ := h
  exact e

theorem Product.single {x y} (h : L.Product [x] y) : y = x := by
  obtain ⟨_, _, s, rfl, _⟩ := h
  exact s x

theorem Product.unique {w : List G} {x y} (h : L.Product w x) (k : L.Product w y) :
    x = y := by
  induction w generalizing x y with
  | nil => exact (h.nil L).trans (k.nil L).symm
  | cons a w ih =>
    obtain ⟨b, c, hb, hc, hm⟩ := h.cut L [a] w rfl
    obtain ⟨d, e, kd, ke, km⟩ := k.cut L [a] w rfl
    rw [hb.single L, ih hc ke] at hm
    rw [kd.single L] at km
    exact L.unique hm km

/-- The two parameters separate the size of the square from subsequent
growth. The ordinary cover gives the diagonal choice. -/
structure Budget where
  /-- The initial real-valued covering budget. -/
  base : ℝ
  /-- The integral branching budget. -/
  rate : ℕ

noncomputable instance : Coe ℝ Budget := ⟨fun x => ⟨x, max 2 ⌈x⌉₊⟩⟩
/-- The ceiling of the initial covering budget, bounded below by two. -/
noncomputable def param (K : Budget) : ℕ := max 2 ⌈K.base⌉₊
/-- The branching budget truncated to the interval from one to the integral parameter. -/
noncomputable def branch (K : Budget) : ℕ := max 1 (min K.rate (param K))

theorem param_two (K : Budget) : 2 ≤ param K := le_max_left _ _
theorem param_pos (K : Budget) : 0 < param K := (by decide : 0 < 2).trans_le (param_two K)
theorem param_big (K : Budget) : 2 ≤ (param K : ℝ) := by exact_mod_cast param_two K
theorem branch_pos (K : Budget) : 0 < branch K := le_max_left 1 _
theorem branch_le (K : Budget) : branch K ≤ param K :=
  max_le (param_pos K) (min_le_right _ _)
theorem branch_real (x : ℝ) : branch x = param x := by
  change max 1 (min (param x) (param x)) = _
  rw [min_self, max_eq_right (param_pos x)]

/-- Only powers up to 58 have quantitative uses. -/
def multiplier (k b i : ℕ) :=
  if i = 0 then 1 else if i = 1 then k else if i ≤ 6 then k ^ 3 * b ^ 3
  else if i ≤ 23 then k ^ 5 * b ^ 18 else if i ≤ 57 then k ^ 6 * b ^ (i - 6) else k ^ i

/-- The covering bound for every local power in the specified range of levels. -/
def Profile (K : Budget) (A : Finset G) : Prop :=
  ∀ i : ℕ, i + 3 ≤ 200 → ∃ B : Finset G, L.power A (i + 1) ⊆ (B : Set G) ∧
    (B.card : ℝ) ≤ (multiplier (param K) (branch K) i : ℝ) * A.card

/-- The domain, symmetry, and quantitative cover assumptions used by the local construction. -/
def Covered (K : Budget) (A : Finset G) : Prop :=
  L.Symmetric A ∧ L.Domain A 200 ∧
    ((branch K = param K ∧ ∃ X : Finset G, (X : Set G) ⊆ L.power A 3 ∧
      (X.card : ℝ) ≤ K.base ∧ L.pair A A ⊆ L.pair X A) ∨ L.Profile K A)

theorem Approximate.covered {L : Local G} {K : ℝ} {A : Finset G}
    (h : L.Approximate K A) : L.Covered K A := by
  obtain ⟨s, d, X, _, sub, c, b⟩ := h
  exact ⟨s, d,.inl ⟨branch_real K, X, sub, c, b⟩⟩

/-- Every shorter product exists by padding the 200-letter word. -/
theorem shorter {A : Finset G} {K : Budget} (h : L.Covered K A)
    (w : List G) (len : w.length ≤ 200) (mem : ∀ x ∈ w, x ∈ A) :
    ∃ z, L.Product w z := by
  let r := List.replicate (200 - w.length) L.e
  obtain ⟨z, hz⟩ := h.2.1 (w ++ r) (by
    constructor
    · simp only [r, List.length_append, List.length_replicate]; omega
    · intro x hx
      rcases List.mem_append.mp hx with a | b
      · exact mem x a
      · rw [(List.mem_replicate.mp b).2]; exact h.1.1)
  obtain ⟨x, _, p, _, _⟩ := hz.cut L w r rfl
  exact ⟨x, p⟩

/-- The specified product when defined, with the identity returned outside the product domain. -/
noncomputable def total (x y : G) : G := by
  classical
  exact if h : ∃ z, L.mul x y z then h.choose else L.e

theorem total_eq {x y z : G} (h : L.mul x y z) : L.total x y = z := by
  unfold total
  rw [dite_eq_left (show ∃ z, L.mul x y z from ⟨z, h⟩)]
  exact L.unique (Exists.choose_spec _) h

/-- The right-associated word evaluation using the totalized product. -/
noncomputable def val (w : List G) := w.foldr L.total L.e

theorem val_mem (h : L.Subgroup H) (w : List G) (hw : ∀ x ∈ w, x ∈ H) :
    L.val w ∈ H := by
  induction w with
  | nil => exact h.1.1
  | cons a w ih =>
    obtain ⟨z, hz, m⟩ := h.2 a (hw a (by simp)) _ (ih fun x hx => hw x (by simp [hx]))
    change L.total a (L.val w) ∈ H
    rwa [L.total_eq m]

theorem val_split (h : L.Subgroup H) (a b : List G)
    (ha : ∀ x ∈ a, x ∈ H) (hb : ∀ x ∈ b, x ∈ H) :
    L.mul (L.val a) (L.val b) (L.val (a ++ b)) := by
  have binary : ∀ x ∈ H, ∀ y ∈ H, L.mul x y (L.total x y) := by
    intro x hx y hy
    obtain ⟨z, _, m⟩ := h.2 x hx y hy
    rwa [L.total_eq m]
  induction a with
  | nil => exact L.left _
  | cons x a ih =>
    have hx := ha x (by simp)
    have ht := fun y (hy : y ∈ a) => ha y (by simp [hy])
    have m := binary x hx _ (L.val_mem h a ht)
    have n := binary _ (L.val_mem h (x::a) ha) _ (L.val_mem h b hb)
    have p := binary x hx _ (L.val_mem h (a ++ b) (by
      intro y hy; exact (List.mem_append.mp hy).elim (ht y) (hb y)))
    have eq := L.assoc m (ih ht) n p
    rw [eq] at n
    exact n

theorem subgroup_product (h : L.Subgroup H) (w : List G) (hw : ∀ x ∈ w, x ∈ H) :
    L.Product w (L.val w) := by
  refine ⟨L.val, rfl, fun x => L.total_eq (L.right x), rfl,?_⟩
  intro a b c d eq
  subst w
  exact L.val_split h b c (fun x hx => hw x (by simp [hx])) (fun x hx => hw x (by simp [hx]))
end BGT.Local

namespace BGT.Local
variable {G : Type} (L : Local G) {H : Set G}

theorem closed (h : L.Subgroup H) {x y z} (hx : x ∈ H) (hy : y ∈ H)
    (m : L.mul x y z) : z ∈ H := by
  obtain ⟨a, ha, t⟩ := h.2 _ hx _ hy
  rwa [L.unique m t]

theorem undoLeft (h : L.Subgroup H) {x y z} (hx : x ∈ H) (hy : y ∈ H)
    (m : L.mul x y z) : L.mul (L.inv x) z y := by
  obtain ⟨a, _, t⟩ := h.2 _ (h.1.2 x hx) _ (L.closed h hx hy m)
  rwa [L.assoc (L.leftInv x) m (L.left y) t]

theorem undoRight (h : L.Subgroup H) {x y z} (hx : x ∈ H) (hy : y ∈ H)
    (m : L.mul x y z) : L.mul z (L.inv y) x := by
  obtain ⟨a, _, t⟩ := h.2 _ (L.closed h hx hy m) _ (h.1.2 y hy)
  rwa [← L.assoc m (L.rightInv y) t (L.right x)]

theorem subgroup_cancel (h : L.Subgroup H) : L.Cancellative H := by
  refine ⟨?_,?_,?_⟩
  · intro a ha b hb c hc z _ m n
    exact L.unique (L.undoLeft h ha hb m) (L.undoLeft h ha hc n)
  · intro a ha b hb c hc z _ m n
    exact L.unique (L.undoRight h hb ha m) (L.undoRight h hc ha n)
  · intro a ha b hb x hx y hy m n
    obtain ⟨t, _, p⟩ := h.2 _ hx _ hy
    have e := L.assoc (L.undoRight h ha hb m) n (L.rightInv a) p
    subst t
    exact Eq.symm <| L.unique (L.undoLeft h hx hy p) (L.right (L.inv x))

theorem subgroup_pair (h : L.Subgroup H) : L.pair H H = H := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, m⟩
    exact L.closed h hx hy m
  · intro hz; exact ⟨L.e, h.1.1, z, hz, L.left z⟩

/-- The local group structure on a one-element carrier. -/
def trivialLocal : Local Unit where
  e := ()
  inv := id
  mul := fun _ _ _ => True
  unique := by intros; rfl
  assoc := by intros; rfl
  left := by intros; trivial
  right := by intros; trivial
  leftInv := by intros; trivial
  rightInv := by intros; trivial

/-- The local quotient that identifies every element of the finite subgroup. -/
def collapse (A : Finset G) (h : L.Subgroup A) : L.QuotientData Unit where
  H := A
  V := A
  W := A
  groupH := h
  inW := Set.Subset.rfl
  inV := Set.Subset.rfl
  symV := h.1
  symW := h.1
  cancel := L.subgroup_cancel h
  normal := fun _ _ _ _ _ hz _ => hz
  six := by
    constructor
    · exact fun w hw => ⟨_, L.subgroup_product h w hw.2⟩
    · rintro z ⟨w, hw, m⟩
      rw [m.unique L (L.subgroup_product h w hw.2)]
      exact L.val_mem h w hw.2
  saturated := ⟨L.subgroup_pair h, L.subgroup_pair h⟩
  quotient := trivialLocal
  qcancel := by constructor <;> [skip; constructor] <;> intros <;> rfl
  π := fun _ => ()
  onto := fun _ => ⟨L.e, h.1.1, rfl⟩
  identity := rfl
  inverse := by intros; rfl
  fibers := fun x hx y hy => ⟨fun _ => h.2 x hx _ (h.1.2 y hy), fun _ => rfl⟩
  graph := fun _ _ _ => ⟨fun _ => ⟨L.e, h.1.1, L.e, h.1.1, L.e, h.1.1, rfl, rfl, rfl, L.left _⟩,
    fun _ => trivial⟩

theorem trivialProduct (w : List Unit) : trivialLocal.Product w () :=
  ⟨fun _ => (), rfl, fun _ => rfl, rfl, by intros; trivial⟩

theorem trivialNormal : trivialLocal.Normal {()} 0 0 1 := by
  refine ⟨le_rfl, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, ⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · exact fun _ _ => ⟨_, trivialProduct _⟩
  · intro z
    exact ⟨fun _ => ⟨[], fun i => Fin.elim0 i, trivialProduct _⟩, fun _ => by simp⟩
  · exact fun _ _ => trivialProduct _
  · exact fun i => Fin.elim0 i
  · intro n _
    exact ⟨_, trivialProduct _, fun m _ _ => funext fun i => Fin.elim0 i⟩
  · simp [volume]
  · simp [volume]

theorem subgroup_coset (A : Finset G) (h : L.Subgroup A) :
    CosetNormal L A 0 0 1 := by
  refine ⟨Unit, L.collapse A h, {()}, trivialNormal,?_⟩
  intro x
  exact ⟨fun hx => ⟨hx, by simp [collapse]⟩, fun hx => hx.1⟩

theorem one_subgroup {A : Finset G} (h : L.Approximate 1 A) : L.Subgroup A := by
  refine ⟨h.1,?_⟩
  intro a ha b hb
  obtain ⟨z, hz⟩ := L.shorter h.covered [a, b] (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨ha, hb⟩)
  obtain ⟨x, y, px, py, m⟩ := hz.cut L [a] [b] rfl
  rw [px.single L, py.single L] at m
  obtain ⟨X, s, _, size, cover⟩ := h.2.2
  obtain ⟨t, ht, u, hu, v⟩ := cover (show z ∈ L.pair A A from ⟨a, ha, b, hb, m⟩)
  have small : X.card ≤ 1 := Nat.cast_le (α := ℝ) |>.mp (by simpa using size)
  rw [Finset.card_le_one.mp small t ht L.e s.1] at v
  exact ⟨z, (L.unique v (L.left u)).symm ▸ hu, m⟩

theorem one_case (A : Finset G) (h : L.Approximate 1 A) :
    A.Nonempty ∧ (A : Set G) ⊆ L.power A 4 ∧
    (A.card : ℝ) ≤ 1 * A.card ∧ CosetNormal L A 0 0 1 := by
  have g := L.one_subgroup h
  refine ⟨⟨L.e, h.1.1⟩,?_, by simp, L.subgroup_coset A g⟩
  intro x hx
  have mem : ∀ a ∈ [x, L.e, L.e, L.e], a ∈ (A : Set G) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self, SetLike.mem_coe,
      forall_eq_or_imp, forall_eq]
    exact ⟨hx, h.1.1⟩
  refine ⟨[x, L.e, L.e, L.e], ⟨rfl, mem⟩,?_⟩
  have p := L.subgroup_product g _ mem
  simpa [val, L.total_eq (L.right L.e), L.total_eq (L.right x)] using p
end BGT.Local
