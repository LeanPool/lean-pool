/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RelativeVolume

/-! Detecting all integral characters on a short-generated subgroup
with few elements. The base of the product code is a whole ball section. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] {H K : Subgroup G} {x y : G}

open Classical in
/-- Evaluate the character on subgroup elements and return zero elsewhere. -/
def read (f : Characters H) (x : G) : ℤ :=
  if h : x ∈ H then Characters.val f ⟨x, h⟩ else 0

open Classical in
theorem read_def (f : Characters H) (h : x ∈ H) :
    read f x = Characters.val f ⟨x, h⟩ := dite_eq_left h

open Classical in
theorem read_mul (f : Characters H) (hx : x ∈ H) (hy : y ∈ H) :
    read f (x * y) = read f x + read f y := by
  rw [read_def f (H.mul_mem hx hy), read_def f hx, read_def f hy]
  exact Characters.mul f ⟨x, hx⟩ ⟨y, hy⟩

open Classical in
theorem read_pow (f : Characters H) (hx : x ∈ H) (n : ℕ) :
    read f (x ^ n) = n * read f x := by
  rw [read_def f (H.pow_mem hx n), read_def f hx]
  exact Characters.pow f ⟨x, hx⟩ n

open Classical in
/-- The condition that the indicated subgroup evaluations distinguish all characters. -/
def Enough (H K : Subgroup G) : Prop :=
  ∀ f : Characters H, (∀ x ∈ K, read f x = 0) → f = 0

open Classical in
theorem vanished {F : Finset G} (sub : gen F ≤ H) (f : Characters H)
    (test : ∀ x ∈ F, read f x = 0) : ∀ x ∈ gen F, read f x = 0 := by
  let a : H →* Multiplicative ℤ := AddMonoidHom.toMultiplicative f
  have t : gen F ≤ a.ker.map H.subtype := by
    refine gen_le.mpr ?_
    intro x hx
    refine ⟨⟨x, sub (letter hx)⟩,?_, rfl⟩
    exact (read_def f (sub (letter hx))).symm.trans (test _ hx)
  intro x hx
  obtain ⟨z, hz, rfl⟩ := t hx
  exact (read_def f z.property).trans hz

open Classical in
theorem Enough.rfl (H : Subgroup G) : Enough H H := by
  intro f hf
  apply Characters.ext
  intro x
  exact (read_def f x.property).symm.trans (hf _ x.property)

open Classical in
theorem Enough.mono (a : Enough H K) {D : Subgroup G} (sub : K ≤ D) : Enough H D :=
  fun f h => a f fun _ hx => h _ (sub hx)

variable [DecidableEq G] {S T W C F : Finset G} {u L k : ℕ}

open Classical in
theorem Enough.powers (a : Enough H (gen F)) (sub : gen F ≤ H) (n : ℕ) (np : 0 < n) :
    Enough H (gen (F.image fun x => x ^ n)) := by
  intro f test
  apply a f
  apply vanished sub
  intro x hx
  have e := test _ (letter (mem_image_of_mem (fun x => x ^ n) hx))
  rw [read_pow f (sub (letter hx))] at e
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

open Classical in
omit [DecidableEq G] in
theorem extreme (w : Alphabet W) (genW : gen W = H) (f : Characters H) (ne : f ≠ 0) :
    ∃ y ∈ W, 0 < |read f y| ∧ ∀ z ∈ W, |read f z| ≤ |read f y| := by
  obtain ⟨y, hy, a⟩ := exists_max_image W (fun x => |read f x|) ⟨1, w.unit⟩
  refine ⟨y, hy,?_, a⟩
  by_contra! h
  apply ne
  exact ((Enough.rfl H).mono genW.ge) f
    (vanished genW.le f (fun x hx => abs_nonpos_iff.mp ((a x hx).trans h)))

open Classical in
theorem spaced {a b c : ℤ} {i j : ℕ} (p : 0 < |a|) (h : |b| ≤ |a|) (k : |c| ≤ |a|)
    (eq : (↑(3 * i : ℕ) : ℤ) * a + b = (↑(3 * j : ℕ) : ℤ) * a + c) : i = j := by
  have t : 3 * ((i : ℤ) - (j : ℤ)) * a = c - b := by push_cast at eq; linarith
  have bd := (abs_sub c b).trans (add_le_add k h)
  rw [← t, abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 3)] at bd
  by_contra hne
  have z : 1 ≤ |(i : ℤ) - (j : ℤ)| := by
    have d : 0 < |(i : ℤ) - (j : ℤ)| := abs_pos.mpr (sub_ne_zero.mpr (by omega))
    omega
  nlinarith [mul_le_mul_of_nonneg_right z p.le]

open Classical in
/-- Prefix words using a selected alphabet F, padded by W on the right. -/
def Prefixes (S W F : Finset G) (L k : ℕ) : Prop :=
  ∃ A ⊆ S ^ (3 * L ^ 2 * k + L), A.card = L ^ k * W.card ∧
    ∀ a ∈ A, ∃ t ∈ gen F, ∃ z ∈ W, a = t * z

open Classical in
theorem Prefixes.start (sub : W ⊆ S ^ L) : Prefixes S W ∅ L 0 :=
  ⟨W, by simpa, by simp, fun x hx => ⟨1, (gen _).one_mem, _, hx, (one_mul x).symm⟩⟩

open Classical in
theorem Prefixes.step (b : Prefixes S W F L k) (s : Alphabet S) (sub : W ⊆ S ^ L)
    (w : Alphabet W) (fs : F ⊆ W) (neq : ¬Enough (gen W) (gen F)) :
    ∃ y ∈ W, Prefixes S W (insert y F) L (k + 1) := by
  unfold Enough at neq
  push Not at neq
  obtain ⟨f, zero, nz⟩ := neq
  obtain ⟨y, hy, pos, bd⟩ := extreme w rfl f nz
  obtain ⟨A, as, sz, form⟩ := b
  let R := (univ : Finset (Fin L)) ×ˢ A
  let d := fun v : Fin L × G => y ^ (3 * v.1.val) * v.2
  have value (i : Fin L) (x : G) (hx : x ∈ A) :
      ∃ z ∈ W, read f (d (i, x)) = (↑(3 * i.val : ℕ) : ℤ) * read f y + read f z := by
    obtain ⟨t, ht, z, hz, rfl⟩ := form x hx
    have inc := gen_mono fs ht
    refine ⟨z, hz,?_⟩
    change read f (y ^ (3 * i.val) * (t * z)) = _
    rw [read_mul f ((gen W).pow_mem (letter hy) _) ((gen W).mul_mem inc (letter hz)),
      read_pow f (letter hy), read_mul f inc (letter hz), zero _ ht, zero_add]
  have inj : Set.InjOn d R := by
    rintro ⟨i, x⟩ h₁ ⟨j, z⟩ h₂ e
    obtain ⟨a, ha, da⟩ := value i x (mem_product.mp h₁).2
    obtain ⟨c, hc, dc⟩ := value j z (mem_product.mp h₂).2
    have ij : i = j := Fin.ext (spaced pos (bd _ ha) (bd _ hc)
      (da.symm.trans ((congrArg (read f) e).trans dc)))
    subst j
    exact Prod.ext rfl (mul_left_cancel e)
  refine ⟨y, hy, R.image d,?_,?_,?_⟩
  · intro a ha
    obtain ⟨⟨i, x⟩, hx, rfl⟩ := mem_image.mp ha
    have r : L * (3 * i.val) ≤ 3 * L ^ 2 :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 i.isLt.le)).trans_eq (by ring)
    rw [Nat.mul_succ, add_right_comm, add_comm]
    exact mem_power (s.pad (repeated (sub hy) _) r) (as (mem_product.mp hx).2)
  · rw [card_image_of_injOn inj, card_product, card_univ, Fintype.card_fin, sz, pow_succ',
      mul_assoc]
  intro a ha
  obtain ⟨⟨i, x⟩, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨t, ht, z, hz, rfl⟩ := form x (mem_product.mp hx).2
  let E := gen (insert y F)
  refine ⟨_, E.mul_mem (E.pow_mem (letter (mem_insert_self _ _)) (3 * i.val))
    (gen_mono (subset_insert _ _) ht), z, hz,?_⟩
  exact (mul_assoc _ _ _).symm

open Classical in
theorem select_or_prefix (s : Alphabet S) (sub : W ⊆ S ^ L) (w : Alphabet W) (n : ℕ) :
    (∃ F ⊆ W, F.card < n ∧ Enough (gen W) (gen F)) ∨
      ∃ F ⊆ W, F.card ≤ n ∧ Prefixes S W F L n := by
  induction n with
  | zero => exact Or.inr ⟨∅, empty_subset _, by simp, Prefixes.start sub⟩
  | succ n ih =>
    obtain ⟨F, fs, hi, e⟩|⟨F, fs, hi, p⟩ := ih
    · exact Or.inl ⟨F, fs, by omega, e⟩
    by_cases eq : Enough (gen W) (gen F)
    · exact Or.inl ⟨F, fs, by omega, eq⟩
    obtain ⟨y, hy, b⟩ := p.step s sub w fs eq
    exact Or.inr ⟨insert y F, insert_subset hy fs, (card_insert_le _ _).trans
      (Nat.add_le_add_right hi 1), b⟩


open Classical in
theorem Relative.detect (vol : Relative S u L) (h : Scale u L) (s : Alphabet S)
    (ts : T ⊆ S ^ L) :
    ∃ F ⊆ S ^ L, gen F ≤ gen T ∧ F.card ≤ u ∧ Enough (gen T) (gen F) := by
  let W := sectionBall S (gen T) L
  have w : Alphabet W := section_alpha s _ _
  have sub : W ⊆ S ^ L := filter_subset _ _
  have eq : gen W = gen T := section_gen s ts le_rfl
  rcases select_or_prefix s sub w (u + 1) with ⟨F, fs, sz, a⟩|⟨F, fs, _, A, inc, size, form⟩
  · rw [← eq]
    exact ⟨F, fs.trans sub, gen_mono fs, by omega, a⟩
  have bound : 3 * L ^ 2 * (u + 1) + L ≤ L ^ relativeSectionExponent := by
    have big := h.large
    have lt : 3 * (u + 1) + 1 ≤ L ^ 2 := by nlinarith [h.ul]
    have p : L ≤ L ^ 2 := Nat.le_self_pow (by decide) _
    calc
      _ ≤ L ^ 2 * (3 * (u + 1) + 1) := by linarith only [p]
      _ ≤ L ^ 2 * L ^ 2 := Nat.mul_le_mul_left _ lt
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right h.lp (by decide)
  have ss : A ⊆ sectionBall S (gen T) (3 * L ^ 2 * (u + 1) + L) := by
    intro x hx
    obtain ⟨t, ht, z, hz, rfl⟩ := form x hx
    exact section_spec.mpr ⟨inc hx, (gen T).mul_mem
      (by rw [← eq]; exact gen_mono fs ht) (section_spec.mp hz).2⟩
  have bad : A.card ≤ L ^ u * W.card :=
    (card_le_card ss).trans (vol.sections h s _ bound (scale_two h))
  rw [size] at bad
  exact False.elim ((Nat.pow_lt_pow_right (by have := scale_two h; omega : 1 < L)
    (Nat.lt_succ_self u)).not_ge (Nat.le_of_mul_le_mul_right bad (card_pos.mpr ⟨1, w.unit⟩)))

end BGT.Gap
