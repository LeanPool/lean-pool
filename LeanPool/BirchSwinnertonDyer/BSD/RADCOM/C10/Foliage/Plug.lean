/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Foliage.Pane
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.AtomLaw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Sweep.Defs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.TenSheet
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Tag
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.Functor

/-! # Colors, shapes and plugs of foliage panes -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10.Foliage
open C09 Weaver Sheet

open scoped Classical in
/-- An injective encoding of hues into a sum of copies of `ℕ` and `Shade`. -/
def hueCode : Hue ↪ ℕ ⊕ Shade ⊕ ℕ ⊕ ℕ where
  toFun
    | .anc i => .inl i
    | .spr i => .inr (.inl i)
    | .ind i => .inr (.inr (.inl i))
    | .extra i => .inr (.inr (.inr i))
  inj' := by rintro (_|_|_|_) (_|_|_|_) h <;> cases h <;> rfl

open scoped Classical in
/-- An embedding of hue-index pairs and extra indices into the reals. -/
def palette : (Hue × ℕ) ⊕ ℕ ↪ ℝ := by
  have : Countable Hue := hueCode.injective.countable
  exact .trans ⟨_, (Countable.exists_injective_nat _).choose_spec⟩ (Infinite.natEmbedding ℝ)

open scoped Classical in
/-- The real number coding the hue `c` with subindex `k`. -/
def color (c : Hue) (k : ℕ) : ℝ := palette (.inl (c, k))

open scoped Classical in
lemma color_inj {c d k l} (h : color c k = color d l) : c = d ∧ k = l := by
  cases palette.injective h; exact ⟨rfl, rfl⟩

open scoped Classical in
/-- The embedding of the extra natural-number colors into the reals. -/
def extra : ℕ ↪ ℝ := .trans .inr palette

variable {W : Coh} [W.Core] {G : QGroup}
variable (L : Weaver W G) [L.Ready] (a : ℕ) (x : NW)

open scoped Classical in
/-- The set of subpositions used by a plug: only the first for individual plugs, all otherwise. -/
def slots : Plug → Finset (Fin x.n)
  | .ind .. => {⟨0, x.n_pos⟩}
  | _ => .univ

open scoped Classical in
/-- The width of a plug at `x`: one for ancillas, otherwise the stored width function. -/
def width : Plug → ℝ
  | .anc => 1
  | .ind w .. | .spr w .. => w x

open scoped Classical in
/-- The initial portion of length the `i`-th sweep length at `min r 1`. -/
def slice (r : ℝ) {n} (i : Fin n) : Portion :=
  initial (Sweep.length a (min r 1) i)

open scoped Classical in
@[simp] lemma slice_one {n} (i : Fin n) : slice a 1 i = initial 1 := by simp [slice]

open scoped Classical in
/-- The portion occupied by a plug at subposition `i`. -/
def shape : Plug → Fin x.n → Portion
  | .anc, _ => initial 1
  | .spr _ r, i => slice a r i
  | .ind _ l r, _ => ⟨l, r⟩

variable (c d e : Hue)

open scoped Classical in
/-- The tensor over the plug's slots of the corresponding panes. -/
def plug (p : Plug) :=
  (slots x p).ten fun i => L.pane (color c i) (width x p) (shape a x p i)

open scoped Classical in
/-- The tensor of move arrows between plugs `p` and `q` when `p.To q`, and the zero arrow otherwise.
-/
def go (p q : Plug) :=
  if p.To q then
    (slots x p).ten fun i =>
      L.move (color c i) (color d i) (width x p) (shape a x p i) (shape a x q i)
  else (plug L a x c p).zero (plug L a x d q)

variable {p q u : Plug}

open scoped Classical in
lemma slots_to (h : p.To q) : slots x p = slots x q := by cases h <;> rfl
open scoped Classical in
lemma width_to (h : p.To q) : width x p = width x q := by cases h <;> rfl

open scoped Classical in
lemma shape_to (h : p.To q) (i) : (shape a x q i).seg ⊆ (shape a x p i).seg := by
  cases h with
  | refl => exact le_rfl
  | ind h => exact h
  | spr hp h h' =>
    simp only [shape, slice, min_eq_left h', min_eq_left (h.trans h')]
    exact Set.Ico_subset_Ico_right (Sweep.length_mono a hp h i)

open scoped Classical in
lemma go_on (p q) : go L a x c d p q :ₒ plug L a x c p ⟶ plug L a x d q := by
  unfold go
  split
  · rename_i h
    unfold plug
    rw [slots_to x h, width_to x h]
    exact Arr.ten_on fun _ _ => L.move_on ..
  · constructor <;> simp

open scoped Classical in
lemma colors (p) : (plug L a x c p).Colors (Set.range (color c)) :=
  Ob.colors_ten fun _ _ =>
    (L.pane_colors ..).mono (Set.singleton_subset_iff.mpr ⟨_, rfl⟩)

open scoped Classical in
lemma apart (p q) (h : c ≠ d) :
    (plug L a x c p).Apart (plug L a x d q) := by
  apply (colors ..).apart (colors ..)
  apply Set.disjoint_left.mpr
  rintro _ ⟨_, rfl⟩ ⟨_, e⟩
  exact h (color_inj e.symm).1

open scoped Classical in
lemma apart_extra (p) (Y : W.N.Ob) (k) :
    (plug L a x c p).Apart (Y.tag (extra k)) := by
  apply (colors ..).apart (.tag _ (Set.mem_singleton _))
  apply Set.disjoint_left.mpr
  rintro _ ⟨_, rfl⟩ h
  cases palette.injective (Set.mem_singleton_iff.mp h)

open scoped Classical in
lemma plug_ind (w l r) :
    plug L a x c (.ind w l r) = L.pane (color c 0) (w x) ⟨l, r⟩ := by
  rw [plug, slots, Finset.ten_singleton]
  rfl

variable [L.Masked]

open scoped Classical in
lemma go_self (p) : go L a x c c p p = (plug L a x c p).id := by
  simp [go, plug, Plug.To.refl, Ob.id_ten, L.move_self]

open scoped Classical in
lemma go_epi (h : p.To q) : (go L a x c d p q).Epi := by
  rw [go, ite_eq_left h]
  exact Arr.epi_ten fun i _ => L.move_epi _ _ _ (shape_to a x h i)

open scoped Classical in
lemma go_comp (h : p.To q) (h' : q.To u) :
    go L a x d e q u ⊚ go L a x c d p q = go L a x c e p u := by
  rw [go, go, go, ite_eq_left h, ite_eq_left h', ite_eq_left (h.trans h'), slots_to x h,
      width_to x h,
    Arr.ten_comp_ten]
  · exact Finset.ten_congr rfl fun i _ =>
      L.move_comp _ _ _ _ (shape_to a x h i) (shape_to a x h' i)
  · exact fun _ _ => (L.move_on ..).tgt.trans (L.move_on ..).src.symm

open scoped Classical in
lemma go_natural (p q) :
    go L a x c d q q ⊚ go L a x c c p q = go L a x d d p q ⊚ go L a x c d p p := by
  by_cases h : p.To q
  · rw [go_comp _ _ _ _ _ _ h (.refl _), go_comp _ _ _ _ _ _ (.refl _) h]
  · have z (i) : go L a x i i p q = (plug L a x i p).zero (plug L a x i q) := ite_eq_right h
    rw [z c, z d, Arr.zero_comp, Arr.comp_zero,
      (go_on ..).src, (go_on ..).tgt]

open scoped Classical in
lemma rk_ten {ι} (s : Finset ι) (f : ι → W.N.Ob) :
    (s.ten f).rk = ∏ i ∈ s, (f i).rk := by
  let k : W.N.Ob →* ℝ := ⟨⟨Ob.rk, Ob.rk_one⟩, Ob.rk_mul⟩
  exact (Finset.map_ten k s f).trans (Finset.ten_eq_prod ..)

open scoped Classical in
lemma rk_anc : (plug L a x c .anc).rk = 1 := by
  simp [plug, width, shape, rk_ten, L.pane_rank, size_initial zero_le_one]

open scoped Classical in
lemma rk_spr_le (w r) : (plug L a x c (.spr w r)).rk ≤ 1 := by
  rw [plug, rk_ten]
  refine Finset.prod_le_one₀ (fun _ _ => Ob.rk_nonneg _) fun i _ => (L.pane_rank_le ..).trans ?_
  rw [shape, slice, size_initial (Sweep.length_pos ..).le]
  exact Sweep.length_le_one a (min_le_right ..) i

open scoped Classical in
lemma rk_spr {w : NW → ℝ} {r : ℝ} (hw : 1 ≤ w) (hp : 0 < r) (hr : r ≤ 1) :
    (plug L a x c (.spr w r)).rk = r ^ a := by
  rw [plug, rk_ten, ← Sweep.prod_length a x.n_pos hp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [width, shape, slice, min_eq_left hr, L.pane_rank, size_initial (Sweep.length_pos ..).le]
  exact min_eq_left (le_max_of_le_left ((Sweep.length_le_one a hr i).trans (hw x)))

open scoped Classical in
lemma rk_ind_le (w l r) : (plug L a x c (.ind w l r)).rk ≤ max (r - l) 0 := by
  rw [plug_ind]
  exact L.pane_rank_le ..

open scoped Classical in
lemma rk_ind {w : NW → ℝ} {l r : ℝ} (hl : l ≤ r) (hw : ∀ y, r - l ≤ w y) :
    (plug L a x c (.ind w l r)).rk = r - l := by
  rw [plug_ind, L.pane_rank]
  simp only [Portion.size, max_eq_left (sub_nonneg.mpr hl)]
  exact min_eq_left (le_max_of_le_left (hw _))

open scoped Classical in
omit [L.Masked] in
lemma go_ind (w) {l r l' r' : ℝ} (h : Set.Ico l' r' ⊆ Set.Ico l r) :
    go L a x c d (.ind w l r) (.ind w l' r') =
      L.move (color c 0) (color d 0) (w x) ⟨l, r⟩ ⟨l', r'⟩ := by
  rw [go, ite_eq_left (Plug.To.ind h), slots, Finset.ten_singleton]
  rfl

end OAI.NumberTheory.BSD.RADCOM.C10.Foliage
