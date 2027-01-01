/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcB
public import LeanPool.MandelbrotLocalConnectivity.PbO

/-! # The word of a lift under `f`

`notes-review/AL-blueprint-B.md`, package T3.
* `run sg w s`: **the recursion.** The word of the lift of a curve of word `w`, if the lift starts
  in the half `s`; and the half where it ends. `run_mul`: it is a cocycle.
* `Half`, `halfE`: the plane without `K 0`, the ray `0` and the opposite ray has two halves,
  exchanged by `z ↦ -z`. Every other petal (without the common point) and every other ray is in
  one half. By a branch of the root outside `K 1 ∪ ray 1`.
* `liftW`: **the word of a lift.** -/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Nc
open MLC.StarRot MLC.Prim

noncomputable section

/-! ## 1. The recursion -/
section
variable {p q : ℕ}

/-- the letter `l` acts on pairs (word upstairs, half) -/
def pm (sg : Pt p q → Bool) (l : Pt p q) : FL p q × Bool → FL p q × Bool := fun x =>
  if l = 1 then (if x.2 then (x.1, false) else (x.1 * FreeGroup.of 0, true))
  else if x.2 = sg (l - 1) then (x.1 * FreeGroup.of (l - 1), x.2) else x
/-- The inverse of the signed crossing operation on words and sides. -/
def pmInv (sg : Pt p q → Bool) (l : Pt p q) : FL p q × Bool → FL p q × Bool := fun x =>
  if l = 1 then (if x.2 then (x.1 * (FreeGroup.of 0)⁻¹, false) else (x.1, true))
  else if x.2 = sg (l - 1) then (x.1 * (FreeGroup.of (l - 1))⁻¹, x.2) else x
/-- The signed crossing operation packaged as a permutation. -/
def pmE (sg : Pt p q → Bool) (l : Pt p q) : Equiv.Perm (FL p q × Bool)
    where
  toFun := pm sg l
  invFun := pmInv sg l
  left_inv := by rintro ⟨w, s⟩; by_cases h : l = 1 <;> cases s <;> cases hs : sg (l - 1)
      <;> simp [pm, pmInv, h, hs]
  right_inv := by
    rintro ⟨w, s⟩
    by_cases h : l = 1 <;> cases s <;> cases hs : sg (l - 1) <;> simp [pm, pmInv, h, hs]
/-- **the recursion**: the word and the final half of a lift that starts in the half `s` -/
def run (sg : Pt p q → Bool) (w : FL p q) (s : Bool) : FL p q × Bool :=
  (FreeGroup.lift (fun l => MulOpposite.op (pmE sg l)) w).unop (1, s)

@[simp] lemma run_one (sg : Pt p q → Bool) (s : Bool) : run sg 1 s = (1, s) := by simp [run]

/-- one letter more -/
lemma run_snoc (sg : Pt p q → Bool) (w : FL p q) (l : Pt p q) (s : Bool) :
    run sg (w * FreeGroup.of l) s = pm sg l (run sg w s) := by
  simp [run, map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, pmE]
end

/-! ## 2. The two halves -/
section
variable {c : ℂ} {p q : ℕ} [NeZero p] [NeZero q] {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ}

/--
the two halves of the plane off `K 0`, the ray `0` and its opposite. On the ray `st = false`, on
the opposite ray `st = true`: always the value of the negative side.
-/
structure Half (r : ℝ → ℝ → ℂ) (K : Pt p q → Set ℂ) (θ : Pt p q → ℝ) (st : ℂ → Bool)
    (sg sk : Pt p q → Bool) : Prop where
  loc : ∀ z ∉ K 0, ¬On r θ 0 z → ¬On r θ 0 (-z) → ∀ᶠ y in 𝓝 z, st y = st z
  neg : ∀ z ∉ K 0, st (-z) = !st z
  side : ∀ z, On r θ 0 z → st z = false ∧ ∀ᶠ y in 𝓝 z, (st y = true ↔ Pl r θ 0 y)
  ray : ∀ i ≠ 0, ∀ z, On r θ i z → st z = sg i
  petal : ∀ i ≠ 0, ∀ z ∈ K i, z ∉ K 0 → st z = sk i

omit [NeZero p] [NeZero q] in
/-- the side of a point near the ray `l` -/
lemma pl_near {F : Set ℂ} (E : Ex r F) {l : Pt p q} {x t : ℝ} (ht : 0 < t) {m : ℤ}
    (h : |x - (θ l + m)| < 1 / 2) : Pl r θ l (r x t) ↔ θ l + m < x :=
  by
  rw [pl_iff E ht]
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  constructor
  · rintro ⟨n, h3, h4⟩
    have h5 : (-1 : ℝ) < ((n + m : ℤ) : ℝ) := by push_cast; linarith
    have h6 : ((n + m : ℤ) : ℝ) < 1 := by push_cast; linarith
    have h7 : -1 < n + m := by exact_mod_cast h5
    have h8 : n + m < 1 := by exact_mod_cast h6
    have h9 : (n : ℝ) = -m := by exact_mod_cast (by omega : n = -m)
    linarith
  · exact fun h3 => ⟨-m, by push_cast; constructor <;> linarith⟩

lemma fz (z : ℂ) : f c (-z) = f c z := by simp [f]
lemma f_eq {z w : ℂ} (h : f c z = f c w) : z = w ∨ z = -w := by
  have h1 : (z - w) * (z + w) = 0 := by simp only [f] at h; linear_combination h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact Or.inl (sub_eq_zero.1 h2)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

namespace NestP
variable (N : NestP c r p q K a θ)
include N

lemma step (x : ℝ) {t : ℝ} (ht : 0 < t) : f c (r x t) = r (2 * x) (2 * t) := by
  obtain ⟨g, X⟩ := N.dyn; exact X.step x t ht
lemma rneg (x : ℝ) {t : ℝ} (ht : 0 < t) : r (x + 1 / 2) t = -r x t := by
  obtain ⟨g, X⟩ := N.dyn; exact X.neg x t ht
lemma fill_f {z : ℂ} (h : z ∈ fill c) : f c z ∈ fill c := by obtain ⟨g, X⟩ := N.dyn; exact X.PK z h
lemma fill_neg {z : ℂ} (h : z ∈ fill c) : -z ∈ fill c := by obtain ⟨g, X⟩ := N.dyn; exact X.nK z h
lemma off_fill {l : Pt p q} {z : ℂ} (h : On r θ l z) : z ∉ fill c := by
  obtain ⟨t, ht, rfl⟩ := h; exact N.ex.esc _ _ ht

/-- `f` maps the ray `m` to the ray `m + 1` -/
lemma on_f {m : Pt p q} {z : ℂ} (h : On r θ m z) : On r θ (m + 1) (f c z) := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨n, hn⟩ := N.dbl m
  rw [N.step _ ht]
  exact (on_iff N.ex (by positivity)).2 ⟨-n, by rw [hn]; push_cast; ring⟩

/-- the points over the ray `m + 1` -/
lemma on_pre {m : Pt p q} {z : ℂ} (h : On r θ (m + 1) (f c z)) : On r θ m z ∨ On r θ m (-z) := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨n, hn⟩ := N.dbl m
  have h1 : f c z = f c (r (θ m) (t / 2)) := by
    rw [e, N.step _ (by positivity), hn, N.ex.add _ _ ht]; congr 1; ring
  rcases f_eq h1 with h2 | h2
  · exact Or.inl ⟨t / 2, by positivity, h2⟩
  · exact Or.inr ⟨t / 2, by positivity, by rw [h2, neg_neg]⟩

/-- the sides of the rays correspond under `f` -/
lemma pl_f {m : Pt p q} {z : ℂ} (h : On r θ m z) :
    ∀ᶠ y in 𝓝 z, (Pl r θ (m + 1) (f c y) ↔ Pl r θ m y) :=
  by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨n, hn⟩ := N.dbl m
  filter_upwards [near N.ex ht (show (0 : ℝ) < 1 / 8 by norm_num)] with y
    ⟨x', t', h1, h2, h3⟩
  obtain ⟨h4, h5⟩ := abs_lt.1 h1
  rw [h3, N.step _ h2,
    pl_near N.ex h2 (m := 0) (by rw [abs_lt]; push_cast; constructor <;> linarith),
    pl_near N.ex (by positivity) (m := -n)
      (by rw [abs_lt]; push_cast; constructor <;> linarith)]
  push_cast; constructor <;> intro h <;> linarith

lemma pl_f' {m : Pt p q} {z : ℂ} (h : On r θ m (-z)) :
    ∀ᶠ y in 𝓝 z, (Pl r θ (m + 1) (f c y) ↔ Pl r θ m (-y)) :=
  by
  filter_upwards [(continuous_neg.tendsto z).eventually (N.pl_f h)] with y hy
  rwa [fz] at hy

/-- points over the petals -/
lemma pre_iff {i : Pt p q} {z : ℂ} : f c z ∈ K (i + 1) ↔ z ∈ K i ∨ -z ∈ K i :=
  Set.ext_iff.1 (N.pre i) z

/-- `K 1` with the ray `1` -/
lemma slit :
    IsClosed (K 1 ∪ ry r (a (fl (1 : Pt p q))) (θ 1)) ∧
      IsPreconnected (K 1 ∪ ry r (a (fl (1 : Pt p q))) (θ 1)) ∧
        ¬Bornology.IsBounded (K 1 ∪ ry r (a (fl (1 : Pt p q))) (θ 1)) ∧ c ∈ K 1 :=
  by
  refine
    ⟨(N.cpt 1).isClosed.union (N.closed 1),
      (N.conn 1).isPreconnected.union (a (fl (1 : Pt p q))) (N.mem 1) (Or.inl rfl)
        (N.ex.ry_conn (N.land 1)),
      fun h => ?_, ?_⟩
  · obtain ⟨T, hT⟩ := N.ex.inf _ h
    exact
      hT (θ 1) (max T 1) (le_max_left _ _) (lt_max_of_lt_right one_pos)
        (Or.inr (Or.inr ⟨max T 1, mem_Ioi.2 (lt_max_of_lt_right one_pos), rfl⟩))
  · have h1 : f c 0 ∈ K (0 + 1) := N.pre_iff.2 (Or.inl N.crit)
    simpa [f] using h1

/-- off `K 0` and the two rays `f` does not meet the slit -/
lemma off_slit {z : ℂ} :
    f c z ∉ K 1 ∪ ry r (a (fl (1 : Pt p q))) (θ 1) ↔
      z ∉ K 0 ∧ ¬On r θ 0 z ∧ ¬On r θ 0 (-z) :=
  by
  have e : (1 : Pt p q) = 0 + 1 := (zero_add 1).symm
  constructor
  · intro h
    refine
      ⟨fun h1 => h (Or.inl ?_), fun h1 => h (Or.inr (on_ry ?_)), fun h1 =>
        h (Or.inr (on_ry ?_))⟩
    · have := N.pre_iff.2 (Or.inl h1); rwa [zero_add] at this
    · have := N.on_f h1; rwa [zero_add] at this
    · have := N.on_f h1; rwa [zero_add, fz] at this
  · rintro ⟨h1, h2, h3⟩ h4
    have h5 : f c z ∉ K 1 := fun h => by
      rw [e] at h
      rcases N.pre_iff.1 h with h | h
      · exact h1 h
      · exact h1 (by simpa using N.sym _ h)
    rcases h4 with h4 | h4 | ⟨t, ht, h4⟩
    · exact h5 h4
    · exact h5 (by rw [h4]; exact N.mem 1)
    · have : On r θ (0 + 1) (f c z) := by rw [zero_add]; exact ⟨t, ht, h4.symm⟩
      rcases N.on_pre this with h | h
      · exact h2 h
      · exact h3 h

omit N [NeZero p] [NeZero q] in
/-- a function that is locally constant off the slit is constant on connected sets -/
lemma const_on {st : ℂ → Bool}
    (h : ∀ z ∉ K 0, ¬On r θ 0 z → ¬On r θ 0 (-z) → ∀ᶠ y in 𝓝 z, st y = st z) {S : Set ℂ}
    (hS : IsPreconnected S) (h1 : ∀ z ∈ S, z ∉ K 0 ∧ ¬On r θ 0 z ∧ ¬On r θ 0 (-z)) :
    ∃ b, ∀ z ∈ S, st z = b :=
  by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨true, by simp⟩
  have h2 : ContinuousOn st S := fun z hz =>
    by
    refine
      ContinuousAt.continuousWithinAt (continuousAt_const.congr (f := fun _ => st z) ?_)
    filter_upwards [h z (h1 z hz).1 (h1 z hz).2.1 (h1 z hz).2.2] with y hy using hy.symm
  exact
    ⟨st x, fun z hz =>
      (hS.image _ h2).subsingleton (Set.mem_image_of_mem _ hz) (Set.mem_image_of_mem _ hx)⟩

lemma both {z : ℂ} (h1 : On r θ 0 z) : ¬ On r θ 0 (-z) := fun h2 => by
  obtain ⟨t, ht, rfl⟩ := h1
  rw [← N.rneg _ ht, on_iff N.ex ht] at h2
  obtain ⟨n, hn⟩ := h2
  have h3 : (0 : ℝ) < n := by linarith
  have h4 : (n : ℝ) < 1 := by linarith
  have h5 : 0 < n := by exact_mod_cast h3
  have h6 : n < 1 := by exact_mod_cast h4
  omega

/-- **The two halves exist.** -/
theorem halfE : ∃ st sg sk, Half r K θ st sg sk := by
  classical
  obtain ⟨s1, s2, s3, s4⟩ := N.slit
  obtain ⟨L, l1, l2⟩ := Pb.log_off s1 s2 s3 (Or.inl s4)
  set F := K 1 ∪ ry r (a (fl (1 : Pt p q))) (θ 1)
  have fc : Continuous (f c) := by unfold f; fun_prop
  let s : ℂ → ℂ := fun z => exp (L (f c z) / 2)
  have hs : ∀ z, f c z ∉ F → s z = z ∨ s z = -z := fun z hz =>
    by
    have h1 : s z ^ 2 = z ^ 2 := by
      simp only [s]; rw [← Complex.exp_natCast_mul]
      rw [show ((2 : ℕ) : ℂ) * (L (f c z) / 2) = L (f c z) by push_cast; ring, l2 _ hz];
      simp [f]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 h1
  have h0 : ∀ z, f c z ∉ F → z ≠ 0 := fun z hz e =>
    hz (Or.inl (by rw [e]; simpa [f] using s4))
  let s0 : ℂ → Bool := fun z => decide (s z = z)
  have loc0 : ∀ z, f c z ∉ F → ∀ᶠ y in 𝓝 z, s0 y = s0 z := fun z hz =>
    by
    have h1 : ∀ᶠ y in 𝓝 z, f c y ∉ F :=
      fc.continuousAt.eventually (s1.isOpen_compl.mem_nhds hz)
    have h2 : ContinuousAt s z :=
      ((ContinuousAt.comp (g := L) (l1.continuousAt (s1.isOpen_compl.mem_nhds hz))
              fc.continuousAt).div_const
          2).cexp
    have hz0 := h0 z hz
    rcases hs z hz with h3 | h3
    · have h4 : ∀ᶠ y in 𝓝 z, s y ≠ -y :=
        by
        filter_upwards [(h2.add continuousAt_id).eventually_ne
            (show s z + id z ≠ 0 by rw [h3]; simpa using hz0)] with
          y hy h
        exact hy (by simp [h])
      filter_upwards [h1, h4] with y h5 h6
      simp only [s0, h3, (hs y h5).resolve_right h6]
    · have h4 : ∀ᶠ y in 𝓝 z, s y ≠ y :=
        by
        have hne : s z - id z ≠ 0 := by
          rw [h3]
          intro h
          simp only [id] at h
          exact hz0 (by linear_combination (-1 / 2 : ℂ) * h)
        filter_upwards [(h2.sub continuousAt_id).eventually_ne hne] with y hy h
        exact hy (by simp [h])
      filter_upwards [h4] with y h6
      have : s z ≠ z := by rw [h3]; exact fun h => hz0 (self_eq_neg.1 h.symm)
      simp only [s0, h6, this]
  have neg0 : ∀ z, f c z ∉ F → s0 (-z) = !s0 z := fun z hz =>
    by
    have h1 : s (-z) = s z := by simp only [s, fz]
    have hz0 := h0 z hz
    simp only [s0, h1]
    rcases hs z hz with h3 | h3
    · rw [h3]; simp [self_eq_neg, hz0]
    · rw [h3];
      simp [neg_eq_self, hz0]
        -- the arc of angles on the positive side
  have hA :
    IsPreconnected ((fun q : ℝ × ℝ => r q.1 q.2) '' (Ioo (θ 0) (θ 0 + 1 / 2) ×ˢ Ioi 0)) :=
    N.ex.pre (isPreconnected_Ioo.prod isPreconnected_Ioi)
      (prod_mono (subset_univ _) Subset.rfl)
  have hA' :
    ∀ z ∈ (fun q : ℝ × ℝ => r q.1 q.2) '' (Ioo (θ 0) (θ 0 + 1 / 2) ×ˢ Ioi 0),
      z ∉ K 0 ∧ ¬On r θ 0 z ∧ ¬On r θ 0 (-z) :=
    by
    rintro _ ⟨⟨x, t⟩, ⟨⟨h1, h2⟩, ht : 0 < t⟩, rfl⟩
    refine ⟨fun h => N.ex.esc _ _ ht (N.sub 0 h), fun h => ?_, fun h => ?_⟩
    · exact on_npl N.ex h ⟨x, t, ht, ⟨h1, h2⟩, rfl⟩
    · change On r θ 0 (-r x t) at h
      rw [← N.rneg _ ht, on_iff N.ex ht] at h
      obtain ⟨n, hn⟩ := h
      have h3 : (0 : ℝ) < n := by linarith
      have h4 : (n : ℝ) < 1 := by linarith
      have h5 : 0 < n := by exact_mod_cast h3
      have h6 : n < 1 := by exact_mod_cast h4
      omega
  obtain ⟨b, hb⟩ :=
    const_on (st := s0) (fun z h1 h2 h3 => loc0 z (N.off_slit.2 ⟨h1, h2, h3⟩)) hA hA'
  let st : ℂ → Bool := fun z =>
    if On r θ 0 z then false else if On r θ 0 (-z) then true else (s0 z == b)
  have st1 : ∀ z, ¬On r θ 0 z → ¬On r θ 0 (-z) → st z = (s0 z == b) := fun z h1 h2 => by
    simp only [st, h1, h2]; simp
  have loc : ∀ z ∉ K 0, ¬On r θ 0 z → ¬On r θ 0 (-z) → ∀ᶠ y in 𝓝 z, st y = st z :=
    fun z h1 h2 h3 => by
    have h4 := N.off_slit.2 ⟨h1, h2, h3⟩
    filter_upwards [loc0 z h4,
      fc.continuousAt.eventually (s1.isOpen_compl.mem_nhds h4)] with y h5 h6
    obtain ⟨-, h7, h8⟩ := N.off_slit.1 h6
    rw [st1 z h2 h3, st1 y h7 h8, h5]
  have arc : ∀ z, Pl r θ 0 z → st z = true := fun z ⟨x, t, ht, hx, e⟩ =>
    by
    have hz : z ∈ (fun q : ℝ × ℝ => r q.1 q.2) '' (Ioo (θ 0) (θ 0 + 1 / 2) ×ˢ Ioi 0) :=
      ⟨(x, t), ⟨hx, ht⟩, e.symm⟩
    rw [st1 z (hA' z hz).2.1 (hA' z hz).2.2, hb z hz]; simp
  have neg : ∀ z ∉ K 0, st (-z) = !st z := fun z h1 =>
    by
    by_cases h2 : On r θ 0 z
    · have h3 := N.both h2
      simp only [st, h2, h3, neg_neg]; simp
    · by_cases h3 : On r θ 0 (-z)
      · simp only [st, h2, h3]; simp
      · rw [st1 z h2 h3, st1 (-z) h3 (by rwa [neg_neg]), neg0 z (N.off_slit.2 ⟨h1, h2, h3⟩)]
        cases s0 z <;> cases b <;> rfl
  have ray : ∀ i, ∃ b, i ≠ 0 → ∀ z, On r θ i z → st z = b := fun i =>
    by
    by_cases hi : i = 0
    · exact ⟨true, fun h => absurd hi h⟩
    obtain ⟨b, hb⟩ :=
      const_on loc (S := r (θ i) '' Ioi 0) (isPreconnected_Ioi.image _ (N.ex.cray _))
        (by
          rintro _ ⟨t, ht, rfl⟩
          have h1 : On r θ i (r (θ i) t) := ⟨t, ht, rfl⟩
          refine
            ⟨fun h => N.off_fill h1 (N.sub 0 h), fun h => hi (N.on_inj h1 h), fun h =>
              hi ?_⟩
          have h2 := N.on_f h
          rw [fz] at h2
          exact add_right_cancel (N.on_inj (N.on_f h1) h2))
    exact ⟨b, fun _ z ⟨t, ht, e⟩ => hb z ⟨t, ht, e.symm⟩⟩
  have petal : ∀ i, ∃ b, i ≠ 0 → ∀ z ∈ K i, z ∉ K 0 → st z = b := fun i =>
    by
    by_cases hi : i = 0
    · exact ⟨true, fun h => absurd hi h⟩
    have h1 : IsPreconnected (K i \ K 0) :=
      by
      by_cases h : fl i = fl (0 : Pt p q)
      · have h2 : K i \ K 0 = K i \ {a (fl i)} := by
          rw [← N.touch i 0 hi h, sdiff_self_inter]
        rw [h2]; exact N.cut i
      · rw [(N.disj i 0 h).sdiff_eq_left]; exact (N.conn i).isPreconnected
    obtain ⟨b, hb⟩ :=
      const_on loc h1 fun z hz =>
        ⟨hz.2, fun h => N.off_fill h (N.sub i hz.1), fun h =>
          N.off_fill h (N.fill_neg (N.sub i hz.1))⟩
    exact ⟨b, fun _ z h2 h3 => hb z ⟨h2, h3⟩⟩
  choose sg hsg using ray
  choose sk hsk using petal
  refine ⟨st, sg, sk, loc, neg, ?_, hsg, hsk⟩
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨by have : On r θ 0 (r (θ 0) t) := ⟨t, ht, rfl⟩; simp only [st, this]; simp, ?_⟩
  filter_upwards [near N.ex ht (show (0 : ℝ) < 1 / 4 by norm_num)] with y
    ⟨x', t', h1, h2, h3⟩
  obtain ⟨h4, h5⟩ := abs_lt.1 h1
  refine ⟨fun h => ?_, arc y⟩
  rw [h3, pl_near N.ex h2 (m := 0) (by rw [abs_lt]; push_cast; constructor <;> linarith)]
  by_contra h6
  push_cast at h6
  rcases eq_or_lt_of_le (not_lt.1 h6) with h7 | h7
  · have h8 : On r θ 0 y := by rw [h3, on_iff N.ex h2]; exact ⟨0, by push_cast; linarith⟩
    simp only [st, h8] at h; simp at h
  · have h8 : st (-y) = true :=
      arc _ ⟨x' + 1 / 2, t', h2, ⟨by linarith, by linarith⟩, by rw [h3, N.rneg _ h2]⟩
    rw [neg y (by rw [h3]; exact fun h => N.ex.esc _ _ h2 (N.sub 0 h)), h] at h8
    simp at h8

/-! ## 3. The lift -/
variable {st : ℂ → Bool} {sg sk : Pt p q → Bool} (H : Half r K θ st sg sk) {γ : ℝ → ℂ}
  {W : ℝ → FL p q} {s : Bool}
include H

/-- the half and the recursion change in the same way -/
lemma half_step {S : Set ℝ} {x : ℝ} (hx : x ∈ S) (hc : ContinuousWithinAt γ S x)
    (hoff : γ x ∉ K 0) (hW : Rdr r θ (fun t => f c (γ t)) S W) :
    ∀ᶠ t in 𝓝[S] x, (st (γ t) = (run sg (W t) s).2 ↔ st (γ x) = (run sg (W x) s).2) :=
  by
  have h1 := (rdr_iff N.ex).1 hW x hx
  by_cases h2 : On r θ 1 (f c (γ x))
  · rw [show (1 : Pt p q) = 0 + 1 from (zero_add 1).symm] at h2
    have key :
      ∀ᶠ t in 𝓝[S] x,
        (run sg (W t) s).2 =
          (open Classical in
            if Pl r θ 1 (f c (γ t)) then !(run sg (W x) s).2 else (run sg (W x) s).2) :=
      by
      filter_upwards [h1] with t ht
      rw [ht.1 1 (by rwa [zero_add] at h2)]
      split_ifs
      · rw [run_snoc]; cases h : (run sg (W x) s).2 <;> simp [pm, h]
      · rfl
    rcases N.on_pre h2 with h3 | h3
    · filter_upwards [key, hc.eventually (N.pl_f h3), hc.eventually (H.side _ h3).2] with t
        h4 h5 h6
      rw [zero_add] at h5
      rw [h4, (H.side _ h3).1]
      by_cases h7 : Pl r θ 1 (f c (γ t))
      · rw [ite_eq_left h7, h6.2 (h5.1 h7)]; cases (run sg (W x) s).2 <;> simp
      · have h8 : st (γ t) = false := by rw [← Bool.not_eq_true, h6, ← h5]; exact h7
        rw [ite_eq_right h7, h8]
    · have h3' : st (γ x) = true := by have := H.neg _ hoff; rw [(H.side _ h3).1] at this; simpa
      using this.symm
      have h9 : ∀ᶠ t in 𝓝[S] x, γ t ∉ K 0 :=
        hc.eventually ((N.cpt 0).isClosed.isOpen_compl.mem_nhds hoff)
      filter_upwards [key, hc.eventually (N.pl_f' h3), hc.neg.eventually (H.side _ h3).2,
        h9] with t h4 h5 h6 h10
      rw [zero_add] at h5
      rw [h4, h3']
      rw [Pi.neg_apply, H.neg _ h10] at h6
      by_cases h7 : Pl r θ 1 (f c (γ t))
      · have h8 := h6.2 (h5.1 h7)
        rw [ite_eq_left h7, show st (γ t) = false by simpa using h8];
        cases (run sg (W x) s).2 <;> simp
      · have h8 : ¬(!st (γ t)) = true := by rw [h6, ← h5]; exact h7
        rw [ite_eq_right h7, show st (γ t) = true by simpa using h8]
  · have h3 : ∀ᶠ t in 𝓝[S] x, st (γ t) = st (γ x) :=
      hc.eventually
        (H.loc _ hoff (fun h => h2 (by simpa using N.on_f h)) fun h =>
          h2 (by simpa [fz] using N.on_f h))
    filter_upwards [h1, h3] with t h4 h5
    have h6 : (run sg (W t) s).2 = (run sg (W x) s).2 :=
      by
      by_cases ho : ∃ l, On r θ l (f c (γ x))
      · obtain ⟨l, hl⟩ := ho
        have hl1 : l ≠ 1 := fun e => h2 (e ▸ hl)
        rw [h4.1 l hl]; split_ifs
        · rw [run_snoc]; simp only [pm, hl1, ite_false]; split_ifs <;> rfl
        · rfl
      · push Not at ho; rw [h4.2 ho]
    rw [h5, h6]

open Classical in
/-- the first component is a reader of the lift, where the second one is the half -/
lemma read_step {S : Set ℝ} {x : ℝ} (hx : x ∈ S) (hc : ContinuousWithinAt γ S x)
    (hoff : γ x ∉ K 0) (hW : Rdr r θ (fun t => f c (γ t)) S W)
    (hP : st (γ x) = (run sg (W x) s).2) :
    ∃ g,
      ∀ᶠ y in 𝓝[S] x,
        (∀ l,
            On r θ l (γ x) →
              (run sg (W y) s).1 = if Pl r θ l (γ y) then g * FreeGroup.of l else g) ∧
          ((∀ l, ¬On r θ l (γ x)) → (run sg (W y) s).1 = g) :=
  by
  have h1 := (rdr_iff N.ex).1 hW x hx
  refine ⟨(run sg (W x) s).1, ?_⟩
  by_cases h2 : ∃ m, On r θ m (γ x)
  · obtain ⟨m, hm⟩ := h2
    filter_upwards [h1, hc.eventually (N.pl_f hm)] with y h3 h4
    refine ⟨fun l hl => ?_, fun h => absurd hm (h m)⟩
    obtain rfl := N.on_inj hm hl
    rw [h3.1 _ (N.on_f hm)]
    by_cases h5 : Pl r θ m (γ y)
    · rw [ite_eq_left h5, ite_eq_left (h4.2 h5), run_snoc]
      by_cases h6 : m = 0
      · subst h6
        rw [(H.side _ hm).1] at hP
        simp [pm, ← hP]
      · have h7 : m + 1 ≠ 1 := fun h => h6 (by simpa using h)
        rw [H.ray m h6 _ hm] at hP
        simp [pm, h6, ← hP]
    · rw [ite_eq_right h5, ite_eq_right fun h => h5 (h4.1 h)]
  · push Not at h2
    filter_upwards [h1] with y h3
    refine ⟨fun l hl => absurd hl (h2 l), fun _ => ?_⟩
    by_cases ho : ∃ l, On r θ l (f c (γ x))
    · obtain ⟨l, hl⟩ := ho
      have hl' := hl
      rw [show l = (l - 1) + 1 by ring] at hl'
      have h5 := (N.on_pre hl').resolve_left (h2 _)
      have h6 : st (γ x) = !st (-γ x) := by rw [H.neg _ hoff, Bool.not_not]
      rw [h3.1 l hl]; split_ifs
      · rw [run_snoc]
        by_cases h7 : l = 1
        · subst h7
          rw [show (1 : Pt p q) - 1 = 0 by ring] at h5
          rw [(H.side _ h5).1] at h6
          have h8 : (run sg (W x) s).2 = true := by rw [← hP, h6]; rfl
          simp [pm, h8]
        · rw [H.ray _ (sub_ne_zero.2 h7) _ h5] at h6
          have h8 : ¬ (run sg (W x) s).2 = sg (l - 1) := by rw [← hP, h6]; cases sg (l - 1) <;> simp
          simp [pm, h7, h8]
      · rfl
    · push Not at ho; rw [h3.2 ho]

/-- **The word of a lift.** `γ` joins two petals of `f⁻¹(C)` off `f⁻¹(C)`, `W` reads `f ∘ γ`, and
`γ` starts in the half `s`. -/
theorem liftW (hc : ContinuousOn γ (Icc 0 1)) (hoff : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ K 0)
    (h0 : γ 0 ∈ fill c) (h1 : γ 1 ∈ fill c) (hW : Rdr r θ (fun t => f c (γ t)) (Icc 0 1) W)
    (hW0 : W 0 = 1)
    (hs : ∀ᶠ t in 𝓝[>] 0, st (γ t) = s) : Rdr r θ γ (Icc 0 1) (fun t => (run sg (W t) s).1)
        ∧ ∀ᶠ t in 𝓝[<] 1, st (γ t) = (run sg (W 1) s).2 := by
  have h2 := (rdr_iff N.ex).1 hW
  -- near a point of the filled Julia set nothing changes
  have h3 : ∀ x ∈ Icc (0 : ℝ) 1, γ x ∈ fill c → ∀ᶠ t in 𝓝[Icc 0 1] x, W t = W x := fun x hx hf => by
    filter_upwards [h2 x hx] with t ht using ht.2 fun l hl => N.off_fill hl (N.fill_f hf)
  have hP : ∀ x ∈ Ioo (0 : ℝ) 1, st (γ x) = (run sg (W x) s).2 := by
    have k1 : ContinuousOn (fun t => decide (st (γ t) = (run sg (W t) s).2)) (Ioo 0 1) :=
        fun x hx => by
      have k2 := N.half_step H (s := s) hx ((hc.mono Ioo_subset_Icc_self) x hx) (hoff x hx)
          (hW.mono Ioo_subset_Icc_self)
      refine (continuousWithinAt_const (b := decide (st (γ x) = (run sg (W x)
          s).2))).congr_of_eventuallyEq ?_ rfl
      filter_upwards [k2] with t ht; simp only [ht]
    have k3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧ W t = 1 := by
      have : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT (one_pos)]; exact nhdsWithin_mono _ Ioo_subset_Icc_self
      filter_upwards [this (h3 0 ⟨le_rfl, zero_le_one⟩ h0), Ioo_mem_nhdsGT one_pos]
          with t h4 h5 using ⟨h5, h4.trans hW0⟩
    obtain ⟨t₀, k4, k5, k6⟩ := (hs.and k3).exists
    intro x hx
    have := (isPreconnected_Ioo.image _ k1).subsingleton (Set.mem_image_of_mem _ hx)
        (Set.mem_image_of_mem _ k5)
    simpa [k4, k6] using this
  refine ⟨fun x hx => ?_, ?_⟩
  · by_cases hx' : γ x ∈ fill c
    · refine ⟨(run sg (W x) s).1, ?_⟩
      filter_upwards [h3 x hx hx'] with t ht
      exact ⟨fun l hl => absurd hx' (N.off_fill hl), fun _ => by rw [ht]⟩
    · have hxo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 fun h => hx' (h ▸ h0),
        lt_of_le_of_ne hx.2 fun h => hx' (h ▸ h1)⟩
      exact N.read_step H hx (hc x hx) (hoff x hxo) hW (hP x hxo)
  · have : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc 0 1] 1 := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT (one_pos)]; exact nhdsWithin_mono _ Ioo_subset_Icc_self
    filter_upwards [this (h3 1 ⟨zero_le_one, le_rfl⟩ h1), Ioo_mem_nhdsLT one_pos] with t h4 h5
    rw [hP t h5, h4]
end NestP
end
end
end MLC.Nc
