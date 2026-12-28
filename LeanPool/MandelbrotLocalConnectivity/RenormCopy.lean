/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PrimModel

/-! # Renormalizations with disjoint small filled Julia sets [Jas26a, Remark 5.2]

`renormCopy` proves `HC.RenormCopy` from two accepted statements: `RenormAny` (the parameters with
a renormalization of period `p` and class `y` are the points of the
copies of period `p`) and `SatTouch` (prime satellites). The step from them to primitivity is the
argument of Remark 5.2. -/

@[expose] public section

open Set Filter Topology Metric

namespace MLC.Primitive
open HC Prim

variable {T : TuningData} {𝒦 : List T.P → M → Set ℂ}

/--
A parameter `c` with an admissible pair whose return has class `y` is the point `τ'(y)` of a copy
of period `p`, and the filled Julia set of the return is the small one; at the root of a
satellite copy there is no such quadratic-like return. ACCEPTED: [Lyu99, Sections 5.1, 5.2],
[DL26, 2.2.4], [McM94, Theorem 7.1]. Primitivity is not asserted.
-/
def RenormAny (T : TuningData) (𝒦 : List T.P → M → Set ℂ) : Prop :=
  ∀ (p : ℕ) (c : ℂ) (E V : Set ℂ) (y : M),
    3 ≤ p →
      Adm p c E V →
        Cls y ((f c)^[p]) E →
          ∃ w i,
            per T w i = p ∧
              c = pt T w i y ∧
                (T.satellite i → (y : ℂ) ≠ 1 / 4 ∧ Kf ((f c)^[p]) E = 𝒦 (w ++ [i]) y)

/--
**Prime satellites**: in the copy of a satellite of the main cardioid, off its root, the small
filled Julia sets are not pairwise disjoint; they meet at the `α`-fixed point.
PROVED where used (`Tn.Sys.touch`) [Sch99, Section 2], [McM94, Section 7]. -/
def SatTouch (T : TuningData) (𝒦 : List T.P → M → Set ℂ) : Prop :=
  ∀ i,
    T.satellite i →
      ∀ x : M,
        (x : ℂ) ≠ 1 / 4 →
          ∃ s < T.period i,
            ∃ t < T.period i,
              s ≠ t ∧
                ¬Disjoint ((f (T.τ i x : M))^[s] '' 𝒦 [i] x)
                    ((f (T.τ i x : M))^[t] '' 𝒦 [i] x)

/--
the small filled Julia sets of a copy whose last letter is satellite are not pairwise disjoint
-/
theorem touch_copy [T.Quarter] (S : SmallJuliaSets T 𝒦) (hS : SatTouch T 𝒦) {w : List T.P}
    {i : T.P} (hi : T.satellite i) {x : M} (hx : (x : ℂ) ≠ 1 / 4) :
    ∃ s < per T w i,
      ∃ t < per T w i,
        s ≠ t ∧
          ¬Disjoint ((f (pt T w i x))^[s] '' 𝒦 (w ++ [i]) x)
              ((f (pt T w i x))^[t] '' 𝒦 (w ++ [i]) x) :=
  by
  have hq := T.one_le_wordPeriod w
  have hper : per T w i = T.wordPeriod w * T.period i := wordPeriod_snoc w i
  have hpt : pt T w i x = (T.comp w (T.τ i x) : M) := congrArg Subtype.val (comp_snoc w i x)
  have o1 : OffRoot T (w ++ [i]) x := .inr (.inl hx)
  have o2 : OffRoot T w (T.τ i x) := .inr (.inl (T.quarter_notMem i x))
  have o3 : OffRoot T [i] x := .inr (.inl hx)
  obtain ⟨h, h1, h2, h3⟩ := S.conj w (T.τ i x) o2
  have h3 := h3 i x rfl o3
  have hsub := S.nested w i x o1
  have hcyc := S.cyc w (T.τ i x) o2
  rw [← hpt] at h2 hcyc
  set q := T.wordPeriod w
  set K := 𝒦 w (T.τ i x)
  have hK : ∀ n, ∀ u ∈ K, ((f (pt T w i x))^[q])^[n] u ∈ K := fun n => by
    induction n with
    | zero => exact fun u hu => hu
    | succ n ih =>
      exact fun u hu => by
        rw [Function.iterate_succ_apply]
        exact ih _ (hcyc ▸ mem_image_of_mem _ hu)
  have hconj :
    ∀ n, ∀ u ∈ K, h (((f (pt T w i x))^[q])^[n] u) = (f (T.τ i x : M))^[n] (h u) := fun n =>
    by
    induction n with
    | zero => exact fun u _ => rfl
    | succ n ih =>
      exact fun u hu => by
        rw [Function.iterate_succ_apply', h2 _ (hK n u hu), ih u hu,
          Function.iterate_succ_apply']
  obtain ⟨s, hs, t, ht, hst, hd⟩ := hS i hi x hx
  have hmul : ∀ a < T.period i, q * a < per T w i := fun a ha => by
    rw [hper]
    exact Nat.mul_lt_mul_of_pos_left ha hq
  refine ⟨q * s, hmul s hs, q * t, hmul t ht, fun h => hst (Nat.eq_of_mul_eq_mul_left hq h),
      fun hd' => hd ?_⟩
  rw [← h3, Set.disjoint_left]
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨_, ⟨v, hv, rfl⟩, he⟩
  rw [← hconj s u (hsub hu), ← hconj t v (hsub hv)] at he
  have he := h1 (hK t v (hsub hv)) (hK s u (hsub hu)) he
  rw [← Function.iterate_mul, ← Function.iterate_mul] at he
  exact Set.disjoint_left.1 hd' (mem_image_of_mem _ hu) ⟨v, hv, he⟩

/-- **[Jas26a, Remark 5.2]** -/
theorem renormCopy [T.Quarter] (S : SmallJuliaSets T 𝒦) (hS : SatTouch T 𝒦)
    (hR : RenormAny T 𝒦) : RenormCopy T :=
  by
  intro p c E V y hp A hy
  obtain ⟨w, i, h1, h2, h3⟩ := hR p c E V y hp A hy
  refine ⟨w, i, fun hi => ?_, h1, h2⟩
  obtain ⟨h4, h5⟩ := h3 hi
  obtain ⟨s, hs, t, ht, hst, hd⟩ := touch_copy (w := w) S hS hi h4
  rw [← h5, ← h2] at hd
  rw [h1] at hs ht
  have hE : Kf ((f c)^[p]) E ⊆ E := Kf_subset
  have hEV : E ⊆ V := subset_closure.trans A.ql.2.2
  have key :
    ∀ s < p,
      ∀ t < p,
        s < t → Disjoint ((f c)^[s] '' Kf ((f c)^[p]) E) ((f c)^[t] '' Kf ((f c)^[p]) E) :=
    fun s hs t ht hst => by
    rcases Nat.eq_zero_or_pos s with rfl | h0
    · refine ((A.disjV t (Finset.mem_Ico.2 ⟨by omega, ht⟩)).mono (image_mono hE) ?_).symm
      simpa using hE.trans hEV
    · exact
        (A.disj s (Finset.mem_Ico.2 ⟨h0, hs⟩) t (Finset.mem_Ico.2 ⟨by omega, ht⟩)
              hst.ne).mono
          (image_mono hE) (image_mono hE)
  rcases lt_or_gt_of_ne hst with h | h
  · exact hd (key s hs t ht h)
  · exact hd (key t ht s hs h).symm

end MLC.Primitive
