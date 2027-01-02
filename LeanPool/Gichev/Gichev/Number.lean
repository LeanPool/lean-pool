/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Branch
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Normed.Module.Connected
/-!
# Local constancy of the number of simple roots
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

variable {n : ℕ} {f g : CForm} {s : ℂ}

theorem continuous_pencil (n : ℕ) (i : Fin 3) (f : CForm) :
    Continuous (fun p : ℂ × Coord => eval p.2 (pencil n i f p.1)) := by
  simp only [pencil, map_add, map_mul, eval_C]
  exact ((MvPolynomial.continuous_eval _).comp continuous_snd).add
    (continuous_fst.mul ((MvPolynomial.continuous_eval _).comp continuous_snd))

theorem good_stays (hs : s ∉ bad n f g) : stays (pencil n 0 f s) (pencil n 1 g s) :=
  fun v hv h k h2 => hs ⟨v, hv, h, k, by rw [h2, zero_mul]⟩

/-- An injective family of common affine roots at parameter `t`, indexed by `ι`. -/
def Many (ι : Type) (n : ℕ) (f g : CForm) (t : ℂ) : Prop :=
  ∃ q : ι → CPoint, Function.Injective q ∧ ∀ i, Root n f g t (q i)

variable {ι : Type} [Finite ι]

theorem many_open (hs : s ∉ bad n f g) (h : Many ι n f g s) :
    ∀ᶠ t in 𝓝 s, Many ι n f g t := by
  obtain ⟨q, hi, hq⟩ := h
  choose r hr ht _ using fun i => branch hs (q i) (hq i)
  have he : ∀ᶠ t in 𝓝 s, ∀ i j, i ≠ j → r i t ≠ r j t := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · simp [h]
    have hn := ((hr i).sub (hr j)).eventually_ne (sub_ne_zero.mpr (hi.ne h))
    exact hn.mono fun t hn _ => sub_ne_zero.mp hn
  filter_upwards [he, eventually_all.mpr ht] with t he' he''
  exact ⟨fun i => r i t, fun i j h => by_contra fun hn => he' i j hn h, he''⟩

omit [Finite ι] in
theorem few_open (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hs : s ∉ bad n f g) (h : ¬Many ι n f g s) :
    ∀ᶠ t in 𝓝 s, ¬Many ι n f g t := by
  suffices hh : ∀ᶠ t in 𝓝 s, ∀ q : ι → CPoint,
      (∀ i, Root n f g t (q i)) → (∀ i, Root n f g t (q i)) → ¬ Function.Injective q by
    filter_upwards [hh] with t ht
    rintro ⟨q, hi, hq⟩
    exact ht q hq hq hi
  refine no_escape _ _ (pencil_deg hf 0) (pencil_deg hg 1)
    (continuous_pencil _ _ _) (continuous_pencil _ _ _) (good_stays hs)
    (fun t q => (∀ i, Root n f g t (q i)) → ¬Function.Injective q) ?_
  intro q hq
  have hn : ¬Function.Injective q := fun hi => h ⟨q, hi, hq⟩
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i, j, hij, hne⟩ := hn
  obtain ⟨r, _, _, hr⟩ := branch hs (q i) (hq i)
  have hu (k : ι) (hk : q i = q k) :
      ∀ᶠ w in 𝓝 (s, q), Root n f g w.1 (w.2 k) → w.2 k = r w.1 := by
    have hc : Continuous (fun w : ℂ × (ι → CPoint) => (w.1, w.2 k)) := by fun_prop
    rw [hk] at hr
    exact (hc.continuousAt (x := (s, q))).eventually hr
  filter_upwards [hu i rfl, hu j hij] with w h₁ h₂
  exact fun hw hi => hne (hi ((h₁ (hw i)).trans (h₂ (hw j)).symm))

theorem many_iff (hn : 0 < n) (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hs : s ∉ bad n f g) : Many ι n f g s ↔ Many ι n f g 0 := by
  have hc := (finite_exceptional hn hf hg).countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  refine hc.isPreconnected.induction₂ (fun x y => Many ι n f g x ↔ Many ι n f g y)
    ?_ (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm) hs (zero_good hn _ _)
  intro x hx
  by_cases h : Many ι n f g x
  · exact ((many_open hx h).filter_mono nhdsWithin_le_nhds).mono fun _ ht => iff_of_true h ht
  · exact ((few_open hf hg hx h).filter_mono nhdsWithin_le_nhds).mono fun _ ht => iff_of_false h ht

theorem grid_count (hn : 0 < n) (f g : CForm) (k : ℕ) :
    Many (Fin k) n f g 0 ↔ k ≤ n * n := by
  classical
  let L := Polynomial.nthRootsFinset n (1 : ℂ)
  have hl : #L = n := (Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset
  have hc : #(L ×ˢ L) = n * n := by rw [card_product, hl]
  have he (z : CPoint) : Root n f g 0 z ↔ z ∈ L ×ˢ L := by
    simp [Root, zeroAt, pencil, grid, pt, L, Polynomial.mem_nthRootsFinset hn, sub_eq_zero]
  constructor
  · rintro ⟨q, hi, hq⟩
    have hx := Fintype.card_le_of_injective (fun i => (⟨q i, (he _).mp (hq i)⟩ : ↥(L ×ˢ L)))
      (fun i j h => hi (congrArg Subtype.val h))
    simpa [hc] using hx
  · intro hk
    obtain ⟨e⟩ : Nonempty (Fin k ↪ ↥(L ×ˢ L)) :=
      Function.Embedding.nonempty_iff_card_le.mpr (by simpa [hc])
    exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective,
      fun i => (he _).mpr (e i).property⟩

theorem enumerate (hn : 0 < n) (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hs : s ∉ bad n f g) :
    ∃ r : Fin (n * n) → CPoint, Function.Injective r ∧
      ∀ z, Root n f g s z ↔ ∃ i, r i = z := by
  have h (k : ℕ) : Many (Fin k) n f g s ↔ k ≤ n * n :=
    (many_iff hn hf hg hs).trans (grid_count hn f g k)
  obtain ⟨r, hi, hr⟩ := (h _).mpr le_rfl
  refine ⟨r, hi, fun z => ⟨fun hz => ?_, fun ⟨i, he⟩ => he ▸ hr i⟩⟩
  by_contra he
  have h' : Many (Fin (n * n + 1)) n f g s := by
    refine ⟨Fin.cons z r, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
        simp [Fin.cons_zero, Fin.cons_succ] <;> grind
    · exact Fin.cases (by simpa using hz) (fun i => by simpa using hr i)
  exact Nat.not_succ_le_self _ ((h _).mp h')

end ForgetDB.Harmonics.Signed.Gichev
