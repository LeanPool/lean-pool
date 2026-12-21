/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZznExponentialCamouflage

/-! Identify the signed word environment with the CP10 unrefreshed register
on arbitrary finite histories. A newly appended word is independent of
every constraint on the previously seen, possibly overlapping buffers. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open MeasureTheory A62U12.Family Set
open scoped ENNReal
/-- Word site corresponding to one entry of the buffer around row `r`. -/
def site (k : ℕ) (r : ℤ) (i : Fin (2 * k + 1 + 1)) :=
  r + i.val - k
/-- All word sites touched by the specified finite family of buffer constraints. -/
def support (k : ℕ) (H : Finset (ℤ × Buffer k)) :=
  H.biUnion (fun h => Finset.univ.image (site k h.1))
/-- Word environments realizing every prescribed local buffer history. -/
def hist (k : ℕ) (H : Finset (ℤ × Buffer k)) := {w : Env k | ∀ p ∈ H,buffer k w p.1=p.2}
/-- Words at a site compatible with all buffer constraints that involve that site. -/
def allowed (k : ℕ) (H : Finset (ℤ × Buffer k)) (s : ℤ) :=
  {v : Word k | ∀ p ∈ H,∀ j,site k p.1 j=s → v=p.2 j}
theorem hist_box (k : ℕ) (H : Finset (ℤ × Buffer k)) :
    hist k H=((support k H):Set ℤ).pi (allowed k H) := by
  ext w;constructor
  · intro hw s _ p hp j he;subst s;exact congrFun (hw p hp) j
  · intro hw p hp;funext j
    exact hw (site k p.1 j) (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr ⟨j,Finset.mem_univ
      _,rfl⟩⟩) p hp j rfl
theorem iid_fresh (k : ℕ) (D : Finset ℤ) (B : ℤ → Set (Word k)) {s : ℤ} (hs : s ∉ D) (E : Set
    (Word k)) :
    iid k (((D:Set ℤ).pi B) ∩ {w | w s∈E})=iid k ((D:Set ℤ).pi B)*wordLaw k E := by
  classical
  let C i := if i=s then E else B i
  have eq : ((D:Set ℤ).pi B) ∩ {w | w s∈E}=((insert s D : Finset ℤ):Set ℤ).pi C := by
    ext w;constructor
    · rintro ⟨h,g⟩ i hi;rcases Finset.mem_insert.mp hi with rfl|hx
      · simpa [C] using g
      · have ne : i≠s := fun e => hs (e ▸ hx);simpa [C,ne] using h i hx
    · intro h;refine ⟨fun i hi => ?_,?_⟩
      · have ne : i≠s := fun e => hs (e ▸ hi)
        simpa [C,ne] using h i (Finset.mem_insert_of_mem hi)
      · simpa [C] using h s (Finset.mem_insert_self s D)
  have e : (∏ i ∈ D,wordLaw k (C i))=∏ i ∈ D,wordLaw k (B i) := by
    apply Finset.prod_congr rfl;intro i hi;have ne : i≠s := fun e => hs (e ▸ hi);simp [C,ne]
  rw [eq,iid,Measure.infinitePi_pi _ (fun _ _ => (Set.to_countable _).measurableSet),
    Measure.infinitePi_pi _ (fun _ _ => (Set.to_countable _).measurableSet),Finset.prod_insert hs,e]
  simp [C,mul_comm]
theorem initial_buffer (k : ℕ) (i : ℤ) (x : Buffer k) :
    iid k {w | buffer k w i = x} = ENNReal.ofReal (unif (Buffer k)) := by
  classical
  let s : Fin (2 * k + 1 + 1) ↪ ℤ :=
    ⟨site k i, fun a b h => Fin.ext (by unfold site at h; omega)⟩
  let z (t : ℤ) := if ht : t ∈ Set.range s then x ht.choose else 0
  have zs (a) : z (s a) = x a := by
    dsimp [z]; rw [dite_eq_left (Set.mem_range_self a)]
    congr 1; apply s.injective; exact (Set.mem_range_self a).choose_spec
  have eq :
    {w | buffer k w i = x} = (((Finset.univ.map s : Finset ℤ) : Set ℤ).pi (fun t => {z t})) := by
    ext w; constructor
    · intro hw t ht; obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp ht; change w (s a) = z (s a);
      rw [zs]; exact congrFun hw a
    · intro h; funext a; have := h (s a) (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩);
      change w (s a) = _; simpa [zs] using this
  rw [eq, iid, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  unfold unif; rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)];
  simp [wordLaw, ENNReal.inv_pow]
theorem restart_row (k : ℕ) (i : ℤ) (x y : Buffer k) (H : Finset (ℤ × Buffer k))
    (hx : (i, x) ∈ H) (ht : ∀ p ∈ H, p.1 ≤ i) :
    iid k (hist k H ∩ {w | buffer k w (i + 1) = y}) =
      iid k (hist k H) *
        ENNReal.ofReal (old (appendPerm (2 * k + 1) (Word k)) (true, x) (false, y)) := by
  classical
  let s := i + k + 2
  let T := appendPerm (2 * k + 1) (Word k)
  let E := {v : Word k | (T (x, v)).1 = y}
  have fresh : s ∉ support k H := by
    intro q; obtain ⟨p, hp, hj⟩ := Finset.mem_biUnion.mp q
    obtain ⟨a, _, eq⟩ := Finset.mem_image.mp hj
    have t := ht p hp; dsimp [s, site] at eq; omega
  have eq : hist k H ∩ {w | buffer k w (i + 1) = y} = hist k H ∩ {w | w s ∈ E} := by
    ext w; constructor <;> rintro ⟨h, f⟩ <;> refine ⟨h, ?_⟩
    · change (T (x, w s)).1 = y; simpa [buffer_next, h _ hx, s, T] using f
    · rw [Set.mem_ofPred_eq, buffer_next, show buffer k w i = x from h _ hx]; exact f
  rw [eq, hist_box, iid_fresh _ _ _ fresh]
  congr 1
  change wordLaw k E = ENNReal.ofReal (forget T x y)
  rw [forget, ← lintegral_indicator_one₀ (Set.to_countable E).measurableSet.nullMeasurableSet,
    lintegral_fintype]
  rw [ENNReal.ofReal_sum_of_nonneg
      (fun v _ => by
        split <;>
          first
          | exact (unif_pos _).le
          | exact le_rfl)]
  apply Finset.sum_congr rfl; intro v _
  by_cases h : (T (x, v)).1 = y
  · unfold unif; rw [ite_eq_left h, one_div, ENNReal.ofReal_inv_of_pos (by positivity)];
    simp [E, h, wordLaw]
  · simp [E, h]
end A62U12.Ideal
