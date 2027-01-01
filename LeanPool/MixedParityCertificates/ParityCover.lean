/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MixedParityCertificates.ParityModel
public import LeanPool.MixedParityCertificates.ParityProject

/-!
# A covering list for mixed faults on actual edge identities

Endpoints may be encoded in either order. Count the current copies of
the tested unordered pair, while failures always refer to the original
input. Nonparallel failed identities can be charged even if already absent
from the current graph. Loops require no covering point.
-/

@[expose] public section
namespace ParityCover

open ParityForcing ParityModel ParityProject

/-- Both endpoints of every edge copy in G have labels below r. -/
def Bounded (r : Nat) (G : Graph) : Prop :=
  ∀ d, G d → d.lo < r ∧ d.hi < r

/-- Remove the edge identity e from H while preserving every other copy. -/
def eraseId (H : Graph) (e : Copy) : Graph := fun d => H d ∧ d ≠ e

/-- The row list for a dependence must exclude the entire tested pair. -/
def other (H : Graph) (e : Copy) : Rel :=
  fun u v => u ≠ v ∧ ¬ Ends e u v ∧ ∃ d, H d ∧ Ends d u v

/-- Exactly m distinct edge identities in H have the same unordered endpoints as e. -/
def Copies (H : Graph) (e : Copy) (m : Nat) : Prop :=
  ∃ ds : List Copy, ds.Nodup ∧ ds.length = m ∧
    ∀ d, d ∈ ds ↔ H d ∧ Ends d e.lo e.hi

/-- Both ends are alive, e is fault-free, and every other copy of its pair in H fails. -/
structure Exposed (r : Nat) (H : Graph) (X : VSet) (F : Graph) (e : Copy) : Prop where
  /-- The first endpoint is in range and has not failed. -/
  left : Alive r X e.lo
  /-- The second endpoint is in range and has not failed. -/
  right : Alive r X e.hi
  /-- The tested edge identity e has not failed. -/
  live : ¬ F e
  /-- Every other edge identity in H with the same unordered endpoints as e has failed. -/
  siblings : ∀ d, H d → Ends d e.lo e.hi → d ≠ e → F d

variable {r f m n : Nat} {G H F : Graph} {X : VSet} {e : Copy}
  {xs : List Nat} {fs : List Copy}

theorem copies_unique (a : Copies H e m) (b : Copies H e n) : m = n := by
  obtain ⟨as', nd, rfl, ha⟩ := a
  obtain ⟨bs, nd', rfl, hb⟩ := b
  have left : as' ⊆ bs := by
    intro x hx
    exact (hb x).mpr ((ha x).mp hx)
  have right : bs ⊆ as' := by
    intro x hx
    exact (ha x).mpr ((hb x).mp hx)
  exact Nat.le_antisymm (nd.length_le_of_subset left) (nd'.length_le_of_subset right)

theorem Copies.positive (copies : Copies H e m) (present : H e) : 0 < m := by
  obtain ⟨ds, _, rfl, mem⟩ := copies
  have hit : e ∈ ds := (mem e).mpr ⟨present, Or.inl ⟨rfl, rfl⟩⟩
  cases ds with
  | nil => simp at hit
  | cons d ds => simp

/-- Selecting a vertex requires only the target endpoints and one failed
identity. The chosen endpoint is not an additional actual vertex failure. -/
def pick (e d : Copy) : Nat :=
  if d.lo = e.lo ∨ d.lo = e.hi then d.hi else d.lo

/-- Test whether d is a nonloop with an unordered endpoint pair different from that of e. -/
def chargeable (e d : Copy) : Bool :=
  decide (d.lo ≠ d.hi ∧
    ¬ ((d.lo = e.lo ∧ d.hi = e.hi) ∨ (d.lo = e.hi ∧ d.hi = e.lo)))

/-- Keep the chargeable failed identities in their original order. -/
def remaining (e : Copy) (fs : List Copy) := fs.filter (chargeable e)

theorem mem_remaining {d : Copy} :
    d ∈ remaining e fs ↔ d ∈ fs ∧ d.lo ≠ d.hi ∧ ¬ Ends d e.lo e.hi := by
  simp [remaining, chargeable, Ends]
  grind

theorem pick_end (e d : Copy) : pick e d = d.lo ∨ pick e d = d.hi := by
  unfold pick
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem pick_avoids {d : Copy} (nonloop : d.lo ≠ d.hi) (diff : ¬ Ends d e.lo e.hi) :
    pick e d ≠ e.lo ∧ pick e d ≠ e.hi := by
  unfold Ends at diff
  unfold pick
  split <;> omega

/-- Append one chosen endpoint per chargeable failed identity to the vertex list xs. -/
def coverList (e : Copy) (xs : List Nat) (fs : List Copy) :=
  xs ++ (remaining e fs).map (pick e)

theorem cover_length (e : Copy) (xs : List Nat) (fs : List Copy) :
    (coverList e xs fs).length = xs.length + (remaining e fs).length := by
  simp [coverList]

/-- The current copies together with all charged identities inject into
the tested identity followed by the original list of failed identities.
This counts the other m-1 copies even with reversed endpoint order. -/
theorem charge (copies : Copies H e m) (exp : Exposed r H X F e)
    (nd : fs.Nodup) (mem : ∀ d, d ∈ fs ↔ F d) :
    m + (remaining e fs).length ≤ fs.length + 1 := by
  obtain ⟨ds, clean, rfl, listed⟩ := copies
  have distinct : (ds ++ remaining e fs).Nodup := by
    refine List.nodup_append.mpr ⟨clean, List.Pairwise.filter (chargeable e) nd, ?_⟩
    intro a ha b hb same
    subst b
    exact (mem_remaining.mp hb).2.2 ((listed a).mp ha).2
  have sub : ds ++ remaining e fs ⊆ e :: fs := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · by_cases eq : d = e
      · exact List.mem_cons.mpr (Or.inl eq)
      · obtain ⟨kept, pair⟩ := (listed d).mp hd
        exact List.mem_cons_of_mem _ ((mem d).mpr (exp.siblings d kept pair eq))
    · exact List.mem_cons_of_mem _ (mem_remaining.mp hd).1
  have le := distinct.length_le_of_subset sub
  rw [List.length_append, List.length_cons] at le
  exact le

theorem cover_outside (bounds : Bounded r G) (legal : Legal r f G X F)
    (exp : Exposed r H X F e) (vx : ∀ u, u ∈ xs ↔ X u) (ef : ∀ d, d ∈ fs ↔ F d)
    (u : Nat) (hu : u ∈ coverList e xs fs) :
    u < r ∧ u ≠ e.lo ∧ u ≠ e.hi := by
  rcases List.mem_append.mp hu with failed | mapped
  · have bad := (vx u).mp failed
    exact ⟨legal.vertices u bad, fun eq => exp.left.2 (eq ▸ bad),
      fun eq => exp.right.2 (eq ▸ bad)⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp mapped
    obtain ⟨fd, ne, diff⟩ := mem_remaining.mp hd
    have inside := bounds d (legal.identities d ((ef d).mp fd))
    have endpoint := pick_end e d
    exact ⟨by omega, pick_avoids ne diff⟩

theorem other_bounds (bounds : Bounded r G) (sub : ∀ d, H d → G d)
    {u v : Nat} (pair : other H e u v) : u < r ∧ v < r := by
  obtain ⟨_, _, d, hd, ends⟩ := pair
  have b := bounds d (sub d hd)
  unfold Ends at ends
  omega

theorem covers_step (bounds : Bounded r G) (sub : ∀ d, H d → G d)
    (vx : ∀ u, u ∈ xs ↔ X u) (ef : ∀ d, d ∈ fs ↔ F d) :
    Covers (other H e) (Step r (eraseId H e) X F) (coverList e xs fs) := by
  intro u v pair
  by_cases left : u ∈ coverList e xs fs
  · exact Or.inl left
  by_cases right : v ∈ coverList e xs fs
  · exact Or.inr (Or.inl right)
  have b := other_bounds bounds sub pair
  obtain ⟨ne, diff, d, hd, ends⟩ := pair
  have de : d ≠ e := by
    intro eq
    exact diff (eq ▸ ends)
  have live : ¬ F d := by
    intro fail
    have elig : d.lo ≠ d.hi ∧ ¬ Ends d e.lo e.hi := by
      unfold Ends at ends diff ⊢
      omega
    have used : d ∈ remaining e fs := mem_remaining.mpr ⟨(ef d).mpr fail, elig⟩
    have charged : pick e d ∈ coverList e xs fs :=
      List.mem_append.mpr (.inr (List.mem_map.mpr ⟨d, used, rfl⟩))
    have endpoint := pick_end e d
    have atEnd : pick e d = u ∨ pick e d = v := by
      unfold Ends at ends
      omega
    rcases atEnd with eq | eq
    · exact left (eq ▸ charged)
    · exact right (eq ▸ charged)
  exact Or.inr (Or.inr ⟨⟨b.1, fun bad => left (List.mem_append.mpr (.inl ((vx u).mpr bad)))⟩,
    ⟨b.2, fun bad => right (List.mem_append.mpr (.inl ((vx v).mpr bad)))⟩,
    d, ⟨hd, de⟩, live, ends⟩)

/-! ## Exact lists, length budget and the projected dependency -/

/-- Exact fault lists and bounds for covering lost steps outside the tested pair. -/
structure Coverage (r f m : Nat) (H : Graph) (X : VSet) (F : Graph) (e : Copy)
    (xs : List Nat) (fs : List Copy) : Prop where
  /-- The list xs contains exactly the failed vertices. -/
  vertices : ∀ u, u ∈ xs ↔ X u
  /-- The list fs contains exactly the failed edge identities. -/
  identities : ∀ d, d ∈ fs ↔ F d
  /-- No vertex occurs twice in xs. -/
  ndVertices : xs.Nodup
  /-- No edge identity occurs twice in fs. -/
  ndIdentities : fs.Nodup
  /-- The combined length of the two fault lists is at most f. -/
  total : xs.length + fs.length ≤ f
  /-- The unordered endpoint pair of e has multiplicity m in H. -/
  multiplicity : Copies H e m
  /-- The multiplicity m is positive. -/
  positive : 0 < m
  /-- The multiplicity m is at most f plus one. -/
  cap : m ≤ f+1
  /-- The m copies and chargeable failures total at most one more than the length of fs. -/
  debit : m + (remaining e fs).length ≤ fs.length+1
  /-- The cover length plus the cost of m minus one other copies is at most f. -/
  charged : (coverList e xs fs).length + (m-1) ≤ f
  /-- The cover length plus two is at most f plus three minus m. -/
  budget : (coverList e xs fs).length + 2 ≤ f+3-m
  /-- Every vertex in the cover is in range and distinct from both endpoints of e. -/
  avoids : ∀ u, u ∈ coverList e xs fs → u < r ∧ u ≠ e.lo ∧ u ≠ e.hi
  /-- Each other support edge meets the cover or survives as a step after deleting e. -/
  cover : Covers (other H e) (Step r (eraseId H e) X F) (coverList e xs fs)

theorem cover_of_lists (bounds : Bounded r G) (sub : ∀ d, H d → G d)
    (legal : Legal r f G X F) (present : H e) (copies : Copies H e m)
    (exp : Exposed r H X F e) (nx : xs.Nodup) (nf : fs.Nodup)
    (vx : ∀ u, u ∈ xs ↔ X u) (ef : ∀ d, d ∈ fs ↔ F d)
    (total : xs.length + fs.length ≤ f) : Coverage r f m H X F e xs fs := by
  have pos := copies.positive present
  have paid := charge copies exp nf ef
  have len := cover_length e xs fs
  exact ⟨vx, ef, nx, nf, total, copies, pos, by omega, paid, by omega, by omega,
    cover_outside bounds legal exp vx ef, covers_step bounds sub vx ef⟩

theorem cover_of_legal (bounds : Bounded r G) (sub : ∀ d, H d → G d)
    (legal : Legal r f G X F) (present : H e) (copies : Copies H e m)
    (exp : Exposed r H X F e) : ∃ xs fs, Coverage r f m H X F e xs fs := by
  obtain ⟨i, j, total, vx, ef⟩ := legal.slots
  obtain ⟨xs, nx, xv, lx⟩ := slots_list vx
  obtain ⟨fs, nf, fe, lf⟩ := slots_list ef
  exact ⟨xs, fs, cover_of_lists bounds sub legal present copies exp nx nf xv fe (by omega)⟩

theorem Coverage.left (c : Coverage r f m H X F e xs fs) : e.lo ∉ coverList e xs fs :=
  fun h => (c.avoids _ h).2.1 rfl

theorem Coverage.right (c : Coverage r f m H X F e xs fs) : e.hi ∉ coverList e xs fs :=
  fun h => (c.avoids _ h).2.2 rfl

theorem Coverage.survives (c : Coverage r f m H X F e xs fs) {es : List Edge}
    (listed : ∀ d, d ∈ es → other H e d.1 d.2)
    (d : Edge) (hd : d ∈ survivors (coverList e xs fs) es) :
    Step r (eraseId H e) X F d.1 d.2 := by
  obtain ⟨old, a, b⟩ := mem_survivors.mp hd
  rcases c.cover _ _ (listed d old) with hit | hit | live
  · exact False.elim (a hit)
  · exact False.elim (b hit)
  · exact live

/-- The projected span is over actual surviving rows. Its affine test
therefore holds on the entire post-deletion step relation. -/
theorem Coverage.project (c : Coverage r f m H X F e xs fs) {es : List Edge}
    (exp : Exposed r H X F e)
    (listed : ∀ d, d ∈ es → other H e d.1 d.2)
    (dep : Dependency r (f+3-m) lab es (e.lo,e.hi)) :
    Dependency r 2 lab (survivors (coverList e xs fs) es) (e.lo,e.hi) ∧
      AffClosed lab (Step r (eraseId H e) X F) e.lo e.hi := by
  have lo := exp.left.1
  have hi := exp.right.1
  have away (z : Nat) (hz : z ∈ coverList e xs fs) : lab e.lo ≠ lab z ∧ lab e.hi ≠ lab z := by
    obtain ⟨_, a, b⟩ := c.avoids z hz
    exact ⟨fun eq => a (lab_injective _ _ eq).symm, fun eq => b (lab_injective _ _ eq).symm⟩
  have projected := dep.project (j := 2) (by omega) (coverList e xs fs) c.budget away
  refine ⟨projected, ?_⟩
  intro A B testJ
  refine projected.affine (A := A) (B := B) lo hi ?_
  intro d hd
  have step := c.survives listed d hd
  exact ⟨step.src.1, step.dst.1, testJ _ _ step⟩

/-! ## Exactly when the step relation can change -/

private theorem transfer_ends {d : Copy} {u v : Nat}
    (same : Ends d e.lo e.hi) (ends : Ends e u v) : Ends d u v := by
  unfold Ends at same ends ⊢
  omega

theorem step_sub {u v : Nat} (s : Step r (eraseId H e) X F u v) :
    Step r H X F u v := by
  obtain ⟨d, hd, live, ends⟩ := s.edge
  exact ⟨s.src, s.dst, d, hd.1, live, ends⟩

theorem Exposed.absent (exp : Exposed r H X F e) :
    ¬ Step r (eraseId H e) X F e.lo e.hi := by
  intro step
  obtain ⟨d, hd, live, ends⟩ := step.edge
  exact live (exp.siblings d hd.1 ends hd.2)

theorem Exposed.insert (exp : Exposed r H X F e) (present : H e) (u v : Nat) :
    Step r H X F u v ↔ Step r (eraseId H e) X F u v ∨ Ends e u v := by
  constructor
  · intro step
    obtain ⟨d, kept, live, ends⟩ := step.edge
    by_cases same : d = e
    · exact Or.inr (same ▸ ends)
    · exact Or.inl ⟨step.src, step.dst, d, ⟨kept, same⟩, live, ends⟩
  · rintro (step | ends)
    · exact step_sub step
    · have alive : Alive r X u ∧ Alive r X v := by
        rcases ends with ⟨a, b⟩ | ⟨a, b⟩
        · exact ⟨a ▸ exp.left, b ▸ exp.right⟩
        · exact ⟨b ▸ exp.right, a ▸ exp.left⟩
      exact ⟨alive.1, alive.2, e, present, exp.live, ends⟩

theorem unexposed_step (no : ¬ Exposed r H X F e) (u v : Nat) :
    Step r H X F u v ↔ Step r (eraseId H e) X F u v := by
  refine ⟨?_, step_sub⟩
  intro s
  obtain ⟨d, hd, live, ends⟩ := s.edge
  by_cases eq : d = e
  · subst d
    apply Classical.byContradiction
    intro missing
    apply no
    have alive : Alive r X e.lo ∧ Alive r X e.hi := by
      rcases ends with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨a.symm ▸ s.src, b.symm ▸ s.dst⟩
      · exact ⟨a.symm ▸ s.dst, b.symm ▸ s.src⟩
    refine ⟨alive.1, alive.2, live, ?_⟩
    intro c hc pair diff
    apply Classical.byContradiction
    intro good
    exact missing ⟨s.src, s.dst, c, ⟨hc, diff⟩, good, transfer_ends pair ends⟩
  · exact ⟨s.src, s.dst, d, ⟨hd, eq⟩, live, ends⟩

private theorem path_mono {K L : Graph} {s t p : Nat} {vs : List Nat}
    (sub : ∀ u v, Step r K X F u v → Step r L X F u v)
    (path : Path r K X F s t vs p) : Path r L X F s t vs p := by
  induction path with
  | start source => exact .start source
  | snoc _ step fresh ih => exact .snoc ih (sub _ _ step) fresh

theorem unexposed_parity (no : ¬ Exposed r H X F e) (s t p : Nat) :
    HasParity r H X F s t p ↔ HasParity r (eraseId H e) X F s t p := by
  constructor
  · rintro ⟨vs, k, path, eq⟩
    exact ⟨vs, k, path_mono (fun u v => (unexposed_step no u v).mp) path, eq⟩
  · rintro ⟨vs, k, path, eq⟩
    exact ⟨vs, k, path_mono (fun _ _ => step_sub) path, eq⟩

theorem excess_parity (bounds : Bounded r G) (sub : ∀ d, H d → G d)
    (legal : Legal r f G X F) (present : H e) (copies : Copies H e m)
    (many : f+1 < m) (s t p : Nat) :
    HasParity r H X F s t p ↔ HasParity r (eraseId H e) X F s t p := by
  apply unexposed_parity
  intro exp
  obtain ⟨_, _, c⟩ := cover_of_legal bounds sub legal present copies exp
  exact Nat.not_lt.mpr c.cap many

/-- In the second case the tested support pair is absent after deletion.
All its affine constraints follow from actual surviving steps. The
graph-theoretic insertion lemma can now be applied separately. -/
theorem deletion_cases (bounds : Bounded r G) (sub : ∀ d, H d → G d)
    (legal : Legal r f G X F) (present : H e) (copies : Copies H e m)
    (criterion : f+1 < m ∨ ∃ es : List Edge,
      (∀ d, d ∈ es → other H e d.1 d.2) ∧
      ¬ ParityRankSplit.Independent ((f+3-m)*r) (ParityRankSplit.span (rows r lab es))
        (row r lab (e.lo,e.hi))) :
    ((∀ u v, Step r H X F u v ↔ Step r (eraseId H e) X F u v) ∧
      (∀ s t p, HasParity r H X F s t p ↔ HasParity r (eraseId H e) X F s t p)) ∨
    (Exposed r H X F e ∧ ¬ Step r (eraseId H e) X F e.lo e.hi ∧
      (∀ u v, Step r H X F u v ↔ Step r (eraseId H e) X F u v ∨ Ends e u v) ∧
      AffClosed lab (Step r (eraseId H e) X F) e.lo e.hi ∧
      ∃ (xs : List Nat) (fs : List Copy) (es : List Edge), Coverage r f m H X F e xs fs ∧
        (∀ d, d ∈ es → other H e d.1 d.2) ∧
        (∀ d, d ∈ survivors (coverList e xs fs) es → Step r (eraseId H e) X F d.1 d.2) ∧
        Dependency r 2 lab (survivors (coverList e xs fs) es) (e.lo,e.hi)) := by
  by_cases ex : Exposed r H X F e
  · obtain ⟨xs, fs, c⟩ := cover_of_legal bounds sub legal present copies ex
    rcases criterion with over | ⟨es, listed, dep⟩
    · exact False.elim (Nat.not_lt.mpr c.cap over)
    · obtain ⟨projected, closed⟩ := c.project ex listed ((dependency_iff _ _ _ _ _).mpr dep)
      exact Or.inr ⟨ex, ex.absent, ex.insert present, closed,
        xs, fs, es, c, listed, c.survives listed, projected⟩
  · exact Or.inl ⟨unexposed_step ex, unexposed_parity ex⟩

/-! ## The forward vertex and identity model -/

private theorem nodup_map {α β : Type} (g : α → β)
    (inj : ∀ x y, g x = g y → x = y) {ys : List α} (nd : ys.Nodup) :
    (ys.map g).Nodup := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih tail⟩
    intro h
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp h
    exact fresh (inj b a eq ▸ hb)

private theorem mapped_mem {α β : Type} (g : α → β) {ys : List α} {P : α → Prop}
    (mem : ∀ x, x ∈ ys ↔ P x) (b : β) : b ∈ ys.map g ↔ image g P b := by
  constructor
  · intro h
    obtain ⟨a, ha, eq⟩ := List.mem_map.mp h
    exact ⟨a, (mem a).mp ha, eq⟩
  · rintro ⟨a, ha, eq⟩
    exact List.mem_map.mpr ⟨a, (mem a).mpr ha, eq⟩

variable {V E : Type} {S D : E → Prop} {Y : V → Prop} {a : E}

theorem input_bounds (M : Network V E r) : Bounded r M.input := by
  rintro _ ⟨d, _, rfl⟩
  rw [M.lo, M.hi]
  exact ⟨M.bound _, M.bound _⟩

theorem erase_image (M : Network V E r) (S : E → Prop) (a : E) :
    eraseId (image M.code S) (M.code a) = image M.code (fun d => S d ∧ d ≠ a) := by
  funext c
  apply propext
  constructor
  · rintro ⟨⟨d, hd, rfl⟩, ne⟩
    exact ⟨d, ⟨hd, fun eq => ne (congrArg M.code eq)⟩, rfl⟩
  · rintro ⟨d, ⟨hd, ne⟩, rfl⟩
    exact ⟨⟨d, hd, rfl⟩, fun eq => ne (M.einj d a eq)⟩

theorem deleted_step (M : Network V E r) (S D : E → Prop) (Y : V → Prop)
    (a : E) (u v : V) :
    Step r (eraseId (image M.code S) (M.code a)) (image M.num Y) (image M.code D)
        (M.num u) (M.num v) ↔
      ∃ d, M.Link (fun c => S c ∧ c ≠ a) Y D u v d := by
  rw [erase_image]
  exact Network.step_iff

theorem network_copies (M : Network V E r) {ds : List E}
    (nd : ds.Nodup) (mem : ∀ d, d ∈ ds ↔ S d ∧ M.Meets d (M.src a) (M.dst a)) :
    Copies (image M.code S) (M.code a) ds.length := by
  refine ⟨ds.map M.code, nodup_map M.code M.einj nd, by rw [List.length_map], ?_⟩
  intro c
  rw [M.lo a, M.hi a]
  constructor
  · intro h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    obtain ⟨kept, pair⟩ := (mem d).mp hd
    exact ⟨⟨d, kept, rfl⟩, (M.ends_iff d _ _).mpr pair⟩
  · rintro ⟨⟨d, kept, rfl⟩, pair⟩
    exact List.mem_map.mpr ⟨d, (mem d).mpr ⟨kept, (M.ends_iff d _ _).mp pair⟩, rfl⟩

/-- Finite edge identities give an exact current multiplicity list. -/
theorem current_list (M : Network V E r) (S : E → Prop) (a : E) :
    ∃ ds : List E, ds.Nodup ∧
      (∀ d, d ∈ ds ↔ S d ∧ M.Meets d (M.src a) (M.dst a)) ∧
      Copies (image M.code S) (M.code a) ds.length := by
  obtain ⟨k, key, small, inj⟩ := M.finite
  have bounded : AtMost (fun d => S d ∧ M.Meets d (M.src a) (M.dst a)) k :=
    ⟨key, fun d _ => small d trivial, fun d c _ _ => inj d c trivial trivial⟩
  obtain ⟨ds, nd, mem, _⟩ := slots_list bounded
  exact ⟨ds, nd, mem, network_copies M nd mem⟩

/-- The retained edge a and its ends survive, and every other retained parallel copy fails. -/
structure Visible (M : Network V E r) (S : E → Prop) (Y : V → Prop)
    (D : E → Prop) (a : E) : Prop where
  /-- The edge identity a is retained. -/
  kept : S a
  /-- The source vertex of a has not failed. -/
  left : ¬ Y (M.src a)
  /-- The destination vertex of a has not failed. -/
  right : ¬ Y (M.dst a)
  /-- The edge identity a has not failed. -/
  live : ¬ D a
  /-- Every other retained edge identity with the same unordered endpoints as a has failed. -/
  others : ∀ d, S d → M.Meets d (M.src a) (M.dst a) → d ≠ a → D d

theorem Visible.encoded {M : Network V E r} (h : Visible M S Y D a) :
    Exposed r (image M.code S) (image M.num Y) (image M.code D) (M.code a) := by
  constructor
  · rw [M.lo]
    exact (M.alive_iff Y _).mpr h.left
  · rw [M.hi]
    exact (M.alive_iff Y _).mpr h.right
  · intro bad
    exact h.live ((image_apply M.einj D a).mp bad)
  · rintro _ ⟨d, hd, rfl⟩ pair diff
    rw [M.lo a, M.hi a, M.ends_iff] at pair
    exact ⟨d, h.others d hd pair (fun eq => diff (congrArg M.code eq)), rfl⟩

/-- Builds the covering list directly from the two input fault lists.
Their order is unchanged by the vertex and identity encodings. -/
theorem network_lists (M : Network V E r) {vs : List V} {ds fs' : List E}
    (vis : Visible M S Y D a)
    (nd : ds.Nodup) (mem : ∀ d, d ∈ ds ↔ S d ∧ M.Meets d (M.src a) (M.dst a))
    (nv : vs.Nodup) (nf : fs'.Nodup)
    (vx : ∀ v, v ∈ vs ↔ Y v) (ef : ∀ d, d ∈ fs' ↔ D d)
    (total : vs.length + fs'.length ≤ f) :
    Coverage r f ds.length (image M.code S) (image M.num Y) (image M.code D)
      (M.code a) (vs.map M.num) (fs'.map M.code) := by
  have mixed : Network.Mixed f Y D := ⟨vs, fs', nv, nf, vx, ef, total⟩
  have sub : ∀ c, image M.code S c → M.input c := by
    rintro _ ⟨d, _, rfl⟩
    exact ⟨d, trivial, rfl⟩
  exact cover_of_lists (input_bounds M) sub (M.legal_image mixed)
    ⟨a, vis.kept, rfl⟩ (network_copies M nd mem) vis.encoded
    (nodup_map M.num M.vinj nv) (nodup_map M.code M.einj nf)
    (mapped_mem M.num vx) (mapped_mem M.code ef) (by simpa using total)

theorem network_mixed (M : Network V E r) (vis : Visible M S Y D a)
    (mixed : Network.Mixed f Y D) :
    ∃ (ds : List E) (vs : List V) (fs' : List E),
      ds.Nodup ∧ (∀ d, d ∈ ds ↔ S d ∧ M.Meets d (M.src a) (M.dst a)) ∧
      vs.Nodup ∧ fs'.Nodup ∧ (∀ v, v ∈ vs ↔ Y v) ∧ (∀ d, d ∈ fs' ↔ D d) ∧
      vs.length + fs'.length ≤ f ∧
      Coverage r f ds.length (image M.code S) (image M.num Y) (image M.code D)
        (M.code a) (vs.map M.num) (fs'.map M.code) := by
  obtain ⟨ds, nd, mem, _⟩ := current_list M S a
  obtain ⟨vs, fs', nv, nf, vx, ef, total⟩ := mixed
  exact ⟨ds, vs, fs', nd, mem, nv, nf, vx, ef, total,
    network_lists M vis nd mem nv nf vx ef total⟩

/-- Direct use of the actual multiplicity and original mixed-fault lists.
The resulting affine constraint is stated on the encoding of S minus a. -/
theorem network_affine (M : Network V E r) (vis : Visible M S Y D a)
    (mixed : Network.Mixed f Y D) {ds : List E} (nd : ds.Nodup)
    (mem : ∀ d, d ∈ ds ↔ S d ∧ M.Meets d (M.src a) (M.dst a))
    {es : List Edge} (listed : ∀ d, d ∈ es → other (image M.code S) (M.code a) d.1 d.2)
    (dep : Dependency r (f+3-ds.length) lab es (M.num (M.src a), M.num (M.dst a))) :
    AffClosed lab (Step r (image M.code (fun c => S c ∧ c ≠ a)) (image M.num Y)
      (image M.code D)) (M.num (M.src a)) (M.num (M.dst a)) := by
  obtain ⟨vs, fs', nv, nf, vx, ef, total⟩ := mixed
  have c := network_lists M vis nd mem nv nf vx ef total
  have original : Dependency r (f+3-ds.length) lab es ((M.code a).lo, (M.code a).hi) := by
    rw [M.lo, M.hi]
    exact dep
  have goal := (c.project vis.encoded listed original).2
  rw [erase_image, M.lo a, M.hi a] at goal
  exact goal

end ParityCover
end
