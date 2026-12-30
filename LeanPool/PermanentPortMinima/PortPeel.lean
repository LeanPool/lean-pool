/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.PermanentPortMinima.PortLaplace

/-!
# Support and elimination on a retained two-port matrix

Rows and columns keep their original labels. The deletion lists may differ.
The pivot row need not have the same label as the pivot column.
-/

@[expose] public section
namespace PortPermanent.Peel

variable {m n : Nat}

/-- The sum of the weights of all list entries, counting repetitions. -/
def mass {α : Type} (xs : List α) (w : α → Nat) : Nat := (xs.map w).sum

theorem mass_nil {α : Type} (w : α → Nat) : mass [] w = 0 := rfl

theorem mass_cons {α : Type} (x : α) (xs : List α) (w : α → Nat) :
    mass (x :: xs) w = w x + mass xs w := by
  simp only [mass, List.map_cons, List.sum_cons]

theorem mass_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (w : α → Nat) :
    mass xs w = mass ys w := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [mass_cons, ih]
  | swap x y xs =>
    simp only [mass_cons]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem mass_add {α : Type} (xs : List α) (u v : α → Nat) :
    mass xs (fun x => u x + v x) = mass xs u + mass xs v := by
  induction xs with
  | nil => simp only [mass_nil, Nat.add_zero]
  | cons x xs ih =>
    simp only [mass_cons, ih]
    omega

theorem mass_zero_iff {α : Type} (xs : List α) (w : α → Nat) :
    mass xs w = 0 ↔ ∀ x, x ∈ xs → w x = 0 := by
  induction xs with
  | nil => simp [mass_nil]
  | cons x xs ih =>
    rw [mass_cons]
    constructor
    · intro h y hy
      rcases List.mem_cons.mp hy with e | hy'
      · subst y
        omega
      · exact ih.mp (by omega) y hy'
    · intro h
      have hd := h x (List.mem_cons_self ..)
      have tl := ih.mpr (fun y hy => h y (List.mem_cons_of_mem _ hy))
      omega

theorem mass_ge_two {α : Type} (xs : List α) (w : α → Nat)
    (lo : ∀ x, x ∈ xs → 2 ≤ w x) : 2 * xs.length ≤ mass xs w := by
  induction xs with
  | nil => simp [mass_nil]
  | cons x xs ih =>
    have hd := lo x (List.mem_cons_self ..)
    have tl := ih (fun y hy => lo y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons, mass_cons]
    omega

theorem mass_eq_two {α : Type} (xs : List α) (w : α → Nat)
    (lo : ∀ x, x ∈ xs → 2 ≤ w x) (eq : mass xs w = 2 * xs.length) :
    ∀ x, x ∈ xs → w x = 2 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hd := lo x (List.mem_cons_self ..)
    have tl : ∀ y, y ∈ xs → 2 ≤ w y := fun y hy => lo y (List.mem_cons_of_mem _ hy)
    have lb := mass_ge_two xs w tl
    rw [mass_cons, List.length_cons] at eq
    intro y hy
    rcases List.mem_cons.mp hy with e | later
    · subst y
      omega
    · exact ih tl (by omega) y later

theorem mass_exchange {α β : Type} (xs : List α) (ys : List β) (w : α → β → Nat) :
    mass xs (fun x => mass ys (w x)) = mass ys (fun y => mass xs (fun x => w x y)) := by
  induction xs with
  | nil =>
    rw [mass_nil]
    symm
    exact (mass_zero_iff _ _).mpr (fun _ _ => rfl)
  | cons x xs ih =>
    simp only [mass_cons, ih]
    exact (mass_add ys (w x) (fun y => mass xs (fun z => w z y))).symm

/-- The indicator that an integer entry is nonzero. -/
def mark (z : Int) : Nat := if z = 0 then 0 else 1

theorem mark_one {z : Int} (h : z ≠ 0) : mark z = 1 := by simp [mark, h]

theorem mark_zero (z : Int) : mark z = 0 ↔ z = 0 := by
  by_cases h : z = 0 <;> simp [mark, h]

/-- The number of nonzero entries of row i along the listed columns, with repetitions. -/
def row (A : Matrix m n) (cs : List (Fin n)) (i : Fin m) : Nat :=
  mass cs (fun j => mark (A i j))

/-- The number of nonzero positions in the listed rows and columns, with repetitions. -/
def supportOn (A : Matrix m n) (rs : List (Fin m)) (cs : List (Fin n)) : Nat :=
  mass rs (row A cs)

/-- The number of nonzero entries remaining after the given row and column deletions. -/
def support (A : Matrix m n) (dr : List (Fin m)) (dc : List (Fin n)) : Nat :=
  supportOn A (remaining dr) (remaining dc)

/-- The number of nonzero entries of row i among the retained columns. -/
def degree (A : Matrix m n) (dc : List (Fin n)) (i : Fin m) : Nat :=
  row A (remaining dc) i

theorem row_filter (A : Matrix m n) (cs : List (Fin n)) (i : Fin m) :
    row A cs i = ((cs.map (A i)).filter fun z => decide (z ≠ 0)).length := by
  unfold row
  induction cs with
  | nil => rfl
  | cons j cs ih =>
    rw [mass_cons, List.map_cons, ih, List.filter_cons]
    by_cases h : A i j = 0
    · simp [h, mark]
    · simp [h, mark, Nat.add_comm]

theorem supportOn_filter (A : Matrix m n) (rs : List (Fin m)) (cs : List (Fin n)) :
    supportOn A rs cs =
      ((rs.flatMap fun i => cs.map (A i)).filter fun z => decide (z ≠ 0)).length := by
  unfold supportOn
  induction rs with
  | nil => rfl
  | cons i rs ih =>
    rw [mass_cons, row_filter, ih, List.flatMap_cons, List.filter_append, List.length_append]

theorem support_nil (A : Matrix m n) : support A [] [] = nonzeroCount A := by
  simp only [support, remaining_nil, supportOn_filter, nonzeroCount, countWhere, entries]

theorem supportOn_transpose (A : Matrix m n) (rs : List (Fin m)) (cs : List (Fin n)) :
    supportOn A rs cs = supportOn (transpose A) cs rs :=
  mass_exchange rs cs (fun i j => mark (A i j))

theorem support_transpose (A : Matrix m n) (dr : List (Fin m)) (dc : List (Fin n)) :
    support A dr dc = support (transpose A) dc dr :=
  supportOn_transpose A (remaining dr) (remaining dc)

theorem size_step (ds : List (Fin n)) (i : Fin n) (hi : i ∉ ds) :
    (remaining ds).length = (remaining (i :: ds)).length + 1 := by
  simpa only [List.length_cons] using (remaining_cons_perm ds i hi).length_eq

theorem degree_step (A : Matrix m n) (dc : List (Fin n)) (i : Fin m) (j : Fin n)
    (hj : j ∉ dc) : degree A dc i = mark (A i j) + degree A (j :: dc) i :=
  (mass_perm (remaining_cons_perm dc j hj) (fun k => mark (A i k))).trans
    (mass_cons j (remaining (j :: dc)) (fun k => mark (A i k)))

theorem support_row (A : Matrix m n) (dr : List (Fin m)) (dc : List (Fin n))
    (i : Fin m) (hi : i ∉ dr) :
    support A dr dc = degree A dc i + support A (i :: dr) dc :=
  (mass_perm (remaining_cons_perm dr i hi) (row A (remaining dc))).trans
    (mass_cons i (remaining (i :: dr)) (row A (remaining dc)))

theorem support_col (A : Matrix m n) (dr : List (Fin m)) (dc : List (Fin n))
    (j : Fin n) (hj : j ∉ dc) :
    support A dr dc = degree (transpose A) dr j + support A dr (j :: dc) := by
  rw [support_transpose A dr dc, support_row (transpose A) dc dr j hj,
    support_transpose A dr (j :: dc)]

/-- Count the pivot once and both off-pivot tails separately. -/
theorem support_cut (A : Matrix m n) (dr : List (Fin m)) (dc : List (Fin n))
    (i : Fin m) (j : Fin n) (hi : i ∉ dr) (hj : j ∉ dc) :
    support A dr dc = mark (A i j) + degree A (j :: dc) i +
      degree (transpose A) (i :: dr) j + support A (i :: dr) (j :: dc) := by
  rw [support_row A dr dc i hi, degree_step A dc i j hj,
    support_col A (i :: dr) dc j hj]
  omega

/-- Every retained entry in row i outside column j is zero. -/
def Off (A : Matrix m n) (dc : List (Fin n)) (i : Fin m) (j : Fin n) : Prop :=
  ∀ k, k ∉ dc → k ≠ j → A i k = 0

theorem off_iff (A : Matrix m n) (dc : List (Fin n)) (i : Fin m) (j : Fin n) :
    Off A dc i j ↔ degree A (j :: dc) i = 0 := by
  unfold degree row
  rw [mass_zero_iff]
  constructor
  · intro off k hk
    have hm := (mem_remaining (j :: dc) k).mp hk
    exact (mark_zero _).mpr (off k (fun h => hm (List.mem_cons_of_mem _ h))
      (fun e => hm (List.mem_cons.mpr (.inl e))))
  · intro zero k hk ne
    apply (mark_zero _).mp
    apply zero
    exact (mem_remaining (j :: dc) k).mpr (by simp [ne, hk])

theorem support_drop (A : Matrix m n) (dr : List (Fin m)) (dc : List (Fin n))
    (i : Fin m) (j : Fin n) (hi : i ∉ dr) (hj : j ∉ dc) (nz : A i j ≠ 0) :
    support A (i :: dr) (j :: dc) + 1 ≤ support A dr dc := by
  rw [support_cut A dr dc i j hi hj, mark_one nz]
  omega

theorem drop_one_iff (A : Matrix m n) (dr : List (Fin m)) (dc : List (Fin n))
    (i : Fin m) (j : Fin n) (hi : i ∉ dr) (hj : j ∉ dc) (nz : A i j ≠ 0) :
    support A dr dc = support A (i :: dr) (j :: dc) + 1 ↔
      Off A dc i j ∧ Off (transpose A) dr j i := by
  rw [support_cut A dr dc i j hi hj, mark_one nz, off_iff, off_iff]
  omega

/-- Retained indices other than the two port labels. -/
structure Inside (ds : List (Fin n)) (a b i : Fin n) : Prop where
  /-- The index survives the deletions. -/
  kept : i ∉ ds
  /-- The index differs from the first port. -/
  neA : i ≠ a
  /-- The index differs from the second port. -/
  neB : i ≠ b

/-- Deleting an internal pivot preserves the exact labels of both ports. -/
structure CrossOn (A : Matrix n n) (dr dc : List (Fin n)) (a b : Fin n) (c : Int) : Prop where
  /-- The port labels are distinct. -/
  distinct : a ≠ b
  /-- The row of the first port is retained. -/
  ra : a ∉ dr
  /-- The row of the second port is retained. -/
  rb : b ∉ dr
  /-- The column of the first port is retained. -/
  ca : a ∉ dc
  /-- The column of the second port is retained. -/
  cb : b ∉ dc
  /-- The retained row and column counts agree. -/
  square : (remaining dr).length = (remaining dc).length
  /-- Further deletion of row a and column a gives zero permanent. -/
  first : minor A (a :: dr) (a :: dc) = 0
  /-- Further deletion of row b and column b gives zero permanent. -/
  second : minor A (b :: dr) (b :: dc) = 0
  /-- Further deletion of both port rows and both port columns gives zero permanent. -/
  interior : minor A (a :: b :: dr) (a :: b :: dc) = 0
  /-- Further deletion of row a and column b gives permanent c. -/
  forward : minor A (a :: dr) (b :: dc) = c
  /-- Further deletion of row b and column a gives permanent c. -/
  backward : minor A (b :: dr) (a :: dc) = c
  /-- The common transfer is nonzero. -/
  nonzero : c ≠ 0

/-- The full port conditions on the submatrix left by the two deletion lists. -/
structure PortOn (A : Matrix n n) (dr dc : List (Fin n)) (a b : Fin n) (c : Int) : Prop
    extends CrossOn A dr dc a b c where
  /-- The permanent of the retained submatrix is zero. -/
  whole : minor A dr dc = 0

variable {A : Matrix n n} {dr dc : List (Fin n)} {a b i j : Fin n} {c : Int}

theorem of_port (p : Port A a b c) : PortOn A [] [] a b c :=
  ⟨⟨p.distinct, by simp, by simp, by simp, by simp, rfl,
    p.first, p.second, p.interior, p.forward, p.backward, p.nonzero⟩,
    (minor_nil A).trans p.whole⟩

theorem CrossOn.transposed (p : CrossOn A dr dc a b c) :
    CrossOn (transpose A) dc dr a b c :=
  ⟨p.distinct, p.ca, p.cb, p.ra, p.rb, p.square.symm,
    (minor_transpose A _ _).symm.trans p.first,
    (minor_transpose A _ _).symm.trans p.second,
    (minor_transpose A _ _).symm.trans p.interior,
    (minor_transpose A _ _).symm.trans p.backward,
    (minor_transpose A _ _).symm.trans p.forward, p.nonzero⟩

theorem PortOn.transposed (p : PortOn A dr dc a b c) :
    PortOn (transpose A) dc dr a b c :=
  ⟨p.toCrossOn.transposed, (minor_transpose A dr dc).symm.trans p.whole⟩

/-- Either side alone can force the pivot in every relevant permanent. -/
def Forced (A : Matrix n n) (dr dc : List (Fin n)) (i j : Fin n) : Prop :=
  Off A dc i j ∨ Off (transpose A) dr j i

theorem mem_move (e d : List (Fin n)) (x y : Fin n) :
    y ∈ x :: (e ++ d) ↔ y ∈ e ++ (x :: d) := by
  simp only [List.mem_cons, List.mem_append]
  constructor
  · rintro (h | h | h)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)
  · rintro (h | h | h)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)

/-- Extra deletions may be added on either axis as long as the pivot survives. -/
theorem factor (hi : i ∉ dr) (hj : j ∉ dc) (forced : Forced A dr dc i j)
    (er ec : List (Fin n)) (ri : i ∉ er) (cj : j ∉ ec) :
    minor A (er ++ dr) (ec ++ dc) =
      A i j * minor A (er ++ (i :: dr)) (ec ++ (j :: dc)) := by
  have ir : i ∉ er ++ dr := by simp [ri, hi]
  have jc : j ∉ ec ++ dc := by simp [cj, hj]
  have f : minor A (er ++ dr) (ec ++ dc) =
      A i j * minor A (i :: (er ++ dr)) (j :: (ec ++ dc)) := by
    unfold Forced at forced
    rcases forced with h | h
    · exact minor_single_row A _ _ i j ir jc
        (fun k hk => h k (fun bad => hk (List.mem_append.mpr (.inr bad))))
    · exact minor_single_col A _ _ i j ir jc
        (fun k hk => h k (fun bad => hk (List.mem_append.mpr (.inr bad))))
  exact f.trans (congrArg (fun z : Int => A i j * z)
    (minor_congr_deleted A (mem_move er dr i) (mem_move ec dc j)))

theorem cancel_zero {w x : Int} (hw : w ≠ 0) (h : w * x = 0) : x = 0 := by
  apply Int.eq_of_mul_eq_mul_left hw
  rw [h, Int.mul_zero]

/-- No division is used. The new transfer is the forward minor of the
actual retained submatrix. Nonvanishing of the old transfer forces the pivot. -/
theorem CrossOn.peel (p : CrossOn A dr dc a b c)
    (hi : Inside dr a b i) (hj : Inside dc a b j) (forced : Forced A dr dc i j) :
    A i j ≠ 0 ∧ ∃ d : Int, A i j * d = c ∧ CrossOn A (i :: dr) (j :: dc) a b d := by
  have f := factor hi.kept hj.kept forced
  have ia : i ∉ [a] := by simp [hi.neA]
  have ib : i ∉ [b] := by simp [hi.neB]
  have ja : j ∉ [a] := by simp [hj.neA]
  have jb : j ∉ [b] := by simp [hj.neB]
  have fwd : A i j * minor A (a :: i :: dr) (b :: j :: dc) = c :=
    (f [a] [b] ia jb).symm.trans p.forward
  have bwd : A i j * minor A (b :: i :: dr) (a :: j :: dc) = c :=
    (f [b] [a] ib ja).symm.trans p.backward
  have nz : A i j ≠ 0 := by
    intro zero
    apply p.nonzero
    exact fwd.symm.trans (by rw [zero, Int.zero_mul])
  refine ⟨nz, minor A (a :: i :: dr) (b :: j :: dc), fwd, ⟨p.distinct,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩⟩
  · simp [Ne.symm hi.neA, p.ra]
  · simp [Ne.symm hi.neB, p.rb]
  · simp [Ne.symm hj.neA, p.ca]
  · simp [Ne.symm hj.neB, p.cb]
  · have l := size_step dr i hi.kept
    have r := size_step dc j hj.kept
    have sq := p.square
    omega
  · exact cancel_zero nz ((f [a] [a] ia ja).symm.trans p.first)
  · exact cancel_zero nz ((f [b] [b] ib jb).symm.trans p.second)
  · have iab : i ∉ [a, b] := by simp [hi.neA, hi.neB]
    have jab : j ∉ [a, b] := by simp [hj.neA, hj.neB]
    exact cancel_zero nz ((f [a,b] [a,b] iab jab).symm.trans p.interior)
  · exact Int.eq_of_mul_eq_mul_left nz (bwd.trans fwd.symm)
  · intro zero
    apply p.nonzero
    exact fwd.symm.trans (by rw [zero, Int.mul_zero])

theorem PortOn.peel (p : PortOn A dr dc a b c)
    (hi : Inside dr a b i) (hj : Inside dc a b j) (forced : Forced A dr dc i j) :
    A i j ≠ 0 ∧ ∃ d : Int, A i j * d = c ∧ PortOn A (i :: dr) (j :: dc) a b d ∧
      (remaining dr).length = (remaining (i :: dr)).length + 1 ∧
      (remaining dc).length = (remaining (j :: dc)).length + 1 ∧
      support A (i :: dr) (j :: dc) + 1 ≤ support A dr dc := by
  obtain ⟨nz, d, scale, cross⟩ := p.toCrossOn.peel hi hj forced
  have f := factor hi.kept hj.kept forced [] [] (by simp) (by simp)
  have whole : minor A (i :: dr) (j :: dc) = 0 :=
    cancel_zero nz (f.symm.trans p.whole)
  exact ⟨nz, d, scale, ⟨cross, whole⟩, size_step dr i hi.kept, size_step dc j hj.kept,
    support_drop A dr dc i j hi.kept hj.kept nz⟩

theorem PortOn.peel_isolated (p : PortOn A dr dc a b c)
    (hi : Inside dr a b i) (hj : Inside dc a b j)
    (hr : Off A dc i j) (hc : Off (transpose A) dr j i) :
    A i j ≠ 0 ∧ ∃ d : Int, A i j * d = c ∧ PortOn A (i :: dr) (j :: dc) a b d ∧
      (remaining dr).length = (remaining (i :: dr)).length + 1 ∧
      (remaining dc).length = (remaining (j :: dc)).length + 1 ∧
      support A dr dc = support A (i :: dr) (j :: dc) + 1 := by
  obtain ⟨nz, d, scale, q, lr, lc, _⟩ := p.peel hi hj (Or.inl hr)
  exact ⟨nz, d, scale, q, lr, lc, (drop_one_iff A dr dc i j hi.kept hj.kept nz).mpr ⟨hr, hc⟩⟩

/-- A nonzero crossed minor supplies a nonzero entry in each retained row. -/
theorem hit {x y : Fin n} (value : minor A (x :: dr) (y :: dc) = c)
    (nz : c ≠ 0) (hi : i ∉ x :: dr) :
    ∃ k, k ∉ dc ∧ k ≠ y ∧ A i k ≠ 0 := by
  apply Classical.byContradiction
  intro miss
  apply nz
  refine value.symm.trans (minor_zero_row A (x :: dr) (y :: dc) i hi ?_)
  intro k hk
  apply Classical.byContradiction
  intro ne
  exact miss ⟨k, fun h => hk (List.mem_cons_of_mem _ h),
    fun e => hk (List.mem_cons.mpr (.inl e)), ne⟩

theorem CrossOn.positive (p : CrossOn A dr dc a b c) (hi : i ∉ dr) :
    1 ≤ degree A dc i := by
  have useHit (k : Fin n) (hk : k ∉ dc) (ne : A i k ≠ 0) : 1 ≤ degree A dc i := by
    rw [degree_step A dc i k hk, mark_one ne]
    omega
  by_cases e : i = a
  · have ne : i ≠ b := fun ib => p.distinct (e.symm.trans ib)
    obtain ⟨k, hk, _, nz⟩ := hit p.backward p.nonzero (show i ∉ b :: dr by simp [ne, hi])
    exact useHit k hk nz
  · obtain ⟨k, hk, _, nz⟩ := hit p.forward p.nonzero (show i ∉ a :: dr by simp [e, hi])
    exact useHit k hk nz

/-- A low-degree internal row must meet an internal column. The two
crossed minors require the same unique entry to avoid both ports. -/
theorem CrossOn.row_single (p : CrossOn A dr dc a b c) (hi : Inside dr a b i)
    (low : degree A dc i ≤ 1) :
    ∃ j, Inside dc a b j ∧ A i j ≠ 0 ∧ Off A dc i j := by
  obtain ⟨j, hj, jb, nz⟩ := hit p.forward p.nonzero
    (show i ∉ a :: dr by simp [hi.neA, hi.kept])
  obtain ⟨k, hk, ka, nk⟩ := hit p.backward p.nonzero
    (show i ∉ b :: dr by simp [hi.neB, hi.kept])
  rw [degree_step A dc i j hj, mark_one nz] at low
  have off : Off A dc i j := (off_iff A dc i j).mpr (by omega)
  have e : k = j := Classical.byContradiction (fun ne => nk (off k hk ne))
  exact ⟨j, ⟨hj, fun ja => ka (e.trans ja), jb⟩, nz, off⟩

theorem CrossOn.col_single (p : CrossOn A dr dc a b c) (hj : Inside dc a b j)
    (low : degree (transpose A) dr j ≤ 1) :
    ∃ i, Inside dr a b i ∧ A i j ≠ 0 ∧ Off (transpose A) dr j i :=
  p.transposed.row_single hj low

/-- Each retained nonport row has at least two nonzero entries in retained columns. -/
def Thick (A : Matrix n n) (dr dc : List (Fin n)) (a b : Fin n) : Prop :=
  ∀ i, Inside dr a b i → 2 ≤ degree A dc i

theorem CrossOn.find_row (p : CrossOn A dr dc a b c) (thin : ¬ Thick A dr dc a b) :
    ∃ i j, Inside dr a b i ∧ Inside dc a b j ∧ Off A dc i j := by
  apply Classical.byContradiction
  intro noPair
  apply thin
  intro i hi
  by_cases low : degree A dc i ≤ 1
  · obtain ⟨j, hj, _, off⟩ := p.row_single hi low
    exact False.elim (noPair ⟨i, j, hi, hj, off⟩)
  · omega

theorem internal_degrees (h : Thick A dr dc a b) :
    ∀ u, u ∈ remaining (b :: a :: dr) → 2 ≤ degree A dc u := by
  intro u hu
  have out := (mem_remaining (b :: a :: dr) u).mp hu
  apply h
  exact ⟨fun bad => out (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ bad)),
    fun ua => out (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl ua))),
    fun ub => out (List.mem_cons.mpr (.inl ub))⟩

theorem CrossOn.dense (p : CrossOn A dr dc a b c) (h : Thick A dr dc a b) :
    2 * (remaining dr).length ≤ support A dr dc + 2 := by
  have hb : b ∉ a :: dr := by simp [Ne.symm p.distinct, p.rb]
  have la := size_step dr a p.ra
  have lb := size_step (a :: dr) b hb
  have va := p.positive p.ra
  have vb := p.positive p.rb
  have rest : 2 * (remaining (b :: a :: dr)).length ≤ support A (b :: a :: dr) dc :=
    mass_ge_two _ (degree A dc) (internal_degrees h)
  rw [support_row A dr dc a p.ra, support_row A (a :: dr) dc b hb]
  omega

/-- Each port row has degree one and every retained nonport row has degree two. -/
def Tight (A : Matrix n n) (dr dc : List (Fin n)) (a b : Fin n) : Prop :=
  degree A dc a = 1 ∧ degree A dc b = 1 ∧
    ∀ i, Inside dr a b i → degree A dc i = 2

theorem CrossOn.tight (p : CrossOn A dr dc a b c) (h : Thick A dr dc a b)
    (eq : 2 * (remaining dr).length = support A dr dc + 2) :
    Tight A dr dc a b := by
  have hb : b ∉ a :: dr := by simp [Ne.symm p.distinct, p.rb]
  have la := size_step dr a p.ra
  have lb := size_step (a :: dr) b hb
  have va := p.positive p.ra
  have vb := p.positive p.rb
  have rest : 2 * (remaining (b :: a :: dr)).length ≤ support A (b :: a :: dr) dc :=
    mass_ge_two _ (degree A dc) (internal_degrees h)
  rw [support_row A dr dc a p.ra, support_row A (a :: dr) dc b hb] at eq
  have equality : support A (b :: a :: dr) dc = 2 * (remaining (b :: a :: dr)).length := by
    omega
  unfold Tight
  refine ⟨by omega, by omega, ?_⟩
  intro u hu
  exact mass_eq_two _ (degree A dc) (internal_degrees h) equality u
    ((mem_remaining (b :: a :: dr) u).mpr (by simp [hu.neB, hu.neA, hu.kept]))

/-- At order seven a counterexample without an internal leaf would have
exactly twelve nonzeros, with both degree sequences determined. -/
theorem CrossOn.seven (p : CrossOn A dr dc a b c) (hr : Thick A dr dc a b)
    (hc : Thick (transpose A) dc dr a b) (seven : (remaining dr).length = 7)
    (bad : support A dr dc < (remaining dr).length + 6) :
    support A dr dc = 12 ∧ Tight A dr dc a b ∧ Tight (transpose A) dc dr a b := by
  have d := p.dense hr
  have eq : 2 * (remaining dr).length = support A dr dc + 2 := by omega
  have eq' : 2 * (remaining dc).length = support (transpose A) dc dr + 2 := by
    rw [← p.square, ← support_transpose A dr dc]
    exact eq
  exact ⟨by omega, p.tight hr eq, p.transposed.tight hc eq'⟩

/-- The remaining small-order obligation uses actual retained submatrices,
with arbitrary integer transfer and both port labels fixed. -/
def CoreBound (A : Matrix n n) (a b : Fin n) : Prop :=
  ∀ (r s : List (Fin n)) (z : Int), PortOn A r s a b z →
    (remaining r).length ≤ 7 → Thick A r s a b → Thick (transpose A) s r a b →
    (remaining r).length + 6 ≤ support A r s

/-- Induction on the retained size. A thick row side alone suffices
from order eight on. Only small cores with neither kind of leaf remain. -/
theorem PortOn.lower_of_core (p : PortOn A dr dc a b c) (core : CoreBound A a b) :
    (remaining dr).length + 6 ≤ support A dr dc := by
  have aux (N : Nat) (r s : List (Fin n)) (z : Int) (q : PortOn A r s a b z)
      (bound : (remaining r).length ≤ N) :
      (remaining r).length + 6 ≤ support A r s := by
    induction N generalizing r s z with
    | zero =>
      have pos := size_step r a q.ra
      omega
    | succ N ih =>
      have step (u v : Fin n) (hu : Inside r a b u) (hv : Inside s a b v)
          (h : Forced A r s u v) : (remaining r).length + 6 ≤ support A r s := by
        obtain ⟨_, d, _, q', lr, _, drop⟩ := q.peel hu hv h
        have small := ih (u :: r) (v :: s) d q' (by omega)
        omega
      by_cases hr : Thick A r s a b
      · by_cases hc : Thick (transpose A) s r a b
        · by_cases small : (remaining r).length ≤ 7
          · exact core r s z q small hr hc
          · have dense := q.toCrossOn.dense hr
            omega
        · obtain ⟨v, u, hv, hu, off⟩ := q.toCrossOn.transposed.find_row hc
          exact step u v hu hv (Or.inr off)
      · obtain ⟨u, v, hu, hv, off⟩ := q.toCrossOn.find_row hr
        exact step u v hu hv (Or.inl off)
  exact aux (remaining dr).length dr dc c p (Nat.le_refl _)

theorem lower_of_core (p : Port A a b c) (core : CoreBound A a b) :
    n + 6 ≤ nonzeroCount A := by
  have h := (of_port p).lower_of_core core
  rw [remaining_nil, List.length_finRange, support_nil] at h
  exact h

/-- If the smaller matrix satisfies the target bound, equality above
forces both tails to vanish and equality to descend. -/
theorem PortOn.rigid (p : PortOn A dr dc a b c)
    (hi : Inside dr a b i) (hj : Inside dc a b j) (forced : Forced A dr dc i j)
    (eq : support A dr dc = (remaining dr).length + 6)
    (lower : (remaining (i :: dr)).length + 6 ≤ support A (i :: dr) (j :: dc)) :
    Off A dc i j ∧ Off (transpose A) dr j i ∧
    support A (i :: dr) (j :: dc) = (remaining (i :: dr)).length + 6 := by
  obtain ⟨nz, _, _, _, lr, _, drop⟩ := p.peel hi hj forced
  have tails := (drop_one_iff A dr dc i j hi.kept hj.kept nz).mp (by omega)
  exact ⟨tails.1, tails.2, by omega⟩

end PortPermanent.Peel
end
