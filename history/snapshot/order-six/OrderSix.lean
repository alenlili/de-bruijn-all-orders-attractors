import Std

/-!
# Order six de Bruijn cycles and minimum string attractors

Lean 4.24.0. All positions, including the cut, are zero based.
The main theorem is `OrderSix.orderSix` at the end of the file.
The word `tour q` is independent of the cut.
-/

namespace OrderSix

/-! ## Emitted symbols, closed walks and insertion -/

section

/- All indices are zero based. A walk stores just the emitted letters.
   Appending the terminal vertex exposes the last windows. -/

abbrev W := List Nat

def Over (q : Nat) (w : W) := ∀ x ∈ w, x < q
def Uses (s : Nat) (w : W) := Over s w ∧ ∀ x, x < s → x ∈ w
def Closed (v t : W) := v <+: t ++ v
def Visit (v t : W) (i : Nat) (w : W) :=
  i < t.length ∧ w.length ≤ v.length + 1 ∧ w <+: t.drop i ++ v
def Found (v t w : W) := ∃ i, Visit v t i w

variable {v t w u b c z : W} {i j n m p s q k : Nat}

theorem Closed.join (a : Closed v t) (d : Closed v b) : Closed v (t ++ b) := by
  unfold Closed at *
  rw [List.append_assoc]
  exact a.trans ((List.prefix_append_right_inj _).mpr d)

theorem Visit.map (f : Nat → Nat) (a : Visit v t i w) :
    Visit (v.map f) (t.map f) i (w.map f) := by
  refine ⟨by simpa using a.1, by simpa using a.2.1, ?_⟩
  simpa only [List.map_append, List.map_drop] using List.IsPrefix.map f a.2.2

theorem Closed.map (f : Nat → Nat) (a : Closed v t) :
    Closed (v.map f) (t.map f) := by
  unfold Closed at *
  simpa using List.IsPrefix.map f a

theorem Visit.front (a : Visit v t i w) (d : Closed v b) :
    Visit v (t ++ b) i w := by
  refine ⟨by have := a.1; simp; omega, a.2.1, ?_⟩
  rw [List.drop_append_of_le_length (Nat.le_of_lt a.1), List.append_assoc]
  exact a.2.2.trans ((List.prefix_append_right_inj _).mpr d)

theorem Visit.back (a : Visit v t i w) (b : W) :
    Visit v (b ++ t) (b.length + i) w := by
  refine ⟨by simpa using a.1, a.2.1, ?_⟩
  simpa [← List.drop_drop] using a.2.2

theorem Visit.shorter (a : Visit v t i w) (h : u <+: w) : Visit v t i u :=
  ⟨a.1, Nat.le_trans h.length_le a.2.1, h.trans a.2.2⟩

/-- A subwalk at a fixed offset. -/
def Placed (v t z b : W) (p : Nat) :=
  p + t.length ≤ b.length ∧ ∀ {i w}, Visit v t i w → Visit z b (p+i) w

theorem Placed.lift (h : Placed v t z b p) (a : Visit v t i w) :
    Visit z b (p+i) w := h.2 a

theorem Placed.found (h : Placed v t z b p) (a : Found v t w) : Found z b w :=
  let ⟨_, h'⟩ := a
  ⟨_, h.lift h'⟩

theorem Placed.thenAt {x : W} (a : Placed v t z b p) (d : Placed z b u x j) :
    Placed v t u x (j+p) := by
  have := a.1
  have := d.1
  refine ⟨by omega, ?_⟩
  intro i w h
  rw [Nat.add_assoc]
  exact d.lift (a.lift h)

theorem placeLeft (t : W) (d : Closed v b) : Placed v t v (t ++ b) 0 := by
  refine ⟨by simp, ?_⟩
  intro i w h
  simpa using h.front d

theorem placeRight (v b t : W) : Placed v t v (b ++ t) b.length :=
  ⟨by simp, fun h => h.back b⟩

def splice (t : W) (i : Nat) (b : W) := t.take i ++ (b ++ t.drop i)
def bump (i l j : Nat) := if j < i then j else j+l

theorem bump_strict (i l : Nat) (h : j < k) : bump i l j < bump i l k := by
  unfold bump
  split <;> split <;> omega

@[simp] theorem splice_length (t b : W) (i : Nat) :
    (splice t i b).length = t.length + b.length := by
  simp [splice]
  omega

/-- Inserting at a matching vertex preserves the old prefix up to that vertex. -/
theorem splice_common (h : Visit v t i z) (d : Closed z b) :
    t.take i ++ z <+: splice t i b ++ v := by
  simp only [splice, List.append_assoc, List.prefix_append_right_inj]
  exact List.IsPrefix.trans d ((List.prefix_append_right_inj _).mpr h.2.2)

theorem splice_closed (a : Closed v t) (h : Visit v t i z)
    (e : z.length = v.length) (d : Closed z b) : Closed v (splice t i b) := by
  have old : t.take i ++ z <+: t ++ v := by
    have r := (List.prefix_append_right_inj (t.take i)).mpr h.2.2
    rwa [← List.append_assoc, List.take_append_drop] at r
  exact (List.prefix_of_prefix_length_le a old (by simp [e])).trans (splice_common h d)

theorem splice_place (h : Visit v t i z) (e : z.length = v.length)
    (b : W) : Placed z b v (splice t i b) i := by
  have hi := h.1
  refine ⟨by rw [splice_length]; omega, ?_⟩
  intro j w a
  have hj := a.1
  refine ⟨by rw [splice_length]; omega, by rw [← e]; exact a.2.1, ?_⟩
  have eq : (t.take i).length = i := by simp; omega
  rw [splice, ← List.drop_drop]
  have r : (t.take i ++ (b ++ t.drop i)).drop i = b ++ t.drop i := by
    simpa only [eq] using List.drop_left (l₁ := t.take i) (l₂ := b ++ t.drop i)
  rw [r, List.drop_append_of_le_length (Nat.le_of_lt hj), List.append_assoc]
  exact a.2.2.trans ((List.prefix_append_right_inj _).mpr h.2.2)

theorem Visit.afterSplice (a : Visit v t j w) (h : Visit v t i z)
    (e : z.length = v.length) (d : Closed z b) :
    Visit v (splice t i b) (bump i b.length j) w := by
  have hi := h.1
  have hj := a.1
  have ew := a.2.1
  have eq : (t.take i).length = i := by simp; omega
  refine ⟨by rw [splice_length]; unfold bump; split <;> omega, ew, ?_⟩
  unfold bump
  split
  next lt =>
    rw [splice, List.drop_append_of_le_length (by omega : j ≤ (t.take i).length),
      List.append_assoc, List.append_assoc]
    have old : (t.take i).drop j ++ z <+: t.drop j ++ v := by
      have r := (List.prefix_append_right_inj ((t.take i).drop j)).mpr h.2.2
      have de : (t.take i).drop j ++ t.drop i = t.drop j := by
        rw [← List.drop_append_of_le_length (by omega : j ≤ (t.take i).length),
          List.take_append_drop]
      rwa [← List.append_assoc, de] at r
    apply List.IsPrefix.trans (List.prefix_of_prefix_length_le a.2.2 old (by simp; omega))
    exact (List.prefix_append_right_inj _).mpr
      (List.IsPrefix.trans d ((List.prefix_append_right_inj _).mpr h.2.2))
  next ge =>
    have r : splice t i b = (t.take i ++ b) ++ t.drop i := by simp [splice]
    have el : (t.take i ++ b).length = i + b.length := by simp [eq]
    rw [r, show j + b.length = (t.take i ++ b).length + (j - i) by omega,
      ← List.drop_drop, List.drop_left, List.drop_drop, Nat.add_sub_of_le (by omega : i ≤ j)]
    exact a.2.2

/- Growing the alphabet by one symbol at a time. The second argument of f
   is the number of larger symbols still available. -/
def chain (f : Nat → Nat → W) (a : Nat) : Nat → W
  | 0 => []
  | r+1 => f a r ++ chain f (a+1) r

def total (F : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r+1 => F r + total F r

variable {f : Nat → Nat → W} {a r y : Nat}

theorem chain_length {F : Nat → Nat}
    (h : ∀ x j, (f x j).length = F j) (a r : Nat) :
    (chain f a r).length = total F r := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih => simp [chain, total, h, ih]

theorem chain_closed (h : ∀ x j, Closed v (f x j)) (a r : Nat) :
    Closed v (chain f a r) := by
  induction r generalizing a with
  | zero => exact List.prefix_rfl
  | succ r ih => exact (h a r).join (ih _)

theorem chain_place (h : ∀ x j, Closed v (f x j)) (ha : a ≤ y) (hr : y < a + r) :
    ∃ p, Placed v (f y (a+r-1-y)) v (chain f a r) p ∧
      ∀ d m, (∀ x j, (f x j).length % m = d % m) → p % m = ((y-a)*d) % m := by
  induction r generalizing a with
  | zero => omega
  | succ r ih =>
    rw [chain]
    by_cases e : y = a
    · subst y
      rw [show a + (r+1) - 1 - a = r by omega]
      exact ⟨0, placeLeft _ (chain_closed h _ _), by simp⟩
    obtain ⟨p, hp, hd⟩ := ih (a:=a+1) (by omega) (by omega)
    rw [show a + (r+1) - 1 - y = a+1+r-1-y by omega]
    refine ⟨_, hp.thenAt (placeRight _ _ _), ?_⟩
    intro d m hm
    rw [show y-a = y-(a+1)+1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_mod,
      hm, hd d m hm, Nat.add_comm (d % m), ← Nat.add_mod]

/- Number of distinct elements bounded by the length of any covering list. -/
theorem cover_count {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length ∧ (ys.length ≤ xs.length → ys.Nodup ∧ ys ⊆ xs) := by
  induction xs generalizing ys with
  | nil =>
    refine ⟨Nat.zero_le _, ?_⟩
    intro le
    have : ys = [] := List.length_eq_zero_iff.mp (by simpa using le)
    simp [this]
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp nd
    have hy := sub (by simp : x ∈ x::xs)
    have sub' : xs ⊆ ys.erase x := by
      intro a ha
      exact (List.mem_erase_of_ne (by intro e; subst a; contradiction : a ≠ x)).mpr
        (sub (by simp [ha]))
    obtain ⟨le, eq⟩ := ih hn sub'
    have el := List.length_erase_of_mem hy
    simp only [List.length_cons]
    have yl := List.length_pos_of_mem hy
    refine ⟨by omega, fun h => ?_⟩
    obtain ⟨n, ss⟩ := eq (by omega)
    have perm := List.perm_cons_erase hy
    have nx : x ∉ ys.erase x := fun h' => hx (ss h')
    exact ⟨((List.nodup_cons.mpr ⟨nx, n⟩).perm perm.symm),
      fun _ h' => (List.cons_subset_cons _ ss) (perm.subset h')⟩

def label (A : W) (i : Nat) := A[i]?.getD 0

theorem name_at {A : W} {x : Nat} (h : x ∈ A) : label A (A.idxOf x) = x := by
  induction A with
  | nil => simp at h
  | cons a A ih =>
    by_cases e : a = x
    · subst a; simp [label]
    · have ne : x ≠ a := Ne.symm e
      simp only [List.mem_cons, ne, false_or] at h
      simpa [label, List.idxOf_cons, beq_eq_false_iff_ne.mpr e] using ih h

theorem all_ranks {A : W} (nd : A.Nodup) (h : i < A.length) :
    ∃ x ∈ A, A.idxOf x = i := by
  induction A generalizing i with
  | nil => simp at h
  | cons a A ih =>
    cases i with
    | zero => exact ⟨a, by simp, by simp⟩
    | succ i =>
      obtain ⟨na, nd⟩ := List.nodup_cons.mp nd
      obtain ⟨x, hx, eq⟩ := ih nd (by simpa using h)
      have ne : a ≠ x := by intro e; subst a; contradiction
      exact ⟨x, by simp [hx], by simp [List.idxOf_cons, beq_eq_false_iff_ne.mpr ne, eq]⟩

theorem normalize (h : Over q w) :
    ∃ A u : W, A.Pairwise (· < ·) ∧ Over q A ∧ A.length ≤ w.length ∧
      u.length = w.length ∧ Uses A.length u ∧ u.map (label A) = w := by
  let A := (List.range q).filter (fun x => decide (x ∈ w))
  have mem : ∀ x, x ∈ A ↔ x ∈ w := by
    intro x
    simp only [A, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨And.right, fun hx => ⟨h x hx, hx⟩⟩
  have inc : A.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have nd : A.Nodup := inc.imp (fun a => Nat.ne_of_lt a)
  refine ⟨A, w.map A.idxOf, inc, fun x hx => h x ((mem x).mp hx),
    (cover_count nd (fun {x} hx => (mem x).mp hx)).1, List.length_map _, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    exact List.idxOf_lt_length_of_mem ((mem x).mpr hx)
  · intro i hi
    obtain ⟨x, hx, he⟩ := all_ranks nd hi
    exact List.mem_map.mpr ⟨x, (mem x).mp hx, he⟩
  · rw [List.map_map]
    exact (List.map_congr_left (g := id)
      (fun x hx => name_at ((mem x).mpr hx))).trans (List.map_id _)

end

/-! ## Linear words, marks and the lower bound -/

section

variable {v t w u b c z T M : W} {i j n m p s q k l x a r d : Nat}

/-- All words of length n, used only in the counting proofs. -/
def language (q : Nat) : Nat → List W
  | 0 => [[]]
  | n+1 => (List.range q).flatMap (fun a => (language q n).map (a :: ·))

theorem lang_len (q n : Nat) : (language q n).length = q^n := by
  induction n with
  | zero => simp [language]
  | succ n ih =>
    simp [language, List.length_flatMap, ih, List.map_const', Nat.pow_succ']

theorem lang_mem : w ∈ language q n ↔ w.length = n ∧ Over q w := by
  induction n generalizing w with
  | zero => simp [language]; intro e; simp [e, Over]
  | succ n ih =>
    cases w with
    | nil => simp [language]
    | cons a w =>
      simp only [language, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        ih, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨x,hx,t,⟨len,h⟩,rfl,rfl⟩
        refine ⟨len, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hx
        · exact h _ hy
      · rintro ⟨len,h⟩
        exact ⟨a,h a (by simp),w,⟨len,fun x hx => h _ (by simp [hx])⟩,rfl,rfl⟩

theorem lang_nd (q n : Nat) : (language q n).Nodup := by
  induction n with
  | zero => simp [language]
  | succ n ih =>
    rw [language, List.Nodup, List.pairwise_flatMap]
    refine ⟨fun a _ => List.Pairwise.map _ (fun _ _ ne eq => ne (List.cons.inj eq).2) ih, ?_⟩
    apply List.nodup_range.imp
    intro a b ne x hx y hy eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact ne (List.cons.inj eq).1

def window (T : W) (i k : Nat) := (T.drop i).take k
def windows (T : W) (n : Nat) :=
  (List.range (T.length + 1 - n)).map (fun i => window T i n)

/-- The linear de Bruijn property, including multiplicity one. -/
structure DeBruijn (q n : Nat) (T : W) : Prop where
  len : T.length = q^n + (n-1)
  alphabet : Over q T
  once : (windows T n).Nodup
  all : ∀ w, w ∈ windows T n ↔ w.length = n ∧ Over q w

def Occurs (T : W) (i : Nat) (w : W) := i + w.length ≤ T.length ∧ w <+: T.drop i
def Hit (M : W) (i k : Nat) := ∃ p ∈ M, i ≤ p ∧ p < i+k
def Covered (T M w : W) := ∃ i, Occurs T i w ∧ Hit M i w.length
def Attractor (scope : Nat → Prop) (T M : W) :=
  ∀ w, scope w.length → ∀ i, Occurs T i w → Covered T M w
def Legal (T M : W) := M.Nodup ∧ Over T.length M
def Minimum (scope : Nat → Prop) (T M : W) :=
  Legal T M ∧ Attractor scope T M ∧
  ∀ S, Legal T S → Attractor scope T S → M.length ≤ S.length

def marks (n : Nat) (T : W) := (List.range (T.length/n)).map (fun i => (i+1)*n-1)
def sharp (n k : Nat) := k = n
def ordinary (n k : Nat) := 0 < k ∧ k ≤ n
def full (k : Nat) := 0 < k

structure Optimal (q n : Nat) (T : W) : Prop where
  db : DeBruijn q n T
  count : (marks n T).length = (q^n + (n-1))/n
  exactOrder : Minimum (sharp n) T (marks n T)
  bounded : Minimum (ordinary n) T (marks n T)
  unbounded : Minimum full T (marks n T)

theorem Occurs.over (h : Occurs T i w) (ht : Over q T) : Over q w :=
  fun _ hx => ht _ (List.mem_of_mem_drop (h.2.subset hx))

theorem Occurs.sub (h : Occurs T i w) (e : j + u.length ≤ w.length)
    (p : u <+: w.drop j) : Occurs T (i+j) u := by
  have hl := h.1
  refine ⟨by omega, ?_⟩
  rw [← List.drop_drop]
  obtain ⟨a,eq⟩ := h.2
  rw [← eq, List.drop_append_of_le_length (by omega : j ≤ w.length)]
  exact List.prefix_append_of_prefix p

theorem mem_windows : w ∈ windows T n ↔ w.length = n ∧ ∃ i, Occurs T i w := by
  simp only [windows, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have len : (window T i n).length = n := by simp [window]; omega
    exact ⟨len,i,by omega,List.take_prefix _ _⟩
  · rintro ⟨el,i,le,h⟩
    refine ⟨i, by omega, ?_⟩
    rw [← el]
    exact (List.prefix_iff_eq_take.mp h).symm

theorem deBruijn_of_all (hn : 0 < n) (len : T.length = q^n + (n-1))
    (pos : 0 < q^n)
    (all : ∀ w : W, w.length = n → Over q w → ∃ i, Occurs T i w) :
    DeBruijn q n T := by
  have cov : language q n ⊆ windows T n := by
    intro w hw
    obtain ⟨e,h⟩ := lang_mem.mp hw
    exact mem_windows.mpr ⟨e,all w e h⟩
  have eq : (windows T n).length = (language q n).length := by
    simp [windows,lang_len,len]; omega
  obtain ⟨nd,sub⟩ := (cover_count (lang_nd q n) cov).2 (Nat.le_of_eq eq)
  refine ⟨len,?_,nd,fun w => ⟨fun h => lang_mem.mp (sub h),fun h => cov (lang_mem.mpr h)⟩⟩
  intro x hx
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  let i := min a.length (q^n-1)
  have le : i ≤ a.length := Nat.min_le_left _ _
  have hi : i < (a ++ x::b).length + 1 - n := by unfold i; omega
  have hw : window (a ++ x::b) i n ∈ windows (a ++ x::b) n :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  apply (lang_mem.mp (sub hw)).2 x
  have hpos : a.length - i < n := by
    simp only [List.length_append, List.length_cons] at len
    unfold i; omega
  rw [window, List.drop_append_of_le_length le]
  have e : n = (a.drop i).length + (n - (a.drop i).length) := by simp; omega
  have h : 0 < n - (a.drop i).length := by simp; omega
  rw [e, List.take_append, Nat.add_sub_cancel_left, List.take_of_length_le (by omega)]
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  rw [hj]
  simp

theorem DeBruijn.exists_word (db : DeBruijn q n T) (e : w.length = n) (h : Over q w) :
    ∃ i, Occurs T i w := (mem_windows.mp ((db.all w).mpr ⟨e,h⟩)).2

/-- All n-windows hit by a mark occur in a list of length n. -/
def near (T : W) (n p : Nat) :=
  (List.range n).map (fun j => window T (p-j) n)

theorem bound (db : DeBruijn q n T) (h : Attractor (sharp n) T M) :
    q^n ≤ M.length*n := by
  have sub : language q n ⊆ M.flatMap (near T n) := by
    intro w hw
    obtain ⟨e,ov⟩ := lang_mem.mp hw
    obtain ⟨i,hi⟩ := db.exists_word e ov
    obtain ⟨j,hj,p,hp,le,lt⟩ := h w e i hi
    refine List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr
      ⟨p-j,List.mem_range.mpr (by omega),?_⟩⟩
    unfold window
    rw [show p-(p-j) = j by omega, ← e]
    exact (List.prefix_iff_eq_take.mp hj.2).symm
  have el : (M.flatMap (near T n)).length = M.length*n := by
    clear sub h
    induction M with
    | nil => simp
    | cons a M ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have eq : (near T n a).length = n := by simp [near]
      rw [eq, Nat.add_comm]
      exact congrArg (· + n) ih
  rw [← el, ← lang_len]
  exact (cover_count (lang_nd q n) sub).1

theorem legal_marks (hn : 0 < n) (T : W) : Legal T (marks n T) := by
  constructor
  · apply List.Pairwise.map _ _ List.pairwise_lt_range
    intro a b h
    have lt := Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ h) hn
    have pos := Nat.mul_pos (Nat.succ_pos a) hn
    change (a.succ*n-1) ≠ (b.succ*n-1)
    omega
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have le := Nat.mul_le_mul_right n (List.mem_range.mp hi)
  have := Nat.div_mul_le_self T.length n
  have := Nat.mul_pos (Nat.succ_pos i) hn
  change i.succ*n-1 < _
  omega

theorem regular_hit (hn : 0 < n) (ht : i+k ≤ T.length) (hr : n ≤ i%n + k) :
    Hit (marks n T) i k := by
  have a := Nat.div_add_mod i n
  have b := Nat.mod_lt i hn
  have e : (i/n+1)*n = n*(i/n)+n := by rw [Nat.succ_mul, Nat.mul_comm (i/n)]
  exact ⟨_,List.mem_map.mpr ⟨i/n,List.mem_range.mpr ((Nat.le_div_iff_mul_le hn).mpr
    (by omega : (i/n+1)*n ≤ T.length)),rfl⟩,by omega,by omega⟩

theorem optimal_of_full (hn : 0 < n) (db : DeBruijn q n T)
    (hf : Attractor full T (marks n T)) : Optimal q n T := by
  have count : (marks n T).length = (q^n + (n-1))/n := by simp [marks,db.len]
  have am : ∀ kind : Nat → Prop, kind n → (∀ k, kind k → 0 < k) → Minimum kind T (marks n T) := by
    intro kind atn pos
    refine ⟨legal_marks hn _,fun w h => hf w (pos _ h),?_⟩
    intro S _ hit
    have b := bound db (M:=S) (fun w e => hit w (by unfold sharp at e; rwa [e]))
    rw [count]
    have lt : (q^n + (n-1))/n < S.length+1 := by
      rw [Nat.div_lt_iff_lt_mul hn, Nat.succ_mul]
      omega
    omega
  exact ⟨db,count,am _ rfl (by intro k e; unfold sharp at e; rwa [e]),
    am _ ⟨hn,Nat.le_refl n⟩ (fun _ h => h.1), am _ hn (fun _ h => h)⟩

end

/-! ## Certificates for finite alphabets -/

section

variable {v t w u b c z : W} {i j n m p s q k l x : Nat}

/- Bit i of a set of words means exactly the word of base-s value i.
   Only words with a fixed length go into a given set. -/
def number (s : Nat) : W → Nat
  | [] => 0
  | a::w => a * s^w.length + number s w

theorem digit_bound (h : Over s w) : number s w < s^w.length := by
  induction w with
  | nil => simp [number]
  | cons a w ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    have le := Nat.mul_le_mul_right (s^w.length) ha
    rw [Nat.succ_mul] at le
    simp only [number, List.length_cons, Nat.pow_succ, Nat.mul_comm (s^w.length)]
    omega

theorem digits_unique (hu : Over s u) (hw : Over s w) (e : u.length = w.length)
    (g : number s u = number s w) : u = w := by
  induction u generalizing w with
  | nil => simpa using e.symm
  | cons a u ih =>
    cases w with
    | nil => simp at e
    | cons b w =>
      have h1 : Over s u := fun x hx => hu x (by simp [hx])
      have h2 : Over s w := fun x hx => hw x (by simp [hx])
      simp only [List.length_cons, Nat.add_right_cancel_iff] at e
      have h3 := digit_bound h1
      rw [e] at h3
      have h4 := digit_bound h2
      simp only [number, e] at g
      have eq : a = b := by
        rcases Nat.lt_trichotomy a b with lt|eq|gt
        · have le := Nat.mul_le_mul_right (s^w.length) lt
          rw [Nat.succ_mul] at le
          omega
        · exact eq
        · have le := Nat.mul_le_mul_right (s^w.length) gt
          rw [Nat.succ_mul] at le
          omega
      subst b
      rw [ih h1 h2 e (Nat.add_left_cancel g)]

def flag (s : Nat) (w : W) : Nat :=
  if w.all (fun a => decide (a < s)) then 1 <<< number s w else 0

theorem flag_eq (hu : Over s u) (e : u.length = w.length)
    (h : (flag s w).testBit (number s u)) : u = w := by
  unfold flag at h
  split at h
  next hw =>
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact digits_unique hu (fun a ha => of_decide_eq_true (List.all_eq_true.mp hw a ha)) e h.symm
  next => simp at h

def unionBits {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a::as => f a ||| unionBits f as

theorem union_mem {α : Type} {f : α → Nat} {as : List α}
    (h : (unionBits f as).testBit i) : ∃ a ∈ as, (f a).testBit i := by
  induction as with
  | nil => simp [unionBits] at h
  | cons a as ih =>
    rw [unionBits, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨b, hb, h'⟩ := ih h
      exact ⟨b, by simp [hb], h'⟩

/-- All length-k words avoiding x, formed by prepending each allowed digit. -/
def avoids (s x : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => unionBits (fun a => if a = x then 0 else
      avoids s x k <<< (a * s^k)) (List.range s)

theorem avoids_sound (h : (avoids s x k).testBit i) :
    ∃ w : W, Over s w ∧ w.length = k ∧ number s w = i ∧ x ∉ w := by
  induction k generalizing i with
  | zero =>
    have eq : i = 0 := by
      change (2^0 : Nat).testBit i = true at h
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact h.symm
    exact ⟨[], by simp [Over], rfl, eq.symm, by simp⟩
  | succ k ih =>
    rw [avoids] at h
    obtain ⟨a, ha, h⟩ := union_mem h
    simp only [List.mem_range] at ha
    by_cases e : a = x
    · simp [e] at h
    simp only [if_neg e, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, el, he, hn⟩ := ih h.2
    refine ⟨a::w, ?_, by simp [el], ?_, by simp [Ne.symm e, hn]⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|h'
      · exact ha
      · exact hw y h'
    · simp only [number, el, he]
      exact Nat.add_sub_of_le h.1

def complete (s k bits : Nat) :=
  (bits ||| unionBits (fun x => avoids s x k) (List.range s)) =
    (1 <<< (s^k)) - 1

theorem full_bit (hu : Uses s u) (e : u.length = k) (hc : complete s k bts) :
    bts.testBit (number s u) := by
  have bound := digit_bound hu.1
  rw [e] at bound
  have h := congrArg (fun z : Nat => z.testBit (number s u)) hc
  simp only [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.testBit_two_pow_sub_one, bound, decide_true, Bool.or_eq_true] at h
  rcases h with h|h
  · exact h
  obtain ⟨a, ha, h'⟩ := union_mem h
  obtain ⟨w, hw, el, he, hn⟩ := avoids_sound h'
  rw [digits_unique hw hu.1 (el.trans e.symm) he] at hn
  exact False.elim (hn (hu.2 a (List.mem_range.mp ha)))

/- Store the literal template in decimal with step zero in the units place.
   Fixed lengths retain leading zeroes. -/
def readDigits : Nat → Nat → W
  | 0, _ => []
  | n+1, x => x%10 :: readDigits n (x/10)

@[simp] theorem read_length (k x : Nat) : (readDigits k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [readDigits, ih]

theorem read_add (i k x : Nat) :
    readDigits (i+k) x = readDigits i x ++ readDigits k (x/10^i) := by
  induction i generalizing x with
  | zero => simp [readDigits]
  | succ i ih =>
    rw [Nat.succ_add, readDigits, readDigits, ih, Nat.div_div_eq_div_mul, Nat.pow_succ']
    rfl

structure Block where
  text : Nat
  len : Nat
  order : Nat

namespace Block
def body (B : Block) := readDigits B.len B.text
def part (B : Block) (i k : Nat) := readDigits k (B.text / 10^i)
def root (B : Block) := B.part B.len (B.order-1)

variable {B : Block}
@[simp] theorem body_len (B : Block) : B.body.length = B.len := read_length _ _
@[simp] theorem part_len (B : Block) (i k : Nat) : (B.part i k).length = k := read_length _ _
@[simp] theorem root_len (B : Block) : B.root.length = B.order - 1 := part_len _ _ _

theorem visit (hi : i < B.len) (hk : k ≤ B.order) :
    Visit B.root B.body i (B.part i k) := by
  refine ⟨by simpa using hi, by simp; omega, ?_⟩
  rw [← List.drop_append_of_le_length (by simp; omega : i ≤ B.body.length)]
  unfold body root part
  rw [← read_add, show B.len + (B.order-1) = i+(k+(B.len+(B.order-1)-i-k)) by omega,
    read_add i]
  have cut : ∀ t : W, (readDigits i B.text ++ t).drop i = t := by
    intro t
    simpa only [read_length] using List.drop_left (l₁ := readDigits i B.text) (l₂ := t)
  rw [cut, read_add k]
  exact List.prefix_append _ _

theorem closed (hi : 0 < B.len) (e : B.part 0 (B.order-1) = B.root) :
    Closed B.root B.body := by
  have h := (visit hi (Nat.sub_le B.order 1)).2.2
  rwa [e, List.drop_zero] at h

/-- A balanced union keeps kernel reduction depth small on the long walks. -/
def sweep (f : Nat → Nat) : Nat → Nat → Nat
  | 0, a => f a
  | d+1, a => sweep f d (2*a) ||| sweep f d (2*a+1)

theorem sweep_mem {f : Nat → Nat} {d a : Nat} (h : (sweep f d a).testBit i) :
    ∃ j, (f j).testBit i := by
  induction d generalizing a with
  | zero => exact ⟨a, h⟩
  | succ d ih =>
    rw [sweep, Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (fun r => ih r) (fun r => ih r)

def edgeBits (B : Block) (s d : Nat) :=
  sweep (fun i => if i < B.len then flag s (B.part i B.order) else 0) d 0

theorem edges {d : Nat} (hc : complete s B.order (B.edgeBits s d))
    (hu : Uses s u) (e : u.length = B.order) : Found B.root B.body u := by
  obtain ⟨i, h⟩ := sweep_mem (full_bit hu e hc)
  by_cases hi : i < B.len
  · simp only [if_pos hi] at h
    rw [flag_eq hu.1 (e.trans (part_len B i _).symm) h]
    exact ⟨i, visit hi (Nat.le_refl _)⟩
  · simp [hi] at h

end Block

end

/-! ## Distances between prefix visits -/

section

variable {v t w u b c z : W} {i j n m p s q k l x a r : Nat}

theorem Found.map (f : Nat → Nat) (h : Found v t w) :
    Found (v.map f) (t.map f) (w.map f) :=
  let ⟨_, he⟩ := h
  ⟨_, he.map f⟩

def low (n k : Nat) := if n = 4 then 2 else n - k
def Gap (n k i j : Nat) :=
  i < j ∧ low n k ≤ (j-i)%n ∧ (j-i)%n ≤ k
def Pair (n : Nat) (v t w : W) :=
  ∃ i j, Visit v t i w ∧ Visit v t j w ∧ Gap n w.length i j

theorem Pair.map (f : Nat → Nat) (h : Pair n v t w) :
    Pair n (v.map f) (t.map f) (w.map f) := by
  obtain ⟨i,j,hi,hj,hg⟩ := h
  exact ⟨i,j,hi.map f,hj.map f,by simpa using hg⟩

theorem Placed.pair (h : Placed v t z b p) (e : Pair n v t w) : Pair n z b w := by
  obtain ⟨i,j,hi,hj,hg⟩ := e
  exact ⟨_,_,h.lift hi,h.lift hj,by simpa [Gap, show p+j-(p+i) = j-i by omega] using hg⟩

/-- An increasing change of step numbers preserving residues. -/
structure Lift (n : Nat) (v t b : W) (φ : Nat → Nat) : Prop where
  move : ∀ {i w}, Visit v t i w → Visit v b (φ i) w
  inc : ∀ {i j}, i < j → φ i < φ j
  same : ∀ i, φ i % n = i % n

variable {φ : Nat → Nat}
theorem Lift.found (h : Lift n v t b φ) (e : Found v t w) : Found v b w :=
  let ⟨_,he⟩ := e
  ⟨_,h.move he⟩

theorem residue_diff (a : i ≤ j) (b : x ≤ l) (u : i % n = x % n) (w : j % n = l % n) :
    (j-i)%n = (l-x)%n := by
  have eq : (j+x)%n = (l+i)%n := by rw [Nat.add_mod, w, ← u, ← Nat.add_mod]
  have h1 : (l+i)+(j-i) = j+x+(l-x) := by omega
  have e := congrArg (· % n) h1
  dsimp only at e
  rw [Nat.add_mod (l+i), Nat.add_mod (j+x), eq] at e
  by_cases h : n = 0
  · subst n; simp at *; omega
  have h₁ := Nat.mod_lt (j-i) (Nat.pos_of_ne_zero h)
  have h₂ := Nat.mod_lt (l-x) (Nat.pos_of_ne_zero h)
  have h₃ := Nat.mod_lt (l+i) (Nat.pos_of_ne_zero h)
  rw [Nat.add_mod_eq_sub (a := (l+i)%n) (b := (j-i)%n),
    Nat.add_mod_eq_sub (a := (l+i)%n) (b := (l-x)%n)] at e
  simp only [Nat.mod_mod] at e
  split at e <;> split at e <;> omega

theorem Lift.pair (h : Lift n v t b φ) (e : Pair n v t w) : Pair n v b w := by
  obtain ⟨i,j,hi,hj,lt,lo,up⟩ := e
  have g := h.inc lt
  have d := residue_diff (Nat.le_of_lt g) (Nat.le_of_lt lt) (h.same i) (h.same j)
  exact ⟨_,_,h.move hi,h.move hj,g,by rw [d]; exact lo,by rw [d]; exact up⟩

theorem Lift.insert (h : Lift n v t b φ) (hi : Visit v b i z)
    (e : z.length = v.length) (d : Closed z c) (l : c.length % n = 0) :
    Lift n v t (splice b i c) (bump i c.length ∘ φ) where
  move a := (h.move a).afterSplice hi e d
  inc a := bump_strict _ _ (h.inc a)
  same j := by
    simp only [Function.comp_apply, bump]
    split
    · exact h.same j
    · rw [Nat.add_mod, h.same, l, Nat.add_zero, Nat.mod_mod]

theorem liftId (n : Nat) (v t : W) : Lift n v t t id :=
  ⟨fun e => e, fun e => e, fun _ => rfl⟩

namespace Block
variable {B : Block} {ps : List (Nat × Nat)}

def pairBits (B : Block) (s k first : Nat) (ps : List (Nat × Nat)) :=
  unionBits (fun (i,j) =>
    if first ≤ i ∧ i < j ∧ j < B.len ∧ low B.order k ≤ (j-i)%B.order ∧
      (j-i)%B.order ≤ k ∧ B.part i k = B.part j k then flag s (B.part i k) else 0) ps

theorem pairsFrom (hc : complete s k (B.pairBits s k m ps)) (hk : k ≤ B.order)
    (hu : Uses s u) (e : u.length = k) :
    ∃ i j, Visit B.root B.body i u ∧ Visit B.root B.body j u ∧
      Gap B.order k i j ∧ m ≤ i := by
  obtain ⟨⟨i,j⟩, _, h⟩ := union_mem (full_bit hu e hc)
  simp only at h
  split at h
  next a =>
    obtain ⟨le,lt,bound,lo,up,eq⟩ := a
    rw [flag_eq hu.1 (e.trans (part_len B i _).symm) h]
    exact ⟨i,j,visit (by omega : i < B.len) hk,by rw [eq]; exact visit bound hk,
      ⟨lt,lo,up⟩, le⟩
  next => simp at h

theorem pairs (hc : complete s k (B.pairBits s k m ps)) (hk : k ≤ B.order)
    (hu : Uses s u) (e : u.length = k) : Pair B.order B.root B.body u := by
  obtain ⟨i,j,hi,hj,hg,_⟩ := pairsFrom hc hk hu e
  exact ⟨i,j,hi,hj,by rw [e]; exact hg⟩

end Block

end

/-! ## Attaching rotations at permutation vertices -/

section

variable {v t w u b c z : W} {i j n m p s q k l x a r d : Nat}

def wheel (v : W) (d : Nat) : W := v ++ [d]
theorem wheelClosed (v : W) (d : Nat) : Closed v (wheel v d) :=
  (List.prefix_append v [d]).trans (List.prefix_append _ _)

def wheels (v : W) (a r : Nat) := chain (fun d _ => wheel v d) a r

theorem wheels_closed (v : W) (a r : Nat) : Closed v (wheels v a r) :=
  chain_closed (fun _ _ => wheelClosed _ _) _ _

theorem wheels_length (v : W) (a r : Nat) :
    (wheels v a r).length = r*(v.length+1) := by
  unfold wheels
  induction r generalizing a with
  | zero => simp [chain]
  | succ r ih => rw [chain, List.length_append, ih, Nat.succ_mul]; simp [wheel]; omega

theorem wheel_here (v : W) (h : a ≤ d) (e : d < a+r) :
    ∃ p, Placed v (wheel v d) v (wheels v a r) p := by
  obtain ⟨_, place, _⟩ := chain_place (f := fun x _ => wheel v x)
    (fun _ _ => wheelClosed _ _) h e
  exact ⟨_, place⟩

def extend (s : Nat) (f : Nat → Nat) (d i : Nat) := if i = s then d else f i

theorem wheel_map {f : Nat → Nat} (hv : Over s v) (h : Found v (wheel v s) u) :
    Found (v.map f) (wheel (v.map f) d) (u.map (extend s f d)) := by
  have eq : v.map (extend s f d) = v.map f :=
    List.map_congr_left (fun i hi => if_neg (Nat.ne_of_lt (hv i hi)))
  have he := h.map (extend s f d)
  simp only [wheel, List.map_append, List.map_cons, List.map_nil, eq,
    show extend s f d s = d by simp [extend]] at he
  exact he

namespace Block
variable {B : Block} {is : List Nat} {f : Nat → Nat}

def vertex (B : Block) (i : Nat) := B.part i (B.order-1)

def ringBits (B : Block) (s : Nat) (is : List Nat) :=
  unionBits (fun i =>
    let v := B.vertex i
    if v.all (fun x => decide (x < s)) then
      unionBits (fun j => flag (s+1) (((wheel v s).drop j ++ v).take B.order))
        (List.range B.order)
    else 0) is

theorem ring_hit (hn : 0 < B.order) (hc : complete (s+1) B.order (B.ringBits s is))
    (hu : Uses (s+1) u) (e : u.length = B.order) :
    ∃ i ∈ is, Over s (B.vertex i) ∧ Found (B.vertex i) (wheel (B.vertex i) s) u := by
  obtain ⟨i,hi,h⟩ := union_mem (full_bit hu e hc)
  simp only at h
  split at h
  next hv =>
    obtain ⟨j,hj,h⟩ := union_mem h
    have lt := List.mem_range.mp hj
    have len : (B.vertex i).length = B.order-1 := part_len _ _ _
    have wl : (wheel (B.vertex i) s).length = B.order := by simp [wheel, len]; omega
    have le : (((wheel (B.vertex i) s).drop j ++ B.vertex i).take B.order).length =
        B.order := by simp [wl, len]; omega
    refine ⟨i, hi, fun x hx => of_decide_eq_true (List.all_eq_true.mp hv x hx),
      j, by omega, by omega, ?_⟩
    rw [flag_eq hu.1 (e.trans le.symm) h]
    exact List.take_prefix _ _
  next => simp at h

/-- Each insertion is located by the current image of an original step. -/
def expand (B : Block) (f : Nat → Nat) (a r : Nat) : List Nat → W × (Nat → Nat)
  | [] => (B.body.map f, id)
  | i::is =>
    let (t,φ) := B.expand f a r is
    let b := wheels ((B.vertex i).map f) a r
    (splice t (φ i) b, bump (φ i) b.length ∘ φ)

structure Expansion (B : Block) (f : Nat → Nat) (a r : Nat) (is : List Nat)
    (result : W × (Nat → Nat)) : Prop where
  closed : Closed (B.root.map f) result.1
  len : result.1.length = B.len + is.length * (r * B.order)
  lift : Lift B.order (B.root.map f) (B.body.map f) result.1 result.2
  rings : ∀ i ∈ is, ∀ d, a ≤ d → d < a+r → ∀ w,
    Found ((B.vertex i).map f) (wheel ((B.vertex i).map f) d) w →
    Found (B.root.map f) result.1 w

theorem expand_ok (hn : 0 < B.order) (hc : Closed B.root B.body)
    (hi : ∀ i ∈ is, i < B.len) (f : Nat → Nat) (a r : Nat) :
    Expansion B f a r is (B.expand f a r is) := by
  induction is with
  | nil => exact ⟨hc.map f, by simp [expand], liftId _ _ _, by simp⟩
  | cons i is ih =>
    have pre := ih (fun j hj => hi j (by simp [hj]))
    let z := (B.vertex i).map f
    let b := wheels z a r
    have e : z.length = (B.root.map f).length := by simp [z, vertex]
    have d : Closed z b := wheels_closed _ _ _
    have len : b.length = r*B.order := by
      rw [wheels_length, e, List.length_map, root_len, Nat.sub_add_cancel hn]
    have atI := pre.lift.move ((visit (hi i (by simp)) (Nat.sub_le B.order 1)).map f)
    have ins := (liftId B.order _ _).insert atI e d (by rw [len, Nat.mul_mod_left])
    refine ⟨splice_closed pre.closed atI e d, ?_,
      pre.lift.insert atI e d (by rw [len, Nat.mul_mod_left]), ?_⟩
    · simp only [expand, splice_length, pre.len, List.length_cons,
        Nat.succ_mul, Nat.add_assoc]
      rw [len]
    intro j hj x h1 h2 w h
    rcases List.mem_cons.mp hj with rfl|hj
    · obtain ⟨p,hp⟩ := wheel_here _ h1 h2
      exact (splice_place atI e b).found (hp.found h)
    · exact ins.found (pre.rings j hj x h1 h2 w h)

theorem Expansion.full (ex : Expansion B f a r is (t,φ))
    (hn : 0 < B.order) (hc : complete (s+1) B.order (B.ringBits s is))
    (h : a ≤ d) (h' : d < a+r) (hu : Uses (s+1) u) (e : u.length = B.order) :
    Found (B.root.map f) t (u.map (extend s f d)) := by
  obtain ⟨i,hi,ov,hf⟩ := ring_hit hn hc hu e
  exact ex.rings i hi d h h' _ (wheel_map ov hf)

end Block

end

/-! ## Transferring visits to an unfolding -/

section

variable {v t w u b c z T M : W} {i j n m p s q k l x a r d : Nat}

def turn (t : W) (a : Nat) := t.drop a ++ t.take a
def linear (t : W) (a n : Nat) := turn t a ++ (turn t a).take (n-1)
def shift (N a i : Nat) := if i < a then N+i-a else i-a
@[simp] theorem turn_length (t : W) (a : Nat) : (turn t a).length = t.length := by
  simp [turn]; omega

theorem linear_length (ha : n-1 ≤ t.length) (a : Nat) :
    (linear t a n).length = t.length+(n-1) := by simp [linear, Nat.min_eq_left ha]

theorem prefixDrop (h : u <+: w) (le : i ≤ u.length) : u.drop i <+: w.drop i := by
  obtain ⟨a,rfl⟩ := h
  rw [List.drop_append_of_le_length le]
  exact List.prefix_append _ _

theorem turn_twice (ha : a < t.length) :
    turn t a ++ turn t a <+: (t ++ t ++ t).drop a := by
  rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_lt ha)]
  unfold turn
  simp only [List.append_assoc,List.prefix_append_right_inj]
  rw [← List.append_assoc, List.take_append_drop]
  exact (List.prefix_append_right_inj _).mpr (List.take_prefix _ _)

theorem Visit.linear_at (h : Visit v t i w) (hc : Closed v t)
    (hl : v.length = n-1) (ht : n-1 ≤ t.length) (ha : a < t.length) :
    Occurs (linear t a n) (shift t.length a i) w := by
  have vp : v <+: t := List.prefix_of_prefix_length_le hc (List.prefix_append _ _) (by omega)
  have hp : t ++ t ++ v <+: t ++ t ++ t := (List.prefix_append_right_inj _).mpr vp
  let j := if i < a then t.length+i else i
  have hi := h.1
  have hw := h.2.1
  have vis : Visit v (t ++ t) j w := by
    unfold j
    split
    · exact h.back t
    · exact h.front hc
  have bound : shift t.length a i + w.length ≤ (linear t a n).length := by
    rw [linear_length ht]; unfold shift; split <;> omega
  refine ⟨bound,?_⟩
  have jt := vis.1
  have pr := prefixDrop (i:=j) hp (by rw [List.length_append]; omega)
  rw [List.drop_append_of_le_length (Nat.le_of_lt jt)] at pr
  have wpr := vis.2.2.trans pr
  have tt : linear t a n <+: (t ++ t ++ t).drop a :=
    (show linear t a n <+: turn t a ++ turn t a from
      (List.prefix_append_right_inj _).mpr (List.take_prefix _ _)).trans (turn_twice ha)
  have tp := prefixDrop (i:=shift t.length a i) tt (by omega)
  rw [List.drop_drop, show a + shift t.length a i = j by
    unfold j shift; split <;> omega] at tp
  exact List.prefix_of_prefix_length_le wpr tp (by simp; omega)

def Hard (n k : Nat) := n/2 < k ∧ k < n

/-- A single supported word either needs an edge or a pair of prefix visits. -/
def Target (n : Nat) (v t w : W) :=
  (w.length = n → Found v t w) ∧ (Hard n w.length → Pair n v t w)

def Supports (n : Nat) (v t A : W) :=
  ∀ u : W, Uses A.length u → u.length ≤ n → Target n v t (u.map (label A))

theorem Placed.supports (h : Placed v t z b p) (e : Supports n v t w) :
    Supports n z b w :=
  fun u hu le => ⟨fun hl => h.found ((e u hu le).1 hl),fun hl => h.pair ((e u hu le).2 hl)⟩

theorem Lift.supports {φ : Nat → Nat} (h : Lift n v t b φ) (e : Supports n v t w) :
    Supports n v b w :=
  fun u hu le => ⟨fun hl => h.found ((e u hu le).1 hl),fun hl => h.pair ((e u hu le).2 hl)⟩

def Rich (n q : Nat) (v t : W) :=
  ∀ A : W, A.Pairwise (· < ·) → Over q A → 2 ≤ A.length → A.length ≤ n →
    Supports n v t A

def Constant (w : W) := ∃ x, w = List.replicate w.length x

theorem singleton_map {A : W} (h : A.length = 1) (hu : Uses A.length u) :
    ∃ x ∈ A, u.map (label A) = List.replicate u.length x := by
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h
  refine ⟨x, by simp, ?_⟩
  have eq : u.map (label [x]) = u.map (fun _ => x) := by
    apply List.map_congr_left
    intro i hi
    have he : i < 1 := hu.1 i hi
    rw [show i = 0 by omega]
    rfl
  rw [eq,List.map_const']

theorem rich_word (h : Rich n q v t) (hw : Over q w) (hp : 0 < w.length)
    (le : w.length ≤ n) :
    Target n v t w ∨ ∃ x, x < q ∧ w = List.replicate w.length x := by
  obtain ⟨A,u,inc,ov,al,ul,use,eq⟩ := normalize hw
  by_cases h2 : 2 ≤ A.length
  · exact Or.inl (eq ▸ h A inc ov h2 (by omega) u use (by omega))
  have ne : 0 < A.length := by
    cases u with
    | nil => simp at ul; omega
    | cons i u => have := use.1 i (by simp); omega
  obtain ⟨x,hx,he⟩ := singleton_map (by omega : A.length = 1) use
  exact Or.inr ⟨x, ov x hx, eq.symm.trans (by rw [he,ul])⟩

structure Built (n q : Nat) (v t : W) : Prop where
  len : t.length = q^n
  root : v.length = n-1
  closed : Closed v t
  loops : ∀ x, x < q → Found v t (List.replicate n x)
  rich : Rich n q v t

theorem Built.db (h : Built n q v t) (hn : 0 < n) (ht : n ≤ t.length)
    (ha : a < t.length) : DeBruijn q n (linear t a n) := by
  have eq := h.len
  have e := linear_length (n:=n) (t:=t) (by omega) a
  apply deBruijn_of_all hn (by omega) (by omega)
  intro w ew hw
  have hf : Found v t w := by
    rcases rich_word h.rich hw (by omega) (by omega) with goal|⟨x,hx,he⟩
    · exact goal.1 ew
    · rw [ew] at he
      rw [he]; exact h.loops x hx
  obtain ⟨i,hi⟩ := hf
  exact ⟨_,hi.linear_at h.closed h.root (by omega) ha⟩

theorem cover_by_pair (h : Built n q v t) (hn : 0 < n) (ht : n ≤ t.length)
    (ha : a < t.length) (hw : Over q w) (hk : Hard n w.length) (nc : ¬Constant w)
    (distance : ∀ i j, i < t.length → j < t.length → Gap n w.length i j →
      n ≤ shift t.length a i % n + w.length ∨ n ≤ shift t.length a j % n + w.length) :
    Covered (linear t a n) (marks n (linear t a n)) w := by
  obtain ⟨lo,up⟩ := hk
  rcases rich_word h.rich hw (by omega) (by omega) with goal|⟨x,_,he⟩
  · obtain ⟨i,j,hi,hj,hg⟩ := goal.2 ⟨lo,up⟩
    have oi := hi.linear_at (n:=n) h.closed h.root (by omega) ha
    have oj := hj.linear_at (n:=n) h.closed h.root (by omega) ha
    rcases distance i j hi.1 hj.1 hg with hit|hit
    · exact ⟨_,oi,regular_hit hn oi.1 hit⟩
    · exact ⟨_,oj,regular_hit hn oj.1 hit⟩
  exact False.elim (nc ⟨x,he⟩)

end

/-! ## Short words and the cut condition -/

section

variable {v t w u b c z T M : W} {i j n m p s q k l x a r d : Nat}

theorem cover_tile (db : DeBruijn q n T) (hn : 0 < n)
    (e : u.length = n) (ov : Over q u)
    (tile : ∀ j, j < n → ∃ d, d ≤ j ∧ j < d+w.length ∧ d+w.length ≤ n ∧ w <+: u.drop d) :
    Covered T (marks n T) w := by
  obtain ⟨i,h⟩ := db.exists_word e ov
  have hl := h.1
  obtain ⟨p,hp,le,lt⟩ := regular_hit hn (by omega : i+n ≤ T.length) (by omega)
  obtain ⟨d,a,b,c,pr⟩ := tile (p-i) (by omega)
  exact ⟨_,h.sub (by omega : d+w.length ≤ u.length) pr, p,hp,by omega,by omega⟩

theorem cover_constant (db : DeBruijn q n T) (hw : Over q w)
    (h : Constant w) (lo : 0 < w.length) (hi : w.length ≤ n) : Covered T (marks n T) w := by
  obtain ⟨x,he⟩ := h
  have hx : x < q := hw x (by rw [he]; simp [Nat.ne_of_gt lo])
  apply cover_tile (u:=List.replicate n x) db (by omega) (by simp)
  · intro a ha
    have eq := (List.mem_replicate.mp ha).2
    exact eq ▸ hx
  intro j hj
  let d := min j (n-w.length)
  refine ⟨d, by unfold d; omega, by unfold d; omega, by unfold d; omega, ?_⟩
  rw [List.prefix_iff_eq_take, List.drop_replicate, List.take_replicate,
    Nat.min_eq_left (by unfold d; omega : w.length ≤ n-d)]
  exact he

theorem cover_copies (db : DeBruijn q n T) (hw : Over q w) (hn : 0 < n)
    (len : w.length+w.length = n ∨ w.length+w.length+w.length = n) :
    Covered T (marks n T) w := by
  rcases len with len|len
  · apply cover_tile (u:=w ++ w) db hn (by simpa using len)
    · intro x hx
      exact hw x ((List.mem_append.mp hx).elim id id)
    intro j hj
    by_cases lt : j < w.length
    · exact ⟨0, by omega, by omega, by omega, by simp⟩
    · exact ⟨w.length, by omega, by omega, by omega, by simp⟩
  · apply cover_tile (u:=w ++ w ++ w) db hn (by simpa [Nat.add_assoc] using len)
    · intro x hx
      exact hw x (by simpa using hx)
    intro j hj
    by_cases lt : j < w.length
    · exact ⟨0, by omega, by omega, by omega, by simp⟩
    by_cases lt' : j < w.length+w.length
    · exact ⟨w.length, by omega, by omega, by omega, by simp⟩
    · exact ⟨(w++w).length, by simp; omega, by simp; omega, by simp; omega, by rw [List.drop_left]; exact List.prefix_rfl⟩

/-- The common reduction to the difficult lengths. -/
theorem finish (h : Built n q v t) (order : n = 4 ∨ n = 6) (ht : n ≤ t.length)
    (ha : a < t.length)
    (distance : ∀ k, Hard n k → ∀ i j, i < t.length → j < t.length → Gap n k i j →
      n ≤ shift t.length a i % n + k ∨ n ≤ shift t.length a j % n + k) :
    Optimal q n (linear t a n) := by
  have hn : 0 < n := by omega
  have db := h.db hn ht ha
  apply optimal_of_full hn db
  intro w pos i hi
  unfold full at pos
  have hw := hi.over db.alphabet
  by_cases large : n ≤ w.length
  · exact ⟨i,hi,regular_hit hn hi.1 (by omega)⟩
  by_cases con : Constant w
  · exact cover_constant db hw con pos (by omega)
  have ml : 2 ≤ w.length := by
    apply Nat.le_of_not_gt
    intro bad
    obtain ⟨x,he⟩ := List.length_eq_one_iff.mp (by omega : w.length = 1)
    subst w
    exact con ⟨x,rfl⟩
  by_cases hard : Hard n w.length
  · exact cover_by_pair h hn ht ha hw hard con (distance _ hard)
  · unfold Hard at hard
    exact cover_copies db hw hn (by omega)

theorem atSix (h : Built 6 q v t) (hq : 3 ≤ q) : Optimal q 6 (linear t 0 6) := by
  have eq := h.len
  have ht : 6 ≤ t.length := by
    have := Nat.pow_le_pow_left hq 6
    omega
  apply finish h (Or.inr rfl) ht (by omega)
  intro k hk i j hi hj hg
  simp only [Hard] at hk
  simp [Gap,low] at hg
  simp only [shift, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  omega

end

/-! ## Support and placement lemmas -/

section

variable {v t w u b c z T M : W} {i j n m p s q k l x a r d : Nat}

theorem extend_eq (A : W) (d : Nat) :
    extend A.length (label A) d = label (A ++ [d]) := by
  funext i
  unfold extend label
  by_cases lt : i < A.length
  · rw [List.getElem?_append_left lt, if_neg (Nat.ne_of_lt lt)]
  rw [List.getElem?_append_right (by omega : A.length ≤ i)]
  by_cases e : i = A.length
  · subst i; simp
  · rw [if_neg e,List.getElem?_eq_none (by omega : A.length ≤ i),
      List.getElem?_eq_none (by simp; omega : [d].length ≤ i-A.length)]

theorem Uses.le (h : Uses s u) : s ≤ u.length := by
  have sub : List.range s ⊆ u := fun {_} hx => h.2 _ (List.mem_range.mp hx)
  simpa using (cover_count List.nodup_range sub).1

theorem chain_member {f : Nat → Nat → W} (h : ∀ x j, Closed v (f x j))
    (ha : a ≤ d) (hr : d < a+r) :
    ∃ p, Placed v (f d (a+r-1-d)) v (chain f a r) p := by
  obtain ⟨p,pl,_⟩ := chain_place h ha hr
  exact ⟨p,pl⟩

theorem total_mod {F : Nat → Nat} (h : ∀ j, F j % n = 0) (r : Nat) :
    total F r % n = 0 := by
  induction r with
  | zero => simp [total]
  | succ r ih => rw [total, Nat.add_mod, h, ih]; simp

theorem Placed.afterLift {φ : Nat → Nat} (h : Placed v t z b p)
    (e : Lift n z b c φ) (eq : ∀ i, φ (p+i) = a+i) (bound : a+t.length ≤ c.length) :
    Placed v t z c a := by
  refine ⟨bound, ?_⟩
  intro i w hw
  rw [← eq]
  exact e.move (h.lift hw)

end

/-! ## Literal walks and edge certificates -/

section

set_option maxRecDepth 10000

set_option maxHeartbeats 4000000

def B2 : Block := ⟨11011101100110001000111001011010000101010010011110101111100000, 62, 6⟩

theorem B2close : Closed B2.root B2.body := Block.closed (by decide) (by decide +kernel)

theorem B2full : complete 2 6 (B2.edgeBits 2 6) := by unfold complete; decide +kernel

def B3 : Block := ⟨10000212002212010222210111200111220101121021221012011002221102021001122102010002010120010021121001210002211001222001220212220210210020012020112120000122100102110021020201021202021201110220011201120021211000211120211110201101202101212022012121022111021122022100012122002110222010202211201010221021110121012201201210200010201222100212202012111002011112012022121002201112101020011020021010122220112200101211021212012211012212021210112220122000120020120001121101021011022122011021022010012010022101002021101120200102202112022210222120012112000210000, 540, 6⟩

theorem B3close : Closed B3.root B3.body := Block.closed (by decide) (by decide +kernel)

theorem B3full : complete 3 6 (B3.edgeBits 3 10) := by unfold complete; decide +kernel

def B4 : Block := ⟨21000321200313201203001203101223102312300312010312023313020113120223101123202113302213201013222013002310002313002013322013312013112013032012311012332012230122230131200321320001321100320102302131021032131012032123032121033021131023031321011321031233001231203130212030213320213120331320221302331203201123022103132300102310332011302321202310221330231012301332301112301202321023301321021302101312302103332103203122203121103322101323301022331020331120230132310211300221310022312021300121310323130123130231130213012213031230301233021322001302111302031020031210032111032122033123010213110223010023213011233031220231330201301211303211302221300321022321030021331023231001233101213013202311023331021230001230011231020231220131320031022231031223001223201302301132302123100322110302102313203131201133201310201312200311230331200131210130200133200132230112030312000312210323010320212320011320132210230121230201033231010233210203132202133002103112203133203103222103321010322012321001323031213032212032210033212013332010323210133210030212130002132100230101231013213030211230021233011213020213202103022113012033012103221301020301023211032231002130332110230013203310220310020312320121330123230123031023311020321300211320201323201003231030201233301223301200331210310213330212230211031212033312020311120323120023120123023121023201113200213130220132120311021323013022123011023221030321330321033122030112230311203120301322031132030122032101232031121030120132001232201132201030231310223110320133021003123103211203321302231303231100233100231110231120030121320321101320110323310320010321000, 1560, 6⟩

theorem B4close : Closed B4.root B4.body := Block.closed (by decide) (by decide +kernel)

theorem B4full : complete 4 6 (B4.edgeBits 4 11) := by unfold complete; decide +kernel

def B5 : Block := ⟨32100432120431320414320014322014324011324021314020314023014223014023140324102343102433102403142302144302142304132304112304121304213104213304210304211304221304421303421403321403124403123403121403421031420031421032431032421034231004231034201034221034421033421003421203431202431302431200431230401231400231410230410231440231140233140223140243110243140213410213400213430213420123401223401324012324013424013234010234130241130244130214130224130423130424130324120324130124034121034120314320412340213040213240313240413210430212430012432011432021431021434021134021432010432014342014302410342130142340142310142330142430112430412230414230014232014132004132024131024231024132014432012433012443012143023142030142034112034412030412033412013442013242013342011342041332041132040132140132043112043211043231044231042431002431023421023441023341022341012344012304412302414302014312044312034012134012431012434012334012034123042143012043012342013432013423013420311420331420431020431420130420131420231430210431240031240130240131240310244310224310423014123004123034124033124043120143320142301242301142303142403122403112403012413002413402013412003412203413204213024213041233041243031241030241302041322041312041342001342201340221340321140322140302143032143042123043122043121043421013421043221043321042331042031243021143022143002143302140320140321240321340421340241330241230143210403210443210143203142203144203141203421103424103124203134202134402133402123404123204103234104231401234100234102034142032141032041302341402341204331204031204231204341202341102340112340012343012243010243210340210343210243410243013244013224013324010324014323014423010423410324410321400321440321420310422310412310402312402313402310432410322410332410132410032411032414032314042311042321041324001324301243014213004213204413203410232410432140232140432130432100, 1800, 6⟩

theorem B5close : Closed B5.root B5.body := Block.closed (by decide) (by decide +kernel)

theorem B5full : complete 5 6 (B5.edgeBits 5 11) := by unfold complete; decide +kernel

end

/-! ## Witness steps and first visits -/

section

set_option maxRecDepth 10000

set_option maxHeartbeats 4000000

def witnesses3_4 : List (Nat × Nat) := [
  (2,413),(14,95),(57,462),(43,88),(3,414),(117,444),(21,522),(165,378),
  (59,494),(39,348),(122,311),(74,107),(35,146),(51,174),(199,208),(58,133),
  (64,73),(179,350),(28,385),(4,337),(69,84),(45,120),(11,206),(53,188),
  (48,183),(85,172),(70,79),(67,250),(25,190),(103,394),(126,495),(132,207),
  (40,91),(119,344),(19,358),(108,393)]

theorem ok3_4 : complete 3 4 (B3.pairBits 3 4 0 witnesses3_4) := by
  unfold complete; decide +kernel

def witnesses3_5 : List (Nat × Nat) := [
  (1,442),(94,397),(56,467),(340,383),(2,413),(184,443),(216,285),(164,228),
  (95,458),(7,347),(14,535),(106,277),(34,145),(50,173),(374,462),(57,528),
  (63,508),(71,322),(203,296),(273,384),(140,341),(128,437),(161,380),(68,83),
  (417,479),(231,444),(175,449),(185,302),(52,251),(391,472),(21,522),(47,200),
  (171,223),(165,325),(378,470),(37,405),(59,102),(319,459),(191,235),(39,348),
  (333,517),(8,259),(364,536),(134,311),(15,122),(31,65),(238,426),(148,290),
  (74,211),(111,420),(104,226),(389,447),(35,169),(13,515),(355,429),(461,507),
  (42,87),(82,315),(116,174),(51,521),(98,199),(222,469),(208,404),(58,493),
  (258,351),(133,363),(64,307),(73,237),(110,268),(168,514),(115,520),(323,403),
  (350,492),(151,179),(178,361),(247,329),(274,336),(248,293),(28,44),(10,205),
  (261,438),(4,337),(214,381),(162,345),(84,386),(69,138),(249,415),(45,366),
  (317,331),(29,418),(11,445),(142,313),(206,305),(90,401),(118,343),(439,532),
  (77,252),(188,287),(124,392),(22,486),(338,441),(55,454),(201,382),(183,215),
  (100,534),(33,224),(85,172),(266,527),(70,79),(326,359),(139,483),(67,416),
  (301,502),(20,250),(377,481),(190,318),(25,38),(121,310),(289,425),(103,394),
  (60,434),(12,428),(157,460),(126,244),(240,495),(97,207),(132,233),(236,306),
  (91,353),(40,505),(150,349),(177,512),(292,451),(213,344),(137,500),(119,423),
  (280,312),(76,187),(54,182),(253,526),(271,358),(19,66),(24,189),(393,427),
  (125,156),(108,220),(113,474),(212,499),(18,525),(219,432)]

theorem ok3_5 : complete 3 5 (B3.pairBits 3 5 0 witnesses3_5) := by
  unfold complete; decide +kernel

def witnesses4_4 : List (Nat × Nat) := [
  (2,599),(82,805),(171,270),(21,30),(70,931),(215,266),(20,95),(214,223),
  (90,1341),(3,372),(141,162),(42,855),(104,317),(69,936),(34,133),(85,172),
  (4,97),(22,595),(136,193),(75,174),(94,685),(227,914),(43,658),(124,145)]

theorem ok4_4 : complete 4 4 (B4.pairBits 4 4 0 witnesses4_4) := by
  unfold complete; decide +kernel

def witnesses4_5 : List (Nat × Nat) := [
  (1,598),(439,904),(275,715),(127,249),(369,930),(506,1524),(353,561),(526,702),
  (25,1384),(884,1421),(793,1168),(321,744),(576,681),(2,148),(532,1184),(599,920),
  (549,654),(622,1537),(1361,1370),(1217,1227),(82,805),(440,1495),(347,662),(12,52),
  (858,1017),(492,1022),(132,328),(39,175),(569,1231),(171,716),(1287,1500),(1091,1309),
  (290,1439),(188,852),(115,646),(9,96),(21,421),(158,250),(30,487),(846,1281),
  (402,693),(625,1293),(135,204),(720,1299),(820,949),(476,937),(1087,1180),(494,587),
  (460,931),(70,515),(64,1068),(426,1334),(867,1213),(507,756),(215,1352),(1047,1171),
  (180,830),(224,593),(198,1221),(500,965),(7,731),(424,865),(610,1327),(520,661),
  (342,669),(1438,1519),(114,604),(1266,1426),(20,1476),(255,354),(562,774),(168,453),
  (892,1057),(527,816),(214,991),(725,979),(223,389),(330,499),(254,1265),(213,815),
  (303,510),(78,939),(140,161),(41,1064),(504,915),(316,876),(485,697),(511,544),
  (1060,1303),(304,809),(90,1341),(33,467),(298,589),(218,479),(462,800),(927,1007),
  (1001,1364),(27,372),(195,1349),(1185,1386),(448,973),(431,571),(843,1014),(635,1256),
  (286,650),(173,1538),(162,412),(141,623),(384,591),(766,1436),(245,986),(48,272),
  (42,790),(855,886),(108,1065),(522,1311),(101,1496),(60,278),(418,1122),(379,1510),
  (409,1096),(368,1103),(451,1132),(229,376),(925,1192),(382,841),(1336,1369),(1109,1226),
  (877,910),(289,1090),(362,486),(481,795),(220,740),(936,1023),(69,493),(242,1067),
  (265,671),(953,1220),(827,1084),(896,1535),(1413,1547),(34,133),(474,1072),(388,1199),
  (394,468),(497,968),(139,633),(309,1302),(1000,1556),(85,711),(299,1515),(172,405),
  (590,1049),(746,765),(262,271),(323,752),(103,840),(68,935),(153,1055),(832,961),
  (443,463),(683,728),(802,1381),(4,559),(16,97),(464,706),(10,80),(579,1356),
  (62,941),(595,729),(22,518),(129,684),(166,890),(117,688),(226,488),(648,1330),
  (209,908),(123,144),(613,1144),(551,734),(547,574),(326,1397),(112,667),(301,797),
  (483,636),(136,1345),(205,615),(193,1161),(346,835),(374,455),(472,1357),(75,174),
  (295,580),(1269,1308),(151,630),(29,157),(514,1051),(755,1046),(730,1031),(553,742),
  (359,950),(130,567),(238,1443),(94,685),(222,1114),(118,1238),(365,1106),(436,535),
  (227,315),(489,1290),(1059,1296),(32,894),(1100,1223),(200,371),(628,649),(107,956),
  (49,975),(1247,1376),(43,210),(258,1191),(381,1529),(1196,1229),(818,1235),(124,901),
  (145,1214),(340,602),(387,1042),(862,967),(695,807),(84,404),(102,981),(333,1411),
  (15,558),(357,594),(192,614),(294,471),(93,566),(314,1295),(380,881),(339,900)]

theorem ok4_5 : complete 4 5 (B4.pairBits 4 5 0 witnesses4_5) := by
  unfold complete; decide +kernel

def witnesses5_5 : List (Nat × Nat) := [
  (1,237),(545,992),(1010,1571),(923,998),(24,1729),(183,343),(750,938),(286,686),
  (34,673),(1323,1782),(831,1602),(617,1058),(47,662),(637,701),(767,902),(727,1696),
  (506,575),(53,518),(12,172),(83,355),(136,798),(65,1418),(471,600),(270,1317),
  (877,1240),(883,1234),(190,871),(52,1196),(202,1411),(275,1214),(823,1288),(244,1315),
  (162,597),(2,1024),(572,899),(414,1223),(398,522),(713,1712),(127,1485),(294,357),
  (560,1031),(999,1524),(1321,1786),(1183,1682),(462,639),(91,1346),(31,676),(282,344),
  (850,997),(29,230),(321,636),(951,1230),(1457,1750),(470,605),(261,888),(909,1427),
  (718,1615),(818,1517),(1089,1188),(763,904),(118,175),(487,592),(218,1403),(1161,1692),
  (21,1242),(199,437),(154,781),(838,1652),(50,1745),(432,723),(1224,1562),(547,868),
  (1552,1661),(113,1226),(1328,1349),(334,1105),(494,587),(482,797),(835,882),(213,1404),
  (1308,1455),(42,669),(323,620),(467,638),(28,984),(16,314),(914,965),(146,1319),
  (74,186),(740,1205),(820,1291),(891,1026),(947,1232),(501,582),(228,1461),(919,1132),
  (70,446),(125,1009),(622,943),(39,672),(661,1312),(568,901),(1140,1239),(195,1740),
  (496,583),(161,331),(421,1326),(827,1490),(793,1715),(805,1384),(55,736),(520,811),
  (92,180),(60,1419),(1332,1557),(416,906),(607,689),(390,1436),(277,1726),(265,886)]

theorem ok5_5 : complete 5 5 (B5.pairBits 5 5 0 witnesses5_5) := by
  unfold complete; decide +kernel

def hooks : List Nat := [
  1,2,5,12,16,21,24,28,29,31,34,39,42,47,
  50,52,53,54,55,56,60,65,67,70,74,79,83,87,
  91,92,113,118,125,127,129,136,146,154,157,158,161,162,
  183,190,195,199,202,213,218,228,241,244,265,270,275,277,
  282,286,290,291,299,321,323,324,352,385,390,394,402,409,
  414,416,417,421,432,436,459,462,467,471,482,490,494,496,
  501,506,511,516,537,545,547,559,560,568,572,607,637,653,
  666,681,713,727,740,747,750,783,788,793,827,831,835,838,
  877,883,909,999,1010,1183,1457,1552]

end

/-! ## Expanded walks on three or more letters -/

section

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
variable {v t w u bdy : W} {i j k p q : Nat}

/- The original first visits used to attach the wheels. The second check
   covers every full-support rotation, not just the chosen representatives. -/
theorem hook_bounds : ∀ i ∈ hooks, i < B5.len := by
  exact fun _ hi => of_decide_eq_true (List.all_eq_true.mp
    (show hooks.all (fun i => decide (i < B5.len)) = true by decide +kernel) _ hi)

theorem rotations : complete 6 6 (B5.ringBits 5 hooks) := by
  unfold complete; decide +kernel

def V2 (a : Nat) : W := [a,a,a,a,a]

def V3 (a b : Nat) : W := [a,a,a,a,b]

def V4 (a b c : Nat) : W := [a,a,a,b,c]

def V5 (a b c d : Nat) : W := [a,a,b,c,d]

def W2 (a b : Nat) := B2.body.map (label [a,b])
theorem closed2 (a b : Nat) : Closed (V2 a) (W2 a b) :=
  B2close.map (label [a,b])

theorem len2 (a b : Nat) : (W2 a b).length = 62 := by
  rw [W2,List.length_map,Block.body_len]; rfl

theorem edges2 (a b : Nat) (hu : Uses 2 u) (elen : u.length = 6) :
    Found (V2 a) (W2 a b) (u.map (label [a,b])) :=
  (Block.edges (B:=B2) B2full hu elen).map (label [a,b])

theorem slot2 (a b : Nat) : Visit (V2 a) (W2 a b) 1 (V3 a b) :=
  (Block.visit (B:=B2) (by decide : 1 < B2.len) (by decide : 5 ≤ B2.order)).map
    (label [a,b])

def W3 (a b c : Nat) := B3.body.map (label [a,b,c])
theorem closed3 (a b c : Nat) : Closed (V3 a b) (W3 a b c) :=
  B3close.map (label [a,b,c])

theorem len3 (a b c : Nat) : (W3 a b c).length = 540 := by
  rw [W3,List.length_map,Block.body_len]; rfl

theorem edges3 (a b c : Nat) (hu : Uses 3 u) (elen : u.length = 6) :
    Found (V3 a b) (W3 a b c) (u.map (label [a,b,c])) :=
  (Block.edges (B:=B3) B3full hu elen).map (label [a,b,c])

theorem slot3 (a b c : Nat) : Visit (V3 a b) (W3 a b c) 1 (V4 a b c) :=
  (Block.visit (B:=B3) (by decide : 1 < B3.len) (by decide : 5 ≤ B3.order)).map
    (label [a,b,c])

theorem raw3 (a b c : Nat) : Supports 6 (V3 a b) (W3 a b c) [a,b,c] := by
  intro u hu _
  change Uses 3 u at hu
  unfold Target
  rw [List.length_map]
  refine ⟨edges3 a b c hu, ?_⟩
  intro hk
  unfold Hard at hk
  have := hu.le
  have eq : u.length = 4 ∨ u.length = 5 := by omega
  rcases eq with eq|eq
  · exact (Block.pairs (B:=B3) ok3_4 (by decide) hu eq).map (label [a,b,c])
  · exact (Block.pairs (B:=B3) ok3_5 (by decide) hu eq).map (label [a,b,c])

def W4 (a b c d : Nat) := B4.body.map (label [a,b,c,d])
theorem closed4 (a b c d : Nat) : Closed (V4 a b c) (W4 a b c d) :=
  B4close.map (label [a,b,c,d])

theorem len4 (a b c d : Nat) : (W4 a b c d).length = 1560 := by
  rw [W4,List.length_map,Block.body_len]; rfl

theorem edges4 (a b c d : Nat) (hu : Uses 4 u) (elen : u.length = 6) :
    Found (V4 a b c) (W4 a b c d) (u.map (label [a,b,c,d])) :=
  (Block.edges (B:=B4) B4full hu elen).map (label [a,b,c,d])

theorem slot4 (a b c d : Nat) : Visit (V4 a b c) (W4 a b c d) 1 (V5 a b c d) :=
  (Block.visit (B:=B4) (by decide : 1 < B4.len) (by decide : 5 ≤ B4.order)).map
    (label [a,b,c,d])

theorem raw4 (a b c d : Nat) : Supports 6 (V4 a b c) (W4 a b c d) [a,b,c,d] := by
  intro u hu _
  change Uses 4 u at hu
  unfold Target
  rw [List.length_map]
  refine ⟨edges4 a b c d hu, ?_⟩
  intro hk
  unfold Hard at hk
  have := hu.le
  have eq : u.length = 4 ∨ u.length = 5 := by omega
  rcases eq with eq|eq
  · exact (Block.pairs (B:=B4) ok4_4 (by decide) hu eq).map (label [a,b,c,d])
  · exact (Block.pairs (B:=B4) ok4_5 (by decide) hu eq).map (label [a,b,c,d])

def W5 (a b c d e : Nat) := B5.body.map (label [a,b,c,d,e])
theorem closed5 (a b c d e : Nat) : Closed (V5 a b c d) (W5 a b c d e) :=
  B5close.map (label [a,b,c,d,e])

theorem len5 (a b c d e : Nat) : (W5 a b c d e).length = 1800 := by
  rw [W5,List.length_map,Block.body_len]; rfl

theorem edges5 (a b c d e : Nat) (hu : Uses 5 u) (elen : u.length = 6) :
    Found (V5 a b c d) (W5 a b c d e) (u.map (label [a,b,c,d,e])) :=
  (Block.edges (B:=B5) B5full hu elen).map (label [a,b,c,d,e])

theorem raw5 (a b c d e : Nat) : Supports 6 (V5 a b c d) (W5 a b c d e) [a,b,c,d,e] := by
  intro u hu _
  change Uses 5 u at hu
  unfold Target
  rw [List.length_map]
  refine ⟨edges5 a b c d e hu, ?_⟩
  intro hk
  unfold Hard at hk
  have := hu.le
  have eq : u.length = 5 := by omega
  exact (Block.pairs (B:=B5) ok5_5 (by decide) hu eq).map (label [a,b,c,d,e])

/- Sizes of expanded support blocks. -/
def F5 (r : Nat) := 1800 + 120*(r*6)

def F4 (r : Nat) := 1560 + total F5 r

def F3 (r : Nat) := 540 + total F4 r

def F2 (r : Nat) := 62 + total F3 r

def outerSize (r : Nat) := F2 r + (1 + total F2 r)

theorem div5 (r : Nat) : F5 r % 6 = 0 := by
  unfold F5

  omega

theorem div4 (r : Nat) : F4 r % 6 = 0 := by
  unfold F4
  have := total_mod div5 r
  omega

theorem div3 (r : Nat) : F3 r % 6 = 0 := by
  unfold F3
  have := total_mod div4 r
  omega

def S5 (a b c d e r : Nat) := (B5.expand (label [a,b,c,d,e]) (e+1) r hooks).1

theorem exp5 (a b c d e r : Nat) :
    Block.Expansion B5 (label [a,b,c,d,e]) (e+1) r hooks
      (B5.expand (label [a,b,c,d,e]) (e+1) r hooks) :=
  Block.expand_ok (B:=B5) (by decide) B5close hook_bounds (label [a,b,c,d,e]) (e+1) r

theorem sc5 (a b c d e r : Nat) : Closed (V5 a b c d) (S5 a b c d e r) :=
  (exp5 a b c d e r).closed

theorem sl5 (a b c d e r : Nat) : (S5 a b c d e r).length = F5 r :=
  (exp5 a b c d e r).len

theorem ss5 (a b c d e r : Nat) : Supports 6 (V5 a b c d) (S5 a b c d e r) [a,b,c,d,e] :=
  (exp5 a b c d e r).lift.supports (raw5 a b c d e)

theorem lastSupport (a b c d e r f : Nat) (lo : e < f) (hi : f < e+1+r) :
    Supports 6 (V5 a b c d) (S5 a b c d e r) [a,b,c,d,e,f] := by
  intro u hu _
  change Uses 6 u at hu
  have := hu.le
  unfold Target
  rw [List.length_map]
  refine ⟨?_,by unfold Hard; omega⟩
  intro eq
  have ex := (exp5 a b c d e r)
  obtain ⟨i,mem,ov,wh⟩ := Block.ring_hit (B:=B5) (s:=5) (by decide) rotations hu eq
  have h := ex.rings i mem f lo hi _ (wheel_map ov wh)
  rw [show extend 5 (label [a,b,c,d,e]) f = label [a,b,c,d,e,f]
    from extend_eq [a,b,c,d,e] f] at h
  exact h

def S4 (a b c d r : Nat) := splice (W4 a b c d) 1 (chain (S5 a b c d) (d+1) r)

theorem sc4 (a b c d r : Nat) : Closed (V4 a b c) (S4 a b c d r) :=
  splice_closed (closed4 a b c d) (slot4 a b c d) rfl (chain_closed (sc5 a b c d) _ _)

theorem sl4 (a b c d r : Nat) : (S4 a b c d r).length = F4 r := by
  rw [S4,splice_length,len4,chain_length (sl5 a b c d)]; rfl

theorem ss4 (a b c d r : Nat) : Supports 6 (V4 a b c) (S4 a b c d r) [a,b,c,d] :=
  ((liftId 6 _ _).insert (slot4 a b c d) rfl (chain_closed (sc5 a b c d) _ _)
    (by rw [chain_length (sl5 a b c d)]; exact total_mod div5 _)).supports (raw4 a b c d)

theorem child4 (a b c d r e : Nat) (lo : d < e) (hi : e < d+1+r) :
    ∃ p, Placed (V5 a b c d) (S5 a b c d e (d+r-e)) (V4 a b c) (S4 a b c d r) p := by
  obtain ⟨p,h⟩ := chain_member (a:=d+1) (sc5 a b c d) lo hi
  rw [show d+1+r-1-e = d+r-e by omega] at h
  exact ⟨_,h.thenAt (splice_place (slot4 a b c d) rfl _)⟩

def S3 (a b c r : Nat) := splice (W3 a b c) 1 (chain (S4 a b c) (c+1) r)

theorem sc3 (a b c r : Nat) : Closed (V3 a b) (S3 a b c r) :=
  splice_closed (closed3 a b c) (slot3 a b c) rfl (chain_closed (sc4 a b c) _ _)

theorem sl3 (a b c r : Nat) : (S3 a b c r).length = F3 r := by
  rw [S3,splice_length,len3,chain_length (sl4 a b c)]; rfl

theorem ss3 (a b c r : Nat) : Supports 6 (V3 a b) (S3 a b c r) [a,b,c] :=
  ((liftId 6 _ _).insert (slot3 a b c) rfl (chain_closed (sc4 a b c) _ _)
    (by rw [chain_length (sl4 a b c)]; exact total_mod div4 _)).supports (raw3 a b c)

theorem child3 (a b c r d : Nat) (lo : c < d) (hi : d < c+1+r) :
    ∃ p, Placed (V4 a b c) (S4 a b c d (c+r-d)) (V3 a b) (S3 a b c r) p := by
  obtain ⟨p,h⟩ := chain_member (a:=c+1) (sc4 a b c) lo hi
  rw [show c+1+r-1-d = c+r-d by omega] at h
  exact ⟨_,h.thenAt (splice_place (slot3 a b c) rfl _)⟩

end

/-! ## Binary walks and the length of the cycle -/

section

set_option maxRecDepth 6000
variable {v t w u g : W} {a b c d i j k p r q : Nat}

/- Insert at step 5 first, then at step 1. Both numbers refer to
   the unmodified binary template. -/
theorem gate (a b : Nat) : Visit (V2 a) (W2 a b) 5 (V2 b) :=
  (Block.visit (B:=B2) (by decide : 5 < B2.len) (by decide : 5 ≤ B2.order)).map
    (label [a,b])

def frame (a b : Nat) (g : W) := splice (W2 a b) 5 g
def branches (a b r : Nat) := chain (S3 a b) (b+1) r
def binary (a b r : Nat) (g : W) := splice (frame a b g) 1 (branches a b r)
def inner (a b r : Nat) := binary a b r []
def gap (b r : Nat) := [b] ++ chain (inner b) (b+1) r
def outer (b r : Nat) := binary 0 b r (gap b r)
def tour (q : Nat) := [0] ++ chain outer 1 (q-1)

theorem hub (a b : Nat) (h : Closed (V2 b) g) : Visit (V2 a) (frame a b g) 1 (V3 a b) :=
  (slot2 a b).afterSplice (gate a b) rfl h

theorem branches_closed (a b r : Nat) : Closed (V3 a b) (branches a b r) :=
  chain_closed (sc3 a b) _ _

theorem branches_len (a b r : Nat) : (branches a b r).length = total F3 r :=
  chain_length (sl3 a b) _ _

theorem binary_closed (a b r : Nat) (h : Closed (V2 b) g) : Closed (V2 a) (binary a b r g) :=
  splice_closed (splice_closed (closed2 a b) (gate a b) rfl h)
    (hub a b h) rfl (branches_closed a b r)

theorem binary_len (a b r : Nat) (g : W) : (binary a b r g).length = F2 r + g.length := by
  rw [binary,frame,splice_length,splice_length,len2,branches_len,F2]
  omega

theorem binary_lift (a b r : Nat) (h : Closed (V2 b) g) :
    Lift 6 (V2 a) (frame a b g) (binary a b r g) (bump 1 (branches a b r).length) :=
  (liftId 6 _ _).insert (hub a b h) rfl (branches_closed a b r)
    (by rw [branches_len]; exact total_mod div3 r)

theorem binary_edges (a b r : Nat) (h : Closed (V2 b) g) (hu : Uses 2 u) (e : u.length = 6) :
    Found (V2 a) (binary a b r g) (u.map (label [a,b])) := by
  obtain ⟨i,hi⟩ := edges2 a b hu e
  exact ⟨_, (binary_lift a b r h).move (hi.afterSplice (gate a b) rfl h)⟩

theorem child2 (a b r c : Nat) (h : Closed (V2 b) g) (lo : b < c) (hi : c < b+1+r) :
    ∃ p, Placed (V3 a b) (S3 a b c (b+r-c)) (V2 a) (binary a b r g) p ∧
      p%6 = 1 ∧ p+(S3 a b c (b+r-c)).length ≤ 1+total F3 r := by
  obtain ⟨p,pl,md⟩ := chain_place (a:=b+1) (sc3 a b) lo hi
  rw [show b+1+r-1-c = b+r-c by omega] at pl
  have mm := md 0 6 (fun x j => by rw [sl3,div3])
  rw [Nat.mul_zero] at mm
  have le := pl.1
  rw [chain_length (sl3 a b)] at le
  exact ⟨_, pl.thenAt (splice_place (hub a b h) rfl _),by omega,by omega⟩

theorem inner_closed (a b r : Nat) : Closed (V2 a) (inner a b r) :=
  binary_closed a b r (g:=[]) List.prefix_rfl

theorem inner_len (a b r : Nat) : (inner a b r).length = F2 r := by
  rw [inner,binary_len]; rfl

theorem loop_closed (a : Nat) : Closed (V2 a) [a] := ⟨[a],rfl⟩

theorem gap_closed (b r : Nat) : Closed (V2 b) (gap b r) :=
  (loop_closed b).join (chain_closed (inner_closed b) _ _)

theorem gap_len (b r : Nat) : (gap b r).length = 1 + total F2 r := by
  rw [gap,List.length_append,chain_length (inner_len b)]; rfl

theorem outer_closed (b r : Nat) : Closed (V2 0) (outer b r) :=
  binary_closed 0 b r (gap_closed b r)

theorem outer_len (b r : Nat) : (outer b r).length = outerSize r := by
  rw [outer,binary_len,gap_len]; rfl

theorem tour_closed (q : Nat) : Closed (V2 0) (tour q) :=
  (loop_closed 0).join (chain_closed outer_closed _ _)

theorem frame_gap (a b r : Nat) (h : Closed (V2 b) g) :
    Placed (V2 b) g (V2 a) (binary a b r g) (5 + total F3 r) := by
  refine (splice_place (gate a b) rfl g).afterLift (binary_lift a b r h) ?_ ?_
  · intro i
    rw [branches_len,bump,if_neg (by omega : ¬ 5+i < 1)]
    omega
  · rw [binary_len,F2]; omega

theorem F2_mod (r : Nat) : F2 r % 6 = 2 := by
  have := total_mod div3 r
  unfold F2
  omega

theorem inner_place (b r c : Nat) (lo : b < c) (hi : c < b+1+r) :
    ∃ p, Placed (V2 b) (inner b c (b+r-c)) (V2 0) (outer b r) p ∧
      p%6 = (5+1+(c-(b+1))*2)%6 ∧ 5+1+total F3 r ≤ p := by
  obtain ⟨p,pl,md⟩ := chain_place (a:=b+1) (inner_closed b) lo hi
  rw [show b+1+r-1-c = b+r-c by omega] at pl
  have mm := md 2 6 (fun x j => by rw [inner_len,F2_mod])
  have := total_mod div3 r
  have g := (pl.thenAt (placeRight _ [b] _)).thenAt (frame_gap 0 b r (gap_closed b r))
  refine ⟨_,g,?_,?_⟩ <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem outer_place (q b : Nat) (lo : 0 < b) (hi : b < q) :
    ∃ p, Placed (V2 0) (outer b (q-1-b)) (V2 0) (tour q) p := by
  obtain ⟨p,pl⟩ := chain_member (a:=1) (r:=q-1) outer_closed lo (by omega : b < 1+(q-1))
  rw [show 1+(q-1)-1-b = q-1-b by omega] at pl
  exact ⟨_,pl.thenAt (placeRight _ [0] _)⟩

theorem loop_visit (b : Nat) : Visit (V2 b) [b] 0 (List.replicate 6 b) :=
  ⟨by simp,by simp [V2],List.prefix_rfl⟩

theorem starts_zero (q : Nat) : Visit (V2 0) (tour q) 0 (List.replicate 6 0) :=
  (loop_visit 0).front (chain_closed outer_closed _ _)

theorem loops (q x : Nat) (hx : x < q) :
    Found (V2 0) (tour q) (List.replicate 6 x) := by
  by_cases e : x = 0
  · subst x; exact ⟨_,starts_zero q⟩
  obtain ⟨p,pl⟩ := outer_place q x (by omega) hx
  exact (frame_gap 0 x _ (gap_closed x (q-1-x)) |>.thenAt pl).found
    ⟨_,(loop_visit x).front (chain_closed (inner_closed x) _ _)⟩

/- Forward differences of r^6. Summing the child lengths recovers the exact period. -/

theorem poly5 (r : Nat) : F5 r = 1800 + 720*r := by
  unfold F5
  grind

theorem poly4 (r : Nat) : F4 r = 1560 + 1440*r + 360*r^2 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have e : F4 (r+1) = F4 r + F5 r := by unfold F4; rw [total]; omega
    rw [e,ih,poly5]
    grind

theorem poly3 (r : Nat) : F3 r = 540 + 900*r + 540*r^2 + 120*r^3 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have e : F3 (r+1) = F3 r + F4 r := by unfold F3; rw [total]; omega
    rw [e,ih,poly4]
    grind

theorem poly2 (r : Nat) : F2 r = 62 + 180*r + 210*r^2 + 120*r^3 + 30*r^4 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have e : F2 (r+1) = F2 r + F3 r := by unfold F2; rw [total]; omega
    rw [e,ih,poly3]
    grind

theorem firstDiff (r : Nat) : 1 + total F2 r = 1 + 6*r + 15*r^2 + 20*r^3 + 15*r^4 + 6*r^5 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [total,poly2]
    have hh : 1 + (62 + 180*r + 210*r^2 + 120*r^3 + 30*r^4 + total F2 r) =
        (62 + 180*r + 210*r^2 + 120*r^3 + 30*r^4) + (1 + total F2 r) := by omega
    rw [hh,ih]
    grind

theorem period (q : Nat) (hq : 0 < q) : (tour q).length = q^6 := by
  have h : ∀ r, 1 + total outerSize r = (r+1)^6 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [total, show 1 + (outerSize r + total outerSize r) =
        outerSize r + (1 + total outerSize r) by omega, ih, outerSize, firstDiff, poly2]
      grind
  rw [tour,List.length_append,chain_length outer_len]
  change 1 + total outerSize (q-1) = _
  rw [h,Nat.sub_add_cancel hq]

end

/-! ## Locating an arbitrary support -/

section

variable {v t w u g : W} {a b c d i j k p r q : Nat}

theorem place_pair (hab : a < b) (hb : b < q) :
    ∃ g p, Closed (V2 b) g ∧ (g = [] ∨ g = gap b (q-1-b)) ∧
      Placed (V2 a) (binary a b (q-1-b) g) (V2 0) (tour q) p := by
  by_cases h : a = 0
  · subst a
    obtain ⟨p,pl⟩ := outer_place q b hab hb
    exact ⟨_,p,gap_closed _ _,Or.inr rfl,pl⟩
  obtain ⟨p,pl⟩ := outer_place q a (by omega) (by omega)
  obtain ⟨x,px,_,_⟩ := inner_place a (q-1-a) b hab (by omega)
  rw [show a+(q-1-a)-b = q-1-b by omega] at px
  exact ⟨[],_,List.prefix_rfl,Or.inl rfl,px.thenAt pl⟩

theorem adjacent {a b : Nat} {l : W} (h : (a::b::l).Pairwise (· < ·)) : a < b :=
  (List.pairwise_cons.mp h).1 b (by simp)

theorem rich_of_binary
    (two : ∀ a b, a < b → b < q → Supports 6 (V2 0) (tour q) [a,b]) :
    Rich 6 q (V2 0) (tour q) := by
  intro A inc ov lo hi
  cases A with
  | nil => simp at lo
  | cons a A =>
    cases A with
    | nil => simp at lo
    | cons b A =>
      have hab := adjacent inc
      have hb := ov b (by simp)
      cases A with
      | nil => exact two a b hab hb
      | cons c A =>
        obtain ⟨g,p,cg,_,pl⟩ := place_pair hab hb
        have hbc := adjacent inc.tail
        have hc := ov c (by simp)
        obtain ⟨_,pc,_,_⟩ := child2 a b (q-1-b) c cg hbc (by omega)
        rw [show b+(q-1-b)-c = q-1-c by omega] at pc
        have top3 := pc.thenAt pl

        cases A with
        | nil => exact top3.supports (ss3 a b c _)
        | cons d A =>
          have hcd := adjacent inc.tail.tail
          have hd := ov d (by simp)
          obtain ⟨_,pd⟩ := child3 a b c (q-1-c) d hcd (by omega)
          rw [show c+(q-1-c)-d = q-1-d by omega] at pd
          have top4 := pd.thenAt top3
          cases A with
          | nil => exact top4.supports (ss4 a b c d _)
          | cons e A =>
            have hde := adjacent inc.tail.tail.tail
            have he := ov e (by simp)
            obtain ⟨_,pe⟩ := child4 a b c d (q-1-d) e hde (by omega)
            rw [show d+(q-1-d)-e = q-1-e by omega] at pe
            have top5 := pe.thenAt top4
            cases A with
            | nil => exact top5.supports (ss5 a b c d e _)
            | cons f A =>
              have hef := adjacent inc.tail.tail.tail.tail
              have hf := ov f (by simp)
              cases A with
              | cons x A => simp at hi
              | nil => exact top5.supports (lastSupport a b c d e _ f hef (by omega))

end

/-! ## Binary prefix witnesses and the main theorem -/

section

variable {v t w u g : W} {a b c d i j k p r q : Nat}

/- The four straddling pairs have length five and even nonzero
   difference. The remaining pairs lie entirely after the splice. -/
def binaryBits (k : Nat) (ps : List (Nat × Nat)) :=
  unionBits (fun (i,j) =>
    if i < j ∧ j < B2.len ∧ 6-k ≤ (j-i)%6 ∧ (j-i)%6 ≤ k ∧
      (5 ≤ i ∨ (k = 5 ∧ 5 ≤ j ∧ (j-i)%2 = 0)) ∧ B2.part i k = B2.part j k
    then flag 2 (B2.part i k) else 0) ps

def binary4 : List (Nat × Nat) := [
  (28,42),(17,20),(37,47),(35,44),(21,30),(32,59),(12,38),(26,41),
  (16,19),(9,24),(31,58),(15,60),(8,53),(7,39)]

theorem binary4_ok : complete 2 4 (binaryBits 4 binary4) := by
  unfold complete; decide +kernel

def binary5 : List (Nat × Nat) := [
  (1,27),(28,42),(2,46),(17,43),(20,29),(47,51),(3,37),(25,44),
  (18,35),(21,23),(10,30),(48,59),(32,52),(38,55),(4,12),(26,61),
  (41,45),(16,19),(36,50),(24,34),(9,22),(31,58),(11,54),(40,60),
  (15,49),(8,33),(53,57),(14,39),(7,56),(6,13)]

theorem binary5_ok : complete 2 5 (binaryBits 5 binary5) := by
  unfold complete; decide +kernel

theorem odd_gap (b r : Nat) : (gap b r).length%2 = 1 := by
  have h := total_mod (F:=F2) (n:=2) (fun j => by have := F2_mod j; omega) r
  rw [gap_len]; omega

theorem binary_witness {ps : List (Nat × Nat)} (cert : complete 2 k (binaryBits k ps))
    (hu : Uses 2 u) (eq : u.length = k) (hk : k ≤ 5)
    (cl : Closed (V2 b) g) (odd : g = [] ∨ g.length%2 = 1) :
    Pair 6 (V2 a) (frame a b g) (u.map (label [a,b])) := by
  obtain ⟨⟨i,j⟩,_,h⟩ := union_mem (full_bit hu eq cert)
  simp only at h
  split at h
  next good =>
    obtain ⟨lt,le,lo,up,robust,same⟩ := good
    have hi : Visit B2.root B2.body i u := by
      rw [flag_eq hu.1 (eq.trans (B2.part_len i k).symm) h]
      exact Block.visit (Nat.lt_trans lt le) (by change k ≤ 6; omega)
    have hj : Visit B2.root B2.body j u := by
      rw [flag_eq hu.1 (eq.trans (B2.part_len i k).symm) h,same]
      exact Block.visit le (by change k ≤ 6; omega)
    refine ⟨_,_,(hi.map (label [a,b])).afterSplice (gate a b) rfl cl,
      (hj.map (label [a,b])).afterSplice (gate a b) rfl cl,?_⟩
    rw [List.length_map,eq]
    have evenOrOdd : g.length = 0 ∨ g.length%2 = 1 := by simpa using odd
    simp [Gap,low,bump]
    split <;> split <;> omega
  next => simp at h

theorem binary_support (hab : a < b) (hb : b < q) :
    Supports 6 (V2 0) (tour q) [a,b] := by
  obtain ⟨g,p,cl,hg,pl⟩ := place_pair hab hb
  have odd : g = [] ∨ g.length%2 = 1 := by
    rcases hg with e|e
    · exact Or.inl e
    · rw [e]
      exact Or.inr (odd_gap _ _)
  apply pl.supports
  intro u hu _
  change Uses 2 u at hu
  unfold Target
  rw [List.length_map]
  refine ⟨binary_edges a b _ cl hu, ?_⟩
  intro hk
  apply (binary_lift a b _ cl).pair
  unfold Hard at hk
  have cases : u.length = 4 ∨ u.length = 5 := by omega
  rcases cases with e|e
  · exact binary_witness binary4_ok hu e (by decide) cl odd
  · exact binary_witness binary5_ok hu e (by decide) cl odd

theorem built (q : Nat) (hq : 3 ≤ q) : Built 6 q (V2 0) (tour q) :=
  ⟨period q (by omega),rfl,tour_closed q,loops q,rich_of_binary (fun _ _ => binary_support)⟩

/-- The specified cut starts at the unique all-zero window. -/
theorem orderSix (q : Nat) (hq : 3 ≤ q) :
    (tour q).length = q^6 ∧ Occurs (linear (tour q) 0 6) 0 [0,0,0,0,0,0] ∧
    Optimal q 6 (linear (tour q) 0 6) := by
  have h := built q hq
  have len := h.len
  have := Nat.pow_le_pow_left hq 6
  refine ⟨len,?_,atSix h hq⟩
  exact (starts_zero q).linear_at (a:=0) (n:=6) h.closed h.root (by omega) (by omega)

#print axioms orderSix

end

end OrderSix
