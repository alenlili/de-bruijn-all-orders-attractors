import Std

/-!
# Order four de Bruijn cycles and minimum string attractors

Lean 4.24.0. All positions, including the cut, are zero based.
The main theorem is `OrderFour.orderFour` at the end of the file.
The word `tour q` is independent of the cut.
-/

namespace OrderFour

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

theorem atFour (h : Built 4 q v t) (hq : 3 ≤ q) :
    ∀ a, a < q^4 → Optimal q 4 (linear t a 4) := by
  have eq := h.len
  have ht : 4 ≤ t.length := by
    have := Nat.pow_le_pow_left hq 4
    omega
  have md : t.length%4 = 0 ∨ t.length%4 = 1 := by
    rw [eq,Nat.pow_mod]
    have e : q%4 = 0 ∨ q%4 = 1 ∨ q%4 = 2 ∨ q%4 = 3 := by omega
    rcases e with e|e|e|e <;> rw [e] <;> decide
  intro a ha
  apply finish h (Or.inl rfl) ht (by omega)
  intro k hk i j hi hj hg
  simp only [Hard] at hk
  simp only [Gap, low, ↓reduceIte] at hg
  unfold shift
  split <;> split <;> omega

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

def B2 : Block := ⟨11101011001000, 14, 4⟩

theorem B2close : Closed B2.root B2.body := Block.closed (by decide) (by decide +kernel)

theorem B2full : complete 2 4 (B2.edgeBits 2 4) := by unfold complete; decide +kernel

def B3 : Block := ⟨100212010221012201202110201120012102100, 36, 4⟩

theorem B3close : Closed B3.root B3.body := Block.closed (by decide) (by decide +kernel)

theorem B3full : complete 3 4 (B3.edgeBits 3 6) := by unfold complete; decide +kernel

end

/-! ## Witness steps and first visits -/

section

set_option maxRecDepth 10000

set_option maxHeartbeats 4000000

def witnesses3_3 : List (Nat × Nat) := [
  (1,4),(9,19),(21,31),(2,17),(3,14),(6,20)]

theorem ok3_3 : complete 3 3 (B3.pairBits 3 3 0 witnesses3_3) := by
  unfold complete; decide +kernel

def hooks : List Nat := [
  1,2,3,6,9,12]

end

/-! ## Expanded walks on three or more letters -/

section

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
variable {v t w u bdy : W} {i j k p q : Nat}

/- The original first visits used to attach the wheels. The second check
   covers every full-support rotation, not just the chosen representatives. -/
theorem hook_bounds : ∀ i ∈ hooks, i < B3.len := by
  exact fun _ hi => of_decide_eq_true (List.all_eq_true.mp
    (show hooks.all (fun i => decide (i < B3.len)) = true by decide +kernel) _ hi)

theorem rotations : complete 4 4 (B3.ringBits 3 hooks) := by
  unfold complete; decide +kernel

def V2 (a : Nat) : W := [a,a,a]

def V3 (a b : Nat) : W := [a,a,b]

def W2 (a b : Nat) := B2.body.map (label [a,b])
theorem closed2 (a b : Nat) : Closed (V2 a) (W2 a b) :=
  B2close.map (label [a,b])

theorem len2 (a b : Nat) : (W2 a b).length = 14 := by
  rw [W2,List.length_map,Block.body_len]; rfl

theorem edges2 (a b : Nat) (hu : Uses 2 u) (elen : u.length = 4) :
    Found (V2 a) (W2 a b) (u.map (label [a,b])) :=
  (Block.edges (B:=B2) B2full hu elen).map (label [a,b])

theorem slot2 (a b : Nat) : Visit (V2 a) (W2 a b) 1 (V3 a b) :=
  (Block.visit (B:=B2) (by decide : 1 < B2.len) (by decide : 3 ≤ B2.order)).map
    (label [a,b])

def W3 (a b c : Nat) := B3.body.map (label [a,b,c])
theorem closed3 (a b c : Nat) : Closed (V3 a b) (W3 a b c) :=
  B3close.map (label [a,b,c])

theorem len3 (a b c : Nat) : (W3 a b c).length = 36 := by
  rw [W3,List.length_map,Block.body_len]; rfl

theorem edges3 (a b c : Nat) (hu : Uses 3 u) (elen : u.length = 4) :
    Found (V3 a b) (W3 a b c) (u.map (label [a,b,c])) :=
  (Block.edges (B:=B3) B3full hu elen).map (label [a,b,c])

theorem raw3 (a b c : Nat) : Supports 4 (V3 a b) (W3 a b c) [a,b,c] := by
  intro u hu _
  change Uses 3 u at hu
  unfold Target
  rw [List.length_map]
  refine ⟨edges3 a b c hu, ?_⟩
  intro hk
  unfold Hard at hk
  have := hu.le
  have eq : u.length = 3 := by omega
  exact (Block.pairs (B:=B3) ok3_3 (by decide) hu eq).map (label [a,b,c])

/- Sizes of expanded support blocks. -/
def F3 (r : Nat) := 36 + 6*(r*4)

def F2 (r : Nat) := 14 + total F3 r

def outerSize (r : Nat) := F2 r + (1 + total F2 r)

theorem div3 (r : Nat) : F3 r % 4 = 0 := by
  unfold F3

  omega

def S3 (a b c r : Nat) := (B3.expand (label [a,b,c]) (c+1) r hooks).1

theorem exp3 (a b c r : Nat) :
    Block.Expansion B3 (label [a,b,c]) (c+1) r hooks
      (B3.expand (label [a,b,c]) (c+1) r hooks) :=
  Block.expand_ok (B:=B3) (by decide) B3close hook_bounds (label [a,b,c]) (c+1) r

theorem sc3 (a b c r : Nat) : Closed (V3 a b) (S3 a b c r) :=
  (exp3 a b c r).closed

theorem sl3 (a b c r : Nat) : (S3 a b c r).length = F3 r :=
  (exp3 a b c r).len

theorem ss3 (a b c r : Nat) : Supports 4 (V3 a b) (S3 a b c r) [a,b,c] :=
  (exp3 a b c r).lift.supports (raw3 a b c)

theorem lastSupport (a b c r d : Nat) (lo : c < d) (hi : d < c+1+r) :
    Supports 4 (V3 a b) (S3 a b c r) [a,b,c,d] := by
  intro u hu _
  change Uses 4 u at hu
  have := hu.le
  unfold Target
  rw [List.length_map]
  refine ⟨?_,by unfold Hard; omega⟩
  intro eq
  have ex := (exp3 a b c r)
  have h := ex.full (s:=3) (by decide) rotations lo hi hu eq
  rw [show extend 3 (label [a,b,c]) d = label [a,b,c,d]
    from extend_eq [a,b,c] d] at h
  exact h

end

/-! ## Binary walks and the length of the cycle -/

section

set_option maxRecDepth 6000
variable {v t w u g : W} {a b c d i j k p r q : Nat}

/- Insert at step 11 first, then at step 1. Both numbers refer to
   the unmodified binary template. -/
theorem gate (a b : Nat) : Visit (V2 a) (W2 a b) 11 (V2 b) :=
  (Block.visit (B:=B2) (by decide : 11 < B2.len) (by decide : 3 ≤ B2.order)).map
    (label [a,b])

def frame (a b : Nat) (g : W) := splice (W2 a b) 11 g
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
    Lift 4 (V2 a) (frame a b g) (binary a b r g) (bump 1 (branches a b r).length) :=
  (liftId 4 _ _).insert (hub a b h) rfl (branches_closed a b r)
    (by rw [branches_len]; exact total_mod div3 r)

theorem binary_edges (a b r : Nat) (h : Closed (V2 b) g) (hu : Uses 2 u) (e : u.length = 4) :
    Found (V2 a) (binary a b r g) (u.map (label [a,b])) := by
  obtain ⟨i,hi⟩ := edges2 a b hu e
  exact ⟨_, (binary_lift a b r h).move (hi.afterSplice (gate a b) rfl h)⟩

theorem child2 (a b r c : Nat) (h : Closed (V2 b) g) (lo : b < c) (hi : c < b+1+r) :
    ∃ p, Placed (V3 a b) (S3 a b c (b+r-c)) (V2 a) (binary a b r g) p ∧
      p%4 = 1 ∧ p+(S3 a b c (b+r-c)).length ≤ 1+total F3 r := by
  obtain ⟨p,pl,md⟩ := chain_place (a:=b+1) (sc3 a b) lo hi
  rw [show b+1+r-1-c = b+r-c by omega] at pl
  have mm := md 0 4 (fun x j => by rw [sl3,div3])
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
    Placed (V2 b) g (V2 a) (binary a b r g) (11 + total F3 r) := by
  refine (splice_place (gate a b) rfl g).afterLift (binary_lift a b r h) ?_ ?_
  · intro i
    rw [branches_len,bump,if_neg (by omega : ¬ 11+i < 1)]
    omega
  · rw [binary_len,F2]; omega

theorem F2_mod (r : Nat) : F2 r % 4 = 2 := by
  have := total_mod div3 r
  unfold F2
  omega

theorem inner_place (b r c : Nat) (lo : b < c) (hi : c < b+1+r) :
    ∃ p, Placed (V2 b) (inner b c (b+r-c)) (V2 0) (outer b r) p ∧
      p%4 = (11+1+(c-(b+1))*2)%4 ∧ 11+1+total F3 r ≤ p := by
  obtain ⟨p,pl,md⟩ := chain_place (a:=b+1) (inner_closed b) lo hi
  rw [show b+1+r-1-c = b+r-c by omega] at pl
  have mm := md 2 4 (fun x j => by rw [inner_len,F2_mod])
  have := total_mod div3 r
  have g := (pl.thenAt (placeRight _ [b] _)).thenAt (frame_gap 0 b r (gap_closed b r))
  refine ⟨_,g,?_,?_⟩ <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem outer_place (q b : Nat) (lo : 0 < b) (hi : b < q) :
    ∃ p, Placed (V2 0) (outer b (q-1-b)) (V2 0) (tour q) p := by
  obtain ⟨p,pl⟩ := chain_member (a:=1) (r:=q-1) outer_closed lo (by omega : b < 1+(q-1))
  rw [show 1+(q-1)-1-b = q-1-b by omega] at pl
  exact ⟨_,pl.thenAt (placeRight _ [0] _)⟩

theorem loop_visit (b : Nat) : Visit (V2 b) [b] 0 (List.replicate 4 b) :=
  ⟨by simp,by simp [V2],List.prefix_rfl⟩

theorem starts_zero (q : Nat) : Visit (V2 0) (tour q) 0 (List.replicate 4 0) :=
  (loop_visit 0).front (chain_closed outer_closed _ _)

theorem loops (q x : Nat) (hx : x < q) :
    Found (V2 0) (tour q) (List.replicate 4 x) := by
  by_cases e : x = 0
  · subst x; exact ⟨_,starts_zero q⟩
  obtain ⟨p,pl⟩ := outer_place q x (by omega) hx
  exact (frame_gap 0 x _ (gap_closed x (q-1-x)) |>.thenAt pl).found
    ⟨_,(loop_visit x).front (chain_closed (inner_closed x) _ _)⟩

/- Forward differences of r^4. Summing the child lengths recovers the exact period. -/

theorem poly3 (r : Nat) : F3 r = 36 + 24*r := by
  unfold F3
  grind

theorem poly2 (r : Nat) : F2 r = 14 + 24*r + 12*r^2 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have e : F2 (r+1) = F2 r + F3 r := by unfold F2; rw [total]; omega
    rw [e,ih,poly3]
    grind

theorem firstDiff (r : Nat) : 1 + total F2 r = 1 + 4*r + 6*r^2 + 4*r^3 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [total,poly2]
    have hh : 1 + (14 + 24*r + 12*r^2 + total F2 r) =
        (14 + 24*r + 12*r^2) + (1 + total F2 r) := by omega
    rw [hh,ih]
    grind

theorem period (q : Nat) (hq : 0 < q) : (tour q).length = q^4 := by
  have h : ∀ r, 1 + total outerSize r = (r+1)^4 := by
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
    (two : ∀ a b, a < b → b < q → Supports 4 (V2 0) (tour q) [a,b]) :
    Rich 4 q (V2 0) (tour q) := by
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
          cases A with
          | cons x A => simp at hi
          | nil => exact top3.supports (lastSupport a b c _ d hcd (by omega))

end

/-! ## Binary prefix witnesses and the main theorem -/

section

variable {v t w u g : W} {a b c d i j k p r q : Nat}

/- The original binary steps are displaced only by the two insertions.
   For steps 1 through 10 the gap at step 11 has no effect. -/
theorem binaryStep (a b r i : Nat) (cl : Closed (V2 b) g) (lo : 1 ≤ i) (hi : i < 11) :
    Visit (V2 a) (binary a b r g) (i + total F3 r) ((B2.part i 3).map (label [a,b])) := by
  have h := (Block.visit (B:=B2) (by change i < 14; omega : i < B2.len)
    (by decide : 3 ≤ B2.order)).map (label [a,b])
  have h' := (binary_lift a b r cl).move (h.afterSplice (gate a b) rfl cl)
  simpa only [bump,if_pos hi,if_neg (Nat.not_lt.mpr lo),branches_len] using h'

theorem originalPair (a b r i j : Nat) (cl : Closed (V2 b) g)
    (hi : i < 14) (hj : j < 14) (same : B2.part i 3 = B2.part j 3)
    (dist : Gap 4 3 (bump 11 g.length i) (bump 11 g.length j)) :
    Pair 4 (V2 a) (binary a b r g) ((B2.part i 3).map (label [a,b])) := by
  have h1 := (Block.visit (B:=B2) (i:=i) hi (by decide : 3 ≤ B2.order)).map (label [a,b])
  have h2 := (Block.visit (B:=B2) (i:=j) hj (by decide : 3 ≤ B2.order)).map (label [a,b])
  rw [← same] at h2
  exact (binary_lift a b r cl).pair
    ⟨_,_,h1.afterSplice (gate a b) rfl cl,h2.afterSplice (gate a b) rfl cl,
      by rw [List.length_map,Block.part_len]; exact dist⟩

/-- A visit in Q occurs before the return to the old step 1 of P. -/
theorem inQ (b r c i : Nat) (lo : b < c) (hi : c < b+1+r) (lt : i < 36) :
    ∃ j, Visit (V2 0) (outer b r) j ((B3.part i 3).map (label [0,b,c])) ∧
      j%4 = (1+i)%4 ∧ j < 1+total F3 r := by
  obtain ⟨p,pl,md,le⟩ := child2 0 b r c (gap_closed b r) lo hi
  have h := (Block.visit (B:=B3) (i:=i) lt (by decide : 3 ≤ B3.order)).map (label [0,b,c])
  have ex := (exp3 0 b c (b+r-c)).lift
  have h' := ex.move h
  have mm := ex.same i
  change _ % 4 = i%4 at mm
  have hr : _ < (S3 0 b c (b+r-c)).length := h'.1
  exact ⟨_,pl.lift h',by omega,by omega⟩

theorem outerLate (b r i j : Nat) (hr : 0 < r) (li : i < 36) (lj : 1 ≤ j)
    (uj : j < 11) (mi : (1+i)%4 = 0) (mj : 2 ≤ j%4)
    (eq : (B3.part i 3).map (label [0,b,b+r]) = (B2.part j 3).map (label [0,b])) :
    Pair 4 (V2 0) (outer b r) ((B2.part j 3).map (label [0,b])) := by
  obtain ⟨x,hx,md,lt⟩ := inQ b r (b+r) i (by omega) (by omega) li
  rw [eq] at hx
  have := total_mod div3 r
  refine ⟨_,_,hx,binaryStep 0 b r j (gap_closed b r) lj uj,?_⟩
  simp [Gap,low]; omega

theorem inner011 (b r c : Nat) (lo : b < c) (hi : c < b+1+r) :
    Pair 4 (V2 0) (outer b r) [b,c,c] := by
  obtain ⟨i,h,md,lt⟩ := inQ b r c 27 lo hi (by decide)
  obtain ⟨p,pl,mp,le⟩ := inner_place b r c lo hi
  have hh : Visit (V2 0) (outer b r) i [b,c,c] := h
  have := total_mod div3 (b+r-c)
  by_cases hp : p%4 = 0
  · refine ⟨_,_,hh,pl.lift (binaryStep b c _ 10 (g:=[]) List.prefix_rfl
      (by decide) (by decide)),?_⟩
    simp [Gap,low]; omega
  · refine ⟨_,_,hh,pl.lift (binaryStep b c _ 5 (g:=[]) List.prefix_rfl
      (by decide) (by decide)),?_⟩
    simp [Gap,low]; omega

theorem lastTwo (a r : Nat) :
    ∃ t, chain outer a (r+2) = t ++ (outer (a+r) 1 ++ outer (a+r+1) 0) := by
  induction r generalizing a with
  | zero => exact ⟨[],by simp [chain]⟩
  | succ r ih =>
    obtain ⟨t,h⟩ := ih (a+1)
    refine ⟨outer a (r+2) ++ t, ?_⟩
    rw [show r.succ+2 = (r+2)+1 by omega, chain, h, List.append_assoc,
      show a+1+r = a+r.succ by omega]

/-- The preceding outer block supplies 0mm at step 22 of Q. -/
theorem final011 (hq : 3 ≤ q) (e : b = q-1) : Pair 4 (V2 0) (tour q) [0,b,b] := by
  obtain ⟨t,h⟩ := lastTwo 1 (q-3)
  rw [show q-3+2 = q-1 by omega,show 1+(q-3) = b-1 by omega,
    show b-1+1 = b by omega] at h
  rw [tour,h]
  apply (placeRight _ _ _).pair
  apply (placeRight _ _ _).pair
  obtain ⟨i,hi,md,lt⟩ := inQ (b-1) 1 b 22 (by omega) (by omega) (by decide)
  have ha : Visit (V2 0) (outer (b-1) 1) i [0,b,b] := hi
  have hb : Visit (V2 0) (outer b 0) (5+total F3 0) [0,b,b] :=
    binaryStep 0 b 0 5 (gap_closed b 0) (by decide) (by decide)
  refine ⟨_,_,ha.front (outer_closed b 0),hb.back _,?_⟩
  rw [outer_len]
  change i < 1 + 36 at lt
  change Gap 4 3 i (65+(5+0))
  simp [Gap,low]; omega

theorem binaryTypes (h : Uses 2 u) (e : u.length = 3) :
    u = [0,0,1] ∨ u = [0,1,0] ∨ u = [1,0,1] ∨
    u = [1,0,0] ∨ u = [1,1,0] ∨ u = [0,1,1] := by
  cases u with
  | nil => simp at e
  | cons x u =>
    cases u with
    | nil => simp at e
    | cons y u =>
      obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp (by simpa using e)
      have hx := h.1 x (by simp)
      have hy := h.1 y (by simp)
      have hz := h.1 z (by simp)
      have zero := h.2 0 (by decide)
      have one := h.2 1 (by decide)
      simp at zero one ⊢
      omega

theorem innerOrLast (a b r : Nat) (cl : Closed (V2 b) g) (e : g.length ≤ 1) :
    Pair 4 (V2 a) (binary a b r g) [b,a,a] ∧
    Pair 4 (V2 a) (binary a b r g) [b,b,a] := by
  exact ⟨originalPair a b r 3 13 cl (by decide) (by decide) (by decide)
    (by simp [Gap,low,bump]; omega),
    originalPair a b r 6 12 cl (by decide) (by decide) (by decide)
    (by simp [Gap,low,bump]; omega)⟩

theorem latePairs (hq : 3 ≤ q) (hab : a < b) (hb : b < q) :
    Pair 4 (V2 0) (tour q) [b,a,a] ∧ Pair 4 (V2 0) (tour q) [b,b,a] ∧
    Pair 4 (V2 0) (tour q) [a,b,b] := by
  by_cases ha : a = 0
  · subst a
    obtain ⟨p,pl⟩ := outer_place q b hab hb
    by_cases e : b = q-1
    · have small : (gap b (q-1-b)).length ≤ 1 := by
        rw [gap_len,show q-1-b = 0 by omega,total]; decide
      obtain ⟨x,y⟩ := innerOrLast 0 b _ (gap_closed b _) small
      exact ⟨pl.pair x,pl.pair y,final011 hq e⟩
    have h : 0 < q-1-b := by omega
    exact ⟨pl.pair (outerLate b _ 7 3 h (by decide) (by decide) (by decide)
        (by decide) (by decide) rfl),
      pl.pair (outerLate b _ 11 6 h (by decide) (by decide) (by decide)
        (by decide) (by decide) rfl),
      pl.pair (outerLate b _ 15 10 h (by decide) (by decide) (by decide)
        (by decide) (by decide) rfl)⟩
  obtain ⟨p,pl⟩ := outer_place q a (by omega) (by omega)
  obtain ⟨_,ph,_,_⟩ := inner_place a (q-1-a) b hab (by omega)
  obtain ⟨x,y⟩ := innerOrLast a b (a+(q-1-a)-b) (g:=[]) List.prefix_rfl (by decide)
  exact ⟨pl.pair (ph.pair x),pl.pair (ph.pair y),pl.pair (inner011 a _ b hab (by omega))⟩

theorem binary_support (hq : 3 ≤ q) (hab : a < b) (hb : b < q) :
    Supports 4 (V2 0) (tour q) [a,b] := by
  obtain ⟨g,p,cl,_,pl⟩ := place_pair hab hb
  intro u hu _
  change Uses 2 u at hu
  unfold Target
  rw [List.length_map]
  refine ⟨fun h => pl.found (binary_edges a b _ cl hu h), ?_⟩
  intro hk
  unfold Hard at hk
  obtain ⟨x,y,z⟩ := latePairs hq hab hb
  rcases binaryTypes hu (by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact pl.pair (originalPair a b _ 1 4 cl (by decide) (by decide) (by decide)
      (by simp [Gap,bump,low]))
  · exact pl.pair (originalPair a b _ 2 8 cl (by decide) (by decide) (by decide)
      (by simp [Gap,bump,low]))
  · exact pl.pair (originalPair a b _ 7 9 cl (by decide) (by decide) (by decide)
      (by simp [Gap,bump,low]))
  · exact x
  · exact y
  · exact z

theorem built (q : Nat) (hq : 3 ≤ q) : Built 4 q (V2 0) (tour q) :=
  ⟨period q (by omega),rfl,tour_closed q,loops q,rich_of_binary (fun _ _ => binary_support hq)⟩

/-- One and the same cycle, with the universal quantifier over cuts inside. -/
theorem orderFour (q : Nat) (hq : 3 ≤ q) :
    (tour q).length = q^4 ∧ ∀ a, a < q^4 → Optimal q 4 (linear (tour q) a 4) :=
  ⟨(built q hq).len,atFour (built q hq) hq⟩

#print axioms orderFour

end

end OrderFour
