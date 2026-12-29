import Attractors

/-!
# Rotation tours and optimal attractors

Companion to Attractors.lean. All positions here are zero-based.
See README.md for the exact hypotheses and their correspondence to
the combinatorial construction. The general theorem core_optimal
has explicit hypotheses on a partial walk. The separate theorem
group_at_slot constructs each divisor group, including the internals
of its bridges, without assumptions about that walk. The unconditional
instances of Solved in this file include arbitrary prime order.
-/

namespace Attractors.Join

/-! ## Rotation classes, common vertices and splicing -/

section
/- A class is represented by any of its periodic infinite extensions.
   The step at index i starts at coordinate i, even when the least period
   is smaller than the order. -/
variable {α : Type} {k i j r d n a b : Nat} {x y z : Word α}

abbrev Walk (α : Type) := List (Word α)
def rot (x : Word α) (i : Nat) : Word α := fun j => x (i+j)
def Cyclic (k : Nat) (x : Word α) := rot x k = x
def Least (x : Word α) (d : Nat) :=
  0 < d ∧ Cyclic d x ∧ ∀ i, 0 < i → i < d → rot x i ≠ x
def vertex (k : Nat) (x y : Word α) := ∀ r, r+1 < k → x r = y r

@[simp] theorem rot_zero (x : Word α) : rot x 0 = x := by funext; simp [rot]
theorem rot_add (x : Word α) (i j : Nat) : rot (rot x i) j = rot x (i+j) := by
  funext; simp [rot,Nat.add_assoc]

theorem Cyclic.rotated (h : Cyclic k x) (i : Nat) : Cyclic k (rot x i) := by
  unfold Cyclic
  rw [rot_add,Nat.add_comm,← rot_add,h]

theorem Cyclic.reduce (h : Cyclic k x) (i : Nat) : rot x (i%k) = rot x i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hk : k=0
    · simp [hk]
    by_cases lt : i < k
    · rw [Nat.mod_eq_of_lt lt]
    rw [Nat.mod_eq_sub_mod (by omega : k ≤ i),ih _ (by omega)]
    calc
      _ = rot (rot x k) (i-k) := by rw [h]
      _ = _ := by rw [rot_add,Nat.add_sub_of_le (by omega : k ≤ i)]

theorem Cyclic.coord (h : Cyclic k x) (i : Nat) : x (i%k) = x i := by
  simpa [rot] using congrFun (h.reduce i) 0

theorem Cyclic.recover (h : Cyclic k x) (hk : 0 < k) (i : Nat) :
    rot (rot x i) (k-i%k) = x := by
  rw [← h.reduce i,rot_add]
  rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt i (by omega : 0 < k)))]
  exact h

theorem agree (hk : 0 < k) (a : Cyclic k x) (b : Cyclic k y)
    (e : ∀ i, i < k → x i = y i) : x = y := by
  funext i
  rw [← a.coord i,← b.coord i]
  exact e _ (Nat.mod_lt i hk)

theorem least_exists (hk : 0 < k) (h : Cyclic k x) : ∃ d, Least x d := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases early : ∃ i, 0 < i ∧ i < k ∧ rot x i = x
    · obtain ⟨i,p,lt,e⟩ := early
      exact ih i lt p e
    exact ⟨k,hk,h,fun i p lt e => early ⟨i,p,lt,e⟩⟩

theorem Least.divides (hd : Least x d) (h : Cyclic k x) : d ∣ k := by
  apply Nat.dvd_of_mod_eq_zero
  apply Classical.byContradiction
  intro hn
  exact hd.2.2 _ (Nat.pos_of_ne_zero hn) (Nat.mod_lt _ hd.1) ((hd.2.1.reduce k).trans h)

theorem Least.rotated (hd : Least x d) (i : Nat) : Least (rot x i) d := by
  refine ⟨hd.1,hd.2.1.rotated _,?_⟩
  intro j hj hj' eq
  apply hd.2.2 j hj hj'
  rw [rot_add,Nat.add_comm,← rot_add] at eq
  exact ((hd.2.1.rotated j).recover hd.1 i).symm.trans
    ((congrArg (fun t => rot t (d-i%d)) eq).trans (hd.2.1.recover hd.1 i))

theorem Least.distinct (hd : Least x d) (lt : i < j) (hj : j < d) :
    rot x i ≠ rot x j := by
  intro eq
  apply (hd.rotated i).2.2 (j-i) (by omega) (by omega)
  rw [rot_add,Nat.add_sub_of_le (by omega : i ≤ j)]
  exact eq.symm

def ring (x : Word α) (d : Nat) := (List.range d).map (rot x)
@[simp] theorem ring_len (x : Word α) (d : Nat) : (ring x d).length = d := by simp [ring]

/-- No duplicate edges, with every rotation of every member present. -/
structure Pool (k : Nat) (t : Walk α) : Prop where
  nd : t.Nodup
  cyclic : ∀ x ∈ t, Cyclic k x
  turns : ∀ x ∈ t, ∀ i, rot x i ∈ t

variable {t l u v : Walk α}

theorem Least.mem_ring (hd : Least x d) (i : Nat) : rot x i ∈ ring x d :=
  List.mem_map.mpr ⟨i%d,List.mem_range.mpr (Nat.mod_lt _ hd.1),hd.2.1.reduce i⟩

theorem Least.base (hd : Least x d) : x ∈ ring x d := by simpa using hd.mem_ring 0

theorem ring_pool (h : Cyclic k x) (hd : Least x d) : Pool k (ring x d) := by
  constructor
  · rw [ring,List.Nodup,List.pairwise_map]
    exact List.pairwise_lt_range.imp_of_mem
      (fun _ hj lt => hd.distinct lt (List.mem_range.mp hj))
  · intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact h.rotated _
  · intro y hy j
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    rw [rot_add]
    exact hd.mem_ring _

theorem Pool.add (ht : Pool k (l ++ t)) (hu : Pool k u)
    (sep : ∀ x ∈ u, x ∉ l ++ t) : Pool k (l ++ (u ++ t)) := by
  have perm : (l ++ u ++ t).Perm (u ++ (l ++ t)) := by
    rw [← List.append_assoc]
    exact List.Perm.append_right _ (List.perm_append_comm)
  rw [List.append_assoc] at perm
  constructor
  · apply List.Nodup.perm _ perm.symm
    rw [List.nodup_append]
    exact ⟨hu.nd,ht.nd,fun x hx y hy e => sep x hx (e.symm ▸ hy)⟩
  · intro x hx
    exact (List.mem_append.mp (perm.subset hx)).elim (hu.cyclic x) (ht.cyclic x)
  · intro x hx i
    apply perm.symm.subset
    rcases List.mem_append.mp (perm.subset hx) with h|h
    · exact List.mem_append.mpr (Or.inl (hu.turns _ h _))
    · exact List.mem_append.mpr (Or.inr (ht.turns _ h _))

theorem Pool.fresh (ht : Pool k t) (hk : 0 < k) (h : Cyclic k x) (miss : x ∉ t) :
    ∀ y ∈ ring x d, y ∉ t := by
  intro y hy e
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  exact miss ((h.recover hk i) ▸ ht.turns _ e (k-i%k))

/-- An emitted edge x changes the current vertex from the prefix of x
    to the prefix of its one-step rotation. -/
def Path (k : Nat) (a : Word α) : Walk α → Word α → Prop
  | [], b => vertex k a b
  | x::t, b => vertex k a x ∧ Path k (rot x 1) t b

theorem vertex.refl (k : Nat) (x : Word α) : vertex k x x := fun _ _ => rfl
theorem vertex.symm (h : vertex k x y) : vertex k y x := fun i hi => (h i hi).symm
theorem vertex.trans (h : vertex k x y) (g : vertex k y z) : vertex k x z :=
  fun i hi => (h i hi).trans (g i hi)

theorem Path.before (h : Path k x t y) (e : vertex k z x) : Path k z t y := by
  cases t with
  | nil => exact e.trans h
  | cons a t => exact ⟨e.trans h.1,h.2⟩

theorem Path.append (h : Path k x t y) (e : Path k y u z) : Path k x (t++u) z := by
  induction t generalizing x with
  | nil => exact e.before h
  | cons a t ih => exact ⟨h.1,ih h.2⟩

theorem Path.cut {a b : Word α} (h : Path k a (l ++ x::t) b) :
    Path k a l x ∧ Path k (rot x 1) t b := by
  induction l generalizing a with
  | nil => exact h
  | cons c l ih =>
    have e := ih h.2
    exact ⟨⟨h.1,e.1⟩,e.2⟩

theorem Path.insert {a b : Word α} (h : Path k a (l ++ x::t) b)
    (uLoop : Path k y u y) (e : vertex k x y) :
    Path k a (l ++ (u ++ x::t)) b :=
  h.cut.1.append ((uLoop.before e).append (show Path k y (x::t) b from ⟨e.symm,h.cut.2⟩))

theorem path_ring (k : Nat) (x : Word α) (d : Nat) : Path k x (ring x d) (rot x d) := by
  induction d with
  | zero => rw [rot_zero]; exact vertex.refl _ _
  | succ d ih =>
    have e : ring x (d+1) = ring x d ++ [rot x d] := by simp [ring,List.range_succ]
    rw [e]
    apply ih.append
    exact ⟨vertex.refl _ _,by rw [rot_add]; exact vertex.refl _ _⟩

theorem Least.loop (hd : Least x d) (k : Nat) : Path k x (ring x d) x := by
  have h := path_ring k x d
  rwa [hd.2.1] at h

/-- A position in a walk, with an explicit split for insertions. -/
def At (t : Walk α) (i : Nat) (x : Word α) := ∃ l r, t = l ++ x::r ∧ l.length = i

theorem At.lt (h : At t i x) : i < t.length := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  simp
theorem At.mem (h : At t i x) : x ∈ t := by
  obtain ⟨l,r,rfl,_⟩ := h
  simp
theorem At.front (h : At t i x) (u : Walk α) : At (t++u) i x := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact ⟨l,r++u,by simp,rfl⟩
theorem At.back (h : At t i x) (u : Walk α) : At (u++t) (u.length+i) x := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact ⟨u++l,r,by simp,by simp⟩

theorem At.append (h : At (t++u) i x) : At t i x ∨ ∃ j, i=t.length+j ∧ At u j x := by
  induction t generalizing i with
  | nil => exact Or.inr ⟨i,by simp,h⟩
  | cons a t ih =>
    obtain ⟨l,r,e,rfl⟩ := h
    cases l with
    | nil =>
      obtain ⟨rfl,_⟩ := List.cons.inj e
      exact Or.inl ⟨[],t,rfl,rfl⟩
    | cons b l =>
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      rcases ih ⟨l,r,eq,rfl⟩ with h|⟨j,ej,hj⟩
      · obtain ⟨l',r',eq',el'⟩ := h
        exact Or.inl ⟨a::l',r',by simp [eq'],by simp [el']⟩
      · exact Or.inr ⟨j, by simp; omega,hj⟩

theorem At.get {h : i < t.length} : At t i t[i] :=
  ⟨t.take i,t.drop (i+1),by rw [← List.drop_eq_getElem_cons h,List.take_append_drop],
    by simp [Nat.le_of_lt h]⟩

theorem At.value (a : At t i x) (h : i < t.length) : t[i] = x := by
  obtain ⟨l,r,rfl,rfl⟩ := a
  simp

theorem At.index (nd : t.Nodup) (h : At t i x) (g : At t j x) : i = j := by
  induction t generalizing i j with
  | nil => have := h.lt; simp at this
  | cons c t ih =>
    obtain ⟨l,r,e,rfl⟩ := h
    obtain ⟨u,v,f,rfl⟩ := g
    have ⟨nc,nt⟩ := List.nodup_cons.mp nd
    cases l <;> cases u <;> simp only [List.cons_append,List.nil_append,List.cons.injEq] at e f
    · rfl
    · exact False.elim (nc (by rw [e.1,f.2]; simp))
    · exact False.elim (nc (by rw [f.1,e.2]; simp))
    · exact congrArg Nat.succ (ih nt ⟨_,_,e.2,rfl⟩ ⟨_,_,f.2,rfl⟩)

theorem At.ring_value (h : At (ring x d) i y) : y = rot x i := by
  have lt := h.lt
  rw [ring_len] at lt
  simpa [ring] using (h.value h.lt).symm

theorem Path.next {a b : Word α} (h : Path k a t b) (g : At t i x) :
    (i+1 = t.length ∧ vertex k (rot x 1) b) ∨
    ∃ y, At t (i+1) y ∧ vertex k (rot x 1) y := by
  obtain ⟨l,r,rfl,rfl⟩ := g
  have pc := h.cut
  cases r with
  | nil => exact Or.inl ⟨by simp,pc.2⟩
  | cons c r => exact Or.inr ⟨c,⟨l++[x],r,by simp,by simp⟩,pc.2.1⟩

theorem Path.first {a b : Word α} (h : Path k a t b) (g : At t 0 x) :
    vertex k a x := by
  obtain ⟨l,r,rfl,e⟩ := g
  have := List.length_eq_zero_iff.mp e
  subst l
  exact h.1
end

/-! ## Exact enumeration and connection to tour_optimal -/

section
variable {α : Type} {x y : Word α} {z : α} {i j k n m d q : Nat}
variable {t u l r : Walk α}

def canon (k : Nat) (x : Word α) : Word α := fun i => x (i%k)
theorem normalized (x : Word α) (k : Nat) : Cyclic k (canon k x) := by
  funext; simp [rot,canon]
theorem Cyclic.canon_eq (h : Cyclic k x) : canon k x = x := funext h.coord

def letters (k : Nat) (x : Word α) := (List.range k).map x
@[simp] theorem letters_len (k : Nat) (x : Word α) : (letters k x).length = k := by simp [letters]

theorem letters_eq (hk : 0 < k) (hx : Cyclic k x) (hy : Cyclic k y)
    (eq : letters k x = letters k y) : x = y := by
  apply agree hk hx hy
  intro i hi
  have g := congrArg (fun a => a[i]?) eq
  simpa [letters,hi] using g

theorem covers_length {xs ys : List α} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    have mem := sub (by simp : a ∈ a::l)
    have e : l ⊆ ys.erase a := by
      intro x hx
      exact (List.mem_erase_of_ne (by intro eq; subst x; contradiction : x ≠ a)).mpr
        (sub (by simp [hx]))
    have := ih nl e
    have := List.length_pos_of_mem mem
    rw [List.length_cons]
    have := List.length_erase_of_mem mem
    omega

def words (q : Nat) : Nat → List (List (Fin q))
  | 0 => [[]]
  | n+1 => (List.finRange q).flatMap (fun a => (words q n).map (a::·))

theorem words_len (q k : Nat) : (words q k).length = q^k := by
  induction k with
  | zero => simp [words]
  | succ k ih => simp [words,List.length_flatMap,ih,List.map_const',Nat.pow_succ']

theorem fin_nd (q : Nat) : (List.finRange q).Nodup := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.finRange_succ,List.nodup_cons]
    exact ⟨by simp; intro x _ e; have := congrArg Fin.val e; simp at this, List.Pairwise.map _ (fun _ _ ne e => ne (Fin.succ_inj.mp e)) ih⟩

theorem words_nd (q k : Nat) : (words q k).Nodup := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words,List.Nodup,List.pairwise_flatMap]
    refine ⟨fun _ _ => List.Pairwise.map _ (fun _ _ ne e => ne (List.cons.inj e).2) ih,?_⟩
    apply (fin_nd q).imp
    intro a b ne x hx y hy e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact ne (List.cons.inj e).1

theorem words_mem {l : List (Fin q)} : l ∈ words q k ↔ l.length = k := by
  induction k generalizing l with
  | zero => simp [words]
  | succ k ih =>
    cases l with
    | nil => simp [words]
    | cons a l =>
      have h : a ∈ List.finRange q := List.mem_iff_getElem.mpr
        ⟨a.val,by simp,by simp⟩
      simp [words,ih,h]

variable {s : Walk (Fin q)}

theorem Pool.bound (h : Pool k s) (hk : 0 < k) : s.length ≤ q^k := by
  have nd : (s.map (letters k)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact h.nd.imp_of_mem fun hx hy ne eq =>
      ne (letters_eq hk (h.cyclic _ hx) (h.cyclic _ hy) eq)
  have sub : s.map (letters k) ⊆ words q k := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
    exact words_mem.mpr (letters_len _ _)
  simpa [words_len] using covers_length nd sub

def AllWords (k : Nat) (t : Walk α) := ∀ x, Cyclic k x → x ∈ t

theorem Pool.size (h : Pool k s) (hk : 0 < k) (z : Fin q) (all : AllWords k s) :
    s.length = q^k := by
  apply Nat.le_antisymm (h.bound hk)
  have sub : words q k ⊆ s.map (letters k) := by
    intro l hl
    have len := words_mem.mp hl
    let x : Word (Fin q) := fun i => l[i]?.getD z
    refine List.mem_map.mpr ⟨_,all _ (normalized x k),?_⟩
    apply List.ext_getElem
    · simp [len]
    intro i hi h'
    have lt : i < k := by omega
    simp [letters,canon,x,Nat.mod_eq_of_lt lt,List.getElem?_eq_getElem h']
  simpa [words_len] using covers_length (words_nd q k) sub

/-- Saturation by strict enlargement. No enumeration of the exponentially
    large set of words is used in the construction proof. -/
theorem maximal {P : Walk (Fin q) → Prop} (hk : 0 < k)
    (bounded : ∀ s, P s → Pool k s) (init : ∃ s, P s) :
    ∃ s, P s ∧ ∀ t, P t → t.length ≤ s.length := by
  obtain ⟨s,hs⟩ := init
  suffices ∀ m, ∀ s, P s → q^k ≤ m+s.length →
      ∃ s, P s ∧ ∀ t, P t → t.length ≤ s.length from this (q^k) s hs (by omega)
  intro m
  induction m with
  | zero =>
    intro t ht le
    exact ⟨t,ht, fun u hu => Nat.le_trans ((bounded _ hu).bound hk) (by omega)⟩
  | succ m ih =>
    intro t ht le
    by_cases grow : ∃ u, P u ∧ t.length < u.length
    · obtain ⟨u,hu,lt⟩ := grow
      exact ih u hu (by omega)
    · exact ⟨t,ht,fun u hu => Nat.le_of_not_lt (fun lt => grow ⟨u,hu,lt⟩)⟩

def table (t : Walk α) (z : α) : Edges α := fun i => t[i]?.getD (fun _ => z)

theorem At.table_eq (h : At t i x) (z : α) : table t z i = x := by
  simp [table,List.getElem?_eq_getElem h.lt,h.value h.lt]

theorem table_at {t : Walk α} (z : α) (hi : i < t.length) :
    At t i (table t z i) := by
  rw [At.table_eq (At.get (h:=hi)) z]
  exact At.get

theorem Path.overlap (h : Path k x t x) (z : α) : Overlap (table t z) t.length k := by
  intro i hi r hr
  rcases h.next (table_at z hi) with ⟨eq,e⟩|⟨y,hy,e⟩
  · rw [eq,Nat.mod_self]
    have first := h.first (table_at z (show 0 < t.length by omega))
    simpa [rot,Nat.add_comm] using (e.trans first) r hr
  · rw [Nat.mod_eq_of_lt hy.lt,hy.table_eq]
    simpa [rot,Nat.add_comm] using e r hr

theorem Pool.exact (h : Pool k t) (hk : 0 < k) (all : AllWords k t) (z : α) :
    Exact (table t z) t.length k := by
  constructor
  · intro w
    obtain ⟨l,u,e⟩ := List.mem_iff_append.mp (all _ (normalized w k))
    have a : At t l.length (canon k w) := ⟨_,_,e,rfl⟩
    refine ⟨_,a.lt,?_⟩
    intro j hj
    rw [a.table_eq]
    exact congrArg w (Nat.mod_eq_of_lt hj)
  intro i j hi hj e
  have a := table_at z hi
  have b := table_at z hj
  have eq := agree hk (h.cyclic _ a.mem) (h.cyclic _ b.mem) e
  exact At.index h.nd a (eq.symm ▸ b)

def Local (k : Nat) (z : α) (t : Walk α) :=
  ∀ i x, At t i x → ∀ n, n < k → offset k i < n → (∀ r, r < n → x r = z) →
    ∃ j y b, At t j y ∧ b+(k-n) ≤ k ∧ b ≤ offset k j ∧ offset k j < b+(k-n) ∧
      ∀ r, r < k-n → y (b+r) = x (n+r)

theorem Local.rescue (h : Local k z t) : Rescue (table t z) t.length k z := by
  intro i n hi hn drop hz
  obtain ⟨j,y,b,hy,le,lo,up,eq⟩ := h _ _ (table_at z hi) _ hn drop hz
  exact ⟨j,b,hy.lt,le,lo,up,by rw [hy.table_eq]; exact eq⟩

def Solved (q k : Nat) :=
  ∃ E : Edges (Fin q), Overlap E (q^k) k ∧ Exact E (q^k) k ∧
    let L := q^k + k - 1
    let G := grid L k
    G.Nodup ∧ G.length = L/k ∧ (∀ m ∈ G, m < L) ∧
    (∀ n, 0 < n → Covers (stream E (q^k)) L n G) ∧
    (∀ ms, Covers (stream E (q^k)) L k ms → G.length ≤ ms.length)

theorem solve {v : Word (Fin q)} {z : Fin q} (hk : 0 < k)
    (p : Pool k s) (c : Path k v s v) (all : AllWords k s) (h : Local k z s) :
    Solved q k := by
  have eq := p.size hk z all
  have pos : 0 < s.length := by rw [eq]; exact Nat.pow_pos (by have := z.isLt; omega)
  unfold Solved
  rw [← eq]
  exact ⟨_,c.overlap z,p.exact hk all z,tour_optimal pos hk (c.overlap z)
    (p.exact hk all z) h.rescue⟩
end

/-! ## Deleting one letter, rotation-invariant counts and tours on subalphabets -/

section
variable {α : Type} {x y : Word α} {z a b : α} {i j k n m d q : Nat}
variable {t u l r : Walk α}

def const (z : α) : Word α := fun _ => z
theorem const_cyc (k : Nat) (z : α) : Cyclic k (const z) := rfl
theorem const_least (z : α) : Least (const z) 1 :=
  ⟨by decide,rfl,fun _ h h' => by omega⟩

def replace (k : Nat) (x : Word α) (a : α) :=
  canon k (fun i => if i = k-1 then a else x i)

theorem replace_cyc (k : Nat) (x : Word α) (a : α) : Cyclic k (replace k x a) :=
  normalized _ _

theorem replace_vertex (k : Nat) (x : Word α) (a : α) : vertex k (replace k x a) x := by
  intro i hi
  simp [replace,canon,Nat.mod_eq_of_lt (by omega : i < k),show i ≠ k-1 by omega]

theorem replace_end (hk : 0 < k) (x : Word α) (a : α) : replace k x a (k-1) = a := by
  simp [replace,canon,Nat.mod_eq_of_lt (by omega : k-1 < k)]

/-- Move the changed coordinate to the end to expose the common vertex. -/
theorem link (hk : 0 < k) (hx : Cyclic k x) (hy : Cyclic k y)
    (hj : j < k) (h : ∀ i, i < k → i ≠ j → x i = y i) :
    vertex k (rot x (j+1)) (rot y (j+1)) := by
  intro r hr
  unfold rot
  rw [← hx.coord,← hy.coord]
  apply h _ (Nat.mod_lt _ hk)
  by_cases lt : j+1+r < k
  · rw [Nat.mod_eq_of_lt lt]; omega
  rw [Nat.mod_eq_sub_mod (by omega : k ≤ j+1+r),Nat.mod_eq_of_lt (by omega : j+1+r-k < k)]
  omega

theorem end_rot (h : Cyclic k x) (hk : 0 < k) (i : Nat) :
    rot x (i+1) (k-1) = x i := by
  unfold rot
  rw [show i+1+(k-1) = k+i by omega]
  exact congrFun h i

section
variable [DecidableEq α]
def mass (k : Nat) (z : α) (x : Word α) :=
  (letters k x).countP (fun a => decide (a ≠ z))

theorem mass_succ (z : α) (x : Word α) (m : Nat) :
    mass (m+1) z x = mass m z x + (if x m = z then 0 else 1) := by
  simp [mass,letters,List.range_succ,List.countP_cons]

theorem mass_rot1 (hx : Cyclic k x) (z : α) : mass k z (rot x 1) = mass k z x := by
  cases k with
  | zero => rfl
  | succ m =>
    have e : letters (m+1) x = x 0 :: letters m (rot x 1) := by
      unfold letters
      rw [List.range_succ_eq_map,List.map_cons,List.map_map]
      congr 2
      funext i
      simp [rot,Nat.add_comm]
    have eq : rot x 1 m = x 0 := by
      have h := congrFun hx 0
      simpa [rot,Nat.add_comm] using h
    rw [mass_succ,eq]
    unfold mass
    rw [e,List.countP_cons]
    simp

theorem mass_rot (hx : Cyclic k x) (z : α) (i : Nat) :
    mass k z (rot x i) = mass k z x := by
  induction i with
  | zero => simp
  | succ i ih => rw [← rot_add,mass_rot1 (hx.rotated i),ih]

theorem mass_zero (hk : 0 < k) (hx : Cyclic k x) (e : mass k z x = 0) :
    x = const z := by
  apply agree hk hx (const_cyc _ _)
  intro i hi
  have a : x i ∈ letters k x := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  simpa [const] using (List.countP_eq_zero.mp e _ a)

theorem replace_lighter (hk : 0 < k) (hx : x (k-1) ≠ z) :
    mass k z (replace k x z) < mass k z x := by
  cases k with
  | zero => omega
  | succ m =>
    have eq : letters m (replace (m+1) x z) = letters m x := by
      apply List.map_congr_left
      intro i hi
      exact replace_vertex _ _ _ i (Nat.succ_lt_succ (List.mem_range.mp hi))
    have hv : mass m z (replace (m+1) x z) = mass m z x := by unfold mass; rw [eq]
    rw [mass_succ,mass_succ z x,hv]
    have h := replace_end hk x z
    simp only [Nat.add_sub_cancel] at hx h
    simp [h,hx]

end

theorem exists_diff (hk : 0 < k) (hx : Cyclic k x) (h : x ≠ const z) :
    ∃ i, i < k ∧ x i ≠ z := by
  apply Classical.byContradiction
  intro hn
  exact h (agree hk hx (const_cyc _ _) (fun i hi =>
    Classical.byContradiction (fun e => hn ⟨i,hi,e⟩)))

theorem transition (hk : 0 < k) (hx : Cyclic k x) (h : x ≠ const z)
    (hz : ∃ i, x i = z) : ∃ j, x j ≠ z ∧ x (j+1) = z := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,hi,dif⟩ := exists_diff hk hx h
  obtain ⟨j,zero⟩ := hz
  have all : ∀ r, x (i+r) ≠ z := by
    intro r
    induction r with
    | zero => exact dif
    | succ r ih => exact fun e => bad ⟨_,ih,e⟩
  have eq : x (i+(k-i+j)) = x j := by
    rw [show i+(k-i+j) = k+j by omega]
    exact congrFun hx j
  exact all _ (eq.trans zero)

def Pure (z : α) (x : Word α) := ∀ i, x i ≠ z
def Within (f : α → Prop) (x : Word α) := ∀ i, f (x i)

theorem pool_one (z : α) (k : Nat) : Pool k [const z] :=
  ring_pool (const_cyc k z) (const_least z)

theorem path_one (z : α) (k : Nat) : Path k (const z) [const z] (const z) :=
  (const_least z).loop k

/-- An arbitrary subalphabet admits a closed rotation tour at any order.
    The inserted classes can have arbitrary least periods. -/
theorem tour_on (hk : 0 < k) (f : Fin q → Prop) (a : Fin q) (ha : f a) :
    ∃ t, Pool k t ∧ Path k (const a) t (const a) ∧
      (∀ x ∈ t, Within f x) ∧ (∀ x, Cyclic k x → Within f x → x ∈ t) := by
  let P : Walk (Fin q) → Prop := fun t =>
    Pool k t ∧ Path k (const a) t (const a) ∧ (∀ x ∈ t, Within f x) ∧ const a ∈ t
  have init : P [const a] := by
    refine ⟨pool_one _ _,path_one _ _,?_,by simp⟩
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact fun _ => ha
  obtain ⟨s,⟨pool,path,mem,base⟩,mx⟩ := maximal (P:=P) hk (fun _ h => h.1) ⟨_,init⟩
  refine ⟨s,pool,path,mem,?_⟩
  suffices aux : ∀ m, ∀ x, Cyclic k x → Within f x → mass k a x = m → x ∈ s from
    fun x hx hf => aux _ x hx hf rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro x hx hf wt
    by_cases eq : x = const a
    · rwa [eq]
    obtain ⟨i,_,hi⟩ := exists_diff hk hx eq
    let y := rot x (i+1)
    have hy := hx.rotated (i+1)
    have within : Within f (replace k y a) := by
      intro j
      simp only [replace,canon]
      split
      · exact ha
      · exact hf _
    have lighter : mass k a (replace k y a) < m := by
      have lt := replace_lighter (k:=k) (x:=y) (z:=a) hk (by unfold y; rwa [end_rot hx hk])
      rwa [show mass k a y = m from (mass_rot hx a _).trans wt] at lt
    have present := ih _ lighter _ (replace_cyc _ _ _) within rfl
    obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp present
    subst s
    by_cases used : y ∈ l ++ replace k y a :: r
    · have h := pool.turns _ used (k-(i+1)%k)
      rwa [show rot y (k-(i+1)%k) = x from hx.recover hk _] at h
    obtain ⟨d,hd⟩ := least_exists hk hy
    have bigger : P (l ++ (ring y d ++ replace k y a :: r)) := by
      refine ⟨pool.add (ring_pool hy hd) (pool.fresh hk hy used),
        path.insert (hd.loop _) (replace_vertex _ _ _),?_,?_⟩
      · intro w hw
        simp only [List.mem_append] at hw
        rcases hw with h|h|h
        · exact mem _ (List.mem_append.mpr (Or.inl h))
        · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
          exact fun _ => hf _
        · exact mem _ (List.mem_append.mpr (Or.inr h))
      · simp only [List.mem_append] at base ⊢
        exact base.imp_right Or.inr
    have le := mx _ bigger
    simp only [List.length_append,ring_len] at le
    have := hd.1
    omega
end

/-! ## Mark-preserving completion with optional reservations -/

section
variable {α : Type} {x y a b : Word α} {z : α} {i j k n p d q : Nat}
variable {t u l r s : Walk α}

/-- Keep the offset of every old occurrence, and record where every
    marked zero came from. Both conditions concern actual occurrences. -/
structure Extension (k : Nat) (z : α) (s t : Walk α) : Prop where
  keep : ∀ {i x}, At s i x → ∃ j, At t j x ∧ offset k j = offset k i
  fromOld : ∀ {j y}, At t j y → y (offset k j) = z →
    ∃ i, At s i y ∧ offset k i = offset k j

theorem Extension.id (k : Nat) (z : α) (s : Walk α) : Extension k z s s :=
  ⟨fun h => ⟨_,h,rfl⟩,fun h _ => ⟨_,h,rfl⟩⟩

theorem Extension.trans (e : Extension k z s t) (f : Extension k z t u) :
    Extension k z s u := by
  constructor
  · intro i x h
    obtain ⟨j,g,eq⟩ := e.keep h
    obtain ⟨a,b,ef⟩ := f.keep g
    exact ⟨a,b,ef.trans eq⟩
  · intro i x h hz
    obtain ⟨j,g,eq⟩ := f.fromOld h hz
    obtain ⟨a,b,ef⟩ := e.fromOld g (by rwa [eq])
    exact ⟨a,b,ef.trans eq⟩

theorem Extension.local_ok (e : Extension k z s t) (h : Local k z s) :
    Local k z t := by
  intro i x pos n hn drop zero
  obtain ⟨j,hj,eq⟩ := e.fromOld pos (zero _ drop)
  obtain ⟨p,y,b,hp,le,lo,up,he⟩ := h j x hj n hn (by rwa [eq]) zero
  obtain ⟨m,hm,ep⟩ := e.keep hp
  exact ⟨_,_,b,hm,le,by rwa [ep],by rwa [ep],he⟩

theorem offset_move (hk : 0 < k) (i j : Nat) :
    (j + offset k (i+j)) % k = offset k i := by
  have a : (i % k + j%k) % k = (i+j)%k := (Nat.add_mod _ _ _).symm
  have b := Nat.mod_lt i hk
  have c := Nat.mod_lt j hk
  have d := Nat.mod_lt (i+j) hk
  unfold offset
  rw [← Nat.mod_add_mod, ← a]
  by_cases lt : i%k+j%k < k
  · rw [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_sub_mod (by omega : k ≤ i%k+j%k),
      Nat.mod_eq_of_lt (by omega : i%k+j%k-k < k),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem fixed_mark (hk : 0 < k) (h : Cyclic k x) (i j : Nat) :
    rot x j (offset k (i+j)) = x (offset k i) := by
  unfold rot
  rw [← h.coord,offset_move hk]

theorem skip_period (i j k : Nat) : offset k (i+(k+j)) = offset k (i+j) := by
  unfold offset
  rw [show i+(k+j) = k+(i+j) by omega,Nat.add_mod_left]

theorem insert_safe (hk : 0 < k) (hx : Cyclic k x) (safe : x (offset k l.length) ≠ z) :
    Extension k z (l++t) (l++(ring x k++t)) := by
  constructor
  · intro i y h
    rcases h.append with h1|⟨j,rfl,h2⟩
    · exact ⟨_,h1.front _,rfl⟩
    · exact ⟨_,(h2.back (ring x k)).back l,by rw [ring_len,skip_period]⟩
  · intro i y h hz
    rcases h.append with h1|⟨j,rfl,h2⟩
    · exact ⟨_,h1.front _,rfl⟩
    rcases h2.append with h3|⟨m,rfl,h4⟩
    · rw [h3.ring_value,fixed_mark hk hx] at hz
      exact False.elim (safe hz)
    · exact ⟨_,h4.back l,by rw [ring_len,skip_period]⟩

/-- One incoming link for a missing class. Its parent must already occur
    or have strictly fewer nonzero symbols. Only positions in the original
    walk have to be inspected. -/
def Incoming [DecidableEq α] (k : Nat) (z : α) (s : Walk α) (x : Word α) :=
  ∃ i y, Cyclic k y ∧ vertex k y (rot x i) ∧ rot x i (k-1) ≠ z ∧
    (y ∈ s ∨ mass k z y < mass k z x) ∧
    ∀ p, At s p y → rot x i (offset k p) ≠ z

/-- F names forbidden rotations with the proposed mark at coordinate zero.
    For each affected class we prescribe a deletion. The parent must be
    new, and every prohibited position on the child is either zero on
    its parent or already prohibited there. This handles arbitrary
    chains of protections, including D to B to R. -/
def Reservations (k : Nat) (z : α) (s : Walk α) (F : Word α → Prop) :=
  (∀ x ∈ s, ∀ i, ¬ F (rot x i)) ∧
  ∀ x, Cyclic k x → (∃ r, F (rot x r)) →
    ∃ i, let v := rot x i
         let y := replace k v z
         v (k-1) ≠ z ∧ y ∉ s ∧
          ∀ r, r < k → F (rot v r) → y r = z ∨ F (rot y r)

def Guard (k : Nat) (F : Word α → Prop) (s : Walk α) :=
  ∀ i x, At s i x → ¬F (rot x (offset k i))

theorem choose_link [DecidableEq α] {F : Word α → Prop}
    (hk : 0 < k) (res : Reservations k z s F) (hx : Cyclic k x)
    (inc : Incoming k z s x) :
    ∃ i y, Cyclic k y ∧ vertex k y (rot x i) ∧ rot x i (k-1) ≠ z ∧
      (y ∈ s ∨ mass k z y < mass k z x) ∧
      (∀ p, At s p y → rot x i (offset k p) ≠ z) ∧
      ∀ r, r < k → F (rot (rot x i) r) → (y r = z ∧ y ∉ s) ∨ F (rot y r) := by
  by_cases active : ∃ r, F (rot x r)
  · obtain ⟨i,non,miss,pass⟩ := res.2 x hx active
    have light := replace_lighter hk non
    rw [mass_rot hx] at light
    refine ⟨i,_,replace_cyc _ _ _,replace_vertex _ _ _,non,Or.inr light,
      fun _ a => False.elim (miss a.mem),?_⟩
    intro r hr bad
    rcases pass r hr bad with e|e
    · exact Or.inl ⟨e,miss⟩
    · exact Or.inr e
  obtain ⟨i,y,h,v,n,p,e⟩ := inc
  exact ⟨i,y,h,v,n,p,e,fun r _ bad =>
    False.elim (active ⟨i+r,by rwa [← rot_add]⟩)⟩

theorem Guard.insert {F : Word α → Prop} (hk : 0 < k) (h : Guard k F (l++t))
    (hx : Cyclic k x) (ok : ¬F (rot x (offset k l.length))) :
    Guard k F (l++(ring x k++t)) := by
  intro j y pos bad
  rcases pos.append with h1|⟨i,rfl,h2⟩
  · exact h _ _ (h1.front t) bad
  rcases h2.append with h3|⟨j,rfl,h4⟩
  · rw [h3.ring_value,rot_add,← hx.reduce,offset_move hk] at bad
    exact ok bad
  rw [ring_len,skip_period] at bad
  exact h _ _ (h4.back l) bad

theorem guarded_completion {F : Word (Fin q) → Prop} {v : Word (Fin q)} {s : Walk (Fin q)} {z : Fin q}
    (hk : 0 < k) (res : Reservations k z s F) (pool : Pool k s) (path : Path k v s v)
    (missing : ∀ x, Cyclic k x → x ∉ s → Least x k ∧ Incoming k z s x) :
    ∃ t, Pool k t ∧ Path k v t v ∧ Extension k z s t ∧ Guard k F t ∧ AllWords k t := by
  let P : Walk (Fin q) → Prop := fun t => Pool k t ∧ Path k v t v ∧ Extension k z s t ∧ Guard k F t
  obtain ⟨t,⟨pt,ct,ext,guard⟩,mx⟩ := maximal (P:=P) hk (fun _ h => h.1)
    ⟨s,pool,path,Extension.id _ _ _,fun _ _ pos => res.1 _ pos.mem _⟩
  have old : s ⊆ t := by
    intro x hx
    obtain ⟨l,r,e⟩ := List.mem_iff_append.mp hx
    obtain ⟨_,a,_⟩ := ext.keep (show At s l.length x from ⟨l,r,e,rfl⟩)
    exact a.mem
  refine ⟨t,pt,ct,ext,guard,?_⟩
  suffices aux : ∀ m x, Cyclic k x → mass k z x = m → x ∈ t from
    fun x h => aux _ _ h rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro x hx w
    apply Classical.byContradiction
    intro absent
    obtain ⟨least,inc⟩ := missing x hx (fun r => absent (old r))
    obtain ⟨i,y,hy,vtx,nz,parent,watch,propagate⟩ := choose_link hk res hx inc
    have present : y ∈ t := by
      rcases parent with h|h
      · exact old h
      · exact ih _ (by rw [w] at h; exact h) y hy rfl
    obtain ⟨l,r,e⟩ := List.mem_iff_append.mp present
    subst t
    have safe : rot x i (offset k l.length) ≠ z := by
      intro bad
      have ol := (offset_spec hk l.length).1
      have lt : offset k l.length+1 < k := by
        by_cases e : offset k l.length = k-1
        · rw [e] at bad; contradiction
        omega
      obtain ⟨j,a,eq⟩ := ext.fromOld (show At (l++y::r) l.length y from ⟨_,_,rfl,rfl⟩)
        ((vtx _ lt).trans bad)
      exact watch j a (by rwa [eq])
    have ok : ¬ F (rot (rot x i) (offset k l.length)) := by
      intro bad
      have spot : At (l++y::r) l.length y := ⟨_,_,rfl,rfl⟩
      rcases propagate _ (offset_spec hk _).1 bad with ⟨hz,miss⟩|inherited
      · obtain ⟨_,h,_⟩ := ext.fromOld spot hz
        exact miss h.mem
      · exact guard _ _ spot inherited
    have fresh : rot x i ∉ l++y::r := by
      intro mem
      have h := pt.turns _ mem (k-i%k)
      rw [hx.recover hk i] at h
      contradiction
    have h := hx.rotated i
    have d := least.rotated i
    have larger : P (l ++ (ring (rot x i) k ++ y::r)) :=
      ⟨pt.add (ring_pool h d) (pt.fresh hk h fresh),ct.insert (d.loop _) vtx,
        ext.trans (insert_safe hk h safe),guard.insert hk h ok⟩
    have le := mx _ larger
    rw [List.length_append,List.length_append,ring_len,List.length_append] at le
    omega

theorem extension_complete {v : Word (Fin q)} {s : Walk (Fin q)} {z : Fin q}
    (hk : 0 < k) (pool : Pool k s) (path : Path k v s v)
    (missing : ∀ x, Cyclic k x → x ∉ s → Least x k ∧ Incoming k z s x) :
    ∃ t, Pool k t ∧ Path k v t v ∧ Extension k z s t ∧ AllWords k t := by
  have empty : Reservations k z s (fun _ => False) := by
    exact ⟨fun _ _ _ e => e, fun _ _ h => False.elim h.choose_spec⟩
  obtain ⟨t,p,c,e,_,all⟩ := guarded_completion hk empty pool path missing
  exact ⟨t,p,c,e,all⟩

/-- This discharges the entire post-core insertion stage and obtains
    exact enumeration, overlap, rescue, and all three optima. -/
theorem complete {v : Word (Fin q)} {s : Walk (Fin q)} {z : Fin q}
    (hk : 0 < k) (pool : Pool k s) (path : Path k v s v) (good : Local k z s)
    (missing : ∀ x, Cyclic k x → x ∉ s → Least x k ∧ Incoming k z s x) :
    Solved q k := by
  obtain ⟨t,pt,ct,ext,all⟩ := extension_complete hk pool path missing
  exact solve hk pt ct all (ext.local_ok good)

/-- A convenient stronger condition on a core. Every edge starts with a
    nonzero letter, is marked on one, or is the all-zero loop. -/
def Armed (k : Nat) (z : α) (p : Nat) (s : Walk α) :=
  ∀ i x, At s i x → x 0 ≠ z ∨ x (offset k (p+i)) ≠ z ∨ x = const z

theorem const_backup (hk : 0 < k) (hi : At t i (const z)) (hn : n < k) :
    ∃ j y b, At t j y ∧ b+(k-n) ≤ k ∧ b ≤ offset k j ∧ offset k j < b+(k-n) ∧
      ∀ r, r < k-n → y (b+r) = const z (n+r) := by
  have := (offset_spec hk i).1
  exact ⟨_,_,min n (offset k i),hi,by omega,by omega,by omega,fun _ _ => rfl⟩

theorem Armed.local_ok (hk : 0 < k) (h : Armed k z 0 s) : Local k z s := by
  intro i x a n hn drop zero
  rcases h i x a with nz|nz|eq
  · exact False.elim (nz (zero 0 (by omega)))
  · rw [Nat.zero_add] at nz
    exact False.elim (nz (zero _ drop))
  · subst x
    exact const_backup hk a hn

/-- Every mixed missing word has an incoming link when the core is
    armed and contains one edge z^(k-1) a with a nonzero last letter. -/
theorem armed_incoming [DecidableEq α] (hk : 1 < k) (h : Armed k z 0 s)
    (seed : a ∈ s) (ca : Cyclic k a) (ne : a ≠ const z) (prefixZ : vertex k a (const z))
    (hx : Cyclic k x) (mixed : x ≠ const z) (has : ∃ i, x i = z) :
    Incoming k z s x := by
  have p : 0 < k := by omega
  obtain ⟨i,hi,eq⟩ := transition p hx mixed has
  let y := rot x (i+1)
  have nz : y (k-1) ≠ z := by unfold y; rwa [end_rot hx p]
  have first : y 0 = z := eq
  suffices step : ∀ b, Cyclic k b → b ≠ const z → vertex k b y →
      (b ∈ s ∨ mass k z b < mass k z x) → Incoming k z s x by
    by_cases e : replace k y z = const z
    · have v := replace_vertex k y z
      rw [e] at v
      exact step a ca ne (prefixZ.trans v) (Or.inl seed)
    · have le := replace_lighter p nz
      rw [show mass k z y = mass k z x from mass_rot hx _ _] at le
      exact step _ (replace_cyc _ _ _) e (replace_vertex _ _ _) (Or.inr le)
  intro b cb nb vb ready
  refine ⟨i+1,b,cb,vb,nz,ready,?_⟩
  intro j atB
  have off := (offset_spec p j).1
  by_cases last : offset k j = k-1
  · rw [last]; exact nz
  change y (offset k j) ≠ z
  rw [← vb _ (by omega : offset k j + 1 < k)]
  rcases h _ _ atB with bad|good|bad
  · exact False.elim (bad ((vb 0 hk).trans first))
  · rwa [Nat.zero_add] at good
  · contradiction
end

/-! ## The main path and its zero-free terminal tour -/

section
variable {α : Type} {a z : α} {i j k n p q : Nat} {s t : Walk α}

/-- A rotation of the main-path array A_i, starting at its first one. -/
def run (k : Nat) (z a : α) (i : Nat) : Word α :=
  canon k (fun j => if j < i then a else z)

theorem run_cyc (k : Nat) (z a : α) (i : Nat) : Cyclic k (run k z a i) := normalized _ _

theorem run_at (hj : j < k) (z a : α) (i : Nat) :
    run k z a i j = if j < i then a else z := by
  simp [run,canon,Nat.mod_eq_of_lt hj]

theorem run_least (ne : a ≠ z) (lo : 0 < i) (hi : i < k) :
    Least (run k z a i) k := by
  have fi : run k z a i (i-1) = a := by
    rw [run_at (by omega : i-1 < k),if_pos (by omega : i-1 < i)]
  have se : run k z a i ((i-1+1)%k) = z := by
    rw [Nat.sub_add_cancel lo,Nat.mod_eq_of_lt hi,run_at hi,if_neg (Nat.lt_irrefl i)]
  have uniq : ∀ j, j < k → run k z a i j = a → run k z a i ((j+1)%k) = z → j=i-1 := by
    intro j hj ha hz
    rw [run_at hj] at ha
    have lt : j < i := by split at ha <;> first | assumption | exact False.elim (ne ha.symm)
    rw [Nat.mod_eq_of_lt (by omega : j+1 < k),run_at (by omega : j+1 < k)] at hz
    split at hz <;> first | omega | contradiction
  refine ⟨by omega,run_cyc _ _ _ _,?_⟩
  intro t pos lt fix
  have eq := distinguished_pair (k:=k) (d:=1) (by omega : i-1 < k) fi se uniq lt
    (fun j _ => by rw [(run_cyc _ _ _ _).coord, Nat.add_comm]; exact congrFun fix j)
  omega

theorem mass_run [DecidableEq α] (ne : a ≠ z) (hi : i ≤ k) :
    mass k z (run k z a i) = i := by
  suffices h : ∀ m, m ≤ k → mass m z (run k z a i) = min m i from
    (h k (Nat.le_refl k)).trans (Nat.min_eq_right hi)
  intro m
  induction m with
  | zero => intro; simp [mass,letters]
  | succ m ih =>
    intro hm
    rw [mass_succ,ih (by omega),run_at hm]
    by_cases e : m < i
    · rw [if_pos e,if_neg ne]; omega
    · rw [if_neg e,if_pos rfl]; omega

theorem run_vertex (i k : Nat) (z a : α) :
    vertex k (run k z a i) (rot (run k z a (i+1)) 1) := by
  intro j hj
  rw [run_at (by omega : j < k),rot,Nat.add_comm 1,run_at hj]
  simp

theorem ring_tail (hk : 0 < k) (x : Word α) (hx : Cyclic k x) :
    ring (rot x 1) k = ring (rot x 1) (k-1) ++ [x] := by
  have e := List.range_succ (n:=k-1)
  rw [show (k-1).succ=k by omega] at e
  rw [ring,e,List.map_append,List.map_singleton,rot_add,show 1+(k-1)=k by omega,hx]
  rfl

/-- An offset calculation for the first k-1 steps of A_i. -/
theorem entry_letter (lo : 0 < i) (hi : i < k) (phase : (p+i)%k = 1%k) (z a : α) :
    rot (run k z a i) 1 (offset k p) = a := by
  have hk : 1 < k := by omega
  have mp := Nat.mod_lt p (by omega : 0 < k)
  rw [Nat.add_mod p i,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hk] at phase
  have h : (1+offset k p)%k = i-1 := by
    unfold offset
    by_cases lt : p%k+i < k
    · rw [Nat.mod_eq_of_lt lt] at phase
      rw [show 1+(k-1-p%k) = k by omega,Nat.mod_self];omega
    rw [Nat.mod_eq_sub_mod (by omega : k ≤ p%k+i),
      Nat.mod_eq_of_lt (by omega : p%k+i-k < k)] at phase
    rw [Nat.mod_eq_of_lt (by omega : 1+(k-1-p%k)<k)]
    omega
  unfold rot
  rw [← (run_cyc k z a i).coord,h,run_at (by omega : i-1 < k),if_pos (by omega : i-1 < i)]

theorem next_phase (hk : 0 < k) (phase : (p+i)%k = 1%k) :
    (p+(k-1)+(i+1))%k = 1%k := by
  rw [show p+(k-1)+(i+1)=k+(p+i) by omega,Nat.add_mod_left,phase]

theorem singleton_at {x y : Word α} (h : At [x] i y) : x = y := by
  have := h.mem
  exact (List.mem_singleton.mp this).symm

section
variable [DecidableEq α]
structure Stage (k : Nat) (z a : α) (i : Nat) (t : Walk α) : Prop where
  pool : Pool k t
  path : Path k (rot (run k z a i) 1) t (rot (run k z a i) 1)
  lower : ∀ x ∈ t, i ≤ mass k z x
  pure : ∀ x, Cyclic k x → Pure z x → x ∈ t
  arm : ∀ p, (p+i)%k = 1%k → Armed k z p t
  entry : rot (run k z a i) 1 ∈ t

theorem peel (ne : a ≠ z) (lo : 0 < i) (hi : i < k)
    (stage : Stage k z a (i+1) t) : ∃ s, Stage k z a i s := by
  let x := run k z a i
  let l := ring (rot x 1) (k-1)
  have hk : 0 < k := by omega
  have dx : Least x k := run_least ne lo hi
  have hx := dx.2.1
  have pool : Pool k (l++[x]) := by
    rw [show l++[x] = ring (rot x 1) k from (ring_tail hk x hx).symm]
    exact ring_pool (hx.rotated 1) (dx.rotated 1)
  have path : Path k (rot x 1) (l++[x]) (rot x 1) := by
    rw [show l++[x] = ring (rot x 1) k from (ring_tail hk x hx).symm]
    exact (dx.rotated 1).loop k
  have weight : ∀ y ∈ l++[x], mass k z y = i := by
    intro y mem
    rw [show l++[x] = ring (rot x 1) k from (ring_tail hk x hx).symm] at mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    rw [rot_add,mass_rot hx]
    exact mass_run ne (Nat.le_of_lt hi)
  have sep : ∀ y ∈ t, y ∉ l++[x] := by
    intro y mem h
    have := stage.lower _ mem
    have := weight _ h
    omega
  refine ⟨l ++ (t ++ [x]),pool.add stage.pool sep,
    path.insert stage.path (run_vertex _ _ _ _),?_,?_,?_,?_⟩
  · intro y h
    rcases List.mem_append.mp h with h|h
    · exact Nat.le_of_eq (weight _ (List.mem_append.mpr (Or.inl h))).symm
    rcases List.mem_append.mp h with h|h
    · exact Nat.le_of_succ_le (stage.lower _ h)
    exact Nat.le_of_eq (weight _ (List.mem_append.mpr (Or.inr h))).symm
  · intro y h pure
    exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (stage.pure _ h pure))))
  · intro p phase j y pos
    rcases pos.append with h1|⟨b,rfl,h2⟩
    · have he := At.ring_value (x:=rot x 1) (d:=k-1) h1
      refine Or.inr (Or.inl ?_)
      rw [he,fixed_mark hk (hx.rotated 1),show rot x 1 (offset k p)=a from entry_letter lo hi phase z a]
      exact ne
    rcases h2.append with h3|⟨c,_,h4⟩
    · have h := stage.arm (p+(k-1)) (next_phase hk phase) b y h3
      rw [Nat.add_assoc] at h
      rw [show l.length = k-1 from ring_len _ _]
      exact h
    · have e := singleton_at h4
      subst y
      exact Or.inl (by rw [show x 0 = a from (run_at hk z a i).trans (if_pos lo)];exact ne)
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr
      ⟨0,List.mem_range.mpr (by omega),rot_zero _⟩))

theorem mass_pure {x : Word α} (h : Pure z x) (k : Nat) : mass k z x = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mass_succ,if_neg (h k),ih]

end

theorem spine {a z : Fin q} (hk : 0 < k) (ne : a ≠ z) :
    ∀ i, 0 < i → i ≤ k → ∃ t, Stage k z a i t := by
  have base : ∃ t, Stage k z a k t := by
    obtain ⟨s,p,c,mem,all⟩ := tour_on hk (fun x => x ≠ z) a ne
    have e : rot (run k z a k) 1 = const a := by
      funext i
      simp [rot,run,canon,const,Nat.mod_lt _ hk]
    refine ⟨s,p,by rwa [e],fun x hx => Nat.le_of_eq (mass_pure (mem x hx) _).symm,
      all,fun _ _ _ x pos => Or.inl (mem x pos.mem 0),?_⟩
    rw [e]
    exact all _ (const_cyc _ _) (fun _ => ne)
  suffices h : ∀ m i, 0 < i → i+m=k → ∃ t, Stage k z a i t from
    fun i lo hi => h (k-i) i lo (by omega)
  intro m
  induction m with
  | zero => intro i _ e; rw [show i=k by omega]; exact base
  | succ m ih =>
    intro i lo e
    obtain ⟨s,h⟩ := ih (i+1) (by omega) (by omega)
    exact peel ne lo (by omega) h
end

/-! ## Unconditional results for one symbol, order one, and prime order -/

section
variable {k q i : Nat} {z a : Fin q} {x y : Word (Fin q)} {t s : Walk (Fin q)}

theorem armed_core (hk : 1 < k) (ne : a ≠ z) :
    ∃ t v, Pool k t ∧ Path k v t v ∧ Armed k z 0 t ∧ const z ∈ t ∧
      v ∈ t ∧ v ≠ const z ∧ vertex k v (const z) ∧
      ∀ x, Cyclic k x → Pure z x → x ∈ t := by
  have hp : 0 < k := by omega
  obtain ⟨s,h⟩ := spine hp ne 1 (by decide) (by omega)
  let v := rot (run k z a 1) 1
  have slot : vertex k v (const z) := by
    intro j hj
    unfold v rot
    rw [Nat.add_comm,run_at hj,if_neg (by omega : ¬j+1 < 1)]
    rfl
  have nz : v ≠ const z := by
    intro eq
    have hh := congrFun eq (k-1)
    unfold v at hh
    rw [end_rot (run_cyc _ _ _ _) hp,run_at hp,if_pos (by decide : 0 < 1)] at hh
    exact ne hh
  have absent : const z ∉ s := by
    intro hmem
    have le := h.lower _ hmem
    have zero : mass k z (const z) = 0 := by
      apply List.countP_eq_zero.mpr
      intro b hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      simp [const]
    omega
  have pool : Pool k (s ++ [const z]) := by
    have h0 : Pool k (s ++ []) := by simpa using h.pool
    have sep : ∀ x ∈ [const z], x ∉ s ++ [] := by simpa
    simpa using h0.add (pool_one _ _) sep
  have path : Path k v (s ++ [const z]) v :=
    h.path.append (show Path k v [const z] v from ⟨slot,slot.symm⟩)
  refine ⟨_,v,pool,path,?_,by simp,List.mem_append.mpr (Or.inl h.entry),nz,slot,
    fun x cx pure => List.mem_append.mpr (Or.inl (h.pure x cx pure))⟩
  intro j y pos
  rcases pos.append with h1|⟨_,_,h2⟩
  · exact h.arm 0 rfl _ _ h1
  · exact Or.inr (Or.inr (singleton_at h2).symm)

/-- A direct consequence for every order. It suffices to construct an
    armed core containing the shorter periods, all zero-free words,
    and one nonzero exit from the all-zero vertex. -/
theorem from_armed {v : Word (Fin q)} (hk : 1 < k) (pool : Pool k t)
    (path : Path k v t v) (arm : Armed k z 0 t)
    (seed : v ∈ t) (ne : v ≠ const z) (slot : vertex k v (const z))
    (pure : ∀ x, Cyclic k x → Pure z x → x ∈ t)
    (short : ∀ x, Cyclic k x → ∀ d, Least x d → d < k → x ∈ t) :
    Solved q k := by
  have hp : 0 < k := by omega
  apply complete hp pool path (arm.local_ok hp)
  intro x hx miss
  obtain ⟨d,hd⟩ := least_exists hp hx
  have eq : d=k := by
    have le := Nat.le_of_dvd hp (hd.divides hx)
    exact Nat.le_antisymm le (Nat.le_of_not_lt (fun lt => miss (short _ hx d hd lt)))
  subst d
  have mix : x ≠ const z := by
    intro e
    subst x
    exact hd.2.2 1 (by decide) hk rfl
  have has : ∃ i, x i = z := Classical.byContradiction
    (fun no => miss (pure x hx (fun i e => no ⟨i,e⟩)))
  exact ⟨hd,armed_incoming hk arm seed (pool.cyclic _ seed) ne slot hx mix has⟩

theorem one_period (h : Cyclic 1 x) (i : Nat) : x i = x 0 := by
  simpa [Nat.mod_one] using (h.coord i).symm

theorem unary (hk : 0 < k) : Solved 1 k := by
  have all : AllWords k [const (0 : Fin 1)] := by
    intro x _
    have eq : x = const 0 := by
      funext i
      apply Fin.ext
      have := (x i).isLt
      change (x i).val = 0
      omega
    simp [eq]
  exact solve hk (pool_one _ _) (path_one _ _) all
    (Armed.local_ok (z:=0) hk (fun _ _ h => Or.inr (Or.inr (singleton_at h).symm)))

theorem prime_order (hq : 0 < q) (hk : 1 < k)
    (prime : ∀ d, d ∣ k → d = 1 ∨ d = k) : Solved q k := by
  let z : Fin q := ⟨0,hq⟩
  by_cases big : 1 < q
  · let a : Fin q := ⟨1,big⟩
    have ne : a ≠ z := by intro e; have := congrArg Fin.val e; simp [a,z] at this
    obtain ⟨t,v,p,c,arm,zero,seed,nz,slot,pure⟩ := armed_core hk ne
    apply from_armed hk p c arm seed nz slot pure
    intro x hx d hd lt
    rcases prime d (hd.divides hx) with e|e
    · subst d
      by_cases h : x 0 = z
      · have same : x = const z := funext fun i => (one_period hd.2.1 i).trans h
        rwa [same]
      · exact pure _ hx (fun i => by rwa [one_period hd.2.1 i])
    · omega
  have eq : q = 1 := by omega
  subst q
  exact unary (by omega)

theorem order_one (hq : 0 < q) : Solved q 1 := by
  let z : Fin q := ⟨0,hq⟩
  obtain ⟨s,p,c,_,all⟩ := tour_on (by decide : 0 < 1) (fun _ => True) z trivial
  apply solve (z:=z) (by decide) p c (fun x h => all _ h (fun _ => trivial))
  intro i x h n hn drop _
  omega
end

/-! ## Incoming links in the presence of binary obstructions -/

section
variable {α : Type} {a z : α} {x y : Word α} {s : Walk α} {k d e j l i q : Nat}

/- Only a local description of the obstruction is needed. In the Z case,
   after the final zero is restored, the last zero in the prefix is d+1
   positions behind the initial one. Its predecessor is either d positions
   earlier, or is the initial zero itself. -/
def LastGap (k : Nat) (z : α) (x : Word α) (d : Nat) :=
  1 < d ∧ d < k ∧ x (k-d) = z ∧ ∀ r, k-d < r → r < k → x r ≠ z

theorem LastGap.unique (h : LastGap k z x d) (g : LastGap k z x e) : d = e := by
  obtain ⟨_,hd,hz,hn⟩ := h
  obtain ⟨_,he,gz,gn⟩ := g
  rcases Nat.lt_trichotomy d e with lt|eq|gt
  · exact False.elim (gn (k-d) (by omega) (by omega) hz)
  · exact eq
  · exact False.elim (hn (k-e) (by omega) (by omega) gz)

def Extra (k : Nat) (z : α) (x : Word α) :=
  ∃ d, 5 ≤ d ∧ d ∣ k ∧ d%2 = 1 ∧
    let j := k-(d+1)
    1 < j ∧ x j = z ∧ (∀ r, j < r → r+1 < k → x r ≠ z) ∧
    ((x 0 = z ∧ ∀ r, 0 < r → r < j → x r ≠ z) ∨
      (d < j ∧ x (j-d) = z ∧ ∀ r, j-d < r → r < j → x r ≠ z))

/-- Necessary shape of an original edge ending in zero, itself marked
    on a zero strictly before its end. A nonzero initial letter only
    needs the binary condition. -/
def Barriers (k : Nat) (z a : α) (s : Walk α) :=
  ∀ i y, At s i y → y (k-1) = z → offset k i + 1 < k → y (offset k i) = z →
    y ≠ const z →
    (∀ r, r < k → y r = z ∨ y r = a) ∧
    (y 0 = z → (∀ r, 0 < r → r+1 < k → y r = a) ∨ Extra k z y)

theorem prev_rot (h : Cyclic k x) (hj : j < k) (lo : 1 < d) (le : d ≤ j)
    (hz : x (j-d) = z) (hn : ∀ r, j-d < r → r < j → x r ≠ z) :
    LastGap k z (rot x j) d := by
  refine ⟨lo,by omega,?_,?_⟩
  · unfold rot
    rw [show j+(k-d) = k+(j-d) by omega]
    exact (congrFun h _).trans hz
  · intro r lr ur
    unfold rot
    rw [show j+r = k+(j+r-k) by omega]
    exact fun e => hn (j+r-k) (by omega) (by omega) ((congrFun h _).symm.trans e)

theorem two_failures
    (first : LastGap k z x (d+1)) (dd : d ∣ k) (hd : 5 ≤ d) (odd : d%2=1)
    (next : LastGap k z (rot x (k-(d+1))) (k-(d+1)) ∨ LastGap k z (rot x (k-(d+1))) d)
    (second : LastGap k z (rot x (k-(d+1))) (e+1))
    (de : e ∣ k) (he : 5 ≤ e) (odd' : e%2=1) : False := by
  have := first.2.1
  rcases next with g|g
  · have eq := g.unique second
    exact two_gaps hd he dd de (by omega)
  · have eq := g.unique second
    omega

/-- Recover the two gaps from the coordinates of a marked connector. -/
theorem inspect_extra (cx : Cyclic k x) (endNZ : x (k-1) ≠ z)
    (ex : Extra k z (replace k x z)) :
    ∃ d, 5 ≤ d ∧ d ∣ k ∧ d%2 = 1 ∧ LastGap k z x (d+1) ∧
      (LastGap k z (rot x (k-(d+1))) (k-(d+1)) ∨
       LastGap k z (rot x (k-(d+1))) d) := by
  obtain ⟨d,hd,dv,odd,h⟩ := ex
  let j := k-(d+1)
  change 1 < j ∧ _ at h
  obtain ⟨pos,hz,no,old⟩ := h
  have lt : j+1 < k := by unfold j at *; omega
  have eq := replace_vertex k x z
  refine ⟨d,hd,dv,odd,⟨by omega,by unfold j at pos; omega, (eq _ lt).symm.trans hz,?_⟩,?_⟩
  · intro r lr ur
    by_cases last : r = k-1
    · rwa [last]
    exact fun e => no _ lr (by omega) ((eq r (by omega)).trans e)
  rcases old with ⟨a,b⟩|⟨l,a,b⟩
  · apply Or.inl
    apply prev_rot (j:=j) cx (by omega) pos (Nat.le_refl _)
    · rw [Nat.sub_self]
      exact (eq _ (by omega : 0+1<k)).symm.trans a
    · intro r lo hi
      exact fun e => b r (by omega) hi ((eq r (by omega)).trans e)
  · apply Or.inr
    apply prev_rot (j:=j) cx (by omega) (by omega) (by unfold j; omega)
    · exact (eq _ (by omega : j-d+1 < k)).symm.trans a
    · intro r lo hi
      exact fun e => b r lo hi ((eq r (by omega)).trans e)

section
variable [DecidableEq α]

/-- If a rotation with a nonzero last letter cannot be linked, the old
    edge at that vertex must have a zero strictly before its last letter. -/
theorem blocked (hk : 0 < k) (cx : Cyclic k x) (bar : Barriers k z a s)
    (fail : ¬Incoming k z s x) (i : Nat) (endNZ : rot x i (k-1) ≠ z)
    (notLoop : replace k (rot x i) z ≠ const z) :
    let y := replace k (rot x i) z
    (∀ r, r < k → y r = z ∨ y r = a) ∧
    (y 0 = z → (∀ r, 0 < r → r+1 < k → y r = a) ∨ Extra k z y) := by
  have light := replace_lighter hk endNZ
  rw [mass_rot cx] at light
  have h : ∃ p, At s p (replace k (rot x i) z) ∧ rot x i (offset k p) = z := by
    apply Classical.byContradiction
    intro none
    exact fail ⟨i,_,replace_cyc _ _ _,replace_vertex _ _ _,endNZ,Or.inr light,
      fun p hp hz => none ⟨p,hp,hz⟩⟩
  obtain ⟨p,hp,hz⟩ := h
  have lt : offset k p + 1 < k := by
    have := (offset_spec hk p).1
    by_cases eq : offset k p = k-1
    · rw [eq] at hz; contradiction
    omega
  exact bar p _ hp (replace_end hk _ _) lt ((replace_vertex _ _ _ _ lt).trans hz) notLoop

theorem Incoming.unrotate (cx : Cyclic k x) (h : Incoming k z s (rot x i)) :
    Incoming k z s x := by
  obtain ⟨j,y,hy,slot,nz,lt,good⟩ := h
  rw [rot_add] at slot nz good
  rw [mass_rot cx] at lt
  exact ⟨i+j,y,hy,slot,nz,lt,good⟩

def Hub (k : Nat) (z a : α) (s : Walk α) :=
  ∀ x, Cyclic k x → x 0 = z → (∀ r, 0 < r → r < k → x r = a) → x ∈ s

theorem blocked_extra (hk : 2 < k) (ne : a ≠ z) (bar : Barriers k z a s)
    (hub : Hub k z a s) (cx : Cyclic k x) (miss : x ∉ s) (fail : ¬Incoming k z s x)
    (first : x 0 = z) (last : x (k-1) ≠ z)
    (notLoop : replace k x z ≠ const z) :
    Extra k z (replace k x z) := by
  have hp : 0 < k := by omega
  have h0 := blocked hp cx bar fail 0 (by rwa [rot_zero]) (by rwa [rot_zero])
  rw [rot_zero] at h0
  rcases h0.2 ((replace_vertex k x z 0 (by omega)).trans first) with middle|extra
  · have mid : ∀ r, 0 < r → r+1 < k → x r = a := fun r lo hi =>
      (replace_vertex k x z r hi).symm.trans (middle r lo hi)
    have diff : x (k-1) ≠ a := by
      intro e
      refine miss (hub x cx first ?_)
      intro r lo hi
      by_cases endp : r = k-1
      · rwa [endp]
      exact mid _ lo (by omega)
    have nz : rot x 2 (k-1) ≠ z := by
      rw [end_rot cx hp 1,mid 1 (by decide) hk]
      exact ne
    have key : replace k (rot x 2) z (k-3) = x (k-1) := by
      rw [replace_vertex k (rot x 2) z _ (by omega : k-3+1 < k),rot,
        show 2+(k-3)=k-1 by omega]
    have non : replace k (rot x 2) z ≠ const z :=
      fun eq => last (key.symm.trans (congrFun eq _))
    have bad := (blocked hp cx bar fail 2 nz non).1 (k-3) (by omega)
    rw [key] at bad
    exact False.elim (bad.elim last diff)
  · exact extra

theorem barriers_incoming (hk : 2 < k) (ne : a ≠ z) (pool : Pool k s)
    (bar : Barriers k z a s) (hub : Hub k z a s)
    (seed : ∀ y, Cyclic k y → replace k y z = const z → y ∈ s)
    (cx : Cyclic k x) (miss : x ∉ s) (mixed : x ≠ const z) (zero : ∃ i, x i = z) :
    Incoming k z s x := by
  have hp : 0 < k := by omega
  apply Classical.byContradiction
  intro fail
  have aux : ∀ i, rot x i 0 = z → rot x i (k-1) ≠ z → Extra k z (replace k (rot x i) z) := by
    intro i h0 h1
    have mi : rot x i ∉ s := by
      intro h
      have e := pool.turns _ h (k-i%k)
      rw [cx.recover hp] at e
      contradiction
    exact blocked_extra hk ne bar hub (cx.rotated i) mi
      (fun h => fail (h.unrotate cx)) h0 h1 (fun e => mi (seed _ (cx.rotated i) e))
  obtain ⟨i,non,h0⟩ := transition hp cx mixed zero
  have h1 : rot x (i+1) (k-1) ≠ z := by rwa [end_rot cx hp]
  have cy := cx.rotated (i+1)
  obtain ⟨d,hd,dv,odd,g,old⟩ := inspect_extra cy h1 (aux (i+1) h0 h1)
  let j := k-(d+1)
  have hj : rot (rot x (i+1)) j 0 = z := g.2.2.1
  have next : rot (rot x (i+1)) j (k-1) ≠ z := by
    rcases old with f|f
    · have := f.1
      exact f.2.2.2 _ (by omega) (by omega)
    · exact f.2.2.2 _ (by omega) (by omega)
  have ex := aux (i+1+j) (by rwa [← rot_add]) (by rwa [← rot_add])
  rw [← rot_add] at ex
  obtain ⟨e,he,ev,od,g2,_⟩ := inspect_extra (cy.rotated j) next ex
  exact two_failures g dv hd odd old g2 ev he od
end
end

/-! ## Recovering suffixes and the structural criterion for general orders -/

section
variable {α : Type} {a z : α} {x y : Word α} {s t : Walk α} {k d i j n r q : Nat}
variable {F : Word α → Prop}

def Recovered (k : Nat) (t : Walk α) (x : Word α) (n : Nat) :=
  ∃ j y b, At t j y ∧ b+(k-n) ≤ k ∧ b ≤ offset k j ∧ offset k j < b+(k-n) ∧
    ∀ r, r < k-n → y (b+r) = x (n+r)

theorem constant_tail (hk : 0 < k) (all : AllWords k t) (hn : n < k)
    (h : ∀ r, n ≤ r → r < k → x r = a) : Recovered k t x n := by
  obtain ⟨l,u,e⟩ := List.mem_iff_append.mp (all _ (const_cyc k a))
  have atA : At t l.length (const a) := ⟨l,u,e,rfl⟩
  obtain ⟨j,y,b,pos,le,lo,up,eq⟩ := const_backup hk atA hn
  exact ⟨j,y,b,pos,le,lo,up,fun r hr => (eq r hr).trans (h _ (by omega) (by omega)).symm⟩

/-- The two H backups in §7.2 both preserve the entire proper suffix. -/
def HeadBackup (k : Nat) (s : Walk α) (x : Word α) :=
  ∃ j y, At s j y ∧ 0 < offset k j ∧ ∀ r, 0 < r → r < k → y r = x r

theorem HeadBackup.use (hk : 0 < k) (e : Extension k z s t)
    (h : HeadBackup k s x) : Recovered k t x 1 := by
  obtain ⟨j,y,a,p,eq⟩ := h
  obtain ⟨j',g,hj⟩ := e.keep a
  have := (offset_spec hk j').1
  exact ⟨_,_,1,g,by omega,by omega,by omega,fun r hr => eq _ (by omega) (by omega)⟩

/-- On a Z_l with l<m the regular rotation has a forbidden anchor
    exactly where the extra marked zero was removed. -/
def ReservedBackup (k : Nat) (F : Word α → Prop) (i : Nat) (x : Word α) :=
  ∃ y, Cyclic k y ∧ F (rot y (offset k i)) ∧
    ∀ r, r < k → r ≠ offset k i → y r = x r

theorem reserved_tail (hk : 0 < k) (res : Reservations k z s F)
    (e : Extension k z s t) (guard : Guard k F t) (all : AllWords k t)
    (hn : n < k) (drop : offset k i < n) (zero : ∀ r, r < n → x r = z)
    (backup : ReservedBackup k F i x) : Recovered k t x n := by
  obtain ⟨y,hy,bad,same⟩ := backup
  obtain ⟨l,u,eq⟩ := List.mem_iff_append.mp (all _ hy)
  have pos : At t l.length y := ⟨_,_,eq,rfl⟩
  have off := (offset_spec hk l.length).1
  have diff : offset k l.length ≠ offset k i := fun f => guard _ _ pos (by rwa [f])
  have lo : n ≤ offset k l.length := by
    apply Nat.le_of_not_lt
    intro lt
    obtain ⟨_,p,_⟩ := e.fromOld pos ((same _ off diff).trans (zero _ lt))
    exact res.1 _ p.mem _ bad
  exact ⟨_,_,n,pos,by omega,lo,by omega,
    fun r hr => same _ (by omega) (by omega)⟩

/-- The last visit starts at h, not necessarily at the index of the
    original edge. The two neighbors of the marked position are excluded
    by the last-step timing and the nonzero group column. -/
def EndBackup (k : Nat) (z : α) (s : Walk α) (i : Nat) (x : Word α) :=
  ∃ j y a h g, At s j y ∧ a + offset k i = h ∧ h ≤ 1 ∧ x (2-a) ≠ z ∧
    j = i + offset k i + g ∧ ¬ k ∣ g ∧
    offset k j ≠ (if h=0 then 1 else k-1) ∧
    ∀ r, 0 < r → r < k → y r = x (offset k i + r)

theorem end_tail (hk : 2 < k) (e : Extension k z s t)
    (drop : offset k i < n) (zero : ∀ r, r < n → x r = z)
    (backup : EndBackup k z s i x) : Recovered k t x n := by
  obtain ⟨j,y,a,h,g,pos,hp,hh,nz,time,ng,col,same⟩ := backup
  have stop : a+n ≤ 2 := by
    apply Nat.le_of_not_lt
    intro lt
    exact nz (zero _ (by omega))
  obtain ⟨b,le,lo,up,eq⟩ := last_interval hk hp hh drop stop time ng col same
  obtain ⟨_,pj,ej⟩ := e.keep pos
  exact ⟨_,_,b,pj,le,by rwa [ej],by rwa [ej],eq⟩

/-- Cases to check on the original walk, once per troublesome edge.
    They contain no variable for the length of a deleted zero prefix. -/
def Cases (k : Nat) (z a : α) (F : Word α → Prop) (s : Walk α) :=
  ∀ i x, At s i x → offset k i + 1 < k → (∀ r, r ≤ offset k i → x r = z) →
    x = const z ∨
    (∀ r, 1 ≤ r → r < k → x r = a) ∨
    (x 1 ≠ z ∧ HeadBackup k s x) ∨
    ((∀ r, 2 ≤ r → r < k → x r = a) ∧ (offset k i = 0 → HeadBackup k s x)) ∨
    ReservedBackup k F i x ∨ EndBackup k z s i x

theorem rescue_cases (hk : 2 < k) (res : Reservations k z s F)
    (e : Extension k z s t) (guard : Guard k F t) (all : AllWords k t)
    (cases : Cases k z a F s) : Local k z t := by
  intro j x pos n hn drop zero
  have hp : 0 < k := by omega
  obtain ⟨i,old,eq⟩ := e.fromOld pos (zero _ drop)
  rw [← eq] at drop
  change Recovered k t x n
  rcases cases i x old (by omega) (fun r hr => zero r (by omega)) with h|h|⟨ne,h⟩|⟨h,b⟩|h|h
  · subst x
    exact const_backup hp pos hn
  · exact constant_tail hp all hn (a:=a) (fun r lo hi => h r (by omega) hi)
  · have he : n = 1 := by
      by_cases lt : 1 < n
      · exact False.elim (ne (zero 1 lt))
      omega
    rw [he]
    exact h.use hp e
  · by_cases two : 2 ≤ n
    · exact constant_tail hp all hn (a:=a) (fun r lo hi => h r (by omega) hi)
    · rw [show n=1 by omega]
      exact (b (by omega)).use hp e
  · exact reserved_tail hp res e guard all hn drop zero h
  · exact end_tail hk e drop zero h

/-- A structural interface to the core constructed in §§3–5. In
    particular, there is no assumption about a completed tour, an inverse
    enumeration, safe attachment choices for arbitrary missing classes,
    or coverage of every short word. -/
structure Core (k : Nat) (z a : α) (F : Word α → Prop) (s : Walk α) : Prop where
  pool : Pool k s
  path : Path k (const z) s (const z)
  short : ∀ x, Cyclic k x → ∀ d, Least x d → d < k → x ∈ s
  seeds : ∀ y, Cyclic k y → replace k y z = const z → y ∈ s
  hub : Hub k z a s
  barriers : Barriers k z a s
  reserve : Reservations k z s F
  exceptions : Cases k z a F s

theorem core_optimal {z a : Fin q} {s : Walk (Fin q)} {F : Word (Fin q) → Prop}
    (hk : 2 < k) (ne : a ≠ z) (h : Core k z a F s) : Solved q k := by
  have hp : 0 < k := by omega
  have links : ∀ x, Cyclic k x → x ∉ s → Least x k ∧ Incoming k z s x := by
    intro x cx miss
    obtain ⟨d,hd⟩ := least_exists hp cx
    have eq : d=k := Nat.le_antisymm (Nat.le_of_dvd hp (hd.divides cx))
      (Nat.le_of_not_lt (fun lt => miss (h.short x cx d hd lt)))
    subst d
    refine ⟨hd,?_⟩
    by_cases has : ∃ i, x i = z
    · have mixed : x ≠ const z := by
        intro e
        subst x
        exact hd.2.2 1 (by decide) (by omega) rfl
      exact barriers_incoming hk ne h.pool h.barriers h.hub h.seeds cx miss mixed has
    have nz : ∀ i, x i ≠ z := fun i e => has ⟨i,e⟩
    refine ⟨0,replace k x z,replace_cyc _ _ _,?_,?_,Or.inr (replace_lighter hp (nz _)),?_⟩
    · rw [rot_zero]; exact replace_vertex _ _ _
    · rw [rot_zero]; exact nz _
    · intro p _
      rw [rot_zero]; exact nz _
  obtain ⟨t,pt,ct,ext,g,all⟩ := guarded_completion hp h.reserve h.pool h.path links
  exact solve hp pt ct all (rescue_cases hk h.reserve ext g all h.exceptions)
end

/-! ## Two-moduli repair -/

section
variable {α : Type} {x y : Word α} {k d e c i j : Nat}

/- A direct version of the two-moduli argument (§5.1).
   It uses the same proof whether or not the smaller modulus divides
   the larger one. No count of a symmetric difference is needed. -/
def Column (d c : Nat) (x : Word α) :=
  x c ≠ x (c+d) ∧
  ∀ i j, i%d ≠ c%d → i%d = j%d → x i = x j

def AtMostTwo (k e : Nat) (x : Word α) :=
  ∀ p q r, x p ≠ x (p+e) → x q ≠ x (q+e) → x r ≠ x (r+e) →
    p%k ≠ q%k → r%k = p%k ∨ r%k = q%k

def fill (d c : Nat) (x : Word α) (b : α) : Word α :=
  fun i => if i%d = c%d then b else x i

theorem column_fill (h : Column d c x) (b : α) : Cyclic d (fill d c x b) := by
  funext i
  simp only [rot,fill,Nat.add_mod_left]
  split
  · rfl
  next ne => exact h.2 _ _ (by rwa [Nat.add_mod_left]) (Nat.add_mod_left _ _)

theorem mod_step (small : 0 < e) (lt : e < d) (a : Nat) :
    (a+e)%d ≠ a%d := by
  have h := Nat.mod_lt a (by omega : 0 < d)
  rw [← Nat.mod_add_mod]
  by_cases low : a%d+e < d
  · rw [Nat.mod_eq_of_lt low];omega
  rw [Nat.mod_eq_sub_mod (by omega : d ≤ a%d+e),Nat.mod_eq_of_lt (by omega : a%d+e-d < d)]
  omega

theorem mod_cancel (lt : e < d) (eq : (i+e)%d = (j+e)%d) : i%d = j%d := by
  have a := Nat.mod_lt i (by omega : 0 < d)
  have b := Nat.mod_lt j (by omega : 0 < d)
  rw [Nat.add_mod i e,Nat.add_mod j e,Nat.mod_eq_of_lt lt] at eq
  rw [Nat.add_mod_eq_sub (a:=i%d) (b:=e),Nat.add_mod_eq_sub (a:=j%d) (b:=e)] at eq
  simp only [Nat.mod_mod,Nat.mod_eq_of_lt lt] at eq
  split at eq <;> split at eq <;> omega

theorem lower_mod (dvd : d ∣ k) (eq : i%k=j%k) : i%d=j%d := by
  rw [← Nat.mod_mod_of_dvd i dvd,eq,Nat.mod_mod_of_dvd _ dvd]

/-- The two changes at distance e must straddle the exceptional
    d-column, one on each side. -/
theorem borders (small : 0 < e) (lt : e < d) (dk : d ∣ k) (dx : d < k)
    (hx : Cyclic k x) (h : Column d c x) :
    (∃ p, p%d=c%d ∧ x p ≠ x (p+e)) ∧
    (∃ q, (q+e)%d=c%d ∧ x q ≠ x (q+e)) := by
  have diff := h.1
  constructor
  · have const := h.2 (c+e) (c+d+e) (mod_step small lt c)
      (by rw [show c+d+e=c+e+d by omega,Nat.add_mod_right])
    by_cases same : x c = x (c+e)
    · exact ⟨c+d,Nat.add_mod_right _ _,fun f => diff (same.trans (const.trans f.symm))⟩
    exact ⟨c,rfl,same⟩
  let b := c+k-e
  have eq : b+e = k+c := by unfold b; omega
  have be : (b+e)%d = c%d := by
    rw [eq,Nat.add_mod k c,Nat.mod_eq_zero_of_dvd dk,Nat.zero_add,Nat.mod_mod]
  have ne : b%d ≠ c%d := fun g => mod_step small lt b (be.trans g.symm)
  have const := h.2 b (b+d) ne (Nat.add_mod_right _ _).symm
  have h1 : x (b+e) = x c := by rw [eq]; exact congrFun hx _
  have h2 : x (b+d+e) = x (c+d) := by
    rw [show b+d+e=k+(c+d) by omega]; exact congrFun hx _
  by_cases same : x b = x (b+e)
  · refine ⟨b+d,by rw [show b+d+e=b+e+d by omega,Nat.add_mod_right,be],?_⟩
    intro f
    exact diff (h1.symm.trans (same.symm.trans (const.trans (f.trans h2))))
  exact ⟨b,be,same⟩

/-- Repair one letter to obtain both periods. The repaired value is
    taken from the exceptional column, so this is one of its endpoints. -/
theorem two_moduli (small : 0 < e) (lt : e < d) (dk : d ∣ k) (dx : d < k)
    (hx : Cyclic k x) (h : Column d c x) (few : AtMostTwo k e x) :
    ∃ p j, p%d=c%d ∧ j%d=c%d ∧
      let y := fill d c x (x j)
      Cyclic d y ∧ Cyclic e y ∧ ∀ i, x i ≠ y i ↔ i%k=p%k := by
  obtain ⟨⟨p,pc,pdiff⟩,⟨q,qc,qdiff⟩⟩ := borders small lt dk dx hx h
  have qn : q%d ≠ c%d := fun g => mod_step small lt q (qc.trans g.symm)
  have pq : p%k ≠ q%k := fun g => qn ((lower_mod dk g).symm.trans pc)
  have no : ∀ i, i%d ≠ c%d → (i+e)%d ≠ c%d → x i = x (i+e) := by
    intro i left right
    apply Classical.byContradiction
    intro change
    rcases few p q i pdiff qdiff change pq with a|a
    · exact left ((lower_mod dk a).trans pc)
    · exact right ((Nat.add_mod_eq_add_mod_right e (lower_mod dk a)).trans qc)
  have around : ∀ n i, i%d ≠ c%d → (i+n*e)%d=c%d → x i=x q := by
    intro n
    induction n with
    | zero => intro i ne eq; simp at eq; contradiction
    | succ n ih =>
      intro i ne eq
      by_cases hit : (i+e)%d=c%d
      · exact h.2 _ _ ne (mod_cancel lt (hit.trans qc.symm))
      rw [Nat.succ_mul,show i+(n*e+e)=i+e+n*e by omega] at eq
      exact (no i ne hit).trans (ih _ hit eq)
  have after : ∀ i, i%d=c%d → x (i+e)=x q := by
    intro i col
    have nd : (i+e)%d ≠ c%d := fun g => mod_step small lt i (g.trans col.symm)
    apply around (d-1) _ nd
    have shift : (d-1)*e+e = d*e := by rw [← Nat.succ_mul,show (d-1).succ=d by omega]
    rw [show i+e+(d-1)*e=i+d*e by omega,Nat.add_mul_mod_self_left,col]
  let y := fill d c x (x q)
  have fixed : Cyclic e y := by
    funext i
    change y (e+i) = y i
    rw [Nat.add_comm e i]
    dsimp only [y,fill]
    by_cases here : i%d=c%d
    · have out : (i+e)%d≠c%d := fun f => mod_step small lt i (f.trans here.symm)
      rw [if_neg out,if_pos here,after i here]
    rw [if_neg here]
    split
    next hit => exact (h.2 i q here (mod_cancel lt (hit.trans qc.symm))).symm
    next out => exact (no i here out).symm
  have iffP : ∀ i, x i ≠ y i ↔ i%k=p%k := by
    intro i
    constructor
    · intro bad
      have inside : i%d=c%d := by
        by_cases a : i%d=c%d
        · exact a
        · exact False.elim (bad (by simp [y,fill,a]))
      have diff : x i ≠ x (i+e) := fun f => bad (by simp [y,fill,inside,f,after i inside])
      rcases few p q i pdiff qdiff diff pq with eq|eq
      · exact eq
      · exact False.elim (qn ((lower_mod dk eq).symm.trans inside))
    · intro eq f
      have same : x i = x p := by rw [← hx.coord i,eq,hx.coord p]
      have inside := (lower_mod dk eq).trans pc
      exact pdiff (same.symm.trans (f.trans (by simp [y,fill,inside,after p pc])))
  have jp : (p+d)%d = c%d := by rw [Nat.add_mod_right,pc]
  have val : x (p+d) = x q := by
    have yes : x (p+d)=y (p+d) := Classical.byContradiction
      (fun ne => mod_step (by omega) dx p ((iffP _).mp ne))
    simpa [y,fill,jp] using yes
  refine ⟨p,p+d,pc,jp,?_⟩
  rw [val]
  exact ⟨column_fill h _,fixed,iffP⟩

theorem columns_disjoint (small : 0 < e) (lt : e < d) (dk : d ∣ k) (dx : d < k)
    (hx : Cyclic k x) (h : Column d c x) (few : AtMostTwo k e x)
    (ends : ∀ j, j%d=c%d → Least (fill d c x (x j)) d ∨
      ∀ p, ∃ i, i%k ≠ p%k ∧ x i ≠ fill d c x (x j) i) : False := by
  obtain ⟨p,j,_,jc,_,cy,diff⟩ := two_moduli small lt dk dx hx h few
  rcases ends j jc with least|two
  · exact least.2.2 e small lt cy
  obtain ⟨i,ne,di⟩ := two p
  exact ne ((diff i).mp di)
end

/-! ## Changing a column one copy at a time -/

section
variable {α : Type} {x : Word α} {b z : α}
variable {k i j r c d e m u l : Nat}

/-- The intermediate array after changing the first l copies of column c.
    The global order is m*d. -/
def paint (m d c l : Nat) (x : Word α) (b : α) : Word α :=
  canon (m*d) (fun i => if i%d=c ∧ i/d<l then b else x (i%d))

theorem paint_cyc (m d c l : Nat) (x : Word α) (b : α) :
    Cyclic (m*d) (paint m d c l x b) := normalized _ _

theorem address (hr : r < d) (hu : u < m) : r+u*d < m*d := by
  have le := Nat.mul_le_mul_right d hu
  rw [Nat.succ_mul] at le
  omega

theorem coordinates (hd : 0 < d) (hi : i < m*d) :
    ∃ r u, r < d ∧ u < m ∧ i = r+u*d :=
  ⟨i%d,i/d,Nat.mod_lt _ hd,(Nat.div_lt_iff_lt_mul hd).mpr hi,
   by rw [Nat.add_comm,Nat.div_add_mod']⟩

theorem paint_at (hr : r < d) (hu : u < m) (c l : Nat) (x : Word α) (b : α) :
    paint m d c l x b (r+u*d) = if r=c ∧ u<l then b else x r := by
  have hd : 0 < d := by omega
  simp only [paint,canon,Nat.mod_eq_of_lt (address hr hu),Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hr,Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt hr,Nat.zero_add]

theorem paint_next (hr : r < d) (hu : u < m) (c l : Nat) (x : Word α) (b : α) :
    paint m d c l x b (r+u*d+d) =
      if r=c ∧ (if u+1=m then 0 else u+1)<l then b else x r := by
  rw [show r+u*d+d=r+(u+1)*d by rw [Nat.succ_mul,Nat.add_assoc]]
  by_cases endp : u+1=m
  · rw [endp,Nat.add_comm r,show paint m d c l x b (m*d+r) = paint m d c l x b r from
        congrFun (paint_cyc _ _ _ _ _ _) r,if_pos rfl]
    simpa using paint_at hr (by omega : 0<m) c l x b
  rw [if_neg endp]
  exact paint_at hr (by omega : u+1<m) c l x b

theorem paint_clear (ne : i%d≠c) (l m : Nat) (x : Word α) (b : α) :
    paint m d c l x b i = x (i%d) := by
  have dvd : d ∣ m*d := Nat.dvd_mul_left _ _
  simp [paint,canon,Nat.mod_mod_of_dvd _ dvd,ne]

theorem paint_start (hx : Cyclic d x) (m c : Nat) (b : α) :
    paint m d c 0 x b = x := by
  funext i
  simp [paint,canon,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left d m),hx.coord]

theorem paint_end (hx : Cyclic d x) (hd : 0 < d) (hm : 0<m) (c : Nat) (b : α)
    (hc : c < d) : paint m d c m x b = fill d c x b := by
  funext i
  have lt := (Nat.div_lt_iff_lt_mul hd).mpr (Nat.mod_lt i (Nat.mul_pos hm hd))
  simp [paint,canon,fill,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left d m),hx.coord,
    Nat.mod_eq_of_lt hc,lt]

theorem paint_slot (hc : c < d) (hl : l < m) (x : Word α) (b : α) :
    vertex (m*d) (rot (paint m d c l x b) (c+l*d+1))
      (rot (paint m d c (l+1) x b) (c+l*d+1)) := by
  have hd : 0 < d := by omega
  refine link (Nat.mul_pos (by omega) hd) (paint_cyc _ _ _ _ _ _) (paint_cyc _ _ _ _ _ _)
    (address hc hl) ?_
  intro i hi dif
  obtain ⟨r,u,hr,hu,rfl⟩ := coordinates hd hi
  rw [paint_at hr hu,paint_at hr hu]
  by_cases e : r=c
  · subst r
    have : u ≠ l := by intro g; subst u; contradiction
    have f : u<l+1 ↔ u<l := by omega
    simp [f]
  simp [e]

theorem paint_switch (hc : c < d) (lo : 0 < l) (hi : l < m) (x : Word α) (b : α) :
    paint m d c l x b (c+(l-1)*d) = b ∧ paint m d c l x b (c+(l-1)*d+d) = x c := by
  rw [paint_at hc (by omega : l-1 < m),paint_next hc (by omega : l-1 < m)]
  simp [Nat.sub_add_cancel lo,Nat.ne_of_lt hi,show l-1<l by omega]

theorem paint_changes (hc : c < d) (lo : 0 < l) (hi : l < m)
    (h : paint m d c l x b i ≠ paint m d c l x b (i+d)) :
    i%(m*d) = c+(l-1)*d ∨
      (i%(m*d) = c+(m-1)*d ∧ paint m d c l x b i = x c) := by
  have hd : 0 < d := by omega
  have hk := Nat.mul_pos (by omega : 0 < m) hd
  have cy := paint_cyc m d c l x b
  have red := congrFun (cy.reduce i) d
  change paint m d c l x b (i%(m*d)+d) = paint m d c l x b (i+d) at red
  rw [← cy.coord i,← red] at h
  obtain ⟨r,u,hr,hu,eq⟩ := coordinates hd (Nat.mod_lt i hk)
  rw [eq,paint_at hr hu,paint_next hr hu] at h
  by_cases col : r=c
  · subst r
    by_cases last : u+1=m
    · right
      rw [← cy.coord i,eq,paint_at hr hu,show m-1=u by omega]
      simp [show ¬u<l by omega]
    have next : u=l-1 := by
      by_cases small : u<l
      · by_cases eq' : u+1=l
        · omega
        simp [last,small,show u+1<l by omega] at h
      simp [last,small,show ¬u+1<l by omega] at h
    left; rwa [← next]
  simp [col] at h

theorem paint_two (hc : c < d) (lo : 0 < l) (hi : l < m) (x : Word α) (b : α) :
    AtMostTwo (m*d) d (paint m d c l x b) := by
  intro p q r hp hq hr ne
  have u := paint_changes hc lo hi hp
  have v := paint_changes hc lo hi hq
  have w := paint_changes hc lo hi hr
  omega

theorem paint_primitive (hc : c < d) (lo : 0 < l) (hi : l < m) (diff : b ≠ x c) :
    Least (paint m d c l x b) (m*d) := by
  have hd : 0 < d := by omega
  have hk := Nat.mul_pos (by omega : 0<m) hd
  have p := address hc (by omega : l-1<m)
  have cy := paint_cyc m d c l x b
  obtain ⟨hb,ha⟩ := paint_switch hc lo hi x b
  refine ⟨hk,cy,?_⟩
  intro i pos lt fix
  have single : ∀ j, j < m*d → paint m d c l x b j = b →
      paint m d c l x b ((j+d)%(m*d)) = x c → j = c+(l-1)*d := by
    intro j hj start stop
    rw [cy.coord] at stop
    have ne : paint m d c l x b j ≠ paint m d c l x b (j+d) := by rwa [start,stop]
    rcases paint_changes hc lo hi ne with h|h
    · rwa [Nat.mod_eq_of_lt hj] at h
    exact False.elim (diff (start.symm.trans h.2))
  have zero := distinguished_pair (k:=m*d) (d:=d) p hb ((cy.coord _).trans ha) single lt
    (fun j _ => by rw [cy.coord,Nat.add_comm]; exact congrFun fix j)
  omega

theorem paint_column (hc : c < d) (lo : 0 < l) (hi : l < m) (diff : b ≠ x c) :
    Column d (c+(l-1)*d) (paint m d c l x b) := by
  obtain ⟨hb,ha⟩ := paint_switch hc lo hi x b
  refine ⟨by rwa [hb,ha],?_⟩
  intro i j ne eq
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc] at ne
  rw [paint_clear ne,paint_clear (by rwa [← eq] : j%d≠c),eq]

/-- A bridge between primitive base words of length d cannot also be
    an intermediate array of any smaller modulus. -/
theorem bridge_separation (hc : c < d) (lo : 0 < l) (hi : l < m)
    (diff : b ≠ x c) (left : Least x d) (right : Least (fill d c x b) d)
    (he : 0 < e) (lt : e < d) : ¬AtMostTwo (m*d) e (paint m d c l x b) := by
  intro few
  have hd := left.1
  have dx : d < m*d := by
    have := Nat.mul_lt_mul_of_pos_right (show 1<m by omega) hd
    simpa using this
  apply columns_disjoint he lt (Nat.dvd_mul_left _ _) dx (paint_cyc _ _ _ _ _ _)
    (paint_column hc lo hi diff) few
  intro j col
  left
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc] at col
  have val : paint m d c l x b j = b ∨ paint m d c l x b j = x c := by
    simp only [paint,canon,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left d m),col]
    split <;> simp
  have eq : ∀ v, fill d (c+(l-1)*d) (paint m d c l x b) v = fill d c x v := by
    intro v
    funext i
    simp only [fill,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc]
    by_cases ne : i%d=c
    · simp [ne]
    · rw [paint_clear ne,left.2.1.coord]
  rw [eq]
  rcases val with h|h
  · rwa [h]
  rw [h,show fill d c x (x c)=x by
    funext i
    unfold fill
    split
    next e => rw [← left.2.1.coord i,e,left.2.1.coord]
    next => rfl]
  exact left

/-- Every intermediate walk stays off zero at the reserved column. -/
theorem bridge_mark (hk : 0 < m*d) (cy : Cyclic d x)
    (phase : (j + offset (m*d) i)%d = r%d)
    (avoid : r%d ≠ c) (nz : x r ≠ z) (l : Nat) (b : α) :
    ∀ t, rot (paint m d c l x b) (j+t) (offset (m*d) (i+t)) ≠ z := by
  intro t
  rw [← rot_add,fixed_mark hk ((paint_cyc _ _ _ _ _ _).rotated j)]
  unfold rot
  rw [paint_clear (by rwa [phase] : (j + offset (m*d) i)%d ≠ c),phase,cy.coord]
  exact nz
end

/-! ## Arithmetic for the two hub witnesses -/

section
variable {p q k m i j n d : Nat}

/- The arithmetic obstruction in §7.2. The orbit of residues is just
   another periodic word. Its least period is smaller than the number
   of residues since zero is absent. -/

def powers (q p : Nat) : Word Nat := fun i => q^i % p

theorem same_powers (h : powers q p i = powers q p j) :
    rot (powers q p) i = rot (powers q p) j := by
  funext t
  unfold powers at h
  simp only [rot,powers,Nat.pow_add]
  rw [Nat.mul_mod,h,← Nat.mul_mod]

theorem power_period (hp : 1 < p) (non : 0 < n) (h : q^n%p = 1) :
    ∃ d, Least (powers q p) d ∧ d < p ∧ d ∣ n := by
  have base : powers q p 0 = 1 := by simp [powers,Nat.mod_eq_of_lt hp]
  have cy : Cyclic n (powers q p) := by
    unfold Cyclic
    simpa using same_powers (q:=q) (p:=p) (i:=n) (j:=0) (h.trans base.symm)
  obtain ⟨d,hd⟩ := least_exists non cy
  let t := (List.range d).map (powers q p)
  have nd : t.Nodup := by
    unfold t
    rw [List.Nodup,List.pairwise_map]
    exact List.pairwise_lt_range.imp_of_mem
      (fun _ hj lt e => hd.distinct lt (List.mem_range.mp hj) (same_powers e))
  have sub : t ⊆ List.range' 1 (p-1) := by
    intro x mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    have lt := List.mem_range.mp hi
    have nz : powers q p i ≠ 0 := by
      intro bad
      have eq : powers q p (i+(d-i)) = 0 := by
        unfold powers at bad ⊢
        rw [Nat.pow_add,Nat.mul_mod,bad,Nat.zero_mul,Nat.zero_mod]
      rw [Nat.add_sub_of_le (Nat.le_of_lt lt)] at eq
      have first : powers q p d = 1 := by
        simpa [rot,base] using (congrFun hd.2.1 0).trans base
      omega
    have hi : powers q p i < p := Nat.mod_lt _ (by omega)
    rw [List.mem_range'_1]
    omega
  have le := covers_length nd sub
  simp [t] at le
  exact ⟨d,hd,by omega,hd.divides cy⟩

theorem least_divisor (hm : 1 < m) :
    ∃ p, 1 < p ∧ p ∣ m ∧ ∀ d, d ∣ m → 1 < d → p ≤ d := by
  suffices ∀ n, 1 < n → n ∣ m →
      ∃ p, 1 < p ∧ p ∣ m ∧ ∀ d, d ∣ m → 1 < d → p ≤ d from
    this m hm (Nat.dvd_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pos dn
    by_cases lower : ∃ d, d < n ∧ d ∣ m ∧ 1 < d
    · obtain ⟨d,lt,dv,h⟩ := lower
      exact ih d lt h dv
    exact ⟨_,pos,dn,fun d dv h => Nat.le_of_not_lt (fun lt => lower ⟨d,lt,dv,h⟩)⟩

theorem minus_one (hp : 1 < p) (h : (n+1)%p=0) : n%p = p-1 := by
  have := Nat.mod_lt n (by omega : 0 < p)
  rw [← Nat.mod_add_mod] at h
  by_cases lt : n%p+1 < p
  · rw [Nat.mod_eq_of_lt lt] at h
    omega
  omega

theorem twice_period (hp : 1 < p) (h : (q^k+1)%p=0) : q^(k+k)%p = 1 := by
  have sq : (p-1)*(p-1)+p=p*(p-1)+1 := by
    have aux : (p-1)*(p-1)+(p-1)=p*(p-1) := by
      rw [← Nat.succ_mul,show (p-1).succ=p by omega]
    omega
  rw [Nat.pow_add,Nat.mul_mod,minus_one hp h,← Nat.add_mod_right _ p,sq,
    Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp]

theorem power_reduced (hp : 1 < p) (hm : 1 < m) (small : ∀ d, d ∣ m → 1 < d → p ≤ d)
    (h : (q^(2*m)+1)%p=0) : Cyclic 4 (powers q p) := by
  obtain ⟨d,hd,lt,dvd⟩ := power_period hp (by omega : 0 < 2*m+2*m) (twice_period hp h)
  have co : Nat.gcd d m = 1 := by
    have bound := Nat.le_of_dvd hd.1 (Nat.gcd_dvd_left d m)
    have pos := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left d m) hd.1
    exact Nat.le_antisymm (Nat.le_of_not_lt
      (fun l => Nat.not_le.mpr (Nat.lt_of_le_of_lt bound lt)
        (small _ (Nat.gcd_dvd_right d m) l))) pos
  rw [show 2*m+2*m=4*m by omega] at dvd
  have dv := Nat.dvd_mul_gcd_iff_dvd_mul.mpr dvd
  rw [co,Nat.mul_one] at dv
  unfold Cyclic
  rw [← hd.2.1.reduce 4,Nat.mod_eq_zero_of_dvd dv,rot_zero]

theorem phase_even (hm : 1 < m) (odd : m%2=1)
    (sum : (q^m+2)%(2*m) = q%(2*m)) (last : (q^(2*m)+1)%(2*m)=0) : False := by
  obtain ⟨p,hp,dv,small⟩ := least_divisor hm
  have oddp : p%2=1 := by
    by_cases even : p%2=0
    · have e := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero even) dv)
      omega
    omega
  have gt : 2 < p := by omega
  have dk : p ∣ 2*m := Nat.dvd_mul_left_of_dvd dv _
  have h := lower_mod dk (show (q^(2*m)+1)%(2*m) = 0%(2*m) by rw [last,Nat.zero_mod])
  rw [Nat.zero_mod] at h
  have f := lower_mod dk sum
  have cy := power_reduced hp hm small h
  have red : ∀ a, q^a%p = q^(a%4)%p := fun a => (cy.coord a).symm
  have sq := minus_one hp h
  rw [red (2*m),show (2*m)%4=2 by omega] at sq
  have lt := Nat.mod_lt q (by omega : 0 < p)
  rw [← Nat.mod_add_mod] at f
  by_cases first : m%4=1
  · rw [red m,first,Nat.pow_one] at f
    exact mod_step (by decide) gt q (by rwa [← Nat.mod_add_mod])
  have neg : (q^m+q)%p = 0 := by
    rw [← Nat.mod_add_mod,red m,show m%4=3 by omega,Nat.pow_succ,Nat.mul_mod,sq,
      Nat.mul_mod_mod,Nat.mod_add_mod,← Nat.succ_mul,show (p-1).succ=p by omega,
      Nat.mul_mod_right]
  have dbl : (q%p+q%p)%p = 2 := by
    rw [← Nat.add_mod,← Nat.mod_add_mod,← f,Nat.mod_add_mod,
        show q^m%p+2+q=q^m%p+q+2 by omega,
        ← Nat.mod_add_mod,Nat.mod_add_mod (q^m) _ _,neg,Nat.zero_add,Nat.mod_eq_of_lt gt]
  have one : q%p=1 := by
    by_cases lo : q%p+q%p < p
    · rw [Nat.mod_eq_of_lt lo] at dbl;omega
    rw [Nat.mod_eq_sub_mod (by omega : p ≤ q%p+q%p),
        Nat.mod_eq_of_lt (by omega : q%p+q%p-p < p)] at dbl
    omega
  rw [Nat.pow_mod,one,Nat.one_pow,Nat.mod_eq_of_lt hp] at sq
  omega

theorem no_four (h : (q^(2*m)+1)%(2*m)=0) : m%2=1 := by
  by_cases even : m%2=0
  · have dvd : 4 ∣ 2*m := Nat.dvd_of_mod_eq_zero (by omega)
    have e := lower_mod dvd
      (show (q^(2*m)+1)%(2*m)=0%(2*m) by rw [h,Nat.zero_mod])
    rw [Nat.zero_mod] at e
    have eq := minus_one (by decide : 1 < 4) e
    rw [Nat.pow_mul',Nat.pow_mod] at eq
    have cases : q^m%4=0 ∨ q^m%4=1 ∨ q^m%4=2 ∨ q^m%4=3 := by omega
    rcases cases with a|a|a|a <;> rw [a] at eq <;> contradiction
  omega

/-- S, H and the final hub phase. All values are natural residues.
    The inputs are the congruences obtained from the branch sizes. -/
structure Timing (q k S H F : Nat) : Prop where
  three : 3 ∣ k → S%3=2
  even : 2 ∣ k → S%2=1
  hub : (H+q^k+1)%k = q%k
  last : (F+q^k)%k = 0
  same : ¬ 3 ∣ k → k%2=1 → H=S
  split : ¬ 3 ∣ k → ∀ m, k=2*m → m%2=1 → (S+q^m+1)%k=q%k

theorem phase_backups {S H F : Nat} (hk : 2 < k) (t : Timing q k S H F) :
    (S=0 → H≠k-1) ∧ (S=1 → F≠1) := by
  by_cases three : 3 ∣ k
  · have := t.three three
    omega
  constructor
  · intro zero
    by_cases even : 2 ∣ k
    · have := t.even even;omega
    rw [t.same three (by rw [Nat.dvd_iff_mod_eq_zero] at even; omega),zero]
    omega
  intro one endp
  have last := t.last
  rw [endp,Nat.add_comm] at last
  by_cases even : 2 ∣ k
  · obtain ⟨m,rfl⟩ := even
    have odd := no_four last
    have h := t.split three m rfl odd
    rw [one,show 1+q^m+1=q^m+2 by omega] at h
    exact phase_even (by omega) odd h last
  have e := t.same three (by rw [Nat.dvd_iff_mod_eq_zero] at even;omega)
  have h := t.hub
  rw [e,one,Nat.add_assoc,← Nat.add_mod_mod,last,Nat.add_zero,
    Nat.mod_eq_of_lt (by omega : 1 < k)] at h
  rw [← Nat.mod_add_mod,Nat.pow_mod,← h,Nat.one_pow,Nat.mod_eq_of_lt (by omega : 1 < k),
    Nat.mod_eq_of_lt (by omega : 1+1<k)] at last
  omega
end

/-! ## Primitive parents and aligned changes -/

section
variable {α : Type} {x y : Word α} {a z : α} {d i j k n p r : Nat}

/-- Bounded strings of zeros. -/
def zeros (z : α) (x : Word α) (n : Nat) := ∀ i, i < n → x i = z

theorem max_run (h : Cyclic d x) (hd : 0 < d) (mix : x ≠ const z) :
    ∃ i n, n < d ∧ zeros z (rot x i) n ∧ rot x i (d-1) ≠ z ∧
      ∀ j, ¬ zeros z (rot x j) (n+1) := by
  have bound : ∀ j n, zeros z (rot x j) n → n < d := by
    intro j n hz
    apply Nat.lt_of_not_le
    intro le
    have all := agree hd (h.rotated j) (const_cyc d z) (fun i hi => hz i (by omega))
    apply mix
    rw [← h.recover hd j,all]
    rfl
  have mx : ∃ i n, n < d ∧ zeros z (rot x i) n ∧ ∀ j, ¬ zeros z (rot x j) (n+1) := by
    suffices ∀ m i n, zeros z (rot x i) n → d ≤ n+m →
        ∃ i n, n < d ∧ zeros z (rot x i) n ∧ ∀ j, ¬ zeros z (rot x j) (n+1) from
      this d 0 0 (fun _ a => by omega) (by omega)
    intro m
    induction m with
    | zero =>
      intro i n hz e
      have := bound i n hz
      omega
    | succ m ih =>
      intro i n hz e
      by_cases longer : ∃ j, zeros z (rot x j) (n+1)
      · obtain ⟨j,b⟩ := longer
        exact ih j (n+1) b (by omega)
      exact ⟨i,n,bound _ _ hz,hz,fun j a => longer ⟨j,a⟩⟩
  obtain ⟨i,n,lt,hz,stop⟩ := mx
  refine ⟨i,n,lt,hz,?_,stop⟩
  intro bad
  apply stop (i+(d-1))
  intro r hr
  cases r with
  | zero => exact bad
  | succ r =>
    unfold rot
    rw [show i+(d-1)+r.succ=d+(i+r) by omega]
    exact (congrFun h _).trans (hz r (by omega))

theorem strict_half (dp : p ∣ d) (lt : p < d) : p+p ≤ d := by
  obtain ⟨f,rfl⟩ := dp
  have h : 2 ≤ f := by
    by_cases z : f=0
    · simp [z] at lt
    by_cases o : f=1
    · simp [o] at lt
    omega
  simpa [Nat.mul_two] using Nat.mul_le_mul_left p h

/-- Deleting the letter before a longest zero block gives a primitive
    parent unless this deletes the only nonzero letter. -/
theorem primitive_parent (hd : 0 < d) (h : Cyclic d x) (mix : x ≠ const z) :
    ∃ i, let u := rot x i
         u (d-1) ≠ z ∧ (replace d u z = const z ∨ Least (replace d u z) d) := by
  obtain ⟨i,n,lt,hz,nz,stop⟩ := max_run h hd mix
  let u := rot x i
  let y := replace d u z
  refine ⟨i,nz,?_⟩
  by_cases all : y = const z
  · exact Or.inl all
  right
  have cy : Cyclic d y := replace_cyc _ _ _
  have same : vertex d y u := replace_vertex _ _ _
  have block : zeros z y n := fun r hr => (same r (by omega)).trans (hz _ hr)
  obtain ⟨p,hp⟩ := least_exists hd cy
  have dvd := hp.divides cy
  have le := Nat.le_of_dvd hd dvd
  by_cases eq : p=d
  · subst p;exact hp
  have pos := hp.1
  have half := strict_half dvd (by omega)
  have longer : n < p := by
    apply Nat.lt_of_not_le
    intro big
    exact all (agree pos hp.2.1 (const_cyc p z) (fun r hr => block r (by omega)))
  apply False.elim
  apply stop (i+(p-1))
  intro r hr
  rw [← rot_add]
  change u (p-1+r) = z
  rw [← same _ (by omega : p-1+r+1<d)]
  cases r with
  | zero =>
    have e : y (p+(d-1)) = y (d-1) := congrFun hp.2.1 _
    rw [show p+(d-1)=d+(p-1) by omega] at e
    exact (congrFun cy _).symm.trans (e.trans (replace_end hd u z))
  | succ r =>
    rw [show p-1+r.succ=p+r by omega]
    exact (congrFun hp.2.1 r).trans (block r (by omega))

def Neighbor (d : Nat) (x y : Word α) :=
  ∃ c, c<d ∧ ∀ r, r<d → r≠c → x r = y r

theorem Neighbor.symm (h : Neighbor d x y) : Neighbor d y x := by
  obtain ⟨c,hc,eq⟩ := h
  exact ⟨c,hc,fun r hr ne => (eq r hr ne).symm⟩

theorem Neighbor.shift (hd : 0 < d) (cx : Cyclic d x) (cy : Cyclic d y)
    (h : Neighbor d x y) (i : Nat) : Neighbor d (rot x i) (rot y i) := by
  obtain ⟨c,hc,eq⟩ := h
  refine ⟨(c+(d-i%d))%d,Nat.mod_lt _ hd,?_⟩
  intro r hr ne
  unfold rot
  rw [← cx.coord,← cy.coord]
  apply eq _ (Nat.mod_lt _ hd)
  intro e
  have b := Nat.mod_lt i hd
  apply ne
  rw [← e,← Nat.mod_add_mod i d r]
  rw [Nat.mod_add_mod (i%d+r),show i%d+r+(d-i%d)=r+d by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt hr]

theorem Neighbor.bridge (adj : Neighbor d x y) (cx : Cyclic d x) (cy : Cyclic d y) :
    ∃ c b, c<d ∧ fill d c x b = y := by
  obtain ⟨c,hc,eq⟩ := adj
  refine ⟨c,y c,hc,?_⟩
  funext i
  simp only [fill,Nat.mod_eq_of_lt hc]
  split
  next a => rw [← a,cy.coord]
  next a =>
    rw [← cx.coord i,← cy.coord i]
    exact eq _ (Nat.mod_lt _ (by omega)) a
end

/-! ## Trees of primitive rotation classes -/

section
variable {α : Type} {x y u v root : Word α} {d w i j k q : Nat} {z a : α}
variable {s t r : Walk α}

def Isolated (z : α) (x : Word α) := ∀ i, x i = z → x (i+1) ≠ z

def Allowed (d : Nat) (z : α) (root u v : Word α) :=
  5 ≤ d → d%2=1 → u=root → Isolated z v

/-- A rooted, oriented tree of primitive d-classes. The first list keeps
    one aligned representative per node. The second lists every rotation.
    Each new edge records its parent and the single change. -/
inductive Plan (d w : Nat) (z : α) (root : Word α) : Walk α → Walk α → Prop where
  | start : Least root d → root w ≠ z → Plan d w z root [root] (ring root d)
  | step {s t u x} : Plan d w z root s t → u ∈ s → Neighbor d u x →
      Allowed d z root u x → Least x d → x w ≠ z → x ∉ t →
      Plan d w z root (x::s) (ring x d ++ t)

theorem Plan.pool (h : Plan d w z root s t) : Pool d t := by
  induction h with
  | start l _ => exact ring_pool l.2.1 l
  | step _ _ _ _ l _ miss ih =>
    exact Pool.add (l:=[]) ih (ring_pool l.2.1 l) (ih.fresh l.1 l.2.1 miss)

theorem Plan.reps (h : Plan d w z root s t) (m : x ∈ s) :
    Least x d ∧ x w ≠ z ∧ x ∈ t := by
  induction h with
  | start l nz =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨l,nz,l.base⟩
  | step _ _ _ _ l nz _ ih =>
    rcases List.mem_cons.mp m with rfl|e
    · exact ⟨l,nz,List.mem_append.mpr (Or.inl l.base)⟩
    have ⟨p,q,r⟩ := ih e
    exact ⟨p,q,List.mem_append.mpr (Or.inr r)⟩

theorem Plan.classes (h : Plan d w z root s t) (m : x ∈ t) :
    ∃ u ∈ s, ∃ i, x = rot u i := by
  induction h with
  | start l nz =>
    obtain ⟨i,_,eq⟩ := List.mem_map.mp m
    exact ⟨_,List.mem_singleton.mpr rfl,i,eq.symm⟩
  | step _ _ _ _ _ _ _ ih =>
    rcases List.mem_append.mp m with a|a
    · obtain ⟨i,_,eq⟩ := List.mem_map.mp a
      exact ⟨_,List.mem_cons_self,i,eq.symm⟩
    obtain ⟨u,m,tail⟩ := ih a
    exact ⟨u,List.mem_cons_of_mem _ m,tail⟩

theorem Plan.align (h : Plan d w z root s t) (m : x ∈ t) : ∃ i, rot x i ∈ s := by
  obtain ⟨u,hu,i,rfl⟩ := h.classes m
  have l := (h.reps hu).1
  exact ⟨d-i%d,by rwa [l.2.1.recover l.1]⟩

theorem Plan.initial (h : Plan d w z root s t) : root ∈ s := by
  induction h with
  | start => simp
  | step _ _ _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Plan.size (h : Plan d w z root s t) : t.length = s.length*d := by
  induction h with
  | start => simp
  | step _ _ _ _ _ _ _ ih => rw [List.length_append,ring_len,List.length_cons,ih,
      Nat.succ_mul,Nat.add_comm]

def Closed (d w : Nat) (z : α) (root : Word α) (s t : Walk α) :=
  ∀ u ∈ s, ∀ x, Neighbor d u x → Allowed d z root u x → Least x d → x w ≠ z → x ∈ t

theorem grow_plan {z : Fin q} {root y : Word (Fin q)} {s₀ t₀ : Walk (Fin q)}
    (hd : 0 < d) (init : Plan d w z root s₀ t₀) (m : y ∈ t₀) :
    ∃ s t, Plan d w z root s t ∧ y ∈ t ∧ Closed d w z root s t := by
  let P : Walk (Fin q) → Prop := fun t => ∃ s, Plan d w z root s t ∧ y ∈ t
  obtain ⟨t,⟨s,h,mem⟩,mx⟩ := maximal (P:=P) hd (fun _ a => a.choose_spec.1.pool)
    ⟨_,_,init,m⟩
  refine ⟨s,t,h,mem,?_⟩
  intro u hu x adj ok p anchor
  apply Classical.byContradiction
  intro absent
  have le := mx _ ⟨_,h.step hu adj ok p anchor absent,List.mem_append.mpr (Or.inr mem)⟩
  rw [List.length_append,ring_len] at le
  have := p.1
  omega

def seed (d : Nat) (z a : α) := run d z a (d-1)

theorem seed_at (hd : 1 < d) (ne : a ≠ z) (i : Nat) :
    seed d z a i = z ↔ i%d=d-1 := by
  have := Nat.mod_lt i (by omega : 0 < d)
  simp only [seed,run,canon]
  split <;> simp [ne] <;> omega

theorem admissible_raise (hd : 1 < d) (ne : a ≠ z)
    (h : ∀ i, x i = z → u i = z) :
    Allowed d z (seed d z a) u x := by
  intro _ _ eq i f g
  subst u
  have e := (seed_at hd ne i).mp (h _ f)
  have e' := (seed_at hd ne (i+1)).mp (h _ g)
  exact mod_step (by decide) hd i (e'.trans e.symm)

theorem Pool.pull (h : Pool d t) (hd : 0 < d) (cx : Cyclic d x)
    (m : rot x i ∈ t) : x ∈ t := by
  have mem := h.turns _ m (d-i%d)
  rwa [cx.recover hd i] at mem

theorem Closed.raised (hd : 1 < d) (ne : a ≠ z)
    (h : Plan d w z (seed d z a) s t) (closed : Closed d w z (seed d z a) s t)
    (l : Least x d) (m : replace d x z ∈ t) : x ∈ t := by
  have hp := l.1
  obtain ⟨i,mem⟩ := h.align m
  have parent : Neighbor d (replace d x z) x :=
    ⟨d-1,by omega,fun j hj off => replace_vertex _ _ _ j (by omega)⟩
  have adj := parent.shift hp (replace_cyc _ _ _) l.2.1 i
  have keep : ∀ j, rot x i j = z → rot (replace d x z) i j = z := by
    intro j eq
    unfold rot at eq ⊢
    simp only [replace,canon]
    split
    · rfl
    · rwa [l.2.1.coord]
  have ok := admissible_raise hd ne keep
  exact h.pool.pull hp l.2.1
    (closed _ mem _ adj ok (l.rotated i) (fun e => (h.reps mem).2.1 (keep w e)))

/-- Rotated run representatives still permit a deletion at one end
    of the run that avoids the designated mark. -/
theorem trim (ne : a ≠ z) (lo : 0 < i) (hi : i+1 < d)
    (anchor : rot (run d z a (i+1)) j w ≠ z) :
    ∃ l, Neighbor d (rot (run d z a (i+1)) j) (rot (run d z a i) l) ∧
      rot (run d z a i) l w ≠ z := by
  have hd : 0 < d := by omega
  have inside : (j+w)%d < i+1 := by
    simp only [rot,run,canon] at anchor
    split at anchor <;> first | assumption | contradiction
  by_cases left : (j+w)%d < i
  · have cut : Neighbor d (run d z a (i+1)) (run d z a i) := by
      refine ⟨i,by omega,?_⟩
      intro r hr diff
      rw [run_at hr,run_at hr]
      simp [show r<i+1 ↔ r<i by omega]
    refine ⟨j,cut.shift hd (run_cyc _ _ _ _) (run_cyc _ _ _ _) j,?_⟩
    simp [rot,run,canon,left,ne]
  have cut : Neighbor d (rot (run d z a (i+1)) 1) (run d z a i) :=
    ⟨d-1,by omega,fun r hr diff => (run_vertex i d z a r (by omega)).symm⟩
  let l := j+(d-1)
  have adj := cut.shift hd ((run_cyc _ _ _ _).rotated 1) (run_cyc _ _ _ _) l
  rw [rot_add,show 1+l=d+j by unfold l;omega,← rot_add,(run_cyc _ _ _ _)] at adj
  have eq : (l+w)%d=i-1 := by
    rw [show l+w=j+w+(d-1) by unfold l;omega,← Nat.mod_add_mod,show (j+w)%d=i by omega,
      show i+(d-1)=d+(i-1) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  refine ⟨l,adj,?_⟩
  simp only [rot,run,canon]
  rwa [eq,if_pos (by omega : i-1 < i)]
end

/-! ## Avoiding the forbidden root edge -/

section
variable {α : Type} {x y : Word α} {d i j q w : Nat} {z a : α} {s t : Walk α}

/-- Two nonadjacent zeros circumvent the forbidden root edge when
    the period is odd and at least five. -/
def fork (d j : Nat) (z a : α) : Word α :=
  canon d (fun i => if i=j ∨ i=d-1 then z else a)

theorem fork_zero (ne : a ≠ z) (i : Nat) :
    fork d j z a i = z ↔ i%d=j ∨ i%d=d-1 := by
  simp [fork,canon,ne]
  omega

theorem fork_least (ne : a ≠ z) (hd : 5 ≤ d) (odd : d%2=1) (j : Nat) :
    Least (fork d j z a) d := by
  have cy : Cyclic d (fork d j z a) := normalized _ _
  obtain ⟨p,hp⟩ := least_exists (by omega) cy
  have dvd := hp.divides cy
  have pos := hp.1
  have le := Nat.le_of_dvd (by omega : 0 < d) dvd
  by_cases eq : p=d
  · subst p; exact hp
  have half := strict_half dvd (by omega)
  have z0 : fork d j z a (d-1) = z :=
    (fork_zero ne _).mpr (Or.inr (Nat.mod_eq_of_lt (by omega)))
  have z1 : fork d j z a (p-1) = z := by
    have e : fork d j z a (p+(d-1)) = z := (congrFun hp.2.1 _).trans z0
    rw [show p+(d-1)=d+(p-1) by omega] at e
    exact (congrFun cy _).symm.trans e
  have z2 : fork d j z a (p+(p-1)) = z := (congrFun hp.2.1 _).trans z1
  rw [fork_zero ne,Nat.mod_eq_of_lt (by omega : p-1<d)] at z1
  rw [fork_zero ne,Nat.mod_eq_of_lt (by omega : p+(p-1)<d)] at z2
  omega

theorem fork_isolated (ne : a ≠ z) (lo : 0 < j) (hi : j+2 < d) :
    Isolated z (fork d j z a) := by
  intro i hz hn
  rw [fork_zero ne] at hz
  rw [fork_zero ne,← Nat.mod_add_mod] at hn
  rcases hz with e|e
  · rw [e,Nat.mod_eq_of_lt (by omega : j+1<d)] at hn;omega
  · rw [e,Nat.sub_add_cancel (by omega : 1≤d),Nat.mod_self] at hn;omega

theorem fork_start (hj : j<d) (z a : α) : Neighbor d (seed d z a) (fork d j z a) := by
  refine ⟨j,hj,?_⟩
  intro r hr ne
  rw [seed,run_at hr,fork,canon,Nat.mod_eq_of_lt hr]
  by_cases last : r=d-1
  · simp [last]
  simp [ne,last,show r<d-1 by omega]

theorem fork_next (hd : 5 ≤ d) (lt : w<d-1) (ne : a ≠ z) :
    ∃ j i, 0 < j ∧ j+2 < d ∧ j ≠ w ∧
      Neighbor d (fork d j z a) (rot (run d z a (d-3)) i) ∧
      rot (run d z a (d-3)) i w ≠ z := by
  by_cases low : w < 2
  · refine ⟨d-3,0,by omega,by omega,by omega,?_⟩
    rw [rot_zero]
    refine ⟨⟨d-2,by omega,?_⟩,by rw [run_at (by omega : w<d),if_pos (by omega : w<d-3)];exact ne⟩
    intro r hr skip
    rw [fork,canon,Nat.mod_eq_of_lt hr,run_at hr]
    split <;> split <;> first | rfl | omega
  refine ⟨1,d-2,by omega,by omega,by omega,⟨0,by omega,?_⟩,?_⟩
  · intro r hr skip
    simp only [fork,rot,run,canon]
    rw [Nat.mod_eq_of_lt hr]
    by_cases small : r<2
    · rw [Nat.mod_eq_of_lt (by omega : d-2+r<d)]
      split <;> split <;> first | rfl | omega
    rw [Nat.mod_eq_sub_mod (by omega : d ≤ d-2+r), Nat.mod_eq_of_lt (by omega : d-2+r-d<d)]
    split <;> split <;> first | rfl | omega
  · simp only [rot,run,canon]
    rw [Nat.mod_eq_sub_mod (by omega : d ≤ d-2+w),Nat.mod_eq_of_lt (by omega : d-2+w-d<d),
        if_pos (by omega : d-2+w-d<d-3)]
    exact ne

theorem Isolated.turn (h : Isolated z x) (i : Nat) : Isolated z (rot x i) := by
  intro j eq
  unfold rot
  rw [← Nat.add_assoc]
  exact h (i+j) eq

theorem seed_isolated (hd : 1 < d) (ne : a ≠ z) : Isolated z (seed d z a) :=
  by
    intro i e f
    exact mod_step (by decide) hd i
      (((seed_at hd ne _).mp f).trans ((seed_at hd ne _).mp e).symm)

theorem fork_init (hd : 5 ≤ d) (odd : d%2=1) (lt : w<d-1) (ne : a ≠ z) :
    ∃ s t, Plan d w z (seed d z a) s t ∧ run d z a (d-3) ∈ t := by
  obtain ⟨j,i,lo,hi,skip,adj,good⟩ := fork_next hd lt ne
  have size : 1 < d := by omega
  have first := run_least (k:=d) ne (by omega : 0<d-1) (by omega)
  have anchor : seed d z a w ≠ z := by
    rw [Ne,seed_at size ne,Nat.mod_eq_of_lt (by omega : w<d)]
    omega
  have init := Plan.start first anchor
  have miss : fork d j z a ∉ ring (seed d z a) d := by
    intro m
    obtain ⟨p,mem,eq⟩ := List.mem_map.mp m
    have zero : ∀ r, fork d j z a r = z → (r+p)%d=d-1 := by
      intro r hz
      rw [Nat.add_comm,← seed_at size ne]
      exact (congrFun eq r).trans hz
    have z1 := zero j ((fork_zero ne _).mpr (Or.inl (Nat.mod_eq_of_lt (by omega))))
    have z2 := zero (d-1) ((fork_zero ne _).mpr (Or.inr (Nat.mod_eq_of_lt (by omega))))
    have a := mod_cancel (List.mem_range.mp mem) (z1.trans z2.symm)
    rw [Nat.mod_eq_of_lt (by omega : j<d),Nat.mod_eq_of_lt (by omega : d-1<d)] at a
    omega
  have second := fork_least ne hd odd j
  have hit : fork d j z a w ≠ z := by
    rw [Ne,fork_zero ne,Nat.mod_eq_of_lt (by omega : w<d)]
    omega
  have extra := init.step init.initial (fork_start (by omega) _ _)
    (fun _ _ _ => fork_isolated ne lo hi) second hit miss
  have no : fork d j z a ≠ seed d z a := fun e =>
    miss (by rw [e];exact first.base)
  have dx := run_least (k:=d) ne (by omega : 0<d-3) (by omega)
  have later : rot (run d z a (d-3)) i ∉ ring (fork d j z a) d ++ ring (seed d z a) d := by
    intro pos
    have iso : Isolated z (rot (run d z a (d-3)) i) := by
      rcases List.mem_append.mp pos with m|m
      · obtain ⟨b,_,eq⟩ := List.mem_map.mp m
        rw [← eq]
        exact (fork_isolated ne lo hi).turn b
      · obtain ⟨b,_,eq⟩ := List.mem_map.mp m
        rw [← eq]
        exact (seed_isolated size ne).turn b
    have h := iso.turn (d-i%d)
    rw [dx.2.1.recover dx.1] at h
    apply h (d-3)
    · rw [run_at (by omega : d-3<d),if_neg (by omega : ¬d-3<d-3)]
    rw [run_at (by omega : d-3+1<d),if_neg (by omega : ¬d-3+1<d-3)]
  have last := extra.step List.mem_cons_self adj (fun _ _ e => False.elim (no e))
    (dx.rotated i) good later
  exact ⟨_,_,last,last.pool.pull dx.1 dx.2.1 (last.reps List.mem_cons_self).2.2⟩
end

/-! ## Spanning all primitive classes -/

section
variable {α : Type} {d i j q w : Nat} {z a : α} {s t : Walk α} {x : Word α}

/-- Singleton classes can all be reached by changing their one letter. -/
theorem singleton_rotate (_hd : 1 < d) (hw : w < d)
    (h : Cyclic d x) (only : replace d x z = const z) :
    ∀ r, r<d → r≠w → rot x (d-1-w) r = z := by
  intro r hr diff
  have lt : (d-1-w+r)%d+1 < d := by
    by_cases low : d-1-w+r<d
    · rw [Nat.mod_eq_of_lt low];omega
    rw [Nat.mod_eq_sub_mod (by omega : d≤d-1-w+r),
        Nat.mod_eq_of_lt (by omega : d-1-w+r-d<d)]
    omega
  unfold rot
  rw [← h.coord]
  exact (replace_vertex _ _ z _ lt).symm.trans (congrFun only _)

theorem only_one (hd : 1 < d) (hw : w<d)
    (ne : rot (run d z a 1) i w ≠ z)
    (r : Nat) (hr : r<d) (diff : r≠w) : rot (run d z a 1) i r = z := by
  have atMark : (i+w)%d=0 := by
    simp only [rot,run,canon] at ne
    split at ne <;> first | omega | contradiction
  have other : ¬ (i+r)%d<1 := by
    intro e
    have g : (r+i%d)%d=(w+i%d)%d := by
      rw [Nat.add_mod_mod,Nat.add_mod_mod,Nat.add_comm r,Nat.add_comm w]
      omega
    have b := mod_cancel (Nat.mod_lt i (by omega : 0 < d)) g
    rw [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hw] at b
    contradiction
  simp only [rot,run,canon]
  rw [if_neg other]

theorem singleton_reach (hd : 1 < d) (hw : w < d)
    (plan : Plan d w z (seed d z a) s t) (closed : Closed d w z (seed d z a) s t)
    (seedIn : run d z a 1 ∈ t)
    (l : Least x d) (only : replace d x z = const z) (nz : x (d-1) ≠ z) : x ∈ t := by
  classical
  obtain ⟨i,hit⟩ := plan.align seedIn
  have old := only_one hd hw (plan.reps hit).2.1
  have new := singleton_rotate hd hw l.2.1 only
  have adj : Neighbor d (rot (run d z a 1) i) (rot x (d-1-w)) :=
    ⟨w,hw,fun r hr diff => (old r hr diff).trans (new r hr diff).symm⟩
  have ok : Allowed d z (seed d z a) (rot (run d z a 1) i) (rot x (d-1-w)) := by
    intro big _ eq
    have neq : a ≠ z := by
      intro e
      have g := (plan.reps hit).2.1
      simp [rot,run,canon,e] at g
    have m := congrArg (mass d z) eq
    rw [mass_rot (run_cyc _ _ _ _),seed,mass_run neq (by omega : 1 ≤ d),
      mass_run neq (by omega : d-1≤d)] at m
    omega
  have good : rot x (d-1-w) w ≠ z := by
    unfold rot
    rwa [Nat.sub_add_cancel (by omega : w≤d-1)]
  exact plan.pool.pull l.1 l.2.1 (closed _ hit _ adj ok (l.rotated _) good)

section
variable [DecidableEq α]

theorem shrink_run (_hd : 1 < d) (ne : a ≠ z)
    (plan : Plan d w z (seed d z a) s t) (closed : Closed d w z (seed d z a) s t)
    (lo : 0 < i) (hi : i<d) (mem : run d z a i ∈ t)
    (allow : 5 ≤ d → d%2=1 → i < d-1) : run d z a 1 ∈ t := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases one : i=1
    · rwa [one] at mem
    obtain ⟨j,hj⟩ := plan.align mem
    have m := (plan.reps hj).2.1
    have r : i-1+1=i := by omega
    have mark : rot (run d z a (i-1+1)) j w ≠ z := by rwa [r]
    obtain ⟨l,adj,nz⟩ := trim ne (by omega : 0<i-1) (by omega) mark
    rw [r] at adj
    have ok : Allowed d z (seed d z a) (rot (run d z a i) j) (rot (run d z a (i-1)) l) := by
      intro big odd e
      have := allow big odd
      have g := congrArg (mass d z) e
      rw [mass_rot (run_cyc _ _ _ _),seed,mass_run ne (by omega : i≤d),
        mass_run ne (by omega : d-1≤d)] at g
      omega
    have lt := run_least (k:=d) ne (by omega : 0 < i-1) (by omega)
    exact ih _ (by omega : i-1<i) (by omega) (by omega)
      (plan.pool.pull lt.1 lt.2.1 (closed _ hj _ adj ok (lt.rotated l) nz))
      (fun _ _ => by omega)

theorem span (hd : 1 < d) (hw : w < d) (ne : a ≠ z)
    (plan : Plan d w z (seed d z a) s t) (closed : Closed d w z (seed d z a) s t)
    (seedIn : run d z a 1 ∈ t) : ∀ x, Least x d → x ∈ t := by
  suffices aux : ∀ m x, Least x d → mass d z x = m → x ∈ t from
    fun x l => aux _ _ l rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro x l wt
    have mix : x ≠ const z := by
      intro e
      subst x
      exact l.2.2 1 (by decide) hd rfl
    obtain ⟨i,nz,par⟩ := primitive_parent l.1 l.2.1 mix
    apply plan.pool.pull l.1 l.2.1 (i:=i)
    rcases par with e|pl
    · exact singleton_reach hd hw plan closed seedIn (l.rotated i) e nz
    have light := replace_lighter l.1 nz
    rw [mass_rot l.2.1,wt] at light
    exact Closed.raised hd ne plan closed (l.rotated i) (ih _ light _ pl rfl)
end

/-- The group tree in coordinates where the root's only zero is d-1.
    Any other coordinate can be protected. Its rotations are listed
    without repetition, including every primitive d-word. -/
theorem group_plan {a z : Fin q} (hd : 1 < d) (hw : w<d-1) (ne : a ≠ z) :
    ∃ s t, Plan d w z (seed d z a) s t ∧ Pool d t ∧ t.length = s.length*d ∧
      ∀ x, x ∈ t ↔ Least x d := by
  have init : ∃ i s t, 0<i ∧ i<d ∧ (5 ≤ d → d%2=1 → i<d-1) ∧
      Plan d w z (seed d z a) s t ∧ run d z a i ∈ t := by
    by_cases odd : 5 ≤ d ∧ d%2=1
    · obtain ⟨s,t,h,m⟩ := fork_init odd.1 odd.2 hw ne
      exact ⟨d-3,s,t,by omega,by omega,fun _ _ => by omega,h,m⟩
    have l := run_least (k:=d) ne (by omega : 0<d-1) (by omega)
    have good : seed d z a w ≠ z := by
      rw [Ne,seed_at hd ne,Nat.mod_eq_of_lt (by omega : w<d)]
      omega
    exact ⟨d-1,_,_,by omega,by omega,fun h o => False.elim (odd ⟨h,o⟩),Plan.start l good,l.base⟩
  obtain ⟨i,_,_,lo,hi,ok,initial,mem⟩ := init
  obtain ⟨s,t,h,m,closed⟩ := grow_plan (by omega) initial mem
  have one := shrink_run hd ne h closed lo hi m ok
  refine ⟨s,t,h,h.pool,h.size,fun x => ⟨?_,span hd (by omega) ne h closed one x⟩⟩
  intro a
  obtain ⟨u,hu,j,rfl⟩ := h.classes a
  exact (h.reps hu).1.rotated j
end

/-! ## Lifting a group into an ambient order -/

section
variable {α : Type} {x y root : Word α} {z : α} {d k p w i j a b : Nat}
variable {s t u : Walk α}

/-- Positions are aligned relative to the first step of the group.
    Thus the letter is protected for *every* ambient mark in the
    chosen residue class, including after insertions. -/
def Aligned (d : Nat) (s : Walk α) (x : Word α) :=
  ∀ j, ∃ i, At s i (rot x j) ∧ i%d=j%d

def Keeps (d : Nat) (s t : Walk α) :=
  ∀ ⦃i x⦄, At s i x → ∃ j, At t j x ∧ j%d=i%d

def Lit (d w : Nat) (z : α) (x : Word α) :=
  ∀ r, r%d=w%d → x r ≠ z

structure Loop (k d w : Nat) (z : α) (root : Word α) (s : Walk α) : Prop where
  pool : Pool k s
  path : Path k root s root
  safe : ∀ i x, At s i x → ∀ r, (i+r)%d=w%d → x r ≠ z

theorem Keeps.trans (h : Keeps d s t) (g : Keeps d t u) : Keeps d s u := by
  intro i x a
  obtain ⟨j,hj,e⟩ := h a
  obtain ⟨m,hm,f⟩ := g hj
  exact ⟨_,hm,f.trans e⟩

theorem Aligned.copy (h : Aligned d s x) (g : Keeps d s t) : Aligned d t x := by
  intro a
  obtain ⟨i,m,e⟩ := h a
  obtain ⟨j,hj,f⟩ := g m
  exact ⟨_,hj,f.trans e⟩

theorem Cyclic.lit (h : Cyclic d x) (nz : x w ≠ z) : Lit d w z x := by
  intro i e
  rwa [← h.coord i,e,h.coord]

theorem Cyclic.multiple (h : Cyclic d x) (dvd : d ∣ k) : Cyclic k x := by
  unfold Cyclic
  rw [← h.reduce k,Nat.mod_eq_zero_of_dvd dvd,rot_zero]

theorem Least.coordinates (l : Least x p) (e : rot x i = rot x j) :
    i%p=j%p := by
  rw [← l.2.1.reduce i,← l.2.1.reduce j] at e
  rcases Nat.lt_trichotomy (i%p) (j%p) with lt|same|gt
  · exact False.elim (l.distinct lt (Nat.mod_lt _ l.1) e)
  · exact same
  · exact False.elim (l.distinct gt (Nat.mod_lt _ l.1) e.symm)

theorem ring_align (l : Least x p) (dv : d ∣ p) (i j : Nat) :
    ∃ b, At (ring (rot x i) p) b (rot x j) ∧ (i+b)%d=j%d := by
  have h := (l.rotated i).mem_ring (p-i%p+j)
  rw [← rot_add,l.2.1.recover l.1] at h
  obtain ⟨s,t,eq⟩ := List.mem_iff_append.mp h
  have pos : At (ring (rot x i) p) s.length (rot x j) := ⟨_,_,eq,rfl⟩
  have r := pos.ring_value
  rw [rot_add] at r
  exact ⟨_,pos,lower_mod dv (l.coordinates r.symm)⟩

theorem loop_base (l : Least x d) (dk : d ∣ k) (nz : x w ≠ z) :
    Loop k d w z x (ring x d) ∧ Aligned d (ring x d) x := by
  refine ⟨⟨ring_pool (l.2.1.multiple dk) l,l.loop _,?_⟩,?_⟩
  · intro i y pos r e
    rw [pos.ring_value]
    exact l.2.1.lit nz _ e
  · intro j
    simpa using ring_align l (Nat.dvd_refl d) 0 j

theorem plus_mod (h : i%d=j%d) (b : Nat) : (i+b)%d=(j+b)%d :=
  Nat.add_mod_eq_add_mod_right b h

theorem plus_length (dv : d ∣ p) (a b : Nat) : (a+(p+b))%d = (a+b)%d := by
  rw [show a+(p+b)=p+(a+b) by omega,Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,Nat.zero_add,Nat.mod_mod]

theorem insert_ring (hk : 0<k) (h : Loop k d w z root s) (old : Aligned d s x)
    (l : Least y p) (pk : p ∣ k) (dp : d ∣ p) (fresh : y ∉ s)
    (slot : vertex k (rot x a) (rot y a)) (lit : Lit d w z y) :
    ∃ t, Loop k d w z root t ∧ Keeps d s t ∧ Aligned d t y ∧
      t.length=s.length+p ∧ ∀ v ∈ t, v ∈ s ∨ ∃ j, v=rot y j := by
  obtain ⟨i,⟨u,r,rfl,rfl⟩,eq⟩ := old a
  let m := ring (rot y a) p
  have cy := l.2.1.multiple pk
  have absent : rot y a ∉ u ++ rot x a :: r :=
    fun f => fresh (h.pool.pull hk cy f)
  have pool := h.pool.add (ring_pool (cy.rotated a) (l.rotated a))
    (h.pool.fresh hk (cy.rotated a) absent)
  have path := h.path.insert ((l.rotated a).loop k) slot
  have len : m.length = p := ring_len _ _
  refine ⟨u ++ (m ++ rot x a :: r),⟨pool,path,?_⟩,?_,?_,?_,?_⟩
  · intro i v pos j e
    rcases pos.append with c|⟨j',rfl,c⟩
    · exact h.safe _ _ (c.front _) _ e
    rcases c.append with b|⟨i,rfl,b⟩
    · rw [b.ring_value,rot_add]
      apply lit
      rwa [Nat.add_assoc,← plus_mod eq,← Nat.add_assoc]
    rw [len,plus_mod (plus_length dp u.length i)] at e
    exact h.safe _ _ (b.back u) _ e
  · intro i v pos
    rcases pos.append with b|⟨i,rfl,b⟩
    · exact ⟨_,b.front _,rfl⟩
    exact ⟨_,(b.back m).back u,by rw [len,plus_length dp]⟩
  · intro j
    obtain ⟨b,a',e⟩ := ring_align l dp a j
    exact ⟨_,(a'.front _).back u,(plus_mod eq b).trans e⟩
  · simp only [List.length_append,len]; omega
  · intro v mv
    rcases List.mem_append.mp mv with b|b
    · exact Or.inl (List.mem_append.mpr (Or.inl b))
    rcases List.mem_append.mp b with c|c
    · obtain ⟨j,_,e⟩ := List.mem_map.mp c
      rw [rot_add] at e
      exact Or.inr ⟨_,e.symm⟩
    exact Or.inl (List.mem_append.mpr (Or.inr c))

theorem Loop.mark (h : Loop k d w z root s) (hk : 0<k) (dk : d ∣ k)
    (timing : offset k p % d = w%d) (pos : At s i x) : x (offset k (p+i)) ≠ z := by
  apply h.safe _ _ pos
  rw [← Nat.mod_mod_of_dvd _ dk,offset_move hk,timing]
end

/-! ## Transport of column data under rotation -/

section
variable {α : Type} {x : Word α} {k d c i j : Nat}

theorem add_both (hd : 0<d) (a i j : Nat) :
    (a+i)%d=(a+j)%d ↔ i%d=j%d := by
  rw [Nat.add_comm a i,Nat.add_comm a j]
  constructor
  · intro eq
    apply mod_cancel (Nat.mod_lt a hd)
    rwa [Nat.add_mod_mod,Nat.add_mod_mod]
  exact fun e => plus_mod e _

theorem AtMostTwo.turn (hk : 0<k) (few : AtMostTwo k d x) (i : Nat) :
    AtMostTwo k d (rot x i) := by
  intro p q r a b c ne
  unfold rot at a b c
  rw [← Nat.add_assoc] at a b c
  exact (few _ _ _ a b c (fun eq => ne ((add_both hk _ _ _).mp eq))).imp
    (add_both hk _ _ _).mp (add_both hk _ _ _).mp

theorem Column.turn (hk : 0<k) (hd : 0<d) (dv : d ∣ k) (cy : Cyclic k x)
    (h : Column d c x) (i : Nat) : ∃ a, Column d a (rot x i) := by
  let a := k-i%k+c
  have u : rot (rot x i) a = rot x c := by
    unfold a
    rw [← rot_add,cy.recover hk i]
  have v : (i+a)%d=c%d := by
    apply lower_mod dv
    unfold a
    rw [← Nat.mod_add_mod i k _,← Nat.add_assoc]
    have le := Nat.mod_lt i hk
    rw [Nat.add_sub_of_le (by omega : i%k≤k),Nat.add_mod_left]
  refine ⟨a,?_,?_⟩
  · intro e
    apply h.1
    have g := congrFun u 0
    simp only [rot,Nat.add_zero] at g
    exact g.symm.trans (e.trans (congrFun u d))
  intro p q ne eq
  exact h.2 _ _ (fun f => ne ((add_both hd _ _ _).mp (f.trans v.symm)))
    ((add_both hd _ _ _).mpr eq)
end

/-! ## Separating bridges and recovering their endpoints -/

section
variable {α : Type} {x y v : Word α} {b z : α} {d m c w l j r u : Nat} {s t : Walk α}

/-- A used intermediate certifies the presence of both endpoints in t.
    The condition is expressed on the word itself, so a new bridge to an
    absent endpoint cannot use any of the old intermediates. -/
def Packed (d k : Nat) (t : Walk α) (v : Word α) :=
  v ∈ t ∨ (Least v k ∧ AtMostTwo k d v ∧ (∃ c, Column d c v) ∧
    ∀ p, v p ≠ v (p+d) → ∀ i, i%d=p%d → fill d p v (v i) ∈ t)

theorem Packed.more {k : Nat} (h : Packed d k t x) (sub : t ⊆ s) : Packed d k s x := by
  rcases h with mem|⟨ne,few,ex,old⟩
  · exact Or.inl (sub mem)
  · exact Or.inr ⟨ne,few,ex,fun p a i e => sub (old p a i e)⟩

theorem pack_rot (ht : Pool d t) (h : Packed d (m*d) t v) (j : Nat)
    (hd : 0<d) : Packed d (m*d) t (rot v j) := by
  rcases h with mem|⟨ne,few,ex,old⟩
  · exact Or.inl (ht.turns _ mem _)
  right
  obtain ⟨c,hc⟩ := ex
  refine ⟨ne.rotated j,few.turn ne.1 j,hc.turn ne.1 hd (Nat.dvd_mul_left _ _) ne.2.1 j,?_⟩
  intro p a i e
  have e' : (j+i)%d=(j+p)%d := by rw [Nat.add_comm,Nat.add_comm j p,plus_mod e]
  have f : v (j+p) ≠ v (j+p+d) := by
    unfold rot at a
    rwa [Nat.add_assoc]
  have m' := ht.turns _ (old _ f _ e') j
  have eq : rot (fill d (j+p) v (v (j+i))) j = fill d p (rot v j) (rot v j i) := by
    funext r
    have iff : (j+r)%d=(j+p)%d ↔ r%d=p%d := by
      rw [Nat.add_comm j r,Nat.add_comm j p]
      constructor
      · intro eq
        apply mod_cancel (Nat.mod_lt j hd)
        rwa [Nat.add_mod_mod,Nat.add_mod_mod]
      exact fun e => plus_mod e _
    simp only [rot,fill,iff]
  rwa [← eq]

theorem painted_value (_hc : c<d) (_hm : 0<m) (col : j%d=c) :
    paint m d c l x b j = b ∨ paint m d c l x b j = x c := by
  simp only [paint,canon,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left d m),col]
  split <;> simp

theorem restore (hc : c<d) (col : j%d=c) (cx : Cyclic d x) (m l : Nat) (b a : α) :
    fill d j (paint m d c l x b) a = fill d c x a := by
  funext i
  simp only [fill,col,Nat.mod_eq_of_lt hc]
  by_cases ne : i%d=c
  · simp [ne]
  · rw [paint_clear ne,cx.coord]

theorem fill_self (_hc : c<d) (cx : Cyclic d x) : fill d c x (x c) = x := by
  funext i
  unfold fill
  split
  next e => rw [← cx.coord i,e,cx.coord]
  next => rfl

theorem packed_paint (hc : c<d) (lo : 0<l) (hi : l<m) (diff : b ≠ x c)
    (cx : Cyclic d x) (old : x ∈ t) (new : fill d c x b ∈ t) :
    Packed d (m*d) t (paint m d c l x b) := by
  right
  have h1 := paint_column hc lo hi diff
  refine ⟨paint_primitive hc lo hi diff,paint_two hc lo hi _ _,⟨_,h1⟩,?_⟩
  intro p ne i col
  have atP : p%d=c := by
    apply Classical.byContradiction
    intro bad
    exact ne (h1.2 _ _ (by rwa [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc])
      (Nat.add_mod_right _ _).symm)
  rw [restore hc atP cx]
  rcases painted_value (m:=m) (x:=x) (b:=b) (l:=l) hc (by omega) (col.trans atP) with h|h
  · rwa [h]
  · rwa [h,fill_self hc cx]

theorem paint_fresh (hc : c<d) (lo : 0<l) (hi : l<m) (diff : b ≠ x c)
    (ht : Pool d t) (cx : Cyclic d x) (fresh : fill d c x b ∉ t)
    (pack : ∀ v ∈ s, Packed d (m*d) t v) : paint m d c l x b ∉ s := by
  intro mem
  have col : (c+(l-1)*d)%d=c := by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc]
  have sw := (paint_switch hc lo hi x b).1
  have ne := (paint_column hc lo hi diff).1
  rcases pack _ mem with h|⟨_,_,_,h⟩
  · apply ne
    rw [Nat.add_comm _ d]
    exact (congrFun (ht.cyclic _ h) _).symm
  have last := h _ ne _ rfl
  rw [sw,restore hc col cx] at last
  exact fresh last

theorem switch_back (hc : c<d) (lo : 0<l) (hi : l<m) (x : Word α) (b : α) :
    paint m d c l x b (c+(m-1)*d) = x c ∧ paint m d c l x b (c+(m-1)*d+d) = b := by
  rw [paint_at hc (by omega : m-1 < m),paint_next hc (by omega : m-1 < m)]
  simp [Nat.sub_add_cancel (by omega : 1≤m),show ¬m-1<l by omega,lo]

/-- Internal rotations on one bridge are separated by the position of
    the reverse switch and then by the first unchanged slot. -/
theorem bridge_internal (hc : c<d) (lo : 0<u) (lt : u<l) (hi : l<m)
    (diff : b ≠ x c) (j : Nat) : paint m d c l x b ≠ rot (paint m d c u x b) j := by
  intro eq
  let p := c+(m-1)*d
  have low : 0<l := by omega
  have top : u<m := by omega
  obtain ⟨before,after⟩ := switch_back hc low hi x b
  rw [eq] at before after
  change paint m d c u x b (j+p) = x c at before
  unfold rot at after
  rw [← Nat.add_assoc j] at after
  have ne : paint m d c u x b (j+p) ≠ paint m d c u x b (j+p+d) := by
    rw [before,after];exact Ne.symm diff
  have matchP : (j+p)%(m*d) = p := by
    rcases paint_changes hc lo top ne with e|h
    · have val := congrArg (paint m d c u x b) e
      rw [(paint_cyc _ _ _ _ _ _).coord,before,(paint_switch hc lo top x b).1] at val
      exact False.elim (diff val.symm)
    exact h.1
  have bnd : p < m*d := address hc (by omega)
  have zero : j%(m*d)=0 := by
    have t := mod_cancel bnd (j:=0) (i:=j) (by simpa [Nat.mod_eq_of_lt bnd] using matchP)
    simpa using t
  rw [← (paint_cyc _ _ _ _ _ _).reduce j,zero,rot_zero] at eq
  have g := congrFun eq (c+u*d)
  rw [paint_at hc top,paint_at hc top] at g
  simp [lt,diff] at g

theorem paint_lit (hc : c<d) (cx : Cyclic d x) (left : x w ≠ z)
    (right : fill d c x b w ≠ z) (m l : Nat) : Lit d w z (paint m d c l x b) := by
  intro r e
  by_cases h : r%d=c
  · have nz : b ≠ z := by
      rw [fill,if_pos (by rw [← e,h,Nat.mod_eq_of_lt hc] : w%d=c%d)] at right
      exact right
    simp only [paint,canon,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left d m),e,cx.coord]
    split <;> assumption
  rw [paint_clear h,e,cx.coord]
  exact left
end

/-! ## A closed marked group at any proper divisor -/

section
variable {α : Type} {x y v root : Word α} {b z a : α} {d m c w l j r u q : Nat}
variable {s t f g : Walk α}

theorem md_gt (hd : 0<d) (hm : 1<m) : d < m*d := by
  simpa using Nat.mul_lt_mul_of_pos_right hm hd

/-- Walk through all strict intermediate classes, preserving the exact
    alignment of every old occurrence modulo d. -/
theorem intermediates (_hm : 1<m) (hc : c<d) (lx : Least x d)
    (diff : b ≠ x c) (left : x w ≠ z) (right : fill d c x b w ≠ z)
    (ht : Pool d t) (fresh : fill d c x b ∉ t)
    (loop : Loop (m*d) d w z root s) (old : Aligned d s x)
    (pack : ∀ v ∈ s, Packed d (m*d) t v) (l : Nat) (lt : l<m) :
    ∃ f, Loop (m*d) d w z root f ∧ Keeps d s f ∧ Aligned d f (paint m d c l x b) ∧
      f.length%(m*d)=s.length%(m*d) ∧
      ∀ y ∈ f, y ∈ s ∨ ∃ u, 0<u ∧ u≤l ∧ ∃ j, y = rot (paint m d c u x b) j := by
  induction l with
  | zero =>
    exact ⟨s,loop,fun _ _ h => ⟨_,h,rfl⟩,by rwa [paint_start lx.2.1],rfl,fun _ e => Or.inl e⟩
  | succ l ih =>
    obtain ⟨f,hf,keep,atL,sz,mem⟩ := ih (by omega)
    have lo : 0<l+1 := by omega
    have new := paint_primitive hc lo lt diff
    have miss : paint m d c (l+1) x b ∉ f := by
      intro e
      rcases mem _ e with orig|⟨u,pu,hu,j,eq⟩
      · exact paint_fresh hc lo lt diff ht lx.2.1 fresh pack orig
      exact bridge_internal hc pu (by omega : u<l+1) lt diff j eq
    obtain ⟨g,hg,keep',step,len,more⟩ :=
      insert_ring new.1 hf atL new (Nat.dvd_refl _) (Nat.dvd_mul_left _ _) miss
        (paint_slot hc (by omega : l<m) x b) (paint_lit hc lx.2.1 left right _ _)
    refine ⟨g,hg,keep.trans keep',step,by rw [len,Nat.add_mod_right,sz],?_⟩
    intro y hy
    rcases more _ hy with before|later
    · rcases mem _ before with e|⟨u,pu,hu,e⟩
      · exact Or.inl e
      exact Or.inr ⟨u,pu,by omega,e⟩
    exact Or.inr ⟨l+1,lo,Nat.le_refl _,later⟩

/-- Lift one tree edge to a bridge and the new endpoint. -/
theorem lift_edge (hm : 1<m) (lx : Least x d) (ly : Least y d)
    (left : x w ≠ z) (right : y w ≠ z) (adj : Neighbor d x y)
    (ht : Pool d t) (mem : x ∈ t) (fresh : y ∉ t)
    (loop : Loop (m*d) d w z root s) (old : Aligned d s x)
    (pack : ∀ v ∈ s, Packed d (m*d) t v) :
    ∃ f, Loop (m*d) d w z root f ∧ Keeps d s f ∧ Aligned d f y ∧
      f.length%(m*d)=(s.length+d)%(m*d) ∧
      ∀ v ∈ f, Packed d (m*d) (ring y d ++ t) v := by
  obtain ⟨c,b,hc,rfl⟩ := adj.bridge lx.2.1 ly.2.1
  let y := fill d c x b
  have hd := lx.1
  have cy := lx.2.1
  have pos := md_gt hd hm
  have dk : d ∣ m*d := Nat.dvd_mul_left _ _
  have diff : b ≠ x c := by
    intro e
    exact fresh (by rw [e,fill_self hc cy];exact mem)
  obtain ⟨f,hf,keep,atL,sz,all⟩ :=
    intermediates hm hc lx diff left right ht fresh loop old pack (m-1) (by omega)
  have miss : y ∉ f := by
    intro e
    rcases all _ e with old|⟨u,pu,hu,j,eq⟩
    · rcases pack _ old with a|⟨ne,_⟩
      · exact fresh a
      exact ne.2.2 d hd pos ly.2.1
    have fix : Cyclic d (rot (paint m d c u x b) j) := eq ▸ ly.2.1
    exact ((paint_primitive hc pu (by omega : u<m) diff).rotated j).2.2 _ hd pos fix
  have slot := paint_slot hc (by omega : m-1<m) x b
  rw [Nat.sub_add_cancel (by omega : 1≤m),paint_end cy hd (by omega) _ _ hc] at slot
  obtain ⟨g,hg,keep',align,len,more⟩ :=
    insert_ring (by omega) hf atL ly dk (Nat.dvd_refl _) miss slot (ly.2.1.lit right)
  have ht' : Pool d (ring y d ++ t) :=
    Pool.add (l:=[]) ht (ring_pool ly.2.1 ly) (ht.fresh hd ly.2.1 fresh)
  have sub : t ⊆ ring y d ++ t := fun _ e => List.mem_append.mpr (Or.inr e)
  refine ⟨g,hg,keep.trans keep',align,by rw [len,plus_mod sz],?_⟩
  intro v hv
  rcases more _ hv with before|⟨j,rfl⟩
  · rcases all _ before with e|⟨u,pu,hu,j,rfl⟩
    · exact (pack _ e).more sub
    apply pack_rot ht' _ _ hd
    exact packed_paint hc pu (by omega : u<m) diff cy (sub mem) (List.mem_append.mpr (Or.inl ly.base))
  exact Or.inl (List.mem_append.mpr (Or.inl (ly.mem_ring _)))

theorem Plan.realize (hm : 1<m) (tree : Plan d w z root s t) :
    ∃ f, Loop (m*d) d w z root f ∧ (∀ x ∈ s, Aligned d f x) ∧
      f.length%(m*d)=t.length%(m*d) ∧ ∀ y ∈ f, Packed d (m*d) t y := by
  induction tree with
  | start l nz =>
    obtain ⟨loop,aligned⟩ := loop_base l (Nat.dvd_mul_left d m) nz
    exact ⟨_,loop,fun x hx => by rwa [List.mem_singleton.mp hx],rfl,fun _ e => Or.inl e⟩
  | @step s t u x h mU adj _ lx nz fresh ih =>
    obtain ⟨f,hf,align,sz,all⟩ := ih
    have ⟨lu,good,mem⟩ := h.reps mU
    obtain ⟨g,hg,keep,a,len,more⟩ :=
      lift_edge hm lu lx good nz adj h.pool mem fresh hf (align u mU) all
    refine ⟨g,hg,?_,?_,more⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|e
      · exact a
      exact (align _ e).copy keep
    · rw [len,List.length_append,ring_len,Nat.add_comm d,plus_mod sz]

/-- The marked group lemma of §3. The core group is a closed walk at
    the root's vertex, of length P(d) modulo the ambient order m*d.
    It contains exactly the primitive d-words and full-period bridges.
    The tree also records the restriction on odd root edges. -/
theorem period_group {a z : Fin q} (hd : 1<d) (hm : 1<m)
    (hw : w<d-1) (ne : a ≠ z) :
    ∃ s t f, Plan d w z (seed d z a) s t ∧ Pool d t ∧ (∀ x, x ∈ t ↔ Least x d) ∧
      t.length = s.length*d ∧ Loop (m*d) d w z (seed d z a) f ∧
      t ⊆ f ∧ f.length%(m*d)=t.length%(m*d) ∧ ∀ y ∈ f, Packed d (m*d) t y := by
  obtain ⟨s,t,h,ht,size,all⟩ := group_plan hd hw ne
  obtain ⟨f,hf,align,sz,more⟩ := h.realize hm
  refine ⟨s,t,f,h,ht,all,size,hf,?_,sz,more⟩
  intro y my
  obtain ⟨u,m,i,rfl⟩ := h.classes my
  obtain ⟨_,hit,_⟩ := align u m i
  exact hit.mem
end

/-! ## Disjoint groups, arbitrary entry slot and last edge -/

section
variable {α : Type} {x y z a : α} {root v : Word α} {k d e w p j i m q : Nat} {s t u : Walk α}

/-- No rotation can occur in groups of distinct moduli. -/
theorem groups_disjoint (he : 0<e) (lt : e<d) (hd : d<k) (dk : d ∣ k)
    (small : ∀ x ∈ s, Least x e) (large : ∀ x ∈ t, Least x d)
    (inS : Packed e k s v) (inT : Packed d k t v) : False := by
  rcases inS with h|⟨le,fe,_,_⟩
  · rcases inT with g|⟨lk,_⟩
    · exact (large _ g).2.2 e he lt (small _ h).2.1
    exact lk.2.2 e he (by omega) (small _ h).2.1
  rcases inT with g|⟨lk,_,⟨c,col⟩,fillAll⟩
  · exact le.2.2 d (by omega) hd (large _ g).2.1
  exact columns_disjoint he lt dk hd lk.2.1 col fe
    (fun j eq => Or.inl (large _ (fillAll c col.1 j eq)))

theorem Pool.reorder (h : Pool k s) (perm : s.Perm t) : Pool k t :=
  ⟨h.nd.perm perm,fun _ hx => h.cyclic _ (perm.symm.subset hx),
    fun _ hx i => perm.subset (h.turns _ (perm.symm.subset hx) i)⟩

/-- Cut the group immediately *after* the specified rotation of the root.
    Thus insertions before that rotation remain on the correct side,
    even if they share the entry vertex. -/
theorem Loop.cut_after (hd : 0<d) (h : Loop k d w z root s) (dvd : d ∣ s.length)
    (pos : At s i v) (phase : (i+1+p)%d=w%d) :
    ∃ r, s.Perm (r++[v]) ∧ Loop k d p z (rot v 1) (r++[v]) := by
  obtain ⟨l,r,rfl,rfl⟩ := pos
  have perm : (l ++ v::r).Perm ((r++l)++[v]) := by
    rw [List.append_assoc,show l ++ v::r=(l++[v])++r by simp]
    exact List.perm_append_comm
  have path : Path k (rot v 1) ((r++l)++[v]) (rot v 1) :=
    (h.path.cut.2.append h.path.cut.1).append
      (show Path k v [v] (rot v 1) from ⟨vertex.refl _ _,vertex.refl _ _⟩)
  refine ⟨r++l,perm,⟨h.pool.reorder perm,path,?_⟩⟩
  rw [List.append_assoc]
  intro b y atB n mark
  have eq : (l.length+1+(b+n))%d=w%d :=
    ((add_both hd (l.length+1) _ _).mpr mark).trans phase
  rcases atB.append with a|⟨j,rfl,a⟩
  · have atA : At (l++v::r) ((l++[v]).length+b) y := by
      simpa using a.back (l++[v])
    apply h.safe _ _ atA
    simpa [Nat.add_assoc] using eq
  · have atA : At (l++v::r) j y := by simpa using a.front r
    have len : (l++v::r).length = l.length+1+r.length := by simp;omega
    rw [len] at dvd
    rw [show l.length+1+(r.length+j+n)=l.length+1+r.length+(j+n) by omega,
      Nat.add_mod,Nat.mod_eq_zero_of_dvd dvd,Nat.zero_add,Nat.mod_mod] at eq
    exact h.safe _ _ atA _ eq

/-- A period group at the requested insertion slot and absolute step.
    The last edge is supplied explicitly for the exceptional witness. -/
theorem group_at_slot {a z : Fin q} (hd : 1<d) (hm : 1<m) (ne : a ≠ z)
    (slot : (j+1+offset (m*d) p)%d < d-1) :
    ∃ t r, Pool d t ∧ (∀ x, x ∈ t ↔ Least x d) ∧
      let last := rot (seed d z a) j
      let f := r ++ [last]
      Pool (m*d) f ∧ Path (m*d) (rot (seed d z a) (j+1)) f (rot (seed d z a) (j+1)) ∧
      t ⊆ f ∧ f.length%(m*d)=t.length%(m*d) ∧ (∀ y ∈ f, Packed d (m*d) t y) ∧
      ∀ i y, At f i y → y (offset (m*d) (p+i)) ≠ z := by
  let w := (j+1+offset (m*d) p)%d
  obtain ⟨s,t,h,ht,size,all⟩ := group_plan hd slot ne
  obtain ⟨f,hf,align,sz,more⟩ := h.realize hm
  obtain ⟨i,pos,eq⟩ := align _ h.initial j
  have ph : (i+1+offset (m*d) p)%d=w%d := by
    unfold w
    rw [Nat.mod_mod,Nat.add_assoc,Nat.add_assoc j,plus_mod eq]
  have dk : d ∣ m*d := Nat.dvd_mul_left _ _
  have dvd := Nat.dvd_of_mod_eq_zero (show f.length%d = 0 by
    rw [lower_mod dk sz,size,Nat.mul_mod_left])
  obtain ⟨r,perm,g⟩ := hf.cut_after (by omega) dvd pos ph
  refine ⟨t,r,ht,all,g.pool,?_,?_,?_,?_,?_⟩
  · simpa only [rot_add] using g.path
  · intro y my
    obtain ⟨u,mem,n,rfl⟩ := h.classes my
    obtain ⟨_,a,_⟩ := align u mem n
    exact perm.subset a.mem
  · exact (congrArg (· % (m*d)) perm.length_eq.symm).trans sz
  · exact fun _ e => more _ (perm.symm.subset e)
  · exact fun _ _ hit => g.mark (Nat.mul_pos (by omega) (by omega)) dk rfl hit
end

/-! ## Counts from primitive rotation classes -/

section
variable {q k d e : Nat} {z a : Fin q} {x : Word (Fin q)} {ds : List Nat}
variable {P : Nat → Nat}

def PrimitiveList (d : Nat) (s : Walk (Fin q)) :=
  Pool d s ∧ ∀ x, x ∈ s ↔ Least x d

theorem primitive_lists (ne : a ≠ z) (d : Nat) :
    ∃ t : Walk (Fin q), 0<d → PrimitiveList d t ∧ d ∣ t.length := by
  by_cases hd : 1<d
  · obtain ⟨s,t,_,h,eq,all⟩ := group_plan hd (by omega : 0<d-1) ne
    exact ⟨_,fun _ => ⟨⟨h,all⟩,by rw [eq];exact Nat.dvd_mul_left _ _⟩⟩
  by_cases one : d=1
  · subst d
    obtain ⟨t,h,_,_,all⟩ := tour_on (by decide : 0<1) (fun _ => True) z trivial
    exact ⟨_,fun _ => ⟨⟨h,fun x => ⟨fun hx => ⟨by decide,h.cyclic _ hx,fun i lo hi => by omega⟩,
      fun l => all _ l.2.1 (fun _ => trivial)⟩⟩,Nat.one_dvd _⟩⟩
  exact ⟨[],fun _ => by omega⟩

theorem Least.unique (a : Least x d) (b : Least x e) : d=e := by
  have := Nat.le_of_dvd b.1 (a.divides b.2.1)
  have := Nat.le_of_dvd a.1 (b.divides a.2.1)
  omega

def Divisors (k : Nat) (ds : List Nat) :=
  ds.Nodup ∧ ∀ d, d ∈ ds ↔ 0<d ∧ d ∣ k

theorem partition_words (hk : 0<k) (z : Fin q) (dv : Divisors k ds)
    {t : Nat → Walk (Fin q)} (ht : ∀ d, 0<d → PrimitiveList d (t d)) :
    (ds.map (fun d => (t d).length)).sum = q^k := by
  have mem : ∀ x, x ∈ ds.flatMap t ↔ Cyclic k x := by
    intro y
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨d,m,h⟩
      have ⟨p,u⟩ := (dv.2 d).mp m
      exact ((ht _ p).1.cyclic _ h).multiple u
    · intro cy
      obtain ⟨d,l⟩ := least_exists hk cy
      exact ⟨_,(dv.2 _).mpr ⟨l.1,l.divides cy⟩,((ht _ l.1).2 _).mpr l⟩
  have pool : Pool k (ds.flatMap t) := by
    refine ⟨?_,fun y m => (mem y).mp m,
      fun y m i => (mem _).mpr (((mem y).mp m).rotated i)⟩
    rw [List.Nodup,List.pairwise_flatMap]
    refine ⟨fun d md => (ht d ((dv.2 d).mp md).1).1.nd,?_⟩
    apply dv.1.imp_of_mem
    intro d e md me diff y hy v hv eq
    subst v
    have ld := ((ht d ((dv.2 d).mp md).1).2 _).mp hy
    have le := ((ht e ((dv.2 e).mp me).1).2 _).mp hv
    exact diff (ld.unique le)
  simpa only [List.length_flatMap,Function.comp_def] using
    pool.size hk z (fun x => (mem x).mpr)

/-- P is determined by the actual number of distinct primitive words.
    Any positive order, any ordering of its divisor list. -/
structure Sizes (q : Nat) (P : Nat → Nat) : Prop where
  one : P 1 = q
  mult : ∀ d, 0<d → d ∣ P d
  total : ∀ k, 0<k → ∀ ds, Divisors k ds → (ds.map P).sum = q^k
  length : ∀ d, 0<d → ∀ t : Walk (Fin q), PrimitiveList d t → t.length = P d

theorem sizes (ne : a ≠ z) : ∃ P, Sizes q P := by
  let t := fun d => Classical.choose (primitive_lists ne d)
  have ht : ∀ d, 0<d → PrimitiveList d (t d) :=
    fun d p => (Classical.choose_spec (primitive_lists ne d) p).1
  refine ⟨fun d => (t d).length,?_,fun d p =>
    (Classical.choose_spec (primitive_lists ne d) p).2,fun _ p _ dv =>
    partition_words p z dv ht,?_⟩
  · have h := ht 1 (by decide)
    have e := h.1.size (by decide) z (fun y cy =>
      (h.2 y).mpr ⟨by decide,cy,fun i lo hi => by omega⟩)
    simpa using e
  · intro d p s hs
    have h := ht d p
    exact Nat.le_antisymm
      (covers_length hs.1.nd (fun _ e => (h.2 _).mpr ((hs.2 _).mp e)))
      (covers_length h.1.nd (fun _ e => (hs.2 _).mpr ((h.2 _).mp e)))

theorem odd_factor (odd : k%2=1) (dvd : d ∣ k) : d%2=1 := by
  by_cases even : d%2=0
  · have h := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero even) dvd)
    omega
  omega

theorem odd_power (odd : d%2=1) (q : Nat) : q^d%6=q%6 := by
  have cube : q^3%6=q%6 := by
    rw [Nat.pow_mod]
    have h : q%6=0 ∨ q%6=1 ∨ q%6=2 ∨ q%6=3 ∨ q%6=4 ∨ q%6=5 := by omega
    rcases h with e|e|e|e|e|e <;> rw [e] <;> decide
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases one : d=1
    · simp [one]
    have eq : q^(d-2)%6 = q%6 := ih _ (by omega) (by omega)
    rw [show d=d-2+2 by omega,Nat.pow_add,Nat.mul_mod,eq,← Nat.mul_mod,Nat.mul_comm,
      ← Nat.pow_succ]
    exact cube

theorem sum_mult {n : Nat} (h : ∀ d ∈ ds, n ∣ P d) : n ∣ (ds.map P).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons,List.sum_cons]
    exact Nat.dvd_add (h d List.mem_cons_self) (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

theorem Sizes.six (h : Sizes q P) (big : 1<d) (odd : d%2=1) : 6 ∣ P d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    let l := (List.range d).filter (fun i => decide (1<i ∧ i ∣ d))
    have ml : ∀ i, i ∈ l ↔ i<d ∧ 1<i ∧ i ∣ d := by simp [l]
    have nd : l.Nodup := List.nodup_range.filter _
    have divs : Divisors d (1::d::l) := by
      constructor
      · rw [List.nodup_cons,List.nodup_cons,List.mem_cons,ml,ml]
        exact ⟨by omega,by omega,nd⟩
      intro i
      simp only [List.mem_cons,ml]
      constructor
      · rintro (rfl|rfl|⟨_,p,dv⟩)
        · exact ⟨by decide,Nat.one_dvd _⟩
        · exact ⟨by omega,Nat.dvd_refl _⟩
        · exact ⟨by omega,dv⟩
      · rintro ⟨p,dv⟩
        have := Nat.le_of_dvd (by omega : 0<d) dv
        omega
    have e := h.total _ (by omega) _ divs
    have rest : 6 ∣ (l.map P).sum := by
      apply sum_mult
      intro i hi
      obtain ⟨lt,p,dv⟩ := (ml _).mp hi
      exact ih i lt p (odd_factor odd dv)
    simp only [List.map_cons,List.sum_cons,h.one] at e
    have power := odd_power odd q
    rw [← e,← Nat.add_mod_mod q (P d+(l.map P).sum) 6,Nat.add_mod (P d) _ 6,Nat.mod_eq_zero_of_dvd rest,Nat.add_zero,Nat.mod_mod] at power
    apply Nat.dvd_of_mod_eq_zero
    have zero := (add_both (by decide : 0<6) q (P d) 0).mp (by simpa using power)
    simpa using zero
end

/-! ## Consequences of the group sizes for hub timing -/

section
variable {q k S H F d m : Nat} {ds : List Nat} {P : Nat → Nat}

/-- Exactly the odd proper divisors at least five, in any order. -/
def OddSlots (k : Nat) (ds : List Nat) :=
  ds.Nodup ∧ ∀ d, d ∈ ds ↔ 5≤d ∧ d<k ∧ d%2=1 ∧ d ∣ k

theorem OddSlots.mult (h : OddSlots k ds) (sz : Sizes q P) : 6 ∣ (ds.map P).sum :=
  sum_mult (fun d m => by
    have ⟨lo,_,odd,_⟩ := (h.2 d).mp m
    exact sz.six (by omega) odd)

theorem not_three (none : ¬3 ∣ k) (dvd : d ∣ k) (odd : d%2=1) (p : 1<d) :
    5≤d := by
  have e : d≠3 := by intro h;subst d;contradiction
  omega

theorem OddSlots.whole (h : OddSlots k ds) (hk : 2<k) (none : ¬3 ∣ k)
    (odd : k%2=1) : Divisors k (1::k::ds) := by
  constructor
  · rw [List.nodup_cons,List.nodup_cons,List.mem_cons,h.2,h.2]
    exact ⟨by omega,by omega,h.1⟩
  intro d
  simp only [List.mem_cons,h.2]
  constructor
  · rintro (rfl|rfl|⟨_,_,_,dv⟩)
    · exact ⟨by decide,Nat.one_dvd _⟩
    · exact ⟨by omega,Nat.dvd_refl _⟩
    · exact ⟨by omega,dv⟩
  rintro ⟨p,dv⟩
  have b := odd_factor odd dv
  have := Nat.le_of_dvd (by omega : 0<k) dv
  by_cases big : 1<d
  · have := not_three none dv b big
    omega
  omega

theorem OddSlots.half (h : OddSlots k ds) (hk : 2<k) (none : ¬3 ∣ k)
    (half : k=2*m) (odd : m%2=1) : Divisors m (1::ds) := by
  subst k
  constructor
  · rw [List.nodup_cons,h.2]
    exact ⟨by omega,h.1⟩
  intro d
  simp only [List.mem_cons,h.2]
  constructor
  · rintro (rfl|⟨lo,_,par,dv⟩)
    · exact ⟨by decide,Nat.one_dvd _⟩
    have co : Nat.gcd d 2=1 := by rw [Nat.gcd_comm,Nat.gcd_rec,par];simp
    rw [Nat.mul_comm] at dv
    have a := Nat.dvd_mul_gcd_iff_dvd_mul.mpr dv
    rw [co,Nat.mul_one] at a
    exact ⟨by omega,a⟩
  rintro ⟨p,dv⟩
  have b := odd_factor odd dv
  have le := Nat.le_of_dvd (by omega : 0<m) dv
  have dk := Nat.dvd_mul_left_of_dvd dv 2
  by_cases big : 1<d
  · exact Or.inr ⟨not_three none dk b big,by omega,b,dk⟩
  exact Or.inl (by omega)

theorem zero_shift (h : (S+1+(ds.map P).sum)%k=0) (sz : Sizes q P)
    (slots : OddSlots k ds) (n : Nat) (six : n ∣ 6) (dvd : n ∣ k) :
    (S+1)%n=0 := by
  have t := lower_mod dvd (show (S+1+(ds.map P).sum)%k=0%k by rw [h,Nat.zero_mod])
  rw [Nat.zero_mod,Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_trans six (slots.mult sz)),
      Nat.add_zero,Nat.mod_mod] at t
  exact t

theorem shift_add (h : (S+1+d)%k=0) (q : Nat) : (S+(q+d)+1)%k=q%k := by
  rw [show S+(q+d)+1=S+1+d+q by omega,← Nat.mod_add_mod,h,Nat.zero_add]

/-- The branch sums and two total-time equations suffice for both hub
    witnesses. No particular sorting of the odd groups is needed here. -/
theorem hub_backups (sz : Sizes q P) (hk : 2<k) (slots : OddSlots k ds)
    (s : S<k) (u : H<k) (shift : (S+1+(ds.map P).sum)%k=0)
    (hub : (H+q^k+1)%k=q%k) (last : (F+q^k)%k=0) :
    (S=0 → H≠k-1) ∧ (S=1 → F≠1) := by
  apply phase_backups (q:=q) hk
  refine ⟨?_,?_,hub,last,?_,?_⟩
  · intro dv
    have := zero_shift shift sz slots 3 (by decide) dv
    omega
  · intro dv
    have := zero_shift shift sz slots 2 (by decide) dv
    omega
  · intro none odd
    have sum := sz.total k (by omega) _ (slots.whole hk none odd)
    simp only [List.map_cons,List.sum_cons,sz.one] at sum
    have e : (S+q^k+1)%k=q%k := by
      rw [← sum]
      apply shift_add
      rw [show S+1+(P k+(ds.map P).sum) = P k+(S+1+(ds.map P).sum) by omega,
        ← Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd (sz.mult k (by omega)),Nat.zero_add,shift]
    have same := hub.trans e.symm
    rw [Nat.add_assoc,Nat.add_assoc S,Nat.add_comm H,Nat.add_comm S] at same
    have g := (add_both (by omega : 0<k) _ _ _).mp same
    rwa [Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt s] at g
  · intro none m eq odd
    have sum := sz.total m (by omega) _ (slots.half hk none eq odd)
    simp only [List.map_cons,List.sum_cons,sz.one] at sum
    rw [← sum]
    exact shift_add shift q
end

/-! ## Kernel dependencies -/

#print axioms tour_on
#print axioms extension_complete
#print axioms from_armed
#print axioms prime_order
#print axioms unary
#print axioms order_one
#print axioms guarded_completion
#print axioms barriers_incoming
#print axioms rescue_cases
#print axioms core_optimal
#print axioms two_moduli
#print axioms columns_disjoint
#print axioms paint_slot
#print axioms paint_primitive
#print axioms bridge_separation
#print axioms bridge_mark
#print axioms phase_even
#print axioms phase_backups
#print axioms primitive_parent
#print axioms group_plan
#print axioms bridge_internal
#print axioms insert_ring
#print axioms lift_edge
#print axioms period_group
#print axioms groups_disjoint
#print axioms group_at_slot
#print axioms sizes
#print axioms Sizes.six
#print axioms hub_backups

end Attractors.Join
