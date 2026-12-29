import Std

/-!
Kernel-checked reductions for the all-orders construction. The input is a cyclic
edge family with exact coverage, overlap and the local rescue property. The
paper proves that the rotation tree produces such a family. This file does
not assume that the proposed marks cover the short factors.
-/

namespace Attractors

abbrev Word (α : Type) := Nat → α
abbrev Edges (α : Type) := Nat → Word α

def Same (x : Word α) (i j n : Nat) : Prop :=
  ∀ r, r < n → x (i+r) = x (j+r)

def Hit (ms : List Nat) (i n : Nat) : Prop :=
  ∃ p ∈ ms, i ≤ p ∧ p < i+n

def Covers (x : Word α) (L n : Nat) (ms : List Nat) : Prop :=
  ∀ i, i+n ≤ L → ∃ j, j+n ≤ L ∧ Same x i j n ∧ Hit ms j n

def point (k j : Nat) := (j+1)*k-1
def grid (L k : Nat) := (List.range (L/k)).map (point k)
def offset (k i : Nat) := k-1-i%k

theorem offset_spec {k : Nat} (hk : 0 < k) (i : Nat) :
    offset k i < k ∧ i + offset k i = point k (i/k) := by
  have := Nat.div_add_mod' i k
  have := Nat.mod_lt i hk
  unfold offset point
  rw [Nat.succ_mul]
  omega

theorem grid_spec {L k : Nat} (hk : 0 < k) :
    (grid L k).Nodup ∧ (grid L k).length = L/k ∧ ∀ m ∈ grid L k, m < L := by
  have inc : ∀ {i j}, i < j → point k i < point k j := by
    intro i j hij
    have : (i+1)*k ≤ j*k := Nat.mul_le_mul_right k hij
    unfold point
    rw [Nat.succ_mul j]
    rw [Nat.succ_mul i] at this ⊢
    omega
  constructor
  · unfold grid List.Nodup
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => Nat.ne_of_lt (inc h))
  · constructor
    · simp [grid]
    · intro m hm
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
      have h1 := (Nat.le_div_iff_mul_le hk).mp (show j+1 ≤ L/k from List.mem_range.mp hj)
      unfold point
      rw [Nat.succ_mul] at *
      omega

theorem on_grid {i L k : Nat} (hk : 0 < k) (hi : i+k ≤ L) :
    i + offset k i ∈ grid L k := by
  rw [(offset_spec hk i).2]
  apply List.mem_map.mpr
  refine ⟨i/k, List.mem_range.mpr ?_, rfl⟩
  change i/k+1 ≤ L/k
  apply (Nat.le_div_iff_mul_le hk).mpr
  rw [Nat.succ_mul]
  have := Nat.div_mul_le_self i k
  omega

theorem disjoint_blocks {k b : Nat} {ms : List Nat}
    (h : ∀ j, j < b → Hit ms (j*k) k) : b ≤ ms.length := by
  induction b generalizing ms with
  | zero => omega
  | succ b ih =>
    obtain ⟨p, hp, lo, _⟩ := h b (by omega)
    have smaller : b ≤ (ms.erase p).length := by
      apply ih
      intro j hj
      obtain ⟨u, hu, hu1, hu2⟩ := h j (by omega)
      have hle := Nat.mul_le_mul_right k hj
      rw [Nat.succ_mul] at hle
      exact ⟨u, (List.mem_erase_of_ne (by omega : u ≠ p)).mpr hu, hu1, hu2⟩
    rw [List.length_erase_of_mem hp] at smaller
    have hp' : ms ≠ [] := by intro e; simp [e] at hp
    have := List.length_pos_iff.mpr hp'
    omega

/-- The floor used for the grid is exactly the least integer with capacity N. -/
theorem capacity {N k b : Nat} (hk : 0 < k) :
    (N+k-1)/k ≤ b ↔ N ≤ b*k := by
  rw [← Nat.lt_succ_iff]
  rw [Nat.div_lt_iff_lt_mul hk, Nat.succ_mul]
  omega

theorem sharp_bound {x : Word α} {k L : Nat} {ms : List Nat} (hk : 0 < k)
    (uniq : ∀ i j, i+k ≤ L → j+k ≤ L → Same x i j k → i=j)
    (h : Covers x L k ms) : L/k ≤ ms.length := by
  apply disjoint_blocks (k:=k)
  intro j hj
  have le : j*k+k ≤ L := by
    rw [← Nat.succ_mul]
    exact (Nat.le_div_iff_mul_le hk).mp hj
  obtain ⟨a,ha,eq,hit⟩ := h (j*k) le
  rwa [uniq _ _ le ha eq]

def stream (E : Edges α) (N : Nat) : Word α := fun t => E (t%N) 0

def Overlap (E : Edges α) (N k : Nat) : Prop :=
  ∀ i, i < N → ∀ r, r+1 < k → E i (r+1) = E ((i+1)%N) r

def Exact (E : Edges α) (N k : Nat) : Prop :=
  (∀ w : Word α, ∃ i, i < N ∧ ∀ r, r < k → E i r = w r) ∧
  (∀ i j, i < N → j < N → (∀ r, r < k → E i r = E j r) → i=j)

theorem read_edge {E : Edges α} {N k : Nat} (hN : 0 < N)
    (ho : Overlap E N k) {i r : Nat} (hi : i < N) (hr : r < k) :
    stream E N (i+r) = E i r := by
  induction r generalizing i with
  | zero => simp [stream, Nat.mod_eq_of_lt hi]
  | succ r ih =>
    rw [ho i hi r hr, ← ih (Nat.mod_lt (i+1) hN) (by omega)]
    unfold stream
    rw [Nat.mod_add_mod]
    congr 2
    omega

/-- A deleted zero prefix needs rescue only when it contained the grid point.
The witness is a subinterval of a genuine edge, possibly at a different offset. -/
def Rescue (E : Edges α) (N k : Nat) (z : α) : Prop :=
  ∀ i t, i < N → t < k → offset k i < t → (∀ r, r < t → E i r = z) →
    ∃ a b, a < N ∧ b+(k-t) ≤ k ∧ b ≤ offset k a ∧ offset k a < b+(k-t) ∧
      ∀ r, r < k-t → E a (b+r) = E i (t+r)

theorem suffix_hit {E : Edges α} {N k : Nat} {z : α} (hN : 0 < N)
    (hk : 0 < k) (ho : Overlap E N k) (res : Rescue E N k z)
    {i t : Nat} (hi : i < N) (ht : t < k) (hz : ∀ r, r < t → E i r = z) :
    ∃ j, j+(k-t) ≤ N+k-1 ∧ Hit (grid (N+k-1) k) j (k-t) ∧
      ∀ r, r < k-t → stream E N (j+r) = E i (t+r) := by
  by_cases dropped : offset k i < t
  · obtain ⟨a,b,ha,hb,hl,hu,e⟩ := res i t hi ht dropped hz
    refine ⟨a+b, by omega, ⟨a+offset k a, on_grid hk (by omega), by omega, by omega⟩, ?_⟩
    intro r hr
    rw [Nat.add_assoc, read_edge hN ho ha (by omega), e r hr]
  · have := (offset_spec hk i).1
    refine ⟨i+t, by omega, ⟨i+offset k i, on_grid hk (by omega), by omega, by omega⟩, ?_⟩
    intro r hr
    rw [Nat.add_assoc, read_edge hN ho hi (by omega)]

/-- Conditional reduction of all three optimum statements, including the
repeated tail. N can be instantiated with q^k and α with Fin q. -/
theorem tour_optimal {E : Edges α} {N k : Nat} {z : α}
    (hN : 0 < N) (hk : 0 < k) (ho : Overlap E N k)
    (ex : Exact E N k) (res : Rescue E N k z) :
    let L := N+k-1
    let T := stream E N
    let G := grid L k
    G.Nodup ∧ G.length = L/k ∧ (∀ m ∈ G, m < L) ∧
    (∀ n, 0 < n → Covers T L n G) ∧
    (∀ ms, Covers T L k ms → G.length ≤ ms.length) := by
  dsimp only
  obtain ⟨nd,sz,valid⟩ := grid_spec (L:=N+k-1) hk
  refine ⟨nd,sz,valid,?_,?_⟩
  · intro n hn s hs
    by_cases big : k ≤ n
    · have := (offset_spec hk s).1
      exact ⟨s,hs,fun _ _ => rfl,s+offset k s,on_grid hk (by omega),by omega,by omega⟩
    let t := k-n
    let w : Word α := fun r => if r<t then z else stream E N (s+(r-t))
    obtain ⟨i,hi,e⟩ := ex.1 w
    have ht : t < k := by unfold t; omega
    have hlen : k-t = n := by unfold t; omega
    have hz : ∀ r, r < t → E i r = z := by
      intro r hr
      rw [e r (by omega)]
      simp [w,hr]
    obtain ⟨j,hj,hit,he⟩ := suffix_hit hN hk ho res hi ht hz
    rw [hlen] at hj hit he
    refine ⟨j,hj,?_,hit⟩
    intro r hr
    rw [he r hr, e (t+r) (by omega)]
    simp [w, Nat.not_lt_of_le (Nat.le_add_right t r)]
  · intro ms cov
    rw [sz]
    apply sharp_bound hk _ cov
    intro i j hi hj e
    apply ex.2 i j (by omega) (by omega)
    intro r hr
    rw [← read_edge hN ho (show i<N by omega) hr, ← read_edge hN ho (show j<N by omega) hr]
    exact e r hr

/-- Arithmetic in the two-isolated-zeros fallback. If both gaps failed,
their sum would have to equal the circumference. -/
theorem two_gaps {d e k : Nat} (hd : 5 ≤ d) (he : 5 ≤ e) (dd : d ∣ k) (de : e ∣ k) :
    k ≠ d+e+2 := by
  intro sum
  have main : ∀ a b : Nat, 5 ≤ a → 5 ≤ b → b ≤ a → k = a+b+2 → a ∣ k → b ∣ k → False := by
    intro a b ha hb hle eq da db
    obtain ⟨f,hf⟩ := da
    have low : 2 ≤ f := by
      apply Classical.byContradiction
      intro h
      have h1 := Nat.mul_le_mul_left a (show f ≤ 1 by omega)
      rw [Nat.mul_one] at h1
      omega
    have high : f ≤ 2 := by
      apply Classical.byContradiction
      intro h
      have h3 := Nat.mul_le_mul_left a (show 3 ≤ f by omega)
      have e3 : a*3 = a+a+a := by omega
      omega
    rw [show f=2 by omega] at hf
    have four : b ∣ 4 := by
      rw [show 4 = k - 2*b by omega]
      exact Nat.dvd_sub db (Nat.dvd_mul_left b 2)
    have := Nat.le_of_dvd (by decide : 0 < 4) four
    omega
  rcases Nat.le_total e d with h | h
  · exact main d e hd he h sum dd de
  · exact main e d he hd h (by omega) de dd

/-- In a bridge, one ordered change at distance d singles out its position.
No nontrivial rotation can preserve the word. -/
theorem distinguished_pair {x : Word α} {u v : α} {k d p : Nat}
    (hp : p < k) (hx : x p = u) (hy : x ((p+d)%k) = v)
    (uniq : ∀ j, j < k → x j = u → x ((j+d)%k) = v → j=p)
    {s : Nat} (hs : s < k) (fix : ∀ i, i < k → x ((i+s)%k) = x i) :
    s=0 := by
  have hk : 0 < k := by omega
  have h2 : x (((p+s)%k+d)%k) = v := by
    rw [Nat.mod_add_mod, show p+s+d=p+d+s by omega, ← Nat.mod_add_mod (p+d) k s,
        fix _ (Nat.mod_lt _ hk), hy]
  have eq := uniq _ (Nat.mod_lt (p+s) hk) ((fix _ hp).trans hx) h2
  by_cases small : p+s < k
  · rw [Nat.mod_eq_of_lt small] at eq
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : k ≤ p+s), Nat.mod_eq_of_lt (by omega)] at eq
    omega

theorem marked_congruence {k : Nat} (hk : 0 < k) (i : Nat) :
    k ∣ i + offset k i + 1 := by
  rw [(offset_spec hk i).2]
  unfold point
  have h : 1 ≤ (i/k+1)*k := by rw [Nat.succ_mul]; omega
  rw [Nat.sub_add_cancel h]
  exact Nat.dvd_mul_left _ _

/-- At the last root edge of an exceptional group, the first position is
not marked. The two starts are separated by the old offset plus a length
which is nonzero modulo k. Extra complete rotations may be included. -/
theorem different_first {k i j g : Nat} (hk : 0 < k)
    (time : j = i + offset k i + g) (ng : ¬ k ∣ g) : 0 < offset k j := by
  have h := marked_congruence hk j
  have old := marked_congruence hk i
  apply Classical.byContradiction
  intro bad
  apply ng
  apply (Nat.dvd_add_iff_right old).mpr
  rwa [show i + offset k i + 1 + g = j + offset k j + 1 by omega]

/-- The exceptional Z_m edge starts at a, the backup at h. The remaining
suffix fits even after trimming both ends of the backup (a=0, h=1).
The nonzero column excludes coordinate 1-h, represented here by its
actual offset on the backup edge. -/
theorem last_interval {k i j a h t g : Nat} {X Y : Word α}
    (hk : 2 < k) (hp : a + offset k i = h) (hh : h ≤ 1)
    (drop : offset k i < t) (zeros : a + t ≤ 2)
    (time : j = i + offset k i + g) (ng : ¬ k ∣ g)
    (col : offset k j ≠ if h=0 then 1 else k-1)
    (same : ∀ r, 0 < r → r < k → Y r = X (offset k i + r)) :
    ∃ b, b+(k-t) ≤ k ∧ b ≤ offset k j ∧ offset k j < b+(k-t) ∧
      ∀ r, r < k-t → Y (b+r) = X (t+r) := by
  have lo := different_first (by omega : 0 < k) time ng
  have hi := (offset_spec (by omega : 0 < k) j).1
  refine ⟨t-offset k i, by omega, ?_, ?_, ?_⟩
  · split at col <;> omega
  · split at col <;> omega
  · intro r hr
    rw [same _ (by omega) (by omega)]
    congr 1
    omega

#print axioms tour_optimal
#print axioms capacity
#print axioms two_gaps
#print axioms distinguished_pair
#print axioms last_interval

/- A complete, unconditional certificate for the binary order-six example.
The table proposes an inverse, checked in both directions below. -/
namespace BinarySix

def cycle : Array Bool := #[
  false,false,false,false,false,true,false,true,false,false,false,true,false,false,false,false,
  true,true,false,true,false,false,true,true,false,false,false,true,true,true,false,false,
  true,true,true,true,false,true,true,false,false,true,false,false,true,false,true,true,
  false,true,true,true,false,true,false,true,false,true,true,true,true,true,true,false]

def edge : Edges Bool := fun i r => cycle[(i+r)%64]?.getD false

def index (a b c d e f : Bool) : Nat :=
  let code := 32*a.toNat + 16*b.toNat + 8*c.toNat + 4*d.toNat + 2*e.toNat + f.toNat
  let table : Array Nat := #[
    63,0,1,12,8,2,13,24,9,39,3,42,20,14,25,30,
    10,6,40,18,4,52,43,54,21,36,15,45,26,48,31,56,
    62,11,7,23,38,41,19,29,5,17,51,53,35,44,47,55,
    61,22,37,28,16,50,34,46,60,27,49,33,59,32,58,57]
  table[code]?.getD 64

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem right_inv : ∀ a b c d e f : Bool,
    let j := index a b c d e f
    j < 64 ∧ edge j 0 = a ∧ edge j 1 = b ∧ edge j 2 = c ∧
      edge j 3 = d ∧ edge j 4 = e ∧ edge j 5 = f := by decide

private theorem left_inv : ∀ i : Fin 64,
    index (edge i 0) (edge i 1) (edge i 2) (edge i 3) (edge i 4) (edge i 5) = i.val := by
  decide

theorem exact_edges : Exact edge 64 6 := by
  constructor
  · intro w
    obtain ⟨lt,h0,h1,h2,h3,h4,h5⟩ := right_inv (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
    refine ⟨_,lt,?_⟩
    intro r hr
    have : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    rcases this with h|h|h|h|h|h <;> subst r <;> assumption
  · intro i j hi hj h
    have u := left_inv ⟨i,hi⟩
    change index (edge i 0) (edge i 1) (edge i 2) (edge i 3) (edge i 4) (edge i 5) = i at u
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide),
        h 3 (by decide), h 4 (by decide), h 5 (by decide)] at u
    exact u.symm.trans (left_inv ⟨j,hj⟩)

theorem overlap : Overlap edge 64 6 := by
  intro i _ r _
  unfold edge
  rw [Nat.mod_add_mod, show i+1+r=i+(r+1) by omega]

private theorem backup : ∀ i : Fin 64, ∀ t : Fin 6,
    offset 6 i < t.val → (∀ r : Fin 6, r.val < t.val → edge i r = false) →
      t.val ≤ offset 6 60 ∧ offset 6 60 < t.val + (6-t.val) ∧
      ∀ r : Fin 6, r.val < 6-t.val → edge 60 (t.val+r.val) = edge i (t.val+r.val) := by
  decide

theorem rescue : Rescue edge 64 6 false := by
  intro i t hi ht drop hz
  obtain ⟨lo,hi',eq⟩ := backup ⟨i,hi⟩ ⟨t,ht⟩ drop (fun r h => hz r h)
  refine ⟨60,t,by decide,by omega,lo,hi',?_⟩
  exact fun r hr => eq ⟨r,by omega⟩ hr

theorem optimal :
    let G := grid 69 6
    let T := stream edge 64
    G.Nodup ∧ G.length = 11 ∧ (∀ m ∈ G, m < 69) ∧
      (∀ n, 0 < n → Covers T 69 n G) ∧
      (∀ ms, Covers T 69 6 ms → 11 ≤ ms.length) := by
  obtain ⟨nd,len,valid,all,minimal⟩ :=
    tour_optimal (by decide) (by decide) overlap exact_edges rescue
  exact ⟨nd,len,valid,all,fun ms h => Nat.le_trans (Nat.le_of_eq len.symm) (minimal ms h)⟩

#print axioms exact_edges
#print axioms optimal
end BinarySix

end Attractors
