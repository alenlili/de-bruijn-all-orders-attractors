import SupportTours

/-!
# Order four de Bruijn cycles and minimum string attractors

Lean 4.24.0. All positions, including the cut, are zero based.
The main theorem is `OrderFour.orderFour` at the end of the file.
The word `tour q` is independent of the cut.
-/

namespace OrderFour

open SupportTours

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
